import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Lightweight range-analysis checker definitions

Pure executable definitions for `Cfg.RangeH` (`Iv`, `Cond`, `Facts`, `FactsM`, `stepFacts`,
`codeStep`, `edgeFacts`, `enterFacts`, `Transfer`, `Hint`, `hintOkT`, `hintOkWith`, `hintOkWithM`,
`decideCond`, `decidedBy`, `wstep`, `wentry`, `wstepM`, `GFacts`, `guardOf`, `gstep`, `gTake`),
with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Fe.Sonatina Fe.Sonatina.H

/-! ## Intervals (`RangeIv`) -/

/-- An interval `[lo, hi]` of naturals (empty if `hi < lo`). -/
structure Iv where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- `a ⊆ b`, as a check. -/
def Iv.subset (a b : Iv) : Bool := b.lo ≤ a.lo && a.hi ≤ b.hi

def Iv.join (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩

def Iv.meet (a b : Iv) : Iv := ⟨max a.lo b.lo, min a.hi b.hi⟩

def Iv.point (n : Nat) : Iv := ⟨n, n⟩

/-- The interval is empty: no natural satisfies it. -/
def Iv.isEmpty (a : Iv) : Bool := a.hi < a.lo

/-- Every word: the claim that a value is an integer of 256 bits, and nothing more. -/
def Iv.word : Iv := ⟨0, 2 ^ 256 - 1⟩

/-- `shl k y` at 256 bits, for any `y`: a multiple of `2 ^ k` below `2 ^ 256`, so at most `2 ^ 256 - 2 ^ k`; `0` for `k ≥ 256`. -/
def shlTop (k : Nat) : Iv := if k < 256 then ⟨0, 2 ^ 256 - 2 ^ k⟩ else ⟨0, 0⟩

/-- The interval of `BinOp.eval op 256 x y` from the intervals of `x` and `y` (`none`: no rule, or the result may wrap).
    The amount of a shift is the first operand; a shift by a known amount whose result may wrap is `shlTop`. -/
def binIv : BinOp → Iv → Iv → Option Iv
  | .add, a, b => if a.hi + b.hi < 2 ^ 256 then some ⟨a.lo + b.lo, a.hi + b.hi⟩ else none
  | .sub, a, b => if b.hi ≤ a.lo then some ⟨a.lo - b.hi, a.hi - b.lo⟩ else none
  | .mul, a, b => if a.hi * b.hi < 2 ^ 256 then some ⟨a.lo * b.lo, a.hi * b.hi⟩ else none
  | .and, a, b => some ⟨0, min a.hi b.hi⟩
  | .or, a, b => some ⟨max a.lo b.lo, 2 ^ (Nat.log2 (max a.hi b.hi) + 1) - 1⟩
  | .xor, a, b => some ⟨0, 2 ^ (Nat.log2 (max a.hi b.hi) + 1) - 1⟩
  | .shl, a, b =>
    if a.lo = a.hi then
      (if a.lo < 256 ∧ b.hi <<< a.lo < 2 ^ 256 then some ⟨b.lo <<< a.lo, b.hi <<< a.lo⟩ else some (shlTop a.lo))
    else none
  | .shr, a, b => some ⟨if a.hi < 256 then b.lo >>> a.hi else 0, b.hi >>> a.lo⟩
  | .evmUdiv, a, b => if 0 < b.lo then some ⟨a.lo / b.hi, a.hi / b.lo⟩ else some ⟨0, a.hi⟩
  | .evmUmod, a, b => some ⟨0, min a.hi (b.hi - 1)⟩
  | .evmByte, _, _ => some ⟨0, 255⟩
  | _, _, _ => none

/-- The intervals of `x` and `y` given `x < y`. -/
def Iv.refLt (a b : Iv) : Iv × Iv := (a.meet ⟨0, b.hi - 1⟩, b.meet ⟨a.lo + 1, b.hi⟩)

/-- ... given `x ≥ y`. -/
def Iv.refGe (a b : Iv) : Iv × Iv := (a.meet ⟨b.lo, a.hi⟩, b.meet ⟨b.lo, a.hi⟩)

/-- ... given `x ≤ y`. -/
def Iv.refLe (a b : Iv) : Iv × Iv := (a.meet ⟨a.lo, b.hi⟩, b.meet ⟨a.lo, b.hi⟩)

/-- ... given `x > y`. -/
def Iv.refGt (a b : Iv) : Iv × Iv := (a.meet ⟨b.lo + 1, a.hi⟩, b.meet ⟨b.lo, a.hi - 1⟩)

/-- `a` without the point `p` where `p` is one of its ends (`a` itself otherwise: an interval cannot lose an inner point). -/
def Iv.dropPoint (a p : Iv) : Iv :=
  if p.lo = p.hi ∧ p.lo = a.lo then ⟨a.lo + 1, a.hi⟩
  else if p.lo = p.hi ∧ p.lo = a.hi then ⟨a.lo, a.hi - 1⟩
  else a

/-- `m` is `2 ^ k - 1` for some `k`. -/
def isLowMask (m : Nat) : Bool := (m + 1) == 2 ^ Nat.log2 (m + 1)

/-! ## Facts and `FactsM` (`RangeFacts`) -/

/-- A comparison a block has made: `c = op a b`, or `c = is_zero a`, on operands that had intervals. -/
inductive Cond where
  | cmp (c : Nat) (op : CmpOp) (a b : Operand)
  | isZero (c : Nat) (a : Operand)
  deriving Repr, BEq

def Cond.dst : Cond → Nat
  | .cmp c _ _ _ | .isZero c _ => c

/-- The variables a condition mentions. -/
def Cond.vars : Cond → List Nat
  | .cmp c _ a b => c :: ([a, b].filterMap fun | .var v => some v | _ => none)
  | .isZero c a => c :: ([a].filterMap fun | .var v => some v | _ => none)

/-- The claims at a point: intervals for values (a value listed more than once has the first), and conditions. -/
structure Facts where
  iv : List (Nat × Iv)
  cond : List Cond

def Facts.empty : Facts := ⟨[], []⟩

/-- The interval of an operand: an immediate of 256 bits is a point, a value has its fact. -/
def Facts.opIv (F : Facts) : Operand → Option Iv
  | .imm 256 c => if c < 2 ^ 256 then some ⟨c, c⟩ else none
  | .imm _ _ => none
  | .var v => F.iv.lookup v

/-- The facts without those about the values `ds`: the interval of one, a condition that mentions one. -/
def Facts.erase (F : Facts) (ds : List Nat) : Facts :=
  ⟨F.iv.filter fun p => !ds.contains p.1, F.cond.filter fun k => !k.vars.any ds.contains⟩

/-- The interval of the operand `o` is `i`, if it is a value (an immediate has its own). -/
def Facts.setIv (F : Facts) (o : Operand) (i : Iv) : Facts :=
  match o with
  | .var v => ⟨(v, i) :: F.iv, F.cond⟩
  | _ => F

/-- `F` claims at least what `G` does about the intervals. -/
def Facts.impliesIv (F G : List (Nat × Iv)) : Bool :=
  G.all fun p => match F.lookup p.1 with
    | some j => j.subset p.2
    | none => false

/-- `F` claims at least what `G` does about the intervals, indexing `F` in a `NatMap` when `G` has several entries (`impliesIvM_eq`). -/
def Facts.impliesIvM (F G : List (Nat × Iv)) : Bool :=
  match G with
  | [] => true
  | [p] => match F.lookup p.1 with
    | some j => j.subset p.2
    | none => false
  | _ =>
    let M := Steps.NatMap.ofList F
    G.all fun p => match M.find? p.1 with
      | some j => j.subset p.2
      | none => false

/-- Map-backed representation of `Facts` for `O(log |iv|)` lookup/update/erase and `O(1)` condition
    tracking (only conditions targeting `target` are retained). -/
structure FactsM where
  iv : Steps.NatMap (Option Iv)
  cond : List Cond

/-- Look up the interval of variable `v` in `M`. -/
def FactsM.getIv (M : FactsM) (v : Nat) : Option Iv := (M.iv.find? v).join

/-- Build a `FactsM` from a list of `(var, interval)` claims, preserving first-entry precedence of `List.lookup`. -/
def FactsM.ofList (l : List (Nat × Iv)) : FactsM :=
  ⟨l.foldr (fun p m => m.insert p.1 (some p.2)) .empty, []⟩

/-- The interval of an operand in `M`. -/
def FactsM.opIv (M : FactsM) : Operand → Option Iv
  | .imm 256 c => if c < 2 ^ 256 then some ⟨c, c⟩ else none
  | .imm _ _ => none
  | .var v => M.getIv v

/-- Erase the intervals for variables `ds` from `M` and drop any tracked condition mentioning them,
    skipping tree writes for variables not currently bound. -/
def FactsM.erase (M : FactsM) (ds : List Nat) : FactsM :=
  ⟨ds.foldl (fun m d => match m.find? d with | some (some _) => m.insert d none | _ => m) M.iv,
   if M.cond.isEmpty then [] else M.cond.filter fun k => !k.vars.any ds.contains⟩

/-- Set the interval of operand `o` to `i` in `M` (no-op for immediates). -/
def FactsM.setIv (M : FactsM) (o : Operand) (i : Iv) : FactsM :=
  match o with
  | .var v => ⟨M.iv.insert v (some i), M.cond⟩
  | _ => M

/-! ## Statement transfer (`RangeStep`) -/

/-- An `and` with an immediate mask `m` below the word's maximum: the result is below `m` whatever the other operand is
    (a pointer's origin is kept only by the full mask). -/
def maskIv : Operand → Operand → Option Iv
  | _, .imm 256 m => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | .imm 256 m, _ => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | _, _ => none

/-- `evm_byte` bound to a result of type `i256`: the result is below `2 ^ 8` whatever the operands are, which H gives as an
    integer (`binVal` never keeps a pointer's origin for it: `ptrBin` is `none`), so of 256 bits at that type. -/
def byteIv : BinOp → List (Nat × Ty) → Option Iv
  | .evmByte, [(_, .int 256)] => some ⟨0, 255⟩
  | _, _ => none

/-- A shift by an immediate amount `k` of any operand: `shlTop k`.  H gives an integer of 256 bits whatever the operand is (`ptrBin` keeps
    no pointer for `shl`, so a pointer is read as its word, and an operand of another width is stuck). -/
def shlImmIv : Operand → Option Iv
  | .imm 256 k => some (shlTop k)
  | _ => none

/-- The EVM operations whose result H gives as an integer of 256 bits: those that touch no memory and give one value (a word
    of the model library's `EvmOp.run`), and `keccak256`.  Not `mload`, which gives a stored pointer back, nor the calls and
    creations. -/
def evmWordOp (op : EvmOp) : Bool :=
  (op.memFree && op.arity.map (·.2) == some 1) || op matches .keccak256

/-- The interval of the value a statement defines. -/
def resultIv (F : Facts) (s : HStmt) : Option Iv :=
  match s.inst with
  | .base (.bin op a b) =>
    match F.opIv a, F.opIv b with
    | some ia, some ib =>
      match binIv op ia ib with
      | some i => some i
      | none => if op.generic then none else some Iv.word
    | _, _ => if op = .and then maskIv a b else if op = .shl then shlImmIv a else byteIv op s.dsts
  | .base (.evm .calldataSize []) => some ⟨0, 2 ^ 64 - 1⟩
  | .base (.evm op _) => if evmWordOp op then some Iv.word else none
  | .base (.symSize _) => some Iv.word
  | .mloadBytes _ (.imm 256 len) => if len ≤ 32 then some ⟨0, 2 ^ (8 * len) - 1⟩ else none
  | _ => none

/-- The comparison a statement makes, on operands that have intervals, to a value it does not use. -/
def resultCond (F : Facts) (s : HStmt) : Option Cond :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) =>
    if (op = .lt || op = .gt || op = .le || op = .ge || op = .eq || op = .ne) && (F.opIv a).isSome && (F.opIv b).isSome &&
        !([a, b].any fun | .var u => u == v | _ => false) then some (.cmp v op a b) else none
  | [(v, _)], .base (.isZero a) =>
    if (F.opIv a).isSome && !([a].any fun | .var u => u == v | _ => false) then some (.isZero v a) else none
  | _, _ => none

/-- The claim after the statement `s` from the claim `F` before it. -/
def stepFacts (F : Facts) (s : HStmt) : Facts :=
  let F' := F.erase (s.dsts.map (·.1))
  match s.dsts with
  | [(v, _)] =>
    let F₁ : Facts := match resultIv F s with
      | some i => ⟨(v, i) :: F'.iv, F'.cond⟩
      | none => F'
    match resultCond F s with
    | some k => ⟨F₁.iv, k :: F₁.cond⟩
    | none => F₁
  | _ => F'

/-- The claim after the statement `s` from the claim `F` before it, where the code is shorter than `2 ^ 64` bytes: as `stepFacts`,
    but the result of `evm_code_size` is below `2 ^ 64`. -/
def codeStep (F : Facts) (s : HStmt) : Facts :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.evm .codeSize []) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ 64 - 1⟩
  | _, _ => stepFacts F s

/-- `resultIv` reading operand intervals from `FactsM` (`resultIvM_eq`). -/
def resultIvM (M : FactsM) (s : HStmt) : Option Iv :=
  match s.inst with
  | .base (.bin op a b) =>
    match M.opIv a, M.opIv b with
    | some ia, some ib =>
      match binIv op ia ib with
      | some i => some i
      | none => if op.generic then none else some Iv.word
    | _, _ => if op = .and then maskIv a b else if op = .shl then shlImmIv a else byteIv op s.dsts
  | .base (.evm .calldataSize []) => some ⟨0, 2 ^ 64 - 1⟩
  | .base (.evm op _) => if evmWordOp op then some Iv.word else none
  | .base (.symSize _) => some Iv.word
  | .mloadBytes _ (.imm 256 len) => if len ≤ 32 then some ⟨0, 2 ^ (8 * len) - 1⟩ else none
  | _ => none

/-- `resultCond` reading operand intervals from `FactsM` (`resultCondM_eq`). -/
def resultCondM (M : FactsM) (s : HStmt) : Option Cond :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) =>
    if (op = .lt || op = .gt || op = .le || op = .ge || op = .eq || op = .ne) && (M.opIv a).isSome && (M.opIv b).isSome &&
        !([a, b].any fun | .var u => u == v | _ => false) then some (.cmp v op a b) else none
  | [(v, _)], .base (.isZero a) =>
    if (M.opIv a).isSome && !([a].any fun | .var u => u == v | _ => false) then some (.isZero v a) else none
  | _, _ => none

/-- Map-backed `stepFacts` (`stepFactsM_equiv`), tracking only conditions targeting `target`. -/
def stepFactsM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  let M' := M.erase (s.dsts.map (·.1))
  match s.dsts with
  | [(v, _)] =>
    let M₁ : FactsM := match resultIvM M s with
      | some i => ⟨M'.iv.insert v (some i), M'.cond⟩
      | none => M'
    if target == some v then
      match resultCondM M s with
      | some k => ⟨M₁.iv, k :: M₁.cond⟩
      | none => M₁
    else M₁
  | _ => M'

/-- Map-backed `codeStep` (`codeStepM_equiv`). -/
def codeStepM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.evm .codeSize []) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ 64 - 1⟩
  | _, _ => stepFactsM target M s

/-! ## Edge refinement (`RangeEdge`) -/

/-- The facts after the comparison `k` took the value `pol`: an ordered comparison bounds both operands; `eq` meets them where they are
    equal, and where they differ an operand whose interval ends at the other's point loses that end (`Iv.dropPoint`). -/
def Facts.refine (F : Facts) (k : Cond) (pol : Bool) : Facts :=
  match k with
  | .cmp _ op a b =>
    match F.opIv a, F.opIv b with
    | some ia, some ib =>
      let r : Option (Iv × Iv) := match op, pol with
        | .lt, true | .ge, false => some (ia.refLt ib)
        | .ge, true | .lt, false => some (ia.refGe ib)
        | .le, true | .gt, false => some (ia.refLe ib)
        | .gt, true | .le, false => some (ia.refGt ib)
        | .eq, true | .ne, false => some (ia.meet ib, ib.meet ia)
        | .eq, false | .ne, true => some (ia.dropPoint ib, ib.dropPoint ia)
        | _, _ => none
      match r with
      | some (ia', ib') => (F.setIv a ia').setIv b ib'
      | none => F
    | _, _ => F
  | .isZero _ a =>
    match F.opIv a with
    | some ia => F.setIv a (if pol then ia.meet ⟨0, 0⟩ else ia.meet ⟨1, ia.hi⟩)
    | none => F

/-- The claim at the entry of `dest` from the claim `F` at the end of a block that ends in `t`: a branch on a comparison of
    the block refines its operands. -/
def edgeFacts (F : Facts) (t : HTerm) (dest : Nat) : Facts :=
  match t with
  | .base (.br (.var cv) nz z) =>
    if nz = z then F else
    match F.cond.find? (·.dst == cv) with
    | some k => if dest = nz then F.refine k true else if dest = z then F.refine k false else F
    | none => F
  | _ => F

/-- The intervals at the entry of a block entered from `p`, after its phis, from the claim `G` at the end of `p` (refined along
    the edge): a phi's result has the interval of its operand for `p`; the other facts are those of `G` about values the
    block does not define. -/
def enterFacts (G : Facts) (blk : HBlock) (p : Nat) : List (Nat × Iv) :=
  (blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
    | some (o, _) => (G.opIv o).map (φ.dst, ·)
    | none => none) ++ (G.erase (blk.phis.map (·.dst))).iv

/-- The branch condition variable that `edgeFacts` inspects for terminator `t`, or `none` if none. -/
def brVar : HTerm → Option Nat
  | .base (.br (.var cv) nz z) => if nz = z then none else some cv
  | _ => none

/-- Map-backed `Facts.refine` (`FactsM.refine_equiv`). -/
def FactsM.refine (M : FactsM) (k : Cond) (pol : Bool) : FactsM :=
  match k with
  | .cmp _ op a b =>
    match M.opIv a, M.opIv b with
    | some ia, some ib =>
      let r : Option (Iv × Iv) := match op, pol with
        | .lt, true | .ge, false => some (ia.refLt ib)
        | .ge, true | .lt, false => some (ia.refGe ib)
        | .le, true | .gt, false => some (ia.refLe ib)
        | .gt, true | .le, false => some (ia.refGt ib)
        | .eq, true | .ne, false => some (ia.meet ib, ib.meet ia)
        | .eq, false | .ne, true => some (ia.dropPoint ib, ib.dropPoint ia)
        | _, _ => none
      match r with
      | some (ia', ib') => (M.setIv a ia').setIv b ib'
      | none => M
    | _, _ => M
  | .isZero _ a =>
    match M.opIv a with
    | some ia => M.setIv a (if pol then ia.meet ⟨0, 0⟩ else ia.meet ⟨1, ia.hi⟩)
    | none => M

/-- Map-backed `edgeFacts` (`edgeFactsM_equiv`). -/
def edgeFactsM (M : FactsM) (t : HTerm) (dest : Nat) : FactsM :=
  match t with
  | .base (.br (.var _) nz z) =>
    if nz = z then M else
    match M.cond.head? with
    | some k => if dest = nz then M.refine k true else if dest = z then M.refine k false else M
    | none => M
  | _ => M

/-- Check `Facts.impliesIv (enterFacts F blk p) c` directly on `G : FactsM`, avoiding materializing `F.iv` as a list
    (`impliesEnterM_eq`). -/
def impliesEnterM (G : FactsM) (blk : HBlock) (p : Nat) (c : List (Nat × Iv)) : Bool :=
  if blk.phis.isEmpty then
    c.all fun q => match G.getIv q.1 with
      | some j => j.subset q.2
      | none => false
  else
    let phiIvs := blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (G.opIv o).map (φ.dst, ·)
      | none => none
    let phiMap : Steps.NatMap Iv := .ofList phiIvs
    let phiDsts : Steps.NatMap Unit := blk.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
    c.all fun q =>
      let iv? := match phiMap.find? q.1 with
        | some j => some j
        | none => if (phiDsts.find? q.1).isSome then none else G.getIv q.1
      match iv? with
      | some j => j.subset q.2
      | none => false

/-- Compute the live intervals at the entry of `blk` entered from `p` directly from `G : FactsM`,
    visiting only `blk.phis` and the variables in `live`. -/
def enterLiveM (G : FactsM) (blk : HBlock) (p : Nat) (live : List Nat) : List (Nat × Iv) :=
  if blk.phis.isEmpty then
    live.filterMap fun v => (G.getIv v).map (v, ·)
  else
    let phiIvs := blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (G.opIv o).map (φ.dst, ·)
      | none => none
    let phiDsts : Steps.NatMap Unit := blk.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
    phiIvs ++ live.filterMap fun v =>
      if (phiDsts.find? v).isSome then none else (G.getIv v).map (v, ·)

/-! ## Hint checking (`RangeHint`) -/

/-- The intervals claimed at the entry of each block, after its phis. -/
abbrev Hint := List (Nat × List (Nat × Iv))

def Hint.get (R : Hint) (b : Nat) : List (Nat × Iv) := (R.lookup b).getD []

/-- A transfer of the claims: the claim after a statement from the claim before it, and the claims the entry block of a function
    may make. -/
structure Transfer where
  step : Facts → HStmt → Facts
  entry : HFunc → List (Nat × Iv)

/-- The integer claims: `stepFacts`, and the entry block claims nothing. -/
def Transfer.int : Transfer := ⟨stepFacts, fun _ => []⟩

/-- The integer claims where the code is shorter than `2 ^ 64` bytes (`CodeFits`, a constructor): `codeStep`, and the entry block
    claims nothing. -/
def Transfer.code : Transfer := ⟨codeStep, fun _ => []⟩

/-- The claim before statement `k` of a block, by the transfer `T`. -/
def factsTakeT (T : Transfer) (R : Hint) (blk : HBlock) (k : Nat) : Facts :=
  (blk.body.take k).foldl T.step ⟨R.get blk.id, []⟩

/-- The claim at the end of a block, by the transfer `T`. -/
def exitFactsT (T : Transfer) (R : Hint) (blk : HBlock) : Facts := factsTakeT T R blk blk.body.length

/-- The claim before statement `k` of a block. -/
def factsTake (R : Hint) (blk : HBlock) (k : Nat) : Facts := factsTakeT .int R blk k

/-- The claim at the end of a block. -/
def exitFacts (R : Hint) (blk : HBlock) : Facts := exitFactsT .int R blk

/-- `v = and x m` or `v = and m x` with `m` a low mask (an immediate of 256 bits): `(v, x, m)`. -/
def maskOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm 256 m)) => if isLowMask m then some (v, x, m) else none
  | [(v, _)], .base (.bin .and (.imm 256 m) (.var x)) => if isLowMask m then some (v, x, m) else none
  | _, _ => none

/-- The facts say `x` is below the mask: `and x m` is `x`. -/
def maskRedundant (F : Facts) (x : Nat) (m : Nat) : Bool := (F.opIv (.var x)).any (·.hi ≤ m)

/-- `v = and x m` or `v = and m x` with `m` the full mask `2 ^ w - 1` of its width `w`, or `v = add x 0`, `v = add 0 x` or
    `v = sub x 0` with an immediate zero of any width: `(v, x)`.  It is `x` where `x` fits its kind (`stepInst_fitId`); for any
    other operand the widths differ, and the statement is stuck.  `sub 0 x` is no identity (`H.ptrBin` has no pointer for it). -/
def fitIdOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm w m)) => if 0 < w ∧ m + 1 = 2 ^ w then some (v, x) else none
  | [(v, _)], .base (.bin .and (.imm w m) (.var x)) => if 0 < w ∧ m + 1 = 2 ^ w then some (v, x) else none
  | [(v, _)], .base (.bin .add (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .add (.imm _ 0) (.var x)) => some (v, x)
  | [(v, _)], .base (.bin .sub (.var x) (.imm _ 0)) => some (v, x)
  | _, _ => none

/-- The blocks that end in an edge to each block, in one pass over the blocks: `predsOf` of each (`predMap_find`). -/
def predMap (f : HFunc) : Steps.NatMap (List HBlock) :=
  f.blocks.foldr (fun p m => p.term.succs.eraseDups.foldl (fun m s => m.insert s (p :: (m.find? s).getD [])) m) .empty

/-- The facts at the end of `blk` from the claims `claims` at its entry. -/
def exitFrom (T : Transfer) (claims : List (Nat × Iv)) (blk : HBlock) : Facts := blk.body.foldl T.step ⟨claims, []⟩

/-- Same as `hintOkT`, taking an explicit reachability map `reach` instead of computing `f.dom.reach`. -/
def hintOkTW (T : Transfer) (f : HFunc) (reach : Steps.NatMap Unit) (R : Hint) : Bool :=
  let P := predMap f
  let M := Steps.NatMap.ofList R
  f.blocks.all fun blk =>
    let c := (M.find? blk.id).getD []
    ((f.blocks.head?.map (·.id)) != some blk.id || Facts.impliesIv (T.entry f) c) &&
    decide ((blk.phis.map (·.dst)).Nodup) &&
    ((P.find? blk.id).getD []).all fun p =>
      (reach.find? p.id).isNone ||
        Facts.impliesIv (enterFacts (edgeFacts (exitFrom T ((M.find? p.id).getD []) p) p.term blk.id) blk p.id) c

/-- The claims are inductive by the transfer `T`: the entry block claims what `T.entry` implies, and each reachable predecessor's
    claim, along its edge and through the phis, gives the claim of the block.  The predecessors and the claims are looked up in maps
    (`predMap`, `NatMap.ofList`), each built once; `hintOkT_blk` is the check of a block in the terms of `predsOf` and `Hint.get`. -/
def hintOkT (T : Transfer) (f : HFunc) (R : Hint) : Bool :=
  hintOkTW T f f.dom.reach R

/-- Fast `hintOkT` using precomputed `reach` and `P`, caching `exitFrom` once per reachable predecessor that feeds a non-empty claim,
    skipping blocks with no claims, and checking implication with `Facts.impliesIvM` (`hintOkT_of_hintOkWith`). -/
def hintOkWith (T : Transfer) (f : HFunc) (reach : Steps.NatMap Unit) (P : Steps.NatMap (List HBlock)) (R : Hint) : Bool :=
  match R with
  | [] => f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  | _ =>
    let M := Steps.NatMap.ofList R
    let headId := f.blocks.head?.map (·.id)
    let entry := T.entry f
    let exits : Steps.NatMap Facts :=
      f.blocks.foldr (fun p acc =>
        if (reach.find? p.id).isSome && p.term.succs.any (fun s => !((M.find? s).getD []).isEmpty) then
          acc.insert p.id (exitFrom T ((M.find? p.id).getD []) p)
        else acc) .empty
    f.blocks.all fun blk =>
      let c := (M.find? blk.id).getD []
      decide ((blk.phis.map (·.dst)).Nodup) &&
      (c.isEmpty ||
        ((headId != some blk.id || Facts.impliesIvM entry c) &&
        ((P.find? blk.id).getD []).all fun p =>
          (reach.find? p.id).isNone ||
            match exits.find? p.id with
            | some F => Facts.impliesIvM (enterFacts (edgeFacts F p.term blk.id) blk p.id) c
            | none => false))

/-- A map-backed statement transfer taking the block's branch condition target `Option Nat`, current `FactsM`, and statement. -/
abbrev StepM := Option Nat → FactsM → HStmt → FactsM

/-- Map-backed `exitFrom` (`exitFromM_equiv`). -/
def exitFromM (sm : StepM) (claims : List (Nat × Iv)) (blk : HBlock) : FactsM :=
  blk.body.foldl (sm (brVar blk.term)) (FactsM.ofList claims)

/-- Fast `hintOkT` using map-backed `exitFromM`, `edgeFactsM`, and `impliesEnterM` (`hintOkT_of_hintOkWithM`). -/
def hintOkWithM (sm : StepM) (T : Transfer) (f : HFunc) (reach : Steps.NatMap Unit)
    (P : Steps.NatMap (List HBlock)) (R : Hint) : Bool :=
  match R with
  | [] => f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  | _ =>
    let M := Steps.NatMap.ofList R
    let headId := f.blocks.head?.map (·.id)
    let entry := T.entry f
    let exits : Steps.NatMap FactsM :=
      f.blocks.foldr (fun p acc =>
        if (reach.find? p.id).isSome && p.term.succs.any (fun s => !((M.find? s).getD []).isEmpty) then
          acc.insert p.id (exitFromM sm ((M.find? p.id).getD []) p)
        else acc) .empty
    f.blocks.all fun blk =>
      let c := (M.find? blk.id).getD []
      decide ((blk.phis.map (·.dst)).Nodup) &&
      (c.isEmpty ||
        ((headId != some blk.id || Facts.impliesIvM entry c) &&
        ((P.find? blk.id).getD []).all fun p =>
          (reach.find? p.id).isNone ||
            match exits.find? p.id with
            | some Fm => impliesEnterM (edgeFactsM Fm p.term blk.id) blk p.id c
            | none => false))

/-! ## Deciding comparisons (`RangeDecide`) -/

/-- The unsigned comparisons and `eq`, `ne` on intervals (`none` for the signed operations, and where the intervals do not
    decide it). -/
def Iv.decideU : CmpOp → Iv → Iv → Option Bool
  | .lt, a, b => if a.hi < b.lo then some true else if b.hi ≤ a.lo then some false else none
  | .gt, a, b => if b.hi < a.lo then some true else if a.hi ≤ b.lo then some false else none
  | .le, a, b => if a.hi ≤ b.lo then some true else if b.hi < a.lo then some false else none
  | .ge, a, b => if b.hi ≤ a.lo then some true else if a.hi < b.lo then some false else none
  | .eq, a, b =>
    if a.hi < b.lo ∨ b.hi < a.lo then some false
    else if a.lo = a.hi ∧ b.lo = b.hi ∧ a.lo = b.lo then some true else none
  | .ne, a, b =>
    if a.hi < b.lo ∨ b.hi < a.lo then some true
    else if a.lo = a.hi ∧ b.lo = b.hi ∧ a.lo = b.lo then some false else none
  | _, _, _ => none

/-- The unsigned comparison a signed one agrees with where both operands are below `2 ^ 255`. -/
def unsignedCmp : CmpOp → CmpOp
  | .slt => .lt
  | .sgt => .gt
  | .sle => .le
  | .sge => .ge
  | op => op

/-- The decision of the comparison `op` on operands in the intervals `a` and `b` (`none`: the intervals do not decide it).
    Where both are below `2 ^ 255` a signed comparison is its unsigned counterpart. -/
def Iv.decideCmp (op : CmpOp) (a b : Iv) : Option Bool :=
  if a.hi < 2 ^ 255 ∧ b.hi < 2 ^ 255 then Iv.decideU (unsignedCmp op) a b else Iv.decideU op a b

/-- The comparison `op a b` is decided by the intervals of its operands. -/
def Facts.decideCmp (F : Facts) (op : CmpOp) (a b : Operand) : Option Bool :=
  match F.opIv a, F.opIv b with
  | some ia, some ib => Iv.decideCmp op ia ib
  | _, _ => none

/-- `is_zero a` is decided by the interval of `a`: zero when the interval is the point 0, nonzero when it excludes it. -/
def Facts.decideIsZero (F : Facts) (a : Operand) : Option Bool :=
  match F.opIv a with
  | some i => if i.hi = 0 then some true else if 0 < i.lo then some false else none
  | none => none

/-- The value of the comparison `k` that the claims `F` give, if they give one. -/
def decideCond (F : Facts) : Cond → Option Bool
  | .cmp _ op a b => F.decideCmp op a b
  | .isZero _ a => F.decideIsZero a

/-- The value of the comparison `v` that the claims `F` before the statement `s` give, if `s` makes that comparison and its operands'
    intervals decide it. -/
def decidedBy (F : Facts) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, resultCond F s with
  | [(v', _)], some k => if v' == v then decideCond (stepFacts F s) k else none
  | _, _ => none

/-- `Facts.decideCmp` reading operand intervals from `FactsM`. -/
def FactsM.decideCmp (M : FactsM) (op : CmpOp) (a b : Operand) : Option Bool :=
  match M.opIv a, M.opIv b with
  | some ia, some ib => Iv.decideCmp op ia ib
  | _, _ => none

/-- `Facts.decideIsZero` reading operand intervals from `FactsM`. -/
def FactsM.decideIsZero (M : FactsM) (a : Operand) : Option Bool :=
  match M.opIv a with
  | some i => if i.hi = 0 then some true else if 0 < i.lo then some false else none
  | none => none

/-- `decideCond` reading operand intervals from `FactsM`. -/
def decideCondM (M : FactsM) : Cond → Option Bool
  | .cmp _ op a b => M.decideCmp op a b
  | .isZero _ a => M.decideIsZero a

/-- Map-backed `decidedBy` (`decidedByM_eq`). -/
def decidedByM (M : FactsM) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, resultCondM M s with
  | [(v', _)], some k => if v' == v then decideCondM (stepFactsM none M s) k else none
  | _, _ => none

/-! ## Word claims (`RangeWord`) -/

/-- A type whose values are scalars of 256 bits: `i256`, a pointer type, an object reference (`Val.fitsIn`: an integer of 256 bits or
    a pointer). -/
def _root_.Fe.Sonatina.Ty.word256 : Ty → Bool
  | .int n => n == 256
  | .ptr _ => true
  | .objRef _ => true
  | _ => false

/-- The results of a statement of the results `ds` whose whole word is claimed: each every declaration of whose id is at a 256-bit
    type (`H.bindVals` typed it). -/
def wtops (ds : List (Nat × Ty)) : List (Nat × Iv) :=
  ds.filterMap fun d => if ds.all (fun q => q.1 != d.1 || q.2.word256) then some (d.1, Iv.word) else none

/-- The claims after the statement `s` about the words: the integer transfer (`stepFacts`); a single result bound at a 256-bit type
    that no rule bounds has the whole word, and so has each result of a statement of several results (a call's three, `ovf`'s two)
    every declaration of whose id is at a 256-bit type (`wtops`). -/
def wstep (F : Facts) (s : HStmt) : Facts :=
  match s.dsts with
  | [(v, ty)] => if (resultIv F s).isNone && ty.word256 then (stepFacts F s).setIv (.var v) Iv.word else stepFacts F s
  | ds => (wtops ds).foldr (fun p G => G.setIv (.var p.1) p.2) (stepFacts F s)

/-- The entry block claims the whole word for a parameter every declaration of whose id is at a 256-bit type (`H.bindVals` typed
    it). -/
def wentry (f : HFunc) : List (Nat × Iv) :=
  f.params.filterMap fun p => if f.params.all (fun q => q.1 != p.1 || q.2.word256) then some (p.1, Iv.word) else none

/-- The claims about the words: `wstep`, and the entry block claims `wentry`. -/
def Transfer.word : Transfer := ⟨wstep, wentry⟩

/-- The claims about the words before statement `k` of a block. -/
def factsTakeW (R : Hint) (blk : HBlock) (k : Nat) : Facts := factsTakeT .word R blk k

def exitFactsW (R : Hint) (blk : HBlock) : Facts := exitFactsT .word R blk

/-- The claims about the words are inductive. -/
def hintOkW (f : HFunc) (R : Hint) : Bool := hintOkT .word f R

/-- Map-backed `wstep` (`wstepM_sound`), avoiding redundant `resultIvM` evaluation. -/
def wstepM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match s.dsts with
  | [(v, ty)] =>
    let M1 := stepFactsM target M s
    if (M1.getIv v).isNone && ty.word256 then M1.setIv (.var v) Iv.word
    else M1
  | ds => (wtops ds).foldr (fun p G => G.setIv (.var p.1) p.2) (stepFactsM target M s)

/-! ## Guarded differences (`RangeGuard`) -/

/-- From the comparison `op a b` that took the value `pol`: `(x, y)` with `word y ≤ word x`. -/
def leOf (op : CmpOp) (a b : Nat) (pol : Bool) : Option (Nat × Nat) :=
  match op, pol with
  | .lt, false | .ge, true | .gt, true | .le, false => some (a, b)
  | .lt, true | .ge, false | .gt, false | .le, true => some (b, a)
  | _, _ => none

/-- The relation the branch of block `p` gives on its edge to `d`: `p` ends in `br c nz z` (`nz ≠ z`) and `c = op a b` is among
    the conditions of the word claims `RW` at the end of `p`. -/
def relAt (RW : Hint) (p : HBlock) (d : Nat) : Option (Nat × Nat) :=
  match p.term with
  | .base (.br (.var cv) nz z) =>
    if nz = z then none else
    match (exitFactsW RW p).cond.find? (·.dst == cv) with
    | some (.cmp _ op (.var a) (.var b)) => leOf op a b (d == nz)
    | _ => none
  | _ => none

/-- The relation `word y ≤ word x`, as `(x, y)`, on entering `t`: the one the branch of `t`'s unique predecessor gives, for a block
    that is not the entry block and whose phis define neither value. -/
def guardOf (f : HFunc) (RW : Hint) (t : HBlock) : Option (Nat × Nat) :=
  if f.blocks.head?.map (·.id) == some t.id then none else
  match predsOf f t.id with
  | [p] => (relAt RW p t.id).bind fun (x, y) =>
      if t.phis.any (fun φ => φ.dst == x || φ.dst == y) then none else some (x, y)
  | _ => none

/-- The relation (`rel = some (a, b)`: `word b ≤ word a`) and the integer claims of the guarded differences. -/
structure GFacts where
  rel : Option (Nat × Nat)
  iv : List (Nat × Iv)

/-- `x = sub a b` of two values: `(x, a, b)`. -/
def subOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(x, _)], .base (.bin .sub (.var a) (.var b)) => some (x, a, b)
  | _, _ => none

/-- The claim a statement adds: `x = sub a b` under the relation `word b ≤ word a` is in `[0, hi]` for `a`'s integer claim
    `[lo, hi]` in `F`, the integer claims before the statement. -/
def gnew (F : Facts) (G : GFacts) (s : HStmt) : List (Nat × Iv) :=
  match G.rel, subOf s with
  | some (a, b), some (x, a', b') =>
    if a' = a ∧ b' = b then ((F.opIv (.var a)).map fun ia => (x, (⟨0, ia.hi⟩ : Iv))).toList else []
  | _, _ => []

/-- The facts after the statement `s`: the relation while neither value is redefined, the new claim, and the claims of the values
    `s` does not define. -/
def gstep (F : Facts) (G : GFacts) (s : HStmt) : GFacts :=
  let ds := s.dsts.map (·.1)
  ⟨G.rel.bind (fun (a, b) => if ds.contains a || ds.contains b then none else some (a, b)),
    gnew F G s ++ G.iv.filter fun p => !ds.contains p.1⟩

/-- The integer claims by the transfer `T` and the facts of the guard before statement `k` of block `t`, in one pass. -/
def gTakeP (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) : Facts × GFacts :=
  (t.body.take k).foldl (fun FG s => (T.step FG.1 s, gstep FG.1 FG.2 s)) (⟨R.get t.id, []⟩, ⟨guardOf f RW t, []⟩)

/-- The facts of the guard before statement `k` of block `t`, beside the integer claims by the transfer `T`. -/
def gTake (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) : GFacts := (gTakeP T f R RW t k).2

/-- Step `(F, G)` across a statement, feeding guarded-difference intervals (`gnew`) immediately
    into `F` so subsequent comparisons on the difference are recorded in `F.cond`. -/
def stepG (T : Transfer) (FG : Facts × GFacts) (s : HStmt) : Facts × GFacts :=
  let F₁ := T.step FG.1 s
  let G₁ := gstep FG.1 FG.2 s
  let F₂ := (gnew FG.1 FG.2 s).foldl (fun F p => F.setIv (.var p.1) p.2) F₁
  (F₂, G₁)

/-- Guard-enriched facts `(F, G)` before statement `k` of block `t`. -/
def takeG (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) : Facts × GFacts :=
  (t.body.take k).foldl (stepG T) (⟨R.get t.id, []⟩, ⟨guardOf f RW t, []⟩)

/-- Exit facts of block `p` with guarded differences fed into `F` at each statement (`takeG`). -/
def exitFactsG (T : Transfer) (f : HFunc) (R RW : Hint) (p : HBlock) : Facts :=
  (takeG T f R RW p p.body.length).1

/-- Guard-aware inductiveness of integer claims `R` given verified word claims `RW`: like `hintOkT`,
    using `exitFactsG` at block exits so guarded differences propagate across blocks. -/
def hintOkG (T : Transfer) (f : HFunc) (R RW : Hint) : Bool :=
  let P := predMap f
  let M := Steps.NatMap.ofList R
  let reach := f.dom.reach
  f.blocks.all fun blk =>
    let c := (M.find? blk.id).getD []
    ((f.blocks.head?.map (·.id)) != some blk.id || Facts.impliesIv (T.entry f) c) &&
    decide ((blk.phis.map (·.dst)).Nodup) &&
    ((P.find? blk.id).getD []).all fun p =>
      (reach.find? p.id).isNone ||
        Facts.impliesIv (enterFacts (edgeFacts (exitFactsG T f R RW p) p.term blk.id) blk p.id) c

/-- Exit facts of block `p` from explicit entry claims `claims` and precomputed guards `gs`. -/
def exitFromG (T : Transfer) (claims : List (Nat × Iv)) (gs : Option (Nat × Nat)) (p : HBlock) : Facts :=
  (p.body.foldl (stepG T) (⟨claims, []⟩, ⟨gs, []⟩)).1

end Fe.Sonatina.Cfg.RangeH
