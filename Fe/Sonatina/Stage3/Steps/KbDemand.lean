import Fe.Sonatina.Cfg.DemandRel
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.ScalarCanon
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Cfg.RelValid

/-!
# The demand rounds of `known_bits_simplify` (`s3/demand`)

In a demand round, `known_bits_simplify` removes masks `v = and x m` whose result's uses read only bits inside `m`, and makes
those uses read `x` (`simplify_copy_when_only_undemanded_bits_change`).  `v` and `x` differ, so this is no alias: the uses agree
only on the bits they read.  `checkFunc f₁ f₂` is two hops:

* `mapFunc L f₁` (**hop D**, `demandSim`): the uses of each removed mask `v ↦ t` read `t`.  The output's environment agrees with
  the input's, value by value, on the bits `D y` the uses of `y` read (`DemandRel.AgreeOn`: equality where every bit is read, the
  words otherwise), at the same state.  `D` is derived by the checker (`deriveDemand`, a backward least fixpoint, not trusted) and
  checked inductive (`usesOk`): each use reads within the demand of its operand, by the reads of its instruction (`readBits`:
  Sonatina's `demand2`/`demand1` for the operations of `i256` words, the bits of the width for `trunc`/`zext`, the low byte of an
  `evm_mstore8`'s value, the demand of the phi for its operands, every bit for any other use); each removed mask's demand is within
  its mask, along the chain of masks to `t` (`reachB`).  The simulation is `Sim` at block states with the same state and agreeing
  environments (`Q`), as `RenameDef`'s; the input's masks are read where they are used through `DefFacts.DefPoint` of `maskSpec`.
  A function's arguments and results, a call's arguments and every terminator read every bit, so the conclusion is `FuncSimV`.
* the removal of the dead masks (**hop B**) is `AdceH.checkFunc`.

The record's `demanded_bits` is not read: it gives no demand to pointer-typed values, which `ptr_to_int`, `gep`, memory addresses
and calls read fully, so it is not inductive for this transfer.
-/

namespace Fe.Sonatina.Stage3.Place.KbDemand

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.DemandRel
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Steps.Schemas (W Agree lowMask Op1 Op2 demand1 demand2)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapBlock mapFunc)
open Fe.Sonatina.Stage3.Place.DefFacts

/-- Every bit of a word. -/
local notation "MW" => Fe.Sonatina.Steps.Schemas.M

/-! ## What a statement reads -/

/-- The declared width of a value (0 if `f` declares none). -/
def widthOf (f : HFunc) (y : Nat) : Nat := ((f.decls.lookup y).map Ty.bits).getD 0

/-- A 256-bit operand in range: a value declared at 256 bits, or an immediate of 256 bits below `2 ^ 256`. -/
def op256 (f : HFunc) : Operand → Bool
  | .var y => widthOf f y == 256
  | .imm w n => w == 256 && decide (n < W)

/-- An immediate's word. -/
def immOf : Operand → Option Nat
  | .imm _ n => some n
  | .var _ => none

/-- The machine operation of a binary operation of `i256` words (the inverse of `Op2.binOp?`). -/
def binOp2? : BinOp → Option Op2
  | .add => some .add | .sub => some .sub | .mul => some .mul | .evmUdiv => some .udiv | .evmSdiv => some .sdiv
  | .evmUmod => some .umod | .evmSmod => some .smod | .evmExp => some .exp | .shl => some .shl | .shr => some .shr
  | .sar => some .sar | .and => some .and | .or => some .or | .xor => some .xor | .evmByte => some .byte
  | .evmSignExtend => some .signextend
  | _ => none

theorem binOp2?_spec {op : BinOp} {o : Op2} (h : binOp2? op = some o) : o.binOp? = some op := by
  cases op <;> simp only [binOp2?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The statements whose operands may be read short of every bit. -/
inductive Shape where
  /-- Every operand read fully. -/
  | full
  /-- A binary operation of `i256` words, machine operation `o`: `demand2`. -/
  | bin (op : BinOp) (o : Op2) (a b : Operand)
  /-- A comparison whose result is not demanded: nothing. -/
  | cmpZ (cop : CmpOp) (a b : Operand)
  /-- `is_zero` whose result is not demanded: nothing. -/
  | isZeroZ (a : Operand)
  /-- `not` of an `i256` word: `demand1`. -/
  | not (a : Operand)
  /-- `trunc` or `zext` to an integer type: the bits of its width. -/
  | cast (op : CastOp) (a : Operand) (ty : Ty)
  /-- `evm_mstore8`: the address fully, the low byte of the value. -/
  | mstore8 (p v : Operand)

/-- The shape of statement `s` when `d` is demanded of its result. -/
def shapeOf (f : HFunc) (s : HStmt) (d : Nat) : Shape :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match binOp2? op with
    | some o => if op256 f a && op256 f b then .bin op o a b else .full
    | none => .full
  | [_], .base (.cmp cop a b) => if d &&& MW == 0 then .cmpZ cop a b else .full
  | [_], .base (.isZero a) => if d &&& MW == 0 then .isZeroZ a else .full
  | [_], .base (.not a) => if op256 f a then .not a else .full
  | [_], .base (.cast .trunc a ty) => if Ty.value ty then .cast .trunc a ty else .full
  | [_], .base (.cast .zext a ty) => if Ty.value ty then .cast .zext a ty else .full
  | [], .base (.evm .mstore8 [p, v]) => .mstore8 p v
  | _, _ => .full

/-- The bits each operand of `s` is read at, in the order of `s.inst.ops`. -/
def Shape.reads (s : HStmt) (d : Nat) : Shape → List Nat
  | .full => s.inst.ops.map fun _ => MW
  | .bin _ o a _ => [(demand2 o (immOf a) d).1, (demand2 o (immOf a) d).2]
  | .cmpZ .. => [0, 0]
  | .isZeroZ _ => [0]
  | .not _ => [demand1 .not d]
  | .cast _ _ ty => [d &&& lowMask ty.bits]
  | .mstore8 .. => [MW, 255]

/-- The bits statement `s` reads of its operands when `d` is demanded of its result. -/
def readBits (f : HFunc) (s : HStmt) (d : Nat) : List Nat := (shapeOf f s d).reads s d

/-- The declared width of a value from a precomputed type map `T`. -/
def widthOfM (T : Steps.NatMap Ty) (y : Nat) : Nat := ((T.find? y).map Ty.bits).getD 0

/-- A 256-bit operand in range, using a precomputed type map `T`. -/
def op256M (T : Steps.NatMap Ty) : Operand → Bool
  | .var y => widthOfM T y == 256
  | .imm w n => w == 256 && decide (n < W)

theorem op256M_eq (f : HFunc) (o : Operand) : op256M f.tyMap o = op256 f o := by
  cases o <;> simp [op256M, op256, widthOfM, widthOf, HFunc.tyMap_find?]

/-- `shapeOf` using a precomputed type map `T`. -/
def shapeOfM (T : Steps.NatMap Ty) (s : HStmt) (d : Nat) : Shape :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match binOp2? op with
    | some o => if op256M T a && op256M T b then .bin op o a b else .full
    | none => .full
  | [_], .base (.cmp cop a b) => if d &&& MW == 0 then .cmpZ cop a b else .full
  | [_], .base (.isZero a) => if d &&& MW == 0 then .isZeroZ a else .full
  | [_], .base (.not a) => if op256M T a then .not a else .full
  | [_], .base (.cast .trunc a ty) => if Ty.value ty then .cast .trunc a ty else .full
  | [_], .base (.cast .zext a ty) => if Ty.value ty then .cast .zext a ty else .full
  | [], .base (.evm .mstore8 [p, v]) => .mstore8 p v
  | _, _ => .full

/-- `readBits` using a precomputed type map `T`. -/
def readBitsM (T : Steps.NatMap Ty) (s : HStmt) (d : Nat) : List Nat := (shapeOfM T s d).reads s d

theorem readBitsM_eq (f : HFunc) (s : HStmt) (d : Nat) : readBitsM f.tyMap s d = readBits f s d := by
  have hsh : shapeOfM f.tyMap s d = shapeOf f s d := by
    unfold shapeOfM shapeOf
    rcases s with ⟨ds, i⟩
    cases ds with
    | nil => cases i <;> simp [op256M_eq]
    | cons _ tl =>
      cases tl with
      | nil => cases i <;> simp [op256M_eq]
      | cons _ _ => rfl
  simp [readBitsM, readBits, hsh]

/-- The demand of the result of a statement with one result (`0` for any other: what it reads does not depend on it). -/
def resDemand (D : Nat → Nat) (s : HStmt) : Nat :=
  match s.dsts with
  | [(r, _)] => D r
  | _ => 0

/-! ## The demand: derived, and checked inductive -/

/-- `a ⊆ b` as masks. -/
def subB (a b : Nat) : Bool := a &&& b == a

/-- The demand of a value in a map (`0` if it has none). -/
def getD (Dm : Steps.NatMap Nat) (y : Nat) : Nat := (Dm.find? y).getD 0

/-- The map with the demand of `y` grown by `r`, plus whether it changed. -/
def grow (st : Steps.NatMap Nat × Bool) (y r : Nat) : Steps.NatMap Nat × Bool :=
  let old := getD st.1 y
  let nw := old ||| r
  if nw == old then st else (st.1.insert y nw, true)

/-- One backward round over the function: every use grows its operand's demand by what it reads. -/
def round (T : Steps.NatMap Ty) (f : HFunc) (Dm : Steps.NatMap Nat) : Steps.NatMap Nat × Bool :=
  f.blocks.reverse.foldl (fun st b =>
    let st := b.term.ops.foldl (fun st o => match o with
      | .var y => grow st y MW
      | .imm .. => st) st
    let st := b.body.reverse.foldl (fun st s =>
      ((readBitsM T s (resDemand (getD st.1) s)).zip s.inst.ops).foldl (fun st (r, o) => match o with
        | .var y => grow st y r
        | .imm .. => st) st) st
    b.phis.foldl (fun st φ => φ.incoming.foldl (fun st (o, _) => match o with
      | .var y => grow st y (getD st.1 φ.dst)
      | .imm .. => st) st) st) (Dm, false)

/-- The least demand, by rounds to a fixpoint (at most `n`); not trusted: `usesOk` checks it. -/
def deriveLoop (T : Steps.NatMap Ty) (f : HFunc) : Nat → Steps.NatMap Nat → Steps.NatMap Nat
  | 0, Dm => Dm
  | n + 1, Dm =>
    match round T f Dm with
    | (Dm', true) => deriveLoop T f n Dm'
    | (Dm', false) => Dm'

/-- One backward round over pre-reversed blocks and bodies: every use grows its operand's demand by what it reads. -/
private def roundRev (T : Steps.NatMap Ty) (rblocks : List (HBlock × List HStmt)) (Dm : Steps.NatMap Nat) :
    Steps.NatMap Nat × Bool :=
  rblocks.foldl (fun st (b, rbody) =>
    let st := b.term.ops.foldl (fun st o => match o with
      | .var y => grow st y MW
      | .imm .. => st) st
    let st := rbody.foldl (fun st s =>
      ((readBitsM T s (resDemand (getD st.1) s)).zip s.inst.ops).foldl (fun st (r, o) => match o with
        | .var y => grow st y r
        | .imm .. => st) st) st
    b.phis.foldl (fun st φ => φ.incoming.foldl (fun st (o, _) => match o with
      | .var y => grow st y (getD st.1 φ.dst)
      | .imm .. => st) st) st) (Dm, false)

/-- Fixpoint loop over pre-reversed blocks and bodies. -/
private def deriveLoopRev (T : Steps.NatMap Ty) (rblocks : List (HBlock × List HStmt)) :
    Nat → Steps.NatMap Nat → Steps.NatMap Nat
  | 0, Dm => Dm
  | n + 1, Dm =>
    match roundRev T rblocks Dm with
    | (Dm', true) => deriveLoopRev T rblocks n Dm'
    | (Dm', false) => Dm'

def deriveDemand (f : HFunc) : Steps.NatMap Nat :=
  let rblocks := f.blocks.reverse.map fun b => (b, b.body.reverse)
  deriveLoopRev f.tyMap rblocks 256 .empty

/-- Each use reads within the demand of its operand: a statement's (`readBits` at the demand of its result), a phi's (the phi's
    demand), a terminator's (every bit). -/
def usesOk (f : HFunc) (D : Nat → Nat) : Bool :=
  let T := f.tyMap
  f.blocks.all fun b =>
    (b.phis.all fun φ => φ.incoming.all fun (o, _) => match o with
      | .var y => subB (D φ.dst) (D y)
      | .imm .. => true) &&
    (b.body.all fun s => ((readBitsM T s (resDemand D s)).zip s.inst.ops).all fun (r, o) => match o with
      | .var y => subB r (D y)
      | .imm .. => true) &&
    (b.term.ops.all fun o => match o with
      | .var y => subB MW (D y)
      | .imm .. => true)

/-! ## The removed masks -/

/-- `v = and x m` or `v = and m x`, `m` an immediate of 256 bits below `2 ^ 256`: `(v, x, m)`. -/
def maskDef? (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm 256 m)) => if m < W then some (v, x, m) else none
  | [(v, _)], .base (.bin .and (.imm 256 m) (.var x)) => if m < W then some (v, x, m) else none
  | _, _ => none

/-- The mask statement of `f` that defines `v`. -/
def maskOf? (f : HFunc) (v : Nat) : Option (Nat × Nat) :=
  f.blocks.findSome? fun b => b.body.findSome? fun s =>
    (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none

/-- `v` reaches `t` through masks, each with its demand within its mask (at most `n` masks). -/
def reachB (f : HFunc) (D : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, t => match maskOf? f v with
    | some (x, m) => subB (D v) m && (x == t || reachB f D n x t)
    | none => false

/-- Precomputed map from mask destination variable to `(x, m)` for `maskDef?` statements in `f`. -/
private def maskMapOf (f : HFunc) : Steps.NatMap (Nat × Nat) :=
  Steps.NatMap.ofList (f.blocks.flatMap fun b => b.body.filterMap fun s =>
    (maskDef? s).map fun (v, x, m) => (v, (x, m)))

private theorem findSome_body_eq_lookup : ∀ (ss : List HStmt) (v : Nat),
    (ss.findSome? fun s => (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none) =
      (ss.filterMap fun s => (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v
  | [], _ => rfl
  | s :: ss, v => by
    cases hm : maskDef? s with
    | none =>
      simp only [List.findSome?_cons, List.filterMap_cons, hm, Option.bind_none, Option.map_none]
      exact findSome_body_eq_lookup ss v
    | some p =>
      rcases p with ⟨v', x, m⟩
      simp only [List.findSome?_cons, List.filterMap_cons, hm, Option.bind_some, Option.map_some, List.lookup_cons]
      by_cases hv : v' = v
      · subst hv; simp
      · have h1 : (v' == v) = false := beq_false_of_ne hv
        have h2 : (v == v') = false := beq_false_of_ne (Ne.symm hv)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact findSome_body_eq_lookup ss v

private theorem lookup_append_eq {α : Type} : ∀ (l₁ l₂ : List (Nat × α)) (v : Nat),
    (l₁ ++ l₂).lookup v = (l₁.lookup v).or (l₂.lookup v)
  | [], l₂, v => by simp
  | (k, a) :: l₁, l₂, v => by
    simp only [List.cons_append, List.lookup_cons]
    cases (v == k)
    · exact lookup_append_eq l₁ l₂ v
    · rfl

private theorem findSome_blocks_eq_lookup : ∀ (bs : List HBlock) (v : Nat),
    (bs.findSome? fun b => b.body.findSome? fun s =>
        (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none) =
      (bs.flatMap fun b => b.body.filterMap fun s =>
        (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v
  | [], _ => rfl
  | b :: bs, v => by
    rw [List.findSome?_cons, List.flatMap_cons, lookup_append_eq, findSome_body_eq_lookup]
    cases (b.body.filterMap fun s => (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v with
    | none => simp only [Option.none_or]; exact findSome_blocks_eq_lookup bs v
    | some p => rfl

private theorem maskMapOf_find? (f : HFunc) (v : Nat) : (maskMapOf f).find? v = maskOf? f v := by
  rw [maskMapOf, Steps.NatMap.find?_ofList, ← findSome_blocks_eq_lookup]
  rfl

/-- `reachB` backed by precomputed `maskMap`. -/
private def reachBM (M : Steps.NatMap (Nat × Nat)) (D : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, t => match M.find? v with
    | some (x, m) => subB (D v) m && (x == t || reachBM M D n x t)
    | none => false

private theorem reachBM_eq (f : HFunc) (D : Nat → Nat) : ∀ n v t, reachBM (maskMapOf f) D n v t = reachB f D n v t
  | 0, _, _ => rfl
  | n + 1, v, t => by
    simp only [reachBM, reachB, maskMapOf_find?]
    cases maskOf? f v with
    | none => rfl
    | some p => simp only [reachBM_eq]

/-- The check of the demand and of the removed masks `L`. -/
def demandOk (f : HFunc) (Dm : Steps.NatMap Nat) (L : List (Nat × Operand)) : Bool :=
  let M := maskMapOf f
  usesOk f (getD Dm) && L.all fun (v, t) => match t with
    | .var t => reachBM M (getD Dm) L.length v t
    | .imm .. => false

/-- The masks of `f₁` that `f₂` no longer defines, each to the end of its chain of such masks (not trusted). -/
def demandAliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let ids₂ := f₂.idSet
  let D : List (Nat × Nat) := f₁.blocks.flatMap fun b => b.body.filterMap fun s =>
    (maskDef? s).bind fun (v, x, _) => if inSet ids₂ v then none else some (v, x)
  let Dm := Steps.NatMap.ofList D
  let rec final : Nat → Nat → Nat
    | 0, x => x
    | n + 1, x => match Dm.find? x with
      | some y => final n y
      | none => x
  D.map fun (v, x) => (v, .var (final D.length x))



/-! ## What the check gives -/

theorem subB_spec {a b : Nat} (h : subB a b = true) : a &&& b = a := by simpa [subB] using h

/-- The shape of a statement, read back. -/
theorem shapeOf_bin {f : HFunc} {s : HStmt} {d : Nat} {op : BinOp} {o : Op2} {a b : Operand}
    (h : shapeOf f s d = .bin op o a b) : (∃ r, s.dsts = [r]) ∧ s.inst = .base (.bin op a b) ∧ binOp2? op = some o ∧
      op256 f a = true ∧ op256 f b = true := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem shapeOf_cmpZ {f : HFunc} {s : HStmt} {d : Nat} {cop : CmpOp} {a b : Operand}
    (h : shapeOf f s d = .cmpZ cop a b) : (∃ r, s.dsts = [r]) ∧ s.inst = .base (.cmp cop a b) ∧ d &&& MW = 0 := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem shapeOf_isZeroZ {f : HFunc} {s : HStmt} {d : Nat} {a : Operand}
    (h : shapeOf f s d = .isZeroZ a) : (∃ r, s.dsts = [r]) ∧ s.inst = .base (.isZero a) ∧ d &&& MW = 0 := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem shapeOf_not {f : HFunc} {s : HStmt} {d : Nat} {a : Operand}
    (h : shapeOf f s d = .not a) : (∃ r, s.dsts = [r]) ∧ s.inst = .base (.not a) ∧ op256 f a = true := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem shapeOf_cast {f : HFunc} {s : HStmt} {d : Nat} {op : CastOp} {a : Operand} {ty : Ty}
    (h : shapeOf f s d = .cast op a ty) :
    (∃ r, s.dsts = [r]) ∧ s.inst = .base (.cast op a ty) ∧ (op = .trunc ∨ op = .zext) ∧ Ty.value ty = true := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem shapeOf_mstore8 {f : HFunc} {s : HStmt} {d : Nat} {p v : Operand}
    (h : shapeOf f s d = .mstore8 p v) : s.dsts = [] ∧ s.inst = .base (.evm .mstore8 [p, v]) := by
  unfold shapeOf at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem readBits_length (f : HFunc) (s : HStmt) (d : Nat) : (readBits f s d).length = s.inst.ops.length := by
  unfold readBits
  cases hsh : shapeOf f s d with
  | full => simp [Shape.reads]
  | bin op o a b => obtain ⟨-, hi, -⟩ := shapeOf_bin hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]
  | cmpZ cop a b => obtain ⟨-, hi, -⟩ := shapeOf_cmpZ hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]
  | isZeroZ a => obtain ⟨-, hi, -⟩ := shapeOf_isZeroZ hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]
  | not a => obtain ⟨-, hi, -⟩ := shapeOf_not hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]
  | cast op a ty => obtain ⟨-, hi, -⟩ := shapeOf_cast hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]
  | mstore8 p v => obtain ⟨-, hi⟩ := shapeOf_mstore8 hsh; simp [Shape.reads, hi, HInst.ops, Inst.args]

/-- The uses of `f` read within the demand `D`. -/
structure UsesWf (f : HFunc) (D : Nat → Nat) : Prop where
  stmt : ∀ b ∈ f.blocks, ∀ s ∈ b.body, ∀ i y, s.inst.ops[i]? = some (.var y) →
    (readBits f s (resDemand D s)).getD i MW &&& D y = (readBits f s (resDemand D s)).getD i MW
  phi : ∀ b ∈ f.blocks, ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ y, q.1 = .var y → D φ.dst &&& D y = D φ.dst
  term : ∀ b ∈ f.blocks, ∀ y, Operand.var y ∈ b.term.ops → MW &&& D y = MW

theorem usesOk_sound {f : HFunc} {D : Nat → Nat} (h : usesOk f D = true) : UsesWf f D := by
  unfold usesOk at h
  simp only [readBitsM_eq] at h
  rw [List.all_eq_true] at h
  refine ⟨fun b hb s hs i y hi => ?_, fun b hb φ hφ q hq y hy => ?_, fun b hb y hy => ?_⟩
  · have h1 := h b hb
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.1.2 s hs
    have hlen := readBits_length f s (resDemand D s)
    have hilt : i < s.inst.ops.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨r, hr⟩ : ∃ r, (readBits f s (resDemand D s))[i]? = some r :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hmem : (r, Operand.var y) ∈ (readBits f s (resDemand D s)).zip s.inst.ops := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hr, hi⟩⟩
    have := subB_spec (h2 _ hmem)
    rw [List.getD_eq_getElem?_getD, hr, Option.getD_some]
    exact this
  · have h1 := h b hb
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.1.1 φ hφ q hq
    rw [hy] at this
    exact subB_spec this
  · have h1 := h b hb
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    exact subB_spec (h1.2 _ hy)

theorem maskDef?_spec {s : HStmt} {v x m : Nat} (h : maskDef? s = some (v, x, m)) :
    (∃ ty, s.dsts = [(v, ty)]) ∧ m < W ∧
      (s.inst = .base (.bin .and (.var x) (.imm 256 m)) ∨ s.inst = .base (.bin .and (.imm 256 m) (.var x))) := by
  rcases s with ⟨ds, i⟩
  unfold maskDef? at h
  split at h <;> (try split at h) <;> simp_all

theorem maskOf?_spec {f : HFunc} (hP : hPre f = true) {v x m : Nat} (h : maskOf? f v = some (x, m)) :
    ∃ (b : Nat) (blk : HBlock) (k : Nat) (s : HStmt), f.block? b = some blk ∧ blk.body[k]? = some s ∧
      maskDef? s = some (v, x, m) := by
  unfold maskOf? at h
  obtain ⟨blk, hblk, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  cases hm : maskDef? s with
  | none => simp [hm] at h
  | some t =>
    obtain ⟨v', x', m'⟩ := t
    simp only [hm, Option.bind_some] at h
    split at h
    · rename_i hv
      simp only [beq_iff_eq] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hv
      exact ⟨blk.id, blk, k, s, hblock?_of_mem hP hblk, hk, hm⟩
    · cases h

/-! ## The masks of the input, where they are used -/

/-- The value of a mask statement's instruction at an environment and a state. -/
def maskVal (e : HEnv) (st : H.State) : HInst → Option H.Val
  | .base (.bin .and a b) => (H.evalOp e a).bind fun x => (H.evalOp e b).bind fun y => binVal st .and x y
  | _ => none

theorem evalOp_agree_ids {e e' : HEnv} {o : Operand} (h : ∀ x ∈ o.ids, e'[x]? = e[x]?) : H.evalOp e' o = H.evalOp e o := by
  cases o with
  | var x => exact h x (by simp [Operand.ids])
  | imm _ _ => rfl

/-- The masks: a statement `v = and x m` gives `and` of the value of `x` and `m`, at the state it runs in and at every later one. -/
def maskSpec (c : H.Ctx) : DefSpec c where
  supp s := (maskDef? s).isSome
  val s e st := maskVal e st s.inst
  Q _ := True
  single h := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, x, m⟩ := t
    obtain ⟨⟨ty, hty⟩, -⟩ := maskDef?_spec ht
    exact ⟨v, ty, hty⟩
  run h _ hs := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, x, m⟩ := t
    obtain ⟨-, -, hi | hi⟩ := maskDef?_spec ht <;>
    · cases hs with
      | ok hst =>
        rw [hi] at hst
        obtain ⟨x', y', w, hx, -, hy, -, hw, rfl, -⟩ := ScalarCanon.stepInst_bin_ok.mp hst
        exact ⟨w, by simp [maskVal, hi, hx, hy, hw], rfl⟩
      | alloca hs' _ _ _ => rw [hi] at hs'; cases hs'
      | objAlloc hs' _ _ _ => rw [hi] at hs'; cases hs'
      | malloc hs' _ _ _ _ _ => rw [hi] at hs'; cases hs'
  agree h hops := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, x, m⟩ := t
    obtain ⟨-, -, hi | hi⟩ := maskDef?_spec ht <;>
    · rw [hi] at hops ⊢
      simp only [maskVal]
      rw [evalOp_agree_ids (hops _ (by simp [HInst.ops, Inst.args])),
        evalOp_agree_ids (hops _ (by simp [HInst.ops, Inst.args]))]
  stab h hV hext := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, x, m⟩ := t
    obtain ⟨-, -, hi | hi⟩ := maskDef?_spec ht <;>
    · rw [hi]
      simp only [maskVal]
      cases ha : H.evalOp _ _ with
      | none => rfl
      | some xa =>
        cases hb : H.evalOp _ _ with
        | none => rfl
        | some ya =>
          simp only [Option.bind_some]
          exact H.binVal_congr (word_stable hext rfl (evalOp_valid hV ha)) (word_stable hext rfl (evalOp_valid hV hb))

/-- Environments that agree, value by value, on the demand of each. -/
def EnvAgree (st : H.State) (D : Nat → Nat) (e' e : HEnv) : Prop :=
  ∀ y v, e[y]? = some v → ∃ v', e'[y]? = some v' ∧ AgreeOn st (D y) v' v

theorem binVal_scalar {op : BinOp} {x y r : H.Val} (h : binVal st op x y = some r) : x.isScalar = true := by
  cases x <;> cases y <;> simp_all [H.binVal, H.Val.isScalar, H.Val.bits]

/-- A mask statement reads its operand at least at the demand of its result (within a word). -/
theorem mask_reads {f : HFunc} {s : HStmt} {v x m : Nat} (h : maskDef? s = some (v, x, m)) {i : Nat}
    (hi : s.inst.ops[i]? = some (.var x)) (d : Nat) : (d &&& MW) &&& (readBits f s d).getD i MW = d &&& MW := by
  obtain ⟨⟨ty, hty⟩, hm, hinst | hinst⟩ := maskDef?_spec h
  all_goals
    have hfull : ∀ j, (d &&& MW) &&& (s.inst.ops.map fun _ => MW).getD j MW = d &&& MW := by
      intro j
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases s.inst.ops[j]? <;> simp [Nat.and_assoc]
    unfold readBits
    cases hsh : shapeOf f s d with
    | full => exact hfull i
    | bin op o a b =>
      obtain ⟨-, hi', ho, -⟩ := shapeOf_bin hsh
      rw [hinst] at hi'
      simp only [HInst.base.injEq, Inst.bin.injEq] at hi'
      obtain ⟨rfl, rfl, rfl⟩ := hi'
      simp only [binOp2?, Option.some.injEq] at ho
      subst ho
      rw [hinst] at hi
      simp only [HInst.ops, Inst.args] at hi
      simp only [Shape.reads, demand2, Steps.Schemas.demand2']
      by_cases h0 : d &&& MW = 0
      · simp [h0]
      · rcases i with _ | _ | i <;> simp_all
    | cmpZ _ _ _ => obtain ⟨-, hi', -⟩ := shapeOf_cmpZ hsh; rw [hinst] at hi'; cases hi'
    | isZeroZ _ => obtain ⟨-, hi', -⟩ := shapeOf_isZeroZ hsh; rw [hinst] at hi'; cases hi'
    | not _ => obtain ⟨-, hi', -⟩ := shapeOf_not hsh; rw [hinst] at hi'; cases hi'
    | cast _ _ _ => obtain ⟨-, hi', -⟩ := shapeOf_cast hsh; rw [hinst] at hi'; cases hi'
    | mstore8 _ _ => obtain ⟨-, hi'⟩ := shapeOf_mstore8 hsh; rw [hinst] at hi'; cases hi'

/-- Where the output reads `t` for a removed mask `v` that reaches `t`, it reads a value that agrees with the input's `v` on
    `D v`, at a point where `v` is in scope. -/
theorem subst_agree {c : H.Ctx} {f : HFunc} {D : Nat → Nat} (hP : hPre f = true) (hU : UsesWf f D) {b k : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e' e : HEnv} {st : H.State}
    (hdp : DefPoint (maskSpec c) f b k e st) (hagr : EnvAgree st D e' e) (hbf : RangeH.BoundFit e) :
    ∀ n v t, reachB f D n v t = true → DomAt f.skel f.dom b k v →
      ∃ a' a, e'[t]? = some a' ∧ e[v]? = some a ∧ AgreeOn st (D v) a' a := by
  intro n
  induction n with
  | zero => intro v t h; simp [reachB] at h
  | succ n ih =>
    intro v t h hdom
    unfold reachB at h
    cases hmo : maskOf? f v with
    | none => simp [hmo] at h
    | some xm =>
      obtain ⟨x, m⟩ := xm
      simp only [hmo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨hsub, hnext⟩ := h
      have hdm := subB_spec hsub
      obtain ⟨ba, bk, ka, s, hbk, hs, hmd⟩ := maskOf?_spec hP hmo
      obtain ⟨⟨ty, hty⟩, hmW, hinst⟩ := maskDef?_spec hmd
      have hvm : v ∈ s.dsts.map (·.1) := by simp [hty]
      have hsupp : (maskSpec c).supp s = true := by simp [maskSpec, hmd]
      obtain ⟨hops, w, hev, hval⟩ := hdp ba ka bk s hbk hs hsupp v hvm hdom
      -- the operand `x` and the mask's value
      have hxi : ∃ i : Nat, s.inst.ops[i]? = some (Operand.var x) := by
        rcases hinst with hi | hi <;> rw [hi]
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      obtain ⟨i, hxi⟩ := hxi
      have hxmem : Operand.var x ∈ s.inst.ops := List.mem_of_getElem? hxi
      obtain ⟨xa, hxa, hw⟩ : ∃ xa, e[x]? = some xa ∧ binVal st .and xa (.int 256 m) = some w := by
        have hv : maskVal e st s.inst = some w := hval
        rcases hinst with hi | hi <;> rw [hi] at hv <;> simp only [maskVal, H.evalOp] at hv
        · cases hx : e[x]? with
          | none => simp [hx] at hv
          | some xa => exact ⟨xa, rfl, by simpa [hx] using hv⟩
        · cases hx : e[x]? with
          | none => simp [hx] at hv
          | some xa => exact ⟨xa, rfl, by rw [← binVal_and_comm]; simpa [hx] using hv⟩
      have hDx : D v &&& D x = D v := by
        have hsm : s ∈ bk.body := List.mem_of_getElem? hs
        have hbm : bk ∈ f.blocks := List.mem_of_find?_eq_some hbk
        have h1 := hU.stmt bk hbm s hsm i x hxi
        have h2 := mask_reads (f := f) hmd hxi (resDemand D s)
        have hres : resDemand D s = D v := by simp [resDemand, hty]
        rw [hres] at h1 h2
        have hvM : D v &&& MW = D v := by
          have hmM : m &&& MW = m := Nat.and_two_pow_sub_one_of_lt_two_pow hmW
          conv_lhs => rw [← hdm]
          rw [Nat.and_assoc, hmM, hdm]
        rw [hvM] at h2
        apply Nat.eq_of_testBit_eq; intro j
        have e1 := congrArg (·.testBit j) h1
        have e2 := congrArg (·.testBit j) h2
        simp only [Nat.testBit_and] at e1 e2 ⊢
        cases hj : (D v).testBit j
        · simp
        · simp only [hj, Bool.true_and] at e2
          simp only [e2, Bool.true_and] at e1
          simp [e1]
      have hxs : xa.isScalar = true := binVal_scalar hw
      have hxf : xa.Fits := hbf x xa hxa
      obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
      have hxdom : DomAt f.skel f.dom b k x :=
        AliasGen.domAt_after (uniqueDefs_of hP) hroot hre (stmtAt_of_hblock hbk hs hvm) hdom
          (.inr (hops _ hxmem x rfl))
      rcases hnext with rfl | hnext
      · obtain ⟨a', ha', hag⟩ := hagr _ xa hxa
        exact ⟨a', w, ha', hev, and_mask_agree hmW hdm hDx hxs hxf hag hw⟩
      · obtain ⟨a', a, ha', ha, hag⟩ := ih x t hnext hxdom
        rw [hxa] at ha
        obtain rfl := Option.some.inj ha
        exact ⟨a', w, ha', hev, and_mask_agree hmW hdm hDx hxs hxf hag hw⟩


/-! ## One statement -/

theorem stepInst_not_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {a : Operand} {vals : List H.Val} :
    H.stepInst c I e st (.base (.not a)) = .ok vals st₁ ↔
      ∃ x, H.evalOp e a = some x ∧ x.isScalar = true ∧ vals = [.int x.bits (2 ^ x.bits - 1 - st.word x)] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      simp [hx]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem stepInst_cast_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {cop : CastOp} {a : Operand}
    {ty : Ty} {vals : List H.Val} :
    H.stepInst c I e st (.base (.cast cop a ty)) = .ok vals st₁ ↔
      ∃ x v, H.evalOp e a = some x ∧ x.isScalar = true ∧ castVal st cop x ty = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hv : castVal st cop x ty with
      | none => simp [hx, hv]
      | some v =>
        simp [hx, hv]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem stepInst_not_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand}
    {x : Exit Fe.EVM.World} : H.stepInst c I e st (.base (.not a)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' => cases x'.isScalar <;> simp

theorem stepInst_not_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} :
    H.stepInst c I e st (.base (.not a)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' => cases x'.isScalar <;> simp

theorem stepInst_cmp_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {cop : CmpOp} {a b : Operand}
    {x : Exit Fe.EVM.World} : H.stepInst c I e st (.base (.cmp cop a b)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      split <;> simp

theorem stepInst_cmp_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {cop : CmpOp} {a b : Operand} :
    H.stepInst c I e st (.base (.cmp cop a b)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      split <;> simp

theorem stepInst_cast_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {cop : CastOp} {a : Operand}
    {ty : Ty} {x : Exit Fe.EVM.World} : H.stepInst c I e st (.base (.cast cop a ty)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases castVal st cop x' ty <;> simp

theorem stepInst_cast_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {cop : CastOp} {a : Operand}
    {ty : Ty} : H.stepInst c I e st (.base (.cast cop a ty)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases castVal st cop x' ty <;> simp

/-- An EVM operation whose operands evaluate, as scalars alike, to lists on which `evmH` agrees. -/
theorem stepInst_evm_eq {c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State} {op : EvmOp} {as' as : List Operand}
    {vs' vs : List H.Val} (h' : as'.mapM (H.evalOp e') = some vs') (h : as.mapM (H.evalOp e) = some vs)
    (hs : vs'.all H.Val.isScalar = vs.all H.Val.isScalar) (he : evmH I st op vs' = evmH I st op vs) :
    H.stepInst c I e' st (.base (.evm op as')) = H.stepInst c I e st (.base (.evm op as)) := by
  simp only [H.stepInst, h', h, hs, he]

/-- An instruction that is not an allocation steps as its `stepInst` says. -/
theorem hstep_of_inst_eq {c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State} {s' s : HStmt}
    (hna : ∀ ty, s'.inst ≠ .base (.alloca ty)) (hno : ∀ ty, s'.inst ≠ .objAlloc ty) (hnm : ∀ a, s'.inst ≠ .base (.malloc a))
    (heq : H.stepInst c I e' st s'.inst = H.stepInst c I e st s.inst) {r : SRes H.Val H.State H.Outcome}
    (h : HStep c I e' st s' r) : HStep c I e st s r := by
  cases h with
  | ok hi => exact .ok (heq ▸ hi)
  | exit hi => exact .exit (heq ▸ hi)
  | ub hi => exact .ub (heq ▸ hi)
  | alloca hs _ _ _ => exact absurd hs (hna _)
  | objAlloc hs _ _ _ => exact absurd hs (hno _)
  | malloc hs _ _ _ _ _ => exact absurd hs (hnm _)
  | exhausted hs _ _ _ => exact absurd hs (hnm _)

/-- The output's operands agree with the input's on what the statement reads of each. -/
def OpsAgree (st : H.State) (g : Operand → Operand) (e' e : HEnv) (os : List Operand) (rs : List Nat) : Prop :=
  ∀ i o, os[i]? = some o → ∃ a' a, H.evalOp e' (g o) = some a' ∧ H.evalOp e o = some a ∧ AgreeOn st (rs.getD i MW) a' a

theorem OpsAgree.at {st : H.State} {g : Operand → Operand} {e' e : HEnv} {os : List Operand} {rs : List Nat}
    (h : OpsAgree st g e' e os rs) {i : Nat} {o : Operand} (ho : os[i]? = some o) {r : Nat} (hr : rs[i]? = some r)
    {a' : H.Val} (ha' : H.evalOp e' (g o) = some a') : ∃ a, H.evalOp e o = some a ∧ AgreeOn st r a' a := by
  obtain ⟨b', a, hb', ha, hag⟩ := h i o ho
  rw [ha'] at hb'
  obtain rfl := Option.some.inj hb'
  rw [List.getD_eq_getElem?_getD, hr, Option.getD_some] at hag
  exact ⟨a, ha, hag⟩

/-- Every bit read: the operands are equal. -/
theorem OpsAgree.eq_full {st : H.State} {g : Operand → Operand} {e' e : HEnv} {os : List Operand}
    (h : OpsAgree st g e' e os (os.map fun _ => MW)) : ∀ o ∈ os, H.evalOp e' (g o) = H.evalOp e o := by
  intro o ho
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨a', a, ha', ha, hag⟩ := h i o hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi, Option.map_some, Option.getD_some] at hag
  rw [ha', ha, hag.eq_of_full (by decide)]

theorem bits_of_fitsIn {structs : List (String × List Ty)} {v : H.Val} {ty : Ty} (h : v.fitsIn structs ty = true)
    (hty : ty.bits = 256) : v.bits = 256 := by
  cases v <;> cases ty <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.bits, Ty.fieldTys, H.enumShape]

/-- How the input's run of a statement relates to the output's: the same state and either the same values, or (a statement with one
    result) values that agree on the result's demand where the output's fits. -/
def StepRel (D : Nat → Nat) (s : HStmt) : SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vals' st', .ok vals st => st' = st ∧ (vals' = vals ∨
      ∃ rd v' v, s.dsts = [rd] ∧ vals' = [v'] ∧ vals = [v] ∧ (v'.Fits → AgreeOn st (D rd.1) v' v))
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem StepRel.refl (D : Nat → Nat) (s : HStmt) (r : SRes H.Val H.State H.Outcome) : StepRel D s r r := by
  cases r <;> simp [StepRel]

/-- A statement (not a call) of the output, its operands agreeing with the input's on what it reads: the input's runs to a related
    result. -/
theorem step_demand {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {D : Nat → Nat} {s : HStmt} {g : Operand → Operand}
    (hg : ∀ w n, g (.imm w n) = .imm w n) {e' e : HEnv} {st : H.State}
    (hops : OpsAgree st g e' e s.inst.ops (readBits f s (resDemand D s)))
    (h256 : ∀ o ∈ s.inst.ops, op256 f o = true → ∀ a, H.evalOp e o = some a → a.bits = 256 ∧ a.Fits)
    {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st (s.mapOps g) r') :
    ∃ r, HStep c I e st s r ∧ StepRel D s r' r := by
  have hrb : readBits f s (resDemand D s) = (shapeOf f s (resDemand D s)).reads s (resDemand D s) := rfl
  cases hsh : shapeOf f s (resDemand D s) with
  | full =>
    rw [hrb, hsh] at hops
    exact ⟨r', hstep_mapOps (OpsAgree.eq_full hops) h, StepRel.refl D s r'⟩
  | bin op o a b =>
    obtain ⟨⟨rd, hrd⟩, hi, ho, ha256, hb256⟩ := shapeOf_bin hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.bin op (g a) (g b)) := by simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsa : s.inst.ops[0]? = some a := by rw [hi]; rfl
    have hopsb : s.inst.ops[1]? = some b := by rw [hi]; rfl
    have hma : a ∈ s.inst.ops := List.mem_of_getElem? hopsa
    have hmb : b ∈ s.inst.ops := List.mem_of_getElem? hopsb
    cases h with
    | ok hst =>
      rw [hi'] at hst
      obtain ⟨x', y', v', hx', hxs', hy', hys', hv', rfl, hst₁⟩ := ScalarCanon.stepInst_bin_ok.mp hst
      have hst₂ := hst₁.symm; subst hst₂
      obtain ⟨x, hx, hxa⟩ := hops.at hopsa (r := (demand2 o (immOf a) (resDemand D s)).1)
        (by simp only [Shape.reads, List.getElem?_cons_zero]) hx'
      obtain ⟨y, hy, hyb⟩ := hops.at hopsb (r := (demand2 o (immOf a) (resDemand D s)).2)
        (by simp only [Shape.reads, List.getElem?_cons_succ, List.getElem?_cons_zero]) hy'
      obtain ⟨hxb, hxf⟩ := h256 a hma ha256 x hx
      obtain ⟨hyb', hyf⟩ := h256 b hmb hb256 y hy
      have hxs : x.isScalar = true := hxa.isScalar ▸ hxs'
      have hys : y.isScalar = true := hyb.isScalar ▸ hys'
      obtain ⟨v, hv⟩ := DemandRel.binVal_some (DemandRel.binOp_generic (binOp2?_spec ho)) hxs hys (by rw [hxb, hyb'])
      refine ⟨.ok [v] st, .ok (by rw [hi]; exact ScalarCanon.stepInst_bin_ok.mpr ⟨x, y, v, hx, hxs, hy, hys, hv, rfl, rfl⟩),
        rfl, .inr ⟨rd, v', v, hrd, rfl, rfl, fun hfit => ?_⟩⟩
      have himm : ∀ n, immOf a = some n → st.word x = n ∧ st.word x' = n := by
        intro n hn
        cases a with
        | var _ => simp [immOf] at hn
        | imm w n' =>
          simp only [immOf, Option.some.injEq] at hn
          subst hn
          rw [hg] at hx'
          simp only [H.evalOp] at hx hx'
          obtain rfl := Option.some.inj hx
          obtain rfl := Option.some.inj hx'
          simp [H.State.word, H.Val.word]
      obtain ⟨v₂, hv₂, hag⟩ := DemandRel.bin_agree (binOp2?_spec ho) hxb hyb' hxf hyf himm hxa hyb hv' hfit
      rw [hv] at hv₂
      obtain rfl := Option.some.inj hv₂
      have hres : resDemand D s = D rd.1 := by simp [resDemand, hrd]
      rw [← hres]
      exact hag
    | exit hst => rw [hi'] at hst; exact absurd hst ScalarCanon.stepInst_bin_not_exit
    | ub hst => rw [hi'] at hst; exact absurd hst ScalarCanon.stepInst_bin_not_ub
    | alloca hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hi'] at hs'; cases hs'
    | exhausted hs' _ _ _ => rw [hi'] at hs'; cases hs'
  | cmpZ cop a b =>
    obtain ⟨⟨rd, hrd⟩, hi, hd0⟩ := shapeOf_cmpZ hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.cmp cop (g a) (g b)) := by simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsa : s.inst.ops[0]? = some a := by rw [hi]; rfl
    have hopsb : s.inst.ops[1]? = some b := by rw [hi]; rfl
    have hres : resDemand D s = D rd.1 := by simp [resDemand, hrd]
    cases h with
    | ok hst =>
      rw [hi'] at hst
      obtain ⟨x', y', hx', hxs', hy', hys', hb', rfl, hst₁⟩ := ScalarCanon.stepInst_cmp_ok.mp hst
      have hst₂ := hst₁.symm; subst hst₂
      obtain ⟨x, hx, hxa⟩ := hops.at hopsa (r := 0) (by simp only [Shape.reads, List.getElem?_cons_zero]) hx'
      obtain ⟨y, hy, hyb⟩ := hops.at hopsb (r := 0)
        (by simp only [Shape.reads, List.getElem?_cons_succ, List.getElem?_cons_zero]) hy'
      have hxs : x.isScalar = true := hxa.isScalar ▸ hxs'
      have hys : y.isScalar = true := hyb.isScalar ▸ hys'
      have hbits : x.bits = y.bits := by rw [← hxa.bits, ← hyb.bits, hb']
      refine ⟨_, .ok (by rw [hi]; exact ScalarCanon.stepInst_cmp_ok.mpr ⟨x, y, hx, hxs, hy, hys, hbits, rfl, rfl⟩),
        rfl, .inr ⟨rd, _, _, hrd, rfl, rfl, fun _ => ?_⟩⟩
      rw [← hres]
      refine DemandRel.agreeOn_zero hd0 rfl rfl rfl ?_ ?_ (by simp [H.Val.bits])
      all_goals (simp only [H.Val.Fits]; split <;> decide)
    | exit hst => rw [hi'] at hst; exact absurd hst stepInst_cmp_not_exit
    | ub hst => rw [hi'] at hst; exact absurd hst stepInst_cmp_not_ub
    | alloca hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hi'] at hs'; cases hs'
    | exhausted hs' _ _ _ => rw [hi'] at hs'; cases hs'
  | isZeroZ a =>
    obtain ⟨⟨rd, hrd⟩, hi, hd0⟩ := shapeOf_isZeroZ hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.isZero (g a)) := by simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsa : s.inst.ops[0]? = some a := by rw [hi]; rfl
    have hres : resDemand D s = D rd.1 := by simp [resDemand, hrd]
    cases h with
    | ok hst =>
      rw [hi'] at hst
      obtain ⟨x', hx', hxs', rfl, hst₁⟩ := ScalarCanon.stepInst_isZero_ok.mp hst
      have hst₂ := hst₁.symm; subst hst₂
      obtain ⟨x, hx, hxa⟩ := hops.at hopsa (r := 0) (by simp only [Shape.reads, List.getElem?_cons_zero]) hx'
      have hxs : x.isScalar = true := hxa.isScalar ▸ hxs'
      refine ⟨_, .ok (by rw [hi]; exact ScalarCanon.stepInst_isZero_ok.mpr ⟨x, hx, hxs, rfl, rfl⟩),
        rfl, .inr ⟨rd, _, _, hrd, rfl, rfl, fun _ => ?_⟩⟩
      rw [← hres]
      refine DemandRel.agreeOn_zero hd0 rfl rfl rfl ?_ ?_ (by simp [H.Val.bits])
      all_goals (simp only [H.Val.Fits]; split <;> decide)
    | exit hst => rw [hi'] at hst; exact absurd hst ScalarCanon.stepInst_isZero_not_exit
    | ub hst => rw [hi'] at hst; exact absurd hst ScalarCanon.stepInst_isZero_not_ub
    | alloca hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hi'] at hs'; cases hs'
    | exhausted hs' _ _ _ => rw [hi'] at hs'; cases hs'
  | not a =>
    obtain ⟨⟨rd, hrd⟩, hi, ha256⟩ := shapeOf_not hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.not (g a)) := by simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsa : s.inst.ops[0]? = some a := by rw [hi]; rfl
    have hres : resDemand D s = D rd.1 := by simp [resDemand, hrd]
    cases h with
    | ok hst =>
      rw [hi'] at hst
      obtain ⟨x', hx', hxs', rfl, hst₁⟩ := stepInst_not_ok.mp hst
      have hst₂ := hst₁.symm; subst hst₂
      obtain ⟨x, hx, hxa⟩ := hops.at hopsa (r := demand1 .not (resDemand D s)) (by simp only [Shape.reads, List.getElem?_cons_zero]) hx'
      have hxs : x.isScalar = true := hxa.isScalar ▸ hxs'
      obtain ⟨hxb, hxf⟩ := h256 a (List.mem_of_getElem? hopsa) ha256 x hx
      refine ⟨_, .ok (by rw [hi]; exact stepInst_not_ok.mpr ⟨x, hx, hxs, rfl, rfl⟩),
        rfl, .inr ⟨rd, _, _, hrd, rfl, rfl, fun _ => ?_⟩⟩
      rw [← hres]
      exact DemandRel.not_agree hxb hxs hxf hxa
    | exit hst => rw [hi'] at hst; exact absurd hst stepInst_not_not_exit
    | ub hst => rw [hi'] at hst; exact absurd hst stepInst_not_not_ub
    | alloca hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hi'] at hs'; cases hs'
    | exhausted hs' _ _ _ => rw [hi'] at hs'; cases hs'
  | cast cop a ty =>
    obtain ⟨⟨rd, hrd⟩, hi, hop, hty⟩ := shapeOf_cast hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.cast cop (g a) ty) := by simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsa : s.inst.ops[0]? = some a := by rw [hi]; rfl
    have hres : resDemand D s = D rd.1 := by simp [resDemand, hrd]
    cases h with
    | ok hst =>
      rw [hi'] at hst
      obtain ⟨x', v', hx', hxs', hv', rfl, hst₁⟩ := stepInst_cast_ok.mp hst
      have hst₂ := hst₁.symm; subst hst₂
      obtain ⟨x, hx, hxa⟩ := hops.at hopsa (r := resDemand D s &&& lowMask ty.bits) (by simp only [Shape.reads, List.getElem?_cons_zero]) hx'
      have hxs : x.isScalar = true := hxa.isScalar ▸ hxs'
      have hv := DemandRel.castVal_tz (st := st) hop hty hxs
      rw [DemandRel.castVal_tz hop hty hxs'] at hv'
      obtain rfl := Option.some.inj hv'
      refine ⟨_, .ok (by rw [hi]; exact stepInst_cast_ok.mpr ⟨x, _, hx, hxs, hv, rfl, rfl⟩),
        rfl, .inr ⟨rd, _, _, hrd, rfl, rfl, fun _ => ?_⟩⟩
      rw [← hres]
      rcases hxa with rfl | hpart
      · exact .inl rfl
      · exact DemandRel.cast_agree (DemandRel.value_bits_le hty) hxs hpart.2.2.2.2.1 (.inr hpart)
    | exit hst => rw [hi'] at hst; exact absurd hst stepInst_cast_not_exit
    | ub hst => rw [hi'] at hst; exact absurd hst stepInst_cast_not_ub
    | alloca hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hi'] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hi'] at hs'; cases hs'
    | exhausted hs' _ _ _ => rw [hi'] at hs'; cases hs'
  | mstore8 p v =>
    obtain ⟨hds, hi⟩ := shapeOf_mstore8 hsh
    rw [hrb, hsh] at hops
    have hi' : (s.mapOps g).inst = .base (.evm .mstore8 [g p, g v]) := by
      simp [HStmt.mapOps, hi, HInst.mapOps, Inst.mapOps]
    have hopsp : s.inst.ops[0]? = some p := by rw [hi]; rfl
    have hopsv : s.inst.ops[1]? = some v := by rw [hi]; rfl
    have heq : H.stepInst c I e' st (s.mapOps g).inst = H.stepInst c I e st s.inst := by
      rw [hi', hi]
      obtain ⟨p', pa, hp', hp, hpa⟩ := hops 0 p hopsp
      obtain ⟨v', va, hv', hv, hva⟩ := hops 1 v hopsv
      simp only [Shape.reads, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hpa hva
      obtain rfl := hpa.eq_of_full (by decide)
      have hm' : [g p, g v].mapM (H.evalOp e') = some [p', v'] := by simp [hp', hv']
      have hm : [p, v].mapM (H.evalOp e) = some [p', va] := by simp [hp, hv]
      rcases hva with rfl | hva'
      · exact stepInst_evm_eq hm' hm rfl rfl
      · have hag : AgreeOn st 255 v' va := .inr hva'
        obtain ⟨hs1, hs2, -, -, hvf, -⟩ := hva'
        exact stepInst_evm_eq hm' hm (by simp [hs1, hs2]) (DemandRel.mstore8_eq hs2 hvf hag)
    refine ⟨r', hstep_of_inst_eq (by rw [hi']; simp) (by rw [hi']; simp) (by rw [hi']; simp) heq h, ?_⟩
    exact StepRel.refl D s r'


/-! ## Environments -/

theorem EnvAgree.refl (st : H.State) (D : Nat → Nat) (e : HEnv) : EnvAgree st D e e := fun _ v h => ⟨v, h, .inl rfl⟩

theorem EnvAgree.ext {st st₁ : H.State} {D : Nat → Nat} {e' e : HEnv} (hext : st.Ext st₁) (hV' : EnvValid st.blocks.size e')
    (hV : EnvValid st.blocks.size e) (h : EnvAgree st D e' e) : EnvAgree st₁ D e' e := by
  intro y v hv
  obtain ⟨v', hv', hag⟩ := h y v hv
  exact ⟨v', hv', hag.ext hext (hV' y v' hv') (hV y v hv)⟩

theorem EnvAgree.insert {st : H.State} {D : Nat → Nat} {e' e : HEnv} (h : EnvAgree st D e' e) {y : Nat} {v' v : H.Val}
    (hv : AgreeOn st (D y) v' v) : EnvAgree st D (e'.insert y v') (e.insert y v) := by
  intro z w hw
  rw [insert_get] at hw ⊢
  by_cases hz : y = z
  · subst hz
    simp only [if_true, Option.some.injEq] at hw ⊢
    subst hw
    exact ⟨v', rfl, hv⟩
  · simp only [hz, if_false] at hw ⊢
    exact h z w hw

theorem EnvAgree.foldl {st : H.State} {D : Nat → Nat} :
    ∀ (ds : List (Nat × Ty)) (vs' vs : List H.Val) (e' e : HEnv), vs'.length = ds.length → vs.length = ds.length →
      EnvAgree st D e' e →
      (∀ (j : Nat) (d : Nat × Ty) (v' v : H.Val), ds[j]? = some d → vs'[j]? = some v' → vs[j]? = some v →
        AgreeOn st (D d.1) v' v) →
      EnvAgree st D ((ds.zip vs').foldl (fun env x => env.insert x.1.1 x.2) e')
        ((ds.zip vs).foldl (fun env x => env.insert x.1.1 x.2) e)
  | [], _, _, _, _, _, _, h, _ => by simpa using h
  | _ :: _, [], _, _, _, hl', _, _, _ => by simp at hl'
  | _ :: _, _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, v' :: vs', v :: vs, e', e, hl', hl, h, hr => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact EnvAgree.foldl ds vs' vs _ _ (by simpa using hl') (by simpa using hl) (h.insert (hr 0 d v' v rfl rfl rfl))
      (fun j d' w' w h1 h2 h3 => hr (j + 1) d' w' w h1 h2 h3)

/-- Binding values that agree with the output's: the input's binding succeeds, and the environments agree after. -/
theorem bind_agree {st : H.State} {D : Nat → Nat} {structs : List (String × List Ty)} {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} {e' e e₁' : HEnv} (h : EnvAgree st D e' e) (hb' : H.bindVals structs e' ds vs' = some e₁')
    (hlen : vs.length = vs'.length)
    (hr : ∀ (j : Nat) (d : Nat × Ty) (v' v : H.Val), ds[j]? = some d → vs'[j]? = some v' → vs[j]? = some v →
      AgreeOn st (D d.1) v' v) :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ EnvAgree st D e₁' e₁ := by
  obtain ⟨hl', hfit', rfl⟩ := AdceH.bindVals_iff.mp hb'
  have hfit : ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true := by
    intro z hz
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨hd, hv⟩ := hj
    have hj' : j < vs'.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨v', hv'⟩ : ∃ v', vs'[j]? = some v' := ⟨_, List.getElem?_eq_getElem hj'⟩
    have hz' : (z.1, v') ∈ ds.zip vs' := List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hd, hv'⟩⟩
    exact (hr j z.1 v' z.2 hd hv' hv).fitsIn (hfit' _ hz')
  refine ⟨_, AdceH.bindVals_iff.mpr ⟨hlen.trans hl'.symm |>.symm, hfit, rfl⟩, ?_⟩
  exact EnvAgree.foldl ds vs' vs e' e hl'.symm (hlen.trans hl'.symm) h hr


/-! ## The run -/

/-- Each entry `v ↦ t` of `L` is a value `t` that `v` reaches through masks. -/
def EntriesOk (f : HFunc) (D : Nat → Nat) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ t' n, t = .var t' ∧ reachB f D n v t' = true

/-- What holds at a point of the two runs, before statement `k` of block `b`: the input's values in scope are bound and fit, the
    input's masks hold, the environments agree on the demands, both are valid at the (common) state, and its memory is valid. -/
def PInv (c : H.Ctx) (f : HFunc) (D : Nat → Nat) (b k : Nat) (e' e : HEnv) (st : H.State) : Prop :=
  PointInv f c.structs b k e ∧ DefPoint (maskSpec c) f b k e st ∧ EnvAgree st D e' e ∧
    EnvValid st.blocks.size e' ∧ EnvValid st.blocks.size e ∧ MemValid st ∧ RangeH.BoundFit e

section run

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {D : Nat → Nat} {L : List (Nat × Operand)}

/-- A value in scope, read by the output through the entries: it agrees with the input's on its demand. -/
theorem op_agree (hP : hPre f = true) (hU : UsesWf f D) (hL : EntriesOk f D L) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e' e : HEnv} {st : H.State}
    (hI : PInv c f D b k e' e st) {y : Nat} (hdom : DomAt f.skel f.dom b k y) :
    ∃ a' a, H.evalOp e' (aliasOp L (.var y)) = some a' ∧ e[y]? = some a ∧ AgreeOn st (D y) a' a := by
  obtain ⟨hpi, hdp, hagr, -, -, -, hbf⟩ := hI
  obtain ⟨a, ha, -⟩ := hpi y hdom
  cases hl : L.lookup y with
  | none =>
    obtain ⟨a', ha', hag⟩ := hagr y a ha
    exact ⟨a', a, by simp [aliasOp, hl, H.evalOp, ha'], ha, hag⟩
  | some t =>
    obtain ⟨t', n, rfl, hreach⟩ := hL y t hl
    obtain ⟨a', a₂, ha', ha₂, hag⟩ := subst_agree hP hU hb hr hdp hagr hbf n y t' hreach hdom
    exact ⟨a', a₂, by simp [aliasOp, hl, H.evalOp, ha'], ha₂, hag⟩

/-- The operands of a statement agree on what it reads. -/
theorem stmt_ops (hP : hPre f = true) (hU : UsesWf f D) (hL : EntriesOk f D L) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt} (hs : blk.body[k]? = some s)
    {e' e : HEnv} {st : H.State} (hI : PInv c f D b k e' e st) :
    OpsAgree st (aliasOp L) e' e s.inst.ops (readBits f s (resDemand D s)) := by
  intro i o hi
  cases o with
  | imm w n => exact ⟨_, _, rfl, rfl, .inl rfl⟩
  | var y =>
    have hdom := ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact List.mem_of_getElem? hi) y rfl
    obtain ⟨a', a, ha', ha, hag⟩ := op_agree hP hU hL hb hr hI hdom
    exact ⟨a', a, ha', ha, hag.mono (hU.stmt blk (List.mem_of_find?_eq_some hb) s (List.mem_of_getElem? hs) i y hi)⟩

/-- The 256-bit operands of a statement: values of 256 bits in range. -/
theorem stmt_256 (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt} (hs : blk.body[k]? = some s) {e : HEnv}
    (hpi : PointInv f c.structs b k e) (hbf : RangeH.BoundFit e) :
    ∀ o ∈ s.inst.ops, op256 f o = true → ∀ a, H.evalOp e o = some a → a.bits = 256 ∧ a.Fits := by
  intro o ho h256 a ha
  cases o with
  | imm w n =>
    simp only [op256, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h256
    obtain ⟨rfl, hn⟩ := h256
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    exact ⟨rfl, hn⟩
  | var y =>
    simp only [op256, widthOf, beq_iff_eq] at h256
    cases hl : f.decls.lookup y with
    | none => simp [hl] at h256
    | some ty =>
      simp only [hl, Option.map_some, Option.getD_some] at h256
      have hdom := ops_domAt hP hb hr hs (.var y) (by rw [← HInst.ops_eq_args]; exact ho) y rfl
      obtain ⟨val, hval, hfit⟩ := hpi y hdom
      simp only [H.evalOp] at ha
      rw [ha] at hval
      obtain rfl := Option.some.inj hval
      exact ⟨bits_of_fitsIn (hfit ty (decl_of_lookup hl)) h256, hbf y a ha⟩

theorem maskDef?_call {s : HStmt} {g : String} {as : List Operand} (h : s.inst = .base (.call g as)) :
    (maskSpec c).supp s = false := by
  rcases s with ⟨ds, i⟩
  simp only at h
  subst h
  simp [maskSpec, maskDef?]

/-- The statements of a block, the uses of the removed masks reading past them, run in the output from a point where the
    invariant holds: the input runs them to the same halt, or on to a point where the invariant holds. -/
theorem body_demand (hP : hPre f = true) (hU : UsesWf f D) (hL : EntriesOk f D L) {C : CallRel (HLang c I)}
    (hC : CallValid C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e' e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → PInv c f D b k e' e st →
      ExecBodyO (HLang c I) C e' (l.map (HStmt.mapOps (aliasOp L))) st o' →
      ∃ o, ExecBodyO (HLang c I) C e l st o ∧
        ((∃ x, o' = .halt x ∧ o = .halt x) ∨
          ∃ e₂' e₂ st₂, o' = .cont e₂' st₂ ∧ o = .cont e₂ st₂ ∧ PInv c f D b (k + l.length) e₂' e₂ st₂)
  | [], k, post, e', e, st, o', hd, hI, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨_, .nil, .inr ⟨e', e, st, rfl, rfl, by simpa using hI⟩⟩
  | s :: rest, k, post, e', e, st, o', hd, hI, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hlen : k + 1 + rest.length = k + (s :: rest).length := by simp; omega
    have hops := stmt_ops (L := L) hP hU hL hb hr hsk hI
    obtain ⟨hpi, hdp, hagr, hV', hV, hm, hbf⟩ := hI
    have h256 := stmt_256 hP hb hr hsk hpi hbf
    rcases S11a.execBody_full h with ⟨vs', st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · -- a statement that gives values
      obtain ⟨r, hsi, hrel⟩ := step_demand (fun _ _ => rfl) hops h256 hs'
      cases r with
      | halt x => exact hrel.elim
      | ok vs st₂ =>
        obtain ⟨rfl, hvals⟩ := hrel
        have hext := HStep.ext hsi
        obtain ⟨hvv, hm₁⟩ := HStep.valid hsi hV hm
        obtain ⟨hvv', -⟩ := HStep.valid hs' hV' hm
        have hbv'' : H.bindVals c.structs e' s.dsts vs' = some e₁' := hbv'
        obtain ⟨hl', hfit', -⟩ := AdceH.bindVals_iff.mp hbv''
        have hlen' : vs.length = vs'.length := by
          rcases hvals with rfl | ⟨rd, v', v, -, rfl, rfl, -⟩ <;> rfl
        obtain ⟨e₁, hbv, hagr₁⟩ := bind_agree (hagr.ext hext hV' hV) hbv'' hlen' (by
          intro j d v' v hd hv' hv
          rcases hvals with rfl | ⟨rd, w', w, hrd, rfl, rfl, hw⟩
          · rw [hv'] at hv; obtain rfl := Option.some.inj hv; exact .inl rfl
          · have hj : j = 0 := by
              cases j with
              | zero => rfl
              | succ j => simp at hv'
            subst hj
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv' hv
            subst hv' hv
            rw [hrd] at hd
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
            subst hd
            have hz : (rd, w') ∈ s.dsts.zip [w'] := by simp [hrd]
            exact hw (H.Val.fitsIn_fits (hfit' _ hz)))
        have hI₁ : PInv c f D b (k + 1) e₁' e₁ st₁ := by
          refine ⟨point_succ hP hb hsk hpi hbv, ?_, hagr₁, bindVals_valid (hV'.mono hext.size_le) hvv' hbv'',
            bindVals_valid (hV.mono hext.size_le) hvv hbv, hm₁, hbf.bindVals hbv⟩
          refine defPoint_succ hP hb hr hsk (defPoint_stab hdp hV hext) hbv fun hsupp => ?_
          obtain ⟨w, hw, hvw⟩ := (maskSpec c).run hsupp trivial hsi
          exact ⟨w, by rw [(maskSpec c).stab hsupp hV hext]; exact hw, hvw⟩
        obtain ⟨o, hrun, hend⟩ := body_demand hP hU hL hC hb hr rest hd' hI₁ hrr
        refine ⟨o, .step hsi hbv hrun, ?_⟩
        rcases hend with hx | ⟨e₂', e₂, st₃, h1, h2, hI₂⟩
        · exact .inl hx
        · exact .inr ⟨e₂', e₂, st₃, h1, h2, by rw [← hlen]; exact hI₂⟩
    · -- a statement that halts
      obtain ⟨r, hsi, hrel⟩ := step_demand (fun _ _ => rfl) hops h256 hs'
      cases r with
      | ok _ _ => exact hrel.elim
      | halt y =>
        have hxy : x = y := hrel
        subst hxy
        exact ⟨_, .halt hsi, .inl ⟨x, rfl, rfl⟩⟩
    · -- a call that returns: its arguments are read fully
      obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have hfull : readBits f s (resDemand D s) = s.inst.ops.map fun _ => MW := by
        unfold readBits shapeOf; rw [hsi]; split <;> simp_all [Shape.reads]
      have heq := OpsAgree.eq_full (hfull ▸ hops)
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e') (H.evalOp e) (aliasOp L) as₀
          (fun o ho => heq o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      obtain ⟨hext, hrs, hm₁, -⟩ := hC _ _ _ _ _ hc (mapM_evalOp_valid hV ha') hm
      have hbv'' : H.bindVals c.structs e' s.dsts rs = some e₁' := hbv'
      obtain ⟨e₁, hbv₂, hagr₁⟩ := bind_agree (hagr.ext hext hV' hV) hbv'' rfl (by
        intro j d v' v hd hv' hv; rw [hv'] at hv; obtain rfl := Option.some.inj hv; exact .inl rfl)
      have hI₁ : PInv c f D b (k + 1) e₁' e₁ st₁ := by
        refine ⟨point_succ hP hb hsk hpi hbv₂, ?_, hagr₁, bindVals_valid (hV'.mono hext.size_le) hrs hbv'',
          bindVals_valid (hV.mono hext.size_le) hrs hbv₂, hm₁, hbf.bindVals hbv₂⟩
        refine defPoint_succ hP hb hr hsk (defPoint_stab hdp hV hext) hbv₂ fun hsupp => ?_
        rw [maskDef?_call hsi] at hsupp
        cases hsupp
      obtain ⟨o, hrun, hend⟩ := body_demand hP hU hL hC hb hr rest hd' hI₁ hrr
      refine ⟨o, .call (hSyn_call.mpr hsi) ha' hc hbv₂ hrun, ?_⟩
      rcases hend with hx | ⟨e₂', e₂, st₃, h1, h2, hI₂⟩
      · exact .inl hx
      · exact .inr ⟨e₂', e₂, st₃, h1, h2, by rw [← hlen]; exact hI₂⟩
    · -- a call that halts
      obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have hfull : readBits f s (resDemand D s) = s.inst.ops.map fun _ => MW := by
        unfold readBits shapeOf; rw [hsi]; split <;> simp_all [Shape.reads]
      have heq := OpsAgree.eq_full (hfull ▸ hops)
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e') (H.evalOp e) (aliasOp L) as₀
          (fun o ho => heq o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨_, .callHalt (hSyn_call.mpr hsi) ha' hc, .inl ⟨x, rfl, rfl⟩⟩

end run


/-! ## Blocks and the function -/

section blocks

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {D : Nat → Nat} {L : List (Nat × Operand)}

/-- The phis of a block, read through the entries by the output: the input's read values that agree on the phis' demands. -/
theorem phiVals_agree {e' e : HEnv} {st : H.State} {prev : Option Nat} :
    ∀ (phis : List Phi), (∀ φ ∈ phis, ∀ q ∈ φ.incoming, prev = some q.2 → ∀ a', H.evalOp e' (aliasOp L q.1) = some a' →
      ∃ a, H.evalOp e q.1 = some a ∧ AgreeOn st (D φ.dst) a' a) →
    ∀ vs', phiVals e' prev (phis.map (mapPhi (aliasOp L))) = some vs' → ∃ vs, phiVals e prev phis = some vs ∧
      vs.length = vs'.length ∧ ∀ (j : Nat) (φ : Phi) (v' v : H.Val), phis[j]? = some φ → vs'[j]? = some v' →
        vs[j]? = some v → AgreeOn st (D φ.dst) v' v
  | [], _, vs', h => by
    simp only [phiVals, List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, fun j φ _ _ hφ => by simp at hφ⟩
  | φ :: phis, hq, vs', h => by
    simp only [phiVals, List.map_cons, List.mapM_cons] at h
    cases hv : phiVal e' prev (mapPhi (aliasOp L) φ) with
    | none => simp [hv] at h
    | some v' =>
      cases hr : (phis.map (mapPhi (aliasOp L))).mapM (phiVal e' prev) with
      | none => simp [hv, hr] at h
      | some ws' =>
        simp only [hv, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨ws, hws, hlen, hag⟩ := phiVals_agree phis (fun φ' hφ' => hq φ' (List.mem_cons_of_mem _ hφ')) ws' hr
        -- the head phi
        cases prev with
        | none => simp [phiVal] at hv
        | some p =>
          simp only [phiVal, mapPhi, find_mapPhi, Option.bind_eq_bind] at hv
          cases hf : φ.incoming.find? (·.2 == p) with
          | none => simp [hf] at hv
          | some q =>
            simp only [hf, Option.map_some, Option.bind_some] at hv
            have hq2 : q.2 = p := by simpa using List.find?_some hf
            obtain ⟨a, ha, hagv⟩ := hq φ (List.mem_cons_self ..) q (List.mem_of_find?_eq_some hf) (by rw [hq2]) v' hv
            refine ⟨a :: ws, ?_, by simp [hlen], fun j φ' w' w hφ' hw' hw => ?_⟩
            · simp only [phiVals, List.mapM_cons, phiVal, Option.bind_eq_bind, hf, Option.bind_some, ha]
              simp only [phiVals] at hws
              rw [hws]; rfl
            · cases j with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hφ' hw' hw
                subst hφ' hw' hw
                exact hagv
              | succ j =>
                simp only [List.getElem?_cons_succ] at hφ' hw' hw
                exact hag j φ' w' w hφ' hw' hw

/-- Block states of the two runs: the same previous block, block and state; the input's definedness on entering; the invariant
    at the end of the previous block; agreeing valid environments; valid memory; the input's values in range. -/
def QD (c : H.Ctx) (f : HFunc) (D : Nat → Nat) (s' s : HEnv × Option Nat × Nat × H.State) : Prop :=
  s'.2 = s.2 ∧ BlockInv f c.structs s.1 s.2.1 s.2.2.1 ∧
    (∀ p pblk, s.2.1 = some p → f.block? p = some pblk → PInv c f D p pblk.body.length s'.1 s.1 s.2.2.2) ∧
    EnvAgree s.2.2.2 D s'.1 s.1 ∧ EnvValid s.2.2.2.blocks.size s'.1 ∧ EnvValid s.2.2.2.blocks.size s.1 ∧
    MemValid s.2.2.2 ∧ RangeH.BoundFit s.1

/-- One block of the output (the uses of the removed masks reading past them) is one block of the input, to related block states
    or to the same end. -/
theorem oneBlock_demand (hP : hPre f = true) (hU : UsesWf f D) (hL : EntriesOk f D L) {C : CallRel (HLang c I)}
    (hC : CallValid C) : Sim (HLang c I) C C (mapFunc L f) f (QD c f D) Eq := by
  rintro ⟨e', p', id', st'⟩ ⟨e, p, id, st⟩ n' hQ h₁
  obtain ⟨hs, hbi, hprev, hagr, hV', hV, hm, hbf⟩ := hQ
  have hs' : (p', id', st') = (p, id, st) := hs
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl, rfl⟩ := hs'
  dsimp only at hbi hprev hagr hV' hV hm hbf
  have hpred : ∀ q, p' = some q → (f.dom.reach.find? q).isSome = true ∧ ∃ pblk, f.block? q = some pblk := by
    intro q hq
    subst hq
    obtain ⟨-, -, hpr, hedge, -⟩ := hbi
    obtain ⟨pblk, hpb, -⟩ := edge_skel.mp hedge
    exact ⟨hpr, pblk, hpb⟩
  obtain ⟨b', e₁', hb', he₁', hrest⟩ := h₁.parts
  obtain ⟨blk, hb, rfl⟩ := ImmFold.block_mapFunc hb'
  have hb₀ : f.block? id' = some blk := hb
  have hr := hbi.reach
  -- the phis
  have he₁'' : H.enter c.structs e' p' (mapBlock L blk) = some e₁' := by rw [enter_eq c I]; exact he₁'
  obtain ⟨e₁, he₁, hagr₁⟩ : ∃ e₁, H.enter c.structs e p' blk = some e₁ ∧ EnvAgree st' D e₁' e₁ := by
    rw [enter_phiVals] at he₁'' ⊢
    cases hpv : phiVals e' p' (mapBlock L blk).phis with
    | none => simp [hpv] at he₁''
    | some vs' =>
      simp only [hpv, Option.bind_some] at he₁''
      have hphis : (mapBlock L blk).phis = blk.phis.map (mapPhi (aliasOp L)) := rfl
      rw [hphis] at hpv
      obtain ⟨vs, hvs, hlen, hag⟩ := phiVals_agree (D := D) (st := st') (e := e) blk.phis (fun φ hφ q hq hpq a' ha' => by
          obtain ⟨hpr, pblk, hpb⟩ := hpred q.2 hpq
          have hI := hprev q.2 pblk hpq hpb
          cases hq1 : q.1 with
          | imm w n => rw [hq1] at ha'; exact ⟨_, ha', .inl rfl⟩
          | var y =>
            have hdom := AliasGen.phi_op_domAt hP hb₀ hr hφ hq hpb hpr hq1
            obtain ⟨b'', a, hb'', ha, hag⟩ := op_agree hP hU hL hpb hpr hI hdom
            rw [hq1] at ha'
            rw [ha'] at hb''
            obtain rfl := Option.some.inj hb''
            exact ⟨a, ha, hag.mono (hU.phi blk (List.mem_of_find?_eq_some hb₀) φ hφ q hq y hq1)⟩) vs' hpv
      have hds : (mapBlock L blk).phis.map (fun φ => (φ.dst, φ.ty)) = blk.phis.map (fun φ => (φ.dst, φ.ty)) := by
        simp [mapBlock, mapPhi, Function.comp_def]
      rw [hds] at he₁''
      obtain ⟨e₁, hbv, hagr₁⟩ := bind_agree hagr he₁'' hlen (by
        intro j d v' v hd hv' hv
        rw [List.getElem?_map] at hd
        cases hφ : blk.phis[j]? with
        | none => simp [hφ] at hd
        | some φ =>
          simp only [hφ, Option.map_some, Option.some.injEq] at hd
          subst hd
          exact hag j φ v' v hφ hv' hv)
      exact ⟨e₁, by rw [hvs]; exact hbv, hagr₁⟩
  have he₁₀ : (HLang c I).enter e p' blk = some e₁ := by rw [← enter_eq c I]; exact he₁
  have hI₀ : PInv c f D id' 0 e₁' e₁ st' := by
    refine ⟨point_zero hP hbi hb₀ he₁₀, defPoint_zero hP hb₀ hbi ?_ he₁, hagr₁,
      enter_valid hV' he₁'', enter_valid hV he₁, hm, hbf.enter he₁⟩
    cases p' with
    | none => intro q hq; cases hq
    | some q =>
      obtain ⟨-, pblk, hpb⟩ := hpred q rfl
      exact defPoint_edge hpb (hprev q pblk rfl hpb).2.1
  rcases hrest with ⟨x, hb'', rfl⟩ | ⟨e₂', st₂, r, hb'', ht, rfl⟩
  · obtain ⟨o, hbody, hend⟩ := body_demand hP hU hL hC hb₀ hr blk.body (k := 0) (post := []) (by simp) hI₀ hb''
    rcases hend with ⟨y, hxy, rfl⟩ | ⟨_, _, _, hc, -⟩
    · cases hxy
      exact .inr ⟨_, .done (.bodyHalt hb he₁₀ hbody), rfl⟩
    · cases hc
  · obtain ⟨o, hbody, hend⟩ := body_demand hP hU hL hC hb₀ hr blk.body (k := 0) (post := []) (by simp) hI₀ hb''
    rcases hend with ⟨_, hc, -⟩ | ⟨e₂'', e₂, st₃, hc, rfl, hI₂⟩
    · cases hc
    · cases hc
      rw [Nat.zero_add] at hI₂
      have hteq : ∀ o ∈ blk.term.ops, H.evalOp e₂' (aliasOp L o) = H.evalOp e₂ o := by
        intro o ho
        cases o with
        | imm w n => rfl
        | var y =>
          have hdom := term_ops_domAt hP hb₀ hr (.var y) ho y rfl
          obtain ⟨a', a, ha', ha, hag⟩ := op_agree hP hU hL hb₀ hr hI₂ hdom
          have := (hag.mono (hU.term blk (List.mem_of_find?_eq_some hb₀) y ho)).eq_of_full (by decide)
          rw [ha', H.evalOp, ha, this]
      have ht' : hTRes st₂ (H.stepTerm I e₂' st₂ (blk.term.mapOps (aliasOp L))) = some r := ht
      rw [stepTerm_mapOps I st₂ (aliasOp L) blk.term hteq] at ht'
      have hob := OneBlock.of_term hb he₁₀ hbody ht'
      cases r with
      | goto d st₄ =>
        obtain ⟨-, rfl⟩ := hTRes_goto ht'
        refine .inr ⟨(e₂, some id', d, st₄), ⟨rfl, oneBlock_inv hP hbi hob, fun q qb hq hqb => ?_, hI₂.2.2.1, hI₂.2.2.2.1,
          hI₂.2.2.2.2.1, hI₂.2.2.2.2.2.1, hI₂.2.2.2.2.2.2⟩, fun o ho => .next hob ho⟩
        obtain rfl := Option.some.inj hq
        rw [hb₀] at hqb
        obtain rfl := Option.some.inj hqb
        exact hI₂
      | ret vs st₄ => exact .inr ⟨.ret vs st₄, .done hob, rfl⟩
      | halt x => exact .inr ⟨.halt x, .done hob, rfl⟩

/-- Hop D: the uses of the removed masks reading past them is a refinement, at `Rel.eqSubV`, for the calls that keep pointers
    valid. -/
theorem demandSim (hP : hPre f = true) (hU : UsesWf f D) (hL : EntriesOk f D L) : FuncSimV c I (mapFunc L f) f := by
  intro C hC C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e₀, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (Rel.eqSubV_fund c I) (mapFunc L f) C C' hCC ρ args' args st'
    st o' ha hs h
  obtain ⟨-, hvs⟩ := Rel.eqSubV_vals ha
  obtain ⟨-, hsz, hm⟩ := hs
  have he' : (f.blocks.map (mapBlock L)).head? = some e₀ := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e₀ = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  have hV : EnvValid st.blocks.size env := bindVals_valid (EnvValid.empty _) (by rw [hsz]; exact hvs) hp'
  obtain ⟨o, ho, hor⟩ := (oneBlock_demand hP hU hL hC).run hr (env, none, b.id, st)
    ⟨rfl, entry_inv hP hb hp', fun _ _ hq _ => by simp at hq, EnvAgree.refl _ _ _, hV, hV, hm,
      RangeH.BoundFit.empty.bindVals hp'⟩
  refine ⟨o, ⟨b, env, hb, hp, ho⟩, ?_⟩
  rcases hor with ⟨x, rfl, hx⟩ | rfl
  · exact .inl ⟨x, rfl, hx⟩
  · exact hog

end blocks

/-! ## The check -/

/-- `f₂` is `f₁` with the uses of its removed masks reading past them (hop D) and the dead statements removed (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := demandAliases f₁ f₂
  hPre f₁ && demandOk f₁ (deriveDemand f₁) L && AdceH.checkFunc structs globals (ImmFold.mapFuncM L f₁) f₂


/-- What the check of the demand and of the removed masks gives. -/
theorem demandOk_sound {f : HFunc} {Dm : Steps.NatMap Nat} {L : List (Nat × Operand)} (h : demandOk f Dm L = true) :
    UsesWf f (getD Dm) ∧ EntriesOk f (getD Dm) L := by
  unfold demandOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨usesOk_sound h.1, fun v t hl => ?_⟩
  have := h.2 (v, t) (Steps.mem_of_lookup hl)
  cases t with
  | var t' =>
    simp only [reachBM_eq] at this
    exact ⟨t', L.length, rfl, this⟩
  | imm _ _ => simp at this

/-- An accepted pair is a refinement at `Rel.eqSubV`: no condition on the frame. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSimV c I f₂ f₁ := by
  simp only [checkFunc, ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hD⟩, hA⟩ := h
  obtain ⟨hU, hL⟩ := demandOk_sound hD
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hA c I hc hg)) (demandSim hP hU hL)

/-- Why `checkFunc` refuses a pair (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let L := demandAliases f₁ f₂
  let Dl := deriveDemand f₁
  if !hPre f₁ then some "the input fails hPre"
  else if !usesOk f₁ (getD Dl) then some "the derived demand is not inductive"
  else if !demandOk f₁ Dl L then some "a value the output lost is no mask whose demand is within it"
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

end Fe.Sonatina.Stage3.Place.KbDemand
