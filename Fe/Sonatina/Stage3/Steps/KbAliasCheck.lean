import Fe.Sonatina.Cfg.RangeCheck
import Fe.Sonatina.Steps.KnownBits
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck

/-!
# Lightweight `KbAlias` checker definitions

Pure executable definitions for `KbDemand.binOp2?`, `KbBits` known-bits stepping, and
`KbAlias` witness-verified alias checking (`KbAlias.checkWitness`), with no dependency on
`H.Sem`, `H.Interp`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.KbDemand

open Fe.Sonatina Fe.Sonatina.Steps.Schemas

/-- The machine operation of a binary operation of `i256` words (the inverse of `Op2.binOp?`). -/
def binOp2? : BinOp → Option Op2
  | .add => some .add | .sub => some .sub | .mul => some .mul | .evmUdiv => some .udiv | .evmSdiv => some .sdiv
  | .evmUmod => some .umod | .evmSmod => some .smod | .evmExp => some .exp | .shl => some .shl | .shr => some .shr
  | .sar => some .sar | .and => some .and | .or => some .or | .xor => some .xor | .evmByte => some .byte
  | .evmSignExtend => some .signextend
  | _ => none

end Fe.Sonatina.Stage3.Place.KbDemand

namespace Fe.Sonatina.Stage3.Place.KbBits

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps.Schemas

/-- Known bits of some values (a value listed more than once has the first). -/
abbrev KFacts := List (Nat × KB)

/-- The fact of an operand: an immediate of 256 bits is exact, a value has its claim. -/
def opKB (K : KFacts) : Operand → Option KB
  | .imm w c => if w = 256 ∧ c < W then some (KB.exact c) else none
  | .var v => K.lookup v

/-- The value of an immediate of 256 bits. -/
def imm256 : Operand → Option Nat
  | .imm w c => if w = 256 then some c else none
  | .var _ => none

/-- The fact of `op a b` where an operand may have no claim, from an immediate operand (the first one): `and` with an immediate
    other than the full mask, `or` with a nonzero one. -/
def partialKB (op : BinOp) (a b : Operand) : Option KB :=
  match op, (imm256 a).orElse fun _ => imm256 b with
  | .and, some m => if m < Steps.Schemas.M then some ⟨Steps.Schemas.M ^^^ m, 0⟩ else none
  | .or, some c => if 0 < c ∧ c < W then some ⟨0, c⟩ else none
  | _, _ => none

/-- The fact of the result of statement `s`: a binary operation with one result (bound, it fits: an integer below `2 ^ 256`). -/
def resultKB (K : KFacts) (s : HStmt) : Option KB :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match KbDemand.binOp2? op, opKB K a, opKB K b with
    | some o, some ka, some kb => some (transfer2 o ka kb)
    | _, _, _ => partialKB op a b
  | _, _ => none

/-- The claims after statement `s`: those of the values it does not define, and its result's. -/
def kstep (K : KFacts) (s : HStmt) : KFacts :=
  let K' := K.filter fun p => !(s.dsts.map (·.1)).contains p.1
  match s.dsts, resultKB K s with
  | [(v, _)], some k => (v, k) :: K'
  | _, _ => K'

/-- The claims before statement `k` of a block: none at its entry. -/
def kTake (blk : HBlock) (k : Nat) : KFacts := (blk.body.take k).foldl kstep []

/-- `evm_signextend b x` of an immediate `b` and a value `x`: `(v, b, x)`. -/
def sextOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .evmSignExtend (.imm 256 b) (.var x)) => some (v, b, x)
  | _, _ => none

/-- The claims say `x` is an integer whose bits from `8 b + 7` up are zero: `evm_signextend b x` is `x`. -/
def sextOk (K : KFacts) (b x : Nat) : Bool :=
  b < 31 && (K.lookup x).any fun k => k.allZero (Steps.Schemas.M ^^^ lowMask (8 * b + 7))

/-! ## `NatMap`-backed known bits along a block -/

/-- `NatMap`-backed known bits (`none` erases a redefined value). -/
abbrev KMap := Steps.NatMap (Option KB)

/-- Look up a variable's known bits in `KM`. -/
def kmapGet (KM : KMap) (v : Nat) : Option KB := (KM.find? v).join

/-- Map-backed `opKB`. -/
def opKBM (KM : KMap) : Operand → Option KB
  | .imm w c => if w = 256 ∧ c < W then some (KB.exact c) else none
  | .var v => kmapGet KM v

/-- Map-backed `resultKB`. -/
def resultKBM (KM : KMap) (s : HStmt) : Option KB :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match KbDemand.binOp2? op, opKBM KM a, opKBM KM b with
    | some o, some ka, some kb => some (transfer2 o ka kb)
    | _, _, _ => partialKB op a b
  | _, _ => none

/-- Map-backed `kstep` (O(log |K|) instead of O(|K|) list filter). -/
def kstepM (KM : KMap) (s : HStmt) : KMap :=
  let r := resultKBM KM s
  let KM' := s.dsts.foldl (fun m d => m.insert d.1 none) KM
  match s.dsts, r with
  | [(v, _)], some k => KM'.insert v (some k)
  | _, _ => KM'

/-- Map-backed `sextOk`. -/
def sextOkM (KM : KMap) (b x : Nat) : Bool :=
  b < 31 && (kmapGet KM x).any fun k => k.allZero (Steps.Schemas.M ^^^ lowMask (8 * b + 7))

end Fe.Sonatina.Stage3.Place.KbBits

namespace Fe.Sonatina.Stage3.Place.KbAlias

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.KbBits (kTake kstep sextOf sextOk)

/-- `v = or x 0`, `v = or 0 x`, `v = xor x 0`, `v = xor 0 x`, with `x` a value and any width of immediate zero. -/
def identityOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .or (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .or (.imm _ 0) (.var x)) => some (v, x)
  | [(v, _)], .base (.bin .xor (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .xor (.imm _ 0) (.var x)) => some (v, x)
  | _, _ => none

/-- The value of `op x x`: true for the comparisons that hold of equal words. -/
def selfCmp : CmpOp → Bool
  | .le | .ge | .sle | .sge | .eq => true
  | _ => false

/-- An immediate zero, of any width. -/
def zeroImm : Operand → Bool
  | .imm _ 0 => true
  | _ => false

/-- The known bits `K` say the two operands differ: some bit is known zero in one and known one in the other. -/
def kConflict (K : KbBits.KFacts) (a b : Operand) : Bool :=
  match KbBits.opKB K a, KbBits.opKB K b with
  | some ka, some kb => ka.conflict kb
  | _, _ => false

/-- The value of `cmp op a b` whenever it runs (H compares the operands' words, a pointer's included): `op a a` (`selfCmp`);
    an unsigned comparison with an immediate zero that no word decides otherwise (`gt 0 b` and `lt a 0` are false, `ge a 0` and
    `le 0 b` are true); `eq`/`ne` of operands whose known bits `K` conflict (false/true). -/
def cmpDecide (K : KbBits.KFacts) (op : CmpOp) (a b : Operand) : Option Bool :=
  if a == b then some (selfCmp op)
  else if op == .gt && zeroImm a || op == .lt && zeroImm b then some false
  else if op == .ge && zeroImm b || op == .le && zeroImm a then some true
  else if (op == .eq || op == .ne) && kConflict K a b then some (op == .ne)
  else none

/-- Map-backed `kConflict`. -/
def kConflictM (KM : KbBits.KMap) (a b : Operand) : Bool :=
  match KbBits.opKBM KM a, KbBits.opKBM KM b with
  | some ka, some kb => ka.conflict kb
  | _, _ => false

/-- Map-backed `cmpDecide`. -/
def cmpDecideM (KM : KbBits.KMap) (op : CmpOp) (a b : Operand) : Option Bool :=
  if a == b then some (selfCmp op)
  else if op == .gt && zeroImm a || op == .lt && zeroImm b then some false
  else if op == .ge && zeroImm b || op == .le && zeroImm a then some true
  else if (op == .eq || op == .ne) && kConflictM KM a b then some (op == .ne)
  else none

/-- Map-backed `cmpConst`. -/
def cmpConstM (KM : KbBits.KMap) (s : HStmt) : Option (Nat × Bool) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) => (cmpDecideM KM op a b).map (v, ·)
  | _, _ => none

/-- `v = cmp op a b` that `cmpDecide` decides, with its value. -/
def cmpConst (K : KbBits.KFacts) (s : HStmt) : Option (Nat × Bool) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) => (cmpDecide K op a b).map (v, ·)
  | _, _ => none

/-- The mask `and xd m` at statement `k` of block `b` is redundant: by the integer claims `R` there, or by the guarded difference
    the facts of the guard (`gTake`, from the claims about the words `RW` at the end of the block's predecessor) give `xd`. -/
def maskOk (T : Transfer) (f : HFunc) (R RW : Hint) (b : HBlock) (k xd m : Nat) : Bool :=
  maskRedundant (factsTakeT T R b k) xd m || maskRedundant ⟨(gTake T f R RW b k).iv, []⟩ xd m

/-- Pure-fold version of `entryOkAt` using `BranchPrune.foldOfPure` (no `Interp`/`EVMLean`/`Mathlib`). -/
def entryOkAtPure (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint)
    (LM : Steps.NatMap Operand) (b : HBlock) (k : Nat) (s : HStmt) (v : Nat) (t : Operand) : Bool :=
  let ok (xd : Nat) : Bool := (t == .var xd || LM.find? xd == some t) &&
    useOk D dom b.id k t && useOk D dom b.id k (.var xd)
  match identityOf s with
  | some (v', xd) => v' == v && ok xd
  | none => match fitIdOf s with
    | some (v', xd) => v' == v && ok xd
    | none => match maskOf s with
      | some (v', xd, m) => v' == v && maskOk T f R RW b k xd m && ok xd
      | none => match sextOf s with
        | some (v', bi, xd) => v' == v && sextOk (kTake b k) bi xd && ok xd
        | none => match BranchPrune.foldOfPure s with
          | some (v', w, n) => v' == v && t == .imm w n
          | none => s.dsts.map (·.1) == [v] &&
              (match decidedBy (factsTakeT T R b k) s v with
                | some bb => t == .imm 1 (if bb then 1 else 0)
                | none => match cmpConst (kTake b k) s with
                  | some (v', bb) => v' == v && t == .imm 1 (if bb then 1 else 0)
                  | none => false)

/-- Pure-fold version of `entryOkAtStepped` using `BranchPrune.foldOfPure` and stepped `FM`/`KM`. -/
def entryOkAtSteppedPure (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint)
    (LM : Steps.NatMap Operand) (FM : RangeH.FactsM) (KM : KbBits.KMap) (b : HBlock) (k : Nat) (s : HStmt)
    (v : Nat) (t : Operand) : Bool :=
  let ok (xd : Nat) : Bool := (t == .var xd || LM.find? xd == some t) &&
    useOk D dom b.id k t && useOk D dom b.id k (.var xd)
  match identityOf s with
  | some (v', xd) => v' == v && ok xd
  | none => match fitIdOf s with
    | some (v', xd) => v' == v && ok xd
    | none => match maskOf s with
      | some (v', xd, m) => v' == v &&
          ((FM.getIv xd).any (·.hi ≤ m) || maskRedundant ⟨(gTake T f R RW b k).iv, []⟩ xd m) && ok xd
      | none => match sextOf s with
        | some (v', bi, xd) => v' == v && KbBits.sextOkM KM bi xd && ok xd
        | none => match BranchPrune.foldOfPure s with
          | some (v', w, n) => v' == v && t == .imm w n
          | none => s.dsts.map (·.1) == [v] &&
              (match decidedByM FM s v with
                | some bb => t == .imm 1 (if bb then 1 else 0)
                | none => match cmpConstM KM s with
                  | some (v', bb) => v' == v && t == .imm 1 (if bb then 1 else 0)
                  | none => false)

/-- Single forward pass over `post` verifying `entryOkAtSteppedPure` for all entries in `kMap`. -/
def bodyWalkEntriesPure (sm : StepM) (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree)
    (R RW : Hint) (LM : Steps.NatMap Operand) (b : HBlock) (kMap : Steps.NatMap (List (Nat × Operand))) :
    Nat → RangeH.FactsM → KbBits.KMap → List HStmt → Bool
  | _, _, _, [] => true
  | k, FM, KM, s :: rest =>
    let okHere := match kMap.find? k with
      | none => true
      | some es => es.all fun (v, t) => entryOkAtSteppedPure T f D dom R RW LM FM KM b k s v t
    okHere && bodyWalkEntriesPure sm T f D dom R RW LM b kMap (k + 1) (sm none FM s) (KbBits.kstepM KM s) rest

/-- Single-pass `aliasWfM` using pure constant folding (`BranchPrune.foldOfPure`) and `bodyWalkEntriesPure`. -/
def aliasWfFastPure (sm : StepM) (T : Transfer) (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def)
    (dom : Steps.DomTree) (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let LM : Steps.NatMap Operand := .ofList L
  let RM : Steps.NatMap (List (Nat × Iv)) := .ofList R
  let isDirect (s : HStmt) : Bool :=
    (identityOf s).isSome || (fitIdOf s).isSome || (BranchPrune.foldOfPure s).isSome
  let byBlk : Steps.NatMap (Steps.NatMap (List (Nat × Operand))) :=
    L.foldl (fun acc (v, t) =>
      match dm.find? v with
      | some (bId, k, s) =>
        if isDirect s then acc
        else
          let km := (acc.find? bId).getD .empty
          acc.insert bId (km.insert k ((v, t) :: (km.find? k).getD []))
      | none => acc) .empty
  let okWalk := f.blocks.all fun b =>
    match byBlk.find? b.id with
    | none => true
    | some kMap => bodyWalkEntriesPure sm T f D dom R RW LM b kMap 0 (RangeH.FactsM.ofList ((RM.find? b.id).getD [])) .empty b.body
  okWalk && L.all fun (v, t) =>
    match dm.find? v with
    | some (bId, k, s) =>
      match bm.find? bId with
      | some b =>
        if isDirect s then entryOkAtPure T f D dom R RW LM b k s v t
        else match byBlk.find? bId with
          | some kMap => ((kMap.find? k).getD []).contains (v, t)
          | none => false
      | none => false
    | none => false

/-- Witness-verified `KbAlias` check (`code = false` for `Transfer.int`, `code = true` for `Transfer.code`):
    verifies precomputed integer claims `R`, word claims `RW`, and alias table `L` without running
    `deriveHintTM`, `wordHintWith`, or `aliasesM` in the kernel (`KbAlias.checkWitness_sound`). -/
def checkWitness (code : Bool) (structs : List (String × List Ty)) (globals : List HGlobal)
    (f₁ f₂ : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let sm : StepM := if code then codeStepM else stepFactsM
  let T : Transfer := if code then .code else .int
  let S := DomScope.of f₁
  if !hPreWith S.skel S.dom then false
  else
    let okNil := f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
    if !okNil then false
    else
      let bm := f₁.blockMap
      let dm := f₁.defMap
      let preds := if R.isEmpty && RW.isEmpty then .empty else predMap f₁
      let okR := R.isEmpty || hintOkWithM sm T f₁ S.dom.reach preds R
      let okRW := RW.isEmpty || hintOkWithM wstepM .word f₁ S.dom.reach preds RW
      okR && okRW &&
        aliasWfFastPure sm T f₁ bm S.defs S.dom dm R RW L &&
        AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂

/-- Witness-verified `KbAlias` check with a precomputed dominator tree `TD`
    (`KbAlias.checkWitnessWithDom_sound`). -/
def checkWitnessWithDom (code : Bool) (structs : List (String × List Ty)) (globals : List HGlobal)
    (TD : Steps.DomTree) (f₁ f₂ : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let sm : StepM := if code then codeStepM else stepFactsM
  let T : Transfer := if code then .code else .int
  let S := DomScope.ofWithDom f₁ TD
  if !hPreWith S.skel S.dom then false
  else
    let okNil := f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
    if !okNil then false
    else
      let bm := f₁.blockMap
      let dm := f₁.defMap
      let preds := if R.isEmpty && RW.isEmpty then .empty else predMap f₁
      let okR := R.isEmpty || hintOkWithM sm T f₁ S.dom.reach preds R
      let okRW := RW.isEmpty || hintOkWithM wstepM .word f₁ S.dom.reach preds RW
      okR && okRW &&
        aliasWfFastPure sm T f₁ bm S.defs S.dom dm R RW L &&
        AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂

end Fe.Sonatina.Stage3.Place.KbAlias
