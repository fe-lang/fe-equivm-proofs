import Fe.Sonatina.Cfg.TunnelCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck
import Fe.Sonatina.Stage3.Steps.CaeCheck

/-!
# Lightweight `BranchPruneRange` checker definitions

Pure executable definitions for `Cfg.BrConst` (`termOk`, `blockOk`, `checkFunc`), `RangeRel`
(`addImmOf`, `subImmOf`, `decideOff`, `decideOffRev`, `offOfM`, `noWrapM`, `relFwdFM`, `relRevFM`,
`decidedRelFM`, `tzNat`, `tzStmt`, `tzDepth`, `tzOfM`, `alignedZeroM`, `decidedAlignM`), and
`BranchPrune` (`tailOk`, `wfZFast`, `wfRFast`, `checkWitnessR`, `checkWitnessZ`), with no
dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.BrConst

open Fe.Sonatina Fe.Sonatina.H

/-- The terminator `t'` of the output's block is the input block `b`'s, or the `jump` to the target that
    `b`'s `br` on an immediate takes. -/
def termOk (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br (.imm _ k) nz z), .base (.jump d) => d == if k != 0 then nz else z
    | _, _ => false

def blockOk (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termOk b b'.term

/-- `c` is `g` with some branches on an immediate made jumps to the target they take. -/
def checkFunc (g c : HFunc) : Bool :=
  c.name == g.name && decide (c.params = g.params) && c.blocks.length == g.blocks.length &&
    (c.blocks.zip g.blocks).all fun p => blockOk p.2 p.1

end Fe.Sonatina.Cfg.BrConst

namespace Fe.Sonatina.Stage3.Place.RangeRel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

/-- `s` is `add q c` or `add c q` of one result, `c` an immediate of 256 bits below `2 ^ 256`: `c`. -/
def addImmOf (s : HStmt) (q : Nat) : Option Nat :=
  match s.dsts, s.inst with
  | [_], .base (.bin .add (.var y) (.imm 256 c)) => if y = q ∧ c < 2 ^ 256 then some c else none
  | [_], .base (.bin .add (.imm 256 c) (.var y)) => if y = q ∧ c < 2 ^ 256 then some c else none
  | _, _ => none

/-- `s` is `sub p c` of one result, `c` an immediate of 256 bits below `2 ^ 256`: `c`. -/
def subImmOf (s : HStmt) (p : Nat) : Option Nat :=
  match s.dsts, s.inst with
  | [_], .base (.bin .sub (.var y) (.imm 256 c)) => if y = p ∧ c < 2 ^ 256 then some c else none
  | _, _ => none

/-- `op p q` where `word p = word q + c`. -/
def decideOff : CmpOp → Nat → Option Bool
  | .lt, _ => some false
  | .le, c => some (c == 0)
  | .gt, c => some (c != 0)
  | .ge, _ => some true
  | .eq, c => some (c == 0)
  | .ne, c => some (c != 0)
  | _, _ => none

/-- `op p q` where `word q = word p + c`. -/
def decideOffRev : CmpOp → Nat → Option Bool
  | .lt, c => some (c != 0)
  | .le, _ => some true
  | .gt, _ => some false
  | .ge, c => some (c == 0)
  | .eq, c => some (c == 0)
  | .ne, c => some (c != 0)
  | _, _ => none

/-- `decidedRel` using a precomputed `defMap`. -/
def offOfM (dm : Steps.NatMap (Nat × Nat × HStmt)) (p q : Nat) : Option Nat :=
  ((dm.find? p).bind fun d => addImmOf d.2.2 q).or ((dm.find? q).bind fun d => subImmOf d.2.2 p)

/-- `noWrap` reading intervals from map-backed `FactsM` (`noWrapM_eq`). -/
def noWrapM (F FW : RangeH.FactsM) (p q c : Nat) : Bool :=
  (F.getIv q).any (fun i => i.hi + c < 2 ^ 256) || (FW.getIv q).any (fun i => i.hi + c < 2 ^ 256) ||
    (F.getIv p).any (fun i => c ≤ i.lo) || (FW.getIv p).any (fun i => c ≤ i.lo)

/-- `relFwdM` reading intervals from `FactsM`. -/
def relFwdFM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.FactsM) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOfM dm p q with
  | some c => if noWrapM F FW p q c then decideOff op c else none
  | none => none

/-- `relRevM` reading intervals from `FactsM`. -/
def relRevFM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.FactsM) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOfM dm q p with
  | some c => if noWrapM F FW q p c then decideOffRev op c else none
  | none => none

/-- `decidedRelM` reading intervals from `FactsM` with lazy short-circuiting (`decidedRelFM_eq`). -/
def decidedRelFM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.FactsM) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.cmp op (.var p) (.var q)) =>
    if v' = v then
      match relFwdFM dm F FW op p q with
      | some b => some b
      | none => relRevFM dm F FW op p q
    else none
  | _, _ => none

/-- At most `n` trailing zero bits of `c` (`n` for `0`): `2 ^ tzNat n c` divides `c`. -/
def tzNat : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => if c % 2 = 0 then tzNat n (c / 2) + 1 else 0

/-- The known low zero bits of the result of `s` from those of its operands (`tz`): `shl k y` with an immediate `k`, and `add c y`,
    `add x c` with an immediate `c`. -/
def tzStmt (tz : Operand → Nat) (s : HStmt) : Nat :=
  match s.dsts, s.inst with
  | [_], .base (.bin .shl (.imm 256 k) y) => if k < 256 then min 256 (k + tz y) else 256
  | [_], .base (.bin .add (.imm 256 c) y) => min (tzNat 256 c) (tz y)
  | [_], .base (.bin .add (.var x) (.imm 256 c)) => min (tzNat 256 c) (tz (.var x))
  | _, _ => 0

/-- The levels `tzOf` follows. -/
def tzDepth : Nat := 8

/-- `decidedAlign` using a precomputed `defMap`. -/
def tzOfM (dm : Steps.NatMap (Nat × Nat × HStmt)) : Nat → Operand → Nat
  | 0, _ => 0
  | _ + 1, .imm 256 c => tzNat 256 c
  | _ + 1, .imm _ _ => 0
  | n + 1, .var x =>
    match dm.find? x with
    | some (_, _, s) => tzStmt (tzOfM dm n) s
    | none => 0

def alignedZeroM (dm : Steps.NatMap (Nat × Nat × HStmt)) (a : Nat) : Bool :=
  match dm.find? a with
  | some (_, _, s) => match s.dsts, s.inst with
    | [_], .base (.bin .and x (.imm 256 m)) => decide (m < 2 ^ tzOfM dm tzDepth x)
    | [_], .base (.bin .and (.imm 256 m) x) => decide (m < 2 ^ tzOfM dm tzDepth x)
    | _, _ => false
  | none => false

def decidedAlignM (dm : Steps.NatMap (Nat × Nat × HStmt)) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.isZero (.var a)) => if v' = v ∧ alignedZeroM dm a = true then some true else none
  | _, _ => none

end Fe.Sonatina.Stage3.Place.RangeRel

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## Hop C (`BranchPruneC`) -/

/-- `v ↦ o` is located at the entry of a block as `AtEntry` asks, as a check. -/
def atEntryB (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.phis.any fun φ => φ.dst == v &&
    φ.incoming.all (fun q => !(f.blocks.any fun pb => pb.id == q.2 && pb.term.succs.contains b.id) || q.1 == o) &&
    match o with
    | .imm _ _ => true
    | .var x => !(b.phis.any (·.dst == x)) && useOk D T b.id 0 (.var x)

/-- The phis of `f` that `f'` lacks. -/
def droppedPhis (f f' : HFunc) : List Nat :=
  let ids' := f'.idSet
  f.blocks.flatMap fun b => b.phis.filterMap fun φ => if inSet ids' φ.dst then none else some φ.dst

/-- A round: each phi `f'` lacks all of whose entries are one operand that is no phi the round folds, aliased to it. -/
def entriesOf (f f' : HFunc) : List (Nat × Operand) :=
  let ids' := f'.idSet
  let dropped := natSet (droppedPhis f f')
  f.blocks.flatMap fun b => b.phis.filterMap fun φ =>
    if inSet ids' φ.dst then none else
    match φ.incoming with
    | [] => none
    | q :: qs =>
      if qs.all (·.1 == q.1) && (match q.1 with | .var x => !inSet dropped x | .imm _ _ => true) then
        some (φ.dst, q.1)
      else none

/-- The function after a round: the uses of the aliased phis replaced, and the phis removed. -/
def nextOf (f : HFunc) (L : List (Nat × Operand)) : HFunc :=
  let g := mapFunc L f
  let lset := natSet (L.map (·.1))
  { g with blocks := g.blocks.map fun b => { b with phis := b.phis.filter fun φ => !inSet lset φ.dst } }

/-- Map each phi destination of `f` to its block and phi (`phiMap_mem`). -/
def phiMap (f : HFunc) : Steps.NatMap (HBlock × Phi) :=
  f.blocks.foldr (fun b m => b.phis.foldr (fun φ m => m.insert φ.dst (b, φ)) m) .empty

/-- `atEntryB` using precomputed `blockMap` and `phiMap` (`atEntry_of_BM`). -/
def atEntryBM (bm : Steps.NatMap HBlock) (pm : Steps.NatMap (HBlock × Phi)) (D : Steps.NatMap Steps.Def)
    (T : Steps.DomTree) (v : Nat) (o : Operand) : Bool :=
  match pm.find? v with
  | some (b, φ) =>
    φ.dst == v &&
      φ.incoming.all (fun q => !(match bm.find? q.2 with | some pb => pb.term.succs.contains b.id | none => false) || q.1 == o) &&
      match o with
      | .imm _ _ => true
      | .var x => !(b.phis.any (·.dst == x)) && useOk D T b.id 0 (.var x)
  | none => false

/-- A round as a check: the entries are located at block entries, and the phis are the dead code of the substituted function. -/
def roundB (structs : List (String × List Ty)) (globals : List HGlobal) (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of f
  let bm := f.blockMap
  let pm := phiMap f
  hPreWith S.skel S.dom && L.all (fun p => atEntryBM bm pm S.defs S.dom p.1 p.2) &&
    AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L f) (nextOf f L)

/-- `roundB` reusing a supplied validated dominator tree `T` (e.g. Euler-stripped `f₂.dom`). -/
def roundBWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (T : Steps.DomTree)
    (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let sk := f.skel
  let defs := Steps.defsOf sk
  let bm := f.blockMap
  let pm := phiMap f
  hPreWith sk T && L.all (fun p => atEntryBM bm pm defs T p.1 p.2) &&
    AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L f) (nextOf f L)

/-- The rounds, at most `n`, from `f` to `f'`. -/
def foldPhis (structs : List (String × List Ty)) (globals : List HGlobal) : Nat → HFunc → HFunc → Bool
  | 0, f, f' => decide (f = f')
  | n + 1, f, f' =>
    decide (f = f') ||
      (let L := entriesOf f f'
       !L.isEmpty && roundB structs globals f L && foldPhis structs globals n (nextOf f L) f')

/-- `foldPhis` reusing a single supplied dominator tree `T` across all rounds (`nextOf` preserves CFG). -/
def foldPhisWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (T : Steps.DomTree) :
    Nat → HFunc → HFunc → Bool
  | 0, f, f' => decide (f = f')
  | n + 1, f, f' =>
    decide (f = f') ||
      (let L := entriesOf f f'
       !L.isEmpty && roundBWithDom structs globals T f L && foldPhisWithDom structs globals T n (nextOf f L) f')

/-! ## Tail check (`BranchPrune`) -/

/-- `f₁` with the terminators `f'` has where they are a branch on an immediate made the jump it takes. -/
def jumpsOf (f₁ f' : HFunc) : HFunc :=
  let bm' := f'.blockMap
  { f₁ with blocks := f₁.blocks.map fun b => match bm'.find? b.id with
    | some b' => if BrConst.termOk b b'.term then { b with term := b'.term } else b
    | none => b }

/-- `f₁` without the blocks `f'` lacks, and each phi with the entries of the predecessors that are gone dropped. -/
def restrictF (f₁ f' : HFunc) : HFunc :=
  let bm' := f'.blockMap
  let bs := f₁.blocks.filter fun b => (bm'.find? b.id).isSome
  let liveMap : Steps.NatMap (Steps.NatMap Unit) :=
    bs.foldl (fun m p =>
      p.term.succs.foldl (fun m s =>
        let ps := (m.find? s).getD .empty
        m.insert s (ps.insert p.id ())) m) .empty
  { f₁ with blocks := bs.map fun b =>
    if b.phis.isEmpty then b
    else
      let ps := (liveMap.find? b.id).getD .empty
      { b with phis := b.phis.map fun φ => { φ with incoming := φ.incoming.filter fun q => (ps.find? q.2).isSome } } }

/-- What comes after hop A, whichever way the conditions were decided: `f'` is `f₁`, the function with the decided conditions
    replaced by their immediates, with the branches on immediates made jumps, the blocks that leaves unreachable removed, the phi
    entries of the predecessors that are gone dropped and the phis left with one operand folded into it. -/
def tailOk (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f' : HFunc) : Bool :=
  let f₁j := jumpsOf f₁ f'
  let f₂ := restrictF f₁j f'
  BrConst.checkFunc f₁ f₁j && checkTunnelH f₁j f₂ &&
    foldPhis structs globals (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f'

/-- `tailOk` reusing a supplied dominator tree `T₂` for `f₂` across all phi-folding rounds. -/
def tailOkWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (T₂ : Steps.DomTree)
    (f₁ f' : HFunc) : Bool :=
  let f₁j := jumpsOf f₁ f'
  let f₂ := restrictF f₁j f'
  BrConst.checkFunc f₁ f₁j && checkTunnelH f₁j f₂ &&
    foldPhisWithDom structs globals T₂ (f₂.blocks.foldl (fun n b => n + b.phis.length) 0) f₂ f'

/-! ## CAE-claims arm (`BranchPruneZ`) -/

/-- The value of the comparison or `is_zero` `v` that the one-result statement `s` makes, decided by the intervals `iv` of its operands'
    words: an unsigned comparison, `eq` or `ne` (`Iv.decideU`; `is_zero a` is `eq a 0`). -/
def ivDecided (iv : Operand → Option Iv) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.cmp op a b) => if v' = v then (iv a).bind fun ia => (iv b).bind (Iv.decideU op ia) else none
  | [(v', _)], .base (.isZero a) => if v' = v then (iv a).bind fun ia => Iv.decideU .eq ia (Iv.point 0) else none
  | _, _ => none

/-- `selfOf` as the value of the comparison `v`. -/
def selfDecided (s : HStmt) (v : Nat) : Option Bool :=
  (selfOf s).bind fun (v', _, n) => if v' = v then some (n == 1) else none

/-- `decidedZM` using already-stepped map-backed `FactsM` and lazy short-circuiting (`decidedZFM_eq`). -/
def decidedZFM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (FM FWM FZM : RangeH.FactsM) (s : HStmt) (v : Nat) : Option Bool :=
  match ivDecided (Cae.ivAtFM tys dm FM FWM FZM) s v with
  | some b => some b
  | none =>
    match RangeRel.decidedRelFM dm FM FWM s v with
    | some b => some b
    | none => selfDecided s v

/-- Single-pass per-block walker for `wfZFast`. -/
def wfZWalk (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (RW : Hint) (blk : HBlock)
    (atK : Steps.NatMap (List (Nat × Operand))) (maxK : Nat) :
    Nat → List HStmt → RangeH.FactsM → RangeH.FactsM → RangeH.FactsM → Bool
  | _, [], _, _, _ => true
  | k, s :: ss, FM, FWM, FZM =>
    if maxK < k then true
    else
      let okHere := match atK.find? k with
        | none => true
        | some qs => qs.all fun p =>
            (s.dsts.map (·.1) == [p.1] &&
              match decidedZFM tys dm FM FWM FZM s p.1 with
              | some bb => p.2 == .imm 1 (if bb then 1 else 0)
              | none => false) ||
            (p.2 == .imm 1 0 &&
              (match s.dsts with
                | [_, (o, .int 1)] => o == p.1
                | _ => false) && (Cae.plainOf s.inst).isSome &&
              Cae.flagFalseFM f bm D TD tys dm RW FM FWM FZM blk s)
      okHere && wfZWalk f bm D TD tys dm RW blk atK maxK (k + 1) ss
        (Cae.zextStepM tys none FM s) (wstepM none FWM s) (Cae.wzStepM tys none FZM s)

/-- Single-pass per-block `wfZBM` using map-backed `FactsM` (`wfZ_of_wfZFast`). -/
def wfZFast (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW RZ : Hint)
    (L : List (Nat × Operand)) : Bool :=
  match Cae.groupFlags dm L with
  | none => false
  | some (bIds, byBlk) =>
    let RM := Steps.NatMap.ofList R
    let RWM := Steps.NatMap.ofList RW
    let RZM := Steps.NatMap.ofList RZ
    bIds.all fun bId =>
      match byBlk.find? bId, bm.find? bId with
      | some (maxK, atK), some blk =>
        wfZWalk f bm D TD tys dm RW blk atK maxK 0 blk.body
          (RangeH.FactsM.ofList ((RM.find? bId).getD []))
          (RangeH.FactsM.ofList ((RWM.find? bId).getD []))
          (RangeH.FactsM.ofList ((RZM.find? bId).getD []))
      | _, _ => false

/-! ## Range-claims arm (`BranchPruneRange`) -/

/-- `decidedRM` using already-stepped map-backed `FactsM` and lazy short-circuiting (`decidedRFM_eq`). -/
def decidedRFM (dm : Steps.NatMap (Nat × Nat × HStmt)) (FM FWM : RangeH.FactsM) (s : HStmt) (v : Nat) :
    Option Bool :=
  match decidedByM FM s v with
  | some b => some b
  | none =>
    match decidedByM FWM s v with
    | some b => some b
    | none =>
      match RangeRel.decidedRelFM dm FM FWM s v with
      | some b => some b
      | none => RangeRel.decidedAlignM dm s v

/-- Single-pass per-block walker for `wfRFast`. -/
def wfRWalk (dm : Steps.NatMap (Nat × Nat × HStmt)) (atK : Steps.NatMap (List (Nat × Operand)))
    (maxK : Nat) : Nat → List HStmt → RangeH.FactsM → RangeH.FactsM → Bool
  | _, [], _, _ => true
  | k, s :: ss, FM, FWM =>
    if maxK < k then true
    else
      let okHere := match atK.find? k with
        | none => true
        | some qs => qs.all fun p =>
            s.dsts.map (·.1) == [p.1] &&
              match decidedRFM dm FM FWM s p.1 with
              | some bb => p.2 == .imm 1 (if bb then 1 else 0)
              | none => false
      okHere && wfRWalk dm atK maxK (k + 1) ss (stepFactsM none FM s) (wstepM none FWM s)

/-- Single-pass per-block `wfRBM` using map-backed `FactsM` (`wfR_of_wfRFast`). -/
def wfRFast (bm : Steps.NatMap HBlock) (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint)
    (L : List (Nat × Operand)) : Bool :=
  match Cae.groupFlags dm L with
  | none => false
  | some (bIds, byBlk) =>
    let RM := Steps.NatMap.ofList R
    let RWM := Steps.NatMap.ofList RW
    bIds.all fun bId =>
      match byBlk.find? bId, bm.find? bId with
      | some (maxK, atK), some blk =>
        wfRWalk dm atK maxK 0 blk.body
          (RangeH.FactsM.ofList ((RM.find? bId).getD []))
          (RangeH.FactsM.ofList ((RWM.find? bId).getD []))
      | _, _ => false

/-- Witness-passing `checkFuncR` for the `rangeSim` arm: verifies explicit `(L, R, RW)` without
    running `decideOf`, `deriveHintTM`, or `wordHintWith` inside the kernel (`checkWitnessR_sound`). -/
def checkWitnessR (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc)
    (L : List (Nat × Operand)) (R RW : Hint) : Bool :=
  tailOk structs globals (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.of f
    hPreWith S.skel S.dom &&
      let preds := predMap f
      hintOkWithM stepFactsM .int f S.dom.reach preds R &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          wfRFast f.blockMap f.defMap R RW L

/-- Witness-passing `checkFuncR` for the `zSim` arm: verifies explicit `(L, RI, RW, RZ)` without
    running `decideOf` or hint derivation inside the kernel (`checkWitnessZ_sound`). -/
def checkWitnessZ (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc)
    (L : List (Nat × Operand)) (RI RW RZ : Hint) : Bool :=
  tailOk structs globals (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.of f
    hPreWith S.skel S.dom &&
      let preds := predMap f
      let tys := f.tyMap
      hintOkWithM (Cae.zextStepM tys) ⟨Cae.zextStep tys, fun _ => []⟩ f S.dom.reach preds RI &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          hintOkWithM (Cae.wzStepM tys) ⟨Cae.wzStep tys, wentry⟩ f S.dom.reach preds RZ &&
            wfZFast f f.blockMap S.defs S.dom tys f.defMap RI RW RZ L

/-- Witness-passing `checkWitnessR` reusing a supplied dominator tree `T₂` for `tailOkWithDom`. -/
def checkWitnessRWithTailDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (T₂ : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (R RW : Hint) : Bool :=
  tailOkWithDom structs globals T₂ (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.of f
    hPreWith S.skel S.dom &&
      let preds := predMap f
      hintOkWithM stepFactsM .int f S.dom.reach preds R &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          wfRFast f.blockMap f.defMap R RW L

/-- Witness-passing `checkWitnessZ` reusing a supplied dominator tree `T₂` for `tailOkWithDom`. -/
def checkWitnessZWithTailDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (T₂ : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (RI RW RZ : Hint) : Bool :=
  tailOkWithDom structs globals T₂ (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.of f
    hPreWith S.skel S.dom &&
      let preds := predMap f
      let tys := f.tyMap
      hintOkWithM (Cae.zextStepM tys) ⟨Cae.zextStep tys, fun _ => []⟩ f S.dom.reach preds RI &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          hintOkWithM (Cae.wzStepM tys) ⟨Cae.wzStep tys, wentry⟩ f S.dom.reach preds RZ &&
            wfZFast f f.blockMap S.defs S.dom tys f.defMap RI RW RZ L

/-- Witness-passing `checkWitnessR` verifying an explicit dominator tree `T` for `f`. -/
def checkWitnessRWithDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (T : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (R RW : Hint) : Bool :=
  tailOk structs globals (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.ofWithDom f T
    hPreWith S.skel S.dom &&
      let preds := predMap f
      hintOkWithM stepFactsM .int f S.dom.reach preds R &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          wfRFast f.blockMap f.defMap R RW L

/-- Witness-passing `checkWitnessR` verifying explicit dominator trees `T` for `f` and `T₂` for `tailOkWithDom`. -/
def checkWitnessRWithDoms (structs : List (String × List Ty)) (globals : List HGlobal)
    (T T₂ : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (R RW : Hint) : Bool :=
  tailOkWithDom structs globals T₂ (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.ofWithDom f T
    hPreWith S.skel S.dom &&
      let preds := predMap f
      hintOkWithM stepFactsM .int f S.dom.reach preds R &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          wfRFast f.blockMap f.defMap R RW L

/-- Witness-passing `checkWitnessZ` verifying an explicit dominator tree `T` for `f`. -/
def checkWitnessZWithDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (T : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (RI RW RZ : Hint) : Bool :=
  tailOk structs globals (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.ofWithDom f T
    hPreWith S.skel S.dom &&
      let preds := predMap f
      let tys := f.tyMap
      hintOkWithM (Cae.zextStepM tys) ⟨Cae.zextStep tys, fun _ => []⟩ f S.dom.reach preds RI &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          hintOkWithM (Cae.wzStepM tys) ⟨Cae.wzStep tys, wentry⟩ f S.dom.reach preds RZ &&
            wfZFast f f.blockMap S.defs S.dom tys f.defMap RI RW RZ L

/-- Witness-passing `checkWitnessZ` verifying explicit dominator trees `T` for `f` and `T₂` for `tailOkWithDom`. -/
def checkWitnessZWithDoms (structs : List (String × List Ty)) (globals : List HGlobal)
    (T T₂ : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (RI RW RZ : Hint) : Bool :=
  tailOkWithDom structs globals T₂ (ImmFold.mapFuncM L f) f' &&
    let S := DomScope.ofWithDom f T
    hPreWith S.skel S.dom &&
      let preds := predMap f
      let tys := f.tyMap
      hintOkWithM (Cae.zextStepM tys) ⟨Cae.zextStep tys, fun _ => []⟩ f S.dom.reach preds RI &&
        hintOkWithM wstepM .word f S.dom.reach preds RW &&
          hintOkWithM (Cae.wzStepM tys) ⟨Cae.wzStep tys, wentry⟩ f S.dom.reach preds RZ &&
            wfZFast f f.blockMap S.defs S.dom tys f.defMap RI RW RZ L

end Fe.Sonatina.Stage3.Place.BranchPrune
