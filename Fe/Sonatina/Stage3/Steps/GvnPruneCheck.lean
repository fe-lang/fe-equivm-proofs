import Fe.Sonatina.Stage3.Steps.GvnCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneCheck

/-!
# Lightweight `GvnPrune` checker definitions

Pure executable witness-verified checker (`GvnPrune.checkWitnessPure`) and offline witness planner
(`GvnPrune.planWitnessPure`) for `gvn_prune`, with zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.GvnPrune

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp)

/-- Pure `br` terminator destructuring: returns `(r, nz, z)` for `br (var r) nz z`. -/
def brOfPure : HTerm → Option (Nat × Nat × Nat)
  | .base (.br (.var r) nz z) => some (r, nz, z)
  | _ => none

/-- Pure single-edge step for `onlyPredMapPure`. -/
private def onlyPredStepPure (bId : Nat) (m : NatMap (Option Nat)) (T : Nat) : NatMap (Option Nat) :=
  match m.find? T with
  | none => m.insert T (some bId)
  | some (some P) => if P == bId then m else m.insert T none
  | some none => m

/-- Pure unique-predecessor map: maps target block `T` to `some P` when `P` is the only block
    whose terminator lists `T`, or `none` when multiple distinct blocks list `T`. -/
def onlyPredMapPure (f : HFunc) : NatMap (Option Nat) :=
  f.blocks.foldl (fun m b => b.term.succs.foldl (onlyPredStepPure b.id) m) .empty

/-- Pure mirror of `pinsOfFast`: well-formed pins `(T, r, v)` computed via `onlyPredMapPure` and `G.stmtDefs`. -/
def pinsOfPure (f : HFunc) (G : Gvn.Scope) : List (Nat × Nat × Nat) :=
  let opm := onlyPredMapPure f
  let headId := f.blocks.head?.map (·.id)
  let checkPin (P : HBlock) (T r v : Nat) : Option (Nat × Nat × Nat) :=
    if decide (G.ty r = some (.int 1)) && headId != some T &&
        opm.find? T == some (some P.id) &&
        (match G.stmtDefs.find? r with
          | some (bR, _, sR) => sR.dsts.map (·.1) == [r] && G.dom.anc bR T && bR != T
          | none => false) then some (T, r, v) else none
  f.blocks.flatMap fun P => match brOfPure P.term with
    | some (r, nz, z) =>
      if nz == z then [] else
      ([checkPin P nz r 1, checkPin P z r 0]).filterMap id
    | none => []

/-- Pure mirror of `eqImmOf`: `eq a (imm w n)` or `eq (imm w n) a` on a variable `a`. -/
def eqImmOfPure : HInst → Option (Nat × Nat × Nat)
  | .base (.cmp .eq (.var a) (.imm w n)) => some (a, w, n)
  | .base (.cmp .eq (.imm w n) (.var a)) => some (a, w, n)
  | _ => none

/-- Pure mirror of `wordRead`: comparison or `is_zero`. -/
def wordReadPure : HInst → Bool
  | .base (.cmp ..) => true
  | .base (.isZero _) => true
  | _ => false

/-- Pure mirror of `Gvn.ruleEntryOk` using `Gvn.ruleTargetsPure`. -/
def ruleEntryOkPure (S : Gvn.Scope) (L : List (Nat × Operand)) (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) =>
    decide (s.dsts.map (·.1) = [w]) && Gvn.pureOne s.inst &&
      (Gvn.ruleTargetsPure S (.ofList L) s).contains (some t) &&
      Steps.useOk S.defs S.dom b k t
  | none => false

/-- Like `LicmHoist.entryOkBy`, also allowing both sides' operands to be mapped through `L`. -/
def entryOkByBoth (G : Gvn.Scope) (L : List (Nat × Operand)) (w r : Nat) : Bool :=
  match G.stmtDefs.find? w, G.stmtDefs.find? r with
  | some (bw, kw, sw), some (_, _, sv) =>
    match sw.dsts, sv.dsts with
    | [(w', tyw)], [(r', tyr)] =>
      w' == w && r' == r && decide (tyw = tyr) &&
        Gvn.pureOrFrameInv sw.inst && Gvn.pureOrFrameInv sv.inst &&
        Steps.useOk G.defs G.dom bw kw (.var r) &&
        (decide (sw.inst.mapOps (aliasOp L) = sv.inst) ||
         decide (sw.inst.mapOps (aliasOp L) = sv.inst.mapOps (aliasOp L)))
    | _, _ => false
  | _, _ => false

/-- Pure mirror of `l2OkFI`: each alias entry in `L₂` is justified by later entries via
    `entryOkByBoth` or `ruleEntryOkPure`. -/
def l2OkPure (L₂ : List (Nat × Operand)) (G : Gvn.Scope) : Bool :=
  match L₂ with
  | [] => true
  | p :: L => l2OkPure L G && ((match p.2 with
      | .var r => entryOkByBoth G L p.1 r
      | .imm .. => false) || ruleEntryOkPure G L p.1 p.2)

/-- Pure mirror of `decSelf` using `Gvn.constOfPure`. -/
def decSelfPure (L₂ : List (Nat × Operand)) (s : HStmt) (t : Operand) : Bool :=
  Gvn.pureOne s.inst && Gvn.constOfPure s.dsts (s.inst.mapOps (aliasOp L₂)) == some t

/-- Pure mirror of `decPinM`. -/
def decPinPure (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand)
    (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) : Bool :=
  if !Gvn.pureOne s.inst then false
  else
    let LM : NatMap Operand := .ofList L₂
    let sm := s.inst.mapOps (ImmFold.aliasOpM LM)
    pins.any fun p =>
      t == .imm 1 p.2.2 && G.dom.anc p.1 B && Steps.useOk G.defs G.dom B k (.var p.2.1) &&
        match G.stmtDefs.find? p.2.1 with
        | some (_, _, sr) => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
            decide (sr.inst.mapOps (ImmFold.aliasOpM LM) = sm)
        | none => false

/-- Pure mirror of `decEqM` using `Gvn.constOfPure`. -/
def decEqPure (L₂ : List (Nat × Operand)) (B k : Nat) (s : HStmt) (t : Operand)
    (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) : Bool :=
  if !wordReadPure s.inst then false
  else
    let LM : NatMap Operand := .ofList L₂
    let sm := s.inst.mapOps (ImmFold.aliasOpM LM)
    pins.any fun p =>
      p.2.2 == 1 && G.dom.anc p.1 B && Steps.useOk G.defs G.dom B k (.var p.2.1) &&
        match G.stmtDefs.find? p.2.1 with
        | some (_, _, sr) => sr.dsts.map (·.1) == [p.2.1] && Gvn.pureOne sr.inst &&
            match eqImmOfPure (sr.inst.mapOps (ImmFold.aliasOpM LM)) with
            | some (a, w, n) => Gvn.constOfPure s.dsts (sm.mapOps (aliasOp [(a, .imm w n)])) == some t
            | none => false
        | none => false

/-- Verify one decided condition `(v, t)` against its precomputed alias witness `L₂`. -/
def decOkWitnessPure (G : Gvn.Scope) (pins : List (Nat × Nat × Nat))
    (p : Nat × Operand) (L₂ : List (Nat × Operand)) : Bool :=
  match G.stmtDefs.find? p.1 with
  | some (bId, k, s) =>
    s.dsts.map (·.1) == [p.1] && l2OkPure L₂ G &&
      (decSelfPure L₂ s p.2 || decPinPure L₂ bId k s p.2 G pins || decEqPure L₂ bId k s p.2 G pins)
  | none => false

/-- Verify every decided condition in `L` against the matching witness in `L2s`. -/
def decChecksWitnessPure (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) :
    List (Nat × Operand) → List (List (Nat × Operand)) → Bool
  | [], [] => true
  | p :: ps, l2 :: l2s => decOkWitnessPure G pins p l2 && decChecksWitnessPure G pins ps l2s
  | _, _ => false

/-- Witness-verified pure Mathlib-free `gvn_prune` checker: verifies precomputed decided conditions
    `L` and per-condition alias lists `L2s` without running `decideOf` or `l2ForFast` inside the
    kernel (`GvnPrune.checkWitnessPure_sound`). -/
def checkWitnessPure (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc)
    (L : List (Nat × Operand)) (L2s : List (List (Nat × Operand))) : Bool :=
  let G := Gvn.Scope.of f
  let pins := pinsOfPure f G
  hPreWith G.skel G.dom && decChecksWitnessPure G pins L L2s &&
    BranchPrune.tailOk structs globals (ImmFold.mapFuncM L f) f'

/-! ## Offline witness planner (untrusted, Mathlib-free) -/

/-- Pure mirror of `pairs`. -/
private def pairsPure (os os' : List Operand) : List (Nat × Operand) :=
  (os.zip os').filterMap fun p => match p.1 with
    | .var v => if p.1 != p.2 then some (v, p.2) else none
    | .imm .. => none

/-- Pure mirror of `byRuleM` using `Gvn.ruleTargetPure`. -/
private def byRulePure (G : Gvn.Scope) (s : HStmt) : List (Nat × Operand) :=
  s.inst.ops.filterMap fun o => match o with
    | .var y => match G.stmtDefs.find? y with
      | some (bId, k, sy) => if sy.dsts.map (·.1) == [y] then (Gvn.ruleTargetPure G .empty bId k sy).map (y, ·) else none
      | none => none
    | .imm .. => none

/-- Pure mirror of `stmtOfM`. -/
private def stmtOfPure (G : Gvn.Scope) (v : Nat) : Option HStmt :=
  match G.stmtDefs.find? v with
  | some (_, _, s) => if s.dsts.map (·.1) == [v] then some s else none
  | none => none

/-- Pure mirror of `repForM`, extending an existing alias list `base`. -/
private def repForPure (G : Gvn.Scope) (pureStmts : List (Nat × HInst)) :
    Nat → List (Nat × Operand) → Nat → List (Nat × Operand)
  | 0, base, _ => base
  | n + 1, base, v => match stmtOfPure G v with
    | some sw =>
      let E := sw.inst.ops.foldr (fun o E => match o with
        | .var y => repForPure G pureStmts n E y
        | .imm .. => E) base
      let EM := NatMap.ofList E
      let m := sw.inst.mapOps (ImmFold.aliasOpM EM)
      let rs := pureStmts.filterMap fun (r, inst) =>
        if r != v && (decide (inst = m) || decide (inst.mapOps (ImmFold.aliasOpM EM) = m)) then some r else none
      match rs.find? fun r => l2OkPure ((v, .var r) :: E) G with
      | some r => (v, .var r) :: E
      | none => E
    | none => base

/-- Pure mirror of `repsOfM`. -/
private def repsOfPure (G : Gvn.Scope) (pureStmts : List (Nat × HInst)) (base : List (Nat × Operand))
    (i : HInst) : List (Nat × Operand) :=
  i.ops.foldr (fun o E => match o with
    | .var y => repForPure G pureStmts 6 E y
    | .imm .. => E) base

/-- Pure mirror of `l2ForFast`. -/
private def l2ForPure (G : Gvn.Scope) (pins : List (Nat × Nat × Nat)) (f : HFunc)
    (B k : Nat) (s : HStmt) (t : Operand) : List (Nat × Operand) :=
  let tryL (L₂ : List (Nat × Operand)) : Bool :=
    l2OkPure L₂ G && (decSelfPure L₂ s t || decPinPure L₂ B k s t G pins || decEqPure L₂ B k s t G pins)
  let valid (L : List (Nat × Operand)) := Gvn.firstEntries (L.filter fun e => l2OkPure [e] G)
  let rawR := byRulePure G s
  let R := valid rawR
  if tryL R then R
  else if !R.isEmpty && tryL [] then []
  else
    let cSelf := valid (rawR ++ pairsPure s.inst.ops s.inst.ops.reverse)
    if tryL cSelf then cSelf
    else
      let domPins := pins.filter fun p => G.dom.anc p.1 B
      let sShape := Gvn.shape s.inst
      let pinned := domPins.filterMap fun p =>
        if t == .imm 1 p.2.2 then
          (stmtOfPure G p.2.1).bind fun sr => if decide (Gvn.shape sr.inst = sShape) then some sr else none
        else none
      match pinned.findSome? (fun sr =>
          let cand := valid (rawR ++ pairsPure s.inst.ops sr.inst.ops)
          if tryL cand then some cand else none) with
      | some hit => hit
      | none =>
        let pureStmts := f.blocks.flatMap fun b => b.body.filterMap fun sv => match sv.dsts with
          | [(r, _)] => if Gvn.pureOrFrameInv sv.inst then some (r, sv.inst) else none
          | _ => none
        let rS := repsOfPure G pureStmts [] s.inst
        let candS := R ++ rS
        if tryL candS then candS
        else
          let eqs := domPins.filterMap fun p =>
            if p.2.2 == 1 then (stmtOfPure G p.2.1).bind fun sr => (eqImmOfPure sr.inst).map fun _ => sr else none
          match (pinned ++ eqs).findSome? (fun sr =>
              let eR := repsOfPure G pureStmts [] sr.inst
              let cand := R ++ repsOfPure G pureStmts eR s.inst
              if tryL cand then some cand else none) with
          | some hit => hit
          | none => R

/-- Offline witness planner for `GvnPrune.checkWitnessPure`: computes `(L, L2s)` from `(f, f')`. -/
def planWitnessPure (f f' : HFunc) : Option (List (Nat × Operand) × List (List (Nat × Operand))) :=
  match BranchPrune.decideOf f f' with
  | none => none
  | some L =>
    let G := Gvn.Scope.of f
    let pins := pinsOfPure f G
    let L2s := L.map fun (v, t) =>
      match G.stmtDefs.find? v with
      | some (bId, k, s) => l2ForPure G pins f bId k s t
      | none => []
    some (L, L2s)

end Fe.Sonatina.Stage3.Place.GvnPrune
