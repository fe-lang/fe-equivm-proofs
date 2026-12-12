import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck

/-!
# Lightweight `BranchPrune` checker definitions

Pure executable definitions for `BranchPrune.decideOf` and the pure constant-folding mirror
`checkFuncPure` (zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold

/-! ## What the pair decided -/

/-- The conditions the pass decided: `c ↦ imm 1 k` for each block where `f` has `br c nz z`, `nz ≠ z`, and `f'` has the `jump` to the
    target the value `k` of `c` takes (`k = 1` for `nz`).  A condition decided both ways makes no list. -/
def decideOf (f f' : HFunc) : Option (List (Nat × Operand)) :=
  let bm' := f'.blockMap
  f.blocks.foldlM (fun L b =>
    match b.term, (bm'.find? b.id).map (·.term) with
    | .base (.br (.var c) nz z), some (.base (.jump t)) =>
      if nz != z && (t == nz || t == z) then
        let k := if t == nz then 1 else 0
        match L.lookup c with
        | none => some ((c, .imm 1 k) :: L)
        | some o => if o == .imm 1 k then some L else none
      else some L
    | _, _ => some L) []

/-- Group entries of `K` by variable id in a `NatMap` for O(1) lookup in `kOkB`. -/
def konstByVar (K : Konst) : Steps.NatMap (List (Nat × Nat × Nat)) :=
  K.foldl (fun m e => m.insert e.1 (e :: (m.find? e.1).getD [])) .empty

/-- Pure mirror of `foldAM` using `foldOfPure` and `selfOf`. -/
def foldAMPure (LM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldOfPure (s.mapOps (aliasOpM LM))).or (selfOf s)

/-- `true` when `foldOfPure s` agrees identically with `ImmFold.foldOf s` (excludes all-immediate
    `evmExp`, `evmByte`, `evmSignExtend`, and `keccakWords`). -/
def foldPureSafe (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .base (.bin op (.imm _ _) (.imm _ _)) =>
    !(op == .evmExp || op == .evmByte || op == .evmSignExtend)
  | [_], .base (.keccakWords ws) =>
    !ws.all fun o => match o with | .imm _ _ => true | _ => false
  | _, _ => true

/-- Pure mirror of `constsOf`: returns `none` if any statement hits a heavy fold (`!foldPureSafe`). -/
def constsOfPure (f : HFunc) : Option Konst :=
  (f.blocks.foldlM (fun (acc : Konst × Steps.NatMap Operand) (b : HBlock) =>
    b.body.foldlM (fun (acc : Konst × Steps.NatMap Operand) (s : HStmt) =>
      if !foldPureSafe (s.mapOps (aliasOpM acc.2)) then none
      else match foldAMPure acc.2 s with
      | some e =>
        let km := if (acc.2.find? e.1).isNone then acc.2.insert e.1 (.imm e.2.1 e.2.2) else acc.2
        some (e :: acc.1, km)
      | none => some acc) acc) ([], .empty)).map fun acc => acc.1.reverse

/-- Pure mirror of `kOkB` using `foldAMPure`. -/
def kOkBPure (f : HFunc) (K : Konst) : Bool :=
  let KM := Steps.NatMap.ofList K.alias
  let KV := konstByVar K
  f.blocks.all (fun b => b.body.all fun s =>
      s.dsts.all fun d => ((KV.find? d.1).getD []).all fun e => foldAMPure KM s == some e) &&
    f.blocks.all (fun b => b.phis.all fun φ => (KV.find? φ.dst).isNone) &&
    f.params.all fun p => (KV.find? p.1).isNone

/-- Pure mirror of `wfDB` using `foldAMPure`. -/
def wfDBPure (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Bool :=
  let KM := Steps.NatMap.ofList K.alias
  let dm := f.defMap
  L.all fun p => match p.2 with
    | .imm w n => match dm.find? p.1 with
      | some (_, _, s) => foldAMPure KM s == some (p.1, w, n)
      | none => false
    | .var _ => false

/-- Pure Mathlib-free mirror of `BranchPrune.checkFunc` (`checkFunc_of_checkFuncPure`). -/
def checkFuncPure (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  hPre f &&
    match decideOf f f' with
    | none => false
    | some L =>
      match constsOfPure f with
      | none => false
      | some K => kOkBPure f K && wfDBPure f K L && tailOk structs globals (mapFuncM L f) f'

end Fe.Sonatina.Stage3.Place.BranchPrune
