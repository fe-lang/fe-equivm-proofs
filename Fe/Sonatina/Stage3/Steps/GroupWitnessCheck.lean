import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Stage3.Steps.KbDemandCheck
import Fe.Sonatina.Stage3.Steps.GvnCheck
import Fe.Sonatina.Stage3.Steps.GvnPruneCheck
import Fe.Sonatina.Stage3.Steps.AggCombCheck
import Fe.Sonatina.Stage3.Steps.CastAliasCheck

/-!
# Lightweight witness-passing checker for `Group.Step`

Pure executable per-function witness verifier (`checkStepWitness`) covering every sub-step kind used
in `Early.aggregateCleanup`, `Mem.rawMemoryCleanup`, and `Early.Front.constref` (`AdceNorm`, `Merge`,
`TrivPhi`, `GepFold`, `BranchPrunePure`, `ScalarCanon`, `LoadStore`, `CastAlias`, `AggAlias`,
`AggSplit`, `AggComb`, `KbDemand`, `KbAlias.checkWitness`, `SccpAlias.checkWitness`,
`BranchPrune.checkWitnessR`/`Z`, and `Gvn.checkWitnessPure`).

Zero dependency on `H.Sem`, `H.Interp`, `EVMLean`, or `Mathlib`: generated leaf modules importing
this file compile in the light tier (~1.0–1.5 GB RSS).
-/

namespace Fe.Sonatina.Stage3.Place.Group

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Per-function witness for lightweight Mathlib-free `Group.Step` verification (`checkStepWitness`). -/
inductive FuncWitness where
  /-- Function unchanged (`f' = f`). -/
  | same
  /-- `AdceNorm` dead-code elimination and normalization. -/
  | adceNorm
  /-- `Merge` block merging and forwarding cleanup. -/
  | merge
  /-- `TrivPhi` trivial-phi elimination. -/
  | trivPhi
  /-- `GepFold` constant GEP folding. -/
  | gepFold
  /-- `BranchPrune` pure constant-folding branch pruning. -/
  | branchPrunePure
  /-- `ScalarCanon` scalar canonicalization. -/
  | scalarCanon
  /-- `LoadStore` load/store forwarding and dead-store elimination. -/
  | loadStore
  /-- `CastAlias` cast-alias elimination. -/
  | castAlias
  /-- `AggAlias` aggregate-extract alias elimination with precomputed alias witness. -/
  | aggAlias (L : List (Nat × Operand))
  /-- `AggSplit` aggregate-phi splitting. -/
  | aggSplit
  /-- `AggComb` combined aggregate η / constant-projection / enum optimization. -/
  | aggComb
  /-- `KbDemand` demanded-bits mask elimination. -/
  | kbDemand
  /-- `KbAlias` witness-verified known-bits simplification (`code = true` uses `CodeFits`). -/
  | kbAlias (code : Bool) (R RW : RangeH.Hint) (L : List (Nat × Operand))
  /-- `SccpAlias` witness-verified SCCP alias simplification. -/
  | sccpAlias (useIntCls : Bool) (L : List (Nat × Operand))
  /-- `BranchPrune.checkWitnessR` witness-verified range branch pruning. -/
  | rangeR (L : List (Nat × Operand)) (R RW : RangeH.Hint)
  /-- `BranchPrune.checkWitnessZ` witness-verified range+zext branch pruning. -/
  | rangeZ (L : List (Nat × Operand)) (RI RW RZ : RangeH.Hint)
  /-- `Gvn.checkWitnessPure` witness-verified GVN rewrite. -/
  | gvn (L : List (Nat × Operand)) (Φ : List (Nat × HInst))
  /-- `AdceNorm` dead-code elimination with precomputed `DomTree` witnesses. -/
  | adceNormW (doms : List Steps.DomTree)
  /-- `LoadStore` load/store forwarding and dead-store elimination with precomputed entry-fact and `DomTree` witnesses. -/
  | loadStoreW (RM : MemFwd.Entry) (RS : StoFwd.Entry) (R : Cfg.MemAvail.Entry) (doms3 : List Steps.DomTree)
  /-- `AggAlias` aggregate-extract alias elimination with precomputed `DomTree` and alias witness. -/
  | aggAliasW (dom : Steps.DomTree) (L : List (Nat × Operand))
  /-- `KbAlias` witness-verified known-bits simplification with precomputed `DomTree`. -/
  | kbAliasW (code : Bool) (dom : Steps.DomTree) (R RW : RangeH.Hint) (L : List (Nat × Operand))
  /-- `SccpAlias` witness-verified SCCP alias simplification with precomputed `DomTree`. -/
  | sccpAliasW (dom : Steps.DomTree) (useIntCls : Bool) (L : List (Nat × Operand))
  /-- `BranchPrune.checkWitnessRWithDom` witness-verified range branch pruning with precomputed `DomTree`. -/
  | rangeRW (dom : Steps.DomTree) (L : List (Nat × Operand)) (R RW : RangeH.Hint)
  /-- `BranchPrune.checkWitnessZWithDom` witness-verified range+zext branch pruning with precomputed `DomTree`. -/
  | rangeZW (dom : Steps.DomTree) (L : List (Nat × Operand)) (RI RW RZ : RangeH.Hint)
  /-- `GvnPrune.checkWitnessPure` witness-verified GVN branch pruning. -/
  | gvnPrune (L : List (Nat × Operand)) (L2s : List (List (Nat × Operand)))
  /-- `ScalarCanon` scalar canonicalization with precomputed `DomTree`. -/
  | scalarCanonW (dom : Steps.DomTree)

/-- Verify one function pair `(f, f')` in a section against its `FuncWitness`.
    `allowCode` is `true` for the `init` section (where `CodeFits` holds) and `false` for `runtime`. -/
def checkFuncWitness (allowCode : Bool) (structs : List (String × List Ty)) (globals : List HGlobal)
    (syms : List String) (f f' : HFunc) : FuncWitness → Bool
  | .same => decide (f' = f)
  | .adceNorm => Cfg.AdceNorm.checkFunc structs globals f f'
  | .merge => Cfg.checkMergeH f f'
  | .trivPhi => TrivPhi.checkFunc structs globals f f'
  | .gepFold => GepFold.checkFunc structs f f'
  | .branchPrunePure => BranchPrune.checkFuncPure structs globals f f'
  | .scalarCanon => ScalarCanon.checkFunc structs globals f f'
  | .loadStore => LoadStore.checkFunc structs globals f f'
  | .castAlias => CastAlias.checkFunc structs globals f f'
  | .aggAlias L => AggAlias.checkWitness structs globals f f' L
  | .aggSplit => AggSplit.checkFunc structs globals f f'
  | .aggComb => AggComb.checkFunc structs globals f f'
  | .kbDemand => KbDemand.checkFunc structs globals f f'
  | .kbAlias code R RW L => (!code || allowCode) && KbAlias.checkWitness code structs globals f f' R RW L
  | .sccpAlias useIntCls L => SccpAlias.checkWitness structs globals f f' useIntCls L
  | .rangeR L R RW => BranchPrune.checkWitnessR structs globals f f' L R RW
  | .rangeZ L RI RW RZ => BranchPrune.checkWitnessZ structs globals f f' L RI RW RZ
  | .gvn L Φ => Gvn.checkWitnessPure structs globals syms f f' L Φ
  | .adceNormW doms => Cfg.AdceNorm.checkFuncWithDom structs globals doms f f'
  | .loadStoreW RM RS R doms3 => LoadStore.checkWitness structs globals f f' RM RS R doms3
  | .aggAliasW dom L => AggAlias.checkWitnessWithDom structs globals dom f f' L
  | .kbAliasW code dom R RW L => (!code || allowCode) && KbAlias.checkWitnessWithDom code structs globals dom f f' R RW L
  | .sccpAliasW dom useIntCls L => SccpAlias.checkWitnessWithDom structs globals dom f f' useIntCls L
  | .rangeRW dom L R RW => BranchPrune.checkWitnessRWithDom structs globals dom f f' L R RW
  | .rangeZW dom L RI RW RZ => BranchPrune.checkWitnessZWithDom structs globals dom f f' L RI RW RZ
  | .gvnPrune L L2s => GvnPrune.checkWitnessPure structs globals f f' L L2s
  | .scalarCanonW dom => ScalarCanon.checkFuncWithDom structs globals dom f f'

/-- Verify a section update `pre` against post-section `S'` using per-function witnesses `ws`,
    requiring distinct function names so each update acts independently on `S'`. -/
def checkSecWitness (allowCode : Bool) (S' : HSection) : List HFunc → List FuncWitness → Bool
  | [], [] => true
  | f :: fs, w :: ws =>
    !(fs.any (·.name == f.name)) &&
      (match S'.module.func? f.name with
       | none => false
       | some f' => checkFuncWitness allowCode S'.module.structs S'.module.globals S'.declared f f' w) &&
      checkSecWitness allowCode S' fs ws
  | _, _ => false

/-- Verify a single sub-step `s` ending at object `h` using init/runtime per-function witnesses. -/
def checkSubWitness (h : H.Object) (s : Sub) (w : List FuncWitness × List FuncWitness) : Bool :=
  checkSecWitness true h.init s.changed.init w.1 &&
    checkSecWitness false h.runtime s.changed.runtime w.2

/-- Single-pass right-to-left check of sub-steps `ss` ending at `h`, returning `some (subsBefore ss h)` on success. -/
def checkSubsWitnessGo : List Sub → H.Object → List (List FuncWitness × List FuncWitness) → Option H.Object
  | [], h, [] => some h
  | s :: ss, h, w :: ws =>
    match checkSubsWitnessGo ss h ws with
    | none => none
    | some h' => if checkSubWitness h' s w then some (s.changed.before h') else none
  | _, _, _ => none

/-- Verify a single `Group.Step` `c` ending at object `h` using per-sub-step witnesses `ws`
    (`checkStepWitness_sound` proves `ObjRefinesQ rc ic (c.before h) h`). -/
def checkStepWitness (h : H.Object) (c : Step) (ws : List (List FuncWitness × List FuncWitness)) : Bool :=
  match c with
  | .unread _ => false
  | .step c => c.added.isEmpty && c.dropped.isEmpty && (checkSubsWitnessGo c.steps h ws).isSome

end Fe.Sonatina.Stage3.Place.Group
