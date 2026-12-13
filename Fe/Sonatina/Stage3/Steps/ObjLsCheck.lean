import Fe.Sonatina.Cfg.AddFreshCheck
import Fe.Sonatina.Stage3.Steps.LsDead
import Fe.Sonatina.Stage3.Steps.LoadStoreCheck
import Fe.Sonatina.Stage3.Steps.AggAliasCheck

/-!
# Lightweight umbrella for `ObjLs` and `AggAlias` kernel leaf checks

Imports all pure executable checkers needed by `ObjLs.witnessHopV`, `LsDead.deadOk`,
`AggAlias.checkWitness_sound`, and `AdceNorm.checkFunc`, with no dependency on `H.Sem`,
`EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLs

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Combined check for `ObjLs` hop A (`addOkB`, `hPreWith`, `MemAvail.hintOkM`,
    `MemAvail.fwdOfWith`, `LoadStore.locatedBM`, and `AdceH.checkFuncNoPre` with `mapFuncM`),
    computing `f₁.skel`, `Steps.defsOf`, `Steps.domTree`, `f₁.defMap`, and `f'.idSet` ONCE
    instead of recomputing `domTree` and `natSet f'.ids` repeatedly (`ObjLs.witnessHopVFast`). -/
def checkHopA (structs : List (String × List Ty)) (globals : List HGlobal)
    (f f' f₁ f₂ : HFunc) (X : List (Nat × Nat))
    (R : Cfg.MemAvail.Entry) (L : List (Nat × Operand)) : Bool :=
  let F := f₁.skel
  let T := Steps.domTree F
  let D := Steps.defsOf F
  let dm := f₁.defMap
  let Pr := Cfg.MemAvail.privRootsM structs dm f₁
  let ids' := f'.idSet
  Cfg.AddFresh.addOkB f f₁ &&
  Cfg.hPreWith F T &&
  Cfg.MemAvail.hintOkM structs f₁ dm D T Pr R &&
  decide (Cfg.MemAvail.fwdOfWith structs dm f₁ Pr X R (fun y => !inSet ids' y) = L) &&
  LoadStore.locatedBM dm D T L &&
  Cfg.AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L f₁) f₂

end Fe.Sonatina.Stage3.Place.ObjLs
