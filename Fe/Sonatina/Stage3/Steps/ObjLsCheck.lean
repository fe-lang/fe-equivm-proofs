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
