import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# MultiToken at `-O0`: S13 and `ir` fixtures

Split out of `S13ExamplesMultiToken.lean` so MultiToken's fixtures elaborate in a lightweight
module without importing `Slice3g`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

s13_fixture MultiToken "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
select_fixture MultiToken.ir "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
select_unoptimized MultiToken.irU "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json" like MultiToken.ir

/-- `ir` and `ir_unoptimized` of MultiToken are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem MultiToken.irU_eq : MultiToken.irU = MultiToken.ir := rfl

end Fe.Sonatina.Stage3.Place.S13.Examples
