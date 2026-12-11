import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# FieldProj at `-O0`: S13 and `ir` fixtures

Split out of `S13ExamplesConstData.lean` so FieldProj's fixtures elaborate in a lightweight module
without importing `Slice3g`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

s13_fixture FieldProj "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
select_fixture FieldProj.ir "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
select_unoptimized FieldProj.irU "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json" like FieldProj.ir

/-- `ir` and `ir_unoptimized` of FieldProj are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FieldProj.irU_eq : FieldProj.irU = FieldProj.ir := rfl

end Fe.Sonatina.Stage3.Place.S13.Examples
