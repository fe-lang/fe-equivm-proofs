import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# FeCodeScalar at `-O1`: the module `ir`

The module `ir` of the corpus v21 sidecar of `Slice1Fixture.lean` and the entries of its object declaration
(`select_fixture`).  At `-O1` it is the module Sonatina's module optimizer produced, not `ir_unoptimized`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

select_fixture FeCodeScalar.ir "Fe/Sonatina/Stage3/Steps/O1Examples/Tests/FeCodeScalar.O1.sidecar.json"

end Fe.Sonatina.Stage3.Place.O1Examples
