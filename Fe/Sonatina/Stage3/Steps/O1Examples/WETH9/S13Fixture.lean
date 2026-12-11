import Fe.Sonatina.Stage3.Steps.S13FixtureElab

/-!
# WETH9 at `-O1`: the records of the section pipeline

The object before the last edge split, the handover object, and the records of the passes from `constref_specialize`
to `edge_split` (`s13_fixture`), of the corpus v24 sidecar of `Slice1Fixture.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture WETH9 "Fe/Sonatina/Stage3/Steps/O1Examples/Tests/WETH9.O1.sidecar.json"

end Fe.Sonatina.Stage3.Place.O1Examples
