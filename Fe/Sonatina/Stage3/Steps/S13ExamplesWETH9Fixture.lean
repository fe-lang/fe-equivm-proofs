import Fe.Sonatina.Stage3.Steps.S13FixtureElab

/-!
# S13 fixture on WETH9 (`-O0`)

Split out of `S13ExamplesWETH9.lean` so `WETH9`'s S13 fixture elaborates in a lightweight module
without importing `Slice3b.lean`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

s13_fixture WETH9 "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"

end Fe.Sonatina.Stage3.Place.S13.Examples
