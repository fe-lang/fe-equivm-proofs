import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Fixture
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-! # S13 link check on WETH9 (`-O0`): `WETH9.s13_check_h` -/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13
fixture's). -/
theorem WETH9.s13_check_h :
    check WETH9.before _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.h = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
