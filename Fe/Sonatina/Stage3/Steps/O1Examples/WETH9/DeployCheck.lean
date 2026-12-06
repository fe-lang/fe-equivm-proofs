import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-! # WETH9 at `-O1`: the init bytes embed the runtime bytes and the init section returns them (`Sidecar.deployCheck`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.deployCheck : WETH9.s.deployCheck WETH9.h = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
