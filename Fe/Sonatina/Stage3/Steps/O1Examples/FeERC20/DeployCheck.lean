import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture

/-! # FeERC20 at `-O1`: the init bytes embed the runtime bytes and the init section returns them (`Sidecar.deployCheck`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeERC20.deployCheck : FeERC20.s.deployCheck FeERC20.h = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
