import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-! # WETH9 at `-O1`: the init bytes embed the runtime bytes and the init section returns them, with no bytes after them (`Sidecar.deployTail … = some 0`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.deployTail : WETH9.s.deployTail WETH9.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
