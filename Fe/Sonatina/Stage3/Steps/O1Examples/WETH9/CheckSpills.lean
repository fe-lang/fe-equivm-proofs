import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-! # WETH9 at `-O1`: the byte checker `Check.checkSpills`, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.check : Check.checkSpills WETH9.s = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
