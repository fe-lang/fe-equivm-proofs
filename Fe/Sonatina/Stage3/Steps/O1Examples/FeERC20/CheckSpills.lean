import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture

/-! # FeERC20 at `-O1`: the byte checker `Check.checkSpills`, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeERC20.check : Check.checkSpills FeERC20.s = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
