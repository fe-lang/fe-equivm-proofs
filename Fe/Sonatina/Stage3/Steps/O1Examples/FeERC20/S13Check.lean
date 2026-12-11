import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-! # FeERC20 at `-O1`: the last edge split (`S13.check`), from the object before it to the handover object, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.s13_check_h : S13.check FeERC20.before FeERC20.h = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
