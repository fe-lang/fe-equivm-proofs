import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-! # FeERC20 at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.front_check :
    Early.Front.check FeERC20.front (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
