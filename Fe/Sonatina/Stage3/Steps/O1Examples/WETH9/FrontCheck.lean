import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.front_check :
    Early.Front.check WETH9.front (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
