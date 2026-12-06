import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-!
# WETH9 at `-O1`: the early passes after `evm_legalize` (`Early.check`), in the kernel

Places 16 to 40: `evm_legalize_adce`, the two cfg cleanups, the aggregate cleanup group and `post_validate_prune`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.early_check :
    Early.check WETH9.early (WETH9.mem.before (WETH9.pre.before WETH9.before)) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
