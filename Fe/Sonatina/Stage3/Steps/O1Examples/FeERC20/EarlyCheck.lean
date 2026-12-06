import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-!
# FeERC20 at `-O1`: the early passes after `evm_legalize` (`Early.check`), in the kernel

Places 16 to 40: `evm_legalize_adce`, the two cfg cleanups, the aggregate cleanup group and `post_validate_prune`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.early_check :
    Early.check FeERC20.early (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
