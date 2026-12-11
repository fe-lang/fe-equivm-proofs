import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Fixture

/-! # FeERC20 at `-O1`: `expand_abi`, `prune_funcs` and `evm_legalize` (`Early.Head.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeERC20.head_check :
    Early.Head.check FeERC20.head (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
