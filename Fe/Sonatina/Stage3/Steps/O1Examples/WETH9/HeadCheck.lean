import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: `expand_abi`, `prune_funcs` and `evm_legalize` (`Early.Head.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem WETH9.head_check :
    Early.Head.check WETH9.head (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
