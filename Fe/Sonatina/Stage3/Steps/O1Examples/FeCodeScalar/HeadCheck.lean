import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: `expand_abi`, `prune_funcs` and `evm_legalize` (`Early.Head.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.head_check :
    Early.Head.check FeCodeScalar.head (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
