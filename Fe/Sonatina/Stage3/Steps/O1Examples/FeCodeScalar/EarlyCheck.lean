import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: the early passes after `evm_legalize` (`Early.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.early_check :
    Early.check FeCodeScalar.early (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before)) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
