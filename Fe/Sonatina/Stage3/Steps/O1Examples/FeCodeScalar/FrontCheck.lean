import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: `constref_specialize` to `obj_lower` (`Early.Front.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.front_check :
    Early.Front.check FeCodeScalar.front (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before)))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
