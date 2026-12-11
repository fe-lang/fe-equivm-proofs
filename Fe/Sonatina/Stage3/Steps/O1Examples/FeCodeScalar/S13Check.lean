import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: the last edge split (`S13.check`), from the object before it to the handover object, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.s13_check_h : S13.check FeCodeScalar.before FeCodeScalar.h = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
