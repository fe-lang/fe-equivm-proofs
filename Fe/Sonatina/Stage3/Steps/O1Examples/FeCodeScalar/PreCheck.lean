import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: `fold_fresh` to `unit_erasure` (`Pre.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.pre_check : Pre.check FeCodeScalar.pre FeCodeScalar.before = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
