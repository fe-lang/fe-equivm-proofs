import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Fixture

/-! # FeCodeScalar at `-O1`: the memory legalization and the raw memory cleanup (`Mem.check`), in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

set_option maxRecDepth 1000000

theorem FeCodeScalar.mem_check : Mem.check FeCodeScalar.mem (FeCodeScalar.pre.before FeCodeScalar.before) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
