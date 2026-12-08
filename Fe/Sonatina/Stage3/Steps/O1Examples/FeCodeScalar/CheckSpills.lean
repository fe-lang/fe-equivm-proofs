import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture

/-! # FeCodeScalar at `-O1`: the byte checker `Check.checkSpills`, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeCodeScalar.check : Check.checkSpills FeCodeScalar.s = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
