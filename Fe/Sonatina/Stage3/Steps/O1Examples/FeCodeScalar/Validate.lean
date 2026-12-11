import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture

/-! # FeCodeScalar at `-O1`: `Sidecar.validate`, the machine pipeline's steps of both sections, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeCodeScalar.validate_runtime : Steps.validate (FeCodeScalar.s.symbolsOf "runtime")
    (FeCodeScalar.s.stepsOf "runtime") (FeCodeScalar.s.machineOf "runtime") = true := by
  decide +kernel

theorem FeCodeScalar.validate_init : Steps.validate (FeCodeScalar.s.symbolsOf "init")
    (FeCodeScalar.s.stepsOf "init") (FeCodeScalar.s.machineOf "init") = true := by
  decide +kernel

theorem FeCodeScalar.validate : FeCodeScalar.s.validate = true := by
  rw [Sidecar.validate, FeCodeScalar.validate_runtime, FeCodeScalar.validate_init, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
