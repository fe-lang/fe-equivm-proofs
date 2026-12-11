import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Fixture

/-! # Slice 1 on FeERC20 (`-O0`): machine pipeline validation (`Sidecar.validate`) -/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Steps

theorem FeERC20.validate_runtime : Steps.validate (FeERC20.s.symbolsOf "runtime")
    (FeERC20.s.stepsOf "runtime") (FeERC20.s.machineOf "runtime") = true := by
  decide +kernel

theorem FeERC20.validate_init : Steps.validate (FeERC20.s.symbolsOf "init")
    (FeERC20.s.stepsOf "init") (FeERC20.s.machineOf "init") = true := by
  decide +kernel

theorem FeERC20.validate : FeERC20.s.validate = true := by
  rw [Sidecar.validate, FeERC20.validate_runtime, FeERC20.validate_init, Bool.and_self]

end Fe.Sonatina.Stage3.Place.Examples
