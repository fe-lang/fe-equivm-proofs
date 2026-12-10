import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Fixture

/-! # Slice 1 on WETH9 (`-O0`): machine pipeline validation (`Sidecar.validate`) -/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Steps

theorem WETH9.validate_runtime : Steps.validate (WETH9.s.symbolsOf "runtime")
    (WETH9.s.stepsOf "runtime") (WETH9.s.machineOf "runtime") = true := by
  decide +kernel

theorem WETH9.validate_init : Steps.validate (WETH9.s.symbolsOf "init")
    (WETH9.s.stepsOf "init") (WETH9.s.machineOf "init") = true := by
  decide +kernel

theorem WETH9.validate : WETH9.s.validate = true := by
  rw [Sidecar.validate, WETH9.validate_runtime, WETH9.validate_init, Bool.and_self]

end Fe.Sonatina.Stage3.Place.Examples
