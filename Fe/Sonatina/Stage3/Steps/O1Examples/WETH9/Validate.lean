import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-! # WETH9 at `-O1`: `Sidecar.validate`, the machine pipeline's steps of both sections, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.validate_runtime : Steps.validate (WETH9.s.symbolsOf "runtime")
    (WETH9.s.stepsOf "runtime") (WETH9.s.machineOf "runtime") = true := by
  decide +kernel

theorem WETH9.validate_init : Steps.validate (WETH9.s.symbolsOf "init")
    (WETH9.s.stepsOf "init") (WETH9.s.machineOf "init") = true := by
  decide +kernel

theorem WETH9.validate : WETH9.s.validate = true := by
  rw [Sidecar.validate, WETH9.validate_runtime, WETH9.validate_init, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
