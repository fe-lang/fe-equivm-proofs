import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture

/-! # FeERC20 at `-O1`: `Sidecar.validate`, the machine pipeline's steps of both sections, in the kernel -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeERC20.validate_runtime : Steps.validate (FeERC20.s.symbolsOf "runtime")
    (FeERC20.s.stepsOf "runtime") (FeERC20.s.machineOf "runtime") = true := by
  decide +kernel

theorem FeERC20.validate_init : Steps.validate (FeERC20.s.symbolsOf "init")
    (FeERC20.s.stepsOf "init") (FeERC20.s.machineOf "init") = true := by
  decide +kernel

theorem FeERC20.validate : FeERC20.s.validate = true := by
  rw [Sidecar.validate, FeERC20.validate_runtime, FeERC20.validate_init, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
