import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.CheckSpills
import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Place.ExamplesFeConstantFixture

/-! # Slice 1 on FeConstant (`-O0`): `validate`, `checkSpills`, `placeCheck`, and `deployTail` -/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

theorem FeConstant.validate_runtime : Steps.validate (FeConstant.s.symbolsOf "runtime")
    (FeConstant.s.stepsOf "runtime") (FeConstant.s.machineOf "runtime") = true := by
  decide +kernel

theorem FeConstant.validate_init : Steps.validate (FeConstant.s.symbolsOf "init")
    (FeConstant.s.stepsOf "init") (FeConstant.s.machineOf "init") = true := by
  decide +kernel

theorem FeConstant.validate : FeConstant.s.validate = true := by
  rw [Sidecar.validate, FeConstant.validate_runtime, FeConstant.validate_init, Bool.and_self]

theorem FeConstant.check : Check.checkSpills FeConstant.s = true := by decide +kernel

theorem FeConstant.place_runtime :
    placeSec FeConstant.s.asLowered FeConstant.h.runtime "runtime" FeConstant.rr = true := by
  decide +kernel

theorem FeConstant.place_init :
    placeSec FeConstant.s.asLowered FeConstant.h.init "init" FeConstant.ri = true := by
  decide +kernel

theorem FeConstant.placeCheck :
    FeConstant.s.placeCheck FeConstant.h FeConstant.rr FeConstant.ri = true := by
  simp only [Sidecar.placeCheck, FeConstant.place_runtime, FeConstant.place_init,
    show spillLinkSec FeConstant.s FeConstant.h.runtime "runtime" FeConstant.rr = true by decide +kernel,
    show spillLinkSec FeConstant.s FeConstant.h.init "init" FeConstant.ri = true by decide +kernel,
    show FeConstant.s.embedsGlobals FeConstant.h = true by decide +kernel, Bool.and_self]

theorem FeConstant.deployTail : FeConstant.s.deployTail FeConstant.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.Examples
