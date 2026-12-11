import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.CheckSpills
import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Place.ExamplesMultiTokenFixture

/-! # Slice 1 on MultiToken (`-O0`): `validate`, `checkSpills`, `placeCheck`, and `deployTail` -/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Fe.Sonatina Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

/-- The runtime section has memory spills and a plan that names words; the init section has none. -/
theorem MultiToken.spilled_runtime : MultiToken.s.secNoSpills "runtime" = false ∧
    (MultiToken.s.spillPlan "runtime").isEmpty = false := by
  decide +kernel

theorem MultiToken.unspilled_init : MultiToken.s.secNoSpills "init" = true := by decide +kernel

theorem MultiToken.validate_runtime : Steps.validate (MultiToken.s.symbolsOf "runtime")
    (MultiToken.s.stepsOf "runtime") (MultiToken.s.machineOf "runtime") = true := by
  decide +kernel

theorem MultiToken.validate_init : Steps.validate (MultiToken.s.symbolsOf "init")
    (MultiToken.s.stepsOf "init") (MultiToken.s.machineOf "init") = true := by
  decide +kernel

theorem MultiToken.validate : MultiToken.s.validate = true := by
  rw [Sidecar.validate, MultiToken.validate_runtime, MultiToken.validate_init, Bool.and_self]

theorem MultiToken.check : Check.checkSpills MultiToken.s = true := by decide +kernel

theorem MultiToken.place_runtime :
    placeSec MultiToken.s.asLowered MultiToken.h.runtime "runtime" MultiToken.rr = true := by
  decide +kernel

theorem MultiToken.place_init :
    placeSec MultiToken.s.asLowered MultiToken.h.init "init" MultiToken.ri = true := by
  decide +kernel

theorem MultiToken.link_runtime : spillLinkSec MultiToken.s MultiToken.h.runtime "runtime" MultiToken.rr = true := by
  decide +kernel

theorem MultiToken.link_init : spillLinkSec MultiToken.s MultiToken.h.init "init" MultiToken.ri = true := by
  decide +kernel

theorem MultiToken.embeds : MultiToken.s.embedsGlobals MultiToken.h = true := by decide +kernel

theorem MultiToken.placeCheck : MultiToken.s.placeCheck MultiToken.h MultiToken.rr MultiToken.ri = true := by
  simp only [Sidecar.placeCheck, MultiToken.place_runtime, MultiToken.place_init, MultiToken.link_runtime,
    MultiToken.link_init, MultiToken.embeds, Bool.and_self]

theorem MultiToken.deployTail : MultiToken.s.deployTail MultiToken.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.ExamplesSpill
