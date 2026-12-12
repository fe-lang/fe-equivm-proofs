import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.CheckSpills
import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Place.ExamplesProbeFixture

/-! # Slice 1 on Probe (`-O0`): `validate`, `checkSpills`, `placeCheck`, and `deployTail` -/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Fe.Sonatina Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

/-- The runtime section has memory spills and a plan that names words; the init section has none. -/
theorem Probe.spilled_runtime : Probe.s.secNoSpills "runtime" = false ∧
    (Probe.s.spillPlan "runtime").isEmpty = false := by
  decide +kernel

theorem Probe.unspilled_init : Probe.s.secNoSpills "init" = true := by decide +kernel

theorem Probe.validate_runtime : Steps.validate (Probe.s.symbolsOf "runtime")
    (Probe.s.stepsOf "runtime") (Probe.s.machineOf "runtime") = true := by
  decide +kernel

theorem Probe.validate_init : Steps.validate (Probe.s.symbolsOf "init")
    (Probe.s.stepsOf "init") (Probe.s.machineOf "init") = true := by
  decide +kernel

theorem Probe.validate : Probe.s.validate = true := by
  rw [Sidecar.validate, Probe.validate_runtime, Probe.validate_init, Bool.and_self]

theorem Probe.check : Check.checkSpills Probe.s = true := by decide +kernel

theorem Probe.place_runtime :
    placeSec Probe.s.asLowered Probe.h.runtime "runtime" Probe.rr = true := by
  decide +kernel

theorem Probe.place_init :
    placeSec Probe.s.asLowered Probe.h.init "init" Probe.ri = true := by
  decide +kernel

theorem Probe.link_runtime : spillLinkSec Probe.s Probe.h.runtime "runtime" Probe.rr = true := by
  decide +kernel

theorem Probe.link_init : spillLinkSec Probe.s Probe.h.init "init" Probe.ri = true := by
  decide +kernel

theorem Probe.embeds : Probe.s.embedsGlobals Probe.h = true := by decide +kernel

theorem Probe.placeCheck : Probe.s.placeCheck Probe.h Probe.rr Probe.ri = true := by
  simp only [Sidecar.placeCheck, Probe.place_runtime, Probe.place_init, Probe.link_runtime,
    Probe.link_init, Probe.embeds, Bool.and_self]

theorem Probe.deployTail : Probe.s.deployTail Probe.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.ExamplesSpill
