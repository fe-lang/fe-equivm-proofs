import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Slice1Fixture

/-!
# FeCodeScalar at `-O1`: `Sidecar.placeCheck`, in the kernel

S14 of each section against its lowered machine IR, the link of each section's spill plan to its placement record, and
the globals embedded in the bytes, each decided on its own.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeCodeScalar.place_runtime :
    placeSec FeCodeScalar.s.asLowered FeCodeScalar.h.runtime "runtime" FeCodeScalar.rr = true := by
  decide +kernel

theorem FeCodeScalar.place_init :
    placeSec FeCodeScalar.s.asLowered FeCodeScalar.h.init "init" FeCodeScalar.ri = true := by
  decide +kernel

theorem FeCodeScalar.link_runtime : spillLinkSec FeCodeScalar.s FeCodeScalar.h.runtime "runtime" FeCodeScalar.rr = true := by
  decide +kernel

theorem FeCodeScalar.link_init : spillLinkSec FeCodeScalar.s FeCodeScalar.h.init "init" FeCodeScalar.ri = true := by
  decide +kernel

theorem FeCodeScalar.embeds : FeCodeScalar.s.embedsGlobals FeCodeScalar.h = true := by decide +kernel

theorem FeCodeScalar.placeCheck : FeCodeScalar.s.placeCheck FeCodeScalar.h FeCodeScalar.rr FeCodeScalar.ri = true := by
  simp only [Sidecar.placeCheck, FeCodeScalar.place_runtime, FeCodeScalar.place_init, FeCodeScalar.link_runtime,
    FeCodeScalar.link_init, FeCodeScalar.embeds, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
