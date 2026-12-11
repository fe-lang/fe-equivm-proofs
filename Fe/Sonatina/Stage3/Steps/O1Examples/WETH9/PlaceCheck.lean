import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Slice1Fixture

/-!
# WETH9 at `-O1`: `Sidecar.placeCheck`, in the kernel

S14 of each section against its lowered machine IR, the link of each section's spill plan to its placement record, and
the globals embedded in the bytes, each decided on its own.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem WETH9.place_runtime :
    placeSec WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr = true := by
  decide +kernel

theorem WETH9.place_init :
    placeSec WETH9.s.asLowered WETH9.h.init "init" WETH9.ri = true := by
  decide +kernel

theorem WETH9.link_runtime : spillLinkSec WETH9.s WETH9.h.runtime "runtime" WETH9.rr = true := by
  decide +kernel

theorem WETH9.link_init : spillLinkSec WETH9.s WETH9.h.init "init" WETH9.ri = true := by
  decide +kernel

theorem WETH9.embeds : WETH9.s.embedsGlobals WETH9.h = true := by decide +kernel

theorem WETH9.placeCheck : WETH9.s.placeCheck WETH9.h WETH9.rr WETH9.ri = true := by
  simp only [Sidecar.placeCheck, WETH9.place_runtime, WETH9.place_init, WETH9.link_runtime,
    WETH9.link_init, WETH9.embeds, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
