import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Slice1Fixture

/-!
# FeERC20 at `-O1`: `Sidecar.placeCheck`, in the kernel

S14 of each section against its lowered machine IR, the link of each section's spill plan to its placement record, and
the globals embedded in the bytes, each decided on its own.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Fe.Sonatina

set_option maxRecDepth 1000000

theorem FeERC20.place_runtime :
    placeSec FeERC20.s.asLowered FeERC20.h.runtime "runtime" FeERC20.rr = true := by
  decide +kernel

theorem FeERC20.place_init :
    placeSec FeERC20.s.asLowered FeERC20.h.init "init" FeERC20.ri = true := by
  decide +kernel

theorem FeERC20.link_runtime : spillLinkSec FeERC20.s FeERC20.h.runtime "runtime" FeERC20.rr = true := by
  decide +kernel

theorem FeERC20.link_init : spillLinkSec FeERC20.s FeERC20.h.init "init" FeERC20.ri = true := by
  decide +kernel

theorem FeERC20.embeds : FeERC20.s.embedsGlobals FeERC20.h = true := by decide +kernel

theorem FeERC20.placeCheck : FeERC20.s.placeCheck FeERC20.h FeERC20.rr FeERC20.ri = true := by
  simp only [Sidecar.placeCheck, FeERC20.place_runtime, FeERC20.place_init, FeERC20.link_runtime,
    FeERC20.link_init, FeERC20.embeds, Bool.and_self]

end Fe.Sonatina.Stage3.Place.O1Examples
