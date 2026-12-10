import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Fixture

/-! # Slice 1 on WETH9 (`-O0`): placement check (`Sidecar.placeCheck`) and `deployTail`

Checks the runtime section's 231 functions in six chunks so the kernel's reduction cache is
reclaimed between chunks instead of accumulating across all functions at once.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Stage3.Place

private theorem WETH9.place_rt_hdr :
    placeSecHeader WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr = true := by
  decide +kernel

private theorem WETH9.place_rt_cov :
    (([(0, 38), (38, 76), (76, 114), (114, 152), (152, 190), (190, 231)] : List (Nat × Nat)).foldl
      (fun acc p => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none) (some 0) ==
      some (placed WETH9.h.runtime WETH9.rr).length) = true := by
  decide +kernel

private theorem WETH9.place_rt_0 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 0 38 = true := by
  decide +kernel

private theorem WETH9.place_rt_1 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 38 76 = true := by
  decide +kernel

private theorem WETH9.place_rt_2 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 76 114 = true := by
  decide +kernel

private theorem WETH9.place_rt_3 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 114 152 = true := by
  decide +kernel

private theorem WETH9.place_rt_4 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 152 190 = true := by
  decide +kernel

private theorem WETH9.place_rt_5 :
    placeSecRange WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr 190 231 = true := by
  decide +kernel

theorem WETH9.place_runtime :
    placeSec WETH9.s.asLowered WETH9.h.runtime "runtime" WETH9.rr = true :=
  placeSec_of_ranges WETH9.place_rt_hdr WETH9.place_rt_cov fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact WETH9.place_rt_0
    · exact WETH9.place_rt_1
    · exact WETH9.place_rt_2
    · exact WETH9.place_rt_3
    · exact WETH9.place_rt_4
    · exact WETH9.place_rt_5

theorem WETH9.place_init :
    placeSec WETH9.s.asLowered WETH9.h.init "init" WETH9.ri = true := by
  decide +kernel

theorem WETH9.placeCheck : WETH9.s.placeCheck WETH9.h WETH9.rr WETH9.ri = true := by
  simp only [Sidecar.placeCheck, WETH9.place_runtime, WETH9.place_init,
    show spillLinkSec WETH9.s WETH9.h.runtime "runtime" WETH9.rr = true by decide +kernel,
    show spillLinkSec WETH9.s WETH9.h.init "init" WETH9.ri = true by decide +kernel,
    show WETH9.s.embedsGlobals WETH9.h = true by decide +kernel, Bool.and_self]

theorem WETH9.deployTail : WETH9.s.deployTail WETH9.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.Examples
