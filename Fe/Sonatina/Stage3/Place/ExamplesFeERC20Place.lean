import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Fixture

/-! # Slice 1 on FeERC20 (`-O0`): placement check (`Sidecar.placeCheck`) and `deployTail` -/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina Fe.Sonatina.Stage3.Place

theorem FeERC20.place_runtime :
    placeSec FeERC20.s.asLowered FeERC20.h.runtime "runtime" FeERC20.rr = true := by
  decide +kernel

theorem FeERC20.place_init :
    placeSec FeERC20.s.asLowered FeERC20.h.init "init" FeERC20.ri = true := by
  decide +kernel

theorem FeERC20.placeCheck : FeERC20.s.placeCheck FeERC20.h FeERC20.rr FeERC20.ri = true := by
  simp only [Sidecar.placeCheck, FeERC20.place_runtime, FeERC20.place_init,
    show spillLinkSec FeERC20.s FeERC20.h.runtime "runtime" FeERC20.rr = true by decide +kernel,
    show spillLinkSec FeERC20.s FeERC20.h.init "init" FeERC20.ri = true by decide +kernel,
    show FeERC20.s.embedsGlobals FeERC20.h = true by decide +kernel, Bool.and_self]

theorem FeERC20.deployTail : FeERC20.s.deployTail FeERC20.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.Examples
