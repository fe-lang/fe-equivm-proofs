import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.Stage3.Place

theorem place_runtime : placeSec s.asLowered h.runtime "runtime" rr = true := by
  decide +kernel

theorem place_init : placeSec s.asLowered h.init "init" ri = true := by
  decide +kernel

theorem spill_link_runtime : spillLinkSecWith (plan "runtime") s h.runtime "runtime" rr = true := by
  decide +kernel

theorem spill_link_init : spillLinkSecWith (plan "init") s h.init "init" ri = true := by
  decide +kernel

theorem embeds_globals : s.embedsGlobals h = true := by
  decide +kernel

theorem place_check : s.placeCheckWith plan h rr ri = true := by
  simp only [Sidecar.placeCheckWith, place_runtime, place_init, spill_link_runtime, spill_link_init,
    embeds_globals, Bool.and_self]

end Fe.Link2.O1v.FeCodeScalar
