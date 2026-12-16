import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Sec_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Sec_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1H

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def s : Sidecar :=
  { object := "FeCodeScalar", objects := [{ name := "FeCodeScalar", sections := [{ name := "init", entry := "contract_init_root_FeCodeScalar", embeds := [("&FeCodeScalar_runtime", "runtime")] }, { name := "runtime", entry := "contract_runtime_root_FeCodeScalar", embeds := [] }] }], module := none, sections := [s_sec_0, s_sec_1] }

end Fe.Link2.O1v.FeCodeScalar
