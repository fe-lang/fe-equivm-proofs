import Fe.Sonatina.Stage3.Steps.KbDemandCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_4 : KbDemand.checkFunc mStructs mGlobals mfn_15 mfn_11 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
