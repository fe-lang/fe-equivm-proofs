import Fe.Sonatina.Stage3.Steps.KbDemandCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_3 : KbDemand.checkFunc mStructs mGlobals mfn_12 mfn_8 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
