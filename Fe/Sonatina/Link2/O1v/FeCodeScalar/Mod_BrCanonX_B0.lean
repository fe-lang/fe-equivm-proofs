import Fe.Sonatina.Stage3.Steps.BrCanonXCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_26 : BrCanonX.checkWitnessWithDom mStructs mGlobals mdom_5 mfn_45 mfn_38 mfn_43 mfn_44 = true := by
  decide +kernel

theorem p_27 : BrCanonX.checkWitness mStructs mGlobals mfn_48 mfn_30 mfn_46 mfn_47 = true := by
  decide +kernel

theorem p_25 : BrCanonX.checkWitnessWithDom mStructs mGlobals mdom_4 mfn_42 mfn_35 mfn_40 mfn_41 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
