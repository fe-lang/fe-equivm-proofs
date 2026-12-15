import Fe.Sonatina.Stage3.Steps.BrCanonXCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_19 : BrCanonX.checkWitnessWithDom mStructs mGlobals mdom_2 mfn_33 mfn_27 mfn_31 mfn_32 = true := by
  decide +kernel

theorem p_18 : BrCanonX.checkWitness mStructs mGlobals mfn_30 mfn_0 mfn_28 mfn_29 = true := by
  decide +kernel

theorem p_20 : BrCanonX.checkWitness mStructs mGlobals mfn_36 mfn_24 mfn_34 mfn_35 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
