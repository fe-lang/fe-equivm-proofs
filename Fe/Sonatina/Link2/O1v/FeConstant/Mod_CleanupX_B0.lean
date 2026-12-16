import Fe.Sonatina.Stage3.Steps.CleanupXCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_26 : List (Nat × Operand) :=
  []

theorem p_26 : CleanupX.checkWitnessWithDom mStructs mGlobals mdom_3 mfn_43 mfn_37 wL_26 mfn_42 mfn_42 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
