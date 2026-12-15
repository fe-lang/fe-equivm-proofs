import Fe.Sonatina.Stage3.Steps.CleanupXCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_34 : List (Nat × Operand) :=
  []

theorem p_34 : CleanupX.checkWitnessWithDom mStructs mGlobals mdom_6 mfn_56 mfn_50 wL_34 mfn_55 mfn_55 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
