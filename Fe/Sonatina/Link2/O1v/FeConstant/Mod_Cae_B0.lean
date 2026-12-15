import Fe.Sonatina.Stage3.Steps.CaeCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wV_16 : List (Nat × Operand) :=
  [(12, Fe.Sonatina.Operand.var 175)]
noncomputable def wF_16 : List (Nat × Operand) :=
  [(13, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_16 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_16 : Cfg.RangeH.Hint :=
  []
noncomputable def wRZ_16 : Cfg.RangeH.Hint :=
  []

theorem p_16 : Cae.checkWitnessWithDom mStructs mGlobals mdom_1 mfn_26 mfn_23 mfn_25 wV_16 wF_16 wR_16 wRW_16 wRZ_16 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
