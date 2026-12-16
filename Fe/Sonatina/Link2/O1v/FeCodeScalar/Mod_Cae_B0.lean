import Fe.Sonatina.Stage3.Steps.CaeCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wV_21 : List (Nat × Operand) :=
  [(15, Fe.Sonatina.Operand.var 178)]
noncomputable def wF_21 : List (Nat × Operand) :=
  [(16, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_21 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_21 : Cfg.RangeH.Hint :=
  []
noncomputable def wRZ_21 : Cfg.RangeH.Hint :=
  []

theorem p_21 : Cae.checkWitnessWithDom mStructs mGlobals mdom_3 mfn_34 mfn_29 mfn_33 wV_21 wF_21 wR_21 wRW_21 wRZ_21 = true := by
  decide +kernel

noncomputable def wV_20 : List (Nat × Operand) :=
  [(24, Fe.Sonatina.Operand.var 56), (52, Fe.Sonatina.Operand.var 57)]
noncomputable def wF_20 : List (Nat × Operand) :=
  [(25, Fe.Sonatina.Operand.imm 1 0), (53, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_20 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_20 : Cfg.RangeH.Hint :=
  []
noncomputable def wRZ_20 : Cfg.RangeH.Hint :=
  []

theorem p_20 : Cae.checkWitnessWithDom mStructs mGlobals mdom_0 mfn_32 mfn_25 mfn_31 wV_20 wF_20 wR_20 wRW_20 wRZ_20 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
