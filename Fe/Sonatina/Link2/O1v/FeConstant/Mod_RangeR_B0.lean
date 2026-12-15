import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_12 : List (Nat × Operand) :=
  [(10, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_12 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_12 : Cfg.RangeH.Hint :=
  []

theorem p_12 : BranchPrune.checkWitnessRWithDom mStructs mGlobals mdom_0 mfn_21 mfn_18 wL_12 wR_12 wRW_12 = true := by
  decide +kernel

noncomputable def wL_11 : List (Nat × Operand) :=
  []
noncomputable def wR_11 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_11 : Cfg.RangeH.Hint :=
  []

theorem p_11 : BranchPrune.checkWitnessR mStructs mGlobals mfn_20 mfn_17 wL_11 wR_11 wRW_11 = true := by
  decide +kernel

noncomputable def wL_13 : List (Nat × Operand) :=
  []
noncomputable def wR_13 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_13 : Cfg.RangeH.Hint :=
  []

theorem p_13 : BranchPrune.checkWitnessR mStructs mGlobals mfn_22 mfn_19 wL_13 wR_13 wRW_13 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
