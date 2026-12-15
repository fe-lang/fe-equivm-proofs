import Fe.Sonatina.Stage3.Steps.ObjLsCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wX_1 : List (Nat × Nat) :=
  []
private noncomputable def wR_1_f0 : Cfg.MemAvail.Fact := { root := 16, off := 0, ty := Fe.Sonatina.Ty.int 256, len := 32, val := Fe.Sonatina.Operand.var 21 }
private noncomputable def wR_1_f1 : Cfg.MemAvail.Fact := { root := 48, off := 0, ty := Fe.Sonatina.Ty.int 256, len := 32, val := Fe.Sonatina.Operand.var 44 }
private noncomputable def wR_1_l0 : List Cfg.MemAvail.Fact := [wR_1_f0]
private noncomputable def wR_1_l1 : List Cfg.MemAvail.Fact := [wR_1_f1, wR_1_f0]
noncomputable def wR_1 : Cfg.MemAvail.Entry :=
  [(9, []), (19, wR_1_l0), (2, wR_1_l1), (3, wR_1_l1), (45, wR_1_l0), (10, []), (8, []), (7, []), (0, [])]
noncomputable def wL_1 : List (Nat × Operand) :=
  []
noncomputable def wAL_1 : List (Nat × Operand) :=
  []
noncomputable def wD_1 : List Nat :=
  [26, 16]

theorem p_1_A : ObjLs.checkHopA mStructs mGlobals mfn_3 mfn_0 mfn_3 mfn_3 wX_1 wR_1 wL_1 = true := by decide +kernel
theorem p_1_7 : AggAlias.checkWitness mStructs mGlobals mfn_3 mfn_3 wAL_1 = true := by decide +kernel
theorem p_1_10 : LsDead.deadOk mStructs wD_1 mfn_3 mfn_4 = true := by decide +kernel
theorem p_1_11 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_4 mfn_0 = true := by decide +kernel

noncomputable def wX_22 : List (Nat × Nat) :=
  []
private noncomputable def wR_22_f0 : Cfg.MemAvail.Fact := { root := 16, off := 0, ty := Fe.Sonatina.Ty.int 256, len := 32, val := Fe.Sonatina.Operand.var 21 }
private noncomputable def wR_22_f1 : Cfg.MemAvail.Fact := { root := 50, off := 0, ty := Fe.Sonatina.Ty.int 256, len := 32, val := Fe.Sonatina.Operand.var 45 }
private noncomputable def wR_22_l0 : List Cfg.MemAvail.Fact := [wR_22_f0]
private noncomputable def wR_22_l1 : List Cfg.MemAvail.Fact := [wR_22_f1]
noncomputable def wR_22 : Cfg.MemAvail.Entry :=
  [(9, []), (11, []), (19, wR_22_l0), (36, wR_22_l0), (2, wR_22_l1), (3, wR_22_l1), (54, wR_22_l1), (48, []), (38, wR_22_l0), (30, wR_22_l0), (45, wR_22_l0), (21, wR_22_l0), (22, wR_22_l0), (12, []), (10, []), (8, []), (7, []), (0, [])]
noncomputable def wL_22 : List (Nat × Operand) :=
  [(33, Fe.Sonatina.Operand.var 21), (42, Fe.Sonatina.Operand.var 21), (51, Fe.Sonatina.Operand.var 45)]
noncomputable def wAL_22 : List (Nat × Operand) :=
  []
noncomputable def wD_22 : List Nat :=
  [50]

theorem p_22_A : ObjLs.checkHopA mStructs mGlobals mfn_35 mfn_32 mfn_35 mfn_36 wX_22 wR_22 wL_22 = true := by decide +kernel
theorem p_22_7 : AggAlias.checkWitnessWithDom mStructs mGlobals mdom_0 mfn_36 mfn_36 wAL_22 = true := by decide +kernel
theorem p_22_10 : LsDead.deadOk mStructs wD_22 mfn_36 mfn_37 = true := by decide +kernel
theorem p_22_11 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals [mdom_0] mfn_37 mfn_32 = true := by decide +kernel

end Fe.Link2.O1v.FeCodeScalar
