import Fe.Sonatina.Stage3.Steps.AggAliasCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_29 : List (Nat × Operand) :=
  ([(12, Fe.Sonatina.Operand.imm 256 0), (14, Fe.Sonatina.Operand.imm 256 0), (97, Fe.Sonatina.Operand.imm 256 32), (102, Fe.Sonatina.Operand.var 95), (105, Fe.Sonatina.Operand.var 103), (99, Fe.Sonatina.Operand.imm 256 32), (111, Fe.Sonatina.Operand.var 106), (113, Fe.Sonatina.Operand.var 109), (115, Fe.Sonatina.Operand.var 106), (118, Fe.Sonatina.Operand.var 106), (119, Fe.Sonatina.Operand.var 116), (121, Fe.Sonatina.Operand.var 106), (126, Fe.Sonatina.Operand.var 109), (129, Fe.Sonatina.Operand.var 127), (130, Fe.Sonatina.Operand.var 116), (123, Fe.Sonatina.Operand.var 106), (135, Fe.Sonatina.Operand.var 114), (138, Fe.Sonatina.Operand.imm 256 32), (132, Fe.Sonatina.Operand.var 116), (143, Fe.Sonatina.Operand.var 136), (146, Fe.Sonatina.Operand.var 144), (147, Fe.Sonatina.Operand.var 116), (140, Fe.Sonatina.Operand.imm 256 32), (149, Fe.Sonatina.Operand.var 114), (151, Fe.Sonatina.Operand.var 116), (154, Fe.Sonatina.Operand.var 106), (159, Fe.Sonatina.Operand.var 109), (162, Fe.Sonatina.Operand.imm 256 32), (156, Fe.Sonatina.Operand.var 106), (167, Fe.Sonatina.Operand.var 160), (170, Fe.Sonatina.Operand.var 168), (164, Fe.Sonatina.Operand.imm 256 32)] ++ [(42, Fe.Sonatina.Operand.var 40), (43, Fe.Sonatina.Operand.var 40), (46, Fe.Sonatina.Operand.imm 256 32), (52, Fe.Sonatina.Operand.var 40), (55, Fe.Sonatina.Operand.var 53), (56, Fe.Sonatina.Operand.var 40), (48, Fe.Sonatina.Operand.imm 256 32), (63, Fe.Sonatina.Operand.var 61), (64, Fe.Sonatina.Operand.var 61), (66, Fe.Sonatina.Operand.imm 256 32), (71, Fe.Sonatina.Operand.var 61), (74, Fe.Sonatina.Operand.var 72), (75, Fe.Sonatina.Operand.var 61), (68, Fe.Sonatina.Operand.imm 256 32), (80, Fe.Sonatina.Operand.imm 256 32), (85, Fe.Sonatina.Operand.var 78), (88, Fe.Sonatina.Operand.var 86), (82, Fe.Sonatina.Operand.imm 256 32)])

theorem p_29 : AggAlias.checkWitnessWithDom mStructs mGlobals mdom_5 mfn_50 mfn_45 wL_29 = true := by
  decide +kernel

noncomputable def wL_30 : List (Nat × Operand) :=
  [(4, Fe.Sonatina.Operand.var 11)]

theorem p_30 : AggAlias.checkWitness mStructs mGlobals mfn_51 mfn_12 wL_30 = true := by
  decide +kernel

noncomputable def wL_28 : List (Nat × Operand) :=
  [(47, Fe.Sonatina.Operand.var 45)]

theorem p_28 : AggAlias.checkWitnessWithDom mStructs mGlobals mdom_4 mfn_49 mfn_42 wL_28 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
