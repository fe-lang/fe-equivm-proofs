import Fe.Sonatina.Stage3.Steps.AggAliasCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_21 : List (Nat × Operand) :=
  ([(9, Fe.Sonatina.Operand.imm 256 0), (11, Fe.Sonatina.Operand.imm 256 0), (94, Fe.Sonatina.Operand.imm 256 32), (99, Fe.Sonatina.Operand.var 92), (102, Fe.Sonatina.Operand.var 100), (96, Fe.Sonatina.Operand.imm 256 32), (108, Fe.Sonatina.Operand.var 103), (110, Fe.Sonatina.Operand.var 106), (112, Fe.Sonatina.Operand.var 103), (115, Fe.Sonatina.Operand.var 103), (116, Fe.Sonatina.Operand.var 113), (118, Fe.Sonatina.Operand.var 103), (123, Fe.Sonatina.Operand.var 106), (126, Fe.Sonatina.Operand.var 124), (127, Fe.Sonatina.Operand.var 113), (120, Fe.Sonatina.Operand.var 103), (132, Fe.Sonatina.Operand.var 111), (135, Fe.Sonatina.Operand.imm 256 32), (129, Fe.Sonatina.Operand.var 113), (140, Fe.Sonatina.Operand.var 133), (143, Fe.Sonatina.Operand.var 141), (144, Fe.Sonatina.Operand.var 113), (137, Fe.Sonatina.Operand.imm 256 32), (146, Fe.Sonatina.Operand.var 111), (148, Fe.Sonatina.Operand.var 113), (151, Fe.Sonatina.Operand.var 103), (156, Fe.Sonatina.Operand.var 106), (159, Fe.Sonatina.Operand.imm 256 32), (153, Fe.Sonatina.Operand.var 103), (164, Fe.Sonatina.Operand.var 157), (167, Fe.Sonatina.Operand.var 165), (161, Fe.Sonatina.Operand.imm 256 32)] ++ [(39, Fe.Sonatina.Operand.var 37), (40, Fe.Sonatina.Operand.var 37), (43, Fe.Sonatina.Operand.imm 256 32), (49, Fe.Sonatina.Operand.var 37), (52, Fe.Sonatina.Operand.var 50), (53, Fe.Sonatina.Operand.var 37), (45, Fe.Sonatina.Operand.imm 256 32), (60, Fe.Sonatina.Operand.var 58), (61, Fe.Sonatina.Operand.var 58), (63, Fe.Sonatina.Operand.imm 256 32), (68, Fe.Sonatina.Operand.var 58), (71, Fe.Sonatina.Operand.var 69), (72, Fe.Sonatina.Operand.var 58), (65, Fe.Sonatina.Operand.imm 256 32), (77, Fe.Sonatina.Operand.imm 256 32), (82, Fe.Sonatina.Operand.var 75), (85, Fe.Sonatina.Operand.var 83), (79, Fe.Sonatina.Operand.imm 256 32)])

theorem p_21 : AggAlias.checkWitnessWithDom mStructs mGlobals mdom_2 mfn_37 mfn_33 wL_21 = true := by
  decide +kernel

noncomputable def wL_22 : List (Nat × Operand) :=
  [(4, Fe.Sonatina.Operand.var 11)]

theorem p_22 : AggAlias.checkWitness mStructs mGlobals mfn_38 mfn_9 wL_22 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
