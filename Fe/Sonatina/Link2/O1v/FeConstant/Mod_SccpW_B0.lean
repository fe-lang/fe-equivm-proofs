import Fe.Sonatina.Stage3.Steps.SccpAliasCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_6 : List (Nat × Operand) :=
  [(176, Fe.Sonatina.Operand.imm 256 0), (177, Fe.Sonatina.Operand.imm 1 1), (175, Fe.Sonatina.Operand.var 8), (179, Fe.Sonatina.Operand.imm 1 1)]

theorem p_6 : SccpAlias.checkWitness mStructs mGlobals mfn_15 mfn_13 false wL_6 = true := by
  decide +kernel

noncomputable def wL_7 : List (Nat × Operand) :=
  []

theorem p_7 : SccpAlias.checkWitness mStructs mGlobals mfn_16 mfn_14 false wL_7 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
