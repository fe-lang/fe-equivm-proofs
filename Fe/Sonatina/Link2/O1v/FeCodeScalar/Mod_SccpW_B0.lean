import Fe.Sonatina.Stage3.Steps.SccpAliasCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_8 : List (Nat × Operand) :=
  [(179, Fe.Sonatina.Operand.imm 256 0), (180, Fe.Sonatina.Operand.imm 1 1), (178, Fe.Sonatina.Operand.var 11), (182, Fe.Sonatina.Operand.imm 1 1)]

theorem p_8 : SccpAlias.checkWitness mStructs mGlobals mfn_19 mfn_16 false wL_8 = true := by
  decide +kernel

noncomputable def wL_9 : List (Nat × Operand) :=
  []

theorem p_9 : SccpAlias.checkWitness mStructs mGlobals mfn_20 mfn_17 false wL_9 = true := by
  decide +kernel

noncomputable def wL_7 : List (Nat × Operand) :=
  [(28, Fe.Sonatina.Operand.var 56), (43, Fe.Sonatina.Operand.var 21), (57, Fe.Sonatina.Operand.imm 256 0), (54, Fe.Sonatina.Operand.var 49)]

theorem p_7 : SccpAlias.checkWitness mStructs mGlobals mfn_18 mfn_3 false wL_7 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
