import Fe.Sonatina.Stage3.Steps.GroupWitnessCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def early_agg_wit_5_data : List (List Group.FuncWitness × List Group.FuncWitness) :=
  [([], [(Group.FuncWitness.kbAlias false [] [] [(23, Operand.var 6)])])]

theorem early_agg_wit_5 : Group.checkStepWitness (Group.stepBefore early.aggregateCleanup 5 (early.postValidatePrune.before (mem.before (pre.before before)))) (Group.stepAt early.aggregateCleanup 5) early_agg_wit_5_data = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
