import Fe.Sonatina.Stage3.Steps.EarlyCheck
import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: pure core and pure group passes of `Early.check` -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem WETH9.early_core :
    Early.checkCore WETH9.early (WETH9.mem.before (WETH9.pre.before WETH9.before)) = true := by
  decide +kernel

theorem WETH9.early_agg_len : WETH9.early.aggregateCleanup.length = 21 := by decide +kernel

theorem WETH9.early_agg_non :
    Group.nonActiveEmpty ([1, 2, 8, 9, 11, 14] ++ [5, 17]) WETH9.early.aggregateCleanup = true := by
  decide +kernel

theorem WETH9.early_agg_pure :
    Group.checkIndices Group.pureAggregateCheckAt [1, 2, 8, 9, 11, 14] WETH9.early.aggregateCleanup
      (WETH9.early.postValidatePrune.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
