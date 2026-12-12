import Fe.Sonatina.Stage3.Steps.EarlyCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-! # Early pass core checks on WETH9 (`-O0`): `Early.checkCore` and empty `aggregateCleanup` -/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

theorem WETH9.early_core :
    Early.checkCore WETH9.early (WETH9.mem.before (WETH9.pre.before WETH9.before)) = true := by
  decide +kernel

theorem WETH9.early_agg_len : WETH9.early.aggregateCleanup.length = 21 := by decide +kernel

theorem WETH9.early_agg_empty : Group.allEmpty WETH9.early.aggregateCleanup = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
