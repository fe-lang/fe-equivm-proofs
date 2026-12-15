import Fe.Sonatina.Stage3.Steps.EarlyCheck
import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina.Stage3.Place

theorem early_check_core : Early.checkCore early (mem.before (pre.before before)) = true := by
  decide +kernel

theorem early_agg_len : early.aggregateCleanup.length = 21 := by
  decide +kernel

theorem early_agg_nonactive : Group.nonActiveEmpty [5] early.aggregateCleanup = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
