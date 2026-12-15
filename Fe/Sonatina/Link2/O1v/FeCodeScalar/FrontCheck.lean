import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina.Stage3.Place

theorem front_check_core : Early.Front.checkCore front (head.before (early.before (mem.before (pre.before before)))) = true := by
  decide +kernel

theorem front_cr_len : front.constref.length = 6 := by
  decide +kernel

theorem front_cr_empty : Group.allEmpty front.constref = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
