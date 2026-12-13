import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Link2.O1v.FeConstant.PipeData

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina.Stage3.Place

theorem head_check : Early.Head.check head (early.before (mem.before (pre.before before))) = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
