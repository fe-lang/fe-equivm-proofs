import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Link2.O1v.FeConstant.PipeData

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina.Stage3.Place

theorem pre_check : Pre.check pre before = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
