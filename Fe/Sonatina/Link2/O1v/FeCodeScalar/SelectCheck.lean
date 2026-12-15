import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina.Stage3.Place

theorem select_check : Select.check ir.module ir.initEntry ir.runtimeEntry
    (front.before (head.before (early.before (mem.before (pre.before before))))) = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
