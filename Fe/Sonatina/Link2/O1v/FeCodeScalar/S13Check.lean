import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina.Stage3.Place

theorem s13_check : S13.check before h = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
