import Fe.Sonatina.Check
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data

namespace Fe.Link2.O1v.FeCodeScalar

theorem check_spills : Fe.Sonatina.Check.checkWith plan s = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
