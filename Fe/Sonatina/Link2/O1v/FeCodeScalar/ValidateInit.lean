import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina

theorem validate_init : Steps.validate (s.symbolsOf "init") (s.stepsOf "init") (s.machineOf "init") = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
