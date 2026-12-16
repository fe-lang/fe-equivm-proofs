import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina

theorem validate_runtime : Steps.validate (s.symbolsOf "runtime") (s.stepsOf "runtime") (s.machineOf "runtime") = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
