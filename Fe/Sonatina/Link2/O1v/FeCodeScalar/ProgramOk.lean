import Fe.Sonatina.Link2.ProgramOk
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Prog

namespace Fe.Link2.O1v.FeCodeScalar

/-- The program's layout and entry plan pass the check (`Fe/Sonatina/Link2/ProgramOk.lean` says what that guarantees). -/
theorem program_ok : Fe.Link2.ProgramOk.programOk P = true := by decide +kernel

end Fe.Link2.O1v.FeCodeScalar
