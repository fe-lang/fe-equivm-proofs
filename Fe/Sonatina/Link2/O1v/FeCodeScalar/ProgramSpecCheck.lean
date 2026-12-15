import Fe.Sonatina.Link2.ProgramOk
import Fe.IR.Check
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Prog
-- Not needed: it keeps two large modules from being compiled at once.
import Fe.Sonatina.Link2.O1v.FeCodeScalar.RefinesFe

namespace Fe.Link2.O1v.FeCodeScalar

/-- Each selector is the first four bytes of the Keccak-256 of its signature. -/
theorem selectors_ok : Fe.Link2.ProgramOk.selectorsOk P = true := by decide +kernel

/-- fe-spec's well-formedness check accepts the program. -/
theorem spec_check : (P.check matches .ok _) = true := by decide +kernel

end Fe.Link2.O1v.FeCodeScalar
