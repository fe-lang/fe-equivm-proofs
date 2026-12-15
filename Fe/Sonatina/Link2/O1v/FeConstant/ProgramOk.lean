import Fe.Sonatina.Link2.ProgramOk
import Fe.Sonatina.Link2.O1v.FeConstant.Link2Prog
import Fe.IR.Check

/-!
# FeConstant's program passes the program check

`programOk P` (`Fe/Sonatina/Link2/ProgramOk.lean` says what it guarantees), the selectors' hashes (`selectorsOk`), and
fe-spec's own check of the program, `Program.check`.
-/

namespace Fe.Link2.O1v.FeConstant

open Fe.Link2.ProgramOk

theorem program_ok : programOk P = true := by decide +kernel

/-- Each selector is the first four bytes of the Keccak-256 of its signature. -/
theorem selectors_ok : selectorsOk P = true := by decide +kernel

/-- fe-spec's well-formedness check accepts the program. -/
theorem spec_check : (P.check matches .ok _) = true := by decide +kernel

end Fe.Link2.O1v.FeConstant
