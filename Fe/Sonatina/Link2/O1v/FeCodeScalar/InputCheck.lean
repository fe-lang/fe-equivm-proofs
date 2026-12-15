import Fe.Sonatina.Link2.ProgramCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Bin
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Prog

/-!
The constants the theorems are about, against the compiler's files.  Each command adds a theorem of the kernel,
`constant = literal`.  That the literal is the file's content is not a theorem: it rests on the reader and on `ToExpr`
(`Fe/Sonatina/Link2/ProgramCheck.lean`), as `P` itself does, which `fe_program` loads.
-/

namespace Fe.Link2.O1v.FeCodeScalar

fe_code_check initBin_eq : initBin from "Fe/Sonatina/Link2/O1v/FeCodeScalar/Tests/FeCodeScalar.O1v.bin"

fe_code_check runtimeBin_eq : runtimeBin from "Fe/Sonatina/Link2/O1v/FeCodeScalar/Tests/FeCodeScalar.O1v.runtime.bin"

end Fe.Link2.O1v.FeCodeScalar
