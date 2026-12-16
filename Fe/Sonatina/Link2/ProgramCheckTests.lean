import Fe.Sonatina.Link2.ProgramCheck

/-!
# `fe_program_check` and `fe_code_check` accept a file's content and refuse altered copies

The program is FeConstant's (`Tests/FeConstant.O0.spec-ir.json`).  `P` is loaded by `fe_program`; each altered copy
differs from it in one place, of the kinds a fault in a printed literal could have.
-/

namespace Fe.Link2.ProgramCheckTests

open Fe.IR

fe_library lib from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json" using lib

/-- `P` with its function `i` changed by `f`. -/
def withFunc (i : Nat) (f : Func → Func) : Program :=
  { P with funcs := ⟨P.funcs.toList.modify i f⟩ }

/-- `f` with its body changed by `g`. -/
def withBody (g : Body → Body) (f : Func) : Func :=
  match f.kind with
  | .body owner projection dropImpl result body =>
    { f with kind := .body owner projection dropImpl result (g body) }
  | .intrinsic .. => f

/-- `b` without the last statement of its first block. -/
def dropStatement (b : Body) : Body :=
  { b with blocks := ⟨b.blocks.toList.modify 0 fun k => { k with statements := ⟨k.statements.toList.dropLast⟩ }⟩ }

/-- The index of the first function whose first block has a statement. -/
def target : Nat :=
  P.funcs.toList.findIdx fun f => match f.kind with
    | .body _ _ _ _ b => (b.blocks.toList.head?.map (·.statements.size)).getD 0 != 0
    | .intrinsic .. => false

def version : Program := { P with version := P.version + 1 }
def unchanged : Program := withFunc target id
def statement : Program := withFunc target (withBody dropStatement)
def entry : Program := withFunc target (withBody fun b => { b with entry := b.entry + 1 })
def name : Program := withFunc target fun f => { f with name := f.name ++ " " }
def shorter : Program := { P with funcs := ⟨P.funcs.toList.dropLast⟩ }

fe_program_check P_eq : P from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

fe_program_check unchanged_eq : unchanged from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

/--
error: fe_program_check: Fe.Link2.ProgramCheckTests.version is not the program of Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json linked against Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json
-/
#guard_msgs in
fe_program_check version_eq : version from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

/--
error: fe_program_check: Fe.Link2.ProgramCheckTests.statement is not the program of Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json linked against Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json
-/
#guard_msgs in
fe_program_check statement_eq : statement from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

/--
error: fe_program_check: Fe.Link2.ProgramCheckTests.entry is not the program of Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json linked against Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json
-/
#guard_msgs in
fe_program_check entry_eq : entry from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

/--
error: fe_program_check: Fe.Link2.ProgramCheckTests.name is not the program of Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json linked against Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json
-/
#guard_msgs in
fe_program_check name_eq : name from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

/--
error: fe_program_check: Fe.Link2.ProgramCheckTests.shorter is not the program of Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json linked against Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json
-/
#guard_msgs in
fe_program_check shorter_eq : shorter from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json"
  using "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"

def code : ByteArray := ⟨#[
  54, 96, 4, 144, 16, 96, 32, 87, 95, 53, 96, 224, 28, 99, 133, 187, 125, 105, 129, 20, 96, 26, 87, 96,
  32, 86, 91, 52, 21, 96, 36, 87, 91, 95, 95, 253, 91, 96, 42, 95, 82, 96, 32, 95, 243]⟩

/-- `code` with its last byte changed. -/
def codeLast : ByteArray := ⟨⟨code.data.toList.modify (code.size - 1) (· + 1)⟩⟩

fe_code_check code_eq : code from "Fe/Sonatina/Link2/O1v/FeConstant/Tests/FeConstant.O1v.runtime.bin"

/--
error: fe_code_check: Fe.Link2.ProgramCheckTests.codeLast is not the code in Fe/Sonatina/Link2/O1v/FeConstant/Tests/FeConstant.O1v.runtime.bin
-/
#guard_msgs in
fe_code_check codeLast_eq : codeLast from "Fe/Sonatina/Link2/O1v/FeConstant/Tests/FeConstant.O1v.runtime.bin"

end Fe.Link2.ProgramCheckTests
