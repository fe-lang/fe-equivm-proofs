import Fe.IR.Load

/-!
# A generated instance's constants against the compiler's files

An instance whose program is too large for `fe_program` holds it as Lean source that `scripts/GenInstance.lean`
printed.  `fe_program_check h : P from "contract.json" using "library.json"` checks such a constant without the
printer: it links the two files with fe-spec's reader (`Program.link`, as `fe_program` does), quotes the program the
reader gives with the derived `ToExpr` of fe-spec's IR types (`Fe/IR/Load.lean`), and adds

    theorem h : P = <that program as a literal> := rfl

which the kernel checks.  Any difference, in any type, function, statement or string, is an error, and no `h` is added.

`fe_code_check h : code from "contract.bin"` does the same for a `ByteArray` constant and a file of hex digits.

What the kernel does not check is that the literal is the files' content: the theorem names a literal, not a file.  That
rests on this command, the JSON reader and `ToExpr`, the parts `fe_program` rests on.  `Repr`, the generator and the
parsing of the printed source are not trusted.

A path is taken from the package root, as `fe_program` takes it, or is absolute.
-/

namespace Fe.Link2

open Lean Elab Command Meta

/-- `fe_program_check h : P from "contract.json" using "library.json"`: the theorem `h`, that the constant `P` is the
    program fe-spec's reader gives for the contract file linked against the library file. -/
syntax (name := feProgramCheck) "fe_program_check " ident " : " ident " from " str " using " str : command

/-- `fe_code_check h : code from "contract.bin"`: the theorem `h`, that the constant `code` is the bytes the file holds
    in hex. -/
syntax (name := feCodeCheck) "fe_code_check " ident " : " ident " from " str : command

/-- Add the theorem `h : c = value`, of the type `type`, by `rfl`.  The kernel decides; its own message for a difference
    would print both sides. -/
def addEqTheorem (h : Ident) (type : Name) (c : Name) (value : Expr) (notEqual : MessageData) : CommandElabM Unit := do
  let decl := Declaration.thmDecl {
    name := (← getCurrNamespace) ++ h.getId, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst type) (mkConst c) value
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst type) (mkConst c) }
  let opts ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok env => setEnv env
  | .error (.declTypeMismatch ..) => throwError notEqual
  | .error e => liftCoreM <| throwKernelException e

open Fe.IR Fe.IR.Load in
@[command_elab feProgramCheck] def elabFeProgramCheck : CommandElab := fun stx => do
  let `(fe_program_check $h:ident : $p:ident from $path:str using $lib:str) := stx | throwUnsupportedSyntax
  let pName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p
  let libText ← IO.FS.readFile (← resolvePath lib)
  let prog ← match Program.link libText (← IO.FS.readFile (← resolvePath path)) with
    | .ok linked => pure linked.program
    | .error e => throwErrorAt path "fe_program_check: the files do not link: {e}"
  addEqTheorem h ``Program pName (toExpr prog)
    m!"fe_program_check: {pName} is not the program of {path.getString} linked against {lib.getString}"

open Fe.IR Fe.IR.Load in
@[command_elab feCodeCheck] def elabFeCodeCheck : CommandElab := fun stx => do
  let `(fe_code_check $h:ident : $c:ident from $path:str) := stx | throwUnsupportedSyntax
  let cName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let code ← match hexBytes (← IO.FS.readFile (← resolvePath path)).trimAscii.toString with
    | .ok code => pure code
    | .error e => throwErrorAt path "fe_code_check: {e}"
  addEqTheorem h ``ByteArray cName (mkApp (mkConst ``ByteArray.mk) (toExpr code.data))
    m!"fe_code_check: {cName} is not the code in {path.getString}"

end Fe.Link2
