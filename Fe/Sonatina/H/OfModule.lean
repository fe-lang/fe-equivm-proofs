import Fe.Sonatina.H.Syntax

/-!
# The object a handover module denotes (`s3/select`)

The compiler's input is one module, the sidecar's `ir`, with an `object` declaration that names two
sections, `init` and `runtime`, each by its entry function.  `Object.ofModule` is the handover object
that module denotes, and the top of the chain: the bytes refine it (`slice3f_sound`).

Each section holds **all** of the module's functions and declarations (the structs, the fixed memory
limit, the globals), and runs from its entry.  That a section holds more functions than the compiler
keeps for it (`clone_for_funcs` keeps those the entry reaches) is not observable in H: a run only looks
up a function by name, at the entry and at a `call` (`H/Sem.lean`, `ExecBody.call`; `H/Run.lean`), so
it only reaches what the entry reaches.

The symbol tables are not in `ir`.  A section's symbol table is the machine's layout, `(name, offset,
size)` for each `$global` and each `&embed`: `ir` names the embeds (`embed .runtime as &x`) and the
globals, and the offsets and sizes are the compiler's placement, tied to the bytes by the other links
(`embedsGlobals`, `placeCheck`, `deployCheck`).  So they are parameters, as in every slice.
-/

namespace Fe.Sonatina.H

/-- The object a handover module `M` denotes: a constructor section and a runtime section that both hold
    all of `M`'s functions and its declarations, run from the entries `ei` and `er`, under the symbol
    tables `si` and `sr`. -/
def Object.ofModule (M : HModule) (ei er : String) (si sr : List (String × Nat × Nat)) : Object :=
  ⟨⟨M, ei, si⟩, ⟨M, er, sr⟩⟩

end Fe.Sonatina.H
