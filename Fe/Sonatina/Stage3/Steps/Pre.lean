import Fe.Sonatina.Stage3.Steps.Syntax

/-!
# The four passes before the edge split (sidecar version 8)

A sidecar of version 8 records, per section, five passes of the compiler between the IR the
machine lowering starts from (`lowered`) and the section's `source_ir`: `fold_fresh`,
`keccak_words`, `promote_mallocs`, `unit_erasure` and `edge_split` (`S13Read.lean`).  The last is
S13's (`S13.check`).  This file is about the first four, whose objects and check it defines:

- `Pre.Changed`: what one pass changed in an object: the functions it lists, in the constructor
  section and in the runtime, each as it stood before the pass.  `Changed.before c h` is the
  object before the pass, from the object `h` after it: `h` with those functions put back, by name
  (`HSection.update`).  A pass that changed nothing is `⟨[], []⟩`.
- `Pre.Rec`: the `Changed` of each of the four passes.  `Rec.before r h` is the object before
  `fold_fresh`, from the object `h` before the edge split (the object after `unit_erasure`).
- `Pre.check r`: accepts each pass only if it changed nothing, one function per pass
  (`checkFoldFresh`, `checkKeccakWords`, `checkPromoteMallocs`, `checkUnitErasure`).  Each pass
  gets its own checker when it has a proof; `keccak_words` (S11a) and `promote_mallocs` (S11b) have
  real work in the corpus (`s3/v8-reader/HANDOFF.md`), the other two are the identity on it.
  `Pre.check_sound` (`Slice3a.lean`) is the soundness theorem.

An empty step costs nothing in the kernel.  The objects are not stored five times: the one object
`h` and the record `r` (lists of functions, `[]` for a pass that changed nothing) are the data, and
the object before a pass is a term built from them.  `Pre.check` reads the lists only, so the kernel
never evaluates an object to decide it, and for an empty list the object before the pass is the
object after it by `HSection.update_nil` (a simp lemma, `Changed.before_of_isEmpty`), not a second
copy that a `decide` has to compare.
-/

namespace Fe.Sonatina.H

/-- Replacing no function changes nothing. -/
@[simp] theorem HModule.update_nil (M : HModule) : M.update [] = M := by
  simp [HModule.update]

@[simp] theorem HSection.update_nil (S : HSection) : S.update [] = S := by
  simp [HSection.update]

end Fe.Sonatina.H

namespace Fe.Sonatina.Stage3.Place.Pre

open Fe.Sonatina Fe.Sonatina.H

/-- What one pass changed: the functions it lists in the constructor section and in the runtime
    section, each as it stood before the pass.  The pass left every other function as it was. -/
structure Changed where
  init : List HFunc
  runtime : List HFunc
  deriving Repr, DecidableEq

/-- The pass changed no function. -/
def Changed.isEmpty (c : Changed) : Bool := c.init.isEmpty && c.runtime.isEmpty

/-- The object before the pass, from the object `h` after it: the changed functions as they stood. -/
def Changed.before (c : Changed) (h : H.Object) : H.Object :=
  ⟨h.init.update c.init, h.runtime.update c.runtime⟩

/-- The four passes before the edge split, in the order the compiler runs them. -/
structure Rec where
  foldFresh : Changed
  keccakWords : Changed
  promoteMallocs : Changed
  unitErasure : Changed
  deriving Repr, DecidableEq

/-- The object before `fold_fresh`, from the object `h` before the edge split. -/
def Rec.before (r : Rec) (h : H.Object) : H.Object :=
  r.foldFresh.before (r.keccakWords.before (r.promoteMallocs.before (r.unitErasure.before h)))

/-- `fold_fresh` (S10, `fold_fresh_aggregates_in`) is accepted only if it changed no function. -/
def checkFoldFresh (c : Changed) : Bool := c.isEmpty

/-- `keccak_words` (S11a, `lower_keccak256_words`) is accepted only if it changed no function. -/
def checkKeccakWords (c : Changed) : Bool := c.isEmpty

/-- `promote_mallocs` (S11b, `promote_local_mallocs`) is accepted only if it changed no function. -/
def checkPromoteMallocs (c : Changed) : Bool := c.isEmpty

/-- `unit_erasure` (S12, `erase_unit_values`) is accepted only if it changed no function. -/
def checkUnitErasure (c : Changed) : Bool := c.isEmpty

/-- Each of the four passes is accepted. -/
def check (r : Rec) : Bool :=
  checkFoldFresh r.foldFresh && checkKeccakWords r.keccakWords &&
    checkPromoteMallocs r.promoteMallocs && checkUnitErasure r.unitErasure

end Fe.Sonatina.Stage3.Place.Pre
