import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.S11b
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# The four passes before the edge split (sidecar version 12)

A sidecar of version 12 records, per section, seventy-one passes of the compiler between the section's
selected functions (`lowered`) and its `source_ir` (`S13Read.lean`'s `passKinds`): the forty-one of the EVM pipeline before the
memory legalization (`Early.Front.Rec`, `Early.Head.Rec`, `Early.Rec`), the memory legalization (`legalize_edge_split`,
`mem_legalize`, `mem_cleanup`) and the twenty-two of the raw cleanup after it (`Mem.Rec`), then `fold_fresh`,
`keccak_words`, `promote_mallocs`, `unit_erasure` and `edge_split` (`Pre.Rec` and `S13.check`).  The memory legalization's passes are
`Mem.lean`'s (steps whose texts have aggregate values, which the handover reader reads): its record starts at the object before
`fold_fresh`, where this file's ends.  The last pass is S13's (`S13.check`).  This file is about the four between, whose objects and
check it defines:

- `Pre.Changed`: what one pass changed in an object: the functions it lists, in the constructor
  section and in the runtime, each as it stood before the pass.  `Changed.before c h` is the
  object before the pass, from the object `h` after it: `h` with those functions put back, by name
  (`HSection.update`).  A pass that changed nothing is `⟨[], []⟩`.
- `Pre.Rec`: the `Changed` of each of the four passes.  `Rec.before r h` is the object before
  `fold_fresh`, from the object `h` before the edge split (the object after `unit_erasure`).
- `Pre.check r h`: `h` is the object before the edge split; each pass has its own checker
  (`checkFoldFresh`, `checkKeccakWords`, `checkPromoteMallocs`, `checkUnitErasure`), which takes the
  object after its pass and the pass's `Changed`.  `keccak_words` is checked by S11a
  (`S11a.checkUpdate`) and `promote_mallocs` by S11b (`S11b.checkUpdate`): each function the step lists
  against the function of its name in the object after the pass; the other two accept only a pass that
  changed nothing (they are the identity on the corpus), and a checker with a proof replaces each.  Each
  is sound as `ObjRefines (c.before h) h` (`Pre.check_sound`, `Slice3a.lean`, lifted to the conditions of the frame).

An empty step costs nothing in the kernel.  The objects are not stored five times: the one object
`h` and the record `r` (lists of functions, `[]` for a pass that changed nothing) are the data, and
the object before or after a pass is a term built from them, a `let` that nothing forces until a
checker reads it.  A checker that reads the lists only never makes the kernel evaluate an object, and
`S11a.checkUpdate` of a step that lists nothing is `true` without reading the object (`List.all` on
`[]`); for a step that lists functions it finds each by name in the object after the pass and
compares it, and never builds the object before the pass nor compares the unchanged functions.  For
an empty record the object before `fold_fresh` is the one before the split by `HSection.update_nil`
(a simp lemma, `Rec.before_of_isEmpty`), not a second copy that a `decide` has to compare.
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

/-- The object before the pass, from the object `h` after it: the changed functions as they stood
    (`HSection.updateF`: `update` with the names compared by size first, for the kernel). -/
def Changed.before (c : Changed) (h : H.Object) : H.Object :=
  ⟨h.init.updateF c.init, h.runtime.updateF c.runtime⟩

theorem Changed.before_eq (c : Changed) (h : H.Object) :
    c.before h = ⟨h.init.update c.init, h.runtime.update c.runtime⟩ := by
  simp only [Changed.before, HSection.updateF_eq]

/-- The four passes before the edge split, in the order the compiler runs them. -/
structure Rec where
  foldFresh : Changed
  keccakWords : Changed
  promoteMallocs : Changed
  unitErasure : Changed
  deriving Repr, DecidableEq

/-- No pass changed a function. -/
def Rec.isEmpty (r : Rec) : Bool :=
  r.foldFresh.isEmpty && r.keccakWords.isEmpty && r.promoteMallocs.isEmpty && r.unitErasure.isEmpty

/-- The object before `fold_fresh`, from the object `h` before the edge split. -/
def Rec.before (r : Rec) (h : H.Object) : H.Object :=
  r.foldFresh.before (r.keccakWords.before (r.promoteMallocs.before (r.unitErasure.before h)))

/-- `fold_fresh` (S10, `fold_fresh_aggregates_in`) is accepted only if it changed no function.  The
    first argument is the object after the pass. -/
def checkFoldFresh (_h : H.Object) (c : Changed) : Bool := c.isEmpty

/-- `keccak_words` (S11a, `lower_keccak256_words`) is accepted if each function it lists is the
    function of its name in the object after the pass (the first argument), or `S11a.checkFunc`
    accepts that function as its rewrite.  A pass that changed nothing is accepted. -/
def checkKeccakWords (h : H.Object) (c : Changed) : Bool := S11a.checkUpdate h c.init c.runtime

/-- `promote_mallocs` (S11b, `promote_local_mallocs`) is accepted if each function it lists is the
    function of its name in the object after the pass (the first argument), or `S11b.checkFunc`
    accepts that function as its rewrite.  A pass that changed nothing is accepted. -/
def checkPromoteMallocs (h : H.Object) (c : Changed) : Bool := S11b.checkUpdate h c.init c.runtime

/-- `unit_erasure` (S12, `erase_unit_values`) is accepted only if it changed no function.  The
    first argument is the object after the pass. -/
def checkUnitErasure (_h : H.Object) (c : Changed) : Bool := c.isEmpty

/-- Each of the four passes is accepted, `h` being the object before the edge split: the object
    after a pass is the object before the next. -/
def check (r : Rec) (h : H.Object) : Bool :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  checkFoldFresh h₁ r.foldFresh && checkKeccakWords h₂ r.keccakWords &&
    checkPromoteMallocs h₃ r.promoteMallocs && checkUnitErasure h r.unitErasure

end Fe.Sonatina.Stage3.Place.Pre
