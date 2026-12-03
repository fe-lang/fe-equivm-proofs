import Fe.Sonatina.Stage3.Steps.Slice3a
import Fe.Sonatina.Stage3.Steps.Prune

/-!
# The split groups of passes (sidecar version 12)

Version 12 of the sidecar records seventy-one passes, where version 11 recorded twenty-five: three of those, which are
each a group of the compiler's passes, are split into the passes they run:

| group | places | version 11 | passes |
|---|---|---|---|
| `constrefPasses` | 0 to 5 | `constref_specialize` | 6 |
| `aggregatePasses` | 19 to 39 | `aggregate_cleanup` | 21 |
| `rawPasses` | 44 to 65 | `raw_memory_cleanup` | 22 (with `dead_alloca_trees` and `reuse_terminal_word_buffers` of their own) |

A group is a list of steps, one per pass, in the order the compiler runs them (`Step`): what the pass changed, as it stood
before it (`Changed`: the functions it lists, and, for `prune_funcs`, the functions it dropped), or why the reader could not
say (`Slot.unread`).  `before cs h` is the object before the first pass, from the object `h` after the last (`check` takes
each pass's checker, `PassCheck`, in the same order, and the object after the pass).

**One checker per pass, a plug-in point per pass.**  `PassCheck` is a pass's name, its checker, the checker's soundness and
globals-read statements, and its diagnostic.  Today every pass has `PassCheck.empty`: a pass that lists a function, or
drops one, is refused with the pass's name (`why`); an unread step is refused with its reason.  To plug a checker in, define
a `PassCheck` for the pass (its `check`, `sound`, `globalsRead` and `why` for the object after the pass and the step) and
replace the entry of the pass's place in `constrefPasses`, `aggregatePasses` or `rawPasses`, as `checkObjLowerOf` was
plugged into `Early.Front`: no theorem about a record changes, the soundness of the group is `check_sound`.  The kinds the
reader expects (`S13Read.passKinds`) are the names of these entries.

An empty step costs nothing in the kernel, as everywhere in the frame: `PassCheck.empty`'s checker never reads the
object, so the object before a pass (`before`) is never built for a group whose steps are empty.

`Slot`, the step of a pass the reader may not have made an object of, and `GlobalsReadBoth` are `Early.Head`'s (they are
defined here, with their namespace, because `Mem.lean` and `Early.lean` come before `EarlyHead.lean` and have groups).
-/

namespace Fe.Sonatina.Stage3.Place.Early.Head

open Fe.Sonatina Fe.Sonatina.H

/-- A step of a pass: what the reader read, or why it could not make an object of it. -/
inductive Slot (α : Type) where
  | step (a : α)
  | unread (reason : String)
  deriving Repr, DecidableEq

/-- The object before a step, from the object after it: the step's `before`, or the object itself if the step
    is unread (every checker refuses an unread step, so the object is then not claimed to be anything). -/
def Slot.apply {α : Type} (b : α → H.Object → H.Object) : Slot α → H.Object → H.Object
  | .step a, h => b a h
  | .unread _, h => h

/-- The globals the code reads, read through a step (`GlobalsRead` of both sections of `h`). -/
def GlobalsReadBoth (h : H.Object) (rc ic : ByteArray) : Prop :=
  h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic

end Fe.Sonatina.Stage3.Place.Early.Head

namespace Fe.Sonatina.Stage3.Place.Group

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- What one pass of a group changed in an object: the functions it lists (in the constructor section and in the runtime),
    each as it stood before the pass, and the functions it dropped (`prune_funcs`), each as it stood before it. -/
structure Changed where
  changed : Pre.Changed
  dropped : Prune.Dropped
  deriving Repr, DecidableEq

/-- The pass changed no function and dropped none. -/
def Changed.isEmpty (c : Changed) : Bool := c.changed.isEmpty && c.dropped.isEmpty

/-- The object before the pass, from the object `h` after it: the dropped functions added, the listed ones put back. -/
def Changed.before (c : Changed) (h : H.Object) : H.Object := c.changed.before (c.dropped.before h)

theorem Changed.before_of_isEmpty {c : Changed} (hc : c.isEmpty = true) (h : H.Object) : c.before h = h := by
  simp only [Changed.isEmpty, Bool.and_eq_true] at hc
  simp only [Changed.before, Prune.Dropped.before_of_isEmpty hc.2, Pre.Changed.before_of_isEmpty hc.1]

/-- The step of a pass of a group. -/
abbrev Step := Early.Head.Slot Changed

/-- A step that lists no function and drops none. -/
def emptyStep : Step → Bool
  | .step c => c.isEmpty
  | .unread _ => false

theorem emptyStep_sound {h : H.Object} {c : Step} (hc : emptyStep c = true) :
    ObjRefines (c.apply Changed.before h) h := by
  cases c with
  | step c =>
    simp only [emptyStep] at hc
    simp only [Early.Head.Slot.apply]
    rw [Changed.before_of_isEmpty hc]
    exact ObjRefines.refl h
  | unread _ => simp [emptyStep] at hc

theorem emptyStep_globalsRead {h : H.Object} {c : Step} {rc ic : ByteArray} (hc : emptyStep c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Changed.before h) rc ic := by
  cases c with
  | step c =>
    simp only [emptyStep] at hc
    simp only [Early.Head.Slot.apply]
    rw [Changed.before_of_isEmpty hc]
    exact hr
  | unread _ => simp [emptyStep] at hc

/-- Why `emptyStep` refuses a step of the pass `name`: the pass, the section and the reason. -/
def whyEmpty (name : String) : Step → Option (String × String × String)
  | .step c =>
    (c.changed.init.head?.map fun f => (name, "init", s!"{f.name}: a function the pass changed (the step is accepted only if empty)")) <|>
      (c.changed.runtime.head?.map fun f => (name, "runtime", s!"{f.name}: a function the pass changed (the step is accepted only if empty)")) <|>
      (c.dropped.init.head?.map fun f => (name, "init", s!"{f.name}: a function the pass dropped (the step is accepted only if empty)")) <|>
      (c.dropped.runtime.head?.map fun f => (name, "runtime", s!"{f.name}: a function the pass dropped (the step is accepted only if empty)"))
  | .unread r => some (name, "", r)

/-- The checker of one pass of a group, with what the frame needs of it: the pass's `name`; `check h c`, given the
    object `h` after the pass and the pass's step; its soundness (the object before the pass refines the object after
    it) and globals-read statements; and the diagnostic, `none` for an accepted step, else the pass, the section and
    the reason. -/
structure PassCheck where
  name : String
  check : H.Object → Step → Bool
  sound : ∀ {h : H.Object} {c : Step}, check h c = true → ObjRefines (c.apply Changed.before h) h
  globalsRead : ∀ {h : H.Object} {c : Step} {rc ic : ByteArray}, check h c = true →
    GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Changed.before h) rc ic
  why : H.Object → Step → Option (String × String × String)

/-- The checker of a pass that has none yet: the step must list no function and drop none.  The object is not read. -/
def PassCheck.empty (name : String) : PassCheck where
  name := name
  check _ c := emptyStep c
  sound hc := emptyStep_sound hc
  globalsRead hc hr := emptyStep_globalsRead hc hr
  why _ c := whyEmpty name c

/-- The object before the first pass of a group, from the object `h` after the last: the steps are in the order the
    compiler runs them, and the object after a pass is the object before the next. -/
def before : List Step → H.Object → H.Object
  | [], h => h
  | c :: cs, h => c.apply Changed.before (before cs h)

/-- Each pass of a group is accepted by its checker (the `i`th of `pcs` for the `i`th step), given the object after the
    pass.  A record with another number of steps than the group has passes is refused. -/
def check : List PassCheck → List Step → H.Object → Bool
  | pc :: pcs, c :: cs, h => pc.check (before cs h) c && check pcs cs h
  | [], [], _ => true
  | _, _, _ => false

/-- An accepted group is a step: the object before its first pass refines the object after its last. -/
theorem check_sound : ∀ {pcs : List PassCheck} {cs : List Step} {h : H.Object},
    check pcs cs h = true → ObjRefines (before cs h) h
  | pc :: pcs, c :: cs, h, hc => by
    simp only [check, Bool.and_eq_true] at hc
    exact (pc.sound hc.1).trans (check_sound hc.2)
  | [], [], h, _ => ObjRefines.refl h
  | [], _ :: _, _, hc => by simp [check] at hc
  | _ :: _, [], _, hc => by simp [check] at hc

/-- The same for the globals the code reads. -/
theorem check_globalsRead : ∀ {pcs : List PassCheck} {cs : List Step} {h : H.Object} {rc ic : ByteArray},
    check pcs cs h = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (before cs h) rc ic
  | pc :: pcs, c :: cs, h, rc, ic, hc, hr => by
    simp only [check, Bool.and_eq_true] at hc
    exact pc.globalsRead hc.1 (check_globalsRead hc.2 hr)
  | [], [], h, _, _, _, hr => hr
  | [], _ :: _, _, _, _, hc, _ => by simp [check] at hc
  | _ :: _, [], _, _, _, hc, _ => by simp [check] at hc

/-- Every step lists no function and drops none. -/
def allEmpty (cs : List Step) : Bool := cs.all emptyStep

/-- A group that changed nothing leaves the object as it was. -/
theorem before_of_allEmpty {cs : List Step} (hc : allEmpty cs = true) (h : H.Object) : before cs h = h := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allEmpty, List.all_cons, Bool.and_eq_true] at hc
    cases c with
    | step c =>
      simp only [before, Early.Head.Slot.apply, ih (by simpa [allEmpty] using hc.2)]
      exact Changed.before_of_isEmpty hc.1 h
    | unread _ => simp [emptyStep] at hc

/-- The code reads each global of `h`'s sections at its symbol, so it does those of `before cs h`: putting functions back
    and adding dropped ones keeps the globals, struct types and symbols, whatever the steps are. -/
theorem globalsRead_before (cs : List Step) {h : H.Object} {rc ic : ByteArray} (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (before cs h) rc ic := by
  induction cs with
  | nil => exact hr
  | cons c cs ih =>
    cases c with
    | step c => exact ih
    | unread _ => exact ih

/-- A record of the group `pcs` in which no pass changed or dropped a function (a step for each pass). -/
def empty (pcs : List PassCheck) : List Step := pcs.map fun _ => .step ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-! ## Why a group is refused (a diagnostic) -/

/-- Why each pass of a group is refused, in the order the compiler runs them, given the object `h` after the last: for a
    refused pass its name, the section and the reason, `none` for an accepted one.  A record with another number of steps
    than the group has passes has one entry, saying so. -/
def verdicts : List PassCheck → List Step → H.Object → List (Option (String × String × String))
  | pc :: pcs, c :: cs, h => pc.why (before cs h) c :: verdicts pcs cs h
  | [], [], _ => []
  | pcs, cs, _ => [some ("", "", s!"the record has {cs.length} steps, the group {pcs.length} passes")]

/-- Why `check pcs cs h` fails: the first pass refused. -/
def why (pcs : List PassCheck) (cs : List Step) (h : H.Object) : Option (String × String × String) :=
  (verdicts pcs cs h).findSome? id

/-! ## The groups and their checkers

One entry per pass, in the order of the places: the plug-in point.  An entry that is not `PassCheck.empty` is a pass with a
checker; the step kinds an existing checker covers unchanged (a `cfg_cleanup` slot: `Merge`, the dead-code and `prune_funcs`
slots: `AdceNorm`, `Prune`) are listed in `s3/v12-reader/HANDOFF.md`, and are not plugged in here. -/

/-- The passes of the constref group, places 0 to 5: the specialization, and the passes that clean up after it (they run
    only if it cloned a function). -/
def constrefPasses : List PassCheck :=
  [.empty "constref_specialize", .empty "dead_arg_elim", .empty "prune_funcs", .empty "sccp", .empty "cfg_cleanup",
    .empty "prune_funcs"]

/-- The passes of the aggregate cleanup, places 19 to 39. -/
def aggregatePasses : List PassCheck :=
  [.empty "cfg_cleanup", .empty "aggregate_combine", .empty "aggregate_scalarize", .empty "cfg_cleanup",
    .empty "scalar_canonicalize", .empty "known_bits_simplify", .empty "sccp", .empty "cfg_cleanup",
    .empty "uniform_const_arg", .empty "dead_arg_elim", .empty "forwarded_ret_elim", .empty "dead_ret_elim",
    .empty "dead_arg_elim", .empty "cfg_cleanup", .empty "branch_canonicalize", .empty "load_store",
    .empty "scalar_canonicalize", .empty "known_bits_simplify", .empty "sccp", .empty "branch_canonicalize",
    .empty "cfg_cleanup"]

/-- The passes of the raw memory cleanup, places 44 to 65, `dead_alloca_trees` and `reuse_terminal_word_buffers` among them. -/
def rawPasses : List PassCheck :=
  [.empty "cfg_cleanup", .empty "branch_canonicalize", .empty "scalar_canonicalize", .empty "gvn", .empty "licm",
    .empty "cfg_cleanup", .empty "branch_canonicalize", .empty "load_store", .empty "checked_arith_elim",
    .empty "merge_index_checks", .empty "range_branch_simplify", .empty "sccp", .empty "loop_strength_reduce",
    .empty "scalar_canonicalize", .empty "load_store", .empty "sccp", .empty "branch_canonicalize",
    .empty "cfg_cleanup", .empty "dead_alloca_trees", .empty "reuse_terminal_word_buffers", .empty "sccp",
    .empty "load_store"]

end Fe.Sonatina.Stage3.Place.Group
