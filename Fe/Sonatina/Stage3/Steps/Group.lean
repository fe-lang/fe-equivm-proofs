import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Stage3.Steps.AggComb
import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.Stage3.Steps.Clone
import Fe.Sonatina.Stage3.Steps.ConstRef
import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Stage3.Steps.RangeRecord
import Fe.Sonatina.Stage3.Steps.Prune
import Fe.Sonatina.Stage3.Steps.ReuseWord
import Fe.Sonatina.Stage3.Steps.ScalarCanon
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.Stage3.Steps.LicmP
import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Stage3.Steps.LsrP
import Fe.Sonatina.Stage3.Steps.Gvn
import Fe.Sonatina.Stage3.Steps.GvnPrune
import Fe.Sonatina.Stage3.Steps.SigOptSound
import Fe.Sonatina.Stage3.Steps.OrderedStorePairs
import Fe.Sonatina.Stage3.Steps.Slice3a
import Fe.Sonatina.Stage3.Steps.Tunnel
import Fe.Sonatina.Stage3.Steps.TrivPhi

/-!
# The split groups of passes (sidecar version 13)

Version 12 of the sidecar recorded seventy-one passes, where version 11 recorded twenty-five: three of those, which are
each a group of the compiler's passes, are split into the passes they run:

| group | places | version 11 | passes |
|---|---|---|---|
| `constrefPasses` | 0 to 5 | `constref_specialize` | 6 |
| `aggregatePasses` | 19 to 39 | `aggregate_cleanup` | 21 |
| `rawPasses` | 44 to 65 | `raw_memory_cleanup` | 22 (with `dead_alloca_trees` and `reuse_terminal_word_buffers` of their own) |

A group is a list of steps, one per pass, in the order the compiler runs them (`Step`): what the pass changed, as it stood
before it (`Changed`: its sub-steps, `Sub`, each a kind (`adce`, `cfg_cleanup`, `sccp_fold`, ...) and the functions it lists as
they stood before it, and, for `prune_funcs`, the functions the pass dropped), or why the reader could not say
(`Slot.unread`).  `before cs h` is the object before the first pass, from the object `h` after the last (`check` takes
each pass's checker, `PassCheck`, in the same order, and the object after the pass).

**The facts of a step.**  A `Sub` is a step's kind, the functions it lists (`changed`) and the compiler's facts about each of
them (`facts`, `OptFacts.SubFacts`; version 13): the `ranges` of `known_bits_simplify` and `range_branch_simplify`, the `hoists`
of `licm`, the `strength` recurrences of `loop_strength_reduce` and what `load_store` removed.  They are claims, read for their
shape (`OptFacts.read`) and used by no checker yet.  `SubCheck.ofUpdate` and `ofUpdateIf` build a checker from the functions
only (they ignore the facts); `SubCheck.ofUpdateFacts` and `ofUpdateIfFacts` build one whose `check` and `why` are also given
the step's `OptFacts.SubFacts` (`F.find? false f.name` is the `OptFacts.FuncFacts` of the function `f` of the runtime section,
`true`: the constructor's); a `SubCheck` built directly has `check` and `why` handed the whole `Sub`.  The facts are the
compiler's claims: the checker proves what it uses of them.

**One checker per pass, a checker per step kind.**  `PassCheck` is a pass's name, its checker, the checker's soundness and
globals-read statements, and its diagnostic.  `PassCheck.ofSubs name scs prune` builds it from the checkers of the step kinds
(`SubCheck`: an existing checker of H objects and its soundness theorem, no new proof; a checker that holds unconditionally is lifted
by `ObjRefines.toQ`, one that needs the conditions of the frame, the calldata fits, the code is the bytes' or the code owner's
account exists, is `SubCheck.ofUpdateIf`): the pass is accepted if each of its
steps is accepted by the checker of its kind, given the object after the step (the object after a step is the object before the
next), and the functions it dropped by `Prune.checkUpdate` if `prune` (and none otherwise).  A step that lists no function is
accepted.  A step of a kind with no checker is refused, with the kind as the reason, so a pass of covered and uncovered kinds
accepts the covered steps and refuses at the first uncovered one (`why`); an unread step is refused with its reason.  The
soundness of a pass is the transitivity of its steps' (`checkSteps_sound`), the soundness of a group is `check_sound`, both under the
conditions of the frame for the runtime bytes `rc` and the creation bytes `ic` (`ObjRefinesQ rc ic`), and
nothing about a record changes when a kind gets a checker: replace its entry in the pass's `ofSubs` and in no other place.  The
passes the reader expects (`S13Read.passKinds`) are the names of the entries of `constrefPasses`, `aggregatePasses` and
`rawPasses`.

An empty step costs nothing in the kernel, as everywhere in the frame: the checker of a pass whose steps list no function
never reads the object, so the object before a pass (`before`) is never built for a group whose steps are empty.

`Slot`, the step of a pass the reader may not have made an object of, and `GlobalsReadBoth` are `Early.Head`'s (they are
defined here, with their namespace, because `Mem.lean` and `Early.lean` come before `EarlyHead.lean` and have groups).
-/

namespace Fe.Sonatina.Stage3.Place.Early.Head

open Fe.Sonatina Fe.Sonatina.H

/-- The globals the code reads, read through a step (`GlobalsRead` of both sections of `h`). -/
def GlobalsReadBoth (h : H.Object) (rc ic : ByteArray) : Prop :=
  h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic

end Fe.Sonatina.Stage3.Place.Early.Head

namespace Fe.Sonatina.Stage3.Place.Group

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

theorem subsBefore_of_empty : ∀ {ss : List Sub}, ss.all (·.changed.isEmpty) = true → ∀ h : H.Object, subsBefore ss h = h
  | [], _, _ => rfl
  | s :: ss, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [subsBefore, subsBefore_of_empty hs.2, Pre.Changed.before_of_isEmpty hs.1]

theorem Changed.before_of_isEmpty {c : Changed} (hc : c.isEmpty = true) (h : H.Object) : c.before h = h := by
  simp only [Changed.isEmpty, Bool.and_eq_true] at hc
  simp only [Changed.before, Clone.Added.before_of_isEmpty hc.2, Prune.Dropped.before_of_isEmpty hc.1.2,
    subsBefore_of_empty hc.1.1]

/-- The code reads each global of `h`'s sections at its symbol, so it does those of `subsBefore ss h`: putting functions back
    keeps the globals, struct types and symbols. -/
theorem subsBefore_globalsRead (ss : List Sub) {h : H.Object} {rc ic : ByteArray} (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (subsBefore ss h) rc ic := by
  induction ss with
  | nil => exact hr
  | cons s ss ih => exact ih

/-! ## The checkers of the steps of a pass -/

/-- The checker of one kind of step of a pass: `check h s` is given the object `h` after the step and the step `s`: the
    functions it lists, as they were before it (`s.changed`), and the compiler's facts about them (`s.facts`); its soundness,
    and the diagnostic, `none` for an accepted step, else the section and the reason.  The checkers built from an existing
    checker of H objects (`ofUpdate`) read the functions only. -/
structure SubCheck where
  kind : String
  check : H.Object → Sub → Bool
  /-- The object before the step is refined by the one after it, under the conditions of the frame (`QR rc`, `QI ic`: the
      calldata fits, the code starts with the bytes', the code owner's account exists).  A checker that needs no condition has
      `ObjRefines.toQ` of its theorem. -/
  soundIf : ∀ (rc ic : ByteArray) {h : H.Object} {s : Sub}, check h s = true → ObjRefinesQ rc ic (s.changed.before h) h
  why : H.Object → Sub → Option (String × String)

/-- The checker of the step kind `kind` from a checker `check h init runtime` of the form of `AdceNorm.checkUpdate`: the object
    after the step and the functions it lists in each section, with its soundness `sound`. -/
def SubCheck.ofUpdate (kind : String) (check : H.Object → List HFunc → List HFunc → Bool)
    (sound : ∀ {h : H.Object} {i r : List HFunc}, check h i r = true →
      ObjRefines ⟨h.init.update i, h.runtime.update r⟩ h)
    (why : H.Object → List HFunc → List HFunc → Option (String × String)) : SubCheck where
  kind := kind
  check h s := check h s.changed.init s.changed.runtime
  soundIf _ _ _ _ hc := by
    rw [Pre.Changed.before_eq]
    exact (sound hc).toQ
  why h s := why h s.changed.init s.changed.runtime

/-- The checker of a step kind whose soundness holds under the conditions of the frame only: from a checker `check h init runtime`
    of the form of `AdceNorm.checkUpdate`, its soundness under `QR rc` and `QI ic`. -/
def SubCheck.ofUpdateIf (kind : String) (check : H.Object → List HFunc → List HFunc → Bool)
    (soundIf : ∀ (rc ic : ByteArray) {h : H.Object} {i r : List HFunc}, check h i r = true →
      ObjRefinesQ rc ic ⟨h.init.update i, h.runtime.update r⟩ h)
    (why : H.Object → List HFunc → List HFunc → Option (String × String)) : SubCheck where
  kind := kind
  check h s := check h s.changed.init s.changed.runtime
  soundIf rc ic _ _ hc := by
    rw [Pre.Changed.before_eq]
    exact soundIf rc ic hc
  why h s := why h s.changed.init s.changed.runtime

/-- The checker of a step kind that reads the compiler's facts about the step (`licm`, `loop_strength_reduce`, `load_store`,
    `range_branch_simplify`, `known_bits_simplify`): as `ofUpdate`, but `check h i r F` is also given the facts `F` of the step's
    function steps (`OptFacts.SubFacts`), and so are its soundness (the facts are the compiler's claims: the checker proves what it
    uses of them) and its diagnostic. -/
def SubCheck.ofUpdateFacts (kind : String) (check : H.Object → List HFunc → List HFunc → OptFacts.SubFacts → Bool)
    (sound : ∀ {h : H.Object} {i r : List HFunc} {F : OptFacts.SubFacts}, check h i r F = true →
      ObjRefines ⟨h.init.update i, h.runtime.update r⟩ h)
    (why : H.Object → List HFunc → List HFunc → OptFacts.SubFacts → Option (String × String)) : SubCheck where
  kind := kind
  check h s := check h s.changed.init s.changed.runtime s.facts
  soundIf _ _ _ _ hc := by
    rw [Pre.Changed.before_eq]
    exact (sound hc).toQ
  why h s := why h s.changed.init s.changed.runtime s.facts

/-- As `ofUpdateFacts`, for a checker whose soundness holds under the conditions of the frame only (`ofUpdateIf`). -/
def SubCheck.ofUpdateIfFacts (kind : String) (check : H.Object → List HFunc → List HFunc → OptFacts.SubFacts → Bool)
    (soundIf : ∀ (rc ic : ByteArray) {h : H.Object} {i r : List HFunc} {F : OptFacts.SubFacts}, check h i r F = true →
      ObjRefinesQ rc ic ⟨h.init.update i, h.runtime.update r⟩ h)
    (why : H.Object → List HFunc → List HFunc → OptFacts.SubFacts → Option (String × String)) : SubCheck where
  kind := kind
  check h s := check h s.changed.init s.changed.runtime s.facts
  soundIf rc ic _ _ hc := by
    rw [Pre.Changed.before_eq]
    exact soundIf rc ic hc
  why h s := why h s.changed.init s.changed.runtime s.facts

/-- A step is accepted when it lists no function, or the checker for its kind accepts it (a kind with no checker is
    refused), given the object after the step. -/
def stepOk (scs : List SubCheck) (s : Sub) (h : H.Object) : Bool :=
  s.changed.isEmpty ||
    match scs.find? (·.kind == s.kind) with
    | some sc => sc.check h s
    | none => false

/-- Every step is accepted, `h` being the object after the last: the object after a step is the object before the next. -/
def checkSteps (scs : List SubCheck) : List Sub → H.Object → Bool
  | [], _ => true
  | s :: ss, h => stepOk scs s (subsBefore ss h) && checkSteps scs ss h

theorem checkSteps_sound (rc ic : ByteArray) (scs : List SubCheck) : ∀ {ss : List Sub} {h : H.Object},
    checkSteps scs ss h = true → ObjRefinesQ rc ic (subsBefore ss h) h
  | [], h, _ => ObjRefinesQ.refl rc ic h
  | s :: ss, h, hc => by
    simp only [checkSteps, Bool.and_eq_true] at hc
    cases hs : s.changed.isEmpty with
    | true =>
      show ObjRefinesQ rc ic (s.changed.before (subsBefore ss h)) h
      rw [Pre.Changed.before_of_isEmpty hs]
      exact checkSteps_sound rc ic scs hc.2
    | false =>
      cases hf : scs.find? (·.kind == s.kind) with
      | none => simp [stepOk, hs, hf] at hc
      | some sc =>
        simp only [stepOk, hs, hf, Bool.false_or] at hc
        exact (sc.soundIf rc ic hc.1).trans (checkSteps_sound rc ic scs hc.2)

/-- The function the step lists first, with its section (the diagnostic of a kind with no checker). -/
def Sub.first (s : Sub) : String × String :=
  match s.changed.init.head?, s.changed.runtime.head? with
  | some f, _ => ("init", f.name)
  | none, some f => ("runtime", f.name)
  | none, none => ("", "")

/-- Why the steps are refused: the first step, in order, that is refused: its kind, the section and the reason. -/
def whySteps (scs : List SubCheck) : List Sub → H.Object → Option (String × String × String)
  | [], _ => none
  | s :: ss, h =>
    (if s.changed.isEmpty then none else
      match scs.find? (·.kind == s.kind) with
      | some sc => (sc.why (subsBefore ss h) s).map fun (sec, r) => (s.kind, sec, r)
      | none => some (s.kind, s.first.1, s!"{s.first.2}: no checker for the step kind {s.kind}")) <|>
      whySteps scs ss h

/-! ## A step checked one function at a time

A step whose functions need different checkers is accepted by `SubCheck.orElse a b` when each function, as a step of its own, is
accepted by `a` or by `b`.  The step is split into one step per function (`Sub.perFunction`, the constructor section's functions
first), and the steps are taken in the order the frame takes the steps of a pass: the object after a step is the object before the
next (`subsBefore`; `stepsAfter` builds each of them once).  The soundness is the transitivity of the single-function steps',
whatever relation each of the two checkers concludes at. -/

/-- The step as one step per function, the constructor section's functions first and then the runtime's.  Each has the step's kind and
    all its facts (a checker finds the facts of a function by its name) and lists its one function. -/
def Sub.perFunction (s : Sub) : List Sub :=
  s.changed.init.map (fun f => { s with changed := ⟨[f], []⟩ }) ++
    s.changed.runtime.map fun f => { s with changed := ⟨[], [f]⟩ }

/-- The steps, each with the object after it, and the object before the first: `h` is the object after the last step, and the object
    after a step is the object before the next (`subsBefore`).  Each object is built once. -/
def stepsAfter : List Sub → H.Object → H.Object × List (Sub × H.Object)
  | [], h => (h, [])
  | s :: ss, h =>
    let r := stepsAfter ss h
    (s.changed.before r.1, (s, r.1) :: r.2)

theorem stepsAfter_fst : ∀ (ss : List Sub) (h : H.Object), (stepsAfter ss h).1 = subsBefore ss h
  | [], _ => rfl
  | s :: ss, h => by simp only [stepsAfter, subsBefore, stepsAfter_fst ss h]

/-- The steps are refined as a whole when `ok` accepts each of them, given the object after it, and an accepted step is refined. -/
theorem stepsAfter_sound (rc ic : ByteArray) (ok : Sub → H.Object → Bool)
    (hok : ∀ {u : Sub} {h : H.Object}, ok u h = true → ObjRefinesQ rc ic (u.changed.before h) h) :
    ∀ (ss : List Sub) (h : H.Object), (stepsAfter ss h).2.all (fun p => ok p.1 p.2) = true →
      ObjRefinesQ rc ic (subsBefore ss h) h
  | [], h, _ => ObjRefinesQ.refl rc ic h
  | s :: ss, h, hc => by
    simp only [stepsAfter, List.all_cons, Bool.and_eq_true, stepsAfter_fst] at hc
    exact (hok hc.1).trans (stepsAfter_sound rc ic ok hok ss h hc.2)

theorem subsBefore_append (xs ys : List Sub) (h : H.Object) :
    subsBefore (xs ++ ys) h = subsBefore xs (subsBefore ys h) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.cons_append, subsBefore, ih]

/-- Replacing the functions `f :: fs` is replacing `fs`, then `f`. -/
theorem _root_.Fe.Sonatina.H.HModule.update_cons (M : HModule) (f : HFunc) (fs : List HFunc) :
    M.update (f :: fs) = (M.update fs).update [f] := by
  unfold HModule.update
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply]
  have hname : ((fs.find? (·.name == g.name)).getD g).name = g.name := by
    cases hf : fs.find? (·.name == g.name) with
    | none => rfl
    | some r => simpa using List.find?_some hf
  simp only [hname, List.find?_cons, List.find?_nil]
  cases f.name == g.name <;> simp

theorem _root_.Fe.Sonatina.H.HSection.update_cons (S : HSection) (f : HFunc) (fs : List HFunc) :
    S.update (f :: fs) = (S.update fs).update [f] := by
  unfold HSection.update
  rw [HModule.update_cons]

/-- The functions of the constructor section, one step each, put back one after the other. -/
theorem subsBefore_inits (s : Sub) :
    ∀ (fs : List HFunc) (h : H.Object),
      subsBefore (fs.map fun f => { s with changed := ⟨[f], []⟩ }) h = ⟨h.init.update fs, h.runtime⟩
  | [], h => by simp [subsBefore]
  | f :: fs, h => by
    simp only [List.map_cons, subsBefore, subsBefore_inits s fs h, Pre.Changed.before_eq, HSection.update_nil]
    rw [HSection.update_cons h.init f fs]

/-- The same for the runtime. -/
theorem subsBefore_runtimes (s : Sub) :
    ∀ (fs : List HFunc) (h : H.Object),
      subsBefore (fs.map fun f => { s with changed := ⟨[], [f]⟩ }) h = ⟨h.init, h.runtime.update fs⟩
  | [], h => by simp [subsBefore]
  | f :: fs, h => by
    simp only [List.map_cons, subsBefore, subsBefore_runtimes s fs h, Pre.Changed.before_eq, HSection.update_nil]
    rw [HSection.update_cons h.runtime f fs]

/-- The steps of the functions, one after the other, are the step. -/
theorem subsBefore_perFunction (s : Sub) (h : H.Object) : subsBefore s.perFunction h = s.changed.before h := by
  simp only [Sub.perFunction, subsBefore_append, subsBefore_runtimes, subsBefore_inits, Pre.Changed.before_eq]

/-- The step kind `kind` is accepted when, for each function it lists, as a step of its own (`Sub.perFunction`) given the object after
    it, either of two checkers accepts it.  No diagnostic then; else the first function both refuse, with the reason of each. -/
def SubCheck.orElse (kind : String) (a b : SubCheck) : SubCheck where
  kind := kind
  check h s := (stepsAfter s.perFunction h).2.all fun p => a.check p.2 p.1 || b.check p.2 p.1
  soundIf rc ic {h s} hc := by
    rw [← subsBefore_perFunction]
    refine stepsAfter_sound rc ic (fun u h' => a.check h' u || b.check h' u) (fun {u h'} hu => ?_) s.perFunction h hc
    rcases Bool.or_eq_true_iff.1 hu with hu | hu
    · exact a.soundIf rc ic hu
    · exact b.soundIf rc ic hu
  why h s := (stepsAfter s.perFunction h).2.findSome? fun p =>
    if a.check p.2 p.1 || b.check p.2 p.1 then none else
      match a.why p.2 p.1, b.why p.2 p.1 with
      | some (sec, ra), some (_, rb) => some (sec, s!"{ra} (the other checker: {rb})")
      | some w, none => some w
      | none, some w => some w
      | none, none => some (p.1.first.1, s!"{p.1.first.2}: refused")

/-- The dropped functions of a pass: accepted by `Prune.checkUpdate` for a pass that prunes, and none otherwise. -/
def dropOk (prune : Bool) (h : H.Object) (d : Prune.Dropped) : Bool :=
  if prune then Prune.checkUpdate h d else d.isEmpty

theorem dropOk_sound (rc ic : ByteArray) {prune : Bool} {h : H.Object} {d : Prune.Dropped}
    (hd : dropOk prune h d = true) : ObjRefinesQ rc ic (d.before h) h := by
  cases prune with
  | true => exact (Prune.checkUpdate_sound hd).toQ
  | false =>
    rw [Prune.Dropped.before_of_isEmpty hd]
    exact ObjRefinesQ.refl rc ic h

/-- The step of a pass is accepted: it added no function (no checker of added functions here), its dropped functions
    (`dropOk`) and each of its steps by the checker of its kind. -/
def subsCheck (scs : List SubCheck) (prune : Bool) (h : H.Object) : Step → Bool
  | .step c => c.added.isEmpty && dropOk prune h c.dropped && checkSteps scs c.steps (c.dropped.before h)
  | .unread _ => false

theorem subsCheck_sound (rc ic : ByteArray) {scs : List SubCheck} {prune : Bool} {h : H.Object} {c : Step}
    (hc : subsCheck scs prune h c = true) : ObjRefinesQ rc ic (c.apply Changed.before h) h := by
  cases c with
  | unread _ => simp [subsCheck] at hc
  | step c =>
    simp only [subsCheck, Bool.and_eq_true] at hc
    show ObjRefinesQ rc ic (c.added.before (subsBefore c.steps (c.dropped.before h))) h
    rw [Clone.Added.before_of_isEmpty hc.1.1]
    exact (checkSteps_sound rc ic scs hc.2).trans (dropOk_sound rc ic hc.1.2)

theorem subsCheck_globalsRead {h : H.Object} {c : Step} {rc ic : ByteArray}
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Changed.before h) rc ic := by
  cases c with
  | unread _ => exact hr
  | step c => exact subsBefore_globalsRead c.steps hr

/-- Why `subsCheck` refuses a step of the pass `name`: the pass, the section and the reason (`<step kind>: <function>: ...`). -/
def subsWhy (name : String) (scs : List SubCheck) (prune : Bool) (h : H.Object) : Step → Option (String × String × String)
  | .unread r => some (name, "", r)
  | .step c =>
    ((c.added.init.head?.map fun f => (name, "init", s!"added: {f.name}: no checker for added functions yet")) <|>
      (c.added.runtime.head?.map fun f => (name, "runtime", s!"added: {f.name}: no checker for added functions yet")) <|>
      (if prune then (Prune.whyUpdate h c.dropped).map fun (sec, r) => (name, sec, s!"dropped: {r}")
      else (c.dropped.init.head?.map fun f => (name, "init", s!"dropped: {f.name}: the pass drops no function")) <|>
        (c.dropped.runtime.head?.map fun f => (name, "runtime", s!"dropped: {f.name}: the pass drops no function"))) <|>
      (whySteps scs c.steps (c.dropped.before h)).map fun (k, sec, r) => (name, sec, s!"{k}: {r}"))

/-- The checker of one pass of a group, with what the frame needs of it: the pass's `name`; `check h c`, given the
    object `h` after the pass and the pass's step; its soundness (the object before the pass refines the object after
    it) and globals-read statements; and the diagnostic, `none` for an accepted step, else the pass, the section and
    the reason. -/
structure PassCheck where
  name : String
  check : H.Object → Step → Bool
  soundIf : ∀ (rc ic : ByteArray) {h : H.Object} {c : Step}, check h c = true →
    ObjRefinesQ rc ic (c.apply Changed.before h) h
  globalsRead : ∀ {h : H.Object} {c : Step} {rc ic : ByteArray}, check h c = true →
    GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Changed.before h) rc ic
  why : H.Object → Step → Option (String × String × String)

/-- The checker of a pass from the checkers of its step kinds `scs`: a step of a kind that has none is refused, with the kind
    as the reason; `prune` says that the pass may drop functions (`Prune.checkUpdate`).  Soundness is the transitivity of the
    steps' (`checkSteps_sound`). -/
def PassCheck.ofSubs (name : String) (scs : List SubCheck) (prune : Bool := false) : PassCheck where
  name := name
  check h c := subsCheck scs prune h c
  soundIf rc ic _ _ hc := subsCheck_sound rc ic hc
  globalsRead _ hr := subsCheck_globalsRead hr
  why h c := subsWhy name scs prune h c

/-- The checker of a pass that has none yet: a step that lists a function is refused, with its kind as the reason.  The
    object is not read when the pass lists nothing. -/
def PassCheck.empty (name : String) : PassCheck := PassCheck.ofSubs name []

/-- Each pass of a group is accepted by its checker (the `i`th of `pcs` for the `i`th step), given the object after the
    pass.  A record with another number of steps than the group has passes is refused. -/
def check : List PassCheck → List Step → H.Object → Bool
  | pc :: pcs, c :: cs, h => pc.check (before cs h) c && check pcs cs h
  | [], [], _ => true
  | _, _, _ => false

/-- An accepted group is a step: the object before its first pass refines the object after its last. -/
theorem check_sound (rc ic : ByteArray) : ∀ {pcs : List PassCheck} {cs : List Step} {h : H.Object},
    check pcs cs h = true → ObjRefinesQ rc ic (before cs h) h
  | pc :: pcs, c :: cs, h, hc => by
    simp only [check, Bool.and_eq_true] at hc
    exact (pc.soundIf rc ic hc.1).trans (check_sound rc ic hc.2)
  | [], [], h, _ => ObjRefinesQ.refl rc ic h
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
    | step c => exact subsBefore_globalsRead c.steps ih
    | unread _ => exact ih

/-- A record of the group `pcs` in which no pass changed or dropped a function (a step for each pass). -/
def empty (pcs : List PassCheck) : List Step := pcs.map fun _ => .step ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩

/-! ## Why a group is refused (a diagnostic) -/

/-- Why each pass of a group is refused, in the order the compiler runs them, given the object `h` after the last: for a
    refused pass its name, the section and the reason (`<step kind>: <function>: ...`), `none` for an accepted one.  A record
    with another number of steps than the group has passes has one entry, saying so. -/
def verdicts : List PassCheck → List Step → H.Object → List (Option (String × String × String))
  | pc :: pcs, c :: cs, h => pc.why (before cs h) c :: verdicts pcs cs h
  | [], [], _ => []
  | pcs, cs, _ => [some ("", "", s!"the record has {cs.length} steps, the group {pcs.length} passes")]

/-- Why `check pcs cs h` fails: the first pass refused. -/
def why (pcs : List PassCheck) (cs : List Step) (h : H.Object) : Option (String × String × String) :=
  (verdicts pcs cs h).findSome? id

/-! ## The checkers of the step kinds

Each is an existing checker of H objects with its soundness theorem, no new proof: the dead code elimination (`AdceNorm`:
dead statements, phis and `alloca`s, collapsed branches, empty blocks), the removal of empty blocks (`Tunnel`) and the
merging of blocks and removal of forwarding blocks (`Merge`). -/

/-- The first function of `pre` that `S'` does not have, or whose pair a pair checker refuses (`whyFunc structs globals f f'`), with the
    function's name and the reason. -/
def whyPairs (whyFunc : List (String × List Ty) → List HGlobal → HFunc → HFunc → Option String) (S' : HSection)
    (pre : List HFunc) :
    Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' =>
      if decide (f' = f) then none else (whyFunc S'.module.structs S'.module.globals f f').map fun d => s!"{f.name}: {d}"

/-- The section and the reason `whyPairs` gives for the first section refused. -/
def whyBoth (whyFunc : List (String × List Ty) → List HGlobal → HFunc → HFunc → Option String) (h : H.Object)
    (init runtime : List HFunc) :
    Option (String × String) :=
  ((whyPairs whyFunc h.init init).map ("init", ·)) <|> ((whyPairs whyFunc h.runtime runtime).map ("runtime", ·))

/-- A step kind checked by `AdceNorm.checkUpdate`. -/
def adceAs (kind : String) : SubCheck :=
  .ofUpdate kind AdceNorm.checkUpdate AdceNorm.checkUpdate_sound (whyBoth AdceNorm.whyFunc)

/-- A step kind checked by `KbAlias.checkUpdate`, which uses the bound on the calldata (`CalldataFits`), and in the constructor the
    bound on the code (`CodeFits`), so its soundness is under the conditions of the frame.  The compiler's claims of a function (`ranges`: the intervals at the entry of its blocks) seed the
    check's own claims, which it verifies (`RangeRecord.recordsOf`). -/
def kbAliasAs (kind : String) : SubCheck :=
  .ofUpdateIfFacts kind
    (fun h i r F => KbAlias.checkUpdate h (RangeRecord.recordsOf F.init) (RangeRecord.recordsOf F.runtime) i r)
    (fun rc ic {_ _ _ _} hc => KbAlias.checkUpdate_soundIf rc ic hc)
    (fun h i r F =>
      let why (codeFits : Bool) (recs : List (String × Cfg.RangeH.Hint)) (structs : List (String × List Ty))
          (globals : List HGlobal) (f f' : HFunc) := KbAlias.whyFunc codeFits structs globals ((recs.lookup f.name).getD []) f f'
      ((whyPairs (why true (RangeRecord.recordsOf F.init)) h.init i).map ("init", ·)) <|>
        ((whyPairs (why false (RangeRecord.recordsOf F.runtime)) h.runtime r).map ("runtime", ·)))

/-- A step kind checked by `AggSplit.checkUpdate` (`aggregate_combine`: an `extract_value` of an `agg.make` is the field; an aggregate
    phi of makes is split into a phi per field; a make of the fields of an aggregate is the aggregate; an extract of a constant load is
    a load of a projection). -/
def aggAliasAs (kind : String) : SubCheck :=
  .ofUpdate kind AggSplit.checkUpdate AggSplit.checkUpdate_sound (whyBoth AggSplit.whyBoth)

/-- A step kind checked by `BranchPrune.checkUpdate`. -/
def branchPruneAs (kind : String) : SubCheck :=
  .ofUpdate kind BranchPrune.checkUpdate BranchPrune.checkUpdate_sound (whyBoth BranchPrune.whyFunc)

/-- A step kind checked by `BranchPrune.checkUpdateR` (`range_branch_simplify`: the branches the range claims decide), which uses the
    bound on the calldata, so its soundness is under the conditions of the frame.  The compiler's claims of a function (`ranges`: the
    intervals at the entry of its blocks, which a loop header's claim needs) seed the check's own claims, which it verifies
    (`RangeRecord.recordsOf`: one table per section). -/
def rangePruneAs (kind : String) : SubCheck :=
  .ofUpdateIfFacts kind
    (fun h i r F => BranchPrune.checkUpdateR h (RangeRecord.recordsOf F.init) (RangeRecord.recordsOf F.runtime) i r)
    (fun rc ic {_ _ _ _} hc => BranchPrune.checkUpdateR_soundIf rc ic hc)
    (fun h i r F =>
      let why (recs : List (String × Cfg.RangeH.Hint)) (structs : List (String × List Ty)) (globals : List HGlobal)
          (f f' : HFunc) := BranchPrune.whyFuncR structs globals ((recs.lookup f.name).getD []) f f'
      ((whyPairs (why (RangeRecord.recordsOf F.init)) h.init i).map ("init", ·)) <|>
        ((whyPairs (why (RangeRecord.recordsOf F.runtime)) h.runtime r).map ("runtime", ·)))

/-- A step kind checked by `BrCanon.checkUpdate`. -/
def brCanonAs (kind : String) : SubCheck :=
  .ofUpdate kind BrCanon.checkUpdate BrCanon.checkUpdate_sound BrCanon.whyUpdate

/-- A step kind checked by `SigOpt.checkUpdate` (`uniform_const_arg`, `dead_arg_elim`, `dead_ret_elim`, `forwarded_ret_elim`: the signatures of
    functions and the calls of them change together). -/
def sigOptAs (kind : String) : SubCheck :=
  .ofUpdate kind SigOpt.checkUpdate SigOpt.checkUpdate_sound SigOpt.whyUpdate

/-- A step kind checked by `GepFold.checkUpdate` (`sccp_fold`: a `gep` with zero indices becomes a `bitcast` of its base). -/
def gepFoldAs (kind : String) : SubCheck :=
  .ofUpdate kind GepFold.checkUpdate GepFold.checkUpdate_sound (whyBoth fun structs _ => GepFold.whyFunc structs)

/-- A step kind checked by `SccpAlias.checkUpdate` (`sccp_fold`: the statements that fold replaced by their constants, the dead ones removed, the
    zero-index `gep`s made `bitcast`s), or by `GepFold` alone, each function by one of them. -/
def sccpFoldAs (kind : String) : SubCheck :=
  .orElse kind (gepFoldAs kind)
    (.ofUpdate kind SccpAlias.checkUpdate SccpAlias.checkUpdate_sound (whyBoth SccpAlias.whyFunc))

/-- A step kind checked by `LicmP.checkUpdate` (`licm`: pure statements moved to the end of a preheader, an existing one or one the pass
    creates (a block with a phi per header phi that has outside entries, inserted in front of the loop header); the sections' declared
    symbols justify the removal of a hoisted `sym_addr`). -/
def licmAs (kind : String) : SubCheck :=
  .ofUpdate kind LicmP.checkUpdate LicmP.checkUpdate_sound LicmP.whyUpdate

/-- A step kind checked by `LsrP.checkUpdate` (`loop_strength_reduce`: the address of a loop's access is a new phi of the header that
    adds the stride in the latch, with the preheaders the pass creates split off first; the compiler's record of the recurrences
    (`strength`) seeds the check, which proves each).  An old address read through two different offsets is refused. -/
def lsrAs (kind : String) : SubCheck :=
  .ofUpdateFacts kind (fun h i r F => LsrP.checkUpdate h F i r) (fun {_ _ _ _} hc => LsrP.checkUpdate_sound hc)
    (fun h i r F => LsrP.whyUpdate h F i r)

/-- A step kind checked by `LoadStore.checkUpdate` (`load_store`: a load of a place an `mstore` or an `mload` wrote or read, with no
    write that may alias or call between, replaced by the value; a storage load replaced by the value an earlier store or load of
    its kind and slot gave; the `memzero`s and storage stores a later write overwrites, the stores into an `alloca` or
    `evm_malloc` nothing reads, and the allocations nothing names, removed).  A stored value forwarded to a load needs the code
    owner's account, so its soundness is under the conditions of the frame.  The compiler's record of the step is not read: the
    check derives the loads and stores from the pair. -/
def loadStoreAs (kind : String) : SubCheck :=
  .ofUpdateIf kind LoadStore.checkUpdate LoadStore.checkUpdate_sound (whyBoth LoadStore.whyFunc)

/-- A step kind checked by `Gvn.checkUpdate` (`gvn_rewrite`: `gep`s and `sym_addr`s merged into an earlier identical statement, the
    uses renamed; the other classes of the pass are refused, as is a phi it inserts). -/
def gvnAs (kind : String) : SubCheck :=
  .ofUpdate kind Gvn.checkUpdate Gvn.checkUpdate_sound Gvn.whyUpdate

/-- A step kind checked by `GvnPrune.checkUpdate` (`gvn_prune`: a branch whose condition has the instruction of an `i1` a dominating `br`
    edge pins, or compares a value with itself, made the jump it takes), or else by the range claims (`rangePruneAs`), each function
    by one of them. -/
def gvnPruneAs (kind : String) : SubCheck :=
  .orElse kind (.ofUpdate kind GvnPrune.checkUpdate GvnPrune.checkUpdate_sound GvnPrune.whyUpdate) (rangePruneAs kind)

/-- A step kind checked by `ScalarCanon.checkUpdate` (`scalar_canonicalize`: `and (shr k x) 255` is `evm_byte`, `sar k (shl k x)` is
    `evm_signextend`, `mul x 2^j` is `shl j x`, two shifts are one, `shr 248 x` is `evm_byte 0 x`, `eq x 0` is `is_zero x`). -/
def scalarAs (kind : String) : SubCheck :=
  .ofUpdate kind ScalarCanon.checkUpdate ScalarCanon.checkUpdate_sound (whyBoth ScalarCanon.whyFunc)

/-- A step kind checked by `Tunnel.checkUpdate`. -/
def tunnelAs (kind : String) : SubCheck :=
  .ofUpdate kind Tunnel.checkUpdate Tunnel.checkUpdate_sound Tunnel.whyUpdate

/-- A step kind checked by `Merge.checkUpdate`. -/
def mergeAs (kind : String) : SubCheck :=
  .ofUpdate kind Merge.checkUpdate Merge.checkUpdate_sound Merge.whyUpdate

/-- A step kind checked by `TrivPhi.checkUpdate`. -/
def trivPhiAs (kind : String) : SubCheck :=
  .ofUpdate kind TrivPhi.checkUpdate TrivPhi.checkUpdate_sound (whyBoth TrivPhi.whyFunc)

/-- The block cleanup: the merging and removal of blocks (`Merge`), or the trivial phis it substitutes (`TrivPhi`), each function
    by one of them. -/
def cleanupAs (kind : String) : SubCheck := .orElse kind (mergeAs kind) (trivPhiAs kind)

/-- A step kind checked by `ReuseWord.checkUpdate` (`reuse_terminal_word_buffers`: a stored word returned or reverted becomes a
    word terminal). -/
def reuseAs (kind : String) : SubCheck :=
  .ofUpdate kind ReuseWord.checkUpdate ReuseWord.checkUpdate_sound ReuseWord.whyUpdate

/-! ## The groups and their checkers

One entry per pass, in the order of the places: the plug-in point.  A pass is its name, the checkers of the kinds of its
steps (`PassCheck.ofSubs`; `PassCheck.empty` when it has none) and, for `prune_funcs`, `prune := true`.  The kinds each
existing checker covers are those the census of `scripts/GroupCensus.lean` found it accepts (`s3/groups1/HANDOFF.md`):

| step kind | checker | passes |
|---|---|---|
| `adce` | `AdceNorm` | the `sccp` passes |
| `aggregate_scalarize` | `AdceNorm`, or `AggSplit` (an aggregate phi replaced by its field phis, no make left) | `aggregate_scalarize` |
| `aggregate_combine` | `AggAlias` (an `extract_value` of an `agg.make`, or of a field that is one, is the field operand), `AggSplit` (an aggregate phi of makes split into field phis), `AggComb` (a make of the fields of an aggregate is the aggregate; an extract of a constant load is a load of a projection) | `aggregate_combine` |
| `scalar_canonicalize` | `ScalarCanon` (`and (shr k x) 255`, `sar k (shl k x)`, `mul x 2^j`, shift pairs, `shr 248`, `eq x 0` rewritten in place) | the `scalar_canonicalize` passes |
| `known_bits_simplify` | `KbAlias` (the identities `or x 0`, `xor x 0`) | the two `known_bits_simplify` |
| `sccp_fold` | `GepFold` (a `gep` with zero indices to a `bitcast`; no other fold) | the `sccp` passes |
| `gvn_prune` | `GvnPrune` (a `br` whose condition has the instruction of an `i1` pinned by a dominating `br` edge, or compares a value with itself once a cancellation is read, made the `jump` it takes), or the range claims | the `gvn` pass |
| `sccp_prune` | `BranchPrune` (a `br` whose condition is a constant, a value against itself or an immediate made the `jump` it takes, the blocks that leaves unreachable removed, the phi entries of the predecessors that are gone dropped; a phi folded to its operand is not yet covered) | the `sccp` passes |
| `constref_specialize` (with the clones it adds) | `ConstRef` (the clone is its original with a `const.ref` read where the parameter was, the callers pass that reference and call the clone, no other function calls a clone) | `constref_specialize` |
| `branch_canonicalize` | `BrCanon` (`ne` to `eq`, `ne x 0` to `is_zero x`, `eq x 1.i1` to `x`) | every `branch_canonicalize` |
| `dead_arg_elim`, `uniform_const_arg`, `dead_ret_elim`, `forwarded_ret_elim` | `SigOpt` (a parameter or result lane dropped, an immediate put in the body, a forwarded result replaced by the argument, with the calls) | every pass of these names |
| `cfg_cleanup` | `Merge`, or `TrivPhi` (trivial phis) | every `cfg_cleanup` pass, and the step of `sccp` and `licm` |
| `mem_adce`, `mem_cfg_cleanup` | `AdceNorm`, `Merge` | `dead_alloca_trees` |
| `load_store` | `LoadStore` (a load forwarded from an `mstore` or an `mload`, a storage load from an `sstore` or `sload`, overwritten `memzero`s and storage stores, the stores into an `alloca` or `evm_malloc` nothing reads and the dead allocations removed) | the `load_store` passes of places 34, 51 and 58 |
| `load_store` | `AdceNorm` | the last `load_store` of the raw cleanup (place 65): the dead `evm_malloc`s it removes |
| the functions `prune_funcs` drops | `Prune` | the two `prune_funcs` |
| `reuse_terminal_word_buffers` | `ReuseWord` | `reuse_terminal_word_buffers` (a word returned through a 32-byte buffer becomes `evm_return_word`) |

A kind with two checkers (`cfg_cleanup`, `sccp_fold`, `gvn_prune` and `aggregate_scalarize`: `SubCheck.orElse`) takes each function from either: a step
is accepted when each function it lists is accepted by one of them.  A step of another kind is refused with its kind as the reason (`<kind>: <function>: no checker for the step kind <kind>`),
and a pass with steps of covered and uncovered kinds accepts the covered ones and refuses at the first uncovered one. -/

/-- `sccp`: the dead code its propagation leaves (`adce`, `AdceNorm`), the empty blocks and trivial phis (`cfg_cleanup`, `Merge`, `TrivPhi`) and the
    `gep`s with zero indices it turns into `bitcast`s (`sccp_fold`, `GepFold`: a step with any other fold is refused) and the branches it decides
    (`sccp_prune`, `BranchPrune`). -/
def sccpPass : PassCheck :=
  .ofSubs "sccp" [adceAs "adce", cleanupAs "cfg_cleanup", sccpFoldAs "sccp_fold", branchPruneAs "sccp_prune"]

/-- `branch_canonicalize`: the condition of a `br` rewritten (`BrCanon`). -/
def brCanonPass : PassCheck := .ofSubs "branch_canonicalize" [brCanonAs "branch_canonicalize"]

/-- A pass that changes signatures (`dead_arg_elim`, `uniform_const_arg`, `dead_ret_elim`, `forwarded_ret_elim`; `SigOpt`). -/
def sigOptPass (name : String) : PassCheck := .ofSubs name [sigOptAs name]

/-- `cfg_cleanup`: the removal and merging of blocks (`Merge`). -/
def cfgCleanupPass : PassCheck := .ofSubs "cfg_cleanup" [cleanupAs "cfg_cleanup"]

/-- `prune_funcs`: it drops the functions nothing reaches (`Prune`), and lists none. -/
def prunePass : PassCheck := .ofSubs "prune_funcs" [] (prune := true)

/-- The callers `constref_specialize` lists: the functions of its one step. -/
def constrefCallers (c : Changed) : Pre.Changed :=
  match c.steps with
  | [s] => s.changed
  | _ => ⟨[], []⟩

/-- The object before a pass with at most one step is the object with that step's functions put back. -/
theorem subsBefore_callers {c : Changed} (hl : c.steps.length ≤ 1) (h : H.Object) :
    subsBefore c.steps h = ⟨h.init.update (constrefCallers c).init, h.runtime.update (constrefCallers c).runtime⟩ := by
  rcases hs : c.steps with _ | ⟨s, _ | ⟨s', rest⟩⟩
  · simp [subsBefore, constrefCallers, hs]
  · simp only [subsBefore, constrefCallers, hs]
    exact Pre.Changed.before_eq s.changed h
  · simp [hs] at hl

/-- `constref_specialize`: it clones functions for the callers that pass a static `const.ref` and rewrites those calls
    (`ConstRef`: the clones are the specialisations of their originals, the callers their rewrites, and no other function calls a
    clone); the step lists the callers, as they were, and the clones are `added`. -/
def constrefSpecializePass : PassCheck where
  name := "constref_specialize"
  check h
    | .step c => c.isEmpty || (c.dropped.isEmpty && decide (c.steps.length ≤ 1) &&
        c.steps.all (·.kind == "constref_specialize") &&
        ConstRef.checkUpdate h c.added (constrefCallers c).init (constrefCallers c).runtime)
    | .unread _ => false
  soundIf rc ic {h c} hc := by
    cases c with
    | unread _ => simp at hc
    | step c =>
      rcases Bool.or_eq_true_iff.1 hc with he | hc
      · show ObjRefinesQ rc ic (Changed.before c h) h
        rw [Changed.before_of_isEmpty he]
        exact ObjRefinesQ.refl rc ic h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hd, hl⟩, -⟩, hcheck⟩ := hc
        show ObjRefinesQ rc ic (Changed.before c h) h
        simp only [Changed.before, Prune.Dropped.before_of_isEmpty hd, subsBefore_callers hl]
        exact (ConstRef.checkUpdate_sound hcheck).toQ
  globalsRead {h c rc ic} _ hr := by
    cases c with
    | unread _ => exact hr
    | step c => exact subsBefore_globalsRead c.steps hr
  why h
    | .unread r => some ("constref_specialize", "", r)
    | .step c =>
      if c.isEmpty then none else
      (c.dropped.init.head?.map fun f => ("constref_specialize", "init", s!"dropped: {f.name}: the pass drops no function")) <|>
        (c.dropped.runtime.head?.map fun f => ("constref_specialize", "runtime", s!"dropped: {f.name}: the pass drops no function")) <|>
        (if c.steps.length ≤ 1 then none else some ("constref_specialize", "", "more than one step")) <|>
        (c.steps.findSome? fun s => if s.kind == "constref_specialize" then none
          else some ("constref_specialize", s.first.1, s!"{s.kind}: {s.first.2}: no checker for the step kind {s.kind}")) <|>
        (ConstRef.whyUpdate h c.added (constrefCallers c).init (constrefCallers c).runtime).map
          fun (sec, r) => ("constref_specialize", sec, r)

/-- The passes of the constref group, places 0 to 5: the specialization, and the passes that clean up after it (they run
    only if it cloned a function). -/
def constrefPasses : List PassCheck :=
  [constrefSpecializePass,
    sigOptPass "dead_arg_elim",
    prunePass,
    sccpPass,
    cfgCleanupPass,
    prunePass]

/-- The passes of the aggregate cleanup, places 19 to 39. -/
def aggregatePasses : List PassCheck :=
  [cfgCleanupPass,
    .ofSubs "aggregate_combine" [aggAliasAs "aggregate_combine"],
    .ofSubs "aggregate_scalarize" [.orElse "aggregate_scalarize" (aggAliasAs "aggregate_scalarize") (adceAs "aggregate_scalarize")],
    cfgCleanupPass,
    .ofSubs "scalar_canonicalize" [scalarAs "scalar_canonicalize"],
    .ofSubs "known_bits_simplify" [kbAliasAs "known_bits_simplify"],
    sccpPass,
    cfgCleanupPass,
    .ofSubs "uniform_const_arg" [sigOptAs "uniform_const_arg", sigOptAs "const_call_args"],
    sigOptPass "dead_arg_elim",
    sigOptPass "forwarded_ret_elim",
    sigOptPass "dead_ret_elim",
    sigOptPass "dead_arg_elim",
    cfgCleanupPass,
    brCanonPass,
    .ofSubs "load_store" [loadStoreAs "load_store"],
    .ofSubs "scalar_canonicalize" [scalarAs "scalar_canonicalize"],
    .ofSubs "known_bits_simplify" [kbAliasAs "known_bits_simplify"],
    sccpPass,
    brCanonPass,
    cfgCleanupPass]

/-- The passes of the raw memory cleanup, places 44 to 65, `dead_alloca_trees` and `reuse_terminal_word_buffers` among them. -/
def rawPasses : List PassCheck :=
  [cfgCleanupPass,
    brCanonPass,
    .ofSubs "scalar_canonicalize" [scalarAs "scalar_canonicalize"],
    .ofSubs "gvn" [gvnPruneAs "gvn_prune", gvnAs "gvn_rewrite"],
    .ofSubs "licm" [licmAs "licm", cleanupAs "cfg_cleanup"],
    cfgCleanupPass,
    brCanonPass,
    .ofSubs "load_store" [loadStoreAs "load_store"],
    .empty "checked_arith_elim",
    .empty "merge_index_checks",
    .ofSubs "range_branch_simplify" [rangePruneAs "range_branch_simplify"],
    sccpPass,
    .ofSubs "loop_strength_reduce" [lsrAs "loop_strength_reduce"],
    .ofSubs "scalar_canonicalize" [scalarAs "scalar_canonicalize"],
    .ofSubs "load_store" [loadStoreAs "load_store"],
    sccpPass,
    brCanonPass,
    cfgCleanupPass,
    .ofSubs "dead_alloca_trees" [adceAs "mem_adce", mergeAs "mem_cfg_cleanup"],
    .ofSubs "reuse_terminal_word_buffers" [reuseAs "reuse_terminal_word_buffers"],
    sccpPass,
    .ofSubs "load_store" [adceAs "load_store"]]

/-- The 23 passes of the raw memory cleanup in sidecar version 17 (places 44 to 66), inserting
    `ordered_store_pairs` at index 18 (place 62). -/
def orderedStorePairsAs (kind : String) : SubCheck :=
  .ofUpdate kind OrderedStorePairs.checkUpdate OrderedStorePairs.checkUpdate_sound
    OrderedStorePairs.whyUpdate

def rawPassesV17 : List PassCheck :=
  rawPasses.take 18 ++ [.ofSubs "ordered_store_pairs" [orderedStorePairsAs "ordered_store_pairs"]] ++
    rawPasses.drop 18

/-- The raw memory cleanup pass checkers matching `cs.length` (22 for v16, 23 for v17). -/
def rawPassesFor (len : Nat) : List PassCheck :=
  if len == 22 then rawPasses else rawPassesV17

/-- A pass checker accepts every empty step regardless of the object. -/
def PassCheck.acceptsEmpty (pc : PassCheck) : Prop :=
  ∀ (h : H.Object) (c : Step), emptyStep c = true → pc.check h c = true

theorem checkSteps_of_empty (scs : List SubCheck) :
    ∀ (ss : List Sub) (h : H.Object), ss.all (·.changed.isEmpty) = true → checkSteps scs ss h = true
  | [], _, _ => rfl
  | s :: ss, h, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp [checkSteps, stepOk, hs.1, checkSteps_of_empty scs ss h hs.2]

theorem dropOk_of_empty (prune : Bool) (h : H.Object) {d : Prune.Dropped} (hd : d.isEmpty = true) :
    dropOk prune h d = true := by
  cases prune with
  | false => exact hd
  | true =>
    simp only [Prune.Dropped.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at hd
    simp [dropOk, Prune.checkUpdate, Prune.secCheck, hd.1, hd.2]

theorem PassCheck.ofSubs_acceptsEmpty (name : String) (scs : List SubCheck) (prune : Bool := false) :
    (PassCheck.ofSubs name scs prune).acceptsEmpty := by
  intro h c hc
  cases c with
  | unread _ => simp [emptyStep] at hc
  | step c =>
    simp only [emptyStep, Changed.isEmpty, Bool.and_eq_true] at hc
    simp only [PassCheck.ofSubs, subsCheck, Bool.and_eq_true]
    exact ⟨⟨hc.2, dropOk_of_empty prune h hc.1.2⟩, checkSteps_of_empty scs c.steps _ hc.1.1⟩

theorem constrefSpecializePass_acceptsEmpty : constrefSpecializePass.acceptsEmpty := by
  intro h c hc
  cases c with
  | unread _ => simp [emptyStep] at hc
  | step c =>
    simp only [emptyStep] at hc
    simp [constrefSpecializePass, hc]

/-- A group whose passes each accept empty steps accepts any empty record of the same length. -/
theorem check_of_allEmpty : ∀ {pcs : List PassCheck} {cs : List Step} {h : H.Object},
    (∀ pc ∈ pcs, pc.acceptsEmpty) → cs.length = pcs.length → allEmpty cs = true →
      check pcs cs h = true
  | [], [], _, _, _, _ => rfl
  | pc :: pcs, c :: cs, h, hacc, hlen, he => by
    simp only [allEmpty, List.all_cons, Bool.and_eq_true] at he
    simp only [check, Bool.and_eq_true]
    exact ⟨hacc pc (List.mem_cons_self ..) _ _ he.1,
      check_of_allEmpty (fun p hp => hacc p (List.mem_cons_of_mem _ hp)) (by simpa using hlen) he.2⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

/-- `rawPasses` accepts any empty record of 22 steps. -/
theorem check_rawPasses_of_allEmpty {cs : List Step} {h : H.Object}
    (hlen : cs.length = 22) (he : allEmpty cs = true) :
    check rawPasses cs h = true := by
  refine check_of_allEmpty ?_ hlen he
  intro pc hpc
  simp only [rawPasses, cfgCleanupPass, brCanonPass, sccpPass, PassCheck.empty, List.mem_cons,
    List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PassCheck.ofSubs_acceptsEmpty _ _ _

/-- `rawPassesV17` accepts any empty record of 23 steps. -/
theorem check_rawPassesV17_of_allEmpty {cs : List Step} {h : H.Object}
    (hlen : cs.length = 23) (he : allEmpty cs = true) :
    check rawPassesV17 cs h = true := by
  refine check_of_allEmpty ?_ hlen he
  intro pc hpc
  simp only [rawPassesV17, rawPasses, cfgCleanupPass, brCanonPass, sccpPass, PassCheck.empty,
    List.take, List.drop, List.append_assoc, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PassCheck.ofSubs_acceptsEmpty _ _ _

/-- `aggregatePasses` accepts any empty record of 21 steps. -/
theorem check_aggregatePasses_of_allEmpty {cs : List Step} {h : H.Object}
    (hlen : cs.length = 21) (he : allEmpty cs = true) :
    check aggregatePasses cs h = true := by
  refine check_of_allEmpty ?_ hlen he
  intro pc hpc
  simp only [aggregatePasses, cfgCleanupPass, brCanonPass, sccpPass, sigOptPass, List.mem_cons,
    List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PassCheck.ofSubs_acceptsEmpty _ _ _

/-- `constrefPasses` accepts any empty record of 6 steps. -/
theorem check_constrefPasses_of_allEmpty {cs : List Step} {h : H.Object}
    (hlen : cs.length = 6) (he : allEmpty cs = true) :
    check constrefPasses cs h = true := by
  refine check_of_allEmpty ?_ hlen he
  intro pc hpc
  simp only [constrefPasses, sigOptPass, prunePass, sccpPass, cfgCleanupPass, List.mem_cons,
    List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact constrefSpecializePass_acceptsEmpty
  all_goals exact PassCheck.ofSubs_acceptsEmpty _ _ _

/-! ## Split group checking (`GroupCheck` bridge) -/

/-- Check only the listed pass indices of `pcs` against `cs` ending at `h`. -/
def checkPassIndices (pcs : List PassCheck) (idxs : List Nat) (cs : List Step) (h : H.Object) : Bool :=
  idxs.all fun i => match pcs[i]? with
    | some pc => pc.check (stepBefore cs i h) (stepAt cs i)
    | none => false

/-- Combine a single pass-index check with the remaining pass-index checks. -/
theorem checkPassIndices_cons {pcs : List PassCheck} {i : Nat} {rest : List Nat}
    {cs : List Step} {h : H.Object}
    (h1 : checkPassIndices pcs [i] cs h = true)
    (h2 : checkPassIndices pcs rest cs h = true) :
    checkPassIndices pcs (i :: rest) cs h = true := by
  simp only [checkPassIndices, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

private theorem purePerFunction_eq (s : Sub) : purePerFunction s = s.perFunction := rfl

private theorem pureStepsAfter_eq : ∀ (ss : List Sub) (h : H.Object), pureStepsAfter ss h = stepsAfter ss h
  | [], _ => rfl
  | s :: ss, h => by simp only [pureStepsAfter, stepsAfter, pureStepsAfter_eq ss h]

private theorem pureDropOk_eq (prune : Bool) (h : H.Object) (d : Prune.Dropped) :
    pureDropOk prune h d = dropOk prune h d := rfl

private theorem aggAlias_implies_aggSplit {h : H.Object} {i r : List HFunc}
    (hc : AggAlias.checkUpdate h i r = true) : AggSplit.checkUpdate h i r = true := by
  simp only [AggAlias.checkUpdate, AggSplit.checkUpdate, Bool.and_eq_true] at hc ⊢
  have hsec : ∀ (S : HSection) (pre : List HFunc),
      AggAlias.secCheckUpdate S pre = true → AggSplit.secCheckUpdate S pre = true := by
    intro S pre hs
    simp only [AggAlias.secCheckUpdate, AggSplit.secCheckUpdate, List.all_eq_true] at hs ⊢
    intro f hf
    have := hs f hf
    cases hq : S.module.func? f.name with
    | none => simp [hq] at this
    | some f' =>
      simp only [hq, Bool.or_eq_true, AggSplit.checkBoth] at this ⊢
      rcases this with h1 | h2
      · exact .inl h1
      · exact .inr (.inl (.inl h2))
  exact ⟨hsec _ _ hc.1, hsec _ _ hc.2⟩

private theorem pureCleanup_implies_cleanupAs {kind : String} {h : H.Object} {s : Sub}
    (hc : (pureCleanup kind).check h s = true) : (cleanupAs kind).check h s = true := by
  simp only [pureCleanup, pureStepsAfter_eq, purePerFunction_eq, List.all_eq_true] at hc
  simp only [cleanupAs, SubCheck.orElse, mergeAs, trivPhiAs, SubCheck.ofUpdate, List.all_eq_true]
  exact hc

private theorem pureAggScal_implies {h : H.Object} {s : Sub}
    (hc : (PureSub.orElse "aggregate_scalarize" (pureAggAlias "aggregate_scalarize") (pureAdce "aggregate_scalarize")).check h s = true) :
    (SubCheck.orElse "aggregate_scalarize" (aggAliasAs "aggregate_scalarize") (adceAs "aggregate_scalarize")).check h s = true := by
  simp only [PureSub.orElse, pureStepsAfter_eq, purePerFunction_eq, pureAggAlias, pureAdce, PureSub.ofUpdate,
    List.all_eq_true, Bool.or_eq_true] at hc
  simp only [SubCheck.orElse, aggAliasAs, adceAs, SubCheck.ofUpdate, List.all_eq_true, Bool.or_eq_true]
  intro p hp
  rcases hc p hp with h1 | h2
  · exact .inl (aggAlias_implies_aggSplit h1)
  · exact .inr h2

private theorem pureSubsCheck_of_pointwise {pscs : List PureSub} {scs : List SubCheck} {prune : Bool}
    (hmatch : ∀ k p, pscs.find? (·.kind == k) = some p →
      ∃ s, scs.find? (·.kind == k) = some s ∧ ∀ h u, p.check h u = true → s.check h u = true)
    {h : H.Object} {c : Step} (hc : pureSubsCheck pscs prune h c = true) :
    subsCheck scs prune h c = true := by
  cases c with
  | unread _ => simp [pureSubsCheck] at hc
  | step c =>
    simp only [pureSubsCheck, subsCheck, pureDropOk_eq, Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have hsteps : ∀ (ss : List Sub) (h' : H.Object),
        pureCheckSteps pscs ss h' = true → checkSteps scs ss h' = true := by
      intro ss
      induction ss with
      | nil => intro _ _; rfl
      | cons s ss ih =>
        intro h' hs
        simp only [pureCheckSteps, checkSteps, Bool.and_eq_true] at hs ⊢
        refine ⟨?_, ih h' hs.2⟩
        simp only [pureStepOk, stepOk, Bool.or_eq_true] at hs ⊢
        rcases hs.1 with he | hf
        · exact .inl he
        · cases hp : pscs.find? (·.kind == s.kind) with
          | none => simp [hp] at hf
          | some p =>
            simp only [hp] at hf
            obtain ⟨sc, hsc, himp⟩ := hmatch s.kind p hp
            exact .inr (by simp [hsc, himp _ _ hf])
    exact hsteps c.steps _ hc.2

private theorem check_from_aux {pcs : List PassCheck} {cs : List Step} {h : H.Object}
    (hacc : ∀ pc ∈ pcs, pc.acceptsEmpty) :
    ∀ (k : Nat) (ps : List PassCheck) (ss : List Step),
      ps = pcs.drop k → ss = cs.drop k → ss.length = ps.length →
      (∀ i, k ≤ i → i < pcs.length →
        emptyStep (stepAt cs i) = true ∨
        match pcs[i]? with | some pc => pc.check (stepBefore cs i h) (stepAt cs i) = true | none => False) →
      check ps ss h = true
  | k, [], [], _, _, _, _ => rfl
  | k, pc :: ps, c :: ss, hp, hs, hlen, hstep => by
    have hk : k < pcs.length := by
      have : (pcs.drop k).length > 0 := by rw [← hp]; simp
      rw [List.length_drop] at this
      omega
    have hpc_at : pcs[k]? = some pc := by
      have h1 := List.getElem?_drop (xs := pcs) (i := k) (j := 0)
      rw [Nat.add_zero, ← hp] at h1
      simpa using h1.symm
    have hc_at : stepAt cs k = c := by
      have h1 := List.getElem?_drop (xs := cs) (i := k) (j := 0)
      rw [Nat.add_zero, ← hs] at h1
      simp [stepAt, List.getD_eq_getElem?_getD, h1.symm]
    have hbef : stepBefore cs k h = before ss h := by
      have hdrop : ss = cs.drop (k + 1) := by
        have := congrArg List.tail hs
        simpa [List.tail_drop] using this
      simp [stepBefore, ← hdrop]
    have hcur : pc.check (before ss h) c = true := by
      rcases hstep k (Nat.le_refl k) hk with he | hc'
      · rw [hc_at] at he
        exact hacc pc (List.mem_of_getElem? hpc_at) (before ss h) c he
      · rw [hpc_at, hbef, hc_at] at hc'
        exact hc'
    simp only [check, Bool.and_eq_true]
    refine ⟨hcur, check_from_aux hacc (k + 1) ps ss ?_ ?_ (by simpa using hlen) (fun i hi hlt => hstep i (by omega) hlt)⟩
    · have := congrArg List.tail hp; simpa [List.tail_drop] using this
    · have := congrArg List.tail hs; simpa [List.tail_drop] using this

/-- General split theorem: `Group.check pcs cs h` holds when non-active steps are empty and active
    indices are split between a pure checker `pureChk` and `checkPassIndices pcs heavyIdxs`. -/
theorem check_of_split {pcs : List PassCheck} {cs : List Step} {h : H.Object}
    {pureChk : Nat → H.Object → Step → Bool} {pureIdxs heavyIdxs : List Nat}
    (hlen : cs.length = pcs.length)
    (hacc : ∀ pc ∈ pcs, pc.acceptsEmpty)
    (hpure_sound : ∀ i (hi : i < pcs.length) h' c, pureChk i h' c = true → (pcs[i]'hi).check h' c = true)
    (hnon : nonActiveEmpty (pureIdxs ++ heavyIdxs) cs = true)
    (hpure : checkIndices pureChk pureIdxs cs h = true)
    (hheavy : checkPassIndices pcs heavyIdxs cs h = true) :
    check pcs cs h = true := by
  refine check_from_aux (pcs := pcs) (cs := cs) hacc 0 pcs cs (by simp) (by simp) hlen fun i _ hlt => ?_
  have hnon' := List.all_eq_true.mp hnon (cs[i]'(hlen ▸ hlt), i) (by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hlen, hlt])
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at hnon'
  rcases hnon' with (hp | hh) | he
  · right
    have := List.all_eq_true.mp hpure i hp
    simp only [List.getElem?_eq_getElem hlt]
    exact hpure_sound i hlt _ _ this
  · right
    have := List.all_eq_true.mp hheavy i hh
    simp only [List.getElem?_eq_getElem hlt] at this ⊢
    exact this
  · left
    simp only [stepAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hlt), Option.getD_some]
    exact he

private theorem pureCfgCleanup_sound {h : H.Object} {c : Step} (hc : pureCfgCleanup h c = true) :
    cfgCleanupPass.check h c = true := by
  refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
  simp only [List.find?_cons, List.find?_nil, pureCleanup] at hp
  split at hp
  · next heq =>
    cases hp
    refine ⟨cleanupAs "cfg_cleanup", ?_, fun _ _ h' => pureCleanup_implies_cleanupAs h'⟩
    simp [cleanupAs, SubCheck.orElse, heq]
  · cases hp

private theorem pureGepFold_implies {kind : String} {h : H.Object} {s : Sub}
    (hc : (pureGepFold kind).check h s = true) : (sccpFoldAs kind).check h s = true := by
  simp only [pureGepFold, pureStepsAfter_eq, purePerFunction_eq, List.all_eq_true] at hc
  simp only [sccpFoldAs, SubCheck.orElse, gepFoldAs, SubCheck.ofUpdate, List.all_eq_true, Bool.or_eq_true]
  exact fun p hp => .inl (hc p hp)

private theorem pureSccp_sound {h : H.Object} {c : Step} (hc : pureSccp h c = true) :
    sccpPass.check h c = true := by
  refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
  simp only [List.find?_cons, List.find?_nil, pureAdce, pureCleanup, pureGepFold, pureBranchPrune,
    PureSub.ofUpdate] at hp
  split at hp
  · next heq =>
    cases hp
    refine ⟨adceAs "adce", ?_, fun _ _ h' => h'⟩
    simp [adceAs, SubCheck.ofUpdate, heq]
  · next hne1 =>
    split at hp
    · next heq =>
      cases hp
      refine ⟨cleanupAs "cfg_cleanup", ?_, fun _ _ h' => pureCleanup_implies_cleanupAs h'⟩
      simp [adceAs, cleanupAs, SubCheck.ofUpdate, SubCheck.orElse, hne1, heq]
    · next hne2 =>
      split at hp
      · next heq =>
        cases hp
        refine ⟨sccpFoldAs "sccp_fold", ?_, fun _ _ h' => pureGepFold_implies h'⟩
        simp [adceAs, cleanupAs, sccpFoldAs, SubCheck.ofUpdate, SubCheck.orElse, hne1, hne2, heq]
      · next hne3 =>
        split at hp
        · next heq =>
          cases hp
          refine ⟨branchPruneAs "sccp_prune", ?_, fun h' u hu => ?_⟩
          · simp [adceAs, cleanupAs, sccpFoldAs, branchPruneAs, SubCheck.ofUpdate, SubCheck.orElse, hne1, hne2, hne3, heq]
          · simp only [PureSub.ofUpdate, purePairUpdate, purePairSec, BranchPrune.checkUpdate,
              BranchPrune.secCheckUpdate, branchPruneAs, SubCheck.ofUpdate, Bool.and_eq_true, List.all_eq_true] at hu ⊢
            refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · have hf' := hu.1 f hf
              cases hq : h'.init.module.func? f.name with
              | none => simp [hq] at hf'
              | some f' =>
                simp only [hq, Bool.or_eq_true] at hf' ⊢
                exact hf'.imp id BranchPrune.checkFunc_of_checkFuncPure
            · have hf' := hu.2 f hf
              cases hq : h'.runtime.module.func? f.name with
              | none => simp [hq] at hf'
              | some f' =>
                simp only [hq, Bool.or_eq_true] at hf' ⊢
                exact hf'.imp id BranchPrune.checkFunc_of_checkFuncPure
        · cases hp

private theorem pureSigOptPass_sound (name : String) {h : H.Object} {c : Step}
    (hc : pureSigOptPass name h c = true) : (sigOptPass name).check h c = true := by
  refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
  simp only [List.find?_cons, List.find?_nil, pureSigOpt, PureSub.ofUpdate] at hp
  split at hp
  · next heq =>
    cases hp
    refine ⟨sigOptAs name, ?_, fun _ _ h' => h'⟩
    simp [sigOptAs, SubCheck.ofUpdate, heq]
  · cases hp

private theorem purePrune_sound {h : H.Object} {c : Step} (hc : purePrune h c = true) :
    prunePass.check h c = true :=
  pureSubsCheck_of_pointwise (fun _ _ hp => by simp at hp) hc

private theorem pureBrCanonPass_sound {h : H.Object} {c : Step} (hc : pureBrCanonPass h c = true) :
    brCanonPass.check h c = true := by
  refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
  simp only [List.find?_cons, List.find?_nil, pureBrCanon, PureSub.ofUpdate] at hp
  split at hp
  · next heq =>
    cases hp
    refine ⟨brCanonAs "branch_canonicalize", ?_, fun _ _ h' => h'⟩
    simp [brCanonAs, SubCheck.ofUpdate, heq]
  · cases hp

theorem pureAggregateCheckAt_sound : ∀ (i : Nat) (hi : i < aggregatePasses.length) (h : H.Object) (c : Step),
    pureAggregateCheckAt i h c = true → (aggregatePasses[i]'hi).check h c = true := by
  intro i hi h c hc
  match i with
  | 0 => exact pureCfgCleanup_sound hc
  | 1 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureAggAlias, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨aggAliasAs "aggregate_combine", ?_, fun _ _ h' => aggAlias_implies_aggSplit h'⟩
      simp [aggAliasAs, SubCheck.ofUpdate, heq]
    · cases hp
  | 2 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, PureSub.orElse] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨SubCheck.orElse "aggregate_scalarize" (aggAliasAs "aggregate_scalarize") (adceAs "aggregate_scalarize"),
        ?_, fun _ _ h' => pureAggScal_implies h'⟩
      simp [SubCheck.orElse, heq]
    · cases hp
  | 3 => exact pureCfgCleanup_sound hc
  | 4 | 16 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureScalarCanon, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨scalarAs "scalar_canonicalize", ?_, fun _ _ h' => h'⟩
      simp [scalarAs, SubCheck.ofUpdate, heq]
    · cases hp
  | 5 | 17 => simp [pureAggregateCheckAt] at hc
  | 6 => exact pureSccp_sound hc
  | 7 => exact pureCfgCleanup_sound hc
  | 8 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureSigOpt, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨sigOptAs "uniform_const_arg", ?_, fun _ _ h' => h'⟩
      simp [sigOptAs, SubCheck.ofUpdate, heq]
    · next hne =>
      split at hp
      · next heq =>
        cases hp
        refine ⟨sigOptAs "const_call_args", ?_, fun _ _ h' => h'⟩
        simp [sigOptAs, SubCheck.ofUpdate, hne, heq]
      · cases hp
  | 9 => exact pureSigOptPass_sound "dead_arg_elim" hc
  | 10 => exact pureSigOptPass_sound "forwarded_ret_elim" hc
  | 11 => exact pureSigOptPass_sound "dead_ret_elim" hc
  | 12 => exact pureSigOptPass_sound "dead_arg_elim" hc
  | 13 => exact pureCfgCleanup_sound hc
  | 14 => exact pureBrCanonPass_sound hc
  | 15 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureLoadStore, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨loadStoreAs "load_store", ?_, fun _ _ h' => h'⟩
      simp [loadStoreAs, SubCheck.ofUpdateIf, heq]
    · cases hp
  | 18 => exact pureSccp_sound hc
  | 19 => exact pureBrCanonPass_sound hc
  | 20 => exact pureCfgCleanup_sound hc
  | n + 21 => simp [aggregatePasses] at hi

theorem pureRawCheckAt_sound : ∀ (i : Nat) (hi : i < rawPasses.length) (h : H.Object) (c : Step),
    pureRawCheckAt i h c = true → (rawPasses[i]'hi).check h c = true := by
  intro i hi h c hc
  match i with
  | 0 => exact pureCfgCleanup_sound hc
  | 1 => exact pureBrCanonPass_sound hc
  | 2 | 13 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureScalarCanon, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨scalarAs "scalar_canonicalize", ?_, fun _ _ h' => h'⟩
      simp [scalarAs, SubCheck.ofUpdate, heq]
    · cases hp
  | 4 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureCleanup] at hp
    split at hp
    · next heq =>
      cases hp
      have hne : ("licm" == k) = false := by
        have hk : "cfg_cleanup" = k := by simpa using heq
        subst hk; rfl
      refine ⟨cleanupAs "cfg_cleanup", ?_, fun _ _ h' => pureCleanup_implies_cleanupAs h'⟩
      simp [licmAs, cleanupAs, SubCheck.ofUpdate, SubCheck.orElse, hne, heq]
    · cases hp
  | 5 => exact pureCfgCleanup_sound hc
  | 6 => exact pureBrCanonPass_sound hc
  | 7 | 14 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureLoadStore, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨loadStoreAs "load_store", ?_, fun _ _ h' => h'⟩
      simp [loadStoreAs, SubCheck.ofUpdateIf, heq]
    · cases hp
  | 11 => exact pureSccp_sound hc
  | 15 => exact pureSccp_sound hc
  | 16 => exact pureBrCanonPass_sound hc
  | 17 => exact pureCfgCleanup_sound hc
  | 18 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureAdce, pureMerge, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨adceAs "mem_adce", ?_, fun _ _ h' => h'⟩
      simp [adceAs, SubCheck.ofUpdate, heq]
    · next hne =>
      split at hp
      · next heq =>
        cases hp
        refine ⟨mergeAs "mem_cfg_cleanup", ?_, fun _ _ h' => h'⟩
        simp [adceAs, mergeAs, SubCheck.ofUpdate, hne, heq]
      · cases hp
  | 20 => exact pureSccp_sound hc
  | 21 =>
    refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
    simp only [List.find?_cons, List.find?_nil, pureAdce, PureSub.ofUpdate] at hp
    split at hp
    · next heq =>
      cases hp
      refine ⟨adceAs "load_store", ?_, fun _ _ h' => h'⟩
      simp [adceAs, SubCheck.ofUpdate, heq]
    · cases hp
  | 3 | 8 | 9 | 10 | 12 | 19 => simp [pureRawCheckAt] at hc
  | n + 22 => simp [rawPasses] at hi

theorem pureRawCheckAtV17_sound : ∀ (i : Nat) (hi : i < rawPassesV17.length) (h : H.Object) (c : Step),
    pureRawCheckAtV17 i h c = true → (rawPassesV17[i]'hi).check h c = true := by
  intro i hi h c hc
  have hlenR : rawPasses.length = 22 := by simp [rawPasses]
  have hlenT : (rawPasses.take 18).length = 18 := by simp [hlenR]
  have hlenP : (rawPasses.take 18 ++ [PassCheck.ofSubs "ordered_store_pairs" [orderedStorePairsAs "ordered_store_pairs"]]).length = 19 := by
    simp [hlenT]
  by_cases hlt : i < 18
  · simp only [pureRawCheckAtV17, hlt, ite_true] at hc
    have hget : rawPassesV17[i]'hi = rawPasses[i]'(by omega) := by
      simp only [rawPassesV17]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]
    rw [hget]
    exact pureRawCheckAt_sound i (by omega) h c hc
  · by_cases heq : i = 18
    · subst heq
      simp only [pureRawCheckAtV17, show ¬(18 < 18) by omega, ite_false, beq_self_eq_true, ite_true] at hc
      have hget : rawPassesV17[18]'hi = PassCheck.ofSubs "ordered_store_pairs" [orderedStorePairsAs "ordered_store_pairs"] := by
        simp only [rawPassesV17]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp [hlenT]
      rw [hget]
      refine pureSubsCheck_of_pointwise (fun k p hp => ?_) hc
      simp only [List.find?_cons, List.find?_nil, pureOrderedStorePairs, PureSub.ofUpdate] at hp
      split at hp
      · next hk =>
        cases hp
        refine ⟨orderedStorePairsAs "ordered_store_pairs", ?_, fun _ _ h' => h'⟩
        simp [orderedStorePairsAs, SubCheck.ofUpdate, hk]
      · cases hp
    · simp only [pureRawCheckAtV17, hlt, ite_false, show (i == 18) = false by simp [heq]] at hc
      have hlen17 : rawPassesV17.length = 23 := by simp [rawPassesV17, hlenR]
      have hlt22 : i - 1 < rawPasses.length := by omega
      have hget : rawPassesV17[i]'hi = rawPasses[i - 1]'hlt22 := by
        simp only [rawPassesV17]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
      rw [hget]
      exact pureRawCheckAt_sound (i - 1) hlt22 h c hc

private theorem pureConstrefCheckAt_sound : ∀ (i : Nat) (hi : i < constrefPasses.length) (h : H.Object) (c : Step),
    pureConstrefCheckAt i h c = true → (constrefPasses[i]'hi).check h c = true := by
  intro i hi h c hc
  match i with
  | 1 => exact pureSigOptPass_sound "dead_arg_elim" hc
  | 2 => exact purePrune_sound hc
  | 3 => exact pureSccp_sound hc
  | 4 => exact pureCfgCleanup_sound hc
  | 5 => exact purePrune_sound hc
  | 0 => simp [pureConstrefCheckAt] at hc
  | n + 6 => simp [constrefPasses] at hi

/-- Split check of `aggregatePasses` into non-active empty passes, pure lightweight passes (`GroupCheck`),
    and any remaining passes checked by `Group.aggregatePasses`. -/
theorem check_aggregate_of_split {cs : List Step} {h : H.Object} {pureIdxs heavyIdxs : List Nat}
    (hlen : cs.length = 21)
    (hnon : nonActiveEmpty (pureIdxs ++ heavyIdxs) cs = true)
    (hpure : checkIndices pureAggregateCheckAt pureIdxs cs h = true)
    (hheavy : checkPassIndices aggregatePasses heavyIdxs cs h = true) :
    check aggregatePasses cs h = true :=
  check_of_split hlen (fun pc hpc => by
    simp only [aggregatePasses, cfgCleanupPass, brCanonPass, sccpPass, sigOptPass, List.mem_cons,
      List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact PassCheck.ofSubs_acceptsEmpty _ _ _)
    pureAggregateCheckAt_sound hnon hpure hheavy

/-- Split check of `rawPasses` into non-active empty passes, pure lightweight passes (`GroupCheck`),
    and any remaining passes checked by `Group.rawPasses`. -/
theorem check_raw_of_split {cs : List Step} {h : H.Object} {pureIdxs heavyIdxs : List Nat}
    (hlen : cs.length = 22)
    (hnon : nonActiveEmpty (pureIdxs ++ heavyIdxs) cs = true)
    (hpure : checkIndices pureRawCheckAt pureIdxs cs h = true)
    (hheavy : checkPassIndices rawPasses heavyIdxs cs h = true) :
    check rawPasses cs h = true :=
  check_of_split hlen (fun pc hpc => by
    simp only [rawPasses, cfgCleanupPass, brCanonPass, sccpPass, PassCheck.empty, List.mem_cons,
      List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact PassCheck.ofSubs_acceptsEmpty _ _ _)
    pureRawCheckAt_sound hnon hpure hheavy

/-- Split check of `constrefPasses` into non-active empty passes, pure lightweight passes (`GroupCheck`),
    and any remaining passes checked by `Group.constrefPasses`. -/
theorem check_constref_of_split {cs : List Step} {h : H.Object} {pureIdxs heavyIdxs : List Nat}
    (hlen : cs.length = 6)
    (hnon : nonActiveEmpty (pureIdxs ++ heavyIdxs) cs = true)
    (hpure : checkIndices pureConstrefCheckAt pureIdxs cs h = true)
    (hheavy : checkPassIndices constrefPasses heavyIdxs cs h = true) :
    check constrefPasses cs h = true :=
  check_of_split hlen (fun pc hpc => by
    simp only [constrefPasses, sigOptPass, prunePass, sccpPass, cfgCleanupPass, List.mem_cons,
      List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact constrefSpecializePass_acceptsEmpty
    all_goals exact PassCheck.ofSubs_acceptsEmpty _ _ _)
    pureConstrefCheckAt_sound hnon hpure hheavy

theorem constrefPassNames_eq : constrefPasses.map (·.name) = constrefPassNames := rfl
theorem aggregatePassNames_eq : aggregatePasses.map (·.name) = aggregatePassNames := rfl
theorem rawPassNames_eq : rawPasses.map (·.name) = rawPassNames := rfl

end Fe.Sonatina.Stage3.Place.Group
