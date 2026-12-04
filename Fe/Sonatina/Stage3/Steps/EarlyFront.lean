import Fe.Sonatina.Stage3.Steps.ConstDataSound
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.ObjByvalSound
import Fe.Sonatina.Stage3.Steps.ObjLowerSound

/-!
# The early passes 1 to 13 as steps (`s3/early5`, `s3/front1`, `s3/front2`, `s3/v12-reader`)

`EarlyHead.lean` has `expand_abi`, `prune_funcs` and `evm_legalize` as `Early.Head.Rec`, and `slice3d_sound` ends at
the object just before `expand_abi`.  This file has the thirteen passes before them, from `constref_specialize` to
`obj_lower`, as `Early.Front.Rec`, one step each, and `Front.before f h` the object just before the first of them
from the object `h` just before `expand_abi`: its functions are the sidecar's `lowered` texts, the functions of the
section right after its selection, and its declarations are `start_decls` (the reader checks it:
`S13.checkFrontEnd`).  `slice3c_*`, `slice3d_*` and their capstones are as they were; `slice3e_*` (`Slice3e.lean`)
is the theorem for this boundary.

| places | pass | step | checker today |
|---|---|---|---|
| 0 to 5 | the constref group (`Group.constrefPasses`: `constref_specialize`, `dead_arg_elim`, `prune_funcs`, `sccp`, `cfg_cleanup`, `prune_funcs`) | one `Group.Step` per pass | a checker per step kind (`Group.lean`): `AdceNorm` for the `sccp` pass's `adce`, `Merge` for its `cfg_cleanup`, `Prune` for the `prune_funcs`, `ConstRef` for `constref_specialize`, `SigOpt` for `dead_arg_elim` |
| 6 | `const_data` | `DChanged` (adds globals: the declarations before lack them) | `ConstData.check` |
| 7 | `object_combine` | `Pre.Changed` | empty |
| 8 | `obj_out_param` | `Pre.Changed` | empty |
| 9 | `obj_byval_abi` | `Pre.Changed` | `ObjByval.checkUpdate` |
| 10 | `obj_abi_elide` | `Pre.Changed` | empty |
| 11 | `obj_load_store` | `Pre.Changed` | empty |
| 12 | `obj_lower` | `DChanged` (enums become structs, `objref` types change) | `ObjLower.checkUpdate` |

The constref group runs at `-O1` and `-Os` only (`constref_specialize` clones a function; the five passes after it
only if it did): at `-O0` all six have no step, so for them the empty check is the whole check.  Each pass of the group is
a plug-in point (`Group.lean`).  At `-O0` the passes of places 7, 8, 10 and 11 never have a step; `const_data` (43
sidecars), `obj_byval_abi` (49) and `obj_lower` (284) have steps.  Each is a `Slot`: a step the reader could not make an
object of (a text H cannot read: `enum.*`, `const.*` today; a pass that adds a function but the clones of `constref_specialize`
(`Group.Changed.added`), drops one, or changes declarations where its step type has none) is `Slot.unread reason` and every check refuses
it.  `checkWith g c2 … c8` is `check` for any group checkers `g` and any seven checkers of the other passes.

**`obj_lower`.**  `ObjLower` has `checkUpdate h' init runtime` (the object after the pass and the functions it lists as
before it; the shape of `ExpandAbi.checkUpdate`), with `checkUpdate_sound : checkUpdate h' init runtime = true →
ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h'` and `checkUpdate_globalsRead`, and no hypothesis.  It takes no
struct table before the pass: its tier is the unchanged table, so `checkObjLowerOf ck` asks it of a step that changed no
declarations (`declsInit` and `declsRuntime` are `none`) and refuses a step with a `some` (the checker would refuse the
section); the step that changed no function and no declaration is accepted as before (nothing to check).
`checkObjLower := checkObjLowerOf ObjLower.checkUpdate`.

**`obj_byval_abi`.**  `ObjByval.checkUpdate h' init runtime` has the same shape, with `checkUpdate_sound` (no hypothesis) and
`checkUpdate_globalsRead`; it accepts the unfolded modes (a by-value parameter loaded or unused, a hidden output stored, the
windows of a rewritten call) and refuses the folds of an entry copy-root and of a return root.  `checkObjByvalAbi` accepts a step that
listed no function, or one the checker accepts; the pass has no `decls`, so its step is a `Pre.Changed`.  The other six passes' checks are
the empty one.

**`const_data`.**  `ConstData.check (c.before h) h` (`ConstData.lean`: the references of the input to constant globals are erased
or computed from the blobs the pass added, a load is a code copy, a call passes addresses; `check_sound` takes the globals the
code reads of the object after the pass and `rc.size < 2 ^ 256`), together with `c.globalsOk h`; the step that changed nothing is accepted
as before.  At `-O0` 26 of the 43 sidecars with a step are accepted.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Front

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- Passes 1 to 13, in the order the compiler runs them: what each changed, as it stood before the pass, or why the
    reader could not say.  The first six are the constref group (`Group.constrefPasses`), one step each. -/
structure Rec where
  constref : List Group.Step
  constData : Head.Slot DChanged
  objectCombine : Head.Slot Pre.Changed
  objOutParam : Head.Slot Pre.Changed
  objByvalAbi : Head.Slot Pre.Changed
  objAbiElide : Head.Slot Pre.Changed
  objLoadStore : Head.Slot Pre.Changed
  objLower : Head.Slot DChanged
  deriving Repr

/-- The object just before the first pass, from the object `h` just before `expand_abi`. -/
def Rec.before (f : Rec) (h : H.Object) : H.Object :=
  Group.before f.constref (f.constData.apply DChanged.before (f.objectCombine.apply Pre.Changed.before (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before (f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before (f.objLower.apply DChanged.before h)))))))

/-- A step that lists no function. -/
def emptyP : Head.Slot Pre.Changed → Bool
  | .step c => c.isEmpty
  | .unread _ => false

/-- A step that lists no function and changes no declarations. -/
def emptyD : Head.Slot DChanged → Bool
  | .step c => c.changed.isEmpty && c.declsInit.isNone && c.declsRuntime.isNone
  | .unread _ => false

/-- A pass that changed nothing leaves the object as it was. -/
theorem emptyP_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : emptyP c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := by
  cases c with
  | step c =>
    simp only [emptyP] at hc
    simp only [Slot.apply]
    rw [Pre.Changed.before_of_isEmpty hc]
    exact ObjRefines.refl h
  | unread _ => simp [emptyP] at hc

theorem emptyD_before {h : H.Object} {c : DChanged} (hc : c.changed.isEmpty = true ∧ c.declsInit.isNone = true ∧
    c.declsRuntime.isNone = true) : c.before h = h := by
  obtain ⟨hc, hi, hr⟩ := hc
  rw [Option.isNone_iff_eq_none] at hi hr
  have := Pre.Changed.before_of_isEmpty hc h
  simp only [Pre.Changed.before] at this
  simp only [DChanged.before, hi, hr, withDecls_none]
  exact this

theorem emptyD_sound {h : H.Object} {c : Head.Slot DChanged} (hc : emptyD c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  cases c with
  | step c =>
    simp only [emptyD, Bool.and_eq_true] at hc
    simp only [Slot.apply]
    rw [emptyD_before (h := h) ⟨hc.1.1, hc.1.2, hc.2⟩]
    exact ObjRefines.refl h
  | unread _ => simp [emptyD] at hc

/-- Putting back nothing keeps the globals the code reads. -/
theorem emptyP_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : emptyP c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := by
  cases c with
  | step c =>
    simp only [emptyP] at hc
    simp only [Slot.apply]
    rw [Pre.Changed.before_of_isEmpty hc]
    exact hr
  | unread _ => simp [emptyP] at hc

theorem emptyD_globalsRead {h : H.Object} {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : emptyD c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  cases c with
  | step c =>
    simp only [emptyD, Bool.and_eq_true] at hc
    simp only [Slot.apply]
    rw [emptyD_before (h := h) ⟨hc.1.1, hc.1.2, hc.2⟩]
    exact hr
  | unread _ => simp [emptyD] at hc

/-- `const_data` is accepted if it changed nothing, or if `ConstData.check` accepts the object before it against the one after,
    and the declarations before the pass agree with the section's on the globals it emits (`c.globalsOk h`, which
    `DChanged.globalsRead_before` carries the code's reads of the globals through). -/
def checkConstData (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c || match c with
    | .step c => ConstData.check (c.before h) h && c.globalsOk h
    | .unread _ => false

/-- Under the conditions of the frame, given that the code reads the globals of the object after the pass (`GlobalsReadBoth h rc ic`:
    `ConstData.check_sound` reads the embedded blobs through it) and that the runtime bytes fit a word (`rc.size < 2 ^ 256`:
    the zero fill reads zeros past the code's end, an address of a blob does not wrap); the empty step needs neither. -/
theorem checkConstData_sound (rc ic : ByteArray) (hrc : rc.size < 2 ^ 256) {h : H.Object} {c : Head.Slot DChanged}
    (hc : checkConstData h c = true) (hg : GlobalsReadBoth h rc ic) :
    ObjRefinesQ rc ic (c.apply DChanged.before h) h := by
  unfold checkConstData at hc
  rcases Bool.or_eq_true _ _ |>.mp hc with he | hn
  · exact (emptyD_sound he).toIf
  · cases c with
    | step c =>
      simp only [Bool.and_eq_true] at hn
      exact (ConstData.check_sound hn.1 hg hrc).mono (fun I hI => hI.2) (fun I hI => hI.2)
    | unread _ => cases hn

theorem checkConstData_globalsRead {h : H.Object} {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : checkConstData h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  unfold checkConstData at hc
  rcases Bool.or_eq_true _ _ |>.mp hc with he | hn
  · exact emptyD_globalsRead he hr
  · cases c with
    | step c =>
      simp only [Bool.and_eq_true] at hn
      exact DChanged.globalsRead_before c hn.2 hr
    | unread _ => cases hn

/-- `object_combine` is accepted if it changed no function (until its checker lands). -/
def checkObjectCombine (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkObjectCombine_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjectCombine h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkObjectCombine_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkObjectCombine h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := emptyP_globalsRead hc hr

/-- `obj_out_param` is accepted if it changed no function (until its checker lands). -/
def checkObjOutParam (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkObjOutParam_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjOutParam h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkObjOutParam_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkObjOutParam h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := emptyP_globalsRead hc hr

/-- `obj_abi_elide` is accepted if it changed no function (until its checker lands). -/
def checkObjAbiElide (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkObjAbiElide_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjAbiElide h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkObjAbiElide_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkObjAbiElide h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := emptyP_globalsRead hc hr

/-- `obj_load_store` is accepted if it changed no function (until its checker lands). -/
def checkObjLoadStore (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkObjLoadStore_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjLoadStore h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkObjLoadStore_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkObjLoadStore h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := emptyP_globalsRead hc hr

/-- `obj_byval_abi` is accepted if it changed no function (nothing to check), or if `ObjByval.checkUpdate h' init runtime` accepts the
    functions it lists: by-value parameters loaded or unused, hidden outputs stored, the windows of a rewritten call; a fold of a
    copy-root or of a return root is refused. -/
def checkObjByvalAbi (h : H.Object) (c : Head.Slot Pre.Changed) : Bool :=
  emptyP c || match c with
    | .step c => ObjByval.checkUpdate h c.init c.runtime
    | .unread _ => false

theorem checkObjByvalAbi_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjByvalAbi h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := by
  simp only [checkObjByvalAbi, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact emptyP_sound hc
  · cases c with
    | step c =>
      show ObjRefines (Pre.Changed.before c h) h
      rw [Pre.Changed.before_eq]
      exact ObjByval.checkUpdate_sound hc
    | unread _ => simp at hc

theorem checkObjByvalAbi_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray}
    (hc : checkObjByvalAbi h c = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := by
  simp only [checkObjByvalAbi, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact emptyP_globalsRead hc hr
  · cases c with
    | step c =>
      show GlobalsReadBoth (Pre.Changed.before c h) rc ic
      rw [Pre.Changed.before_eq]
      exact ObjByval.checkUpdate_globalsRead hr
    | unread _ => simp at hc

/-- `obj_lower` is accepted if it changed no function and no declaration (nothing to check), or if its checker `ck`
    (`ObjLower.checkUpdate h' init runtime`: the object after the pass and the functions it lists as before it) accepts
    the functions of a step that changed no declarations: the checker's tier is the unchanged struct table, so a step
    with declarations before the pass (`some`) is refused. -/
def checkObjLowerOf (ck : H.Object → List HFunc → List HFunc → Bool) (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c || match c with
    | .step c => c.declsInit.isNone && c.declsRuntime.isNone && ck h c.changed.init c.changed.runtime
    | .unread _ => false

theorem checkObjLowerOf_sound {ck : H.Object → List HFunc → List HFunc → Bool}
    (hck : ∀ {h' : H.Object} {i r : List HFunc}, ck h' i r = true →
      ObjRefines ⟨h'.init.update i, h'.runtime.update r⟩ h')
    {h : H.Object} {c : Head.Slot DChanged} (hc : checkObjLowerOf ck h c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  simp only [checkObjLowerOf, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact emptyD_sound hc
  · cases c with
    | step c =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨hi, hr⟩, hk⟩ := hc
      simpa [Head.Slot.apply, DChanged.before_eq, hi, hr] using hck hk
    | unread _ => simp at hc

theorem checkObjLowerOf_globalsRead {ck : H.Object → List HFunc → List HFunc → Bool} {h : H.Object}
    {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : checkObjLowerOf ck h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  simp only [checkObjLowerOf, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact emptyD_globalsRead hc hr
  · cases c with
    | step c =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨hi, hd⟩, -⟩ := hc
      have e : c.before h = ⟨h.init.update c.changed.init, h.runtime.update c.changed.runtime⟩ := by
        simp [DChanged.before_eq, hi, hd]
      show GlobalsReadBoth (c.before h) rc ic
      rw [e]
      exact hr
    | unread _ => simp at hc

/-- `obj_lower` is accepted if it changed nothing, or if `ObjLower.checkUpdate` accepts its functions (a step that changed
    no declarations). -/
def checkObjLower (h : H.Object) (c : Head.Slot DChanged) : Bool := checkObjLowerOf ObjLower.checkUpdate h c

theorem checkObjLower_sound {h : H.Object} {c : Head.Slot DChanged} (hc : checkObjLower h c = true) :
    ObjRefines (c.apply DChanged.before h) h :=
  checkObjLowerOf_sound (fun he => ObjLower.checkUpdate_sound he) hc

theorem checkObjLower_globalsRead {h : H.Object} {c : Head.Slot DChanged} {rc ic : ByteArray}
    (hc : checkObjLower h c = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (c.apply DChanged.before h) rc ic :=
  checkObjLowerOf_globalsRead hc hr

/-- Each step is accepted by its checker, `h` being the object just before `expand_abi`: the object after a step is the
    object before the next.  `g` is the checkers of the constref group, one per pass (`Group.check`), `c2` to `c8` those of
    `const_data` to `obj_lower`.  `check` is `checkWith` of the checkers above. -/
def checkWith (g : List Group.PassCheck) (c2 : H.Object → Head.Slot DChanged → Bool) (c3 : H.Object → Head.Slot Pre.Changed → Bool) (c4 : H.Object → Head.Slot Pre.Changed → Bool) (c5 : H.Object → Head.Slot Pre.Changed → Bool) (c6 : H.Object → Head.Slot Pre.Changed → Bool) (c7 : H.Object → Head.Slot Pre.Changed → Bool) (c8 : H.Object → Head.Slot DChanged → Bool) (f : Rec) (h : H.Object) : Bool :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  let h1 := f.constData.apply DChanged.before h2
  c8 h f.objLower && c7 h7 f.objLoadStore && c6 h6 f.objAbiElide && c5 h5 f.objByvalAbi && c4 h4 f.objOutParam && c3 h3 f.objectCombine && c2 h2 f.constData && Group.check g f.constref h1

def check (f : Rec) (h : H.Object) : Bool :=
  checkWith Group.constrefPasses checkConstData checkObjectCombine checkObjOutParam checkObjByvalAbi checkObjAbiElide checkObjLoadStore checkObjLower f h

/-- Any checkers with the statements of the `check…_sound` lemmas give a step, under the conditions of the frame for the runtime
    bytes `rc` and the creation bytes `ic`, when the code reads the globals of the object after the record (`GlobalsReadBoth h rc ic`).
    The checker of `const_data` is given the globals of the object after its pass (`hg3` to `hg8` carry them from `h`, as
    `checkWith_globalsRead` does); the others hold unconditionally. -/
theorem checkWith_sound (rc ic : ByteArray)
    {g : List Group.PassCheck} {c2 : H.Object → Head.Slot DChanged → Bool} {c3 : H.Object → Head.Slot Pre.Changed → Bool} {c4 : H.Object → Head.Slot Pre.Changed → Bool} {c5 : H.Object → Head.Slot Pre.Changed → Bool} {c6 : H.Object → Head.Slot Pre.Changed → Bool} {c7 : H.Object → Head.Slot Pre.Changed → Bool} {c8 : H.Object → Head.Slot DChanged → Bool}
    (hc2 : ∀ {h c}, c2 h c = true → GlobalsReadBoth h rc ic → ObjRefinesQ rc ic (c.apply DChanged.before h) h)
    (hc3 : ∀ {h c}, c3 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc4 : ∀ {h c}, c4 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc5 : ∀ {h c}, c5 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc6 : ∀ {h c}, c6 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc7 : ∀ {h c}, c7 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc8 : ∀ {h c}, c8 h c = true → ObjRefines (c.apply DChanged.before h) h)
    (hg3 : ∀ {h c}, c3 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg4 : ∀ {h c}, c4 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg5 : ∀ {h c}, c5 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg6 : ∀ {h c}, c6 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg7 : ∀ {h c}, c7 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg8 : ∀ {h c}, c8 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    {f : Rec} {h : H.Object} (hc : checkWith g c2 c3 c4 c5 c6 c7 c8 f h = true) (hg : GlobalsReadBoth h rc ic) :
    ObjRefinesQ rc ic (f.before h) h := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩ := hc
  exact (Group.check_sound rc ic h1).trans ((hc2 h2 (hg3 h3 (hg4 h4 (hg5 h5 (hg6 h6 (hg7 h7 (hg8 h8 hg))))))).trans
    ((hc3 h3).toIf.trans ((hc4 h4).toIf.trans ((hc5 h5).toIf.trans ((hc6 h6).toIf.trans
      ((hc7 h7).toIf.trans (hc8 h8).toIf))))))

/-- The same for the globals the code reads. -/
theorem checkWith_globalsRead
    {g : List Group.PassCheck} {c2 : H.Object → Head.Slot DChanged → Bool} {c3 : H.Object → Head.Slot Pre.Changed → Bool} {c4 : H.Object → Head.Slot Pre.Changed → Bool} {c5 : H.Object → Head.Slot Pre.Changed → Bool} {c6 : H.Object → Head.Slot Pre.Changed → Bool} {c7 : H.Object → Head.Slot Pre.Changed → Bool} {c8 : H.Object → Head.Slot DChanged → Bool}
    (hg2 : ∀ {h c rc ic}, c2 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    (hg3 : ∀ {h c rc ic}, c3 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg4 : ∀ {h c rc ic}, c4 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg5 : ∀ {h c rc ic}, c5 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg6 : ∀ {h c rc ic}, c6 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg7 : ∀ {h c rc ic}, c7 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg8 : ∀ {h c rc ic}, c8 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    {f : Rec} {h : H.Object} {rc ic : ByteArray}
    (hc : checkWith g c2 c3 c4 c5 c6 c7 c8 f h = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (f.before h) rc ic := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩ := hc
  exact Group.check_globalsRead h1 (hg2 h2 (hg3 h3 (hg4 h4 (hg5 h5 (hg6 h6 (hg7 h7 (hg8 h8 hr)))))))

theorem check_sound (rc ic : ByteArray) (hrc : rc.size < 2 ^ 256) {f : Rec} {h : H.Object} (hc : check f h = true)
    (hg : GlobalsReadBoth h rc ic) : ObjRefinesQ rc ic (f.before h) h :=
  checkWith_sound rc ic (checkConstData_sound rc ic hrc) checkObjectCombine_sound checkObjOutParam_sound checkObjByvalAbi_sound
    checkObjAbiElide_sound checkObjLoadStore_sound checkObjLower_sound checkObjectCombine_globalsRead checkObjOutParam_globalsRead
    checkObjByvalAbi_globalsRead checkObjAbiElide_globalsRead checkObjLoadStore_globalsRead checkObjLower_globalsRead hc hg

theorem globalsRead_before {f : Rec} {h : H.Object} {rc ic : ByteArray} (hc : check f h = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (f.before h) rc ic :=
  checkWith_globalsRead checkConstData_globalsRead checkObjectCombine_globalsRead checkObjOutParam_globalsRead checkObjByvalAbi_globalsRead checkObjAbiElide_globalsRead checkObjLoadStore_globalsRead checkObjLower_globalsRead hc hr

/-! ## Why a record is refused (a diagnostic) -/

/-- Why a step is refused while its checker is the empty one: the pass, the section and the reason. -/
def whyEmptyP (pass : String) : Head.Slot Pre.Changed → Option (String × String × String)
  | .step c =>
    (c.init.head?.map fun f => (pass, "init", s!"{f.name}: a function the pass changed (the step is accepted only if empty)")) <|>
      (c.runtime.head?.map fun f => (pass, "runtime", s!"{f.name}: a function the pass changed (the step is accepted only if empty)"))
  | .unread r => some (pass, "", r)

/-- Why `const_data` is refused: an unread step, else the first reason `ConstData.why` gives, else a declaration before the
    pass that disagrees with the section's. -/
def whyConstData (h : H.Object) : Head.Slot DChanged → Option (String × String × String)
  | .step c =>
    if emptyD (.step c) then none
    else
      ((ConstData.why (c.before h) h).map fun (sec, r) => ("const_data", sec, r)) <|>
        (if c.globalsOk h then none
         else some ("const_data", "", "a global before the pass that the section emits is not the section's, or encodes differently"))
  | .unread r => some ("const_data", "", r)

def whyEmptyD (pass : String) : Head.Slot DChanged → Option (String × String × String)
  | .step c =>
    whyEmptyP pass (.step c.changed) <|>
      (if c.declsInit.isSome then some (pass, "init", "the pass changed the declarations (the step is accepted only if empty)")
       else none) <|>
      (if c.declsRuntime.isSome then some (pass, "runtime", "the pass changed the declarations (the step is accepted only if empty)")
       else none)
  | .unread r => some (pass, "", r)

/-- Why `obj_byval_abi` is refused: an unread step, else the first function `ObjByval.whySec` refuses in a section, with its
    reason. -/
def whyObjByvalAbi (h : H.Object) : Head.Slot Pre.Changed → Option (String × String × String)
  | .step c =>
    if emptyP (.step c) then none
    else
      ((ObjByval.whySec (h.init.update c.init) h.init).map ("obj_byval_abi", "init", ·)) <|>
      ((ObjByval.whySec (h.runtime.update c.runtime) h.runtime).map ("obj_byval_abi", "runtime", ·))
  | .unread r => some ("obj_byval_abi", "", r)

/-- Why `obj_lower` is refused: an unread step; a step with declarations before the pass (the checker asks the table
    unchanged); else the first function `ObjLower.whySec` refuses in a section, with its reason. -/
def whyObjLower (h : H.Object) : Head.Slot DChanged → Option (String × String × String)
  | .step c =>
    if emptyD (.step c) then none
    else
      (if c.declsInit.isSome then some ("obj_lower", "init", "the pass changed the declarations (the checker asks the struct table unchanged)")
       else none) <|>
      (if c.declsRuntime.isSome then some ("obj_lower", "runtime", "the pass changed the declarations (the checker asks the struct table unchanged)")
       else none) <|>
      ((ObjLower.whySec (h.init.update c.changed.init) h.init).map ("obj_lower", "init", ·)) <|>
      ((ObjLower.whySec (h.runtime.update c.changed.runtime) h.runtime).map ("obj_lower", "runtime", ·))
  | .unread r => some ("obj_lower", "", r)

/-- Why each step is refused, in the order the compiler runs them, `h` being the object just before
    `expand_abi`: for a refused step its name, the section and the reason, `none` for an accepted one.  The constref
    group has an entry per pass (`Group.verdicts`). -/
def verdicts (f : Rec) (h : H.Object) : List (Option (String × String × String)) :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h2 := f.objectCombine.apply Pre.Changed.before (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before h5))
  let h1 := f.constData.apply DChanged.before h2
  Group.verdicts Group.constrefPasses f.constref h1 ++
    [whyConstData h2 f.constData,
      whyEmptyP "object_combine" f.objectCombine,
      whyEmptyP "obj_out_param" f.objOutParam,
      whyObjByvalAbi h5 f.objByvalAbi,
      whyEmptyP "obj_abi_elide" f.objAbiElide,
      whyEmptyP "obj_load_store" f.objLoadStore,
      whyObjLower h f.objLower]

/-- Why `check f h` fails: the first step whose checker refuses (`verdicts`), the first in the order of the passes. -/
def why (f : Rec) (h : H.Object) : Option (String × String × String) := (verdicts f h).findSome? id

end Fe.Sonatina.Stage3.Place.Early.Front
