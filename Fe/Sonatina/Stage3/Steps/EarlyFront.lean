import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# The early passes 1 to 8 as steps (`s3/early5`)

`EarlyHead.lean` has `expand_abi`, `prune_funcs` and `evm_legalize` as `Early.Head.Rec`, and `slice3d_sound` ends at
the object just before `expand_abi`.  This file has the eight passes before them, from `constref_specialize` to
`obj_lower`, as `Early.Front.Rec`, one step each, and `Front.before f h` the object just before `constref_specialize`
from the object `h` just before `expand_abi`: its functions are the sidecar's `lowered` texts, the functions of the
section right after its selection, and its declarations are `start_decls` (the reader checks it:
`S13.checkFrontEnd`).  `slice3c_*`, `slice3d_*` and their capstones are as they were; `slice3e_*` (`Slice3e.lean`)
is the theorem for this boundary.

| # | pass | step | checker today |
|---|---|---|---|
| 1 | `constref_specialize` | `Pre.Changed` | empty |
| 2 | `const_data` | `DChanged` (adds globals: the declarations before lack them) | empty |
| 3 | `object_combine` | `Pre.Changed` | empty |
| 4 | `obj_out_param` | `Pre.Changed` | empty |
| 5 | `obj_byval_abi` | `Pre.Changed` | empty |
| 6 | `obj_abi_elide` | `Pre.Changed` | empty |
| 7 | `obj_load_store` | `Pre.Changed` | empty |
| 8 | `obj_lower` | `DChanged` (enums become structs, `objref` types change) | empty; plug-in below |

At `-O0` the first, third, fourth, sixth and seventh never have a step, so for them the empty check is the whole
check; `const_data` (43 sidecars), `obj_byval_abi` (49) and `obj_lower` (284) have steps.  Each is a `Slot`: a step the
reader could not make an object of (a text H cannot read: `enum.*`, `const.*` today; a pass that adds or drops a
function, or changes declarations where its step type has none) is `Slot.unread reason` and every check refuses it.

**Plugging `obj_lower`.**  `ObjLower` (`chain-s4d`) has `checkUpdate h' init runtime` (the object after the pass and the
functions it lists as before it; the shape of `ExpandAbi.checkUpdate`) with `checkUpdate_sound (hMat : MatInt) :
checkUpdate h' init runtime = true → ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h'` and
`checkUpdate_globalsRead`; its tier refuses a changed struct table.  `checkObjLowerOf ck` is the frame's definition for
any checker of that shape (a step that changed no declarations), with `checkObjLowerOf_sound` and
`checkObjLowerOf_globalsRead`; plugging in is replacing the `checkObjLower` below by `checkObjLowerOf ObjLower.checkUpdate`
and its two lemmas by the instances (`hMat` a hypothesis of `checkObjLower_sound`, `check_sound` and `slice3e_sound` until
it is discharged).  `EarlyFrontTests.lean` has a stand-in of exactly that shape, with a hypothesis in `hMat`'s place, run
through the frame's generic `checkWith_sound`.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Front

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- Passes 1 to 8, in the order the compiler runs them: what each changed, as it stood before the pass, or why the
    reader could not say. -/
structure Rec where
  constrefSpecialize : Head.Slot Pre.Changed
  constData : Head.Slot DChanged
  objectCombine : Head.Slot Pre.Changed
  objOutParam : Head.Slot Pre.Changed
  objByvalAbi : Head.Slot Pre.Changed
  objAbiElide : Head.Slot Pre.Changed
  objLoadStore : Head.Slot Pre.Changed
  objLower : Head.Slot DChanged
  deriving Repr

/-- The object just before `constref_specialize`, from the object `h` just before `expand_abi`. -/
def Rec.before (f : Rec) (h : H.Object) : H.Object :=
  f.constrefSpecialize.apply Pre.Changed.before (f.constData.apply DChanged.before (f.objectCombine.apply Pre.Changed.before (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before (f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before (f.objLower.apply DChanged.before h)))))))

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

/-- `constref_specialize` is accepted if it changed no function (until its checker lands). -/
def checkConstrefSpecialize (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkConstrefSpecialize_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkConstrefSpecialize h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkConstrefSpecialize_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkConstrefSpecialize h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := emptyP_globalsRead hc hr

/-- `const_data` is accepted if it changed no function and no declarations, and (what a changed table needs) the
    globals before are among the section's and encode as before (until its checker lands: then
    `check (c.before h) h` of the pass's checker comes in front of the `globalsOk`). -/
def checkConstData (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c && match c with
    | .step c => c.globalsOk h
    | .unread _ => false

theorem checkConstData_sound {h : H.Object} {c : Head.Slot DChanged} (hc : checkConstData h c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  simp only [checkConstData, Bool.and_eq_true] at hc
  exact emptyD_sound hc.1

theorem checkConstData_globalsRead {h : H.Object} {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : checkConstData h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  simp only [checkConstData, Bool.and_eq_true] at hc
  exact emptyD_globalsRead hc.1 hr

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

/-- `obj_byval_abi` is accepted if it changed no function (until its checker lands). -/
def checkObjByvalAbi (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

theorem checkObjByvalAbi_sound {h : H.Object} {c : Head.Slot Pre.Changed} (hc : checkObjByvalAbi h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := emptyP_sound hc

theorem checkObjByvalAbi_globalsRead {h : H.Object} {c : Head.Slot Pre.Changed} {rc ic : ByteArray} (hc : checkObjByvalAbi h c = true)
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

/-- `obj_lower` is accepted if it changed no function and no declarations, and (what a changed table needs) the
    globals before are among the section's and encode as before (until its checker lands: then
    `check (c.before h) h` of the pass's checker comes in front of the `globalsOk`). -/
def checkObjLower (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c && match c with
    | .step c => c.globalsOk h
    | .unread _ => false

theorem checkObjLower_sound {h : H.Object} {c : Head.Slot DChanged} (hc : checkObjLower h c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  simp only [checkObjLower, Bool.and_eq_true] at hc
  exact emptyD_sound hc.1

theorem checkObjLower_globalsRead {h : H.Object} {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : checkObjLower h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  simp only [checkObjLower, Bool.and_eq_true] at hc
  exact emptyD_globalsRead hc.1 hr

/-- The shape of `obj_lower`'s checker once it lands: `ObjLower.checkUpdate h' init runtime` on the object after the pass
    and the functions it lists as before it (`ck`), asked of a step that changed no declarations (its tier refuses a
    changed struct table).  `checkObjLower` is then `checkObjLowerOf ObjLower.checkUpdate`, and `checkObjLower_sound` is
    `checkObjLowerOf_sound (fun he => ObjLower.checkUpdate_sound hMat he)`, `hMat` being a hypothesis of the theorems
    until it is discharged; the globals need nothing of the checker (`ObjLower.checkUpdate_globalsRead` is `hr`). -/
def checkObjLowerOf (ck : H.Object → List HFunc → List HFunc → Bool) (h : H.Object) : Head.Slot DChanged → Bool
  | .step c => c.declsInit.isNone && c.declsRuntime.isNone && ck h c.changed.init c.changed.runtime
  | .unread _ => false

theorem checkObjLowerOf_sound {ck : H.Object → List HFunc → List HFunc → Bool}
    (hck : ∀ {h' : H.Object} {i r : List HFunc}, ck h' i r = true →
      ObjRefines ⟨h'.init.update i, h'.runtime.update r⟩ h')
    {h : H.Object} {c : Head.Slot DChanged} (hc : checkObjLowerOf ck h c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  cases c with
  | step c =>
    simp only [checkObjLowerOf, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨hi, hr⟩, hk⟩ := hc
    simpa [Head.Slot.apply, DChanged.before, hi, hr] using hck hk
  | unread _ => simp [checkObjLowerOf] at hc

theorem checkObjLowerOf_globalsRead {ck : H.Object → List HFunc → List HFunc → Bool} {h : H.Object}
    {c : Head.Slot DChanged} {rc ic : ByteArray} (hc : checkObjLowerOf ck h c = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  cases c with
  | step c =>
    simp only [checkObjLowerOf, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨hi, hd⟩, -⟩ := hc
    have e : c.before h = ⟨h.init.update c.changed.init, h.runtime.update c.changed.runtime⟩ := by
      simp [DChanged.before, hi, hd]
    show GlobalsReadBoth (c.before h) rc ic
    rw [e]
    exact hr
  | unread _ => simp [checkObjLowerOf] at hc

/-- Each of the eight steps is accepted by its checker, `h` being the object just before `expand_abi`: the object after a
    step is the object before the next.  `check` is `checkWith` of the eight checkers above. -/
def checkWith (c1 : H.Object → Head.Slot Pre.Changed → Bool) (c2 : H.Object → Head.Slot DChanged → Bool) (c3 : H.Object → Head.Slot Pre.Changed → Bool) (c4 : H.Object → Head.Slot Pre.Changed → Bool) (c5 : H.Object → Head.Slot Pre.Changed → Bool) (c6 : H.Object → Head.Slot Pre.Changed → Bool) (c7 : H.Object → Head.Slot Pre.Changed → Bool) (c8 : H.Object → Head.Slot DChanged → Bool) (f : Rec) (h : H.Object) : Bool :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  let h1 := f.constData.apply DChanged.before h2
  c8 h f.objLower && c7 h7 f.objLoadStore && c6 h6 f.objAbiElide && c5 h5 f.objByvalAbi && c4 h4 f.objOutParam && c3 h3 f.objectCombine && c2 h2 f.constData && c1 h1 f.constrefSpecialize

def check (f : Rec) (h : H.Object) : Bool :=
  checkWith checkConstrefSpecialize checkConstData checkObjectCombine checkObjOutParam checkObjByvalAbi checkObjAbiElide checkObjLoadStore checkObjLower f h

/-- Any eight checkers with the statements of the `check…_sound` lemmas give a step. -/
theorem checkWith_sound
    {c1 : H.Object → Head.Slot Pre.Changed → Bool} {c2 : H.Object → Head.Slot DChanged → Bool} {c3 : H.Object → Head.Slot Pre.Changed → Bool} {c4 : H.Object → Head.Slot Pre.Changed → Bool} {c5 : H.Object → Head.Slot Pre.Changed → Bool} {c6 : H.Object → Head.Slot Pre.Changed → Bool} {c7 : H.Object → Head.Slot Pre.Changed → Bool} {c8 : H.Object → Head.Slot DChanged → Bool}
    (hc1 : ∀ {h c}, c1 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc2 : ∀ {h c}, c2 h c = true → ObjRefines (c.apply DChanged.before h) h)
    (hc3 : ∀ {h c}, c3 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc4 : ∀ {h c}, c4 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc5 : ∀ {h c}, c5 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc6 : ∀ {h c}, c6 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc7 : ∀ {h c}, c7 h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hc8 : ∀ {h c}, c8 h c = true → ObjRefines (c.apply DChanged.before h) h)
    {f : Rec} {h : H.Object} (hc : checkWith c1 c2 c3 c4 c5 c6 c7 c8 f h = true) :
    ObjRefines (f.before h) h := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩ := hc
  exact (hc1 h1).trans ((hc2 h2).trans ((hc3 h3).trans ((hc4 h4).trans ((hc5 h5).trans
    ((hc6 h6).trans ((hc7 h7).trans (hc8 h8)))))))

/-- The same for the globals the code reads. -/
theorem checkWith_globalsRead
    {c1 : H.Object → Head.Slot Pre.Changed → Bool} {c2 : H.Object → Head.Slot DChanged → Bool} {c3 : H.Object → Head.Slot Pre.Changed → Bool} {c4 : H.Object → Head.Slot Pre.Changed → Bool} {c5 : H.Object → Head.Slot Pre.Changed → Bool} {c6 : H.Object → Head.Slot Pre.Changed → Bool} {c7 : H.Object → Head.Slot Pre.Changed → Bool} {c8 : H.Object → Head.Slot DChanged → Bool}
    (hg1 : ∀ {h c rc ic}, c1 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg2 : ∀ {h c rc ic}, c2 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    (hg3 : ∀ {h c rc ic}, c3 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg4 : ∀ {h c rc ic}, c4 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg5 : ∀ {h c rc ic}, c5 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg6 : ∀ {h c rc ic}, c6 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg7 : ∀ {h c rc ic}, c7 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hg8 : ∀ {h c rc ic}, c8 h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    {f : Rec} {h : H.Object} {rc ic : ByteArray}
    (hc : checkWith c1 c2 c3 c4 c5 c6 c7 c8 f h = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (f.before h) rc ic := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩ := hc
  exact hg1 h1 (hg2 h2 (hg3 h3 (hg4 h4 (hg5 h5 (hg6 h6 (hg7 h7 (hg8 h8 hr)))))))

theorem check_sound {f : Rec} {h : H.Object} (hc : check f h = true) : ObjRefines (f.before h) h :=
  checkWith_sound checkConstrefSpecialize_sound checkConstData_sound checkObjectCombine_sound checkObjOutParam_sound checkObjByvalAbi_sound checkObjAbiElide_sound checkObjLoadStore_sound checkObjLower_sound hc

theorem globalsRead_before {f : Rec} {h : H.Object} {rc ic : ByteArray} (hc : check f h = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (f.before h) rc ic :=
  checkWith_globalsRead checkConstrefSpecialize_globalsRead checkConstData_globalsRead checkObjectCombine_globalsRead checkObjOutParam_globalsRead checkObjByvalAbi_globalsRead checkObjAbiElide_globalsRead checkObjLoadStore_globalsRead checkObjLower_globalsRead hc hr

/-! ## Why a record is refused (a diagnostic) -/

/-- Why a step is refused while its checker is the empty one: the pass, the section and the reason. -/
def whyEmptyP (pass : String) : Head.Slot Pre.Changed → Option (String × String × String)
  | .step c =>
    (c.init.head?.map fun f => (pass, "init", s!"{f.name}: a function the pass changed (the step is accepted only if empty)")) <|>
      (c.runtime.head?.map fun f => (pass, "runtime", s!"{f.name}: a function the pass changed (the step is accepted only if empty)"))
  | .unread r => some (pass, "", r)

def whyEmptyD (pass : String) (h : H.Object) : Head.Slot DChanged → Option (String × String × String)
  | .step c =>
    whyEmptyP pass (.step c.changed) <|>
      (if c.declsInit.isSome then some (pass, "init", "the pass changed the declarations (the step is accepted only if empty)")
       else none) <|>
      (if c.declsRuntime.isSome then some (pass, "runtime", "the pass changed the declarations (the step is accepted only if empty)")
       else none) <|>
      (if globalsAgree h.init c.declsInit then none
       else some (pass, "init", "a global does not encode as before under the declarations before the pass")) <|>
      (if globalsAgree h.runtime c.declsRuntime then none
       else some (pass, "runtime", "a global does not encode as before under the declarations before the pass"))
  | .unread r => some (pass, "", r)

/-- Why each of the eight steps is refused, in the order the compiler runs them, `h` being the object just before
    `expand_abi`: for a refused step its name, the section and the reason, `none` for an accepted one. -/
def verdicts (f : Rec) (h : H.Object) : List (Option (String × String × String)) :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  [whyEmptyP "constref_specialize" f.constrefSpecialize,
    whyEmptyD "const_data" h2 f.constData,
    whyEmptyP "object_combine" f.objectCombine,
    whyEmptyP "obj_out_param" f.objOutParam,
    whyEmptyP "obj_byval_abi" f.objByvalAbi,
    whyEmptyP "obj_abi_elide" f.objAbiElide,
    whyEmptyP "obj_load_store" f.objLoadStore,
    whyEmptyD "obj_lower" h f.objLower]

/-- Why `check f h` fails: the first step whose checker refuses (`verdicts`), the first in the order of the passes. -/
def why (f : Rec) (h : H.Object) : Option (String × String × String) := (verdicts f h).findSome? id

end Fe.Sonatina.Stage3.Place.Early.Front
