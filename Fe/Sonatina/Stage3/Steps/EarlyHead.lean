import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EvmLegSec
import Fe.Sonatina.Stage3.Steps.ExpandAbiSound
import Fe.Sonatina.Stage3.Steps.Prune

/-!
# The early passes 9 to 11 as steps (`s3/early2`, `s3/early4`)

`Early.lean` has the last five early passes, after `evm_legalize`, as objects (`Early.Rec`), and
`slice3c_sound` takes the bytes to the object just after `evm_legalize`.  This file has the three before
them (the sixteen early passes of a sidecar of version 11 are, from the ninth, `expand_abi`, `prune_funcs`
and `evm_legalize`) as `Early.Head.Rec`, one step each, and `Head.before d h` the object just before
`expand_abi` from the object `h` after `evm_legalize`.  `Early.Rec` and `slice3c_*` are as they were:
the two boundaries are two theorems (`slice3c_sound`, `slice3d_sound`), so the capstones of the first stay
whatever the checkers of the second are.

| # | pass | step | checker |
|---|---|---|---|
| 9 | `expand_abi` | `Pre.Changed`: the functions it lists, as before it | `ExpandAbi.checkUpdate` (`whySec` of the section before, `S.update pre`, and after: signatures and call sites of many functions together, no declarations, no function added or dropped) |
| 10 | `prune_funcs` | `Prune.Dropped`: the functions it dropped | `Prune.checkUpdate` |
| 11 | `evm_legalize` | `DChanged`: the functions it lists, as before it, and the declarations before it if it changed them | `EvmLeg.check` of the object before and the object after (`check_sound`: both tiers, the struct table unchanged or widened), and the frame's `globalsOk` |

**A step that changes the declarations (`DChanged`).**  `evm_legalize` widens the narrow and `i1` members of the
struct types in place (103 `-O0` sections), so the object before it has the same function names, the
functions' texts before it and the declarations (`Decls`: struct table, fixed memory limit, globals) before it.
`DChanged.before c h` puts the listed functions back into each section of `h` (`update`, by name) and then its
declarations before it, when the section's `declsInit`/`declsRuntime` is `some`.  What the frame needs of
the declarations, besides the refinement the pass's checker proves, is that the code reads each global as
before: `HSection.GlobalsRead` (the bytes of each global's initializer, at its symbol) depends on the struct
table, through `encodeGlobal`, and only for a global with a symbol (`GlobalsRead` says nothing of another).  The frame
asks for exactly that, from the checker of the pass: `globalsAgree S d` (each global before that the section emits,
that is, has a symbol, is one of the section's and encodes the same under the table before and under the one after:
no emitted global names a widened struct; a declared global with no symbol, such as the `$const_region_K` that
`const_data` leaves behind, has no bytes and no reference, and is not asked), `globalsRead_withDecls`, and
`checkEvmLegalize` includes it (`EvmLeg.secWhy` asks the same of the globals; the frame's own fact is kept, so that a
checker that does not ask it plugs in the same way).

**A step the reader could not make an object (`Slot.unread`).**  A function H cannot read (today
`evm_udivo`, `evm_sdivo`, `bswap`) makes its step unreadable, with the reason (`RawSnap.read`'s message).
`Slot.apply` of an unread step is the identity, every `check` refuses it, and `why` says so: a sidecar
keeps its result for the passes after, which is why this record is separate from `Early.Rec`.

**The checkers.**  `checkWith ce cp cv` is `check` for any three checkers, `checkWith_sound` and
`checkWith_globalsRead` its soundness for any three that satisfy the statements `checkExpandAbi_sound`,
`checkPruneFuncs_sound`, `checkEvmLegalize_sound` (and the `_globalsRead` ones) have.  `check` is `checkWith` of the
three real ones; `EarlyHeadTests.lean` instantiates the frame with stand-in checkers of the same types to check
the shapes, and with the real ones on the corpus' records.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Head

open Fe.Sonatina Fe.Sonatina.H

/-- A step of a pass: what the reader read, or why it could not make an object of it. -/
inductive Slot (α : Type) where
  | step (a : α)
  | unread (reason : String)
  deriving Repr

/-- The object before a step, from the object after it: the step's `before`, or the object itself if the step
    is unread (every checker refuses an unread step, so the object is then not claimed to be anything). -/
def Slot.apply {α : Type} (b : α → H.Object → H.Object) : Slot α → H.Object → H.Object
  | .step a, h => b a h
  | .unread _, h => h

/-- The declarations of a section's module besides its functions: what a pass that changes the declarations
    changes (`decls` of the record).  The section's entry and symbols are its own. -/
structure Decls where
  structs : List (String × List Ty)
  fixedLimit : Option Nat
  globals : List HGlobal
  deriving Repr, DecidableEq

/-- The declarations of a module. -/
def Decls.ofModule (M : HModule) : Decls := ⟨M.structs, M.fixedLimit, M.globals⟩

/-- The section with the declarations `d` in place of its own, if there are some. -/
def withDecls (S : HSection) : Option Decls → HSection
  | none => S
  | some d => { S with module := { S.module with structs := d.structs, fixedLimit := d.fixedLimit, globals := d.globals } }

@[simp] theorem withDecls_none (S : HSection) : withDecls S none = S := rfl

@[simp] theorem withDecls_entry (S : HSection) (d : Option Decls) : (withDecls S d).entry = S.entry := by
  cases d <;> rfl

@[simp] theorem withDecls_funcs (S : HSection) (d : Option Decls) :
    (withDecls S d).module.funcs = S.module.funcs := by
  cases d <;> rfl

/-- The functions a pass lists in each section, as before it, and the declarations before it in a section whose
    `decls` the pass changed. -/
structure DChanged where
  changed : Pre.Changed
  declsInit : Option Decls
  declsRuntime : Option Decls
  deriving Repr

/-- The object before the pass, from the object `h` after it: the listed functions put back (by name), and the
    declarations before the pass where it changed them. -/
def DChanged.before (c : DChanged) (h : H.Object) : H.Object :=
  ⟨withDecls (h.init.updateF c.changed.init) c.declsInit, withDecls (h.runtime.updateF c.changed.runtime) c.declsRuntime⟩

theorem DChanged.before_eq (c : DChanged) (h : H.Object) :
    c.before h = ⟨withDecls (h.init.update c.changed.init) c.declsInit,
      withDecls (h.runtime.update c.changed.runtime) c.declsRuntime⟩ := by
  simp only [DChanged.before, HSection.updateF_eq]

/-! ## Globals across a change of declarations -/

/-- The declarations `d` before a pass agree with the section `S` after it on the globals the section emits (`S.symbols`
    has the global's name): each such global before is one the section has (a pass may add globals: `const_data`),
    and encodes to the same bytes under the struct table before as under the one after (a global whose type names a
    widened struct would not).  Nothing is asked of a pass that changed no declarations, nor of a declared global with
    no symbol: `HSection.GlobalsRead` quantifies over the globals that have one, and `sym_addr` and `sym_size` of a name
    with none are stuck in H.  Such a global is a dead declaration (`const_data` leaves its `$const_region_K` behind: no
    symbol, no bytes, no reference after it; 22 `-O0` sidecars first refused at `evm_legalize` for one whose struct type
    is widened). -/
def globalsAgree (S : HSection) : Option Decls → Bool
  | none => true
  | some d => d.globals.all fun g => (S.symbols.lookup g.name).isNone ||
      (decide (g ∈ S.module.globals) &&
        decide (g.init.encode d.structs g.ty = g.init.encode S.module.structs g.ty))

/-- Both sections of `h` agree with the declarations before the pass on their globals. -/
def DChanged.globalsOk (c : DChanged) (h : H.Object) : Bool :=
  globalsAgree h.init c.declsInit && globalsAgree h.runtime c.declsRuntime

theorem globalsAgree_update (S : HSection) (fs : List HFunc) (d : Option Decls) :
    globalsAgree (S.update fs) d = globalsAgree S d := by
  cases d <;> rfl

/-- The code that reads each global of `S` at its symbol reads each global of the section with the declarations
    before the pass: the symbols are `S`'s, and each global before that has a symbol is among `S`'s and encodes as it did. -/
theorem globalsRead_withDecls {S : HSection} {d : Option Decls} (h : globalsAgree S d = true)
    {code : ByteArray} (hr : S.GlobalsRead code) : (withDecls S d).GlobalsRead code := by
  cases d with
  | none => exact hr
  | some d =>
    simp only [globalsAgree, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    intro g hgm off size hsym
    simp only [withDecls] at hgm
    have hns : (S.symbols.lookup g.name).isNone = false := by
      have hlu : S.symbols.lookup g.name = some (off, size) := hsym
      simp [hlu]
    obtain ⟨hgS, he⟩ := (h g hgm).resolve_left (by simp [hns])
    obtain ⟨hlt, bs, hbs, hsz, hread⟩ := hr g hgS off size hsym
    refine ⟨hlt, bs, ?_, hsz, hread⟩
    have := he
    simp only [encodeGlobal, withDecls] at hbs ⊢
    rw [this]
    exact hbs

/-- The code that reads the globals of `h` reads those of `c.before h`, when the declarations before agree. -/
theorem DChanged.globalsRead_before (c : DChanged) {h : H.Object} {rc ic : ByteArray}
    (hg : c.globalsOk h = true) (hr : h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic) :
    (c.before h).runtime.GlobalsRead rc ∧ (c.before h).init.GlobalsRead ic := by
  simp only [DChanged.globalsOk, Bool.and_eq_true] at hg
  rw [DChanged.before_eq]
  exact ⟨globalsRead_withDecls (S := h.runtime.update c.changed.runtime)
      (by rw [globalsAgree_update]; exact hg.2) hr.1,
    globalsRead_withDecls (S := h.init.update c.changed.init)
      (by rw [globalsAgree_update]; exact hg.1) hr.2⟩

/-! ## The record and its checks -/

/-- Passes 9 to 11, in the order the compiler runs them: what each changed, as it stood before the pass
    (`prune_funcs`: what it dropped), or why the reader could not say. -/
structure Rec where
  expandAbi : Slot Pre.Changed
  pruneFuncs : Slot Prune.Dropped
  evmLegalize : Slot DChanged
  deriving Repr

/-- The object just before `expand_abi`, from the object `h` just after `evm_legalize`. -/
def Rec.before (d : Rec) (h : H.Object) : H.Object :=
  d.expandAbi.apply Pre.Changed.before (d.pruneFuncs.apply Prune.Dropped.before (d.evmLegalize.apply DChanged.before h))

/-- `expand_abi` is accepted if, in each section of the object after the pass (the first argument), the functions
    it lists as they were before it, put back, are the section before the pass (`ExpandAbi.checkUpdate`). -/
def checkExpandAbi (h : H.Object) : Slot Pre.Changed → Bool
  | .step c => ExpandAbi.checkUpdate h c.init c.runtime
  | .unread _ => false

/-- `prune_funcs` is accepted if no function it dropped has the name of one the object after it has
    (`Prune.checkUpdate`). -/
def checkPruneFuncs (h : H.Object) : Slot Prune.Dropped → Bool
  | .step d => Prune.checkUpdate h d
  | .unread _ => false

/-- `evm_legalize` is accepted if the object after the pass is the legalization of the object before it
    (`EvmLeg.check` of `c.before h` and `h`, for an unchanged and for a widened struct table), and (what a
    changed table needs) the globals encode as before. -/
def checkEvmLegalize (h : H.Object) : Slot DChanged → Bool
  | .step c => EvmLeg.check (c.before h) h && c.globalsOk h
  | .unread _ => false

theorem checkExpandAbi_sound {h : H.Object} {c : Slot Pre.Changed} (hc : checkExpandAbi h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := by
  cases c with
  | step c =>
    show ObjRefines (Pre.Changed.before c h) h
    rw [Pre.Changed.before_eq]
    exact ExpandAbi.checkUpdate_sound hc
  | unread _ => simp [checkExpandAbi] at hc

theorem checkPruneFuncs_sound {h : H.Object} {c : Slot Prune.Dropped} (hc : checkPruneFuncs h c = true) :
    ObjRefines (c.apply Prune.Dropped.before h) h := by
  cases c with
  | step d => exact Prune.checkUpdate_sound hc
  | unread _ => simp [checkPruneFuncs] at hc

theorem checkEvmLegalize_sound {h : H.Object} {c : Slot DChanged} (hc : checkEvmLegalize h c = true) :
    ObjRefines (c.apply DChanged.before h) h := by
  cases c with
  | step c =>
    simp only [checkEvmLegalize, Bool.and_eq_true] at hc
    exact EvmLeg.check_sound hc.1
  | unread _ => simp [checkEvmLegalize] at hc

/-- The globals the code reads, read through a step (`GlobalsRead` of both sections of `h`). -/
def GlobalsReadBoth (h : H.Object) (rc ic : ByteArray) : Prop :=
  h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic

theorem checkExpandAbi_globalsRead {h : H.Object} {c : Slot Pre.Changed} {rc ic : ByteArray}
    (_hc : checkExpandAbi h c = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic := by
  cases c with
  | step c =>
    show GlobalsReadBoth (Pre.Changed.before c h) rc ic
    rw [Pre.Changed.before_eq]
    exact ExpandAbi.checkUpdate_globalsRead hr
  | unread _ => exact hr

theorem checkPruneFuncs_globalsRead {h : H.Object} {c : Slot Prune.Dropped} {rc ic : ByteArray}
    (_hc : checkPruneFuncs h c = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (c.apply Prune.Dropped.before h) rc ic := by
  cases c <;> exact hr

theorem checkEvmLegalize_globalsRead {h : H.Object} {c : Slot DChanged} {rc ic : ByteArray}
    (hc : checkEvmLegalize h c = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (c.apply DChanged.before h) rc ic := by
  cases c with
  | step c =>
    simp only [checkEvmLegalize, Bool.and_eq_true] at hc
    exact c.globalsRead_before hc.2 hr
  | unread _ => simp [checkEvmLegalize] at hc

/-- Each of the three steps is accepted by its checker, `h` being the object just after `evm_legalize`: the
    object after a step is the object before the next.  `check` is `checkWith` of the three checkers above. -/
def checkWith (ce : H.Object → Slot Pre.Changed → Bool) (cp : H.Object → Slot Prune.Dropped → Bool)
    (cv : H.Object → Slot DChanged → Bool) (d : Rec) (h : H.Object) : Bool :=
  let h₂ := d.evmLegalize.apply DChanged.before h
  let h₁ := d.pruneFuncs.apply Prune.Dropped.before h₂
  cv h d.evmLegalize && cp h₂ d.pruneFuncs && ce h₁ d.expandAbi

def check (d : Rec) (h : H.Object) : Bool := checkWith checkExpandAbi checkPruneFuncs checkEvmLegalize d h

/-- Any three checkers with the statements of `checkExpandAbi_sound`, `checkPruneFuncs_sound` and
    `checkEvmLegalize_sound` give a step. -/
theorem checkWith_sound
    {ce : H.Object → Slot Pre.Changed → Bool} {cp : H.Object → Slot Prune.Dropped → Bool}
    {cv : H.Object → Slot DChanged → Bool}
    (hce : ∀ {h c}, ce h c = true → ObjRefines (c.apply Pre.Changed.before h) h)
    (hcp : ∀ {h c}, cp h c = true → ObjRefines (c.apply Prune.Dropped.before h) h)
    (hcv : ∀ {h c}, cv h c = true → ObjRefines (c.apply DChanged.before h) h)
    {d : Rec} {h : H.Object} (hc : checkWith ce cp cv d h = true) : ObjRefines (d.before h) h := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨hv, hp⟩, he⟩ := hc
  exact (hce he).trans ((hcp hp).trans (hcv hv))

/-- The same for the globals the code reads. -/
theorem checkWith_globalsRead
    {ce : H.Object → Slot Pre.Changed → Bool} {cp : H.Object → Slot Prune.Dropped → Bool}
    {cv : H.Object → Slot DChanged → Bool}
    (hge : ∀ {h c rc ic}, ce h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply Pre.Changed.before h) rc ic)
    (hgp : ∀ {h c rc ic}, cp h c = true → GlobalsReadBoth h rc ic →
      GlobalsReadBoth (c.apply Prune.Dropped.before h) rc ic)
    (hgv : ∀ {h c rc ic}, cv h c = true → GlobalsReadBoth h rc ic → GlobalsReadBoth (c.apply DChanged.before h) rc ic)
    {d : Rec} {h : H.Object} {rc ic : ByteArray} (hc : checkWith ce cp cv d h = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (d.before h) rc ic := by
  simp only [checkWith, Bool.and_eq_true] at hc
  obtain ⟨⟨hv, hp⟩, he⟩ := hc
  exact hge he (hgp hp (hgv hv hr))

theorem check_sound {d : Rec} {h : H.Object} (hc : check d h = true) : ObjRefines (d.before h) h :=
  checkWith_sound checkExpandAbi_sound checkPruneFuncs_sound checkEvmLegalize_sound hc

theorem globalsRead_before {d : Rec} {h : H.Object} {rc ic : ByteArray} (hc : check d h = true)
    (hr : GlobalsReadBoth h rc ic) : GlobalsReadBoth (d.before h) rc ic :=
  checkWith_globalsRead checkExpandAbi_globalsRead checkPruneFuncs_globalsRead checkEvmLegalize_globalsRead hc hr

/-! ## Why a record is refused (a diagnostic) -/

/-- Why `checkExpandAbi h c` fails: the pass, the section and the reason (`ExpandAbi.whySec`: the first function
    refused and why). -/
def whyExpandAbi (h : H.Object) : Slot Pre.Changed → Option (String × String × String)
  | .step c =>
    ((ExpandAbi.whySec (h.init.update c.init) h.init).map fun r => ("expand_abi", "init", r)) <|>
      ((ExpandAbi.whySec (h.runtime.update c.runtime) h.runtime).map fun r => ("expand_abi", "runtime", r))
  | .unread r => some ("expand_abi", "", r)

/-- Why `checkPruneFuncs h c` fails. -/
def whyPruneFuncs (h : H.Object) : Slot Prune.Dropped → Option (String × String × String)
  | .step d => (Prune.whyUpdate h d).map fun (sec, r) => ("prune_funcs", sec, r)
  | .unread r => some ("prune_funcs", "", r)

/-- Why `checkEvmLegalize h c` fails: the pass, the section and the reason (`EvmLeg.secWhy`: the function refused,
    or `section`, and why), or the declarations before the pass disagree with the section's on the globals. -/
def whyEvmLegalize (h : H.Object) : Slot DChanged → Option (String × String × String)
  | .step c =>
    ((EvmLeg.secWhy (c.before h).init h.init).map fun (f, r) => ("evm_legalize", "init", s!"{f}: {r}")) <|>
      ((EvmLeg.secWhy (c.before h).runtime h.runtime).map fun (f, r) => ("evm_legalize", "runtime", s!"{f}: {r}")) <|>
      (if globalsAgree h.init c.declsInit then none
       else some ("evm_legalize", "init", "an emitted global (one with a symbol) does not encode as before under the declarations before the pass")) <|>
      (if globalsAgree h.runtime c.declsRuntime then none
       else some ("evm_legalize", "runtime", "an emitted global (one with a symbol) does not encode as before under the declarations before the pass"))
  | .unread r => some ("evm_legalize", "", r)

/-- Why each of the three steps is refused, in the order the compiler runs them, `h` being the object just after
    `evm_legalize`: for a refused step its name, the section and the reason, `none` for an accepted one. -/
def verdicts (d : Rec) (h : H.Object) : List (Option (String × String × String)) :=
  let h₂ := d.evmLegalize.apply DChanged.before h
  let h₁ := d.pruneFuncs.apply Prune.Dropped.before h₂
  [whyExpandAbi h₁ d.expandAbi, whyPruneFuncs h₂ d.pruneFuncs, whyEvmLegalize h d.evmLegalize]

/-- Why `check d h` fails: the first step whose checker refuses. -/
def why (d : Rec) (h : H.Object) : Option (String × String × String) := (verdicts d h).findSome? id

end Fe.Sonatina.Stage3.Place.Early.Head
