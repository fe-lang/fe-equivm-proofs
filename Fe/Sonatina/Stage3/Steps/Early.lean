import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.Slice3a
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Prune
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.AdceHUpdate

/-!
# The early passes after `evm_legalize` as steps (sidecar version 12, Slice 3c)

A sidecar of version 12 records seventy-one passes before the section's `source_ir` (`S13Read.lean`).  The passes after
`evm_legalize` and before the memory legalization (places 16 to 40) run on IR that H reads:

| places | pass | step | checker |
|---|---|---|---|
| 16 | `evm_legalize_adce` | one `Pre.Changed` per dead-code round | `Cfg.AdceNorm` (`checkAdce`: dead statements, phis and `alloca`s, collapsed branches, empty blocks), each round on its own |
| 17 | `evm_legalize_cfg_cleanup` | `Pre.Changed` | `Cfg.checkMerge` (`Merge.checkUpdate`) |
| 18 | `post_evm_legalize_cfg_cleanup` | `Pre.Changed` | `Cfg.checkTrimH` (`Trim.checkUpdate`) |
| 19 to 39 | the aggregate cleanup (`Group.aggregatePasses`, 21 passes) | one `Group.Step` per pass | a checker per step kind (`Group.aggregatePasses`): `AdceNorm` for the dead code, `Merge` for the blocks, none for the others |
| 40 | `post_validate_prune` | `Prune.Dropped` | `Prune.checkUpdate`: the functions it dropped |

`Early.Rec` is, for these, what `Pre.Rec` and `Mem.Rec` are for the passes after: what each changed
(`Pre.Changed`: the functions it lists, in the constructor section and in the runtime section, each as it
stood before the pass; the last, `Prune.Dropped`, the functions it dropped).  **The dead code elimination records one step
per round** (a function a later round changes again is listed again, as it stood before that round): `evmLegalizeAdce` is
the list of the rounds' `Pre.Changed`, first round first, `roundsBefore` the object before the first, and `checkRounds`
asks `AdceNorm` of each round, given the object after it, so that the rounds compose by transitivity
(`checkRounds_sound`).  The `finite_loops` facts a round carries are read, counted and not used: a round that removes a
loop is refused by `AdceNorm` whatever the facts say (`ACtx.loopBypass`), and what the checker would need to accept it is a
termination proof from the fact (a certificate for the loop's induction variable: `Cfg/AdceNorm.lean`).  `Rec.before e h₀`
is the object before the first pass (the object just after `evm_legalize`), from the object `h₀` after the last (the
object before the memory legalization, `Mem.Rec.before`): the functions each step lists put back, last step first.
`check e h₀` has a checker for each step, given the object after the step; `check_sound` is the chain of their soundness
lemmas, `ObjRefines (e.before h₀) h₀`.  The sections' declarations are the same before and after each of them (the reader
turns a pass that changes them into an unread step), as is their entry and symbols.

Every function of a section is a function of pass 17's step at `-O0` (`CfgCleanup` runs on all of them), so
`check` reads every function of the object, unlike the passes after, which list only what they changed: the
kernel cost is that of `Cfg.checkMerge` on the whole section, and the checkers that read a section by name
(`List.find?` on `HModule.funcs`) are the part to watch.
-/

namespace Fe.Sonatina.Stage3.Place.Early

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The passes after `evm_legalize`, in the order the compiler runs them: what each changed, as it
    stood before the pass (`post_validate_prune`: what it dropped).  The dead code elimination has a step per round, the
    aggregate cleanup one per pass of `Group.aggregatePasses`. -/
structure Rec where
  evmLegalizeAdce : List Pre.Changed
  evmLegalizeCfgCleanup : Pre.Changed
  postEvmLegalizeCfgCleanup : Pre.Changed
  aggregateCleanup : List Group.Step
  postValidatePrune : Prune.Dropped
  deriving Repr, DecidableEq

/-- The object before the first round of the dead code elimination, from the object `h` after the last. -/
def roundsBefore : List Pre.Changed → H.Object → H.Object
  | [], h => h
  | c :: cs, h => c.before (roundsBefore cs h)

/-- No pass changed or dropped a function. -/
def Rec.isEmpty (e : Rec) : Bool :=
  e.evmLegalizeAdce.all Pre.Changed.isEmpty && e.evmLegalizeCfgCleanup.isEmpty &&
    e.postEvmLegalizeCfgCleanup.isEmpty && Group.allEmpty e.aggregateCleanup && e.postValidatePrune.isEmpty

/-- The object just after `evm_legalize`, from the object `h₀` before the memory legalization. -/
def Rec.before (e : Rec) (h₀ : H.Object) : H.Object :=
  roundsBefore e.evmLegalizeAdce (e.evmLegalizeCfgCleanup.before (e.postEvmLegalizeCfgCleanup.before
    (Group.before e.aggregateCleanup (e.postValidatePrune.before h₀))))

/-- `evm_legalize_adce` is accepted if each function it lists, as it was before the pass, is the
    function of its name in the object after it (the first argument) or that function is the pass's
    output for it: dead statements, phis and `alloca`s removed, the blocks they empty removed, the
    branches that lead to one block made jumps (`AdceNorm.checkUpdate`). -/
def checkAdce (h : H.Object) (c : Pre.Changed) : Bool := AdceNorm.checkUpdate h c.init c.runtime

/-- `evm_legalize_cfg_cleanup` is accepted if each function it lists is the function of its name in
    the object after it or that function has blocks merged and forwarding blocks removed
    (`Merge.checkUpdate`). -/
def checkCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Merge.checkUpdate h c.init c.runtime

/-- `post_evm_legalize_cfg_cleanup` is accepted if each function it lists is the function of its name in
    the object after it or that function is cut after a call that never returns (`Trim.checkUpdate`). -/
def checkPostCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Trim.checkUpdate h c.init c.runtime

/-- Each round of `evm_legalize_adce` is accepted by `checkAdce`, given the object after it: the object after a round is
    the object before the next. -/
def checkRounds : List Pre.Changed → H.Object → Bool
  | [], _ => true
  | c :: cs, h => checkAdce (roundsBefore cs h) c && checkRounds cs h

/-- `post_validate_prune` is accepted if no function it dropped has the name of one the object after it
    has (`Prune.checkUpdate`). -/
def checkPrune (h : H.Object) (d : Prune.Dropped) : Bool := Prune.checkUpdate h d

/-- Each step is accepted, `h₀` being the object before the memory legalization: the object after a step is the
    object before the next. -/
def check (e : Rec) (h₀ : H.Object) : Bool :=
  let h₄ := e.postValidatePrune.before h₀
  let h₃ := Group.before e.aggregateCleanup h₄
  let h₂ := e.postEvmLegalizeCfgCleanup.before h₃
  let h₁ := e.evmLegalizeCfgCleanup.before h₂
  checkRounds e.evmLegalizeAdce h₁ && checkCfgCleanup h₂ e.evmLegalizeCfgCleanup &&
    checkPostCfgCleanup h₃ e.postEvmLegalizeCfgCleanup && Group.check Group.aggregatePasses e.aggregateCleanup h₄ &&
    checkPrune h₀ e.postValidatePrune

/-- A record with no step is accepted whatever the object is, without reading it. -/
theorem check_empty (h₀ : H.Object) :
    check ⟨[], ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.aggregatePasses, ⟨[], []⟩⟩ h₀ = true := rfl

/-! ## Soundness -/

theorem checkAdce_sound {h : H.Object} {c : Pre.Changed} (hc : checkAdce h c = true) :
    ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact AdceNorm.checkUpdate_sound hc

theorem checkCfgCleanup_sound {h : H.Object} {c : Pre.Changed} (hc : checkCfgCleanup h c = true) :
    ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact Merge.checkUpdate_sound hc

theorem checkPostCfgCleanup_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkPostCfgCleanup h c = true) : ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact Trim.checkUpdate_sound hc

/-- The rounds compose: every round accepted gives the object before the first round refines the object after the last. -/
theorem checkRounds_sound : ∀ {cs : List Pre.Changed} {h : H.Object},
    checkRounds cs h = true → ObjRefines (roundsBefore cs h) h
  | [], h, _ => ObjRefines.refl h
  | c :: cs, h, hc => by
    simp only [checkRounds, Bool.and_eq_true] at hc
    exact (checkAdce_sound hc.1).trans (checkRounds_sound hc.2)

theorem checkPrune_sound {h : H.Object} {d : Prune.Dropped} (hc : checkPrune h d = true) :
    ObjRefines (d.before h) h :=
  Prune.checkUpdate_sound hc

/-- An accepted record is a step: every run of `h₀`'s runtime and constructor, `h₀` being the object before
    the memory legalization, is matched by a run of the object just after `evm_legalize`. -/
theorem check_sound (rc ic : ByteArray) {e : Rec} {h₀ : H.Object} (hc : check e h₀ = true) :
    ObjRefinesQ rc ic (e.before h₀) h₀ := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  exact (checkRounds_sound h₁).toIf.trans ((checkCfgCleanup_sound h₂).toIf.trans
    ((checkPostCfgCleanup_sound h₃).toIf.trans ((Group.check_sound rc ic h₄).trans
      (checkPrune_sound h₅).toIf)))

/-- A record with no step leaves the object as it was. -/
theorem Rec.before_of_isEmpty {e : Rec} (he : e.isEmpty = true) (h₀ : H.Object) : e.before h₀ = h₀ := by
  simp only [Rec.isEmpty, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := he
  have hr : ∀ cs : List Pre.Changed, (cs.all Pre.Changed.isEmpty = true) → ∀ h, roundsBefore cs h = h := by
    intro cs
    induction cs with
    | nil => intro _ h; rfl
    | cons c cs ih =>
      intro hcs h
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      simp only [roundsBefore, ih hcs.2, Pre.Changed.before_of_isEmpty hcs.1]
  simp only [Rec.before, hr _ h₁, Pre.Changed.before_of_isEmpty h₂, Pre.Changed.before_of_isEmpty h₃,
    Group.before_of_allEmpty h₄, Prune.Dropped.before_of_isEmpty h₅]

/-- The code reads each global of `h₀`'s sections at its symbol, so it does those of `e.before h₀`:
    putting functions back and adding dropped ones keeps the globals, struct types and symbols. -/
theorem globalsRead_before (e : Rec) {h₀ : H.Object} {rc ic : ByteArray}
    (hr : h₀.runtime.GlobalsRead rc ∧ h₀.init.GlobalsRead ic) :
    (e.before h₀).runtime.GlobalsRead rc ∧ (e.before h₀).init.GlobalsRead ic := by
  have hrounds : ∀ (cs : List Pre.Changed) {h : H.Object}, Head.GlobalsReadBoth h rc ic →
      Head.GlobalsReadBoth (roundsBefore cs h) rc ic := by
    intro cs
    induction cs with
    | nil => exact id
    | cons c cs ih => exact fun hh => ih hh
  exact hrounds e.evmLegalizeAdce (Group.globalsRead_before e.aggregateCleanup (h := e.postValidatePrune.before h₀) hr)

/-! ## Why a record is refused (a diagnostic) -/

/-- Why `AdceNorm.checkFunc` refuses a pair. -/
def whyAdceSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (AdceNorm.whyFunc S'.module.structs S'.module.globals f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkAdce h c` fails: the section and the reason of the first pair refused. -/
def whyAdce (h : H.Object) (c : Pre.Changed) : Option (String × String) :=
  ((whyAdceSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyAdceSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- Why each round of `evm_legalize_adce` is refused, in order, given the object after the last: the section and the
    reason of the first pair refused (`none` for an accepted round). -/
def whyRounds : List Pre.Changed → H.Object → List (Option (String × String))
  | [], _ => []
  | c :: cs, h => whyAdce (roundsBefore cs h) c :: whyRounds cs h

/-- Why each step is refused, in the order the compiler runs them, `h₀` being the object before
    the memory legalization: for a step whose checker refuses, its name, the section and the reason (the
    first function it lists whose pair the checker refuses, with the checker's reason); `none` for an
    accepted step.  The dead code elimination has an entry per round, the aggregate cleanup one per pass
    (`Group.verdicts`).  The steps are checked each on its own, from the object after it. -/
def verdicts (e : Rec) (h₀ : H.Object) : List (Option (String × String × String)) :=
  let h₄ := e.postValidatePrune.before h₀
  let h₃ := Group.before e.aggregateCleanup h₄
  let h₂ := e.postEvmLegalizeCfgCleanup.before h₃
  let h₁ := e.evmLegalizeCfgCleanup.before h₂
  (whyRounds e.evmLegalizeAdce h₁).map (fun r => r.map fun (sec, d) => ("evm_legalize_adce", sec, d)) ++
    [(Merge.whyUpdate h₂ e.evmLegalizeCfgCleanup.init e.evmLegalizeCfgCleanup.runtime).map
        fun (sec, d) => ("evm_legalize_cfg_cleanup", sec, d),
      (Trim.whyUpdate h₃ e.postEvmLegalizeCfgCleanup.init e.postEvmLegalizeCfgCleanup.runtime).map
        fun (sec, d) => ("post_evm_legalize_cfg_cleanup", sec, d)] ++
    Group.verdicts Group.aggregatePasses e.aggregateCleanup h₄ ++
    [(Prune.whyUpdate h₀ e.postValidatePrune).map fun (sec, d) => ("post_validate_prune", sec, d)]

/-- Why `check e h₀` fails: the first step whose checker refuses (`verdicts`). -/
def why (e : Rec) (h₀ : H.Object) : Option (String × String × String) :=
  (verdicts e h₀).findSome? id

end Fe.Sonatina.Stage3.Place.Early
