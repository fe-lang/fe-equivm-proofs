import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.Slice3a
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Prune
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.AdceHUpdate

/-!
# The last five early passes as steps (sidecar version 11, Slice 3c)

A sidecar of version 11 records sixteen passes of the EVM pipeline before the memory legalization
(`S13Read.lean`'s `EarlyRec`, as strings).  The last five run after `evm_legalize`, on IR that H reads:

| # | pass | checker |
|---|---|---|
| 12 | `evm_legalize_adce` | `Cfg.AdceH` (blocks kept) or `Cfg.AdceVia` (dead statements removed, then the empty `jump` blocks) |
| 13 | `evm_legalize_cfg_cleanup` | `Cfg.checkMerge` (`Merge.checkUpdate`) |
| 14 | `post_evm_legalize_cfg_cleanup` | `Cfg.checkTrimH` (`Trim.checkUpdate`) |
| 15 | `aggregate_cleanup` | nothing: accepted only if it changed no function |
| 16 | `post_validate_prune` | `Prune.checkUpdate`: the functions it dropped |

`Early.Rec` is, for these five, what `Pre.Rec` and `Mem.Rec` are for the passes after: what each changed
(`Pre.Changed`: the functions it lists, in the constructor section and in the runtime section, each as it
stood before the pass; the last, `Prune.Dropped`, the functions it dropped).  `Rec.before e h₀` is the
object before the first of them (the object just after `evm_legalize`), from the object `h₀` after the last
(the object before the memory legalization, `Mem.Rec.before`): the functions each step lists put back, last
step first.  `check e h₀` has a checker for each step, given the object after the step; `check_sound` is the
chain of their soundness lemmas, `ObjRefines (e.before h₀) h₀`.  The sections' declarations are the same
before and after each of the five (the reader rejects a record where a pass changes them), as is their
entry and symbols.

Every function of a section is a function of pass 13's step at `-O0` (`CfgCleanup` runs on all of them), so
`check` reads every function of the object, unlike the passes after, which list only what they changed: the
kernel cost is that of `Cfg.checkMerge` on the whole section, and the checkers that read a section by name
(`List.find?` on `HModule.funcs`) are the part to watch.
-/

namespace Fe.Sonatina.Stage3.Place.Early

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The five passes after `evm_legalize`, in the order the compiler runs them: what each changed, as it
    stood before the pass (`post_validate_prune`: what it dropped). -/
structure Rec where
  evmLegalizeAdce : Pre.Changed
  evmLegalizeCfgCleanup : Pre.Changed
  postEvmLegalizeCfgCleanup : Pre.Changed
  aggregateCleanup : Pre.Changed
  postValidatePrune : Prune.Dropped
  deriving Repr, DecidableEq

/-- No pass changed or dropped a function. -/
def Rec.isEmpty (e : Rec) : Bool :=
  e.evmLegalizeAdce.isEmpty && e.evmLegalizeCfgCleanup.isEmpty && e.postEvmLegalizeCfgCleanup.isEmpty &&
    e.aggregateCleanup.isEmpty && e.postValidatePrune.isEmpty

/-- The object just after `evm_legalize`, from the object `h₀` before the memory legalization. -/
def Rec.before (e : Rec) (h₀ : H.Object) : H.Object :=
  e.evmLegalizeAdce.before (e.evmLegalizeCfgCleanup.before (e.postEvmLegalizeCfgCleanup.before
    (e.aggregateCleanup.before (e.postValidatePrune.before h₀))))

/-- A function pair of `evm_legalize_adce`: the dead code check where the blocks are the same in
    number, and with the removal of the empty blocks it leaves where they are not. -/
def adcePair (S : HSection) (f f' : HFunc) : Bool :=
  if f'.blocks.length == f.blocks.length then Cfg.AdceH.checkFunc S.module.structs f f'
  else Cfg.AdceVia.checkFunc S.module.structs f f'

/-- `evm_legalize_adce` is accepted if each function it lists, as it was before the pass, is the
    function of its name in the object after it (the first argument) or that function is its dead code
    elimination, perhaps with the empty blocks removed. -/
def checkAdce (h : H.Object) (c : Pre.Changed) : Bool :=
  PairStep.checkUpdateWith adcePair h c.init c.runtime

/-- `evm_legalize_cfg_cleanup` is accepted if each function it lists is the function of its name in
    the object after it or that function has blocks merged and forwarding blocks removed
    (`Merge.checkUpdate`). -/
def checkCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Merge.checkUpdate h c.init c.runtime

/-- `post_evm_legalize_cfg_cleanup` is accepted if each function it lists is the function of its name in
    the object after it or that function is cut after a call that never returns (`Trim.checkUpdate`). -/
def checkPostCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Trim.checkUpdate h c.init c.runtime

/-- `aggregate_cleanup` is accepted only if it changed no function (it changes none at `-O0`).  The
    first argument is the object after the pass. -/
def checkAggregateCleanup (_h : H.Object) (c : Pre.Changed) : Bool := c.isEmpty

/-- `post_validate_prune` is accepted if no function it dropped has the name of one the object after it
    has (`Prune.checkUpdate`). -/
def checkPrune (h : H.Object) (d : Prune.Dropped) : Bool := Prune.checkUpdate h d

/-- Each of the five steps is accepted, `h₀` being the object before the memory legalization: the
    object after a step is the object before the next. -/
def check (e : Rec) (h₀ : H.Object) : Bool :=
  let h₄ := e.postValidatePrune.before h₀
  let h₃ := e.aggregateCleanup.before h₄
  let h₂ := e.postEvmLegalizeCfgCleanup.before h₃
  let h₁ := e.evmLegalizeCfgCleanup.before h₂
  checkAdce h₁ e.evmLegalizeAdce && checkCfgCleanup h₂ e.evmLegalizeCfgCleanup &&
    checkPostCfgCleanup h₃ e.postEvmLegalizeCfgCleanup && checkAggregateCleanup h₄ e.aggregateCleanup &&
    checkPrune h₀ e.postValidatePrune

/-- A record with no step is accepted whatever the object is, without reading it. -/
theorem check_empty (h₀ : H.Object) :
    check ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩⟩ h₀ = true := rfl

/-! ## Soundness -/

theorem adcePair_sound {S : HSection} {f f' : HFunc} (hc : adcePair S f f' = true) (I : Ethereum.ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f' f := by
  unfold adcePair at hc
  split at hc
  · exact Cfg.AdceH.checkFunc_sound hc S.ctx I rfl
  · exact Cfg.AdceVia.checkFunc_sound hc S.ctx I rfl

theorem checkAdce_sound {h : H.Object} {c : Pre.Changed} (hc : checkAdce h c = true) :
    ObjRefines (c.before h) h :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => adcePair_sound hc I) hc

theorem checkCfgCleanup_sound {h : H.Object} {c : Pre.Changed} (hc : checkCfgCleanup h c = true) :
    ObjRefines (c.before h) h :=
  Merge.checkUpdate_sound hc

theorem checkPostCfgCleanup_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkPostCfgCleanup h c = true) : ObjRefines (c.before h) h :=
  Trim.checkUpdate_sound hc

theorem checkAggregateCleanup_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkAggregateCleanup h c = true) : ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_of_isEmpty hc]
  exact ObjRefines.refl h

theorem checkPrune_sound {h : H.Object} {d : Prune.Dropped} (hc : checkPrune h d = true) :
    ObjRefines (d.before h) h :=
  Prune.checkUpdate_sound hc

/-- An accepted record is a step: every run of `h₀`'s runtime and constructor, `h₀` being the object before
    the memory legalization, is matched by a run of the object just after `evm_legalize`. -/
theorem check_sound {e : Rec} {h₀ : H.Object} (hc : check e h₀ = true) :
    ObjRefines (e.before h₀) h₀ := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hc
  exact (checkAdce_sound h₁).trans ((checkCfgCleanup_sound h₂).trans
    ((checkPostCfgCleanup_sound h₃).trans ((checkAggregateCleanup_sound h₄).trans
      (checkPrune_sound h₅))))

/-- A record with no step leaves the object as it was. -/
theorem Rec.before_of_isEmpty {e : Rec} (he : e.isEmpty = true) (h₀ : H.Object) : e.before h₀ = h₀ := by
  simp only [Rec.isEmpty, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := he
  simp only [Rec.before, Pre.Changed.before_of_isEmpty h₁, Pre.Changed.before_of_isEmpty h₂,
    Pre.Changed.before_of_isEmpty h₃, Pre.Changed.before_of_isEmpty h₄,
    Prune.Dropped.before_of_isEmpty h₅]

/-- The code reads each global of `h₀`'s sections at its symbol, so it does those of `e.before h₀`:
    putting functions back and adding dropped ones keeps the globals, struct types and symbols. -/
theorem globalsRead_before (e : Rec) {h₀ : H.Object} {rc ic : ByteArray}
    (hr : h₀.runtime.GlobalsRead rc ∧ h₀.init.GlobalsRead ic) :
    (e.before h₀).runtime.GlobalsRead rc ∧ (e.before h₀).init.GlobalsRead ic := hr

/-! ## Why a record is refused (a diagnostic) -/

/-- Why `adcePair` refuses a pair, by which checker. -/
def whyAdceSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else if f'.blocks.length == f.blocks.length then
        (Cfg.AdceH.whyFunc S'.module.structs f f').map fun d => s!"{f.name}: {d}"
      else (AdceVia.whyFunc S'.module.structs f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkAdce h c` fails: the section and the reason of the first pair refused. -/
def whyAdce (h : H.Object) (c : Pre.Changed) : Option (String × String) :=
  ((whyAdceSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyAdceSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- Why `checkAggregateCleanup` refuses: the first function the step lists (it accepts none). -/
def whyAggregateCleanup (c : Pre.Changed) : Option (String × String) :=
  (c.init.head?.map fun f => ("init", s!"{f.name}: a function the pass changed (none is accepted)")) <|>
    (c.runtime.head?.map fun f => ("runtime", s!"{f.name}: a function the pass changed (none is accepted)"))

/-- Why each of the five steps is refused, in the order the compiler runs them, `h₀` being the object before
    the memory legalization: for a step whose checker refuses, its name, the section and the reason (the
    first function it lists whose pair the checker refuses, with the checker's reason); `none` for an
    accepted step.  The steps are checked each on its own, from the object after it. -/
def verdicts (e : Rec) (h₀ : H.Object) : List (Option (String × String × String)) :=
  let h₄ := e.postValidatePrune.before h₀
  let h₃ := e.aggregateCleanup.before h₄
  let h₂ := e.postEvmLegalizeCfgCleanup.before h₃
  let h₁ := e.evmLegalizeCfgCleanup.before h₂
  [(whyAdce h₁ e.evmLegalizeAdce).map fun (sec, d) => ("evm_legalize_adce", sec, d),
    (Merge.whyUpdate h₂ e.evmLegalizeCfgCleanup.init e.evmLegalizeCfgCleanup.runtime).map
      fun (sec, d) => ("evm_legalize_cfg_cleanup", sec, d),
    (Trim.whyUpdate h₃ e.postEvmLegalizeCfgCleanup.init e.postEvmLegalizeCfgCleanup.runtime).map
      fun (sec, d) => ("post_evm_legalize_cfg_cleanup", sec, d),
    (whyAggregateCleanup e.aggregateCleanup).map fun (sec, d) => ("aggregate_cleanup", sec, d),
    (Prune.whyUpdate h₀ e.postValidatePrune).map fun (sec, d) => ("post_validate_prune", sec, d)]

/-- Why `check e h₀` fails: the first step whose checker refuses (`verdicts`). -/
def why (e : Rec) (h₀ : H.Object) : Option (String × String × String) :=
  (verdicts e h₀).findSome? id

end Fe.Sonatina.Stage3.Place.Early
