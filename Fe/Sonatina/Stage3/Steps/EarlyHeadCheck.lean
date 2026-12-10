import Fe.Sonatina.Stage3.Steps.EvmLegSecCheck
import Fe.Sonatina.Stage3.Steps.ExpandAbi
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Early.Head pure checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/EarlyHead.lean` so generated
`HeadCheck` leaf modules run without importing `Early` / `EvmLegSec` / `ExpandAbiSound` /
`H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Head

open Fe.Sonatina Fe.Sonatina.H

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

/-- Each of the three steps is accepted by its checker, `h` being the object just after `evm_legalize`: the
    object after a step is the object before the next.  `check` is `checkWith` of the three checkers above. -/
def checkWith (ce : H.Object → Slot Pre.Changed → Bool) (cp : H.Object → Slot Prune.Dropped → Bool)
    (cv : H.Object → Slot DChanged → Bool) (d : Rec) (h : H.Object) : Bool :=
  let h₂ := d.evmLegalize.apply DChanged.before h
  let h₁ := d.pruneFuncs.apply Prune.Dropped.before h₂
  cv h d.evmLegalize && cp h₂ d.pruneFuncs && ce h₁ d.expandAbi

/-- Check passes 9 to 11 (`expand_abi`, `prune_funcs`, `evm_legalize`) against `h`. -/
def check (d : Rec) (h : H.Object) : Bool := checkWith checkExpandAbi checkPruneFuncs checkEvmLegalize d h

/-- Assemble `Early.Head.check` from its three per-pass check results. -/
theorem check_of_parts {d : Rec} {h : H.Object}
    (hv : checkEvmLegalize h d.evmLegalize = true)
    (hp : checkPruneFuncs (d.evmLegalize.apply DChanged.before h) d.pruneFuncs = true)
    (he : checkExpandAbi (d.pruneFuncs.apply Prune.Dropped.before (d.evmLegalize.apply DChanged.before h)) d.expandAbi = true) :
    check d h = true := by
  simp only [check, checkWith, hv, hp, he, Bool.and_self]

/-- Check the `init` section and `globalsOk` of an `evm_legalize` slot. -/
def checkEvmInit (h : H.Object) : Slot DChanged → Bool
  | .step c => EvmLeg.secCheck (c.before h).init h.init && c.globalsOk h
  | .unread _ => false

/-- Check the `legSecWhy` hop of the `runtime` section of an `evm_legalize` slot. -/
def checkEvmRunLeg (h : H.Object) : Slot DChanged → Bool
  | .step c =>
    let S := (c.before h).runtime
    let S' := h.runtime
    (EvmLeg.legSecWhy S (EvmLeg.foldSec S (CodeLoad.unfoldSec S S'))).isNone
  | .unread _ => false

/-- Check the `FoldConst` and `CodeLoad` hops of the `runtime` section of an `evm_legalize` slot. -/
def checkEvmRunTail (h : H.Object) : Slot DChanged → Bool
  | .step c =>
    let S := (c.before h).runtime
    let S' := h.runtime
    let S₂ := CodeLoad.unfoldSec S S'
    (FoldConst.secWhy (EvmLeg.foldSec S S₂) S₂).isNone && (CodeLoad.secWhy S₂ S').isNone
  | .unread _ => false

/-- Assemble `checkEvmLegalize` from its init/globals check and the runtime `legSecWhy` and tail hops. -/
theorem checkEvmLegalize_of_hops {h : H.Object} {s : Slot DChanged}
    (hi : checkEvmInit h s = true) (hl : checkEvmRunLeg h s = true) (ht : checkEvmRunTail h s = true) :
    checkEvmLegalize h s = true := by
  cases s with
  | unread _ => cases hi
  | step c =>
    simp only [checkEvmInit, checkEvmRunLeg, checkEvmRunTail, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi hl ht
    have hr : EvmLeg.secCheck (c.before h).runtime h.runtime = true :=
      EvmLeg.secCheck_of_hops hl ht.1 ht.2
    simp only [checkEvmLegalize, EvmLeg.check, hi.1, hi.2, hr, Bool.and_self]

end Fe.Sonatina.Stage3.Place.Early.Head
