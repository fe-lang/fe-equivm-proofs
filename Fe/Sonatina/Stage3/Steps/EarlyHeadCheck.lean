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

end Fe.Sonatina.Stage3.Place.Early.Head
