import Fe.Sonatina.Stage3.Steps.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.MergeCheck
import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.TrimCheck

/-!
# Early post-legalization (`Early`) pure core checker

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Early.lean`. When
`aggregateCleanup` is empty (as in `-O0` sidecars), `Early.checkCore` checks all four
non-group passes without importing `Group.lean` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Early

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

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

/-- Pure core check of the four non-group passes of `Early` (`evm_legalize_adce`,
    `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`, `post_validate_prune`),
    omitting `Group.check Group.aggregatePasses` so leaf proof files do not import
    `Group.lean` when `aggregateCleanup` is empty. -/
def checkCore (e : Rec) (h₀ : H.Object) : Bool :=
  let h₄ := e.postValidatePrune.before h₀
  let h₃ := Group.before e.aggregateCleanup h₄
  let h₂ := e.postEvmLegalizeCfgCleanup.before h₃
  let h₁ := e.evmLegalizeCfgCleanup.before h₂
  checkRounds e.evmLegalizeAdce h₁ && checkCfgCleanup h₂ e.evmLegalizeCfgCleanup &&
    checkPostCfgCleanup h₃ e.postEvmLegalizeCfgCleanup && checkPrune h₀ e.postValidatePrune

end Fe.Sonatina.Stage3.Place.Early
