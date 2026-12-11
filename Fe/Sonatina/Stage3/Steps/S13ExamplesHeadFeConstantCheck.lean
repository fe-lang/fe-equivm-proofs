import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeConstant

/-!
# FeConstant at `-O0`: kernel check for `head`

Lightweight leaf deciding `FeConstant.head_check` without importing `Slice3d`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The three early passes before `evm_legalize_adce` of FeConstant, accepted by the kernel: `expand_abi`
(`ExpandAbi.checkUpdate`), `prune_funcs` (`Prune.checkUpdate`) and `evm_legalize` (`EvmLeg.check` of the object
before it and the object after it, and the frame's `globalsOk`). -/
theorem FeConstant.head_check :
    Early.Head.check FeConstant.head (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
