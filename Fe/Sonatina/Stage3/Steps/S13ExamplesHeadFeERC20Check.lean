import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeERC20

/-!
# FeERC20 at `-O0`: kernel check for `head`

Lightweight leaf deciding `FeERC20.head_check` without importing `Slice3d`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The three early passes before `evm_legalize_adce` of FeERC20, accepted by the kernel: `expand_abi`
(`ExpandAbi.checkUpdate`), `prune_funcs` (`Prune.checkUpdate`) and `evm_legalize` (`EvmLeg.check` of the object
before it and the object after it, and the frame's `globalsOk`). -/
theorem FeERC20.head_check :
    Early.Head.check FeERC20.head (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
