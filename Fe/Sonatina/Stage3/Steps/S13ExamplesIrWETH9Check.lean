import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-!
# WETH9 at `-O0`: kernel check for `head`

Lightweight leaf deciding `WETH9.head_check` without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of WETH9, accepted by the kernel. -/
theorem WETH9.head_check :
    Early.Head.check WETH9.head (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
