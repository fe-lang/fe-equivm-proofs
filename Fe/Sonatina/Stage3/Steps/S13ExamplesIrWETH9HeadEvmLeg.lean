import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9HeadEvmRest

/-!
# WETH9 at `-O0`: kernel check for runtime `evm_legalize` (`legSecWhy`)

Lightweight leaf deciding `WETH9.head_evm_leg` without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The `legSecWhy` hop of runtime `evm_legalize` on WETH9, accepted by the kernel. -/
theorem WETH9.head_evm_leg :
    Early.Head.checkEvmRunLeg (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))
      WETH9.head.evmLegalize = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
