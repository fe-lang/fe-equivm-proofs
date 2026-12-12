import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9HeadAbi

/-!
# WETH9 at `-O0`: kernel checks for `evm_legalize` init, globals, and runtime tail hops

Lightweight leaf deciding `WETH9.head_evm_init` and `WETH9.head_evm_tail` without importing
`Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The `init` section and `globalsOk` check of `evm_legalize` on WETH9, accepted by the kernel. -/
theorem WETH9.head_evm_init :
    Early.Head.checkEvmInit (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))
      WETH9.head.evmLegalize = true := by
  decide +kernel

/-- The `FoldConst` and `CodeLoad` hops of runtime `evm_legalize` on WETH9, accepted by the kernel. -/
theorem WETH9.head_evm_tail :
    Early.Head.checkEvmRunTail (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))
      WETH9.head.evmLegalize = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
