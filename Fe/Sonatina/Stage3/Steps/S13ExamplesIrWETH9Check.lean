import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9HeadAbi
import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9HeadEvmLeg
import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9HeadEvmRest

/-!
# WETH9 at `-O0`: kernel check for `head`

Lightweight assembly leaf combining `WETH9.head_evm_init`, `WETH9.head_evm_leg`,
`WETH9.head_evm_tail`, `WETH9.head_prune`, and `WETH9.head_abi` into `WETH9.head_check` without
importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of WETH9, accepted by the kernel. -/
theorem WETH9.head_check :
    Early.Head.check WETH9.head (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true :=
  Early.Head.check_of_parts
    (Early.Head.checkEvmLegalize_of_hops WETH9.head_evm_init WETH9.head_evm_leg WETH9.head_evm_tail)
    WETH9.head_prune WETH9.head_abi

end Fe.Sonatina.Stage3.Place.S13.Examples
