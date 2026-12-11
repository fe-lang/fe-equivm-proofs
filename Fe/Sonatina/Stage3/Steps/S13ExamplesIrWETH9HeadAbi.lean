import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-!
# WETH9 at `-O0`: kernel checks for `prune_funcs` and `expand_abi`

Lightweight leaf deciding `WETH9.head_prune` and `WETH9.head_abi` without importing `Slice3g`,
`H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- `prune_funcs` of WETH9, accepted by the kernel. -/
theorem WETH9.head_prune :
    Early.Head.checkPruneFuncs
      (WETH9.head.evmLegalize.apply Early.Head.DChanged.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))
      WETH9.head.pruneFuncs = true := by
  decide +kernel

/-- `expand_abi` of WETH9, accepted by the kernel. -/
theorem WETH9.head_abi :
    Early.Head.checkExpandAbi
      (WETH9.head.pruneFuncs.apply Prune.Dropped.before
        (WETH9.head.evmLegalize.apply Early.Head.DChanged.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))))
      WETH9.head.expandAbi = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
