import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesMultiTokenFixture

/-!
# MultiToken at `-O0`: kernel check for `head`

Lightweight leaf deciding `MultiToken.head_check` without importing `Slice3g`, `H.Sem`, or
`Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of MultiToken, accepted by the kernel. -/
theorem MultiToken.head_check :
    Early.Head.check MultiToken.head (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
