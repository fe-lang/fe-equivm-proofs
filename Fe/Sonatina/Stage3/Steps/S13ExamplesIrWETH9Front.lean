import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-!
# WETH9 at `-O0`: kernel check for `front`

Lightweight leaf deciding the pure front-end checks of `WETH9.front` (`Early.Front.checkCore`)
without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The pure front-end checks (`Early.Front.checkCore`) of WETH9, accepted by the kernel. -/
theorem WETH9.front_core :
    Early.Front.checkCore WETH9.front (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))) = true := by
  decide +kernel

/-- WETH9's `constref` record has the 6 passes of the `constref_specialize` group. -/
theorem WETH9.front_cr_len : WETH9.front.constref.length = 6 := by decide +kernel

/-- All 6 `constref_specialize` passes of WETH9 are empty. -/
theorem WETH9.front_cr_empty : Group.allEmpty WETH9.front.constref = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
