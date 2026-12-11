import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesMultiTokenFixture

/-!
# MultiToken at `-O0`: kernel checks for `front` and `select`

Lightweight leaf deciding MultiToken's `Early.Front.checkCore` and `Select.check` without
importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- Pure front-end checks (`Early.Front.checkCore`) of MultiToken, accepted by the kernel. -/
theorem MultiToken.front_core :
    Early.Front.checkCore MultiToken.front (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before)))) = true := by
  decide +kernel

/-- MultiToken's `constref` record has the 6 passes of the `constref_specialize` group. -/
theorem MultiToken.front_cr_len : MultiToken.front.constref.length = 6 := by decide +kernel

/-- All 6 `constref_specialize` passes of MultiToken are empty. -/
theorem MultiToken.front_cr_empty : Group.allEmpty MultiToken.front.constref = true := by decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of MultiToken for the entries of
its object declaration, accepted by the kernel. -/
theorem MultiToken.select_check :
    Select.check MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
