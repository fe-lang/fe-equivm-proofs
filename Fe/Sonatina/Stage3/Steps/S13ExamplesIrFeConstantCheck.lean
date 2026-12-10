import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeConstant

/-!
# FeConstant at `-O0`: `ir` fixture and kernel checks for `front` and `select`

Lightweight leaf elaborating `FeConstant.ir` and deciding `FeConstant.front_core` and
`FeConstant.select_check` without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

select_fixture FeConstant.ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json"
select_unoptimized FeConstant.irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json" like FeConstant.ir

/-- `ir` and `ir_unoptimized` of FeConstant are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FeConstant.irU_eq : FeConstant.irU = FeConstant.ir := rfl

/-- Pure front-end checks (`Early.Front.checkCore`) of FeConstant, accepted by the kernel. -/
theorem FeConstant.front_core :
    Early.Front.checkCore FeConstant.front (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) = true := by
  decide +kernel

/-- FeConstant's `constref` record has the 6 passes of the `constref_specialize` group. -/
theorem FeConstant.front_cr_len : FeConstant.front.constref.length = 6 := by decide +kernel

/-- All 6 `constref_specialize` passes of FeConstant are empty. -/
theorem FeConstant.front_cr_empty : Group.allEmpty FeConstant.front.constref = true := by decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FeConstant for the
entries of its object declaration, accepted by the kernel. -/
theorem FeConstant.select_check :
    Select.check FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
