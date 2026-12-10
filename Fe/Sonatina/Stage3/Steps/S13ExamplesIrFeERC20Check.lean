import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeERC20

/-!
# FeERC20 at `-O0`: `ir` fixture and kernel checks for `front` and `select`

Lightweight leaf elaborating `FeERC20.ir` and deciding `FeERC20.front_core` and
`FeERC20.select_check` without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

select_fixture FeERC20.ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"
select_unoptimized FeERC20.irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json" like FeERC20.ir

/-- `ir` and `ir_unoptimized` of FeERC20 are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FeERC20.irU_eq : FeERC20.irU = FeERC20.ir := rfl

/-- Pure front-end checks (`Early.Front.checkCore`) of FeERC20, accepted by the kernel. -/
theorem FeERC20.front_core :
    Early.Front.checkCore FeERC20.front (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) = true := by
  decide +kernel

/-- FeERC20's `constref` record has the 6 passes of the `constref_specialize` group. -/
theorem FeERC20.front_cr_len : FeERC20.front.constref.length = 6 := by decide +kernel

/-- All 6 `constref_specialize` passes of FeERC20 are empty. -/
theorem FeERC20.front_cr_empty : Group.allEmpty FeERC20.front.constref = true := by decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FeERC20 for the
entries of its object declaration, accepted by the kernel. -/
theorem FeERC20.select_check :
    Select.check FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
