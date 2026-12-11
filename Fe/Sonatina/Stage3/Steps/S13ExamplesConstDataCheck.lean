import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck
import Fe.Sonatina.Stage3.Steps.EarlyCheck
import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck
import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Place.ExamplesConstDataFixture
import Fe.Sonatina.Stage3.Steps.S13ExamplesConstDataFixture

/-!
# FieldProj at `-O0`: kernel checks for `pre` through `select`

Lightweight leaf deciding FieldProj's S13, `pre`, `mem`, `early`, `head`, `front`, and `select`
checks without importing `Slice3g`, `H.Sem`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The four early passes of FieldProj are accepted (every one empty). -/
theorem FieldProj.pre_check : Pre.check FieldProj.pre FieldProj.before = true := by
  decide +kernel

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13 fixture's). -/
theorem FieldProj.s13_check_h : check FieldProj.before _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.h = true := by
  decide +kernel

/-- Core memory legalization checks (`Mem.checkCore`) of FieldProj, accepted by the kernel. -/
theorem FieldProj.mem_core : Mem.checkCore FieldProj.mem (FieldProj.pre.before FieldProj.before) = true := by
  decide +kernel

/-- FieldProj's `rawMemoryCleanup` group has length 22. -/
theorem FieldProj.mem_raw_len : FieldProj.mem.rawMemoryCleanup.length = 22 := by decide +kernel

/-- All 22 `rawMemoryCleanup` passes of FieldProj are empty. -/
theorem FieldProj.mem_raw_empty : Group.allEmpty FieldProj.mem.rawMemoryCleanup = true := by decide +kernel

/-- Core early pass checks (`Early.checkCore`) of FieldProj, accepted by the kernel. -/
theorem FieldProj.early_core :
    Early.checkCore FieldProj.early (FieldProj.mem.before (FieldProj.pre.before FieldProj.before)) = true := by
  decide +kernel

/-- FieldProj's `aggregateCleanup` group has length 21. -/
theorem FieldProj.early_agg_len : FieldProj.early.aggregateCleanup.length = 21 := by decide +kernel

/-- All 21 `aggregateCleanup` passes of FieldProj are empty. -/
theorem FieldProj.early_agg_empty : Group.allEmpty FieldProj.early.aggregateCleanup = true := by decide +kernel

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of FieldProj, accepted by the kernel. -/
theorem FieldProj.head_check :
    Early.Head.check FieldProj.head (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))) = true := by
  decide +kernel

/-- Pure front-end checks (`Early.Front.checkCore`) of FieldProj, accepted by the kernel. -/
theorem FieldProj.front_core :
    Early.Front.checkCore FieldProj.front (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before)))) = true := by
  decide +kernel

/-- FieldProj's `constref` record has the 6 passes of the `constref_specialize` group. -/
theorem FieldProj.front_cr_len : FieldProj.front.constref.length = 6 := by decide +kernel

/-- All 6 `constref_specialize` passes of FieldProj are empty. -/
theorem FieldProj.front_cr_empty : Group.allEmpty FieldProj.front.constref = true := by decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FieldProj for the entries of
its object declaration, accepted by the kernel. -/
theorem FieldProj.select_check :
    Select.check FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
