import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck
import Fe.Sonatina.Stage3.Steps.EarlyCheck
import Fe.Sonatina.Stage3.Place.ExamplesMultiTokenFixture
import Fe.Sonatina.Stage3.Steps.S13ExamplesMultiTokenFixture

/-!
# MultiToken at `-O0`: kernel checks for `pre`, `s13`, `mem`, and `early`

Lightweight leaf deciding MultiToken's pre-`head` checks without importing `Slice3g`, `H.Sem`, or
`Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The four early passes of MultiToken are accepted (every one empty). -/
theorem MultiToken.pre_check : Pre.check MultiToken.pre MultiToken.before = true := by
  decide +kernel

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13 fixture's). -/
theorem MultiToken.s13_check_h : check MultiToken.before _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.h = true := by
  decide +kernel

/-- Core memory legalization checks (`Mem.checkCore`) of MultiToken, accepted by the kernel. -/
theorem MultiToken.mem_core : Mem.checkCore MultiToken.mem (MultiToken.pre.before MultiToken.before) = true := by
  decide +kernel

/-- MultiToken's `rawMemoryCleanup` group has length 22. -/
theorem MultiToken.mem_raw_len : MultiToken.mem.rawMemoryCleanup.length = 22 := by decide +kernel

/-- All 22 `rawMemoryCleanup` passes of MultiToken are empty. -/
theorem MultiToken.mem_raw_empty : Group.allEmpty MultiToken.mem.rawMemoryCleanup = true := by decide +kernel

/-- Core early pass checks (`Early.checkCore`) of MultiToken, accepted by the kernel. -/
theorem MultiToken.early_core :
    Early.checkCore MultiToken.early (MultiToken.mem.before (MultiToken.pre.before MultiToken.before)) = true := by
  decide +kernel

/-- MultiToken's `aggregateCleanup` group has length 21. -/
theorem MultiToken.early_agg_len : MultiToken.early.aggregateCleanup.length = 21 := by decide +kernel

/-- All 21 `aggregateCleanup` passes of MultiToken are empty. -/
theorem MultiToken.early_agg_empty : Group.allEmpty MultiToken.early.aggregateCleanup = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
