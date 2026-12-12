import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck

/-!
# S13 fixture and kernel checks on FeERC20 (`-O0`)

Split out of `S13Examples.lean` so `FeERC20`'s fixture and kernel checks run without importing
`Slice3b.lean`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

s13_fixture FeERC20 "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"

theorem FeERC20.s13_runtime :
    secCheck FeERC20.before.runtime FeERC20.after.runtime = true := by
  decide +kernel

/-- FeERC20's four early passes changed nothing: the kernel reads the four pairs of empty lists. -/
theorem FeERC20.pre_check : Pre.check FeERC20.pre FeERC20.before = true := by
  decide +kernel

theorem FeERC20.pre_isEmpty : FeERC20.pre.isEmpty = true := by decide +kernel

theorem FeERC20.s13_check : check FeERC20.before FeERC20.after = true := by
  decide +kernel

theorem FeERC20.mem_core : Mem.checkCore FeERC20.mem FeERC20.before = true := by
  decide +kernel

theorem FeERC20.mem_raw_len : FeERC20.mem.rawMemoryCleanup.length = 22 := by
  decide +kernel

theorem FeERC20.mem_raw_empty : Group.allEmpty FeERC20.mem.rawMemoryCleanup = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
