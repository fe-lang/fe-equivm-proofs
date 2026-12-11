import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck
import Fe.Sonatina.Stage3.Steps.S13ExamplesWETH9Fixture

/-! # S13 kernel checks on WETH9 (`-O0`): `Pre.check`, `S13.check`, and `Mem.checkCore` -/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

/-- The four early passes of WETH9 are accepted: `keccak_words` by S11a, the others as empty. -/
theorem WETH9.pre_check : Pre.check WETH9.pre WETH9.before = true := by
  decide +kernel

theorem WETH9.s13_check : check WETH9.before WETH9.after = true := by
  decide +kernel

theorem WETH9.mem_core : Mem.checkCore WETH9.mem (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

theorem WETH9.mem_raw_len : WETH9.mem.rawMemoryCleanup.length = 22 := by
  decide +kernel

theorem WETH9.mem_raw_empty : Group.allEmpty WETH9.mem.rawMemoryCleanup = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
