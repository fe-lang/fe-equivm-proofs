import Fe.Sonatina.Stage3.Steps.MemCheck
import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Fixture

/-! # WETH9 at `-O1`: pure core and pure group passes of `Mem.check` -/

namespace Fe.Sonatina.Stage3.Place.O1Examples

theorem WETH9.mem_core :
    Mem.checkCore WETH9.mem (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

theorem WETH9.mem_raw_len : WETH9.mem.rawMemoryCleanup.length = 22 := by decide +kernel

theorem WETH9.mem_raw_non :
    Group.nonActiveEmpty ([4, 11] ++ [3, 10]) WETH9.mem.rawMemoryCleanup = true := by
  decide +kernel

theorem WETH9.mem_raw_pure :
    Group.checkIndices Group.pureRawCheckAt [4, 11] WETH9.mem.rawMemoryCleanup
      (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.O1Examples
