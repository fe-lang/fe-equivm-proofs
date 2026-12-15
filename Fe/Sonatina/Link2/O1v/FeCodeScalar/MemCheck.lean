import Fe.Sonatina.Stage3.Steps.MemCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina.Stage3.Place

theorem mem_check_core : Mem.checkCore mem (pre.before before) = true := by
  decide +kernel

theorem mem_raw_len : mem.rawMemoryCleanup.length = 22 := by
  decide +kernel

theorem mem_raw_empty : Group.allEmpty mem.rawMemoryCleanup = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
