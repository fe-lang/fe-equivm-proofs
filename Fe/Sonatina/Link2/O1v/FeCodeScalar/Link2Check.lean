import Fe.Sonatina.Link2.EntryInitImm
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Bin
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Slice1Data
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeBefore
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModMeta
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Prog
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Link2Plan

namespace Fe.Link2.O1v.FeCodeScalar

theorem link2_runtime_ok : Fe.Link2.runtimeOk P unopt.module unopt.runtimeEntry link2Plan = true := by
  decide +kernel

theorem link2_init_ok : Fe.Link2.initOkImm P unopt.module unopt.initEntry records = true := by
  decide +kernel

theorem link2_embed : Fe.Link2.immEmbed? unopt.module unopt.initEntry = some "&FeCodeScalar_runtime" := by
  decide +kernel

theorem link2_si_runtime : before.init.symbols.lookup "&FeCodeScalar_runtime" = some (111, 55) := by
  decide +kernel

/-- The init section's length in its symbol table is the size of the init code. -/
theorem link2_si_own : before.init.symbols.lookup "." = some (0, initBin.size) := by
  decide +kernel

/-- The runtime section's length in its symbol table is the size of the runtime code. -/
theorem link2_sr_own : before.runtime.symbols.lookup "." = some (0, runtimeBin.size) := by
  decide +kernel

theorem link2_init_size : initBin.size < 2 ^ 256 := by
  decide +kernel

theorem link2_runtime_at : s.runtimeAt = some (111, 55) := by
  decide +kernel

theorem link2_immutables : (Fe.Link2.feModel P initBin.size runtimeBin.size (creations := [])).immutables = 32 := by
  decide +kernel

theorem link2_runtime_size : runtimeBin.size + 32 < 2 ^ 256 := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
