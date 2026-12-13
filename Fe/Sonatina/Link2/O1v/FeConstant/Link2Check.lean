import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Stage3.Place.DeployCheck
import Fe.Sonatina.Link2.O1v.FeConstant.Bin
import Fe.Sonatina.Link2.O1v.FeConstant.Slice1Data
import Fe.Sonatina.Link2.O1v.FeConstant.PipeBefore
import Fe.Sonatina.Link2.O1v.FeConstant.ModMeta
import Fe.Sonatina.Link2.O1v.FeConstant.Link2Prog
import Fe.Sonatina.Link2.O1v.FeConstant.Link2Plan

namespace Fe.Link2.O1v.FeConstant

theorem link2_check_ok : Fe.Link2.check P unopt link2Plan = true := by
  decide +kernel

theorem link2_embed : Fe.Link2.initEmbed? unopt.module unopt.initEntry = some "&FeConstant_runtime" := by
  decide +kernel

theorem link2_si_runtime : before.init.symbols.lookup "&FeConstant_runtime" = some (19, 45) := by
  decide +kernel

theorem link2_runtime_at : s.runtimeAt = some (19, 45) := by
  decide +kernel

theorem link2_immutables : (Fe.Link2.feModel P 64 45).immutables = 0 := by
  decide +kernel

theorem link2_runtime_size : runtimeBin.size < 2 ^ 256 := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
