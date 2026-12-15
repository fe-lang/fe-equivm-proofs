import Fe.Sonatina.Stage3.Steps.AdceNormCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_0 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_2 mfn_1 = true := by
  decide +kernel

theorem p_2 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_5 mfn_2 = true := by
  decide +kernel

theorem p_5 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_16 mfn_9 = true := by
  decide +kernel

theorem p_6 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_17 mfn_15 = true := by
  decide +kernel

theorem p_23 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals [mdom_3] mfn_38 mfn_34 = true := by
  decide +kernel

theorem p_24 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_39 mfn_10 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
