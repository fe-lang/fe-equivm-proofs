import Fe.Sonatina.Stage3.Steps.AdceNormCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

theorem p_4 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_13 mfn_7 = true := by
  decide +kernel

theorem p_17 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals [mdom_1] mfn_27 mfn_26 = true := by
  decide +kernel

theorem p_0 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_2 mfn_1 = true := by
  decide +kernel

theorem p_1 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_3 mfn_2 = true := by
  decide +kernel

theorem p_5 : Cfg.AdceNorm.checkFunc mStructs mGlobals mfn_14 mfn_12 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
