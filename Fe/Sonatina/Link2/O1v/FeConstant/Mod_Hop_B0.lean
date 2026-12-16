import Fe.Sonatina.Stage3.Steps.HopDecideCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModDoms_0

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wH_14 : Cfg.Hop.Witness :=
  [(0, { beta := 0, corr := [] }), (2, { beta := 2, corr := [] }), (3, { beta := 3, corr := [] }), (18, { beta := 18, corr := [] }), (21, { beta := 21, corr := [] }), (49, { beta := 49, corr := [(18, []), (174, []), (19, [])] }), (51, { beta := 51, corr := [(18, []), (174, []), (19, [])] }), (282, { beta := 282, corr := [(18, []), (174, []), (19, [])] })]

theorem p_14 : Hop.checkPairHopKbWithDom mdom_1 mfn_23 mfn_21 wH_14 = true := by
  decide +kernel

noncomputable def wH_15 : Cfg.Hop.Witness :=
  [(0, { beta := 0, corr := [] }), (3, { beta := 3, corr := [] }), (4, { beta := 4, corr := [(12, [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 12]), (22, [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 12])] })]

theorem p_15 : Hop.checkPairHopKb mfn_24 mfn_22 wH_15 = true := by
  decide +kernel

end Fe.Link2.O1v.FeConstant
