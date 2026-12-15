import Fe.Sonatina.Stage3.Steps.HopDecideCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wH_18 : Cfg.Hop.Witness :=
  [(0, { beta := 0, corr := [] }), (2, { beta := 2, corr := [] }), (3, { beta := 3, corr := [] }), (18, { beta := 18, corr := [] }), (21, { beta := 21, corr := [] }), (4, { beta := 4, corr := [(177, []), (21, []), (22, [])] }), (51, { beta := 51, corr := [(177, []), (21, []), (22, [])] }), (282, { beta := 282, corr := [(177, []), (21, []), (22, [])] })]

theorem p_18 : Hop.checkPairHopKbWithDom mdom_3 mfn_29 mfn_27 wH_18 = true := by
  decide +kernel

noncomputable def wH_19 : Cfg.Hop.Witness :=
  [(0, { beta := 0, corr := [] }), (3, { beta := 3, corr := [] }), (4, { beta := 4, corr := [(12, [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 12]), (22, [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 12])] })]

theorem p_19 : Hop.checkPairHopKb mfn_30 mfn_28 wH_19 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
