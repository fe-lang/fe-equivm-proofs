import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDoms_0

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

noncomputable def wL_15 : List (Nat × Operand) :=
  []
noncomputable def wR_15 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_15 : Cfg.RangeH.Hint :=
  []

theorem p_15 : BranchPrune.checkWitnessR mStructs mGlobals mfn_26 mfn_22 wL_15 wR_15 wRW_15 = true := by
  decide +kernel

noncomputable def wL_16 : List (Nat × Operand) :=
  [(13, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_16 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_16 : Cfg.RangeH.Hint :=
  []

theorem p_16 : BranchPrune.checkWitnessRWithDom mStructs mGlobals mdom_2 mfn_27 mfn_23 wL_16 wR_16 wRW_16 = true := by
  decide +kernel

noncomputable def wL_17 : List (Nat × Operand) :=
  []
noncomputable def wR_17 : Cfg.RangeH.Hint :=
  []
noncomputable def wRW_17 : Cfg.RangeH.Hint :=
  []

theorem p_17 : BranchPrune.checkWitnessR mStructs mGlobals mfn_28 mfn_24 wL_17 wR_17 wRW_17 = true := by
  decide +kernel

noncomputable def wL_14 : List (Nat × Operand) :=
  [(27, Fe.Sonatina.Operand.imm 1 0)]
noncomputable def wR_14 : Cfg.RangeH.Hint :=
  [(9, []), (11, []), (19, []), (36, []), (2, []), (3, [(2, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (54, [(57, { lo := 0, hi := 0 })]), (48, []), (38, [(56, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (35, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (30, [(21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (56, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (45, [(21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (21, [(21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (56, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (22, [(21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (56, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (12, [(21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (56, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (10, [(22, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }), (21, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]), (8, []), (7, []), (0, [])]
noncomputable def wRW_14 : Cfg.RangeH.Hint :=
  []

theorem p_14 : BranchPrune.checkWitnessRWithDoms mStructs mGlobals mdom_0 mdom_1 mfn_25 mfn_21 wL_14 wR_14 wRW_14 = true := by
  decide +kernel

end Fe.Link2.O1v.FeCodeScalar
