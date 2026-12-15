import Fe.Sonatina.Stage3.Steps.ModStep
import Fe.Sonatina.Stage3.Steps.Cae
import Fe.Sonatina.Stage3.Steps.BrCanonX
import Fe.Sonatina.Stage3.Steps.ObjLs
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Stage3.Steps.Hop
import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.KbDemand
import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModMeta
import Fe.Sonatina.Link2.O1v.FeCodeScalar.PipeData
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Code
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Cae_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_AdceNorm_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Hop_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_KbDemand_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Merge_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_BrCanonX_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_AggAlias_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_SccpW_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_ObjLs_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_RangeR_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_CleanupX_B0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Inl1_Chain
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Inl0_Chain
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModSubChecks

namespace Fe.Link2.O1v.FeCodeScalar

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place

private noncomputable abbrev symI := (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
private noncomputable abbrev symR := (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols
private abbrev ei := "contract_init_root_FeCodeScalar"
private abbrev er := "contract_runtime_root_FeCodeScalar"

private theorem modstep_0 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_21 ei er symI symR) (Object.ofModule mmod_20 ei er symI symR) :=
  ModStep.modSubFn_objRefinesQ runtimeBin initBin ei er symI symR rfl rfl sub_0

private theorem modstep_1 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_20 ei er symI symR) (Object.ofModule mmod_19 ei er symI symR) :=
  ModStep.modInlineMaskSteps_objRefinesQ runtimeBin initBin ei er symI symR Inl1.nodup_0 Inl1.okM_0_false Inl1.replay_mask_steps

private theorem modstep_2 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_19 ei er symI symR) (Object.ofModule mmod_18 ei er symI symR) :=
  ModStep.modSubFn_objRefinesQ runtimeBin initBin ei er symI symR rfl rfl sub_2

private theorem modstep_3 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_18 ei er symI symR) (Object.ofModule mmod_17 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_31 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_32 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_33 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (CleanupX.checkWitnessWithDom_sound p_34 S I hs hg)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_35 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_36 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_37 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_38 S.ctx I)) ModStep.FuncsRel.nil))))))))

private theorem modstep_4 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_17 ei er symI symR) (Object.ofModule mmod_16 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (AggAlias.checkWitnessWithDom_sound p_28 S.ctx I hs hg)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (AggAlias.checkWitnessWithDom_sound p_29 S.ctx I hs hg)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (AggAlias.checkWitness_combined_sound p_30 S.ctx I hs hg)) (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_5 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_16 ei er symI symR) (Object.ofModule mmod_15 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I hs hg _ => BrCanonX.checkWitnessWithDom_sound p_25 S.ctx I hs hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => BrCanonX.checkWitnessWithDom_sound p_26 S.ctx I hs hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => BrCanonX.checkWitness_sound p_27 S.ctx I hs hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_6 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_15 ei er symI symR) (Object.ofModule mmod_14 ei er symI symR) :=
  ModStep.modRel_threeHop_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (⟨mfn_36, mfn_37, rfl, rfl, fun c I hc hg => (ObjLs.witnessHopVFast p_22_A c I hc hg (AggAlias.checkWitnessWithDom_sound p_22_7 c I hc hg)).toVO, fun _ _ hc _ => LsDeadSim.deadOk_sound (hc.symm ▸ p_22_10), fun c I hc hg => Cfg.AdceNorm.checkFuncWithDom_sound p_22_11 c I hc hg⟩) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_7 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_14 ei er symI symR) (Object.ofModule mmod_13 ei er symI symR) :=
  ModStep.modRel_injLeSub_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFuncWithDom_sound p_23 c I hc hg) (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_24 c I hc hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_8 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_13 ei er symI symR) (Object.ofModule mmod_12 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => Cae.checkWitnessWithDom_sound p_20 S.ctx I hs hg hcf) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => Cae.checkWitnessWithDom_sound p_21 S.ctx I hs hg hcf) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_9 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_12 ei er symI symR) (Object.ofModule mmod_11 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Hop.checkPairHopKbWithDom_sound p_18 S.ctx I)) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Hop.checkPairHopKb_sound p_19 S.ctx I)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_10 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_11 ei er symI symR) (Object.ofModule mmod_10 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => BranchPrune.checkWitnessRWithDoms_sound p_14 S.ctx I hs hg hcf) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => BranchPrune.checkWitnessR_sound p_15 S.ctx I hs hg hcf) (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => BranchPrune.checkWitnessRWithDom_sound p_16 S.ctx I hs hg hcf) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg hcf => BranchPrune.checkWitnessR_sound p_17 S.ctx I hs hg hcf) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_11 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_10 ei er symI symR) (Object.ofModule mmod_9 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_10 S.ctx I)) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_11 S.ctx I)) (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_12 S.ctx I)) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_13 S.ctx I)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_12 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_9 ei er symI symR) (Object.ofModule mmod_8 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkWitness_sound p_7 S.ctx I hs hg)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkWitness_sound p_8 S.ctx I hs hg)) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkWitness_sound p_9 S.ctx I hs hg)) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_13 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_8 ei er symI symR) (Object.ofModule mmod_7 ei er symI symR) :=
  ModStep.modRel_injLeSub_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_5 c I hc hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_6 c I hc hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_14 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_7 ei er symI symR) (Object.ofModule mmod_6 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I hs hg _ => KbDemand.checkFunc_sound p_4 S.ctx I hs hg) (ModStep.FuncsRel.same (ModStep.FuncsRel.same ModStep.FuncsRel.nil))))))))

private theorem modstep_15 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_6 ei er symI symR) (Object.ofModule mmod_5 ei er symI symR) :=
  ModStep.modInlineMaskSteps_objRefinesQ runtimeBin initBin ei er symI symR Inl0.nodup_0 Inl0.okM_0_false Inl0.replay_mask_steps

private theorem modstep_16 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_5 ei er symI symR) (Object.ofModule mmod_4 ei er symI symR) :=
  ModStep.modSubFn_objRefinesQ runtimeBin initBin ei er symI symR rfl rfl sub_16

private theorem modstep_17 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_4 ei er symI symR) (Object.ofModule mmod_3 ei er symI symR) :=
  ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_3 S.ctx I)) ModStep.FuncsRel.nil))

private theorem modstep_18 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_3 ei er symI symR) (Object.ofModule mmod_2 ei er symI symR) :=
  ModStep.modRel_threeHop_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.step rfl (⟨mfn_3, mfn_4, rfl, rfl, fun c I hc hg => (ObjLs.witnessHopVFast p_1_A c I hc hg (AggAlias.checkWitness_combined_sound p_1_7 c I hc hg)).toVO, fun _ _ hc _ => LsDeadSim.deadOk_sound (hc.symm ▸ p_1_10), fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_1_11 c I hc hg⟩) (ModStep.FuncsRel.same ModStep.FuncsRel.nil))

private theorem modstep_19 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_2 ei er symI symR) (Object.ofModule mmod_1 ei er symI symR) :=
  ModStep.modRel_injLeSub_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_2 c I hc hg) ModStep.FuncsRel.nil))

private theorem modstep_20 : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_1 ei er symI symR) (Object.ofModule mmod_0 ei er symI symR) :=
  ModStep.modRel_injLeSub_objRefinesQ runtimeBin initBin ei er symI symR
    (ModStep.FuncsRel.same (ModStep.FuncsRel.step rfl (fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_0 c I hc hg) ModStep.FuncsRel.nil))

private theorem modstep_end : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_0 ei er symI symR) (Object.ofModule ir.module ir.initEntry ir.runtimeEntry symI symR) :=
  ModStep.modSub_objRefinesQ runtimeBin initBin ei er symI symR end_structs_eq end_globals_eq sub_end

theorem modopt_refines :
    ObjRefinesQ runtimeBin initBin
      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry symI symR)
      (Object.ofModule ir.module ir.initEntry ir.runtimeEntry symI symR) :=
  ((((modstep_0).trans (modstep_1)).trans ((modstep_2).trans ((modstep_3).trans (modstep_4)))).trans (((modstep_5).trans ((modstep_6).trans (modstep_7))).trans ((modstep_8).trans ((modstep_9).trans (modstep_10))))).trans ((((modstep_11).trans (modstep_12)).trans ((modstep_13).trans ((modstep_14).trans (modstep_15)))).trans (((modstep_16).trans ((modstep_17).trans (modstep_18))).trans ((modstep_19).trans ((modstep_20).trans (modstep_end)))))

end Fe.Link2.O1v.FeCodeScalar
