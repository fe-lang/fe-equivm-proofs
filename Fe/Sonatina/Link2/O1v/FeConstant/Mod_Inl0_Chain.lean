import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl0_Defs
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl0_C0

namespace Fe.Link2.O1v.FeConstant.Inl0

open Fe.Sonatina Fe.Sonatina.Stage3.Place

private theorem names_0 : M_0.funcs.map (·.name) = ["contract_init_root_FeConstant", "contract_runtime_root_FeConstant", "abi_single_root_size", "contract_recv_abi_FeConstant_2243657065", "downcast_truncate", "impl_MemBuffer__new", "return_data"] :=
  rfl

theorem nodup_0 : (M_0.funcs.map (·.name)).Nodup := by
  rw [names_0]
  exact (nodupN_iff _).mp (by decide +kernel)

theorem okM_0_false : ∀ i, okM_0.getD i false = false :=
  Inline.all_false_getD (by decide +kernel)

private theorem chunk_0_step :
    Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_2, okM_1) ∧
      M_2.funcs.map (·.name) = M_0.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_0) (sub := sub_0) (sub' := sub'_0) (subOk := subOk_0) (subOk' := subOk'_0) nodup_0
    (by dsimp only [mask_0, M_0, M_2, mmod_5, mmod_4, sub_0, sub'_0]; exact Inline.MaskChunk.of_rfl)
    (by dsimp only [mask_0, okM_0, okM_1, subOk_0, subOk'_0]; exact Inline.MaskChunk.of_rfl) rfl rfl sub_chunk_0

private theorem chunk_0 : Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_2, okM_1) :=
  chunk_0_step.1

theorem replay_mask_steps : Inline.ReplayMaskSteps mmod_5 okM_0 mmod_4 okM_1 :=
  (Inline.ReplayMaskSteps.step chunk_0)

end Fe.Link2.O1v.FeConstant.Inl0
