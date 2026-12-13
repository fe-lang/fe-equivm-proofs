import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_Defs
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_C0
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_C1
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_C2
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_C3
import Fe.Sonatina.Link2.O1v.FeConstant.Mod_Inl1_C4

namespace Fe.Link2.O1v.FeConstant.Inl1

open Fe.Sonatina Fe.Sonatina.Stage3.Place

private theorem names_0 : M_0.funcs.map (·.name) = (["contract_init_root_FeConstant", "contract_runtime_root_FeConstant", "abi_single_root_size", "contract_recv_abi_FeConstant_2243657065", "downcast_truncate", "impl_MemBuffer__new", "return_data", "__FeConstant_recv_0_0", "abi_field_size", "abi_payload_size", "alloc__g03ed", "alloc_bytes", "alloc__g1d2b", "alloc_uninit__g1d2b", "alloc_uninit__g03ed", "allocation_len", "cast", "contract_init_abi_FeConstant", "decode_from", "decode_from_prechecked_head", "decode_runtime_args", "encode", "encode_alloc", "encode_field", "encode_return_alloc", "encode_single_root_alloc", "encode_word", "from_raw_parts", "impl_trait_u64__from_word", "impl_trait_i256__from_word", "index_out_of_bounds", "input"] ++ ["impl_AbiFrame__len", "len__g79ff", "len__g8f43", "impl_CallData__new", "new_uninit", "payload_size", "ptr__g03ed", "ptr__g79ff", "ptr__g1d2b", "impl_MemBuffer__ptr", "ptr_offset", "return_bytes", "return_value", "sign_extend", "size", "slice", "lib__abi__store_word", "impl_AbiFrame__store_word", "tail", "to_word", "validate_runtime_head", "word_to_usize", "zero_bytes"]) :=
  (Inline.map_append_eq rfl rfl)

theorem nodup_0 : (M_0.funcs.map (·.name)).Nodup := by
  rw [names_0]
  exact (nodupN_iff _).mp (by decide +kernel)

theorem okM_0_false : ∀ i, okM_0.getD i false = false :=
  Inline.all_false_getD (by decide +kernel)

private theorem chunk_0_step :
    Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_22, okM_1) ∧
      M_22.funcs.map (·.name) = M_0.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_0) (sub := sub_0) (sub' := sub'_0) (subOk := subOk_0) (subOk' := subOk'_0) nodup_0
    (by dsimp only [mask_0, M_0, M_22, mmod_18, mmod_17, sub_0, sub'_0]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))
    (by dsimp only [mask_0, okM_0, okM_1, subOk_0, subOk'_0]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)) rfl rfl sub_chunk_0

private theorem chunk_0 : Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_22, okM_1) :=
  chunk_0_step.1

private theorem nodup_22 : (M_22.funcs.map (·.name)).Nodup :=
  chunk_0_step.2.symm ▸ nodup_0

private theorem chunk_1_step :
    Inline.replayMaskWithDoms doms_1 M_22 okM_1 22 chunkSites_1 = .ok (M_44, okM_2) ∧
      M_44.funcs.map (·.name) = M_22.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_1) (sub := sub_1) (sub' := sub'_1) (subOk := subOk_1) (subOk' := subOk'_1) nodup_22
    (by dsimp only [mask_1, M_22, M_44, mmod_18, mmod_17, sub_1, sub'_1]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))
    (by dsimp only [mask_1, okM_1, okM_2, subOk_1, subOk'_1]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)) rfl rfl sub_chunk_1

private theorem chunk_1 : Inline.replayMaskWithDoms doms_1 M_22 okM_1 22 chunkSites_1 = .ok (M_44, okM_2) :=
  chunk_1_step.1

private theorem nodup_44 : (M_44.funcs.map (·.name)).Nodup :=
  chunk_1_step.2.symm ▸ nodup_22

private theorem chunk_2_step :
    Inline.replayMaskWithDoms doms_2 M_44 okM_2 44 chunkSites_2 = .ok (M_52, okM_3) ∧
      M_52.funcs.map (·.name) = M_44.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_2) (sub := sub_2) (sub' := sub'_2) (subOk := subOk_2) (subOk' := subOk'_2) nodup_44
    (by dsimp only [mask_2, M_44, M_52, mmod_18, mmod_17, sub_2, sub'_2]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))
    (by dsimp only [mask_2, okM_2, okM_3, subOk_2, subOk'_2]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)) rfl rfl sub_chunk_2

private theorem chunk_2 : Inline.replayMaskWithDoms doms_2 M_44 okM_2 44 chunkSites_2 = .ok (M_52, okM_3) :=
  chunk_2_step.1

private theorem nodup_52 : (M_52.funcs.map (·.name)).Nodup :=
  chunk_2_step.2.symm ▸ nodup_44

private theorem chunk_3_step :
    Inline.replayMaskWithDoms doms_3 M_52 okM_3 52 chunkSites_3 = .ok (M_59, okM_4) ∧
      M_59.funcs.map (·.name) = M_52.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_3) (sub := sub_3) (sub' := sub'_3) (subOk := subOk_3) (subOk' := subOk'_3) nodup_52
    (by dsimp only [mask_3, M_52, M_59, mmod_18, mmod_17, sub_3, sub'_3]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))
    (by dsimp only [mask_3, okM_3, okM_4, subOk_3, subOk'_3]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)) rfl rfl sub_chunk_3

private theorem chunk_3 : Inline.replayMaskWithDoms doms_3 M_52 okM_3 52 chunkSites_3 = .ok (M_59, okM_4) :=
  chunk_3_step.1

private theorem nodup_59 : (M_59.funcs.map (·.name)).Nodup :=
  chunk_3_step.2.symm ▸ nodup_52

private theorem chunk_4_step :
    Inline.replayMaskWithDoms doms_4 M_59 okM_4 59 chunkSites_4 = .ok (M_78, okM_5) ∧
      M_78.funcs.map (·.name) = M_59.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_4) (sub := sub_4) (sub' := sub'_4) (subOk := subOk_4) (subOk' := subOk'_4) nodup_59
    (by dsimp only [mask_4, M_59, M_78, mmod_18, mmod_17, sub_4, sub'_4]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))
    (by dsimp only [mask_4, okM_4, okM_5, subOk_4, subOk'_4]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)) rfl rfl sub_chunk_4

private theorem chunk_4 : Inline.replayMaskWithDoms doms_4 M_59 okM_4 59 chunkSites_4 = .ok (M_78, okM_5) :=
  chunk_4_step.1

theorem replay_mask_steps : Inline.ReplayMaskSteps mmod_18 okM_0 mmod_17 okM_5 :=
  (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_0) (Inline.ReplayMaskSteps.step chunk_1)) (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_2) (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_3) (Inline.ReplayMaskSteps.step chunk_4))))

end Fe.Link2.O1v.FeConstant.Inl1
