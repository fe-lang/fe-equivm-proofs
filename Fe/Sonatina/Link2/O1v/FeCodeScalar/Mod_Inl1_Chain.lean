import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Inl1_Defs
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Inl1_G0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Mod_Inl1_G1

namespace Fe.Link2.O1v.FeCodeScalar.Inl1

open Fe.Sonatina Fe.Sonatina.Stage3.Place

private theorem names_0 : M_0.funcs.map (·.name) = (["contract_init_root_FeCodeScalar", "contract_runtime_root_FeCodeScalar", "abi_single_root_size", "contract_recv_abi_FeCodeScalar_1833756220", "decode_from_bounded__g52b8", "downcast_truncate", "impl_MemBuffer__new", "return_data", "__FeCodeScalar_init", "__FeCodeScalar_recv_0_0", "abi_field_size", "abi_payload_size", "alloc__g1d2b", "alloc__g03ed", "alloc_bytes", "alloc_uninit__g1d2b", "alloc_uninit__g03ed", "allocation_len", "cast", "checked_frame_end", "checked_tail", "contract_init_abi_FeCodeScalar", "decode_error", "decode_field_from_prechecked_head", "decode_from__g8f43", "decode_from__gda3b", "decode_from_bounded__g3cc8", "decode_from_prechecked_head__gc273", "decode_from_prechecked_head__g3cc8", "decode_runtime_args", "encode", "encode_alloc"] ++ (["encode_field", "encode_return_alloc", "encode_single_root_alloc", "encode_word", "from_raw_parts", "impl_trait_i256__from_word", "impl_trait_u64__from_word", "index_out_of_bounds", "input", "len__g8f43", "impl_AbiFrame__len", "len__g79ff", "impl_CallData__new", "new_uninit", "payload_size", "ptr__g1d2b", "impl_MemBuffer__ptr", "ptr__g79ff", "ptr__g03ed", "ptr_offset", "return_bytes", "return_value", "sign_extend", "size", "slice", "impl_AbiFrame__store_word", "lib__abi__store_word", "tail", "to_word", "validate_runtime_head", "word_at", "word_to_usize"] ++ ["zero_bytes"])) :=
  (Inline.map_append_eq rfl (Inline.map_append_eq rfl rfl))

theorem nodup_0 : (M_0.funcs.map (·.name)).Nodup := by
  rw [names_0]
  exact (nodupN_iff _).mp (by decide +kernel)

theorem okM_0_false : ∀ i, okM_0.getD i false = false :=
  Inline.all_false_getD (by decide +kernel)

private theorem chunk_0_step :
    Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_22, okM_1) ∧
      M_22.funcs.map (·.name) = M_0.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_0) (sub := sub_0) (sub' := sub'_0) (subOk := subOk_0) (subOk' := subOk'_0) nodup_0
    (by dsimp only [mask_0, M_0, M_22, mmod_20, mmod_19, sub_0, sub'_0]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_0, okM_0, okM_1, subOk_0, subOk'_0]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_0

private theorem chunk_0 : Inline.replayMaskWithDoms doms_0 M_0 okM_0 0 chunkSites_0 = .ok (M_22, okM_1) :=
  chunk_0_step.1

private theorem nodup_22 : (M_22.funcs.map (·.name)).Nodup :=
  chunk_0_step.2.symm ▸ nodup_0

private theorem chunk_1_step :
    Inline.replayMaskWithDoms doms_1 M_22 okM_1 22 chunkSites_1 = .ok (M_44, okM_2) ∧
      M_44.funcs.map (·.name) = M_22.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_1) (sub := sub_1) (sub' := sub'_1) (subOk := subOk_1) (subOk' := subOk'_1) nodup_22
    (by dsimp only [mask_1, M_22, M_44, mmod_20, mmod_19, sub_1, sub'_1]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_1, okM_1, okM_2, subOk_1, subOk'_1]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_1

private theorem chunk_1 : Inline.replayMaskWithDoms doms_1 M_22 okM_1 22 chunkSites_1 = .ok (M_44, okM_2) :=
  chunk_1_step.1

private theorem nodup_44 : (M_44.funcs.map (·.name)).Nodup :=
  chunk_1_step.2.symm ▸ nodup_22

private theorem chunk_2_step :
    Inline.replayMaskWithDoms doms_2 M_44 okM_2 44 chunkSites_2 = .ok (M_52, okM_3) ∧
      M_52.funcs.map (·.name) = M_44.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_2) (sub := sub_2) (sub' := sub'_2) (subOk := subOk_2) (subOk' := subOk'_2) nodup_44
    (by dsimp only [mask_2, M_44, M_52, mmod_20, mmod_19, sub_2, sub'_2]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_2, okM_2, okM_3, subOk_2, subOk'_2]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_2

private theorem chunk_2 : Inline.replayMaskWithDoms doms_2 M_44 okM_2 44 chunkSites_2 = .ok (M_52, okM_3) :=
  chunk_2_step.1

private theorem nodup_52 : (M_52.funcs.map (·.name)).Nodup :=
  chunk_2_step.2.symm ▸ nodup_44

private theorem chunk_3_step :
    Inline.replayMaskWithDoms doms_3 M_52 okM_3 52 chunkSites_3 = .ok (M_59, okM_4) ∧
      M_59.funcs.map (·.name) = M_52.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_3) (sub := sub_3) (sub' := sub'_3) (subOk := subOk_3) (subOk' := subOk'_3) nodup_52
    (by dsimp only [mask_3, M_52, M_59, mmod_20, mmod_19, sub_3, sub'_3]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_3, okM_3, okM_4, subOk_3, subOk'_3]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_3

private theorem chunk_3 : Inline.replayMaskWithDoms doms_3 M_52 okM_3 52 chunkSites_3 = .ok (M_59, okM_4) :=
  chunk_3_step.1

private theorem nodup_59 : (M_59.funcs.map (·.name)).Nodup :=
  chunk_3_step.2.symm ▸ nodup_52

private theorem chunk_4_step :
    Inline.replayMaskWithDoms doms_4 M_59 okM_4 59 chunkSites_4 = .ok (M_81, okM_5) ∧
      M_81.funcs.map (·.name) = M_59.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_4) (sub := sub_4) (sub' := sub'_4) (subOk := subOk_4) (subOk' := subOk'_4) nodup_59
    (by dsimp only [mask_4, M_59, M_81, mmod_20, mmod_19, sub_4, sub'_4]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_4, okM_4, okM_5, subOk_4, subOk'_4]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_4

private theorem chunk_4 : Inline.replayMaskWithDoms doms_4 M_59 okM_4 59 chunkSites_4 = .ok (M_81, okM_5) :=
  chunk_4_step.1

private theorem nodup_81 : (M_81.funcs.map (·.name)).Nodup :=
  chunk_4_step.2.symm ▸ nodup_59

private theorem chunk_5_step :
    Inline.replayMaskWithDoms doms_5 M_81 okM_5 81 chunkSites_5 = .ok (M_91, okM_6) ∧
      M_91.funcs.map (·.name) = M_81.funcs.map (·.name) :=
  Inline.replayMaskWithDoms_frame_chunk (ms := mask_5) (sub := sub_5) (sub' := sub'_5) (subOk := subOk_5) (subOk' := subOk'_5) nodup_81
    (by dsimp only [mask_5, M_81, M_91, mmod_20, mmod_19, sub_5, sub'_5]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl)))
    (by dsimp only [mask_5, okM_5, okM_6, subOk_5, subOk'_5]; exact (Inline.MaskChunk.append Inline.MaskChunk.of_rfl (Inline.MaskChunk.append Inline.MaskChunk.of_rfl Inline.MaskChunk.of_rfl))) rfl rfl sub_chunk_5

private theorem chunk_5 : Inline.replayMaskWithDoms doms_5 M_81 okM_5 81 chunkSites_5 = .ok (M_91, okM_6) :=
  chunk_5_step.1

theorem replay_mask_steps : Inline.ReplayMaskSteps mmod_20 okM_0 mmod_19 okM_6 :=
  (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_0) (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_1) (Inline.ReplayMaskSteps.step chunk_2))) (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_3) (Inline.ReplayMaskSteps.trans (Inline.ReplayMaskSteps.step chunk_4) (Inline.ReplayMaskSteps.step chunk_5))))

end Fe.Link2.O1v.FeCodeScalar.Inl1
