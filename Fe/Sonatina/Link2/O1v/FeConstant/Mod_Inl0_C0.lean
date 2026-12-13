import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0

namespace Fe.Link2.O1v.FeConstant.Inl0

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def chunkSites_0 : List OptFacts.InlineSite :=
  [{ caller := "contract_recv_abi_FeConstant_2243657065", callee := "downcast_truncate", block := 3, index := 1, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.splice), blocks := [], values := [{ src := 22, dst := 202, len := 1 }], cont := none, returns := [], results := [Fe.Sonatina.Operand.var 202] }, { caller := "contract_runtime_root_FeConstant", callee := "contract_recv_abi_FeConstant_2243657065", block := 4, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 6, len := 1 }, { src := 2, dst := 7, len := 2 }], values := [{ src := 1, dst := 11, len := 1 }, { src := 173, dst := 12, len := 1 }, { src := 8, dst := 13, len := 1 }, { src := 202, dst := 14, len := 1 }, { src := 26, dst := 15, len := 4 }], cont := none, returns := [], results := [] }]
noncomputable def doms_0 : List (String × Steps.DomTree) :=
  []
noncomputable def sub_0 : HModule := { structs := mStructs, funcs := [mfn_5, mfn_7, mfn_8], fixedLimit := mLim, globals := mGlobals }
noncomputable def sub'_0 : HModule := { structs := mStructs, funcs := [mfn_4, mfn_11, mfn_8], fixedLimit := mLim, globals := mGlobals }
noncomputable def subOk_0 : List Bool := [false, false, false]
noncomputable def subOk'_0 : List Bool := [true, true, true]

theorem sub_chunk_0 : Inline.replayMaskWithDoms doms_0 sub_0 subOk_0 0 chunkSites_0 = .ok (sub'_0, subOk'_0) :=
  Inline.replayMaskWithDoms_of_B rfl (by decide +kernel)

end Fe.Link2.O1v.FeConstant.Inl0
