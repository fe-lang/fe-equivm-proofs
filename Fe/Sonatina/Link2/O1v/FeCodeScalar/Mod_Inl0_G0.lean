import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0

namespace Fe.Link2.O1v.FeCodeScalar.Inl0

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def chunkSites_0 : List OptFacts.InlineSite :=
  [{ caller := "contract_recv_abi_FeCodeScalar_1833756220", callee := "downcast_truncate", block := 3, index := 1, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.splice), blocks := [], values := [{ src := 22, dst := 205, len := 1 }], cont := none, returns := [], results := [Fe.Sonatina.Operand.var 205] }, { caller := "contract_runtime_root_FeCodeScalar", callee := "contract_recv_abi_FeCodeScalar_1833756220", block := 4, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 6, len := 1 }, { src := 2, dst := 7, len := 2 }], values := [{ src := 1, dst := 11, len := 1 }, { src := 176, dst := 12, len := 1 }, { src := 11, dst := 13, len := 1 }, { src := 205, dst := 14, len := 1 }, { src := 6, dst := 15, len := 1 }, { src := 8, dst := 17, len := 1 }, { src := 28, dst := 18, len := 5 }], cont := none, returns := [], results := [] }]
noncomputable def doms_0 : List (String × Steps.DomTree) :=
  []
noncomputable def sub_0 : HModule := { structs := mStructs, funcs := [mfn_7, mfn_9, mfn_11], fixedLimit := mLim, globals := mGlobals }
noncomputable def sub'_0 : HModule := { structs := mStructs, funcs := [mfn_6, mfn_14, mfn_11], fixedLimit := mLim, globals := mGlobals }
noncomputable def subOk_0 : List Bool := [false, false, false]
noncomputable def subOk'_0 : List Bool := [true, true, true]

theorem sub_chunk_0 : Inline.replayMaskWithDoms doms_0 sub_0 subOk_0 0 chunkSites_0 = .ok (sub'_0, subOk'_0) :=
  Inline.replayMaskWithDoms_of_B rfl (by decide +kernel)

end Fe.Link2.O1v.FeCodeScalar.Inl0
