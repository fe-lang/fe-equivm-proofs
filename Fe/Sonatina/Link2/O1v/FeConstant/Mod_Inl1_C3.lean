import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1

namespace Fe.Link2.O1v.FeConstant.Inl1

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def chunkSites_3 : List OptFacts.InlineSite :=
  [{ caller := "return_value", callee := "alloc__g03ed", block := 8, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 303, len := 2 }, { src := 3, dst := 305, len := 8 }, { src := 2, dst := 313, len := 1 }, { src := 12, dst := 314, len := 2 }, { src := 11, dst := 316, len := 1 }], values := [{ src := 6, dst := 156, len := 1 }, { src := 9, dst := 157, len := 3 }, { src := 2, dst := 160, len := 1 }], cont := some 302, returns := [11], results := [Fe.Sonatina.Operand.var 159] }, { caller := "return_value", callee := "ptr__g03ed", block := 302, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 318, len := 2 }], values := [{ src := 3, dst := 161, len := 1 }], cont := some 317, returns := [1], results := [Fe.Sonatina.Operand.var 161] }, { caller := "return_value", callee := "from_raw_parts", block := 317, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 321, len := 2 }], values := [{ src := 4, dst := 162, len := 1 }], cont := some 320, returns := [1], results := [Fe.Sonatina.Operand.var 162] }, { caller := "return_value", callee := "encode", block := 320, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 324, len := 2 }, { src := 3, dst := 326, len := 23 }, { src := 2, dst := 349, len := 1 }], values := [{ src := 7, dst := 163, len := 4 }, { src := 12, dst := 167, len := 1 }, { src := 15, dst := 168, len := 4 }], cont := some 323, returns := [2], results := [] }, { caller := "return_value", callee := "ptr__g03ed", block := 323, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 351, len := 2 }], values := [{ src := 3, dst := 172, len := 1 }], cont := some 350, returns := [1], results := [Fe.Sonatina.Operand.var 172] }, { caller := "return_value", callee := "impl_MemBuffer__ptr", block := 9, index := 1, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 354, len := 2 }], values := [{ src := 3, dst := 173, len := 1 }], cont := some 353, returns := [1], results := [Fe.Sonatina.Operand.var 173] }, { caller := "return_value", callee := "from_raw_parts", block := 353, index := 0, shape := (Fe.Sonatina.Stage3.Place.OptFacts.InlineShape.full), blocks := [{ src := 0, dst := 357, len := 2 }], values := [{ src := 4, dst := 174, len := 1 }], cont := some 356, returns := [1], results := [Fe.Sonatina.Operand.var 174] }]
noncomputable def doms_3 : List (String × Steps.DomTree) :=
  []
noncomputable def sub_3 : HModule := { structs := mStructs, funcs := ([mfn_120, mfn_102, mfn_73] ++ [mfn_84, mfn_87, mfn_121]), fixedLimit := mLim, globals := mGlobals }
noncomputable def sub'_3 : HModule := { structs := mStructs, funcs := ([mfn_120, mfn_102, mfn_73] ++ [mfn_84, mfn_87, mfn_122]), fixedLimit := mLim, globals := mGlobals }
noncomputable def subOk_3 : List Bool := ([true, true, true] ++ [false, true, true])
noncomputable def subOk'_3 : List Bool := ([true, true, true] ++ [true, true, true])

theorem sub_chunk_3 : Inline.replayMaskWithDoms doms_3 sub_3 subOk_3 52 chunkSites_3 = .ok (sub'_3, subOk'_3) :=
  Inline.replayMaskWithDoms_of_B rfl (by decide +kernel)

end Fe.Link2.O1v.FeConstant.Inl1
