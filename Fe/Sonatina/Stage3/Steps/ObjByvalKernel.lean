import Fe.Sonatina.Stage3.Steps.ObjByvalSound

/-!
# A real accepted section, checked by the kernel (`s3/s4b`)

Three functions of the `MultiToken` fixture's runtime section (corpus v18, `-O0`), before and after
`obj_byval_abi`: `impl_trait_SafeTransferFrom__decode_from__g8f43` returns an aggregate through a hidden
output, `decode_from_prechecked_head__g010c` calls it and returns the same way, and `decode_runtime_args__g0ca6`
calls that one.  `kernel_secCheckUpdate` is the check on the section made of them and a `main`, decided by the
kernel; `kernel_refines` is what `checkUpdate_sound` gives from it, with no hypothesis but that decision.  The same
for a function with a return fold and one with an entry fold (`kernel_rfold_*`, `kernel_ffold_*`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval.Tests

open Fe.Sonatina Fe.Sonatina.H

def kStructs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_6",
      [Fe.Sonatina.Ty.struct "layout_0",
       Fe.Sonatina.Ty.struct "layout_0",
       Fe.Sonatina.Ty.struct "layout_1",
       Fe.Sonatina.Ty.struct "layout_1",
       Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_7",
      [Fe.Sonatina.Ty.struct "layout_0",
       Fe.Sonatina.Ty.struct "layout_0",
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_8", []),
     ("layout_9", [Fe.Sonatina.Ty.struct "layout_8"])]

def kAPre : HFunc :=
    { name := "impl_trait_SafeTransferFrom__decode_from__g8f43",
      params := [(0, Fe.Sonatina.Ty.struct "layout_2"), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.struct "layout_7"],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "len__g8f43" [Fe.Sonatina.Operand.var 0]) },
                            { dsts := [(5, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g877a"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256), (8, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 8) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 32 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [(14, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g877a"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 7,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(15, Fe.Sonatina.Ty.int 256), (16, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 16) 2 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(17, Fe.Sonatina.Ty.int 256), (18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 15)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 2 5) },
                 { id := 5,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g7f14"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 17,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256), (24, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 24) 2 6) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(25, Fe.Sonatina.Ty.int 256), (26, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 26) 2 7) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(27, Fe.Sonatina.Ty.int 256), (28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 25)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 2 8) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g7f14"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 27,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256), (34, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 34) 2 9) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.int 256), (36, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 36) 2 10) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(37, Fe.Sonatina.Ty.int 256), (38, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 35)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 38) 2 11) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(39, Fe.Sonatina.Ty.int 256), (40, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 40) 2 12) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.struct "layout_1")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g9416"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 39,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(49, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 5),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 14),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 22),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 32),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 44)] }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 49]) }] }

def kBPre : HFunc :=
    { name := "decode_from_prechecked_head__g010c",
      params := [(0, Fe.Sonatina.Ty.struct "layout_2"), (1, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.struct "layout_7"],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(5, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_trait_SafeTransferFrom__decode_from__g8f43"
                                          [Fe.Sonatina.Operand.var 0, Fe.Sonatina.Operand.var 1]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 5]) }] }

def kCPre : HFunc :=
    { name := "decode_runtime_args__g0ca6",
      params := [(0, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_9"))],
      rets := [Fe.Sonatina.Ty.struct "layout_7"],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(1, Fe.Sonatina.Ty.struct "layout_2")],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "input" []) },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "len__g8f43" [Fe.Sonatina.Operand.var 1]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "validate_runtime_head"
                                          [Fe.Sonatina.Operand.var 3,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.imm 256 160]) },
                            { dsts := [(6, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_from_prechecked_head__g010c"
                                          [Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.var 3]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 6]) }] }

def kAPost : HFunc :=
    { name := "impl_trait_SafeTransferFrom__decode_from__g8f43",
      params := [(50, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_7")),
                 (0, Fe.Sonatina.Ty.struct "layout_2"),
                 (1, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "len__g8f43" [Fe.Sonatina.Operand.var 0]) },
                            { dsts := [(5, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g877a"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256), (8, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 8) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 32 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [(14, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g877a"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 7,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(15, Fe.Sonatina.Ty.int 256), (16, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 16) 2 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(17, Fe.Sonatina.Ty.int 256), (18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 15)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 2 5) },
                 { id := 5,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g7f14"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 17,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256), (24, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 24) 2 6) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(25, Fe.Sonatina.Ty.int 256), (26, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 26) 2 7) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(27, Fe.Sonatina.Ty.int 256), (28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 25)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 2 8) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(32, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g7f14"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 27,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256), (34, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 34) 2 9) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.int 256), (36, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 36) 2 10) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(37, Fe.Sonatina.Ty.int 256), (38, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 35)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 38) 2 11) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(39, Fe.Sonatina.Ty.int 256), (40, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.ovf
                                          (Fe.Sonatina.OvfOp.uaddo)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 40) 2 12) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.struct "layout_1")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_msg_field_from__g9416"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 39,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(49, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 5),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 14),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 22),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 32),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 44)] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.objStore
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        (Fe.Sonatina.Operand.var 50)
                                        (Fe.Sonatina.Operand.var 49) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kBPost : HFunc :=
    { name := "decode_from_prechecked_head__g010c",
      params := [(6, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_7")),
                 (0, Fe.Sonatina.Ty.struct "layout_2"),
                 (1, Fe.Sonatina.Ty.int 256),
                 (2, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(7, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_7"))],
                              inst := Fe.Sonatina.H.HInst.objAlloc (Fe.Sonatina.Ty.struct "layout_7") },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_trait_SafeTransferFrom__decode_from__g8f43"
                                          [Fe.Sonatina.Operand.var 7,
                                           Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.var 1]) },
                            { dsts := [(8, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.objLoad
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        (Fe.Sonatina.Operand.var 7) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.objStore
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        (Fe.Sonatina.Operand.var 6)
                                        (Fe.Sonatina.Operand.var 8) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kCPost : HFunc :=
    { name := "decode_runtime_args__g0ca6",
      params := [(7, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_7")),
                 (0, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_9"))],
      rets := [],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(1, Fe.Sonatina.Ty.struct "layout_2")],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "input" []) },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "len__g8f43" [Fe.Sonatina.Operand.var 1]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "validate_runtime_head"
                                          [Fe.Sonatina.Operand.var 3,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.imm 256 160]) },
                            { dsts := [(8, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_7"))],
                              inst := Fe.Sonatina.H.HInst.objAlloc (Fe.Sonatina.Ty.struct "layout_7") },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "decode_from_prechecked_head__g010c"
                                          [Fe.Sonatina.Operand.var 8,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(9, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.objLoad
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        (Fe.Sonatina.Operand.var 8) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.objStore
                                        (Fe.Sonatina.Ty.struct "layout_7")
                                        (Fe.Sonatina.Operand.var 7)
                                        (Fe.Sonatina.Operand.var 9) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kMain : HFunc := ⟨"main", [], [], [⟨0, [], [], .base .evmStop⟩]⟩

def kSec (a b c : HFunc) : HSection := ⟨⟨kStructs, [kMain, a, b, c], none, []⟩, "main", []⟩

theorem kernel_secCheckUpdate :
    secCheckUpdate (kSec kAPost kBPost kCPost) [kAPre, kBPre, kCPre] = true := by
  decide +kernel

/-- The same step on both sections of an object. -/
theorem kernel_checkUpdate :
    checkUpdate ⟨kSec kAPost kBPost kCPost, kSec kAPost kBPost kCPost⟩ [kAPre, kBPre, kCPre]
      [kAPre, kBPre, kCPre] = true := by
  decide +kernel

theorem kernel_refines :
    ObjRefines ⟨(kSec kAPost kBPost kCPost).update [kAPre, kBPre, kCPre],
      (kSec kAPost kBPost kCPost).update [kAPre, kBPre, kCPre]⟩ ⟨kSec kAPost kBPost kCPost, kSec kAPost kBPost kCPost⟩ :=
  checkUpdate_sound kernel_checkUpdate

/-- The parameters of the called function are in another order: refused. -/
example : secCheckUpdate (kSec kAPost { kBPost with params := kBPost.params.reverse } kCPost)
    [kAPre, kBPre, kCPre] = false := by decide +kernel

/-! ## The folds on real functions

`impl_Keccak256__new` (`EcrecoverPrecompile`, `feproofs/O0`) is a return fold: the output keeps the load of the hidden
output's block that the input makes of its root, after the code copy into it.  `encode_single_root_alloc__g1fdd`
(`tuple_return_abi_params/Info`, `top265-O0`) is an entry fold: the input stores its aggregate parameter in an allocated
root, and the output takes the parameter's block for the root. -/

def kRStructs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_1", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_2", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_3", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 25, Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_5", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_6", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_5"]),
     ("layout_7", [Fe.Sonatina.Ty.int 8, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_4"]),
     ("layout_8", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 64]),
     ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_10", []),
     ("layout_11", [Fe.Sonatina.Ty.struct "layout_10", Fe.Sonatina.Ty.int 256]),
     ("layout_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_15", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_18", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5])]

def kRPre : HFunc :=
    { name := "impl_Keccak256__new",
      params := [],
      rets := [Fe.Sonatina.Ty.struct "layout_3"],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(5, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_3"))],
                              inst := Fe.Sonatina.H.HInst.objAlloc (Fe.Sonatina.Ty.struct "layout_3") },
                            { dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))],
                              inst := Fe.Sonatina.H.HInst.objMaterializeStack
                                        (Fe.Sonatina.Ty.struct "layout_3")
                                        (Fe.Sonatina.Operand.var 5) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 7,
                                           Fe.Sonatina.Operand.imm 256 832]) },
                            { dsts := [(9, Fe.Sonatina.Ty.struct "layout_3")],
                              inst := Fe.Sonatina.H.HInst.objLoad
                                        (Fe.Sonatina.Ty.struct "layout_3")
                                        (Fe.Sonatina.Operand.var 5) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 9]) }] }

def kRPost : HFunc :=
    { name := "impl_Keccak256__new",
      params := [(10, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_3"))],
      rets := [],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))],
                              inst := Fe.Sonatina.H.HInst.objMaterializeStack
                                        (Fe.Sonatina.Ty.struct "layout_3")
                                        (Fe.Sonatina.Operand.var 10) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 7,
                                           Fe.Sonatina.Operand.imm 256 832]) },
                            { dsts := [(9, Fe.Sonatina.Ty.struct "layout_3")],
                              inst := Fe.Sonatina.H.HInst.objLoad
                                        (Fe.Sonatina.Ty.struct "layout_3")
                                        (Fe.Sonatina.Operand.var 10) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kRSec (f : HFunc) : HSection := ⟨⟨kRStructs, [kMain, f], none, []⟩, "main", []⟩

/-- The step on the section of the function: its output's section, with the function before the pass put back. -/
theorem kernel_rfold_secCheckUpdate : secCheckUpdate (kRSec kRPost) [kRPre] = true := by
  decide +kernel

theorem kernel_rfold_checkUpdate :
    checkUpdate ⟨kRSec kRPost, kRSec kRPost⟩ [kRPre] [kRPre] = true := by
  decide +kernel

theorem kernel_rfold_refines :
    ObjRefines ⟨(kRSec kRPost).update [kRPre], (kRSec kRPost).update [kRPre]⟩
      ⟨kRSec kRPost, kRSec kRPost⟩ :=
  checkUpdate_sound kernel_rfold_checkUpdate

def kFStructs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.struct "layout_0", Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_2"]),
     ("layout_4", [Fe.Sonatina.Ty.struct "layout_0", Fe.Sonatina.Ty.int 1]),
     ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.struct "layout_4"]),
     ("layout_6", [Fe.Sonatina.Ty.int 256]),
     ("layout_7", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_8", []),
     ("layout_9", [Fe.Sonatina.Ty.struct "layout_8"])]

def kFPre : HFunc :=
    { name := "encode_single_root_alloc__g1fdd",
      params := [(0, Fe.Sonatina.Ty.struct "layout_3")],
      rets := [Fe.Sonatina.Ty.struct "layout_0"],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(1, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_3"))],
                              inst := Fe.Sonatina.H.HInst.objAlloc (Fe.Sonatina.Ty.struct "layout_3") },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.objStore
                                        (Fe.Sonatina.Ty.struct "layout_3")
                                        (Fe.Sonatina.Operand.var 1)
                                        (Fe.Sonatina.Operand.var 0) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "abi_single_root_size__gb13b" [Fe.Sonatina.Operand.var 1]) },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "allocation_len" [Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(4, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "impl_MemBuffer__new" [Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(5, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "impl_MemBuffer__ptr" [Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(6, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "from_raw_parts"
                                          [Fe.Sonatina.Operand.var 5, Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(9, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "tail"
                                          [Fe.Sonatina.Operand.var 6, Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(10, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "encode_field__g1fdd"
                                          [Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 9]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 4]) }] }

def kFPost : HFunc :=
    { name := "encode_single_root_alloc__g1fdd",
      params := [(11, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_3"))],
      rets := [Fe.Sonatina.Ty.struct "layout_0"],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 1) },
                 { id := 1,
                   phis := [],
                   body := [{ dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "abi_single_root_size__gb13b"
                                          [Fe.Sonatina.Operand.var 11]) },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "allocation_len" [Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(4, Fe.Sonatina.Ty.struct "layout_0")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "impl_MemBuffer__new" [Fe.Sonatina.Operand.var 3]) },
                            { dsts := [(5, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "impl_MemBuffer__ptr" [Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(6, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "from_raw_parts"
                                          [Fe.Sonatina.Operand.var 5, Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(9, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "tail"
                                          [Fe.Sonatina.Operand.var 6, Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(10, Fe.Sonatina.Ty.struct "layout_7")],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "encode_field__g1fdd"
                                          [Fe.Sonatina.Operand.var 11,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 9]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 4]) }] }

def kFSec (f : HFunc) : HSection := ⟨⟨kFStructs, [kMain, f], none, []⟩, "main", []⟩

/-- The step on the section of the function: its output's section, with the function before the pass put back. -/
theorem kernel_ffold_secCheckUpdate : secCheckUpdate (kFSec kFPost) [kFPre] = true := by
  decide +kernel

theorem kernel_ffold_checkUpdate :
    checkUpdate ⟨kFSec kFPost, kFSec kFPost⟩ [kFPre] [kFPre] = true := by
  decide +kernel

theorem kernel_ffold_refines :
    ObjRefines ⟨(kFSec kFPost).update [kFPre], (kFSec kFPost).update [kFPre]⟩
      ⟨kFSec kFPost, kFSec kFPost⟩ :=
  checkUpdate_sound kernel_ffold_checkUpdate

/-- The root of the return fold is not loaded at the end of the block: refused. -/
example : secCheckUpdate (kRSec { kRPost with blocks := kRPost.blocks.map fun b =>
    if b.id == 1 then { b with body := b.body.dropLast } else b }) [kRPre] = false := by decide +kernel

/-- The entry fold's output takes another type for the parameter's block: refused. -/
example : secCheckUpdate (kFSec { kFPost with params := [(11, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "layout_2"))] })
    [kFPre] = false := by decide +kernel


/-! ## A pair that holds an enum

`@W = {i256, @E}` with `@E = enum {#A(i256), #B}`: `mk` returns a `@W` through a hidden output, which it stores with
`objStoreV` (the cells of the inactive payload are poison), and `get` takes one by value, which it loads at the start
(`ObjByvalTests`, `preV`/`postV`).  The kernel decides the check; the same pair with the store read as `objStore` is
refused. -/

def kVStructs : List (String × List Ty) :=
    [("E", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "E#0", Fe.Sonatina.Ty.struct "E#1"]),
     ("E#names", [Fe.Sonatina.Ty.struct "A", Fe.Sonatina.Ty.struct "B"]),
     ("E#0", [Fe.Sonatina.Ty.int 256]),
     ("E#1", []),
     ("W", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.enum "E"])]

def kVMkPre : HFunc :=
    { name := "mk",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.struct "W"],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(1, Fe.Sonatina.Ty.enum "E")],
                              inst := Fe.Sonatina.H.HInst.enumMake
                                        "E"
                                        0
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 0)] },
                            { dsts := [(2, Fe.Sonatina.Ty.struct "W")],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.struct "W")
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 0),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 1)] }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 2]) }] }

def kVMkPost : HFunc :=
    { name := "mk",
      params := [(10, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "W")), (0, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(1, Fe.Sonatina.Ty.enum "E")],
                              inst := Fe.Sonatina.H.HInst.enumMake
                                        "E"
                                        0
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 0)] },
                            { dsts := [(2, Fe.Sonatina.Ty.struct "W")],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.struct "W")
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 0),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 1)] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.objStoreV
                                        (Fe.Sonatina.Ty.struct "W")
                                        (Fe.Sonatina.Operand.var 10)
                                        (Fe.Sonatina.Operand.var 2) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kVGetPre : HFunc :=
    { name := "get",
      params := [(0, Fe.Sonatina.Ty.struct "W"), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.extractConst (Fe.Sonatina.Operand.var 0) 0 },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 3]) }] }

def kVGetPost : HFunc :=
    { name := "get",
      params := [(10, Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.struct "W")), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(12, Fe.Sonatina.Ty.struct "W")],
                              inst := Fe.Sonatina.H.HInst.objLoad
                                        (Fe.Sonatina.Ty.struct "W")
                                        (Fe.Sonatina.Operand.var 10) },
                            { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.extractConst (Fe.Sonatina.Operand.var 12) 0 },
                            { dsts := [(3, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 3]) }] }

def kVSec (a b : HFunc) : HSection := ⟨⟨kVStructs, [kMain, a, b], none, []⟩, "main", []⟩

theorem kernel_venum_secCheckUpdate :
    secCheckUpdate (kVSec kVMkPost kVGetPost) [kVMkPre, kVGetPre] = true := by
  decide +kernel

theorem kernel_venum_checkUpdate :
    checkUpdate ⟨kVSec kVMkPost kVGetPost, kVSec kVMkPost kVGetPost⟩ [kVMkPre, kVGetPre] [kVMkPre, kVGetPre] = true := by
  decide +kernel

theorem kernel_venum_refines :
    ObjRefines ⟨(kVSec kVMkPost kVGetPost).update [kVMkPre, kVGetPre],
      (kVSec kVMkPost kVGetPost).update [kVMkPre, kVGetPre]⟩ ⟨kVSec kVMkPost kVGetPost, kVSec kVMkPost kVGetPost⟩ :=
  checkUpdate_sound kernel_venum_checkUpdate

/-- The hidden output is stored with `objStore` at a type that holds an enum, which H does not read there: refused. -/
example : secCheckUpdate (kVSec { kVMkPost with blocks := kVMkPost.blocks.map fun b =>
    { b with body := b.body.map fun s => match s.inst with
      | .objStoreV ty o v => { s with inst := .objStore ty o v }
      | _ => s } } kVGetPost) [kVMkPre, kVGetPre] = false := by decide +kernel

/-- The by-value parameter is loaded at another type: refused. -/
example : secCheckUpdate (kVSec kVMkPost { kVGetPost with blocks := kVGetPost.blocks.map fun b =>
    { b with body := b.body.map fun s => match s.inst with
      | .objLoad _ o => { s with inst := .objLoad (Fe.Sonatina.Ty.enum "E") o }
      | _ => s } }) [kVMkPre, kVGetPre] = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.ObjByval.Tests
