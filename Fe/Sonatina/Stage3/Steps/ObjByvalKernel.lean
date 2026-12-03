import Fe.Sonatina.Stage3.Steps.ObjByvalSound

/-!
# A real accepted section, checked by the kernel (`s3/s4b`)

Three functions of the `MultiToken` fixture's runtime section (corpus v18, `-O0`), before and after
`obj_byval_abi`: `impl_trait_SafeTransferFrom__decode_from__g8f43` returns an aggregate through a hidden
output, `decode_from_prechecked_head__g010c` calls it and returns the same way, and `decode_runtime_args__g0ca6`
calls that one.  `kernel_secCheckUpdate` is the check on the section made of them and a `main`, decided by the
kernel; `kernel_refines` is what `checkUpdate_sound` gives from it, with no hypothesis but that decision.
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

end Fe.Sonatina.Stage3.Place.ObjByval.Tests
