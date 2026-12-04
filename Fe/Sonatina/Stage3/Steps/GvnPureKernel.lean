import Fe.Sonatina.Stage3.Steps.Gvn

/-!
# A real function with a pure instruction merged, checked by the kernel (`s3/gvn`, stage G2)

`copy_dynamic_payload_from_with_input_len` of `dynamic_offset_overflow/OffsetProbe` (corpus v21 `top265`, the runtime section, place 47),
before and after its `gvn_rewrite` step, as the handover reader reads them: the step merges `v24 = sub 160 v1` into the identical `v16` of
a dominating block and renames the uses.  `v1` is a parameter declared `i256`, which in H may hold a pointer: the value of the `sub` is
then an integer computed from the pointer's word, which is why the check runs at `Rel.eqSubV` (the word of a pointer into an existing
block does not change along a run).  `pure_check` is the checker decided by the kernel (the section's struct types and globals, and the
symbols the section declares); `pure_funcSim` is what `checkFunc_sound` gives from it: the output refines the input at `Rel.eqSubV` (for
the calls that keep pointers valid), for every context that has that module's structs and globals and declares those symbols, with no
other hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn.PureKernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.int 256]),
     ("layout_5", []),
     ("layout_6", [Fe.Sonatina.Ty.struct "layout_5"])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    []

/-- The symbols the section declares. -/
def syms : List String :=
    ["%contract_runtime_root_OffsetProbe", ".", "%copy_dynamic_payload_from_with_input_len", "%copy_dynamic_bytes"]

/-- The function before the step. -/
def pre : HFunc :=
    { name := "copy_dynamic_payload_from_with_input_len",
      params := [(62, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(15, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 160)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 9 12) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 160)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 23 36) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 9 11) },
                 { id := 23,
                   phis := [],
                   body := [{ dsts := [(24, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 62)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 24)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 33 35) },
                 { id := 33,
                   phis := [],
                   body := [{ dsts := [(29, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 27)
                                        (Fe.Sonatina.Operand.var 24) },
                            { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 24)) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 256)
                                          (Fe.Sonatina.Operand.var 31)) },
                            { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.var 29)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 36) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 27) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 36) },
                 { id := 36,
                   phis := [{ dst := 37,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 11),
                                           (Fe.Sonatina.Operand.var 34, 33),
                                           (Fe.Sonatina.Operand.var 35, 35)] }],
                   body := [{ dsts := [(64, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 65) 43 44) },
                 { id := 39,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 41,
                   phis := [],
                   body := [{ dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 63)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 56)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            115792089237316195423570985008687907853269984665640564039457584007913129639904)) },
                            { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 51)) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 53)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_dynamic_bytes"
                                          [Fe.Sonatina.Operand.var 62,
                                           Fe.Sonatina.Operand.imm 256 160,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 54,
                                           Fe.Sonatina.Operand.var 37,
                                           Fe.Sonatina.Operand.var 51]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 37]) },
                 { id := 42,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551552)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 44) 39 41) },
                 { id := 43,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 44,
                   phis := [],
                   body := [{ dsts := [(66, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 64)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 64)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 67) 43 45) },
                 { id := 45,
                   phis := [],
                   body := [{ dsts := [(42, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.var 66)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 42) 39 42) }] }

/-- The function after the step. -/
def post : HFunc :=
    { name := "copy_dynamic_payload_from_with_input_len",
      params := [(62, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(15, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 160)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 9 12) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 160)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 23 36) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 9 11) },
                 { id := 23,
                   phis := [],
                   body := [{ dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 62)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 33 35) },
                 { id := 33,
                   phis := [],
                   body := [{ dsts := [(29, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 27)
                                        (Fe.Sonatina.Operand.var 16) },
                            { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 16)) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 256)
                                          (Fe.Sonatina.Operand.var 31)) },
                            { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.var 29)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 36) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 27) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 36) },
                 { id := 36,
                   phis := [{ dst := 37,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 11),
                                           (Fe.Sonatina.Operand.var 34, 33),
                                           (Fe.Sonatina.Operand.var 35, 35)] }],
                   body := [{ dsts := [(64, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 65) 43 44) },
                 { id := 39,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 41,
                   phis := [],
                   body := [{ dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 63)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 56)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            115792089237316195423570985008687907853269984665640564039457584007913129639904)) },
                            { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 51)) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 53)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_dynamic_bytes"
                                          [Fe.Sonatina.Operand.var 62,
                                           Fe.Sonatina.Operand.imm 256 160,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 54,
                                           Fe.Sonatina.Operand.var 37,
                                           Fe.Sonatina.Operand.var 51]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 37]) },
                 { id := 42,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551552)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 44) 39 41) },
                 { id := 43,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 44,
                   phis := [],
                   body := [{ dsts := [(66, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 64)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 64)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 67) 43 45) },
                 { id := 45,
                   phis := [],
                   body := [{ dsts := [(42, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 37)
                                          (Fe.Sonatina.Operand.var 66)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 42) 39 42) }] }

theorem pure_check : checkFunc structs globals syms pre post = true := by decide +kernel

theorem pure_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hs : AdceH.SymsDeclared c syms) : FuncSimV c I post pre :=
  checkFunc_sound pure_check c I hc hg hs

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc structs globals syms post pre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Gvn.PureKernel
