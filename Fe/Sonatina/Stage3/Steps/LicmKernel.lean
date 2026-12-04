import Fe.Sonatina.Stage3.Steps.Licm

/-!
# A real function checked by the kernel (`s3/licm`)

`add_if_negative__constref_a1_g3` of `Precompiles/Bn254Add` (corpus v21 `feproofs/O1`, the runtime section, place 48), before and after its
`licm` step, as the handover reader reads them: the loop's one `sym_addr` of the constant words of `$const_region_3` (`v54`) is hoisted
from block 3, the loop (one block, with its own back edge), to the end of block 0, the preheader, under the same id.  `add_check` is the checker decided by the kernel
(the section's struct types and globals; the one symbol the statement names); `add_funcSim` is what `checkFunc_sound` gives from it, for
every context that declares that symbol at an address below `2 ^ 256`, with no other hypothesis: no loop, calldata or code condition.
-/

namespace Fe.Sonatina.Stage3.Place.Licm.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_1", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.struct "layout_3", Fe.Sonatina.Ty.struct "layout_3", Fe.Sonatina.Ty.struct "layout_3"]),
     ("layout_5", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_6", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_5"]),
     ("layout_7", [Fe.Sonatina.Ty.struct "layout_3", Fe.Sonatina.Ty.int 64]),
     ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_10", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_11", [Fe.Sonatina.Ty.struct "layout_3", Fe.Sonatina.Ty.struct "layout_3"]),
     ("layout_12", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5]),
     ("layout_13", [Fe.Sonatina.Ty.enum "layout_8", Fe.Sonatina.Ty.enum "layout_8"]),
     ("__enum_lowered_layout_8_12",
      [Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256,
       Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_2#0", Fe.Sonatina.Ty.struct "layout_2#1"]),
     ("layout_2#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_2#0", []),
     ("layout_2#1", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2]),
     ("layout_8", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_8#0", Fe.Sonatina.Ty.struct "layout_8#1"]),
     ("layout_8#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_8#0", []),
     ("layout_8#1", [Fe.Sonatina.Ty.struct "layout_4"])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    [{ name := "$const_region_0",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2,
       init := Fe.Sonatina.GInit.array [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_1",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_2",
       ty := Fe.Sonatina.Ty.struct "layout_3",
       init := Fe.Sonatina.GInit.struct
                 [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_3",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 4332616871279656263,
                  Fe.Sonatina.GInit.int 2163322412065040948,
                  Fe.Sonatina.GInit.int 361514372735272409,
                  Fe.Sonatina.GInit.int 1806960190875503214,
                  Fe.Sonatina.GInit.int 48] },
     { name := "$__sonatina_const_words_const_region_3_3",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 8) 160,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 60,
                  Fe.Sonatina.GInit.int 32,
                  Fe.Sonatina.GInit.int (-116),
                  Fe.Sonatina.GInit.int 22,
                  Fe.Sonatina.GInit.int (-40),
                  Fe.Sonatina.GInit.int 124,
                  Fe.Sonatina.GInit.int (-3),
                  Fe.Sonatina.GInit.int 71,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 30,
                  Fe.Sonatina.GInit.int 5,
                  Fe.Sonatina.GInit.int (-86),
                  Fe.Sonatina.GInit.int 69,
                  Fe.Sonatina.GInit.int (-95),
                  Fe.Sonatina.GInit.int (-57),
                  Fe.Sonatina.GInit.int 42,
                  Fe.Sonatina.GInit.int 52,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 5,
                  Fe.Sonatina.GInit.int 4,
                  Fe.Sonatina.GInit.int 91,
                  Fe.Sonatina.GInit.int 104,
                  Fe.Sonatina.GInit.int 24,
                  Fe.Sonatina.GInit.int 21,
                  Fe.Sonatina.GInit.int (-123),
                  Fe.Sonatina.GInit.int (-39),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 25,
                  Fe.Sonatina.GInit.int 19,
                  Fe.Sonatina.GInit.int (-100),
                  Fe.Sonatina.GInit.int (-72),
                  Fe.Sonatina.GInit.int 76,
                  Fe.Sonatina.GInit.int 104,
                  Fe.Sonatina.GInit.int 10,
                  Fe.Sonatina.GInit.int 110,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 48] }]

/-- The symbol the hoisted `sym_addr` names. -/
def syms : List String := ["$__sonatina_const_words_const_region_3_3"]

def addPre : HFunc :=
    { name := "add_if_negative__constref_a1_g3",
      params := [(60, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (61, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 77)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sar)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 65)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 67)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 3) },
                 { id := 3,
                   phis := [{ dst := 45,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 39, 3)] }],
                   body := [{ dsts := [(54, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_3_3") },
                            { dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 45)) },
                            { dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 54)
                                          (Fe.Sonatina.Operand.var 56)) },
                            { dsts := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 58,
                                           Fe.Sonatina.Operand.var 57,
                                           Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(59, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 58) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 59)
                                          (Fe.Sonatina.Operand.var 69)) },
                            { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(70, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.var 25)) },
                            { dsts := [(71, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 70)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 71)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(47, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 47) 3 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(78, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [(79, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 78) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(81, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [(82, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 81) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(84, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [(85, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 84) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(87, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 87) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(90, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Operand.var 79)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 92)
                                          (Fe.Sonatina.Operand.var 82)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 93)
                                          (Fe.Sonatina.Operand.var 85)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(94, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 94)
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(95, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 95)
                                          (Fe.Sonatina.Operand.var 90)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def addPost : HFunc :=
    { name := "add_if_negative__constref_a1_g3",
      params := [(60, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (61, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 77)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sar)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 65)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 67)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_3_3") }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 3) },
                 { id := 3,
                   phis := [{ dst := 45,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 39, 3)] }],
                   body := [{ dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 45)) },
                            { dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 54)
                                          (Fe.Sonatina.Operand.var 56)) },
                            { dsts := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 58,
                                           Fe.Sonatina.Operand.var 57,
                                           Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(59, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 58) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 59)
                                          (Fe.Sonatina.Operand.var 69)) },
                            { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(70, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.var 25)) },
                            { dsts := [(71, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 70)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 71)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(47, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 47) 3 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(78, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [(79, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 78) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(81, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [(82, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 81) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(84, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [(85, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 84) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(87, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 61)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 87) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(90, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Operand.var 79)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 92)
                                          (Fe.Sonatina.Operand.var 82)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 93)
                                          (Fe.Sonatina.Operand.var 85)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(94, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 94)
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(95, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 60)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 95)
                                          (Fe.Sonatina.Operand.var 90)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

theorem add_check : checkFunc structs globals syms addPre addPost = true := by decide +kernel

theorem add_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hs : AdceH.SymsDeclared c syms) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) addPost addPre :=
  checkFunc_sound add_check c I hc hg hs

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc structs globals syms addPost addPre = false := by decide +kernel

-- without the symbol the check is not given, the `sym_addr` left in the loop is not removable
example : checkFunc structs globals [] addPre addPost = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Licm.Kernel
