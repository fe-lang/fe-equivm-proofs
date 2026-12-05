import Fe.Sonatina.Stage3.Steps.Lsr

/-!
# A real function checked by the kernel (`s3/loops`)

`add_if_negative` of `Precompiles/Ecrecover` (corpus v21 `feproofs/O1`, the runtime section, place 56), before and after its
`loop_strength_reduce` step, as the handover reader reads them: the loop block reads `gep v59 0 v45` (the base `v59` a parameter `*[i256; 5]`,
stride 32); the pass makes the address a phi of the loop block, started from `ptr_to_int v59` in the preheader and stepped by `add _ 32`
in the loop block (it is its own latch), and the load and the store read it.  `fams` is the recurrence the compiler recorded
(`Lsr.famsFor` of the step's `strength`), as `repr` prints it.  `tested_check` is the checker decided by the kernel; `tested_funcSim` is what
`checkFunc_sound` gives from it, for every context whose struct types are the section's, with no other hypothesis: no loop, calldata
or code condition.
-/

namespace Fe.Sonatina.Stage3.Place.Lsr.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.LsrAlias

def structs : List (String × List Ty) :=
[("layout_0", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_1", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
 ("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_3", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2"]),
 ("layout_4", [Fe.Sonatina.Ty.int 256]),
 ("layout_5", [Fe.Sonatina.Ty.int 256]),
 ("layout_6", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_7", []),
 ("layout_8", [Fe.Sonatina.Ty.struct "layout_7"]),
 ("layout_9", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
 ("layout_10", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_9"]),
 ("layout_11", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_13", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.int 64]),
 ("layout_14", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_16", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2"]),
 ("layout_17", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5]),
 ("layout_15", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_15#0", Fe.Sonatina.Ty.struct "layout_15#1"]),
 ("layout_15#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_15#0", []),
 ("layout_15#1", [Fe.Sonatina.Ty.struct "layout_14"])]
def fams : List Fam :=
[{ hdr := 3,
   pre := 0,
   latch := 3,
   iv := 45,
   ivN := 39,
   step := 1,
   init := Fe.Sonatina.Operand.imm 256 0,
   base := 59,
   p := 95,
   initAddr := 94,
   stepValue := 96,
   stepBytes := 32,
   coeff := 32,
   c := 0 }]
def pre : HFunc :=
{ name := "add_if_negative",
  params := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
             (59, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
             (1, Fe.Sonatina.Ty.int 256)],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(74, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                        { dsts := [(75, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(63, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 192)
                                      (Fe.Sonatina.Operand.var 75)) },
                        { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sar)
                                      (Fe.Sonatina.Operand.imm 256 255)
                                      (Fe.Sonatina.Operand.var 63)) },
                        { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 65)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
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
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 56)) },
                        { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.codeCopy)
                                      [Fe.Sonatina.Operand.var 53,
                                       Fe.Sonatina.Operand.var 57,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(55, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 55)
                                      (Fe.Sonatina.Operand.var 67)) },
                        { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                        { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(68, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 30)
                                      (Fe.Sonatina.Operand.var 25)) },
                        { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 68)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 29)
                                      (Fe.Sonatina.Operand.var 69)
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
               body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 59)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                        { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(79, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 79) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(82, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                        { dsts := [(83, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 82) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(85, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                        { dsts := [(86, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 85) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(89, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 58)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 89)
                                      (Fe.Sonatina.Operand.var 77)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(90, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 90)
                                      (Fe.Sonatina.Operand.var 80)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 91)
                                      (Fe.Sonatina.Operand.var 83)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 92)
                                      (Fe.Sonatina.Operand.var 86)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 93)
                                      (Fe.Sonatina.Operand.var 88)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }
def post : HFunc :=
{ name := "add_if_negative",
  params := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
             (59, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
             (1, Fe.Sonatina.Ty.int 256)],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(74, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                        { dsts := [(75, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(63, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 192)
                                      (Fe.Sonatina.Operand.var 75)) },
                        { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sar)
                                      (Fe.Sonatina.Operand.imm 256 255)
                                      (Fe.Sonatina.Operand.var 63)) },
                        { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 65)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                        { dsts := [(94, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 59)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 3) },
             { id := 3,
               phis := [{ dst := 45,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 39, 3)] },
                        { dst := 95,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 94, 0), (Fe.Sonatina.Operand.var 96, 3)] }],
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
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 56)) },
                        { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.codeCopy)
                                      [Fe.Sonatina.Operand.var 53,
                                       Fe.Sonatina.Operand.var 57,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(55, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 55)
                                      (Fe.Sonatina.Operand.var 67)) },
                        { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                        { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 95) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(68, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 30)
                                      (Fe.Sonatina.Operand.var 25)) },
                        { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 68)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 95)
                                      (Fe.Sonatina.Operand.var 69)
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
                                      (Fe.Sonatina.Operand.imm 256 5)) },
                        { dsts := [(96, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 95)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 47) 3 4) },
             { id := 4,
               phis := [],
               body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 59)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                        { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(79, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 79) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(82, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                        { dsts := [(83, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 82) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(85, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 59)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                        { dsts := [(86, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 85) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(89, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 58)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 89)
                                      (Fe.Sonatina.Operand.var 77)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(90, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 90)
                                      (Fe.Sonatina.Operand.var 80)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 91)
                                      (Fe.Sonatina.Operand.var 83)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 92)
                                      (Fe.Sonatina.Operand.var 86)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                    (Fe.Sonatina.Operand.var 58)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 93)
                                      (Fe.Sonatina.Operand.var 88)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

theorem tested_check : checkFunc structs fams pre post = true := by decide +kernel

theorem tested_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) post pre :=
  checkFunc_sound tested_check c I hc

-- the other way round is no refinement the check accepts (the input defines a statement the output lacks)
example : checkFunc structs fams post pre = false := by decide +kernel

-- without the recorded recurrence the replaced address is not read
example : checkFunc structs [] pre post = false := by decide +kernel

-- a recorded coefficient of the wrong size
example : checkFunc structs (fams.map fun F => { F with coeff := F.coeff + 32 }) pre post = false := by decide +kernel

-- a recorded constant of the wrong size
example : checkFunc structs (fams.map fun F => { F with c := F.c + 32 }) pre post = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Lsr.Kernel
