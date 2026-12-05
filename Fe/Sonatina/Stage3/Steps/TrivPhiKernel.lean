import Fe.Sonatina.Stage3.Steps.TrivPhi

/-!
# A real function with trivial phis removed, checked by the kernel (`s3/cfgphi`)

`from_slice__g82cf` of `dyn_array_from_slice/Builder` (corpus v21 `top265`, the runtime section, place 59, the step of the `sccp` pass's
`cfg_cleanup`), before and after, as the handover reader reads them: five phis of two blocks with one incoming edge are removed, `v327 =
phi (0.i256 block347)` and `v335 = phi (0.i256 block181)` of an immediate and `v326 = phi (v317 block347)`, `v334 = phi (v194 block181)` and
`v333 = phi (v192 block181)` of a variable; their uses (the phis of the blocks they flow into) read the operand.  `Merge` refuses the pair and
the immediate-only `TrivPhi` of `74eab18` refused it.  `tested_check` is the checker decided by the kernel; `tested_funcSim` is what
`checkFunc_sound` gives from it, for every context that has that module's struct types and globals, with no other hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.TrivPhi.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def structs : List (String × List Ty) :=
[("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_1", [Fe.Sonatina.Ty.int 256]),
 ("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_3", [Fe.Sonatina.Ty.int 256]),
 ("layout_4", []),
 ("layout_5", [Fe.Sonatina.Ty.struct "layout_4"]),
 ("layout_6", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_7", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.struct "layout_0"]),
 ("layout_8", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])]
def globals : List HGlobal :=
[{ name := "$const_region_0",
   ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2,
   init := Fe.Sonatina.GInit.array [Fe.Sonatina.GInit.int 1, Fe.Sonatina.GInit.int 2] }]
def pre : HFunc :=
{ name := "from_slice__g82cf",
  params := [(306, Fe.Sonatina.Ty.int 256), (307, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(310, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(311, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 251)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(324, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 311)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 324) 107 106) },
             { id := 40,
               phis := [{ dst := 303,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 317, 347), (Fe.Sonatina.Operand.var 315, 74)] }],
               body := [{ dsts := [(142, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 52 54) },
             { id := 52,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 65) },
             { id := 54,
               phis := [],
               body := [{ dsts := [(143, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 303)) },
                        { dsts := [(144, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 143)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.memzero
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.var 303)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.var 307)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(190, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 310)
                                      (Fe.Sonatina.Operand.var 313)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 190) 179 181) },
             { id := 347,
               phis := [],
               body := [{ dsts := [(304, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 307)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 40 348) },
             { id := 74,
               phis := [],
               body := [{ dsts := [(136, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 299)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(302, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 136)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(332, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 331)
                                      (Fe.Sonatina.Operand.imm 256 96)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 302) 94 40) },
             { id := 348,
               phis := [{ dst := 327,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 347)] },
                        { dst := 326, ty := Fe.Sonatina.Ty.int 256, incoming := [(Fe.Sonatina.Operand.var 317, 347)] }],
               body := [{ dsts := [(328, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 327)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(329, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 328)) },
                        { dsts := [(330, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 329)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 94) },
             { id := 94,
               phis := [{ dst := 300,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 315, 74), (Fe.Sonatina.Operand.var 326, 348)] },
                        { dst := 299,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 136, 74), (Fe.Sonatina.Operand.var 327, 348)] },
                        { dst := 331,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 330, 348), (Fe.Sonatina.Operand.var 332, 74)] }],
               body := [{ dsts := [(129, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 299)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 129)) },
                        { dsts := [(132, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 130)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(133, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 331) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(315, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 300)
                                      (Fe.Sonatina.Operand.var 133)) },
                        { dsts := [(316, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 315)
                                      (Fe.Sonatina.Operand.var 300)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 316) 106 74) },
             { id := 106,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 107,
               phis := [],
               body := [{ dsts := [(317, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 310)) },
                        { dsts := [(318, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 317)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 318) 106 347) },
             { id := 139, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
             { id := 143,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 144, Fe.Sonatina.Operand.var 303]) },
             { id := 145,
               phis := [],
               body := [{ dsts := [(284, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 144) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(177, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 284)
                                      (Fe.Sonatina.Operand.var 307)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 177) 143 139) },
             { id := 146,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 151 145) },
             { id := 148,
               phis := [],
               body := [{ dsts := [(169, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.var 317)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 169) 139 146) },
             { id := 151,
               phis := [],
               body := [{ dsts := [(174, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 174) 145 139) },
             { id := 156,
               phis := [],
               body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 31)) },
                        { dsts := [(273, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 166)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 273) 148 139) },
             { id := 349,
               phis := [{ dst := 335,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 181)] },
                        { dst := 334, ty := Fe.Sonatina.Ty.int 256, incoming := [(Fe.Sonatina.Operand.var 194, 181)] },
                        { dst := 333, ty := Fe.Sonatina.Ty.int 256, incoming := [(Fe.Sonatina.Operand.var 192, 181)] }],
               body := [{ dsts := [(336, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 335)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(337, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 336)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 164) },
             { id := 164,
               phis := [{ dst := 296,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 239, 260), (Fe.Sonatina.Operand.var 333, 349)] },
                        { dst := 295,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 241, 260), (Fe.Sonatina.Operand.var 334, 349)] },
                        { dst := 294,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 322, 260), (Fe.Sonatina.Operand.var 335, 349)] },
                        { dst := 338,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 337, 349), (Fe.Sonatina.Operand.var 339, 260)] }],
               body := [{ dsts := [(186, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 294)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(187, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 186)) },
                        { dsts := [(319, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 294)) },
                        { dsts := [(320, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 251)
                                      (Fe.Sonatina.Operand.var 294)) },
                        { dsts := [(325, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 320)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 325) 206 22) },
             { id := 22,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 179,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 181,
               phis := [],
               body := [{ dsts := [(192, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 9)
                                      (Fe.Sonatina.Operand.var 310)) },
                        { dsts := [(194, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 310)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 156 349) },
             { id := 206,
               phis := [],
               body := [{ dsts := [(285, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 187)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(340, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(286, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 340) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(202, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 295)) },
                        { dsts := [(204, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 319)
                                      (Fe.Sonatina.Operand.var 313)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 204) 219 228) },
             { id := 219,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 221,
               phis := [],
               body := [{ dsts := [(209, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 9)
                                      (Fe.Sonatina.Operand.var 319)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 209)
                                      (Fe.Sonatina.Operand.var 202)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(216, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 286)
                                      (Fe.Sonatina.Operand.var 295)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 216) 235 237) },
             { id := 228,
               phis := [],
               body := [{ dsts := [(206, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 319)) },
                        { dsts := [(207, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 206)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 207) 219 221) },
             { id := 235,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 237,
               phis := [],
               body := [{ dsts := [(221, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 338) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(341, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(223, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 341) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(231, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 223)
                                      (Fe.Sonatina.Operand.var 286)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 231) 258 260) },
             { id := 258,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 260,
               phis := [],
               body := [{ dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.mcopy)
                                      [Fe.Sonatina.Operand.var 296,
                                       Fe.Sonatina.Operand.var 221,
                                       Fe.Sonatina.Operand.var 223]) },
                        { dsts := [(239, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 296)
                                      (Fe.Sonatina.Operand.var 286)) },
                        { dsts := [(241, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 295)
                                      (Fe.Sonatina.Operand.var 286)) },
                        { dsts := [(322, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 294)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(298, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 322)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(339, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 96)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 298) 164 156) }] }
def post : HFunc :=
{ name := "from_slice__g82cf",
  params := [(306, Fe.Sonatina.Ty.int 256), (307, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(310, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(311, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 251)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(324, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 311)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 324) 107 106) },
             { id := 40,
               phis := [{ dst := 303,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 317, 347), (Fe.Sonatina.Operand.var 315, 74)] }],
               body := [{ dsts := [(142, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 52 54) },
             { id := 52,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 65) },
             { id := 54,
               phis := [],
               body := [{ dsts := [(143, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 303)) },
                        { dsts := [(144, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 143)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.memzero
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.var 303)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.var 307)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 144)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(190, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 310)
                                      (Fe.Sonatina.Operand.var 313)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 190) 179 181) },
             { id := 347,
               phis := [],
               body := [{ dsts := [(304, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 307)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 40 348) },
             { id := 74,
               phis := [],
               body := [{ dsts := [(136, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 299)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(302, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 136)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(332, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 331)
                                      (Fe.Sonatina.Operand.imm 256 96)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 302) 94 40) },
             { id := 348,
               phis := [],
               body := [{ dsts := [(328, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.imm 256 0)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(329, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 328)) },
                        { dsts := [(330, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 329)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 94) },
             { id := 94,
               phis := [{ dst := 300,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 315, 74), (Fe.Sonatina.Operand.var 317, 348)] },
                        { dst := 299,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 136, 74), (Fe.Sonatina.Operand.imm 256 0, 348)] },
                        { dst := 331,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 330, 348), (Fe.Sonatina.Operand.var 332, 74)] }],
               body := [{ dsts := [(129, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 299)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 129)) },
                        { dsts := [(132, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 130)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(133, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 331) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(315, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 300)
                                      (Fe.Sonatina.Operand.var 133)) },
                        { dsts := [(316, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 315)
                                      (Fe.Sonatina.Operand.var 300)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 316) 106 74) },
             { id := 106,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 107,
               phis := [],
               body := [{ dsts := [(317, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 310)) },
                        { dsts := [(318, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 317)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 318) 106 347) },
             { id := 139, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
             { id := 143,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 144, Fe.Sonatina.Operand.var 303]) },
             { id := 145,
               phis := [],
               body := [{ dsts := [(284, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 144) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(177, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 284)
                                      (Fe.Sonatina.Operand.var 307)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 177) 143 139) },
             { id := 146,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 151 145) },
             { id := 148,
               phis := [],
               body := [{ dsts := [(169, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.var 317)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 169) 139 146) },
             { id := 151,
               phis := [],
               body := [{ dsts := [(174, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 174) 145 139) },
             { id := 156,
               phis := [],
               body := [{ dsts := [(166, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 303)
                                      (Fe.Sonatina.Operand.imm 256 31)) },
                        { dsts := [(273, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 166)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 273) 148 139) },
             { id := 349,
               phis := [],
               body := [{ dsts := [(336, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.imm 256 0)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(337, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 336)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 164) },
             { id := 164,
               phis := [{ dst := 296,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 239, 260), (Fe.Sonatina.Operand.var 192, 349)] },
                        { dst := 295,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 241, 260), (Fe.Sonatina.Operand.var 194, 349)] },
                        { dst := 294,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 322, 260), (Fe.Sonatina.Operand.imm 256 0, 349)] },
                        { dst := 338,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 337, 349), (Fe.Sonatina.Operand.var 339, 260)] }],
               body := [{ dsts := [(186, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.mul)
                                      (Fe.Sonatina.Operand.var 294)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [(187, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 306)
                                      (Fe.Sonatina.Operand.var 186)) },
                        { dsts := [(319, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 294)) },
                        { dsts := [(320, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 251)
                                      (Fe.Sonatina.Operand.var 294)) },
                        { dsts := [(325, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 320)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 325) 206 22) },
             { id := 22,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 179,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 181,
               phis := [],
               body := [{ dsts := [(192, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 9)
                                      (Fe.Sonatina.Operand.var 310)) },
                        { dsts := [(194, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 310)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 156 349) },
             { id := 206,
               phis := [],
               body := [{ dsts := [(285, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 187)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(340, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(286, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 340) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(202, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 295)) },
                        { dsts := [(204, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 319)
                                      (Fe.Sonatina.Operand.var 313)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 204) 219 228) },
             { id := 219,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 221,
               phis := [],
               body := [{ dsts := [(209, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 9)
                                      (Fe.Sonatina.Operand.var 319)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 209)
                                      (Fe.Sonatina.Operand.var 202)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(216, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 286)
                                      (Fe.Sonatina.Operand.var 295)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 216) 235 237) },
             { id := 228,
               phis := [],
               body := [{ dsts := [(206, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 319)) },
                        { dsts := [(207, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 206)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 207) 219 221) },
             { id := 235,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 237,
               phis := [],
               body := [{ dsts := [(221, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 338) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(341, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(223, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 341) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(231, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 223)
                                      (Fe.Sonatina.Operand.var 286)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 231) 258 260) },
             { id := 258,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 260,
               phis := [],
               body := [{ dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.mcopy)
                                      [Fe.Sonatina.Operand.var 296,
                                       Fe.Sonatina.Operand.var 221,
                                       Fe.Sonatina.Operand.var 223]) },
                        { dsts := [(239, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 296)
                                      (Fe.Sonatina.Operand.var 286)) },
                        { dsts := [(241, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 295)
                                      (Fe.Sonatina.Operand.var 286)) },
                        { dsts := [(322, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 294)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(298, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 322)
                                      (Fe.Sonatina.Operand.var 307)) },
                        { dsts := [(339, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 338)
                                      (Fe.Sonatina.Operand.imm 256 96)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 298) 164 156) }] }

theorem tested_check : checkFunc structs globals pre post = true := by decide +kernel

theorem tested_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) post pre :=
  checkFunc_sound tested_check c I hc hg

-- the other way round is no refinement the check accepts (the input defines phis the output lacks)
example : checkFunc structs globals post pre = false := by decide +kernel

/-- `post` with the operand `x` of the phis read as `y`. -/
def reread (x y : Nat) : HFunc :=
  { post with blocks := post.blocks.map fun b => { b with phis := b.phis.map fun φ =>
    { φ with incoming := φ.incoming.map fun q => if q.1 = .var x then (.var y, q.2) else q } } }

-- the output reads another variable than the removed phi's operand (`v315` for `v317`, in scope but not the phi's operand)
example : checkFunc structs globals pre (reread 317 315) = false := by decide +kernel

-- the output reads a variable `v194` that is not in scope where the removed phi `v326` was used
example : checkFunc structs globals pre (reread 317 194) = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.TrivPhi.Kernel
