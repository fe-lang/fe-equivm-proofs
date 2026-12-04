import Fe.Sonatina.Stage3.Steps.BranchPrune

/-!
# A real optimized function, checked by the kernel (`s3/prune`)

`update_word` of `feproofs/Os/Precompiles/EcrecoverPrecompile` (corpus v20, `-Os`), before and after its `sccp_prune` step, as the handover
reader reads them: two branches decided, `br 0.i1 block85 block83` (an immediate) and `br v399 block4 block5` with `v399 = is_zero 32.i256`
(a fold of an immediate), each made the `jump` it takes, and the blocks that leaves unreachable removed (40 blocks to 39).
`update_check` is the checker decided by the kernel; `update_funcSim` is what `checkFunc_sound` gives from it, with no hypothesis but that
decision.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def updatePre : HFunc :=
    { name := "update_word",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3")), (1, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.imm 1 0) 77 74) },
                 { id := 77, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
                 { id := 74,
                   phis := [],
                   body := [{ dsts := [(400, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 400) 4 5) },
                 { id := 2,
                   phis := [],
                   body := [{ dsts := [(417, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 417)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(458, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 224)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(460, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(461, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 460)) },
                            { dsts := [(462, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 458)
                                          (Fe.Sonatina.Operand.var 461)) },
                            { dsts := [(465, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 462)) },
                            { dsts := [(466, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 465)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(467, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 462)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(468, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 467)) },
                            { dsts := [(469, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 466)
                                          (Fe.Sonatina.Operand.var 468)) },
                            { dsts := [(471, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 469)) },
                            { dsts := [(472, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 471)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(473, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 469)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(474, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 473)) },
                            { dsts := [(475, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 472)
                                          (Fe.Sonatina.Operand.var 474)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 128)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(476, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(477, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 476)) },
                            { dsts := [(479, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 476)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(480, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 479)) },
                            { dsts := [(481, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 477)
                                          (Fe.Sonatina.Operand.var 480)) },
                            { dsts := [(482, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 481)) },
                            { dsts := [(483, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 482)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(484, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 481)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(485, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 484)) },
                            { dsts := [(486, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 483)
                                          (Fe.Sonatina.Operand.var 485)) },
                            { dsts := [(487, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 486)) },
                            { dsts := [(488, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 487)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(489, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 486)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(490, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 489)) },
                            { dsts := [(491, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 488)
                                          (Fe.Sonatina.Operand.var 490)) },
                            { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(492, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 31)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(493, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 492)) },
                            { dsts := [(495, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 492)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(496, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 495)) },
                            { dsts := [(497, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 493)
                                          (Fe.Sonatina.Operand.var 496)) },
                            { dsts := [(498, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 497)) },
                            { dsts := [(499, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 498)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(500, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 497)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(501, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 500)) },
                            { dsts := [(502, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 499)
                                          (Fe.Sonatina.Operand.var 501)) },
                            { dsts := [(503, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 502)) },
                            { dsts := [(504, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 503)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(505, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 502)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(506, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 505)) },
                            { dsts := [(507, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 504)
                                          (Fe.Sonatina.Operand.var 506)) },
                            { dsts := [(508, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 21)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(509, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 508)) },
                            { dsts := [(511, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 508)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(512, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 511)) },
                            { dsts := [(513, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 509)
                                          (Fe.Sonatina.Operand.var 512)) },
                            { dsts := [(514, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(515, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 514)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(516, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 513)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(517, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 516)) },
                            { dsts := [(518, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 515)
                                          (Fe.Sonatina.Operand.var 517)) },
                            { dsts := [(519, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 518)) },
                            { dsts := [(520, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 519)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(521, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 518)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(522, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 521)) },
                            { dsts := [(523, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 520)
                                          (Fe.Sonatina.Operand.var 522)) },
                            { dsts := [(418, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 74)) },
                            { dsts := [(48, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 74)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(419, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 48)) },
                            { dsts := [(407, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 419)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 407) 6 7) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(55, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(526, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 224)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(528, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 55)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(529, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 528)) },
                            { dsts := [(530, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 526)
                                          (Fe.Sonatina.Operand.var 529)) },
                            { dsts := [(531, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 530)) },
                            { dsts := [(532, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 531)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(533, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 530)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(534, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 533)) },
                            { dsts := [(535, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 532)
                                          (Fe.Sonatina.Operand.var 534)) },
                            { dsts := [(536, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 535)) },
                            { dsts := [(537, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 536)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(538, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 535)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(539, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 538)) },
                            { dsts := [(540, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 537)
                                          (Fe.Sonatina.Operand.var 539)) },
                            { dsts := [(58, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 128)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(541, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(542, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 541)) },
                            { dsts := [(544, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 541)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(545, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 544)) },
                            { dsts := [(546, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 542)
                                          (Fe.Sonatina.Operand.var 545)) },
                            { dsts := [(547, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 546)) },
                            { dsts := [(548, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 547)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(549, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 546)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(550, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 549)) },
                            { dsts := [(551, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 548)
                                          (Fe.Sonatina.Operand.var 550)) },
                            { dsts := [(552, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 551)) },
                            { dsts := [(553, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 552)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(554, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 551)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(555, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 554)) },
                            { dsts := [(556, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 553)
                                          (Fe.Sonatina.Operand.var 555)) },
                            { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(557, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(558, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 557)) },
                            { dsts := [(560, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 557)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(561, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 560)) },
                            { dsts := [(562, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 558)
                                          (Fe.Sonatina.Operand.var 561)) },
                            { dsts := [(563, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 562)) },
                            { dsts := [(564, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 563)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(565, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 562)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(566, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 565)) },
                            { dsts := [(567, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 564)
                                          (Fe.Sonatina.Operand.var 566)) },
                            { dsts := [(568, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 567)) },
                            { dsts := [(569, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 568)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(570, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 567)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(571, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 570)) },
                            { dsts := [(572, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 569)
                                          (Fe.Sonatina.Operand.var 571)) },
                            { dsts := [(573, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(574, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 573)) },
                            { dsts := [(576, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 573)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(577, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 576)) },
                            { dsts := [(578, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 574)
                                          (Fe.Sonatina.Operand.var 577)) },
                            { dsts := [(579, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 578)) },
                            { dsts := [(580, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 579)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(581, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 578)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(582, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 581)) },
                            { dsts := [(583, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 580)
                                          (Fe.Sonatina.Operand.var 582)) },
                            { dsts := [(584, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 583)) },
                            { dsts := [(585, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 584)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(586, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 583)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(587, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 586)) },
                            { dsts := [(588, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 585)
                                          (Fe.Sonatina.Operand.var 587)) },
                            { dsts := [(66, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 540),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 556),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 572),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 588),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.imm 256 0)] },
                            { dsts := [(67, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 67)
                                          (Fe.Sonatina.Operand.var 66)
                                          (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)) },
                            { dsts := [(247, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(329, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 12) },
                 { id := 5,
                   phis := [],
                   body := [{ dsts := [(73, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 73) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(589, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 74)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(590, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.var 74)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 590) 24 33) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(83, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 83) 35 34) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(591, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 419)) },
                            { dsts := [(593, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [(594, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 593)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(143, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 143) 43 34) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(242, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "permute" [Fe.Sonatina.Operand.var 242]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 73)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 11) },
                 { id := 11, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) },
                 { id := 12,
                   phis := [{ dst := 372,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4),
                                           (Fe.Sonatina.Operand.var 610, 83),
                                           (Fe.Sonatina.Operand.var 610, 87)] },
                            { dst := 244,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 32, 4),
                                           (Fe.Sonatina.Operand.var 612, 83),
                                           (Fe.Sonatina.Operand.var 612, 87)] }],
                   body := [{ dsts := [(401, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 244)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 401) 14 13) },
                 { id := 13,
                   phis := [],
                   body := [{ dsts := [(248, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 247) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(250, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 248)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(427, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 250)) },
                            { dsts := [(255, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 427)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 255) 56 16) },
                 { id := 14, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) },
                 { id := 16, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 56) },
                 { id := 20,
                   phis := [{ dst := 296,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 60), (Fe.Sonatina.Operand.var 609, 64)] }],
                   body := [{ dsts := [(299, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 437)
                                          (Fe.Sonatina.Operand.imm 256 8)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 299) 23 22) },
                 { id := 22,
                   phis := [],
                   body := [{ dsts := [(415, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(432, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 415)) },
                            { dsts := [(308, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 432)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 23) },
                 { id := 23,
                   phis := [{ dst := 309,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 18446744073709551615, 20),
                                           (Fe.Sonatina.Operand.var 308, 22)] }],
                   body := [{ dsts := [(278, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 428)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(312, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 278)
                                          (Fe.Sonatina.Operand.var 296)) },
                            { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 312)
                                          (Fe.Sonatina.Operand.var 309)) },
                            { dsts := [(416, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 250)) },
                            { dsts := [(597, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 416)
                                          (Fe.Sonatina.Operand.var 313)) },
                            { dsts := [(598, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 597)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(433, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 248)) },
                            { dsts := [(326, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 433)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 326) 71 34) },
                 { id := 24,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 33,
                   phis := [],
                   body := [{ dsts := [(79, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 79) 4 2) },
                 { id := 34,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(87, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [(88, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 418] },
                            { dsts := [(89, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 88) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 89)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(420, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(97, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 420)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 97) 37 34) },
                 { id := 37,
                   phis := [],
                   body := [{ dsts := [(101, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 420] },
                            { dsts := [(102, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 101) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(104, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 101)
                                          (Fe.Sonatina.Operand.var 104)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(421, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [(111, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 421)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 111) 39 34) },
                 { id := 39,
                   phis := [],
                   body := [{ dsts := [(115, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 421] },
                            { dsts := [(116, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 115) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(118, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 116)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 115)
                                          (Fe.Sonatina.Operand.var 118)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(422, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [(125, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 422)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 125) 41 34) },
                 { id := 41,
                   phis := [],
                   body := [{ dsts := [(129, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 422] },
                            { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 129) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(132, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 130)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 129)
                                          (Fe.Sonatina.Operand.var 132)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 52) },
                 { id := 43,
                   phis := [],
                   body := [{ dsts := [(146, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [(147, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 418] },
                            { dsts := [(148, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 147) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(150, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 148)
                                          (Fe.Sonatina.Operand.var 594)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 147)
                                          (Fe.Sonatina.Operand.var 150)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(599, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [(600, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 599)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(158, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [(159, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 600)
                                          (Fe.Sonatina.Operand.var 158)) },
                            { dsts := [(423, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(163, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 423)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 163) 45 34) },
                 { id := 45,
                   phis := [],
                   body := [{ dsts := [(167, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 423] },
                            { dsts := [(168, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 167) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(170, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 168)
                                          (Fe.Sonatina.Operand.var 159)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 167)
                                          (Fe.Sonatina.Operand.var 170)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(601, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [(602, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 601)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(178, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [(179, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 602)
                                          (Fe.Sonatina.Operand.var 178)) },
                            { dsts := [(424, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [(183, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 424)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 183) 47 34) },
                 { id := 47,
                   phis := [],
                   body := [{ dsts := [(187, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 424] },
                            { dsts := [(188, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 187) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(190, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 188)
                                          (Fe.Sonatina.Operand.var 179)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 187)
                                          (Fe.Sonatina.Operand.var 190)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(603, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [(604, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 603)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(198, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [(199, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 604)
                                          (Fe.Sonatina.Operand.var 198)) },
                            { dsts := [(425, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [(203, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 425)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 203) 49 34) },
                 { id := 49,
                   phis := [],
                   body := [{ dsts := [(207, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 425] },
                            { dsts := [(208, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 207) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(210, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 208)
                                          (Fe.Sonatina.Operand.var 199)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 207)
                                          (Fe.Sonatina.Operand.var 210)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(215, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [(426, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [(220, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 426)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 220) 51 34) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [(224, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 426] },
                            { dsts := [(225, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 224) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(227, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 225)
                                          (Fe.Sonatina.Operand.var 215)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 224)
                                          (Fe.Sonatina.Operand.var 227)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 52) },
                 { id := 52,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 73)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(240, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 240) 9 11) },
                 { id := 56,
                   phis := [{ dst := 437,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 427, 16), (Fe.Sonatina.Operand.var 244, 13)] }],
                   body := [{ dsts := [(263, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 372)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(428, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 263)) },
                            { dsts := [(429, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 372)) },
                            { dsts := [(272, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 429)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 272) 60 34) },
                 { id := 60,
                   phis := [],
                   body := [{ dsts := [(275, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 67)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 429] },
                            { dsts := [(276, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 275) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(409, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 428)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 409) 20 61) },
                 { id := 61,
                   phis := [],
                   body := [{ dsts := [(431, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 429)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(286, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 431)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 286) 64 34) },
                 { id := 64,
                   phis := [],
                   body := [{ dsts := [(289, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 67)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 431] },
                            { dsts := [(290, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 289) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(606, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 428)) },
                            { dsts := [(608, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 606)
                                          (Fe.Sonatina.Operand.var 290)) },
                            { dsts := [(609, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 608)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 20) },
                 { id := 71,
                   phis := [],
                   body := [{ dsts := [(330, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 329)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 433] },
                            { dsts := [(331, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 330) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(333, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 331)
                                          (Fe.Sonatina.Operand.var 598)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 330)
                                          (Fe.Sonatina.Operand.var 333)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(610, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 372)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(611, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 610)
                                          (Fe.Sonatina.Operand.var 372)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 611) 24 72) },
                 { id := 72,
                   phis := [],
                   body := [{ dsts := [(612, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(613, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 437)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 613) 24 82) },
                 { id := 82,
                   phis := [],
                   body := [{ dsts := [(614, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 248)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(615, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Operand.var 248)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 615) 86 87) },
                 { id := 83,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "permute" [Fe.Sonatina.Operand.var 329]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 12) },
                 { id := 86,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 87,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(397, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 397) 83 12) }] }

def updatePost : HFunc :=
    { name := "update_word",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3")), (1, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 74) },
                 { id := 74,
                   phis := [],
                   body := [{ dsts := [(400, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 5) },
                 { id := 2,
                   phis := [],
                   body := [{ dsts := [(417, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 417)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(458, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 224)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(460, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(461, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 460)) },
                            { dsts := [(462, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 458)
                                          (Fe.Sonatina.Operand.var 461)) },
                            { dsts := [(465, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 462)) },
                            { dsts := [(466, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 465)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(467, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 462)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(468, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 467)) },
                            { dsts := [(469, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 466)
                                          (Fe.Sonatina.Operand.var 468)) },
                            { dsts := [(471, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 469)) },
                            { dsts := [(472, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 471)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(473, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 469)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(474, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 473)) },
                            { dsts := [(475, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 472)
                                          (Fe.Sonatina.Operand.var 474)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 128)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(476, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(477, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 476)) },
                            { dsts := [(479, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 476)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(480, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 479)) },
                            { dsts := [(481, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 477)
                                          (Fe.Sonatina.Operand.var 480)) },
                            { dsts := [(482, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 481)) },
                            { dsts := [(483, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 482)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(484, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 481)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(485, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 484)) },
                            { dsts := [(486, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 483)
                                          (Fe.Sonatina.Operand.var 485)) },
                            { dsts := [(487, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 486)) },
                            { dsts := [(488, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 487)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(489, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 486)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(490, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 489)) },
                            { dsts := [(491, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 488)
                                          (Fe.Sonatina.Operand.var 490)) },
                            { dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 21)) },
                            { dsts := [(492, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 31)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(493, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 492)) },
                            { dsts := [(495, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 492)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(496, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 495)) },
                            { dsts := [(497, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 493)
                                          (Fe.Sonatina.Operand.var 496)) },
                            { dsts := [(498, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 497)) },
                            { dsts := [(499, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 498)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(500, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 497)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(501, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 500)) },
                            { dsts := [(502, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 499)
                                          (Fe.Sonatina.Operand.var 501)) },
                            { dsts := [(503, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 502)) },
                            { dsts := [(504, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 503)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(505, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 502)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(506, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 505)) },
                            { dsts := [(507, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 504)
                                          (Fe.Sonatina.Operand.var 506)) },
                            { dsts := [(508, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 21)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(509, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 508)) },
                            { dsts := [(511, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 508)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(512, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 511)) },
                            { dsts := [(513, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 509)
                                          (Fe.Sonatina.Operand.var 512)) },
                            { dsts := [(514, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(515, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 514)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(516, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 513)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(517, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 516)) },
                            { dsts := [(518, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 515)
                                          (Fe.Sonatina.Operand.var 517)) },
                            { dsts := [(519, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 518)) },
                            { dsts := [(520, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 519)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(521, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 518)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(522, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 521)) },
                            { dsts := [(523, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 520)
                                          (Fe.Sonatina.Operand.var 522)) },
                            { dsts := [(418, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 74)) },
                            { dsts := [(48, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 74)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(419, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 48)) },
                            { dsts := [(407, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 419)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 407) 6 7) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(55, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(526, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 224)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(528, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 55)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(529, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 528)) },
                            { dsts := [(530, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 526)
                                          (Fe.Sonatina.Operand.var 529)) },
                            { dsts := [(531, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 530)) },
                            { dsts := [(532, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 531)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(533, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 530)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(534, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 533)) },
                            { dsts := [(535, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 532)
                                          (Fe.Sonatina.Operand.var 534)) },
                            { dsts := [(536, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 535)) },
                            { dsts := [(537, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 536)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(538, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 535)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(539, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 538)) },
                            { dsts := [(540, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 537)
                                          (Fe.Sonatina.Operand.var 539)) },
                            { dsts := [(58, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 128)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(541, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(542, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 541)) },
                            { dsts := [(544, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 541)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(545, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 544)) },
                            { dsts := [(546, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 542)
                                          (Fe.Sonatina.Operand.var 545)) },
                            { dsts := [(547, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 546)) },
                            { dsts := [(548, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 547)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(549, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 546)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(550, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 549)) },
                            { dsts := [(551, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 548)
                                          (Fe.Sonatina.Operand.var 550)) },
                            { dsts := [(552, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 551)) },
                            { dsts := [(553, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 552)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(554, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 551)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(555, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 554)) },
                            { dsts := [(556, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 553)
                                          (Fe.Sonatina.Operand.var 555)) },
                            { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(557, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(558, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 557)) },
                            { dsts := [(560, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 557)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(561, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 560)) },
                            { dsts := [(562, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 558)
                                          (Fe.Sonatina.Operand.var 561)) },
                            { dsts := [(563, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 562)) },
                            { dsts := [(564, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 563)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(565, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 562)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(566, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 565)) },
                            { dsts := [(567, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 564)
                                          (Fe.Sonatina.Operand.var 566)) },
                            { dsts := [(568, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 567)) },
                            { dsts := [(569, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 568)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(570, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 567)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(571, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 570)) },
                            { dsts := [(572, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 569)
                                          (Fe.Sonatina.Operand.var 571)) },
                            { dsts := [(573, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(574, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 573)) },
                            { dsts := [(576, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 573)
                                          (Fe.Sonatina.Operand.imm 256 4294967295)) },
                            { dsts := [(577, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 576)) },
                            { dsts := [(578, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 574)
                                          (Fe.Sonatina.Operand.var 577)) },
                            { dsts := [(579, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 578)) },
                            { dsts := [(580, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 579)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(581, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 578)
                                          (Fe.Sonatina.Operand.imm 256 281470681808895)) },
                            { dsts := [(582, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 16)
                                          (Fe.Sonatina.Operand.var 581)) },
                            { dsts := [(583, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 580)
                                          (Fe.Sonatina.Operand.var 582)) },
                            { dsts := [(584, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 583)) },
                            { dsts := [(585, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 584)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(586, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 583)
                                          (Fe.Sonatina.Operand.imm 256 71777214294589695)) },
                            { dsts := [(587, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 586)) },
                            { dsts := [(588, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 585)
                                          (Fe.Sonatina.Operand.var 587)) },
                            { dsts := [(66, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)],
                              inst := Fe.Sonatina.H.HInst.aggMake
                                        (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)
                                        [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 540),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 556),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 572),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 588),
                                         Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.imm 256 0)] },
                            { dsts := [(67, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 67)
                                          (Fe.Sonatina.Operand.var 66)
                                          (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)) },
                            { dsts := [(247, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(329, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 12) },
                 { id := 5,
                   phis := [],
                   body := [{ dsts := [(73, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_3"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 73) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(589, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 74)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(590, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.var 74)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 590) 24 33) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(83, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 83) 35 34) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(591, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 419)) },
                            { dsts := [(593, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [(594, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 593)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(143, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 143) 43 34) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(242, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "permute" [Fe.Sonatina.Operand.var 242]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 73)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 11) },
                 { id := 11, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) },
                 { id := 12,
                   phis := [{ dst := 372,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4),
                                           (Fe.Sonatina.Operand.var 610, 83),
                                           (Fe.Sonatina.Operand.var 610, 87)] },
                            { dst := 244,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 32, 4),
                                           (Fe.Sonatina.Operand.var 612, 83),
                                           (Fe.Sonatina.Operand.var 612, 87)] }],
                   body := [{ dsts := [(401, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 244)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 401) 14 13) },
                 { id := 13,
                   phis := [],
                   body := [{ dsts := [(248, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 247) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(250, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 248)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(427, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 8)
                                          (Fe.Sonatina.Operand.var 250)) },
                            { dsts := [(255, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 427)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 255) 56 16) },
                 { id := 14, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) },
                 { id := 16, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 56) },
                 { id := 20,
                   phis := [{ dst := 296,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 60), (Fe.Sonatina.Operand.var 609, 64)] }],
                   body := [{ dsts := [(299, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 437)
                                          (Fe.Sonatina.Operand.imm 256 8)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 299) 23 22) },
                 { id := 22,
                   phis := [],
                   body := [{ dsts := [(415, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(432, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 415)) },
                            { dsts := [(308, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 432)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 23) },
                 { id := 23,
                   phis := [{ dst := 309,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 18446744073709551615, 20),
                                           (Fe.Sonatina.Operand.var 308, 22)] }],
                   body := [{ dsts := [(278, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 428)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(312, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 278)
                                          (Fe.Sonatina.Operand.var 296)) },
                            { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 312)
                                          (Fe.Sonatina.Operand.var 309)) },
                            { dsts := [(416, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 250)) },
                            { dsts := [(597, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 416)
                                          (Fe.Sonatina.Operand.var 313)) },
                            { dsts := [(598, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 597)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(433, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 248)) },
                            { dsts := [(326, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 433)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 326) 71 34) },
                 { id := 24,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 33,
                   phis := [],
                   body := [{ dsts := [(79, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 79) 4 2) },
                 { id := 34,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(87, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [(88, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 418] },
                            { dsts := [(89, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 88) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 89)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(420, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(97, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 420)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 97) 37 34) },
                 { id := 37,
                   phis := [],
                   body := [{ dsts := [(101, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 420] },
                            { dsts := [(102, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 101) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(104, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 101)
                                          (Fe.Sonatina.Operand.var 104)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(421, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [(111, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 421)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 111) 39 34) },
                 { id := 39,
                   phis := [],
                   body := [{ dsts := [(115, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 421] },
                            { dsts := [(116, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 115) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(118, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 116)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 115)
                                          (Fe.Sonatina.Operand.var 118)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(422, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [(125, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 422)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 125) 41 34) },
                 { id := 41,
                   phis := [],
                   body := [{ dsts := [(129, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 87)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 422] },
                            { dsts := [(130, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 129) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(132, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 130)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 129)
                                          (Fe.Sonatina.Operand.var 132)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 52) },
                 { id := 43,
                   phis := [],
                   body := [{ dsts := [(146, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))) },
                            { dsts := [(147, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 418] },
                            { dsts := [(148, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 147) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(150, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 148)
                                          (Fe.Sonatina.Operand.var 594)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 147)
                                          (Fe.Sonatina.Operand.var 150)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(599, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [(600, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 599)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(158, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 475)) },
                            { dsts := [(159, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 600)
                                          (Fe.Sonatina.Operand.var 158)) },
                            { dsts := [(423, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(163, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 423)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 163) 45 34) },
                 { id := 45,
                   phis := [],
                   body := [{ dsts := [(167, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 423] },
                            { dsts := [(168, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 167) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(170, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 168)
                                          (Fe.Sonatina.Operand.var 159)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 167)
                                          (Fe.Sonatina.Operand.var 170)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(601, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [(602, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 601)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(178, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 491)) },
                            { dsts := [(179, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 602)
                                          (Fe.Sonatina.Operand.var 178)) },
                            { dsts := [(424, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [(183, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 424)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 183) 47 34) },
                 { id := 47,
                   phis := [],
                   body := [{ dsts := [(187, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 424] },
                            { dsts := [(188, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 187) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(190, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 188)
                                          (Fe.Sonatina.Operand.var 179)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 187)
                                          (Fe.Sonatina.Operand.var 190)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(603, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 419)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [(604, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 603)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(198, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 507)) },
                            { dsts := [(199, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 604)
                                          (Fe.Sonatina.Operand.var 198)) },
                            { dsts := [(425, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [(203, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 425)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 203) 49 34) },
                 { id := 49,
                   phis := [],
                   body := [{ dsts := [(207, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 425] },
                            { dsts := [(208, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 207) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(210, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 208)
                                          (Fe.Sonatina.Operand.var 199)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 207)
                                          (Fe.Sonatina.Operand.var 210)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(215, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 591)
                                          (Fe.Sonatina.Operand.var 523)) },
                            { dsts := [(426, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 418)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [(220, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 426)
                                          (Fe.Sonatina.Operand.imm 256 25)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 220) 51 34) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [(224, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 146)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 426] },
                            { dsts := [(225, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 224) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(227, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 225)
                                          (Fe.Sonatina.Operand.var 215)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 224)
                                          (Fe.Sonatina.Operand.var 227)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 52) },
                 { id := 52,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 73)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(240, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 589)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 240) 9 11) },
                 { id := 56,
                   phis := [{ dst := 437,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 427, 16), (Fe.Sonatina.Operand.var 244, 13)] }],
                   body := [{ dsts := [(263, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 372)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [(428, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 263)) },
                            { dsts := [(429, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 372)) },
                            { dsts := [(272, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 429)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 272) 60 34) },
                 { id := 60,
                   phis := [],
                   body := [{ dsts := [(275, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 67)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 429] },
                            { dsts := [(276, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 275) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(409, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 428)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 409) 20 61) },
                 { id := 61,
                   phis := [],
                   body := [{ dsts := [(431, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 429)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(286, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 431)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 286) 64 34) },
                 { id := 64,
                   phis := [],
                   body := [{ dsts := [(289, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 67)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 431] },
                            { dsts := [(290, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 289) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(606, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 428)) },
                            { dsts := [(608, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 606)
                                          (Fe.Sonatina.Operand.var 290)) },
                            { dsts := [(609, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 608)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 20) },
                 { id := 71,
                   phis := [],
                   body := [{ dsts := [(330, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 25))
                                        (Fe.Sonatina.Operand.var 329)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 433] },
                            { dsts := [(331, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 330) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(333, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.xor)
                                          (Fe.Sonatina.Operand.var 331)
                                          (Fe.Sonatina.Operand.var 598)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 330)
                                          (Fe.Sonatina.Operand.var 333)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(610, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 372)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(611, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 610)
                                          (Fe.Sonatina.Operand.var 372)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 611) 24 72) },
                 { id := 72,
                   phis := [],
                   body := [{ dsts := [(612, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(613, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 244)
                                          (Fe.Sonatina.Operand.var 437)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 613) 24 82) },
                 { id := 82,
                   phis := [],
                   body := [{ dsts := [(614, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 248)
                                          (Fe.Sonatina.Operand.var 437)) },
                            { dsts := [(615, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Operand.var 248)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 615) 86 87) },
                 { id := 83,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "permute" [Fe.Sonatina.Operand.var 329]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 12) },
                 { id := 86,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 87,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(397, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 614)
                                          (Fe.Sonatina.Operand.imm 256 136)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 397) 83 12) }] }

theorem update_check : checkFunc [] [] updatePre updatePost = true := by decide +kernel

theorem update_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) updatePost updatePre :=
  checkFunc_sound update_check c I hc hg

-- the other way round is no refinement the check accepts (the output has fewer blocks)
example : checkFunc [] [] updatePost updatePre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.BranchPrune.Kernel
