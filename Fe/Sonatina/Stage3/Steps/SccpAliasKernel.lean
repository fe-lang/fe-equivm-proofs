import Fe.Sonatina.Stage3.Steps.SccpAlias

/-!
# A real optimized function, checked by the kernel (`s3/prune`, `sccp_fold`)

`tested` of `known_product_destructure_storage/Store` (corpus v20 `top265`, `-O1`), before and after its `sccp_fold` step, as the handover
reader reads them: the fold `v22 = add 3 1` is replaced by its constant, so `v23 = evm_sload v22` becomes `evm_sload 4` and the phi
argument `v22` becomes `4`, and the dead `add` is removed.  `tested_check` is the checker decided by the kernel; `tested_funcSim` is what
`checkFunc_sound` gives from it, with no hypothesis but that decision.
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def testedPre : HFunc :=
    { name := "tested",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 3]) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Operand.imm 256 255)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.brTable
                               (Fe.Sonatina.Operand.var 35)
                               (some 9)
                               [(Fe.Sonatina.Operand.imm 256 0, 2), (Fe.Sonatina.Operand.imm 256 1, 4)]) },
                 { id := 2,
                   phis := [{ dst := 17,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 36, 11), (Fe.Sonatina.Operand.imm 256 0, 0)] }],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 17]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 22]) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(37, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 37) 10 11) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 33) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 36]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 2) }] }

def testedPost : HFunc :=
    { name := "tested",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 3]) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Operand.imm 256 255)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.brTable
                               (Fe.Sonatina.Operand.var 35)
                               (some 9)
                               [(Fe.Sonatina.Operand.imm 256 0, 2), (Fe.Sonatina.Operand.imm 256 1, 4)]) },
                 { id := 2,
                   phis := [{ dst := 17,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 36, 11), (Fe.Sonatina.Operand.imm 256 0, 0)] }],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 17]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 4]) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(37, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 37) 10 11) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 33) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.imm 256 4, Fe.Sonatina.Operand.var 36]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 2) }] }

theorem tested_check : checkFunc [] [] testedPre testedPost = true := by decide +kernel

theorem tested_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) testedPost testedPre :=
  checkFunc_sound tested_check c I hc hg

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc [] [] testedPost testedPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.SccpAlias.Kernel
