import Fe.Sonatina.Stage3.Steps.BranchPruneRange

/-!
# A real optimized function, checked by the kernel (`s3/prune`, `range_branch_simplify`)

`contract_init_root_Probe` of `snapshot_view_call_effects` (`Probe`, corpus v20 `top265`, `-O1`), before and after its `range_branch_simplify`
step, as the handover reader reads them: two branches decided, `br v73 block20 block26` and `br v51 block27 block28`, each made the `jump` it
takes (`block26`, `block28`), and the blocks that leaves unreachable removed.  The conditions are comparisons of words the range claims bound
(`deriveHint`: derived from the statements, the comparisons of the branches that lead there and the phis, none of it trusted).
`probe_check` is the checker decided by the kernel; `probe_funcSim` is what `checkFuncR_sound` gives from it (a simulation at the relation
that carries pointer validity, `FuncSimV`), with no hypothesis but that decision and the bound on the calldata.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.RangeKernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def probePre : HFunc :=
    { name := "contract_init_root_Probe",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(5, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 6 5) },
                 { id := 5,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize ".") },
                            { dsts := [(10, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [(11, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 9)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 11) 7 8) },
                 { id := 7,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 9)) },
                            { dsts := [(16, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 31)) },
                            { dsts := [(17, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 17,
                                           Fe.Sonatina.Operand.var 9,
                                           Fe.Sonatina.Operand.var 31]) },
                            { dsts := [(43, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 31)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 43) 24 25) },
                 { id := 24,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 25,
                   phis := [],
                   body := [{ dsts := [(73, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 31)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 73) 20 26) },
                 { id := 26,
                   phis := [],
                   body := [{ dsts := [(51, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 31)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 51) 27 28) },
                 { id := 27,
                   phis := [],
                   body := [{ dsts := [(52, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 17)
                                        (Fe.Sonatina.Operand.var 31) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 31)) },
                            { dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 256)
                                          (Fe.Sonatina.Operand.var 54)) },
                            { dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 56)
                                          (Fe.Sonatina.Operand.var 52)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 29) },
                 { id := 28,
                   phis := [],
                   body := [{ dsts := [(58, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 17) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 29) },
                 { id := 29,
                   phis := [{ dst := 59,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 57, 27), (Fe.Sonatina.Operand.var 58, 28)] }],
                   body := [{ dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 59)) },
                            { dsts := [(62, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 61)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 62) 34 33) },
                 { id := 33,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 34,
                   phis := [],
                   body := [{ dsts := [(26, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 59)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            1461501637330902918203684832716283019655932542975)) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 26)
                                          (Fe.Sonatina.Operand.var 59)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 29) 20 19) },
                 { id := 19,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 20,
                   phis := [{ dst := 72,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 26, 34), (Fe.Sonatina.Operand.imm 256 0, 25)] }],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 72]) },
                            { dsts := [(1, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symAddr "&Probe_runtime") },
                            { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize "&Probe_runtime") }],
                   term := Fe.Sonatina.H.HTerm.returnCode (Fe.Sonatina.Operand.var 1) (Fe.Sonatina.Operand.var 2) }] }

def probePost : HFunc :=
    { name := "contract_init_root_Probe",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(5, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 28) 6 5) },
                 { id := 5,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 6,
                   phis := [],
                   body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize ".") },
                            { dsts := [(10, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [(11, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 9)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 11) 7 8) },
                 { id := 7,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(31, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 9)) },
                            { dsts := [(16, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 31)) },
                            { dsts := [(17, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 17,
                                           Fe.Sonatina.Operand.var 9,
                                           Fe.Sonatina.Operand.var 31]) },
                            { dsts := [(43, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 31)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 43) 24 25) },
                 { id := 24,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 25,
                   phis := [],
                   body := [{ dsts := [(73, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 31)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 26) },
                 { id := 26,
                   phis := [],
                   body := [{ dsts := [(51, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 31)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 28) },
                 { id := 28,
                   phis := [],
                   body := [{ dsts := [(58, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 17) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 29) },
                 { id := 29,
                   phis := [],
                   body := [{ dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 58)) },
                            { dsts := [(62, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 61)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 62) 34 33) },
                 { id := 33,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 34,
                   phis := [],
                   body := [{ dsts := [(26, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            1461501637330902918203684832716283019655932542975)) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 26)
                                          (Fe.Sonatina.Operand.var 58)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 29) 20 19) },
                 { id := 19,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 20,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 26]) },
                            { dsts := [(1, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symAddr "&Probe_runtime") },
                            { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize "&Probe_runtime") }],
                   term := Fe.Sonatina.H.HTerm.returnCode (Fe.Sonatina.Operand.var 1) (Fe.Sonatina.Operand.var 2) }] }

theorem probe_check : checkFuncR [] [] [] probePre probePost = true := by decide +kernel

theorem probe_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I probePost probePre :=
  checkFuncR_sound probe_check c I hc hg hcf

-- the other way round is no refinement the check accepts (the output has fewer blocks)
example : checkFuncR [] [] [] probePost probePre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.BranchPrune.RangeKernel
