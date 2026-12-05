import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# A real constructor step that only the bound on the code justifies (`known_bits_simplify`, `CodeFits`)

`contract_init_root_FeCodeScalar` (corpus v21 `feproofs/O1/FeCodeScalar`), before and after its `known_bits_simplify` step (the
aggregate cleanup, place 24), as the handover reader reads them.  Block 8 reads the creation bytes' size `v22 = sym_size .` and the
code size `v23 = evm_code_size`, and reverts where `lt v23 v22`; block 10, entered only on the other edge, takes the arguments'
length `v44 = sub v23 v22`, and the step removed its mask `v78 = and v44 (2 ^ 64 − 1)`.  `init_check` is the constructor's check
(`checkFunc true`, with the bound on the code) decided by the kernel (no record); `init_int` that the check without the bound refuses
(`checkFunc false`: the code size may be any word, and the difference too); `init_funcSim` what `checkFunc_sound` gives: a simulation
at the relation that carries pointer validity, with no hypothesis but that decision and the bounds on the calldata and the code.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.CodeKernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def initPre : HFunc :=
    { name := "contract_init_root_FeCodeScalar",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(18, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(42, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 18)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 42) 8 7) },
                 { id := 7,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize ".") },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [(24, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 22)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 24) 9 10) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(27, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 44)) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 28,
                                           Fe.Sonatina.Operand.var 22,
                                           Fe.Sonatina.Operand.var 44]) },
                            { dsts := [(78, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 44)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(79, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 78)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(56, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 79)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 56) 25 26) },
                 { id := 25,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 26,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 44)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 76) 30 27) },
                 { id := 27,
                   phis := [],
                   body := [{ dsts := [(64, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 44)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 64) 28 29) },
                 { id := 28,
                   phis := [],
                   body := [{ dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 28)
                                        (Fe.Sonatina.Operand.var 44) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 44)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 256)
                                          (Fe.Sonatina.Operand.var 67)) },
                            { dsts := [(70, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 69)
                                          (Fe.Sonatina.Operand.var 65)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 30) },
                 { id := 29,
                   phis := [],
                   body := [{ dsts := [(71, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 28) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 30) },
                 { id := 30,
                   phis := [{ dst := 72,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 26),
                                           (Fe.Sonatina.Operand.var 70, 28),
                                           (Fe.Sonatina.Operand.var 71, 29)] }],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 35)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 72)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symAddr "&FeCodeScalar_runtime") },
                            { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize "&FeCodeScalar_runtime") },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(81, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 80)
                                          (Fe.Sonatina.Operand.var 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 81) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 80)) },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 9,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(13, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 9)
                                          (Fe.Sonatina.Operand.var 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 13,
                                           Fe.Sonatina.Operand.var 36,
                                           Fe.Sonatina.Operand.imm 256 32]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 9) (Fe.Sonatina.Operand.var 80)) }] }

def initPost : HFunc :=
    { name := "contract_init_root_FeCodeScalar",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(18, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(42, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 18)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 42) 8 7) },
                 { id := 7,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize ".") },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.codeSize) []) },
                            { dsts := [(24, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 22)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 24) 9 10) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(27, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 44)) },
                            { dsts := [(28, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 28,
                                           Fe.Sonatina.Operand.var 22,
                                           Fe.Sonatina.Operand.var 44]) },
                            { dsts := [(56, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 44)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 56) 25 26) },
                 { id := 25,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 26,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 44)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 76) 30 27) },
                 { id := 27,
                   phis := [],
                   body := [{ dsts := [(64, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 44)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 64) 28 29) },
                 { id := 28,
                   phis := [],
                   body := [{ dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 28)
                                        (Fe.Sonatina.Operand.var 44) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 44)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 256)
                                          (Fe.Sonatina.Operand.var 67)) },
                            { dsts := [(70, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 69)
                                          (Fe.Sonatina.Operand.var 65)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 30) },
                 { id := 29,
                   phis := [],
                   body := [{ dsts := [(71, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 28) (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 30) },
                 { id := 30,
                   phis := [{ dst := 72,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 26),
                                           (Fe.Sonatina.Operand.var 70, 28),
                                           (Fe.Sonatina.Operand.var 71, 29)] }],
                   body := [{ dsts := [(35, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 35)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 72)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symAddr "&FeCodeScalar_runtime") },
                            { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.symSize "&FeCodeScalar_runtime") },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(81, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 80)
                                          (Fe.Sonatina.Operand.var 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 81) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 80)) },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 9,
                                           Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 2]) },
                            { dsts := [(13, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 9)
                                          (Fe.Sonatina.Operand.var 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 13,
                                           Fe.Sonatina.Operand.var 36,
                                           Fe.Sonatina.Operand.imm 256 32]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 9) (Fe.Sonatina.Operand.var 80)) }] }

theorem init_check : checkFunc true [] [] [] initPre initPost = true := by decide +kernel

/-- Without the bound on the code the mask is not redundant: the code size, and so the arguments' length, may be any word. -/
theorem init_int : checkFunc false [] [] [] initPre initPost = false := by decide +kernel

theorem init_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I)
    (hcs : CodeFits I) : FuncSimV c I initPost initPre :=
  checkFunc_sound init_check c I hc hg hcf fun _ => hcs

example : checkFunc true [] [] [] initPost initPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.KbAlias.CodeKernel
