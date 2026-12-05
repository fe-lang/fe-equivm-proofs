import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# A real demand round of `known_bits_simplify` (`KbDemand`, `s3/demand`)

`contract_runtime_root_FeNarrowAbi` (corpus v21 `feproofs/O1/FeNarrowAbi`, runtime), before and after its second
`known_bits_simplify` step (place 24, a demand round), as the handover reader reads them.  Block 47 masks a calldata word,
`v117 = and v22 255` (`v22 = evm_calldata_load 4`), whose only use `evm_signextend 0 v117` reads its low byte; the step makes the use
read `v22` and drops the mask.  `narrow_check`: the demand round's check, decided by the kernel; `narrow_old`: the alias check refuses
it (no claim bounds `v22`); `narrow_funcSim`: what `checkFunc_sound` gives, a simulation at the relation that carries pointer
validity, with no hypothesis on the frame.
-/

namespace Fe.Sonatina.Stage3.Place.KbDemand.Kernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def narrowPre : HFunc :=
  { name := "contract_runtime_root_FeNarrowAbi",
    params := [],
    rets := [],
    blocks := [{ id := 0,
                 phis := [],
                 body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.lt)
                                        (Fe.Sonatina.Operand.var 1)
                                        (Fe.Sonatina.Operand.imm 256 4)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
               { id := 2,
                 phis := [],
                 body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 0]) },
                          { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.shr)
                                        (Fe.Sonatina.Operand.imm 256 224)
                                        (Fe.Sonatina.Operand.var 4)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.brTable
                             (Fe.Sonatina.Operand.var 6)
                             (some 3)
                             [(Fe.Sonatina.Operand.imm 256 1192718507, 9),
                              (Fe.Sonatina.Operand.imm 256 3048534363, 15),
                              (Fe.Sonatina.Operand.imm 256 3438394775, 25),
                              (Fe.Sonatina.Operand.imm 256 3525076283, 34)]) },
               { id := 3,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 9,
                 phis := [],
                 body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(15, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 14)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 11 10) },
               { id := 10,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 11,
                 phis := [],
                 body := [{ dsts := [(16, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 16)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(21, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 19)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 21) 12 13) },
               { id := 12,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 13,
                 phis := [],
                 body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(104, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.and)
                                        (Fe.Sonatina.Operand.var 22)
                                        (Fe.Sonatina.Operand.imm 256 255)) },
                          { dsts := [(106, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.and)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.imm 256 128)) },
                          { dsts := [(107, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 106)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 107) 44 43) },
               { id := 43,
                 phis := [],
                 body := [{ dsts := [(109, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.or)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.imm
                                          256
                                          115792089237316195423570985008687907853269984665640564039457584007913129639680)) },
                          { dsts := [(110, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 109)
                                        (Fe.Sonatina.Operand.var 22)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 110) 47 45) },
               { id := 44,
                 phis := [],
                 body := [{ dsts := [(111, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.var 22)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 111) 47 46) },
               { id := 45,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 46,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 47,
                 phis := [],
                 body := [{ dsts := [(117, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.and)
                                        (Fe.Sonatina.Operand.var 22)
                                        (Fe.Sonatina.Operand.imm 256 255)) },
                          { dsts := [(28, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 28)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(120, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.evmSignExtend)
                                        (Fe.Sonatina.Operand.imm 256 0)
                                        (Fe.Sonatina.Operand.var 117)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 29)
                                        (Fe.Sonatina.Operand.var 120)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 15,
                 phis := [],
                 body := [{ dsts := [(37, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(38, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 37)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 38) 17 16) },
               { id := 16,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 17,
                 phis := [],
                 body := [{ dsts := [(39, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 39)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(43, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 42)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 43) 18 19) },
               { id := 18,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 19,
                 phis := [],
                 body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(46, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.gt)
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Operand.imm 256 255)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 46) 22 21) },
               { id := 21,
                 phis := [],
                 body := [{ dsts := [(52, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 52)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 53)
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 22,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 25,
                 phis := [],
                 body := [{ dsts := [(60, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(61, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 60)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 61) 27 26) },
               { id := 26,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 27,
                 phis := [],
                 body := [{ dsts := [(62, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 62)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(66, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 66) 28 29) },
               { id := 28,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 29,
                 phis := [],
                 body := [{ dsts := [(67, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(68, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 67)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 68) 32 30) },
               { id := 30,
                 phis := [],
                 body := [{ dsts := [(69, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 67)
                                        (Fe.Sonatina.Operand.imm 256 1)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 69) 32 31) },
               { id := 31,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 32,
                 phis := [{ dst := 70,
                            ty := Fe.Sonatina.Ty.int 256,
                            incoming := [(Fe.Sonatina.Operand.imm 256 0, 29), (Fe.Sonatina.Operand.imm 256 1, 30)] }],
                 body := [{ dsts := [(75, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(76, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 75)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 76)
                                        (Fe.Sonatina.Operand.var 70)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 34,
                 phis := [],
                 body := [{ dsts := [(82, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(83, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 82)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 83) 36 35) },
               { id := 35,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 36,
                 phis := [],
                 body := [{ dsts := [(84, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(87, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 84)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(88, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 87)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 88) 37 38) },
               { id := 37,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 38,
                 phis := [],
                 body := [{ dsts := [(89, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(91, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.shr)
                                        (Fe.Sonatina.Operand.imm 256 160)
                                        (Fe.Sonatina.Operand.var 89)) },
                          { dsts := [(92, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 91)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 92) 40 39) },
               { id := 39,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 40,
                 phis := [],
                 body := [{ dsts := [(97, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(98, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 97)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 98)
                                        (Fe.Sonatina.Operand.var 89)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 98) (Fe.Sonatina.Operand.imm 256 32)) }] }

def narrowPost : HFunc :=
  { name := "contract_runtime_root_FeNarrowAbi",
    params := [],
    rets := [],
    blocks := [{ id := 0,
                 phis := [],
                 body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.lt)
                                        (Fe.Sonatina.Operand.var 1)
                                        (Fe.Sonatina.Operand.imm 256 4)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
               { id := 2,
                 phis := [],
                 body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 0]) },
                          { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.shr)
                                        (Fe.Sonatina.Operand.imm 256 224)
                                        (Fe.Sonatina.Operand.var 4)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.brTable
                             (Fe.Sonatina.Operand.var 6)
                             (some 3)
                             [(Fe.Sonatina.Operand.imm 256 1192718507, 9),
                              (Fe.Sonatina.Operand.imm 256 3048534363, 15),
                              (Fe.Sonatina.Operand.imm 256 3438394775, 25),
                              (Fe.Sonatina.Operand.imm 256 3525076283, 34)]) },
               { id := 3,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 9,
                 phis := [],
                 body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(15, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 14)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 11 10) },
               { id := 10,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 11,
                 phis := [],
                 body := [{ dsts := [(16, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 16)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(21, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 19)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 21) 12 13) },
               { id := 12,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 13,
                 phis := [],
                 body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(104, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.and)
                                        (Fe.Sonatina.Operand.var 22)
                                        (Fe.Sonatina.Operand.imm 256 255)) },
                          { dsts := [(106, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.and)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.imm 256 128)) },
                          { dsts := [(107, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 106)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 107) 44 43) },
               { id := 43,
                 phis := [],
                 body := [{ dsts := [(109, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.or)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.imm
                                          256
                                          115792089237316195423570985008687907853269984665640564039457584007913129639680)) },
                          { dsts := [(110, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 109)
                                        (Fe.Sonatina.Operand.var 22)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 110) 47 45) },
               { id := 44,
                 phis := [],
                 body := [{ dsts := [(111, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 104)
                                        (Fe.Sonatina.Operand.var 22)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 111) 47 46) },
               { id := 45,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 46,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 47,
                 phis := [],
                 body := [{ dsts := [(28, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 28)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(120, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.evmSignExtend)
                                        (Fe.Sonatina.Operand.imm 256 0)
                                        (Fe.Sonatina.Operand.var 22)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 29)
                                        (Fe.Sonatina.Operand.var 120)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 15,
                 phis := [],
                 body := [{ dsts := [(37, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(38, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 37)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 38) 17 16) },
               { id := 16,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 17,
                 phis := [],
                 body := [{ dsts := [(39, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 39)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(43, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 42)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 43) 18 19) },
               { id := 18,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 19,
                 phis := [],
                 body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(46, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.gt)
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Operand.imm 256 255)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 46) 22 21) },
               { id := 21,
                 phis := [],
                 body := [{ dsts := [(52, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 52)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 53)
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 22,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 25,
                 phis := [],
                 body := [{ dsts := [(60, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(61, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 60)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 61) 27 26) },
               { id := 26,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 27,
                 phis := [],
                 body := [{ dsts := [(62, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 62)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(66, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 66) 28 29) },
               { id := 28,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 29,
                 phis := [],
                 body := [{ dsts := [(67, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(68, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 67)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 68) 32 30) },
               { id := 30,
                 phis := [],
                 body := [{ dsts := [(69, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.eq)
                                        (Fe.Sonatina.Operand.var 67)
                                        (Fe.Sonatina.Operand.imm 256 1)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 69) 32 31) },
               { id := 31,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 32,
                 phis := [{ dst := 70,
                            ty := Fe.Sonatina.Ty.int 256,
                            incoming := [(Fe.Sonatina.Operand.imm 256 0, 29), (Fe.Sonatina.Operand.imm 256 1, 30)] }],
                 body := [{ dsts := [(75, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(76, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 75)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 76)
                                        (Fe.Sonatina.Operand.var 70)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Operand.imm 256 32)) },
               { id := 34,
                 phis := [],
                 body := [{ dsts := [(82, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                          { dsts := [(83, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 82)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 83) 36 35) },
               { id := 35,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 36,
                 phis := [],
                 body := [{ dsts := [(84, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                          { dsts := [(87, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.sub)
                                        (Fe.Sonatina.Operand.var 84)
                                        (Fe.Sonatina.Operand.imm 256 4)) },
                          { dsts := [(88, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.slt)
                                        (Fe.Sonatina.Operand.var 87)
                                        (Fe.Sonatina.Operand.imm 256 32)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 88) 37 38) },
               { id := 37,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 38,
                 phis := [],
                 body := [{ dsts := [(89, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.calldataLoad)
                                        [Fe.Sonatina.Operand.imm 256 4]) },
                          { dsts := [(91, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.shr)
                                        (Fe.Sonatina.Operand.imm 256 160)
                                        (Fe.Sonatina.Operand.var 89)) },
                          { dsts := [(92, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 91)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 92) 40 39) },
               { id := 39,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
               { id := 40,
                 phis := [],
                 body := [{ dsts := [(97, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [(98, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 97)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 98)
                                        (Fe.Sonatina.Operand.var 89)
                                        (Fe.Sonatina.Ty.int 256)) }],
                 term := Fe.Sonatina.H.HTerm.base
                           (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 98) (Fe.Sonatina.Operand.imm 256 32)) }] }

theorem narrow_check : checkFunc [] [] narrowPre narrowPost = true := by decide +kernel

theorem narrow_old : KbAlias.checkFuncT .int [] [] [] narrowPre narrowPost = false := by decide +kernel

theorem narrow_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) :
    FuncSimV c I narrowPost narrowPre :=
  checkFunc_sound narrow_check c I hc hg

end Fe.Sonatina.Stage3.Place.KbDemand.Kernel
