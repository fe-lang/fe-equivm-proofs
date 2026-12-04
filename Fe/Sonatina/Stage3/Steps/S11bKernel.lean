import Fe.Sonatina.Stage3.Steps.S11b

/-!
# Real optimized functions, checked by the kernel (`s3/promote`)

Two functions of corpus v20 at `-O1`, before and after `promote_mallocs` (the `lowered` text brought up to the
pass, and the pass's `out`, as the handover reader reads them): `deposit` of `feproofs/O1/WETH9` (three sites, of
64, 64 and 32 bytes) and `direct_static` of `top265/storage_map_recursive_views/C` (one site of 64 bytes, in a
block that a branch reaches, with a recursive call).  `deposit_check` and `direct_static_check` are `S11b.checkFunc`
decided by the kernel; the `_funcSim` theorems are what `checkFunc_sound` gives from them, with no hypothesis but
that decision, and `deposit_refines` is the same for a section and `deposit_checkUpdate` for an object.
-/

namespace Fe.Sonatina.Stage3.Place.S11b.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def depositPre : HFunc :=
    { name := "deposit",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(17, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.caller) []) },
                            { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(170, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                            { dsts := [(171, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 170)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 171)
                                          (Fe.Sonatina.Operand.var 17)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 171)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 171, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [(10, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 42]) },
                            { dsts := [(11, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 19)) },
                            { dsts := [(174, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                            { dsts := [(175, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 174)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 175)
                                          (Fe.Sonatina.Operand.var 17)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 175)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 51)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(60, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 175, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.var 60, Fe.Sonatina.Operand.var 11]) },
                            { dsts := [(178, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(179, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 178)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 179)
                                          (Fe.Sonatina.Operand.var 19)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.log 2)
                                          [Fe.Sonatina.Operand.var 179,
                                           Fe.Sonatina.Operand.imm 256 32,
                                           Fe.Sonatina.Operand.imm
                                             256
                                             102222681472383059465863322013072701928378550215632170212813623808969952268444,
                                           Fe.Sonatina.Operand.var 17]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def depositPost : HFunc :=
    { name := "deposit",
      params := [],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(17, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.caller) []) },
                            { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(181, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2)) },
                            { dsts := [(182, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 181)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(171, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 182)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 171)
                                          (Fe.Sonatina.Operand.var 17)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 171)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 171, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [(10, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 42]) },
                            { dsts := [(11, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 10)
                                          (Fe.Sonatina.Operand.var 19)) },
                            { dsts := [(183, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2)) },
                            { dsts := [(184, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 183)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(175, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 184)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 175)
                                          (Fe.Sonatina.Operand.var 17)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 175)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 51)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(60, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 175, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.var 60, Fe.Sonatina.Operand.var 11]) },
                            { dsts := [(185, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1)) },
                            { dsts := [(186, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 185)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(179, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 186)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 179)
                                          (Fe.Sonatina.Operand.var 19)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.log 2)
                                          [Fe.Sonatina.Operand.var 179,
                                           Fe.Sonatina.Operand.imm 256 32,
                                           Fe.Sonatina.Operand.imm
                                             256
                                             102222681472383059465863322013072701928378550215632170212813623808969952268444,
                                           Fe.Sonatina.Operand.var 17]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def directStaticPre : HFunc :=
    { name := "direct_static",
      params := [(1, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256), (3, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(39, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 39) 62 4) },
                 { id := 62,
                   phis := [],
                   body := [{ dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                            { dsts := [(50, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 49)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 50)
                                          (Fe.Sonatina.Operand.var 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 50)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 50, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [(38, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 38]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "direct_static"
                                          [Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 43,
                                           Fe.Sonatina.Operand.var 3]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 19]) }] }

def directStaticPost : HFunc :=
    { name := "direct_static",
      params := [(1, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256), (3, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(39, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 39) 62 4) },
                 { id := 62,
                   phis := [],
                   body := [{ dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2)) },
                            { dsts := [(54, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 53)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(50, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 54)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 50)
                                          (Fe.Sonatina.Operand.var 3)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 50)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 27)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 50, Fe.Sonatina.Operand.imm 256 64]) },
                            { dsts := [(38, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 38]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "direct_static"
                                          [Fe.Sonatina.Operand.var 1,
                                           Fe.Sonatina.Operand.var 43,
                                           Fe.Sonatina.Operand.var 3]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 19]) }] }

theorem deposit_check : checkFunc depositPre depositPost = true := by decide +kernel

theorem direct_static_check : checkFunc directStaticPre directStaticPost = true := by decide +kernel

theorem deposit_funcSim (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.injPadSub c I) depositPost depositPre :=
  checkFunc_sound deposit_check c I

theorem direct_static_funcSim (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.injPadSub c I) directStaticPost directStaticPre :=
  checkFunc_sound direct_static_check c I

/-- A section made of the function, and the same for an object. -/
def sec (f : HFunc) : HSection := ⟨⟨[], [f], none, []⟩, "deposit", []⟩

theorem deposit_secCheckUpdate : secCheckUpdate (sec depositPost) [depositPre] = true := by
  decide +kernel

theorem deposit_checkUpdate :
    checkUpdate ⟨sec depositPost, sec depositPost⟩ [depositPre] [depositPre] = true := by
  decide +kernel

theorem deposit_refines : H.SecRefines ((sec depositPost).update [depositPre]) (sec depositPost) :=
  secCheckUpdate_sound deposit_secCheckUpdate

theorem deposit_objRefines :
    ObjRefines ⟨(sec depositPost).update [depositPre], (sec depositPost).update [depositPre]⟩
      ⟨sec depositPost, sec depositPost⟩ :=
  checkUpdate_sound deposit_checkUpdate

/-- The other direction is refused: a function is not the promotion of its promotion. -/
example : checkFunc depositPost depositPre = false := by decide +kernel

/-- A function with a site of another size is refused. -/
example : checkFunc depositPre { depositPost with rets := [.int 256] } = false := by decide +kernel

/-! ## A site that is not a multiple of 32 bytes

`contract_runtime_root_Holder` of `feproofs/O1/WETH9` at corpus v21 (`-O1`), before and after `promote_mallocs`: five
sites of 32, 0, 36, 0 and 32 bytes, of which the sites of 32 bytes and the one of 36 bytes are promoted, to windows
of 1, 2 and 1 words (the 36-byte block grows to 64 bytes in the output); the two `evm_malloc 0` stay.  The check is
decided by the kernel, as `holder_funcSim` and `holder_refines` take it. -/

def holderPre : HFunc :=
    { name := "contract_runtime_root_Holder",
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
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 10 2) },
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
                               (some 10)
                               [(Fe.Sonatina.Operand.imm 256 1, 12)]) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(12, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 12) 14 13) },
                 { id := 13,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 14,
                   phis := [],
                   body := [{ dsts := [(13, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 13)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.slt)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.imm 256 64)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 15 16) },
                 { id := 15,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 16,
                   phis := [],
                   body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.imm 256 4]) },
                            { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 19)) },
                            { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 21)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 18 17) },
                 { id := 17,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 18,
                   phis := [],
                   body := [{ dsts := [(32, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            94482241256677223720308674365448432550660581809977780367718865401173155774464)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(106, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(107, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 106)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.imm 256 36]) },
                            { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.call)
                                          [Fe.Sonatina.Operand.imm 256 1000000,
                                           Fe.Sonatina.Operand.var 19,
                                           Fe.Sonatina.Operand.var 25,
                                           Fe.Sonatina.Operand.var 33,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.var 107,
                                           Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 53)) },
                            { dsts := [(55, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 54)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "decode_call_output" [Fe.Sonatina.Operand.var 55]) },
                            { dsts := [(60, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 36)) },
                            { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 60)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(64, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            20853193852723734048814770637610870652489083209607696777694672748161462697984)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.var 25)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(109, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(110, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 109)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.call)
                                          [Fe.Sonatina.Operand.imm 256 1000000,
                                           Fe.Sonatina.Operand.var 19,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 61,
                                           Fe.Sonatina.Operand.imm 256 36,
                                           Fe.Sonatina.Operand.var 110,
                                           Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(78, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 77)) },
                            { dsts := [(79, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 78)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "decode_call_output" [Fe.Sonatina.Operand.var 79]) },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.selfBalance) []) },
                            { dsts := [(85, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.returnWord (Fe.Sonatina.Operand.var 80) }] }

def holderPost : HFunc :=
    { name := "contract_runtime_root_Holder",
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
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 10 2) },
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
                               (some 10)
                               [(Fe.Sonatina.Operand.imm 256 1, 12)]) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 12,
                   phis := [],
                   body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                            { dsts := [(12, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 12) 14 13) },
                 { id := 13,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 14,
                   phis := [],
                   body := [{ dsts := [(13, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 13)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.slt)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.imm 256 64)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 15 16) },
                 { id := 15,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 16,
                   phis := [],
                   body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.imm 256 4]) },
                            { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 160)
                                          (Fe.Sonatina.Operand.var 19)) },
                            { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 21)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 18 17) },
                 { id := 17,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 18,
                   phis := [],
                   body := [{ dsts := [(115, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1)) },
                            { dsts := [(116, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 115)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 116)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            94482241256677223720308674365448432550660581809977780367718865401173155774464)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(106, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(107, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 106)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.imm 256 36]) },
                            { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.call)
                                          [Fe.Sonatina.Operand.imm 256 1000000,
                                           Fe.Sonatina.Operand.var 19,
                                           Fe.Sonatina.Operand.var 25,
                                           Fe.Sonatina.Operand.var 33,
                                           Fe.Sonatina.Operand.imm 256 4,
                                           Fe.Sonatina.Operand.var 107,
                                           Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 53)) },
                            { dsts := [(55, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 54)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "decode_call_output" [Fe.Sonatina.Operand.var 55]) },
                            { dsts := [(117, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 2)) },
                            { dsts := [(118, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 117)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 118)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(64, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.imm
                                            256
                                            20853193852723734048814770637610870652489083209607696777694672748161462697984)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 64)
                                          (Fe.Sonatina.Operand.var 25)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(109, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(110, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 109)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.call)
                                          [Fe.Sonatina.Operand.imm 256 1000000,
                                           Fe.Sonatina.Operand.var 19,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 61,
                                           Fe.Sonatina.Operand.imm 256 36,
                                           Fe.Sonatina.Operand.var 110,
                                           Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(78, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 77)) },
                            { dsts := [(79, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 78)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "decode_call_output" [Fe.Sonatina.Operand.var 79]) },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.selfBalance) []) },
                            { dsts := [(119, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 1)) },
                            { dsts := [(120, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 119)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) }],
                   term := Fe.Sonatina.H.HTerm.returnWord (Fe.Sonatina.Operand.var 80) }] }

theorem holder_check : checkFunc holderPre holderPost = true := by decide +kernel

theorem holder_funcSim (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.injPadSub c I) holderPost holderPre :=
  checkFunc_sound holder_check c I

theorem holder_secCheckUpdate : secCheckUpdate (sec holderPost) [holderPre] = true := by
  decide +kernel

theorem holder_refines : H.SecRefines ((sec holderPost).update [holderPre]) (sec holderPost) :=
  secCheckUpdate_sound holder_secCheckUpdate

/-- The other direction is refused. -/
example : checkFunc holderPost holderPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.S11b.Kernel
