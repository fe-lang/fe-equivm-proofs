import Fe.Sonatina.H.Syntax

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H

private noncomputable def b_1_0 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_1_1 : HBlock :=
  HBlock.mk 8 [] [HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.symSize ".")), HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 22) (Operand.var 21)))] (HTerm.base (Term.br (Operand.var 23) 9 10))

private noncomputable def b_1_2 : HBlock :=
  HBlock.mk 9 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_1_3 : HBlock :=
  HBlock.mk 19 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_1_4 : HBlock :=
  HBlock.mk 45 [] [HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 21])), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 49) (Operand.var 44) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3))

private noncomputable def b_1_5 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_1_6 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(8, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 4))), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 8) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.evm EvmOp.codeCopy [Operand.var 9, Operand.var 1, Operand.var 2])), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 9) (Operand.var 2))), HStmt.mk [] (HInst.base (Inst.evm EvmOp.mcopy [Operand.var 13, Operand.var 49, Operand.imm 256 32]))] (HTerm.base (Term.evmReturn (Operand.var 9) (Operand.var 4)))

private noncomputable def b_1_7 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(16, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1")), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 17)))] (HTerm.base (Term.br (Operand.var 55) 8 7))

private noncomputable def b_1_8 : HBlock :=
  HBlock.mk 22 [] [HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 56) (Operand.imm 256 0))), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 28)))] (HTerm.base (Term.br (Operand.var 29) 19 21))

private noncomputable def b_1_9 : HBlock :=
  HBlock.mk 45 [] [HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 0))), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 43]))] (HTerm.base (Term.jump 48))

private noncomputable def b_1_10 : HBlock :=
  HBlock.mk 11 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_1_11 : HBlock :=
  HBlock.mk 21 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 30 45))

private noncomputable def b_1_12 : HBlock :=
  HBlock.mk 30 [] [HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 0))), HStmt.mk [(35, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 34])), HStmt.mk [(37, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 0))), HStmt.mk [(38, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 35) (Operand.var 37)))] (HTerm.base (Term.br (Operand.var 38) 36 38))

private noncomputable def b_1_13 : HBlock :=
  HBlock.mk 36 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_1_14 : HBlock :=
  HBlock.mk 12 [] [HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21)), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 24)))] (HTerm.base (Term.br (Operand.var 27) 19 22))

private noncomputable def b_1_15 : HBlock :=
  HBlock.mk 22 [] [HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 24) (Operand.imm 256 0))), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 28)))] (HTerm.base (Term.br (Operand.var 29) 19 21))

private noncomputable def b_1_16 : HBlock :=
  HBlock.mk 38 [] [HStmt.mk [(39, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.var 35))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 16, Operand.var 39, Operand.var 24]))] (HTerm.base (Term.jump 48))

private noncomputable def b_1_17 : HBlock :=
  HBlock.mk 54 [] [HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 52))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 45) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3))

private noncomputable def b_1_18 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [(24, Ty.int 256), (25, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 22) (Operand.var 21)))] (HTerm.base (Term.br (Operand.var 25) 11 12))

private noncomputable def b_1_19 : HBlock :=
  HBlock.mk 21 [] [HStmt.mk [(30, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.imm 1 0) 30 45))

private noncomputable def b_1_20 : HBlock :=
  HBlock.mk 30 [] [HStmt.mk [(32, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(33, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 32)), HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 33) (Operand.imm 256 0))), HStmt.mk [(35, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 34])), HStmt.mk [(37, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 0))), HStmt.mk [(38, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 35) (Operand.var 37)))] (HTerm.base (Term.br (Operand.var 38) 36 38))

private noncomputable def b_1_21 : HBlock :=
  HBlock.mk 45 [] [HStmt.mk [(41, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(42, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 41)), HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 42) (Operand.imm 256 0))), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 43]))] (HTerm.base (Term.jump 48))

private noncomputable def b_1_22 : HBlock :=
  HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(46, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 45)]), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(50, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256)), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 50) (Operand.var 45)), HStmt.mk [(51, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 50)), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54))

private noncomputable def b_1_23 : HBlock :=
  HBlock.mk 54 [] [HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 52))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 51) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3))

private noncomputable def b_1_24 : HBlock :=
  HBlock.mk 30 [] [HStmt.mk [(32, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 0))), HStmt.mk [(35, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 34])), HStmt.mk [(37, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 0))), HStmt.mk [(38, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 35) (Operand.var 37)))] (HTerm.base (Term.br (Operand.var 38) 36 38))

private noncomputable def b_1_25 : HBlock :=
  HBlock.mk 45 [] [HStmt.mk [(41, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 0))), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 43]))] (HTerm.base (Term.jump 48))

private noncomputable def b_1_26 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(16, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1")), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 17) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 7 8))

private noncomputable def b_1_27 : HBlock :=
  HBlock.mk 0 [] [] (HTerm.base (Term.jump 1))

private noncomputable def b_1_28 : HBlock :=
  HBlock.mk 13 [] [] (HTerm.base (Term.jump 14))

private noncomputable def b_1_29 : HBlock :=
  HBlock.mk 14 [] [] (HTerm.base (Term.jump 15))

private noncomputable def b_1_30 : HBlock :=
  HBlock.mk 15 [] [] (HTerm.base (Term.jump 16))

private noncomputable def b_1_31 : HBlock :=
  HBlock.mk 17 [] [] (HTerm.base (Term.jump 18))

private noncomputable def b_1_32 : HBlock :=
  HBlock.mk 18 [] [] (HTerm.base (Term.jump 19))

private noncomputable def b_1_33 : HBlock :=
  HBlock.mk 20 [] [] (HTerm.base (Term.jump 21))

private noncomputable def b_1_34 : HBlock :=
  HBlock.mk 23 [] [] (HTerm.base (Term.jump 24))

private noncomputable def b_1_35 : HBlock :=
  HBlock.mk 24 [] [] (HTerm.base (Term.jump 25))

private noncomputable def b_1_36 : HBlock :=
  HBlock.mk 25 [] [] (HTerm.base (Term.jump 26))

private noncomputable def b_1_37 : HBlock :=
  HBlock.mk 26 [] [] (HTerm.base (Term.jump 27))

private noncomputable def b_1_38 : HBlock :=
  HBlock.mk 28 [] [] (HTerm.base (Term.jump 29))

private noncomputable def b_1_39 : HBlock :=
  HBlock.mk 29 [] [] (HTerm.base (Term.jump 30))

private noncomputable def b_1_40 : HBlock :=
  HBlock.mk 31 [] [] (HTerm.base (Term.jump 32))

private noncomputable def b_1_41 : HBlock :=
  HBlock.mk 32 [] [] (HTerm.base (Term.jump 33))

private noncomputable def b_1_42 : HBlock :=
  HBlock.mk 34 [] [] (HTerm.base (Term.jump 35))

private noncomputable def b_1_43 : HBlock :=
  HBlock.mk 35 [] [] (HTerm.base (Term.jump 36))

private noncomputable def b_1_44 : HBlock :=
  HBlock.mk 37 [] [] (HTerm.base (Term.jump 38))

private noncomputable def b_1_45 : HBlock :=
  HBlock.mk 40 [] [] (HTerm.base (Term.jump 41))

private noncomputable def b_1_46 : HBlock :=
  HBlock.mk 41 [] [] (HTerm.base (Term.jump 42))

private noncomputable def b_1_47 : HBlock :=
  HBlock.mk 42 [] [] (HTerm.base (Term.jump 43))

private noncomputable def b_1_48 : HBlock :=
  HBlock.mk 43 [] [] (HTerm.base (Term.jump 44))

private noncomputable def b_1_49 : HBlock :=
  HBlock.mk 44 [] [] (HTerm.base (Term.jump 45))

private noncomputable def b_1_50 : HBlock :=
  HBlock.mk 46 [] [] (HTerm.base (Term.jump 47))

private noncomputable def b_1_51 : HBlock :=
  HBlock.mk 47 [] [] (HTerm.base (Term.jump 48))

private noncomputable def b_1_52 : HBlock :=
  HBlock.mk 49 [] [] (HTerm.base (Term.jump 50))

private noncomputable def b_1_53 : HBlock :=
  HBlock.mk 51 [] [] (HTerm.base (Term.jump 52))

private noncomputable def b_1_54 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.jump 3))

private noncomputable def b_1_55 : HBlock :=
  HBlock.mk 3 [] [] (HTerm.base (Term.jump 4))

private noncomputable def b_1_56 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.jump 6))

private noncomputable def b_1_57 : HBlock :=
  HBlock.mk 6 [] [] (HTerm.base (Term.jump 7))

private noncomputable def b_1_58 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_1_59 : HBlock :=
  HBlock.mk 6 [] [] (HTerm.base (Term.ret [Operand.var 6]))

private noncomputable def b_1_60 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 2 3))

private noncomputable def b_1_61 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.ret [Operand.var 0]))

private noncomputable def b_1_62 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(1, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(2, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(3, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(4, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.base (Term.jump 1))

private noncomputable def b_1_63 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 2 3))

private noncomputable def b_1_64 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 4 5))

private noncomputable def b_1_65 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 6 7))

private noncomputable def b_1_66 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 8 9))

private noncomputable def b_1_67 : HBlock :=
  HBlock.mk 8 [] [HStmt.mk [(19, Ty.struct "layout_0")] (HInst.base (Inst.call "alloc__g03ed" [])), HStmt.mk [(20, Ty.int 256)] (HInst.base (Inst.call "ptr__g03ed" [Operand.var 19])), HStmt.mk [(21, Ty.struct "layout_4")] (HInst.base (Inst.call "from_raw_parts" [Operand.var 20, Operand.imm 256 32])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 21])), HStmt.mk [(23, Ty.int 256)] (HInst.base (Inst.call "ptr__g03ed" [Operand.var 19]))] (HTerm.base (Term.jump 17))

private noncomputable def b_1_68 : HBlock :=
  HBlock.mk 9 [] [HStmt.mk [(24, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(25, Ty.int 256)] (HInst.base (Inst.call "impl_MemBuffer__ptr" [Operand.var 24])), HStmt.mk [(26, Ty.struct "layout_4")] (HInst.base (Inst.call "from_raw_parts" [Operand.var 25, Operand.imm 256 32])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 26]))] (HTerm.base (Term.jump 19))

private noncomputable def b_1_69 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [] (HInst.base (Inst.call "return_bytes" [Operand.var 1]))] (HTerm.base Term.unreachable)

private noncomputable def b_1_70 : HBlock :=
  HBlock.mk 12 [] [] (HTerm.base (Term.jump 10))

private noncomputable def b_1_71 : HBlock :=
  HBlock.mk 13 [] [HStmt.mk [(37, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 31), AggArg.op (Operand.var 33)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 1) (Operand.var 37))] (HTerm.base (Term.jump 12))

private noncomputable def b_1_72 : HBlock :=
  HBlock.mk 14 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 2]))] (HTerm.base Term.unreachable)

private noncomputable def b_1_73 : HBlock :=
  HBlock.mk 16 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 3]))] (HTerm.base Term.unreachable)

private noncomputable def b_1_74 : HBlock :=
  HBlock.mk 17 [] [HStmt.mk [(45, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 23), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 3) (Operand.var 45))] (HTerm.base (Term.jump 16))

private noncomputable def b_1_75 : HBlock :=
  HBlock.mk 18 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 4]))] (HTerm.base Term.unreachable)

private noncomputable def b_1_76 : HBlock :=
  HBlock.mk 19 [] [HStmt.mk [(48, Ty.int 256)] (HInst.extractConst (Operand.var 24) 0), HStmt.mk [(49, Ty.int 256)] (HInst.extractConst (Operand.var 24) 1)] (HTerm.base (Term.jump 21))

private noncomputable def b_1_77 : HBlock :=
  HBlock.mk 20 [] [] (HTerm.base (Term.jump 18))

private noncomputable def b_1_78 : HBlock :=
  HBlock.mk 21 [] [HStmt.mk [(53, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 48), AggArg.op (Operand.var 49)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 4) (Operand.var 53))] (HTerm.base (Term.jump 20))

private noncomputable def b_1_79 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(6, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 6)))] (HTerm.base (Term.br (Operand.var 7) 2 5))

private noncomputable def b_1_80 : HBlock :=
  HBlock.mk 5 [] [HStmt.mk [(17, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(19, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 17) (Operand.var 1))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 2) (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 2 3))

private noncomputable def b_1_81 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.jump 5))

private noncomputable def b_1_82 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.base (Term.jump 6))

private noncomputable def b_1_83 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.jump 8))

private noncomputable def b_1_84 : HBlock :=
  HBlock.mk 8 [] [] (HTerm.base (Term.jump 9))

private noncomputable def b_1_85 : HBlock :=
  HBlock.mk 10 [] [] (HTerm.base (Term.jump 11))

private noncomputable def b_1_86 : HBlock :=
  HBlock.mk 12 [] [] (HTerm.base (Term.jump 13))

private noncomputable def b_1_87 : HBlock :=
  HBlock.mk 21 [] [] (HTerm.base (Term.jump 22))

private noncomputable def b_1_88 : HBlock :=
  HBlock.mk 22 [] [] (HTerm.base (Term.jump 23))

private noncomputable def b_1_89 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.ret []))

private noncomputable def b_1_90 : HBlock :=
  HBlock.mk 9 [] [] (HTerm.base (Term.jump 10))

private noncomputable def b_1_91 : HBlock :=
  HBlock.mk 16 [] [] (HTerm.base (Term.jump 17))

private noncomputable def b_1_92 : HBlock :=
  HBlock.mk 19 [] [] (HTerm.base (Term.jump 20))

private noncomputable def b_1_93 : HBlock :=
  HBlock.mk 27 [] [] (HTerm.base (Term.jump 28))

private noncomputable def b_1_94 : HBlock :=
  HBlock.mk 33 [] [] (HTerm.base (Term.jump 34))

private noncomputable def b_1_95 : HBlock :=
  HBlock.mk 39 [] [] (HTerm.base (Term.jump 40))

private noncomputable def b_1_96 : HBlock :=
  HBlock.mk 48 [] [] (HTerm.base (Term.jump 49))

private noncomputable def b_1_97 : HBlock :=
  HBlock.mk 54 [] [] (HTerm.base (Term.jump 55))

private noncomputable def b_1_98 : HBlock :=
  HBlock.mk 55 [] [] (HTerm.base (Term.jump 56))

private noncomputable def b_1_99 : HBlock :=
  HBlock.mk 56 [] [] (HTerm.base (Term.jump 57))

private noncomputable def b_1_100 : HBlock :=
  HBlock.mk 57 [] [] (HTerm.base (Term.jump 58))

private noncomputable def b_1_101 : HBlock :=
  HBlock.mk 58 [] [] (HTerm.base (Term.jump 59))

private noncomputable def b_1_102 : HBlock :=
  HBlock.mk 60 [] [] (HTerm.base (Term.jump 61))

private noncomputable def b_1_103 : HBlock :=
  HBlock.mk 61 [] [] (HTerm.base (Term.jump 62))

private noncomputable def b_1_104 : HBlock :=
  HBlock.mk 63 [] [] (HTerm.base (Term.jump 64))

private noncomputable def b_1_105 : HBlock :=
  HBlock.mk 65 [] [] (HTerm.base (Term.jump 66))

private noncomputable def b_1_106 : HBlock :=
  HBlock.mk 66 [] [] (HTerm.base (Term.jump 67))

private noncomputable def b_1_107 : HBlock :=
  HBlock.mk 68 [] [] (HTerm.base (Term.jump 69))

private noncomputable def b_1_108 : HBlock :=
  HBlock.mk 73 [] [] (HTerm.base (Term.jump 74))

private noncomputable def b_1_109 : HBlock :=
  HBlock.mk 74 [] [] (HTerm.base (Term.jump 75))

private noncomputable def b_1_110 : HBlock :=
  HBlock.mk 75 [] [] (HTerm.base (Term.jump 76))

private noncomputable def b_1_111 : HBlock :=
  HBlock.mk 76 [] [] (HTerm.base (Term.jump 77))

private noncomputable def b_1_112 : HBlock :=
  HBlock.mk 78 [] [] (HTerm.base (Term.jump 79))

private noncomputable def b_1_113 : HBlock :=
  HBlock.mk 81 [] [] (HTerm.base (Term.jump 82))

private noncomputable def b_1_114 : HBlock :=
  HBlock.mk 83 [] [] (HTerm.base (Term.jump 84))

private noncomputable def b_1_115 : HBlock :=
  HBlock.mk 84 [] [] (HTerm.base (Term.jump 85))

private noncomputable def b_1_116 : HBlock :=
  HBlock.mk 86 [] [] (HTerm.base (Term.jump 87))

private noncomputable def b_1_117 : HBlock :=
  HBlock.mk 88 [] [] (HTerm.base (Term.jump 89))

private noncomputable def b_1_118 : HBlock :=
  HBlock.mk 90 [] [] (HTerm.base (Term.jump 91))

private noncomputable def b_1_119 : HBlock :=
  HBlock.mk 91 [] [] (HTerm.base (Term.jump 92))

private noncomputable def b_1_120 : HBlock :=
  HBlock.mk 95 [] [] (HTerm.base (Term.jump 96))

private noncomputable def b_1_121 : HBlock :=
  HBlock.mk 97 [] [] (HTerm.base (Term.jump 98))

private noncomputable def b_1_122 : HBlock :=
  HBlock.mk 98 [] [] (HTerm.base (Term.jump 99))

private noncomputable def b_1_123 : HBlock :=
  HBlock.mk 100 [] [] (HTerm.base (Term.jump 101))

private noncomputable def b_1_124 : HBlock :=
  HBlock.mk 102 [] [] (HTerm.base (Term.jump 103))

private noncomputable def b_1_125 : HBlock :=
  HBlock.mk 103 [] [] (HTerm.base (Term.jump 104))

private noncomputable def b_1_126 : HBlock :=
  HBlock.mk 104 [] [] (HTerm.base (Term.jump 105))

private noncomputable def b_1_127 : HBlock :=
  HBlock.mk 105 [] [] (HTerm.base (Term.jump 106))

private noncomputable def b_1_128 : HBlock :=
  HBlock.mk 110 [] [] (HTerm.base (Term.jump 111))

private noncomputable def b_1_129 : HBlock :=
  HBlock.mk 111 [] [] (HTerm.base (Term.jump 112))

private noncomputable def b_1_130 : HBlock :=
  HBlock.mk 112 [] [] (HTerm.base (Term.jump 113))

private noncomputable def b_1_131 : HBlock :=
  HBlock.mk 113 [] [] (HTerm.base (Term.jump 114))

private noncomputable def b_1_132 : HBlock :=
  HBlock.mk 114 [] [] (HTerm.base (Term.jump 115))

private noncomputable def b_1_133 : HBlock :=
  HBlock.mk 116 [] [] (HTerm.base (Term.jump 117))

private noncomputable def b_1_134 : HBlock :=
  HBlock.mk 117 [] [] (HTerm.base (Term.jump 118))

private noncomputable def b_1_135 : HBlock :=
  HBlock.mk 119 [] [] (HTerm.base (Term.jump 120))

private noncomputable def b_1_136 : HBlock :=
  HBlock.mk 122 [] [] (HTerm.base (Term.jump 123))

private noncomputable def b_1_137 : HBlock :=
  HBlock.mk 123 [] [] (HTerm.base (Term.jump 124))

private noncomputable def b_1_138 : HBlock :=
  HBlock.mk 124 [] [] (HTerm.base (Term.jump 125))

private noncomputable def b_1_139 : HBlock :=
  HBlock.mk 129 [] [] (HTerm.base (Term.jump 130))

private noncomputable def b_1_140 : HBlock :=
  HBlock.mk 131 [] [] (HTerm.base (Term.jump 132))

private noncomputable def b_1_141 : HBlock :=
  HBlock.mk 132 [] [] (HTerm.base (Term.jump 133))

private noncomputable def b_1_142 : HBlock :=
  HBlock.mk 134 [] [] (HTerm.base (Term.jump 135))

private noncomputable def b_1_143 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_144 : HBlock :=
  HBlock.mk 11 [] [] (HTerm.base (Term.jump 12))

private noncomputable def b_1_145 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.jump 2))

private noncomputable def b_1_146 : HBlock :=
  HBlock.mk 6 [] [HStmt.mk [(6, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 6) 7 8))

private noncomputable def b_1_147 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_148 : HBlock :=
  HBlock.mk 9 [] [HStmt.mk [(9, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 9) (Ty.int 256)))] (HTerm.base (Term.jump 10))

private noncomputable def b_1_149 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [(11, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 10)])] (HTerm.base (Term.jump 2))

private noncomputable def b_1_150 : HBlock :=
  HBlock.mk 2 [] [HStmt.mk [(2, Ty.int 256)] (HInst.extractConst (Operand.var 11) 0)] (HTerm.base (Term.jump 12))

private noncomputable def b_1_151 : HBlock :=
  HBlock.mk 11 [] [] (HTerm.base (Term.ret [Operand.var 11]))

private noncomputable def b_1_152 : HBlock :=
  HBlock.mk 30 [] [] (HTerm.base (Term.jump 31))

private noncomputable def b_1_153 : HBlock :=
  HBlock.mk 36 [] [] (HTerm.base (Term.jump 37))

private noncomputable def b_1_154 : HBlock :=
  HBlock.mk 38 [] [] (HTerm.base (Term.jump 39))

private noncomputable def b_1_155 : HBlock :=
  HBlock.mk 50 [] [] (HTerm.base (Term.jump 51))

private noncomputable def b_1_156 : HBlock :=
  HBlock.mk 53 [] [] (HTerm.base (Term.jump 54))

private noncomputable def b_1_157 : HBlock :=
  HBlock.mk 62 [] [] (HTerm.base (Term.jump 63))

private noncomputable def b_1_158 : HBlock :=
  HBlock.mk 70 [] [] (HTerm.base (Term.jump 71))

private noncomputable def b_1_159 : HBlock :=
  HBlock.mk 71 [] [] (HTerm.base (Term.jump 72))

private noncomputable def b_1_160 : HBlock :=
  HBlock.mk 77 [] [] (HTerm.base (Term.jump 78))

private noncomputable def b_1_161 : HBlock :=
  HBlock.mk 79 [] [] (HTerm.base (Term.jump 80))

private noncomputable def b_1_162 : HBlock :=
  HBlock.mk 87 [] [] (HTerm.base (Term.jump 88))

private noncomputable def b_1_163 : HBlock :=
  HBlock.mk 92 [] [] (HTerm.base (Term.jump 93))

private noncomputable def b_1_164 : HBlock :=
  HBlock.mk 93 [] [] (HTerm.base (Term.jump 94))

private noncomputable def b_1_165 : HBlock :=
  HBlock.mk 96 [] [] (HTerm.base (Term.jump 97))

private noncomputable def b_1_166 : HBlock :=
  HBlock.mk 101 [] [] (HTerm.base (Term.jump 102))

private noncomputable def b_1_167 : HBlock :=
  HBlock.mk 109 [] [] (HTerm.base (Term.jump 110))

private noncomputable def b_1_168 : HBlock :=
  HBlock.mk 118 [] [] (HTerm.base (Term.jump 119))

private noncomputable def b_1_169 : HBlock :=
  HBlock.mk 126 [] [] (HTerm.base (Term.jump 127))

private noncomputable def b_1_170 : HBlock :=
  HBlock.mk 127 [] [] (HTerm.base (Term.jump 128))

private noncomputable def b_1_171 : HBlock :=
  HBlock.mk 128 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_172 : HBlock :=
  HBlock.mk 133 [] [] (HTerm.base (Term.jump 134))

private noncomputable def b_1_173 : HBlock :=
  HBlock.mk 139 [] [] (HTerm.base (Term.jump 140))

private noncomputable def b_1_174 : HBlock :=
  HBlock.mk 140 [] [] (HTerm.base (Term.jump 141))

private noncomputable def b_1_175 : HBlock :=
  HBlock.mk 141 [] [] (HTerm.base (Term.jump 142))

private noncomputable def b_1_176 : HBlock :=
  HBlock.mk 142 [] [] (HTerm.base (Term.jump 143))

private noncomputable def b_1_177 : HBlock :=
  HBlock.mk 145 [] [] (HTerm.base (Term.jump 146))

private noncomputable def b_1_178 : HBlock :=
  HBlock.mk 146 [] [] (HTerm.base (Term.jump 147))

private noncomputable def b_1_179 : HBlock :=
  HBlock.mk 148 [] [] (HTerm.base (Term.jump 149))

private noncomputable def b_1_180 : HBlock :=
  HBlock.mk 151 [] [] (HTerm.base (Term.jump 152))

private noncomputable def b_1_181 : HBlock :=
  HBlock.mk 153 [] [] (HTerm.base (Term.jump 154))

private noncomputable def b_1_182 : HBlock :=
  HBlock.mk 160 [] [] (HTerm.base (Term.jump 161))

private noncomputable def b_1_183 : HBlock :=
  HBlock.mk 161 [] [] (HTerm.base (Term.jump 162))

private noncomputable def b_1_184 : HBlock :=
  HBlock.mk 163 [] [] (HTerm.base (Term.jump 164))

private noncomputable def b_1_185 : HBlock :=
  HBlock.mk 164 [] [] (HTerm.base (Term.jump 165))

private noncomputable def b_1_186 : HBlock :=
  HBlock.mk 165 [] [] (HTerm.base (Term.jump 166))

private noncomputable def b_1_187 : HBlock :=
  HBlock.mk 168 [] [] (HTerm.base (Term.jump 169))

private noncomputable def b_1_188 : HBlock :=
  HBlock.mk 173 [] [] (HTerm.base (Term.jump 174))

private noncomputable def b_1_189 : HBlock :=
  HBlock.mk 174 [] [] (HTerm.base (Term.jump 175))

private noncomputable def b_1_190 : HBlock :=
  HBlock.mk 175 [] [] (HTerm.base (Term.jump 176))

private noncomputable def b_1_191 : HBlock :=
  HBlock.mk 180 [] [] (HTerm.base (Term.jump 181))

private noncomputable def b_1_192 : HBlock :=
  HBlock.mk 181 [] [] (HTerm.base (Term.jump 182))

private noncomputable def b_1_193 : HBlock :=
  HBlock.mk 182 [] [] (HTerm.base (Term.jump 183))

private noncomputable def b_1_194 : HBlock :=
  HBlock.mk 185 [] [] (HTerm.base (Term.jump 186))

private noncomputable def b_1_195 : HBlock :=
  HBlock.mk 187 [] [] (HTerm.base (Term.jump 188))

private noncomputable def b_1_196 : HBlock :=
  HBlock.mk 190 [] [] (HTerm.base (Term.jump 191))

private noncomputable def b_1_197 : HBlock :=
  HBlock.mk 191 [] [] (HTerm.base (Term.jump 192))

private noncomputable def b_1_198 : HBlock :=
  HBlock.mk 196 [] [] (HTerm.base (Term.jump 197))

private noncomputable def b_1_199 : HBlock :=
  HBlock.mk 197 [] [] (HTerm.base (Term.jump 198))

private noncomputable def b_1_200 : HBlock :=
  HBlock.mk 198 [] [] (HTerm.base (Term.jump 199))

private noncomputable def b_1_201 : HBlock :=
  HBlock.mk 203 [] [] (HTerm.base (Term.jump 204))

private noncomputable def b_1_202 : HBlock :=
  HBlock.mk 204 [] [] (HTerm.base (Term.jump 205))

private noncomputable def b_1_203 : HBlock :=
  HBlock.mk 206 [] [] (HTerm.base (Term.jump 207))

private noncomputable def b_1_204 : HBlock :=
  HBlock.mk 209 [] [] (HTerm.base (Term.jump 210))

private noncomputable def b_1_205 : HBlock :=
  HBlock.mk 211 [] [] (HTerm.base (Term.jump 212))

private noncomputable def b_1_206 : HBlock :=
  HBlock.mk 218 [] [] (HTerm.base (Term.jump 219))

private noncomputable def b_1_207 : HBlock :=
  HBlock.mk 219 [] [] (HTerm.base (Term.jump 220))

private noncomputable def b_1_208 : HBlock :=
  HBlock.mk 221 [] [] (HTerm.base (Term.jump 222))

private noncomputable def b_1_209 : HBlock :=
  HBlock.mk 222 [] [] (HTerm.base (Term.jump 223))

private noncomputable def b_1_210 : HBlock :=
  HBlock.mk 223 [] [] (HTerm.base (Term.jump 224))

private noncomputable def b_1_211 : HBlock :=
  HBlock.mk 3 [] [] (HTerm.base (Term.jump 23))

private noncomputable def b_1_212 : HBlock :=
  HBlock.mk 24 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 25 77))

private noncomputable def b_1_213 : HBlock :=
  HBlock.mk 35 [] [HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 55) 36 37))

private noncomputable def b_1_214 : HBlock :=
  HBlock.mk 36 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_215 : HBlock :=
  HBlock.mk 42 [] [HStmt.mk [(58, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 43))

private noncomputable def b_1_216 : HBlock :=
  HBlock.mk 44 [] [HStmt.mk [(59, Ty.int 256)] (HInst.extractConst (Operand.var 58) 0)] (HTerm.base (Term.jump 45))

private noncomputable def b_1_217 : HBlock :=
  HBlock.mk 45 [] [] (HTerm.base (Term.jump 46))

private noncomputable def b_1_218 : HBlock :=
  HBlock.mk 47 [] [HStmt.mk [(60, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 59), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 48))

private noncomputable def b_1_219 : HBlock :=
  HBlock.mk 52 [] [] (HTerm.base (Term.jump 53))

private noncomputable def b_1_220 : HBlock :=
  HBlock.mk 54 [] [HStmt.mk [(61, Ty.int 256)] (HInst.extractConst (Operand.var 60) 1), HStmt.mk [(62, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 61)))] (HTerm.base (Term.br (Operand.var 62) 55 66))

private noncomputable def b_1_221 : HBlock :=
  HBlock.mk 57 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_222 : HBlock :=
  HBlock.mk 59 [] [HStmt.mk [(67, Ty.int 256)] (HInst.extractConst (Operand.var 60) 0)] (HTerm.base (Term.jump 60))

private noncomputable def b_1_223 : HBlock :=
  HBlock.mk 64 [] [HStmt.mk [(68, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 67) (Operand.imm 256 0)))] (HTerm.base (Term.jump 65))

private noncomputable def b_1_224 : HBlock :=
  HBlock.mk 65 [] [HStmt.mk [(69, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 68), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 67))

private noncomputable def b_1_225 : HBlock :=
  HBlock.mk 66 [] [HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 60) 1), HStmt.mk [(64, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 63) (Operand.imm 256 0))), HStmt.mk [(65, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 64)))] (HTerm.base (Term.br (Operand.var 65) 55 58))

private noncomputable def b_1_226 : HBlock :=
  HBlock.mk 67 [] [HStmt.mk [(70, Ty.int 256)] (HInst.extractConst (Operand.var 69) 0)] (HTerm.base (Term.jump 68))

private noncomputable def b_1_227 : HBlock :=
  HBlock.mk 69 [] [] (HTerm.base (Term.jump 70))

private noncomputable def b_1_228 : HBlock :=
  HBlock.mk 72 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 70) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 73))

private noncomputable def b_1_229 : HBlock :=
  HBlock.mk 76 [] [] (HTerm.base (Term.jump 22))

private noncomputable def b_1_230 : HBlock :=
  HBlock.mk 80 [] [HStmt.mk [(71, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 0]))] (HTerm.base (Term.jump 81))

private noncomputable def b_1_231 : HBlock :=
  HBlock.mk 82 [] [HStmt.mk [(72, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 71) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 72) 83 84))

private noncomputable def b_1_232 : HBlock :=
  HBlock.mk 83 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_233 : HBlock :=
  HBlock.mk 85 [] [] (HTerm.base (Term.jump 86))

private noncomputable def b_1_234 : HBlock :=
  HBlock.mk 89 [] [HStmt.mk [(73, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 71]))] (HTerm.base (Term.jump 90))

private noncomputable def b_1_235 : HBlock :=
  HBlock.mk 91 [] [HStmt.mk [(74, Ty.int 256)] (HInst.extractConst (Operand.var 73) 0)] (HTerm.base (Term.jump 92))

private noncomputable def b_1_236 : HBlock :=
  HBlock.mk 94 [] [HStmt.mk [(75, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 74), AggArg.op (Operand.var 71)])] (HTerm.base (Term.jump 95))

private noncomputable def b_1_237 : HBlock :=
  HBlock.mk 97 [] [HStmt.mk [(76, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(77, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 76)))] (HTerm.base (Term.br (Operand.var 77) 98 101))

private noncomputable def b_1_238 : HBlock :=
  HBlock.mk 99 [] [] (HTerm.base (Term.jump 100))

private noncomputable def b_1_239 : HBlock :=
  HBlock.mk 100 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_240 : HBlock :=
  HBlock.mk 102 [] [HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 75) 0)] (HTerm.base (Term.jump 103))

private noncomputable def b_1_241 : HBlock :=
  HBlock.mk 106 [] [] (HTerm.base (Term.jump 107))

private noncomputable def b_1_242 : HBlock :=
  HBlock.mk 107 [] [HStmt.mk [(79, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 78) (Operand.imm 256 32)))] (HTerm.base (Term.jump 108))

private noncomputable def b_1_243 : HBlock :=
  HBlock.mk 108 [] [HStmt.mk [(80, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(81, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 80) (Operand.imm 256 32))), HStmt.mk [(82, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 79), AggArg.op (Operand.var 81)])] (HTerm.base (Term.jump 109))

private noncomputable def b_1_244 : HBlock :=
  HBlock.mk 111 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 112 202))

private noncomputable def b_1_245 : HBlock :=
  HBlock.mk 115 [] [] (HTerm.base (Term.jump 116))

private noncomputable def b_1_246 : HBlock :=
  HBlock.mk 117 [] [HStmt.mk [(83, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1)] (HTerm.base (Term.jump 118))

private noncomputable def b_1_247 : HBlock :=
  HBlock.mk 120 [] [HStmt.mk [(84, Ty.int 256)] (HInst.extractConst (Operand.var 82) 1)] (HTerm.base (Term.jump 121))

private noncomputable def b_1_248 : HBlock :=
  HBlock.mk 121 [] [HStmt.mk [(85, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 83) (Operand.var 84)))] (HTerm.base (Term.jump 122))

private noncomputable def b_1_249 : HBlock :=
  HBlock.mk 125 [] [HStmt.mk [(86, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(87, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 86)))] (HTerm.base (Term.br (Operand.var 87) 126 137))

private noncomputable def b_1_250 : HBlock :=
  HBlock.mk 130 [] [HStmt.mk [(91, Ty.int 256)] (HInst.extractConst (Operand.var 75) 0)] (HTerm.base (Term.jump 131))

private noncomputable def b_1_251 : HBlock :=
  HBlock.mk 135 [] [HStmt.mk [(92, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 91) (Operand.imm 256 0)))] (HTerm.base (Term.jump 136))

private noncomputable def b_1_252 : HBlock :=
  HBlock.mk 136 [] [HStmt.mk [(93, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 92), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 138))

private noncomputable def b_1_253 : HBlock :=
  HBlock.mk 137 [] [HStmt.mk [(88, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(89, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 88) (Operand.imm 256 0))), HStmt.mk [(90, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 89)))] (HTerm.base (Term.br (Operand.var 90) 126 129))

private noncomputable def b_1_254 : HBlock :=
  HBlock.mk 138 [] [HStmt.mk [(94, Ty.int 256)] (HInst.extractConst (Operand.var 93) 0)] (HTerm.base (Term.jump 139))

private noncomputable def b_1_255 : HBlock :=
  HBlock.mk 143 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 94) (Operand.var 85) (Ty.int 256)))] (HTerm.base (Term.jump 144))

private noncomputable def b_1_256 : HBlock :=
  HBlock.mk 144 [] [] (HTerm.base (Term.jump 145))

private noncomputable def b_1_257 : HBlock :=
  HBlock.mk 147 [] [HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 82) 1), HStmt.mk [(96, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 95)))] (HTerm.base (Term.br (Operand.var 96) 148 159))

private noncomputable def b_1_258 : HBlock :=
  HBlock.mk 149 [] [] (HTerm.base (Term.jump 150))

private noncomputable def b_1_259 : HBlock :=
  HBlock.mk 150 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_260 : HBlock :=
  HBlock.mk 152 [] [HStmt.mk [(100, Ty.int 256)] (HInst.extractConst (Operand.var 82) 0)] (HTerm.base (Term.jump 153))

private noncomputable def b_1_261 : HBlock :=
  HBlock.mk 154 [] [] (HTerm.base (Term.jump 155))

private noncomputable def b_1_262 : HBlock :=
  HBlock.mk 155 [] [] (HTerm.base (Term.jump 156))

private noncomputable def b_1_263 : HBlock :=
  HBlock.mk 156 [] [] (HTerm.base (Term.jump 157))

private noncomputable def b_1_264 : HBlock :=
  HBlock.mk 157 [] [HStmt.mk [(101, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 100) (Operand.imm 256 0)))] (HTerm.base (Term.jump 158))

private noncomputable def b_1_265 : HBlock :=
  HBlock.mk 158 [] [HStmt.mk [(102, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 101), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 160))

private noncomputable def b_1_266 : HBlock :=
  HBlock.mk 159 [] [HStmt.mk [(97, Ty.int 256)] (HInst.extractConst (Operand.var 82) 1), HStmt.mk [(98, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 97) (Operand.imm 256 0))), HStmt.mk [(99, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 98)))] (HTerm.base (Term.br (Operand.var 99) 148 151))

private noncomputable def b_1_267 : HBlock :=
  HBlock.mk 162 [] [] (HTerm.base (Term.jump 163))

private noncomputable def b_1_268 : HBlock :=
  HBlock.mk 166 [] [HStmt.mk [(103, Ty.int 256)] (HInst.extractConst (Operand.var 102) 1), HStmt.mk [(104, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 103)))] (HTerm.base (Term.br (Operand.var 104) 167 178))

private noncomputable def b_1_269 : HBlock :=
  HBlock.mk 167 [] [] (HTerm.base (Term.jump 168))

private noncomputable def b_1_270 : HBlock :=
  HBlock.mk 169 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_271 : HBlock :=
  HBlock.mk 170 [] [] (HTerm.base (Term.jump 171))

private noncomputable def b_1_272 : HBlock :=
  HBlock.mk 171 [] [HStmt.mk [(108, Ty.int 256)] (HInst.extractConst (Operand.var 102) 0)] (HTerm.base (Term.jump 172))

private noncomputable def b_1_273 : HBlock :=
  HBlock.mk 172 [] [] (HTerm.base (Term.jump 173))

private noncomputable def b_1_274 : HBlock :=
  HBlock.mk 176 [] [HStmt.mk [(109, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 108) (Operand.imm 256 0)))] (HTerm.base (Term.jump 177))

private noncomputable def b_1_275 : HBlock :=
  HBlock.mk 177 [] [HStmt.mk [(110, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 109), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 179))

private noncomputable def b_1_276 : HBlock :=
  HBlock.mk 178 [] [HStmt.mk [(105, Ty.int 256)] (HInst.extractConst (Operand.var 102) 1), HStmt.mk [(106, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 105) (Operand.imm 256 0))), HStmt.mk [(107, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 106)))] (HTerm.base (Term.br (Operand.var 107) 167 170))

private noncomputable def b_1_277 : HBlock :=
  HBlock.mk 179 [] [HStmt.mk [(111, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0)] (HTerm.base (Term.jump 180))

private noncomputable def b_1_278 : HBlock :=
  HBlock.mk 183 [] [] (HTerm.base (Term.jump 184))

private noncomputable def b_1_279 : HBlock :=
  HBlock.mk 184 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 111) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 185))

private noncomputable def b_1_280 : HBlock :=
  HBlock.mk 186 [] [] (HTerm.base (Term.jump 187))

private noncomputable def b_1_281 : HBlock :=
  HBlock.mk 188 [] [] (HTerm.base (Term.jump 189))

private noncomputable def b_1_282 : HBlock :=
  HBlock.mk 189 [] [HStmt.mk [(112, Ty.int 256)] (HInst.extractConst (Operand.var 82) 1), HStmt.mk [(113, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 112)))] (HTerm.base (Term.br (Operand.var 113) 190 193))

private noncomputable def b_1_283 : HBlock :=
  HBlock.mk 192 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_284 : HBlock :=
  HBlock.mk 193 [] [] (HTerm.base (Term.jump 194))

private noncomputable def b_1_285 : HBlock :=
  HBlock.mk 194 [] [HStmt.mk [(114, Ty.int 256)] (HInst.extractConst (Operand.var 82) 0)] (HTerm.base (Term.jump 195))

private noncomputable def b_1_286 : HBlock :=
  HBlock.mk 195 [] [] (HTerm.base (Term.jump 196))

private noncomputable def b_1_287 : HBlock :=
  HBlock.mk 199 [] [HStmt.mk [(115, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 114) (Operand.imm 256 32)))] (HTerm.base (Term.jump 200))

private noncomputable def b_1_288 : HBlock :=
  HBlock.mk 200 [] [HStmt.mk [(116, Ty.int 256)] (HInst.extractConst (Operand.var 82) 1), HStmt.mk [(117, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 116) (Operand.imm 256 32))), HStmt.mk [(118, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 115), AggArg.op (Operand.var 117)])] (HTerm.base (Term.jump 201))

private noncomputable def b_1_289 : HBlock :=
  HBlock.mk 201 [] [] (HTerm.base (Term.jump 246))

private noncomputable def b_1_290 : HBlock :=
  HBlock.mk 202 [] [] (HTerm.base (Term.jump 203))

private noncomputable def b_1_291 : HBlock :=
  HBlock.mk 205 [] [HStmt.mk [(119, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(120, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 119)))] (HTerm.base (Term.br (Operand.var 120) 206 217))

private noncomputable def b_1_292 : HBlock :=
  HBlock.mk 207 [] [] (HTerm.base (Term.jump 208))

private noncomputable def b_1_293 : HBlock :=
  HBlock.mk 208 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_294 : HBlock :=
  HBlock.mk 210 [] [HStmt.mk [(124, Ty.int 256)] (HInst.extractConst (Operand.var 75) 0)] (HTerm.base (Term.jump 211))

private noncomputable def b_1_295 : HBlock :=
  HBlock.mk 212 [] [] (HTerm.base (Term.jump 213))

private noncomputable def b_1_296 : HBlock :=
  HBlock.mk 213 [] [] (HTerm.base (Term.jump 214))

private noncomputable def b_1_297 : HBlock :=
  HBlock.mk 214 [] [] (HTerm.base (Term.jump 215))

private noncomputable def b_1_298 : HBlock :=
  HBlock.mk 215 [] [HStmt.mk [(125, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 124) (Operand.imm 256 0)))] (HTerm.base (Term.jump 216))

private noncomputable def b_1_299 : HBlock :=
  HBlock.mk 216 [] [HStmt.mk [(126, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 125), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 218))

private noncomputable def b_1_300 : HBlock :=
  HBlock.mk 217 [] [HStmt.mk [(121, Ty.int 256)] (HInst.extractConst (Operand.var 75) 1), HStmt.mk [(122, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 121) (Operand.imm 256 0))), HStmt.mk [(123, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 122)))] (HTerm.base (Term.br (Operand.var 123) 206 209))

private noncomputable def b_1_301 : HBlock :=
  HBlock.mk 220 [] [] (HTerm.base (Term.jump 221))

private noncomputable def b_1_302 : HBlock :=
  HBlock.mk 224 [] [HStmt.mk [(127, Ty.int 256)] (HInst.extractConst (Operand.var 126) 1), HStmt.mk [(128, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 127)))] (HTerm.base (Term.br (Operand.var 128) 225 236))

private noncomputable def b_1_303 : HBlock :=
  HBlock.mk 225 [] [] (HTerm.base (Term.jump 226))

private noncomputable def b_1_304 : HBlock :=
  HBlock.mk 226 [] [] (HTerm.base (Term.jump 227))

private noncomputable def b_1_305 : HBlock :=
  HBlock.mk 227 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_306 : HBlock :=
  HBlock.mk 228 [] [] (HTerm.base (Term.jump 229))

private noncomputable def b_1_307 : HBlock :=
  HBlock.mk 229 [] [HStmt.mk [(132, Ty.int 256)] (HInst.extractConst (Operand.var 126) 0)] (HTerm.base (Term.jump 230))

private noncomputable def b_1_308 : HBlock :=
  HBlock.mk 230 [] [] (HTerm.base (Term.jump 231))

private noncomputable def b_1_309 : HBlock :=
  HBlock.mk 231 [] [] (HTerm.base (Term.jump 232))

private noncomputable def b_1_310 : HBlock :=
  HBlock.mk 232 [] [] (HTerm.base (Term.jump 233))

private noncomputable def b_1_311 : HBlock :=
  HBlock.mk 233 [] [] (HTerm.base (Term.jump 234))

private noncomputable def b_1_312 : HBlock :=
  HBlock.mk 234 [] [HStmt.mk [(133, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 132) (Operand.imm 256 0)))] (HTerm.base (Term.jump 235))

private noncomputable def b_1_313 : HBlock :=
  HBlock.mk 235 [] [HStmt.mk [(134, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 133), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 237))

private noncomputable def b_1_314 : HBlock :=
  HBlock.mk 236 [] [HStmt.mk [(129, Ty.int 256)] (HInst.extractConst (Operand.var 126) 1), HStmt.mk [(130, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 129) (Operand.imm 256 0))), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 130)))] (HTerm.base (Term.br (Operand.var 131) 225 228))

private noncomputable def b_1_315 : HBlock :=
  HBlock.mk 237 [] [HStmt.mk [(135, Ty.int 256)] (HInst.extractConst (Operand.var 134) 0)] (HTerm.base (Term.jump 238))

private noncomputable def b_1_316 : HBlock :=
  HBlock.mk 238 [] [] (HTerm.base (Term.jump 239))

private noncomputable def b_1_317 : HBlock :=
  HBlock.mk 239 [] [] (HTerm.base (Term.jump 240))

private noncomputable def b_1_318 : HBlock :=
  HBlock.mk 240 [] [] (HTerm.base (Term.jump 241))

private noncomputable def b_1_319 : HBlock :=
  HBlock.mk 241 [] [] (HTerm.base (Term.jump 242))

private noncomputable def b_1_320 : HBlock :=
  HBlock.mk 242 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 135) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 243))

private noncomputable def b_1_321 : HBlock :=
  HBlock.mk 243 [] [] (HTerm.base (Term.jump 244))

private noncomputable def b_1_322 : HBlock :=
  HBlock.mk 244 [] [] (HTerm.base (Term.jump 245))

private noncomputable def b_1_323 : HBlock :=
  HBlock.mk 245 [] [] (HTerm.base (Term.jump 246))

private noncomputable def b_1_324 : HBlock :=
  HBlock.mk 246 [Phi.mk 136 (Ty.struct "layout_4") [(Operand.var 118, 201), (Operand.var 82, 245)]] [] (HTerm.base (Term.jump 247))

private noncomputable def b_1_325 : HBlock :=
  HBlock.mk 247 [] [] (HTerm.base (Term.jump 22))

private noncomputable def b_1_326 : HBlock :=
  HBlock.mk 22 [Phi.mk 137 (Ty.struct "layout_5") [(Operand.var 58, 76), (Operand.var 73, 247)]] [] (HTerm.base (Term.jump 11))

private noncomputable def b_1_327 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.jump 249))

private noncomputable def b_1_328 : HBlock :=
  HBlock.mk 249 [] [] (HTerm.base (Term.jump 250))

private noncomputable def b_1_329 : HBlock :=
  HBlock.mk 250 [] [] (HTerm.base (Term.jump 248))

private noncomputable def b_1_330 : HBlock :=
  HBlock.mk 248 [] [] (HTerm.returnWord (Operand.var 0))

private noncomputable def b_1_331 : HBlock :=
  HBlock.mk 6 [] [] (HTerm.base (Term.jump 252))

private noncomputable def b_1_332 : HBlock :=
  HBlock.mk 252 [] [] (HTerm.base (Term.jump 253))

private noncomputable def b_1_333 : HBlock :=
  HBlock.mk 253 [] [] (HTerm.base (Term.jump 254))

private noncomputable def b_1_334 : HBlock :=
  HBlock.mk 254 [] [] (HTerm.base (Term.jump 255))

private noncomputable def b_1_335 : HBlock :=
  HBlock.mk 255 [] [] (HTerm.base (Term.jump 256))

private noncomputable def b_1_336 : HBlock :=
  HBlock.mk 256 [] [] (HTerm.base (Term.jump 257))

private noncomputable def b_1_337 : HBlock :=
  HBlock.mk 257 [] [HStmt.mk [(139, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 139) 258 259))

private noncomputable def b_1_338 : HBlock :=
  HBlock.mk 258 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_339 : HBlock :=
  HBlock.mk 259 [] [] (HTerm.base (Term.jump 260))

private noncomputable def b_1_340 : HBlock :=
  HBlock.mk 260 [] [HStmt.mk [(140, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(141, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 140) (Ty.int 256)))] (HTerm.base (Term.jump 261))

private noncomputable def b_1_341 : HBlock :=
  HBlock.mk 261 [] [HStmt.mk [(142, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 141)])] (HTerm.base (Term.jump 262))

private noncomputable def b_1_342 : HBlock :=
  HBlock.mk 262 [] [HStmt.mk [(143, Ty.int 256)] (HInst.extractConst (Operand.var 142) 0)] (HTerm.base (Term.jump 263))

private noncomputable def b_1_343 : HBlock :=
  HBlock.mk 263 [] [] (HTerm.base (Term.jump 264))

private noncomputable def b_1_344 : HBlock :=
  HBlock.mk 264 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 143) (Operand.imm 256 32)))] (HTerm.base (Term.jump 265))

private noncomputable def b_1_345 : HBlock :=
  HBlock.mk 265 [] [] (HTerm.base (Term.jump 251))

private noncomputable def b_1_346 : HBlock :=
  HBlock.mk 251 [] [] (HTerm.base (Term.jump 267))

private noncomputable def b_1_347 : HBlock :=
  HBlock.mk 267 [] [] (HTerm.base (Term.jump 268))

private noncomputable def b_1_348 : HBlock :=
  HBlock.mk 268 [] [HStmt.mk [(144, Ty.int 256)] (HInst.extractConst (Operand.var 142) 0)] (HTerm.base (Term.jump 266))

private noncomputable def b_1_349 : HBlock :=
  HBlock.mk 266 [] [] (HTerm.base (Term.jump 270))

private noncomputable def b_1_350 : HBlock :=
  HBlock.mk 270 [] [] (HTerm.base (Term.jump 271))

private noncomputable def b_1_351 : HBlock :=
  HBlock.mk 271 [] [HStmt.mk [(145, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 144), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 269))

private noncomputable def b_1_352 : HBlock :=
  HBlock.mk 269 [] [] (HTerm.base (Term.jump 273))

private noncomputable def b_1_353 : HBlock :=
  HBlock.mk 273 [] [] (HTerm.base (Term.jump 274))

private noncomputable def b_1_354 : HBlock :=
  HBlock.mk 274 [] [] (HTerm.base (Term.jump 275))

private noncomputable def b_1_355 : HBlock :=
  HBlock.mk 275 [] [] (HTerm.base (Term.jump 276))

private noncomputable def b_1_356 : HBlock :=
  HBlock.mk 276 [] [] (HTerm.base (Term.jump 277))

private noncomputable def b_1_357 : HBlock :=
  HBlock.mk 277 [] [] (HTerm.base (Term.jump 278))

private noncomputable def b_1_358 : HBlock :=
  HBlock.mk 278 [] [HStmt.mk [(146, Ty.int 256)] (HInst.extractConst (Operand.var 145) 1), HStmt.mk [(147, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 146)))] (HTerm.base (Term.br (Operand.var 147) 279 290))

private noncomputable def b_1_359 : HBlock :=
  HBlock.mk 279 [] [] (HTerm.base (Term.jump 280))

private noncomputable def b_1_360 : HBlock :=
  HBlock.mk 280 [] [] (HTerm.base (Term.jump 281))

private noncomputable def b_1_361 : HBlock :=
  HBlock.mk 281 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_362 : HBlock :=
  HBlock.mk 282 [] [] (HTerm.base (Term.jump 283))

private noncomputable def b_1_363 : HBlock :=
  HBlock.mk 283 [] [HStmt.mk [(151, Ty.int 256)] (HInst.extractConst (Operand.var 145) 0)] (HTerm.base (Term.jump 284))

private noncomputable def b_1_364 : HBlock :=
  HBlock.mk 284 [] [] (HTerm.base (Term.jump 285))

private noncomputable def b_1_365 : HBlock :=
  HBlock.mk 285 [] [] (HTerm.base (Term.jump 286))

private noncomputable def b_1_366 : HBlock :=
  HBlock.mk 286 [] [] (HTerm.base (Term.jump 287))

private noncomputable def b_1_367 : HBlock :=
  HBlock.mk 287 [] [] (HTerm.base (Term.jump 288))

private noncomputable def b_1_368 : HBlock :=
  HBlock.mk 288 [] [HStmt.mk [(152, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 151) (Operand.imm 256 0)))] (HTerm.base (Term.jump 289))

private noncomputable def b_1_369 : HBlock :=
  HBlock.mk 289 [] [HStmt.mk [(153, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 152), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 291))

private noncomputable def b_1_370 : HBlock :=
  HBlock.mk 290 [] [HStmt.mk [(148, Ty.int 256)] (HInst.extractConst (Operand.var 145) 1), HStmt.mk [(149, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 148) (Operand.imm 256 0))), HStmt.mk [(150, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 149)))] (HTerm.base (Term.br (Operand.var 150) 279 282))

private noncomputable def b_1_371 : HBlock :=
  HBlock.mk 291 [] [HStmt.mk [(154, Ty.int 256)] (HInst.extractConst (Operand.var 153) 0)] (HTerm.base (Term.jump 292))

private noncomputable def b_1_372 : HBlock :=
  HBlock.mk 292 [] [] (HTerm.base (Term.jump 293))

private noncomputable def b_1_373 : HBlock :=
  HBlock.mk 293 [] [] (HTerm.base (Term.jump 294))

private noncomputable def b_1_374 : HBlock :=
  HBlock.mk 294 [] [] (HTerm.base (Term.jump 295))

private noncomputable def b_1_375 : HBlock :=
  HBlock.mk 295 [] [] (HTerm.base (Term.jump 296))

private noncomputable def b_1_376 : HBlock :=
  HBlock.mk 296 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 154) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 297))

private noncomputable def b_1_377 : HBlock :=
  HBlock.mk 297 [] [] (HTerm.base (Term.jump 298))

private noncomputable def b_1_378 : HBlock :=
  HBlock.mk 298 [] [] (HTerm.base (Term.jump 272))

private noncomputable def b_1_379 : HBlock :=
  HBlock.mk 272 [] [] (HTerm.base (Term.jump 300))

private noncomputable def b_1_380 : HBlock :=
  HBlock.mk 300 [] [] (HTerm.base (Term.jump 301))

private noncomputable def b_1_381 : HBlock :=
  HBlock.mk 301 [] [HStmt.mk [(155, Ty.int 256)] (HInst.extractConst (Operand.var 142) 0)] (HTerm.base (Term.jump 299))

private noncomputable def b_1_382 : HBlock :=
  HBlock.mk 299 [] [] (HTerm.base (Term.jump 15))

private noncomputable def b_1_383 : HBlock :=
  HBlock.mk 11 [] [HStmt.mk [(31, Ty.int 256)] (HInst.extractConst (Operand.var 137) 0), HStmt.mk [(33, Ty.int 256)] (HInst.extractConst (Operand.var 137) 1)] (HTerm.base (Term.jump 13))

private noncomputable def b_1_384 : HBlock :=
  HBlock.mk 15 [] [HStmt.mk [(41, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 155), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 2) (Operand.var 41))] (HTerm.base (Term.jump 14))

private noncomputable def b_1_385 : HBlock :=
  HBlock.mk 8 [] [] (HTerm.base (Term.jump 303))

private noncomputable def b_1_386 : HBlock :=
  HBlock.mk 303 [] [] (HTerm.base (Term.jump 304))

private noncomputable def b_1_387 : HBlock :=
  HBlock.mk 304 [] [] (HTerm.base (Term.jump 305))

private noncomputable def b_1_388 : HBlock :=
  HBlock.mk 305 [] [] (HTerm.base (Term.jump 306))

private noncomputable def b_1_389 : HBlock :=
  HBlock.mk 306 [] [] (HTerm.base (Term.jump 307))

private noncomputable def b_1_390 : HBlock :=
  HBlock.mk 307 [] [] (HTerm.base (Term.jump 308))

private noncomputable def b_1_391 : HBlock :=
  HBlock.mk 308 [] [HStmt.mk [(156, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 156) 309 310))

private noncomputable def b_1_392 : HBlock :=
  HBlock.mk 309 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_1_393 : HBlock :=
  HBlock.mk 310 [] [] (HTerm.base (Term.jump 311))

private noncomputable def b_1_394 : HBlock :=
  HBlock.mk 311 [] [HStmt.mk [(157, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(158, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 157) (Ty.int 256)))] (HTerm.base (Term.jump 312))

private noncomputable def b_1_395 : HBlock :=
  HBlock.mk 312 [] [HStmt.mk [(159, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 158)])] (HTerm.base (Term.jump 313))

private noncomputable def b_1_396 : HBlock :=
  HBlock.mk 313 [] [HStmt.mk [(160, Ty.int 256)] (HInst.extractConst (Operand.var 159) 0)] (HTerm.base (Term.jump 314))

private noncomputable def b_1_397 : HBlock :=
  HBlock.mk 314 [] [] (HTerm.base (Term.jump 315))

private noncomputable def b_1_398 : HBlock :=
  HBlock.mk 315 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 160) (Operand.imm 256 64)))] (HTerm.base (Term.jump 316))

private noncomputable def b_1_399 : HBlock :=
  HBlock.mk 316 [] [] (HTerm.base (Term.jump 302))

private noncomputable def b_1_400 : HBlock :=
  HBlock.mk 302 [] [] (HTerm.base (Term.jump 318))

private noncomputable def b_1_401 : HBlock :=
  HBlock.mk 318 [] [] (HTerm.base (Term.jump 319))

private noncomputable def b_1_402 : HBlock :=
  HBlock.mk 319 [] [HStmt.mk [(161, Ty.int 256)] (HInst.extractConst (Operand.var 159) 0)] (HTerm.base (Term.jump 317))

private noncomputable def b_1_403 : HBlock :=
  HBlock.mk 317 [] [] (HTerm.base (Term.jump 321))

private noncomputable def b_1_404 : HBlock :=
  HBlock.mk 321 [] [] (HTerm.base (Term.jump 322))

private noncomputable def b_1_405 : HBlock :=
  HBlock.mk 322 [] [HStmt.mk [(162, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 161), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 320))

private noncomputable def b_1_406 : HBlock :=
  HBlock.mk 320 [] [] (HTerm.base (Term.jump 324))

private noncomputable def b_1_407 : HBlock :=
  HBlock.mk 324 [] [] (HTerm.base (Term.jump 325))

private noncomputable def b_1_408 : HBlock :=
  HBlock.mk 325 [] [] (HTerm.base (Term.jump 326))

private noncomputable def b_1_409 : HBlock :=
  HBlock.mk 326 [] [] (HTerm.base (Term.jump 327))

private noncomputable def b_1_410 : HBlock :=
  HBlock.mk 327 [] [] (HTerm.base (Term.jump 328))

private noncomputable def b_1_411 : HBlock :=
  HBlock.mk 328 [] [] (HTerm.base (Term.jump 329))

private noncomputable def b_1_412 : HBlock :=
  HBlock.mk 329 [] [HStmt.mk [(163, Ty.int 256)] (HInst.extractConst (Operand.var 162) 1), HStmt.mk [(164, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 163)))] (HTerm.base (Term.br (Operand.var 164) 330 341))

private noncomputable def b_1_413 : HBlock :=
  HBlock.mk 330 [] [] (HTerm.base (Term.jump 331))

private noncomputable def b_1_414 : HBlock :=
  HBlock.mk 331 [] [] (HTerm.base (Term.jump 332))

private noncomputable def b_1_415 : HBlock :=
  HBlock.mk 332 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_1_416 : HBlock :=
  HBlock.mk 333 [] [] (HTerm.base (Term.jump 334))

private noncomputable def b_1_417 : HBlock :=
  HBlock.mk 334 [] [HStmt.mk [(168, Ty.int 256)] (HInst.extractConst (Operand.var 162) 0)] (HTerm.base (Term.jump 335))

private noncomputable def b_1_418 : HBlock :=
  HBlock.mk 335 [] [] (HTerm.base (Term.jump 336))

private noncomputable def b_1_419 : HBlock :=
  HBlock.mk 336 [] [] (HTerm.base (Term.jump 337))

private noncomputable def b_1_420 : HBlock :=
  HBlock.mk 337 [] [] (HTerm.base (Term.jump 338))

private noncomputable def b_1_421 : HBlock :=
  HBlock.mk 338 [] [] (HTerm.base (Term.jump 339))

private noncomputable def b_1_422 : HBlock :=
  HBlock.mk 339 [] [HStmt.mk [(169, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 168) (Operand.imm 256 0)))] (HTerm.base (Term.jump 340))

private noncomputable def b_1_423 : HBlock :=
  HBlock.mk 340 [] [HStmt.mk [(170, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 169), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 342))

private noncomputable def b_1_424 : HBlock :=
  HBlock.mk 341 [] [HStmt.mk [(165, Ty.int 256)] (HInst.extractConst (Operand.var 162) 1), HStmt.mk [(166, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 165) (Operand.imm 256 0))), HStmt.mk [(167, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 166)))] (HTerm.base (Term.br (Operand.var 167) 330 333))

private noncomputable def b_1_425 : HBlock :=
  HBlock.mk 342 [] [HStmt.mk [(171, Ty.int 256)] (HInst.extractConst (Operand.var 170) 0)] (HTerm.base (Term.jump 343))

private noncomputable def b_1_426 : HBlock :=
  HBlock.mk 343 [] [] (HTerm.base (Term.jump 344))

private noncomputable def b_1_427 : HBlock :=
  HBlock.mk 344 [] [] (HTerm.base (Term.jump 345))

private noncomputable def b_1_428 : HBlock :=
  HBlock.mk 345 [] [] (HTerm.base (Term.jump 346))

private noncomputable def b_1_429 : HBlock :=
  HBlock.mk 346 [] [] (HTerm.base (Term.jump 347))

private noncomputable def b_1_430 : HBlock :=
  HBlock.mk 347 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 171) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 348))

private noncomputable def b_1_431 : HBlock :=
  HBlock.mk 348 [] [] (HTerm.base (Term.jump 349))

private noncomputable def b_1_432 : HBlock :=
  HBlock.mk 349 [] [] (HTerm.base (Term.jump 323))

private noncomputable def b_1_433 : HBlock :=
  HBlock.mk 323 [] [] (HTerm.base (Term.jump 351))

private noncomputable def b_1_434 : HBlock :=
  HBlock.mk 351 [] [] (HTerm.base (Term.jump 352))

private noncomputable def b_1_435 : HBlock :=
  HBlock.mk 352 [] [HStmt.mk [(172, Ty.int 256)] (HInst.extractConst (Operand.var 159) 0)] (HTerm.base (Term.jump 350))

private noncomputable def b_1_436 : HBlock :=
  HBlock.mk 350 [] [] (HTerm.base (Term.jump 17))

private noncomputable def b_1_437 : HBlock :=
  HBlock.mk 9 [] [HStmt.mk [(24, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 354))

private noncomputable def b_1_438 : HBlock :=
  HBlock.mk 354 [] [] (HTerm.base (Term.jump 355))

private noncomputable def b_1_439 : HBlock :=
  HBlock.mk 355 [] [HStmt.mk [(173, Ty.int 256)] (HInst.extractConst (Operand.var 24) 0)] (HTerm.base (Term.jump 353))

private noncomputable def b_1_440 : HBlock :=
  HBlock.mk 353 [] [] (HTerm.base (Term.jump 357))

private noncomputable def b_1_441 : HBlock :=
  HBlock.mk 357 [] [] (HTerm.base (Term.jump 358))

private noncomputable def b_1_442 : HBlock :=
  HBlock.mk 358 [] [HStmt.mk [(174, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 173), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 356))

private noncomputable def b_1_443 : HBlock :=
  HBlock.mk 17 [] [HStmt.mk [(45, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 172), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 3) (Operand.var 45))] (HTerm.base (Term.jump 16))

noncomputable def mfn_0 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [HBlock.mk 0 [] [HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 17)))] (HTerm.base (Term.br (Operand.var 55) 8 7)), b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21))), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 56)))] (HTerm.base (Term.br (Operand.var 29) 19 45)), b_1_3, b_1_4, b_1_5, b_1_6]

noncomputable def mfn_3 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21))), HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21)), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 56)))] (HTerm.base (Term.br (Operand.var 29) 19 45)), b_1_3, b_1_4, b_1_5, b_1_6]

noncomputable def mfn_4 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21))), HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 56)))] (HTerm.base (Term.br (Operand.var 29) 19 45)), b_1_3, b_1_4, b_1_5, b_1_6]

noncomputable def mfn_13 : HFunc :=
  HFunc.mk "return_data" [(0, Ty.objRef (Ty.struct "layout_4"))] [] [HBlock.mk 0 [] [HStmt.mk [(5, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(6, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 5)), HStmt.mk [(8, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 1]), HStmt.mk [(9, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 8))] (HTerm.base (Term.evmReturn (Operand.var 6) (Operand.var 9)))]

noncomputable def mfn_18 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21))), HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21)), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 56))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 56) (Operand.imm 256 0))), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 28)))] (HTerm.base (Term.br (Operand.var 29) 19 45)), b_1_3, HBlock.mk 45 [] [HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 0))), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 43])), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(57, Ty.int 256)] (HInst.base (Inst.bin BinOp.mul (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 57))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 44) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), b_1_5, b_1_6]

noncomputable def mfn_21 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21)))] (HTerm.base (Term.jump 12)), HBlock.mk 12 [] [HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21)), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 56)))] (HTerm.base (Term.jump 22)), b_1_3, HBlock.mk 21 [] [] (HTerm.base (Term.jump 45)), b_1_8, b_1_9, HBlock.mk 48 [] [HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(57, Ty.int 256)] (HInst.base (Inst.bin BinOp.mul (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.jump 54)), HBlock.mk 54 [] [HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 57))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 44) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), b_1_5, b_1_6]

noncomputable def mfn_25 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21)))] (HTerm.base (Term.br (Operand.imm 1 0) 11 12)), b_1_10, HBlock.mk 12 [] [HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21)), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 56)))] (HTerm.base (Term.br (Operand.var 27) 19 22)), b_1_3, b_1_11, b_1_8, b_1_12, b_1_13, HBlock.mk 38 [] [HStmt.mk [(39, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.var 35))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 16, Operand.var 39, Operand.var 56]))] (HTerm.base (Term.jump 48)), b_1_9, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(57, Ty.int 256)] (HInst.base (Inst.bin BinOp.mul (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.imm 1 0) 11 54)), HBlock.mk 54 [] [HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 57))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 45) (Ty.int 256))), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), b_1_5, b_1_6]

noncomputable def mfn_31 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, HBlock.mk 10 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.var 21))), HStmt.mk [(24, Ty.int 256), (25, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 22) (Operand.var 21)))] (HTerm.base (Term.br (Operand.var 25) 11 12)), b_1_10, b_1_14, b_1_3, b_1_11, b_1_15, b_1_12, b_1_13, b_1_16, b_1_9, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(57, Ty.int 256)] (HInst.base (Inst.bin BinOp.mul (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), b_1_17, b_1_5, b_1_6]

noncomputable def mfn_32 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_11, b_1_15, b_1_12, b_1_13, b_1_16, b_1_9, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), b_1_17, b_1_5, b_1_6]

noncomputable def mfn_35 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_20, b_1_13, b_1_16, b_1_21, b_1_22, b_1_23, b_1_5, b_1_6]

noncomputable def mfn_36 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_24, b_1_13, b_1_16, b_1_25, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(46, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 45)]), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(50, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256)), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 50) (Operand.var 45)), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), b_1_17, b_1_5, b_1_6]

noncomputable def mfn_37 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_7, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_24, b_1_13, b_1_16, b_1_25, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(46, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 45)]), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(50, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256)), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), b_1_17, b_1_5, b_1_6]

noncomputable def mfn_40 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [HBlock.mk 0 [] [HStmt.mk [(16, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1")), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 17))), HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 17) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 7 8)), b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_20, b_1_13, b_1_16, b_1_21, b_1_22, b_1_23, b_1_5, b_1_6]

noncomputable def mfn_41 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [HBlock.mk 0 [] [HStmt.mk [(16, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1")), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 17))), HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 17) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 55) 8 7)), b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_20, b_1_13, b_1_16, b_1_21, b_1_22, b_1_23, b_1_5, b_1_6]

noncomputable def mfn_42 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_26, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_20, b_1_13, b_1_16, b_1_21, b_1_22, b_1_23, b_1_5, b_1_6]

noncomputable def mfn_49 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_26, b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, b_1_14, b_1_3, b_1_19, b_1_15, b_1_20, b_1_13, b_1_16, b_1_21, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 38), (Operand.var 44, 45)]] [HStmt.mk [(46, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 45)]), HStmt.mk [(47, Ty.int 256)] (HInst.extractConst (Operand.var 46) 0), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(50, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256)), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 50) (Operand.var 47)), HStmt.mk [(51, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 50)), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), b_1_23, b_1_5, b_1_6]

noncomputable def mfn_52 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] ([b_1_27, HBlock.mk 1 [] [] (HTerm.base (Term.jump 5)), HBlock.mk 5 [] [HStmt.mk [(16, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1"))] (HTerm.base (Term.jump 6)), HBlock.mk 6 [] [HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 17) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 7 8)), b_1_0, b_1_1, b_1_2, b_1_18, b_1_10, HBlock.mk 12 [] [HStmt.mk [(26, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 26) (Operand.var 21))] (HTerm.base (Term.jump 13)), b_1_28, b_1_29, b_1_30, HBlock.mk 16 [] [HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 24)))] (HTerm.base (Term.br (Operand.var 27) 17 22)), b_1_31, b_1_32, b_1_3, b_1_33, HBlock.mk 21 [] [HStmt.mk [(30, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.jump 23)), HBlock.mk 22 [] [HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 24) (Operand.imm 256 0))), HStmt.mk [(29, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 28)))] (HTerm.base (Term.br (Operand.var 29) 17 20)), b_1_34, b_1_35, b_1_36, b_1_37, HBlock.mk 27 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 28 40)), b_1_38, b_1_39, HBlock.mk 30 [] [HStmt.mk [(32, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(33, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 32)), HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 33) (Operand.imm 256 0))), HStmt.mk [(35, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 34]))] (HTerm.base (Term.jump 31)), b_1_40, b_1_41, HBlock.mk 33 [] [HStmt.mk [(37, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 0))), HStmt.mk [(38, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 35) (Operand.var 37)))] (HTerm.base (Term.br (Operand.var 38) 34 37)), b_1_42] ++ [b_1_43, b_1_13, b_1_44, HBlock.mk 38 [] [HStmt.mk [(39, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.var 35)))] (HTerm.base (Term.jump 39)), HBlock.mk 39 [] [HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 16, Operand.var 39, Operand.var 24]))] (HTerm.base (Term.jump 48)), b_1_45, b_1_46, b_1_47, b_1_48, b_1_49, HBlock.mk 45 [] [HStmt.mk [(41, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 16) [Operand.imm 256 0]), HStmt.mk [(42, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 41)), HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 42) (Operand.imm 256 0))), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 43]))] (HTerm.base (Term.jump 46)), b_1_50, b_1_51, HBlock.mk 48 [Phi.mk 45 (Ty.int 256) [(Operand.var 40, 39), (Operand.var 44, 47)]] [HStmt.mk [(46, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 45)])] (HTerm.base (Term.jump 49)), b_1_52, HBlock.mk 50 [] [HStmt.mk [(47, Ty.int 256)] (HInst.extractConst (Operand.var 46) 0), HStmt.mk [(48, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 48) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 49) (Operand.imm 256 32))), HStmt.mk [(50, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256))] (HTerm.base (Term.jump 51)), b_1_53, HBlock.mk 52 [] [HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 50) (Operand.var 47))] (HTerm.base (Term.jump 53)), HBlock.mk 53 [] [HStmt.mk [(51, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 50)), HStmt.mk [(52, Ty.int 256), (53, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 53) 11 54)), HBlock.mk 54 [] [HStmt.mk [(54, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 49) (Operand.var 52))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 54) (Operand.var 51) (Ty.int 256)))] (HTerm.base (Term.jump 4)), HBlock.mk 4 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), b_1_5, b_1_6])

noncomputable def mfn_60 : HFunc :=
  HFunc.mk "return_data" [(0, Ty.objRef (Ty.struct "layout_4"))] [] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(5, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(6, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 5))] (HTerm.base (Term.jump 2)), b_1_56, b_1_57, HBlock.mk 7 [] [HStmt.mk [(8, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 1]), HStmt.mk [(9, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 8))] (HTerm.base (Term.jump 5)), HBlock.mk 5 [] [] (HTerm.base (Term.evmReturn (Operand.var 6) (Operand.var 9)))]

noncomputable def mfn_61 : HFunc :=
  HFunc.mk "contract_init_root_FeCodeScalar" [] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(0, Ty.int 256)] (HInst.base (Inst.call "contract_init_abi_FeCodeScalar" [])), HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeCodeScalar_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeCodeScalar_runtime")), HStmt.mk [(4, Ty.int 256), (5, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), b_1_5, HBlock.mk 3 [] [HStmt.mk [(8, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 4))), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 8) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.evm EvmOp.codeCopy [Operand.var 9, Operand.var 1, Operand.var 2])), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 9) (Operand.var 2))), HStmt.mk [] (HInst.base (Inst.evm EvmOp.mcopy [Operand.var 13, Operand.var 0, Operand.imm 256 32]))] (HTerm.base (Term.evmReturn (Operand.var 9) (Operand.var 4)))]

noncomputable def mfn_67 : HFunc :=
  HFunc.mk "return_data" [(0, Ty.objRef (Ty.struct "layout_4"))] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "ptr__g79ff" [Operand.var 0])), HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.call "len__g79ff" [Operand.var 0]))] (HTerm.base (Term.evmReturn (Operand.var 2) (Operand.var 3)))]

noncomputable def mfn_69 : HFunc :=
  HFunc.mk "__FeCodeScalar_recv_0_0" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_70 : HFunc :=
  HFunc.mk "abi_field_size" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "payload_size" [Operand.var 0]))] (HTerm.base (Term.br (Operand.imm 1 0) 2 3)), HBlock.mk 2 [] [HStmt.mk [(6, Ty.int 256), (7, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.imm 256 32) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 7) 5 6)), b_1_55, HBlock.mk 4 [] [] (HTerm.base (Term.ret [Operand.var 2])), b_1_58, b_1_59]

noncomputable def mfn_71 : HFunc :=
  HFunc.mk "abi_payload_size" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "payload_size" [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_72 : HFunc :=
  HFunc.mk "alloc__g1d2b" [] [Ty.struct "layout_0"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(0, Ty.struct "layout_0")] (HInst.base (Inst.call "alloc_uninit__g1d2b" [])), HStmt.mk [(2, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [] (HInst.base (Inst.call "zero_bytes" [Operand.var 2, Operand.imm 256 32]))] (HTerm.base (Term.ret [Operand.var 0]))]

noncomputable def mfn_73 : HFunc :=
  HFunc.mk "alloc__g03ed" [] [Ty.struct "layout_0"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(0, Ty.struct "layout_0")] (HInst.base (Inst.call "alloc_uninit__g03ed" [])), HStmt.mk [(2, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [] (HInst.base (Inst.call "zero_bytes" [Operand.var 2, Operand.imm 256 64]))] (HTerm.base (Term.ret [Operand.var 0]))]

noncomputable def mfn_74 : HFunc :=
  HFunc.mk "alloc_bytes" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 3) 2 3)), HBlock.mk 2 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65)), b_1_55, HBlock.mk 4 [] [HStmt.mk [(7, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 0))), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 7) (Ty.int 256)))] (HTerm.base (Term.ret [Operand.var 8]))]

noncomputable def mfn_76 : HFunc :=
  HFunc.mk "alloc_uninit__g03ed" [] [Ty.struct "layout_0"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.call "alloc_bytes" [Operand.imm 256 64])), HStmt.mk [(2, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 1)])] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_82 : HFunc :=
  HFunc.mk "decode_error" [] [] [b_1_27, HBlock.mk 1 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))]

noncomputable def mfn_84 : HFunc :=
  HFunc.mk "decode_from__g8f43" [(0, Ty.struct "layout_1"), (1, Ty.int 256)] [] [b_1_27, HBlock.mk 1 [] [] (HTerm.base (Term.ret []))]

noncomputable def mfn_86 : HFunc :=
  HFunc.mk "decode_from_bounded__g3cc8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_1"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.call "checked_frame_end" [Operand.var 1, Operand.imm 256 32, Operand.var 2])), HStmt.mk [(8, Ty.struct "layout_1")] (HInst.base (Inst.call "decode_from_prechecked_head__g3cc8" [Operand.var 0, Operand.var 1, Operand.var 2]))] (HTerm.base (Term.ret [Operand.var 8]))]

noncomputable def mfn_87 : HFunc :=
  HFunc.mk "decode_from_prechecked_head__gc273" [(0, Ty.struct "layout_1"), (1, Ty.int 256), (2, Ty.int 256)] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [] (HInst.base (Inst.call "decode_from__g8f43" [Operand.var 0, Operand.var 1]))] (HTerm.base (Term.ret []))]

noncomputable def mfn_88 : HFunc :=
  HFunc.mk "decode_from_prechecked_head__g3cc8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_1"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.call "decode_field_from_prechecked_head" [Operand.var 0, Operand.var 1, Operand.var 1, Operand.var 2])), HStmt.mk [(7, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 6)])] (HTerm.base (Term.ret [Operand.var 7]))]

noncomputable def mfn_89 : HFunc :=
  HFunc.mk "decode_runtime_args" [(0, Ty.objRef (Ty.struct "layout_3"))] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(1, Ty.struct "layout_1")] (HInst.base (Inst.call "input" [])), HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.call "len__g8f43" [Operand.var 1])), HStmt.mk [] (HInst.base (Inst.call "validate_runtime_head" [Operand.var 3, Operand.imm 256 4, Operand.imm 256 0])), HStmt.mk [] (HInst.base (Inst.call "decode_from_prechecked_head__gc273" [Operand.var 1, Operand.imm 256 4, Operand.var 3]))] (HTerm.base (Term.ret []))]

noncomputable def mfn_90 : HFunc :=
  HFunc.mk "encode" [(0, Ty.int 256), (1, Ty.struct "layout_4")] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [] (HInst.base (Inst.call "impl_AbiFrame__store_word" [Operand.var 1, Operand.imm 256 0, Operand.var 0]))] (HTerm.base (Term.ret []))]

noncomputable def mfn_92 : HFunc :=
  HFunc.mk "encode_field" [(0, Ty.int 256), (1, Ty.struct "layout_4"), (2, Ty.int 256), (3, Ty.struct "layout_4")] [Ty.struct "layout_4"] [b_1_27, b_1_60, HBlock.mk 2 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.call "payload_size" [Operand.var 0])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.call "impl_AbiFrame__len" [Operand.var 1])), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.call "impl_AbiFrame__len" [Operand.var 3])), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 8) (Operand.var 10))), HStmt.mk [] (HInst.base (Inst.call "impl_AbiFrame__store_word" [Operand.var 1, Operand.var 2, Operand.var 11])), HStmt.mk [(15, Ty.struct "layout_4")] (HInst.base (Inst.call "slice" [Operand.var 3, Operand.imm 256 0, Operand.var 6])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 15])), HStmt.mk [(16, Ty.struct "layout_4")] (HInst.base (Inst.call "tail" [Operand.var 3, Operand.var 6]))] (HTerm.base (Term.ret [Operand.var 16])), b_1_55, HBlock.mk 4 [] [HStmt.mk [(20, Ty.struct "layout_4")] (HInst.base (Inst.call "slice" [Operand.var 1, Operand.var 2, Operand.imm 256 32])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 20]))] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_93 : HFunc :=
  HFunc.mk "encode_return_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_1_27, b_1_60, HBlock.mk 2 [] [HStmt.mk [(3, Ty.struct "layout_5")] (HInst.base (Inst.call "encode_alloc" [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 3])), b_1_55, HBlock.mk 4 [] [HStmt.mk [(5, Ty.struct "layout_5")] (HInst.base (Inst.call "encode_single_root_alloc" [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 5]))]

noncomputable def mfn_96 : HFunc :=
  HFunc.mk "from_raw_parts" [(0, Ty.int 256), (1, Ty.int 256)] [Ty.struct "layout_4"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(4, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 0), AggArg.op (Operand.var 1)])] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_97 : HFunc :=
  HFunc.mk "impl_trait_i256__from_word" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, b_1_61]

noncomputable def mfn_98 : HFunc :=
  HFunc.mk "impl_trait_u64__from_word" [(0, Ty.int 256)] [Ty.int 64] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 0) (Ty.int 64)))] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_101 : HFunc :=
  HFunc.mk "len__g8f43" [(0, Ty.struct "layout_1")] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 64)] (HInst.base (Inst.call "size" [Operand.var 0])), HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 2) (Ty.int 256)))] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_104 : HFunc :=
  HFunc.mk "impl_CallData__new" [] [Ty.struct "layout_1"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(1, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)])] (HTerm.base (Term.ret [Operand.var 1]))]

noncomputable def mfn_105 : HFunc :=
  HFunc.mk "new_uninit" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "alloc_bytes" [Operand.var 0])), HStmt.mk [(3, Ty.struct "layout_5")] (HInst.aggMake (Ty.struct "layout_5") [AggArg.op (Operand.var 2), AggArg.op (Operand.var 0), AggArg.op (Operand.var 0)])] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_106 : HFunc :=
  HFunc.mk "payload_size" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [] (HTerm.base (Term.ret [Operand.imm 256 32]))]

noncomputable def mfn_112 : HFunc :=
  HFunc.mk "return_bytes" [(0, Ty.objRef (Ty.struct "layout_4"))] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 0]))] (HTerm.base Term.unreachable)]

noncomputable def mfn_113 : HFunc :=
  HFunc.mk "return_value" [(0, Ty.int 256)] [] [b_1_62, b_1_63, b_1_64, HBlock.mk 3 [] [HStmt.mk [(9, Ty.struct "layout_5")] (HInst.base (Inst.call "encode_return_alloc" [Operand.var 0]))] (HTerm.base (Term.jump 11)), HBlock.mk 4 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.call "encode_word" [Operand.var 0]))] (HTerm.returnWord (Operand.var 11)), b_1_65, HBlock.mk 6 [] [HStmt.mk [(12, Ty.struct "layout_0")] (HInst.base (Inst.call "alloc__g1d2b" [])), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.call "ptr__g1d2b" [Operand.var 12])), HStmt.mk [(14, Ty.struct "layout_4")] (HInst.base (Inst.call "from_raw_parts" [Operand.var 13, Operand.imm 256 32])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 14])), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.call "ptr__g1d2b" [Operand.var 12]))] (HTerm.base (Term.jump 15)), b_1_66, b_1_67, b_1_68, b_1_69, HBlock.mk 11 [] [HStmt.mk [(31, Ty.int 256)] (HInst.extractConst (Operand.var 9) 0), HStmt.mk [(33, Ty.int 256)] (HInst.extractConst (Operand.var 9) 1)] (HTerm.base (Term.jump 13)), b_1_70, b_1_71, b_1_72, HBlock.mk 15 [] [HStmt.mk [(41, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 17), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 2) (Operand.var 41))] (HTerm.base (Term.jump 14)), b_1_73, b_1_74, b_1_75, b_1_76, b_1_77, b_1_78]

noncomputable def mfn_116 : HFunc :=
  HFunc.mk "slice" [(0, Ty.struct "layout_4"), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_4"] [b_1_27, b_1_79, HBlock.mk 2 [] [HStmt.mk [] (HInst.base (Inst.call "index_out_of_bounds" []))] (HTerm.base Term.unreachable), b_1_55, HBlock.mk 4 [] [HStmt.mk [(10, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(12, Ty.int 256)] (HInst.base (Inst.call "ptr_offset" [Operand.var 10, Operand.var 1])), HStmt.mk [(14, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 12), AggArg.op (Operand.var 2)])] (HTerm.base (Term.ret [Operand.var 14])), b_1_80]

noncomputable def mfn_117 : HFunc :=
  HFunc.mk "impl_AbiFrame__store_word" [(0, Ty.struct "layout_4"), (1, Ty.int 256), (2, Ty.int 256)] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(6, Ty.struct "layout_4")] (HInst.base (Inst.call "slice" [Operand.var 0, Operand.var 1, Operand.imm 256 32])), HStmt.mk [(8, Ty.int 256)] (HInst.extractConst (Operand.var 6) 0), HStmt.mk [] (HInst.base (Inst.call "lib__abi__store_word" [Operand.var 8, Operand.var 2]))] (HTerm.base (Term.ret []))]

noncomputable def mfn_118 : HFunc :=
  HFunc.mk "lib__abi__store_word" [(0, Ty.int 256), (1, Ty.int 256)] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.call "cast" [Operand.var 0])), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 4) (Operand.var 1) (Ty.int 256)))] (HTerm.base (Term.ret []))]

noncomputable def mfn_120 : HFunc :=
  HFunc.mk "to_word" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, b_1_61]

noncomputable def mfn_124 : HFunc :=
  HFunc.mk "zero_bytes" [(0, Ty.int 256), (1, Ty.int 256)] [] [b_1_27, HBlock.mk 1 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 0) (Operand.var 1)))] (HTerm.base (Term.ret []))]

noncomputable def mfn_126 : HFunc :=
  HFunc.mk "encode" [(0, Ty.int 256), (1, Ty.struct "layout_4")] [] [b_1_27, b_1_54, b_1_55, b_1_81, b_1_82, HBlock.mk 6 [] [HStmt.mk [(7, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(8, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 7)))] (HTerm.base (Term.br (Operand.var 8) 7 18)), b_1_83, b_1_84, HBlock.mk 9 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_85, HBlock.mk 11 [] [HStmt.mk [(15, Ty.int 256)] (HInst.extractConst (Operand.var 1) 0)] (HTerm.base (Term.jump 12)), b_1_86, b_1_28, b_1_29, b_1_30, HBlock.mk 16 [] [HStmt.mk [(16, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.imm 256 0)))] (HTerm.base (Term.jump 17)), HBlock.mk 17 [] [HStmt.mk [(17, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 16), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 19)), HBlock.mk 18 [] [HStmt.mk [(9, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 9) (Operand.imm 256 0))), HStmt.mk [(12, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 12) 7 10)), HBlock.mk 19 [] [HStmt.mk [(18, Ty.int 256)] (HInst.extractConst (Operand.var 17) 0)] (HTerm.base (Term.jump 20)), b_1_33, b_1_87, b_1_88, b_1_34, HBlock.mk 24 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 18) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 25)), HBlock.mk 25 [] [] (HTerm.base (Term.jump 2)), b_1_89]

noncomputable def mfn_127 : HFunc :=
  HFunc.mk "encode_field" [(0, Ty.int 256), (1, Ty.struct "layout_4"), (2, Ty.int 256), (3, Ty.struct "layout_4")] [Ty.struct "layout_4"] (([b_1_27, b_1_60, b_1_56, b_1_57, HBlock.mk 7 [] [] (HTerm.base (Term.jump 5)), HBlock.mk 5 [] [] (HTerm.base (Term.jump 9)), b_1_90, HBlock.mk 10 [] [HStmt.mk [(24, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1)] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [] (HTerm.base (Term.jump 12)), b_1_86, HBlock.mk 13 [] [HStmt.mk [(25, Ty.int 256)] (HInst.extractConst (Operand.var 3) 1)] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 24) (Operand.var 25)))] (HTerm.base (Term.jump 15)), b_1_30, b_1_91, b_1_31, HBlock.mk 18 [] [HStmt.mk [(26, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 2) (Operand.var 26)))] (HTerm.base (Term.br (Operand.var 27) 19 30)), b_1_92, b_1_33, HBlock.mk 21 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_88, HBlock.mk 23 [] [HStmt.mk [(33, Ty.int 256)] (HInst.extractConst (Operand.var 1) 0)] (HTerm.base (Term.jump 24)), b_1_35, b_1_36, b_1_37, b_1_93, HBlock.mk 28 [] [HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 33) (Operand.var 2)))] (HTerm.base (Term.jump 29)), HBlock.mk 29 [] [HStmt.mk [(35, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 34), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 31)), HBlock.mk 30 [] [HStmt.mk [(28, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(29, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 28) (Operand.var 2))), HStmt.mk [(30, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 29)))] (HTerm.base (Term.br (Operand.var 30) 19 22)), HBlock.mk 31 [] [HStmt.mk [(36, Ty.int 256)] (HInst.extractConst (Operand.var 35) 0)] (HTerm.base (Term.jump 32)), b_1_41, b_1_94, b_1_42] ++ [b_1_43, HBlock.mk 36 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 36) (Operand.var 11) (Ty.int 256)))] (HTerm.base (Term.jump 37)), HBlock.mk 37 [] [] (HTerm.base (Term.jump 14)), HBlock.mk 14 [] [] (HTerm.base (Term.jump 39)), b_1_95, HBlock.mk 40 [] [HStmt.mk [(37, Ty.int 256)] (HInst.extractConst (Operand.var 3) 1), HStmt.mk [(38, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 37)))] (HTerm.base (Term.br (Operand.var 38) 41 52)), b_1_46, b_1_47, HBlock.mk 43 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_49, HBlock.mk 45 [] [HStmt.mk [(42, Ty.int 256)] (HInst.extractConst (Operand.var 3) 0)] (HTerm.base (Term.jump 46)), b_1_50, b_1_51, b_1_96, b_1_52, HBlock.mk 50 [] [HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 42) (Operand.imm 256 0)))] (HTerm.base (Term.jump 51)), HBlock.mk 51 [] [HStmt.mk [(44, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 43), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 38)), HBlock.mk 52 [] [HStmt.mk [(39, Ty.int 256)] (HInst.extractConst (Operand.var 3) 1), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 39) (Operand.imm 256 0))), HStmt.mk [(41, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 40)))] (HTerm.base (Term.br (Operand.var 41) 41 44)), HBlock.mk 38 [] [] (HTerm.base (Term.jump 54)), b_1_97, b_1_98, b_1_99, b_1_100, b_1_101, HBlock.mk 59 [] [HStmt.mk [(45, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(46, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 45)))] (HTerm.base (Term.br (Operand.var 46) 60 71)), b_1_102, b_1_103, HBlock.mk 62 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_104, HBlock.mk 64 [] [HStmt.mk [(50, Ty.int 256)] (HInst.extractConst (Operand.var 44) 0)] (HTerm.base (Term.jump 65)), b_1_105, b_1_106]) ++ ([HBlock.mk 67 [] [] (HTerm.base (Term.jump 68)), b_1_107, HBlock.mk 69 [] [HStmt.mk [(51, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 50) (Operand.imm 256 0)))] (HTerm.base (Term.jump 70)), HBlock.mk 70 [] [HStmt.mk [(52, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 51), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 72)), HBlock.mk 71 [] [HStmt.mk [(47, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(48, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 47) (Operand.imm 256 0))), HStmt.mk [(49, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 48)))] (HTerm.base (Term.br (Operand.var 49) 60 63)), HBlock.mk 72 [] [HStmt.mk [(53, Ty.int 256)] (HInst.extractConst (Operand.var 52) 0)] (HTerm.base (Term.jump 73)), b_1_108, b_1_109, b_1_110, b_1_111, HBlock.mk 77 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 53) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 78)), b_1_112, HBlock.mk 79 [] [] (HTerm.base (Term.jump 53)), HBlock.mk 53 [] [] (HTerm.base (Term.jump 81)), b_1_113, HBlock.mk 82 [] [HStmt.mk [(54, Ty.int 256)] (HInst.extractConst (Operand.var 3) 1), HStmt.mk [(55, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 54)))] (HTerm.base (Term.br (Operand.var 55) 83 86)), b_1_114, b_1_115, HBlock.mk 85 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_116, HBlock.mk 87 [] [HStmt.mk [(56, Ty.int 256)] (HInst.extractConst (Operand.var 3) 0)] (HTerm.base (Term.jump 88)), b_1_117, HBlock.mk 89 [] [] (HTerm.base (Term.jump 90)), b_1_118, b_1_119, HBlock.mk 92 [] [HStmt.mk [(57, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 56) (Operand.imm 256 32)))] (HTerm.base (Term.jump 93)), HBlock.mk 93 [] [HStmt.mk [(58, Ty.int 256)] (HInst.extractConst (Operand.var 3) 1), HStmt.mk [(59, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 58) (Operand.imm 256 32))), HStmt.mk [(60, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 57), AggArg.op (Operand.var 59)])] (HTerm.base (Term.jump 80)), HBlock.mk 80 [] [] (HTerm.base (Term.ret [Operand.var 60])), b_1_55, HBlock.mk 4 [] [] (HTerm.base (Term.jump 95)), b_1_120, HBlock.mk 96 [] [HStmt.mk [(61, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(62, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 2) (Operand.var 61)))] (HTerm.base (Term.br (Operand.var 62) 97 108))] ++ ([b_1_121, b_1_122, HBlock.mk 99 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_123, HBlock.mk 101 [] [HStmt.mk [(66, Ty.int 256)] (HInst.extractConst (Operand.var 1) 0)] (HTerm.base (Term.jump 102)), b_1_124, b_1_125, b_1_126, b_1_127, HBlock.mk 106 [] [HStmt.mk [(67, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 66) (Operand.var 2)))] (HTerm.base (Term.jump 107)), HBlock.mk 107 [] [HStmt.mk [(68, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 67), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 94)), HBlock.mk 108 [] [HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 1) 1), HStmt.mk [(64, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 63) (Operand.var 2))), HStmt.mk [(65, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 64)))] (HTerm.base (Term.br (Operand.var 65) 97 100)), HBlock.mk 94 [] [] (HTerm.base (Term.jump 110)), b_1_128, b_1_129, b_1_130, b_1_131, b_1_132, HBlock.mk 115 [] [HStmt.mk [(69, Ty.int 256)] (HInst.extractConst (Operand.var 68) 1), HStmt.mk [(70, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 69)))] (HTerm.base (Term.br (Operand.var 70) 116 127)), b_1_133, b_1_134, HBlock.mk 118 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_135, HBlock.mk 120 [] [HStmt.mk [(74, Ty.int 256)] (HInst.extractConst (Operand.var 68) 0)] (HTerm.base (Term.jump 121)), HBlock.mk 121 [] [] (HTerm.base (Term.jump 122)), b_1_136, b_1_137, b_1_138, HBlock.mk 125 [] [HStmt.mk [(75, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 74) (Operand.imm 256 0)))] (HTerm.base (Term.jump 126)), HBlock.mk 126 [] [HStmt.mk [(76, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 75), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 128)), HBlock.mk 127 [] [HStmt.mk [(71, Ty.int 256)] (HInst.extractConst (Operand.var 68) 1), HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 71) (Operand.imm 256 0))), HStmt.mk [(73, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 72)))] (HTerm.base (Term.br (Operand.var 73) 116 119)), HBlock.mk 128 [] [HStmt.mk [(77, Ty.int 256)] (HInst.extractConst (Operand.var 76) 0)] (HTerm.base (Term.jump 129))] ++ [b_1_139, HBlock.mk 130 [] [] (HTerm.base (Term.jump 131)), b_1_140, b_1_141, HBlock.mk 133 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 77) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 134)), b_1_142, HBlock.mk 135 [] [] (HTerm.base (Term.jump 109)), HBlock.mk 109 [] [] (HTerm.base (Term.ret [Operand.var 3]))])))

noncomputable def mfn_128 : HFunc :=
  HFunc.mk "new_uninit" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(5, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 5) 5 6)), b_1_143, b_1_57, HBlock.mk 7 [] [HStmt.mk [(8, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 0))), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 8) (Ty.int 256)))] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [HStmt.mk [(3, Ty.struct "layout_5")] (HInst.aggMake (Ty.struct "layout_5") [AggArg.op (Operand.var 9), AggArg.op (Operand.var 0), AggArg.op (Operand.var 0)])] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_130 : HFunc :=
  HFunc.mk "slice" [(0, Ty.struct "layout_4"), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_4"] [b_1_27, b_1_79, HBlock.mk 2 [] [] (HTerm.base (Term.jump 7)), b_1_83, HBlock.mk 8 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_55, HBlock.mk 4 [] [HStmt.mk [(10, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0)] (HTerm.base (Term.jump 10)), b_1_85, b_1_144, b_1_86, b_1_28, HBlock.mk 14 [] [HStmt.mk [(23, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 10) (Operand.var 1)))] (HTerm.base (Term.jump 9)), HBlock.mk 9 [] [HStmt.mk [(14, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 23), AggArg.op (Operand.var 2)])] (HTerm.base (Term.ret [Operand.var 14])), b_1_80]

noncomputable def mfn_131 : HFunc :=
  HFunc.mk "impl_AbiFrame__store_word" [(0, Ty.struct "layout_4"), (1, Ty.int 256), (2, Ty.int 256)] [] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(12, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 12)))] (HTerm.base (Term.br (Operand.var 13) 5 16)), b_1_82, b_1_57, HBlock.mk 7 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_84, HBlock.mk 9 [] [HStmt.mk [(19, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0)] (HTerm.base (Term.jump 10)), b_1_85, b_1_144, b_1_86, b_1_28, HBlock.mk 14 [] [HStmt.mk [(20, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 19) (Operand.var 1)))] (HTerm.base (Term.jump 15)), HBlock.mk 15 [] [HStmt.mk [(21, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 20), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 2)), HBlock.mk 16 [] [HStmt.mk [(14, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 14) (Operand.var 1))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 16) 5 8)), HBlock.mk 2 [] [HStmt.mk [(8, Ty.int 256)] (HInst.extractConst (Operand.var 21) 0)] (HTerm.base (Term.jump 18)), b_1_32, b_1_92, b_1_33, b_1_87, HBlock.mk 22 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 8) (Operand.var 2) (Ty.int 256)))] (HTerm.base (Term.jump 17)), HBlock.mk 17 [] [] (HTerm.base (Term.ret []))]

noncomputable def mfn_132 : HFunc :=
  HFunc.mk "lib__abi__store_word" [(0, Ty.int 256), (1, Ty.int 256)] [] [b_1_27, b_1_54, b_1_55, b_1_145, HBlock.mk 2 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 0) (Operand.var 1) (Ty.int 256)))] (HTerm.base (Term.ret []))]

noncomputable def mfn_134 : HFunc :=
  HFunc.mk "abi_field_size" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, HBlock.mk 1 [] [] (HTerm.base (Term.jump 8)), b_1_84, HBlock.mk 9 [] [] (HTerm.base (Term.jump 7)), HBlock.mk 7 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 2 3)), HBlock.mk 2 [] [HStmt.mk [(6, Ty.int 256), (7, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.imm 256 32) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 7) 5 6)), b_1_55, HBlock.mk 4 [] [] (HTerm.base (Term.ret [Operand.imm 256 32])), b_1_58, b_1_59]

noncomputable def mfn_135 : HFunc :=
  HFunc.mk "abi_payload_size" [(0, Ty.int 256)] [Ty.int 256] [b_1_27, b_1_54, b_1_55, b_1_145, HBlock.mk 2 [] [] (HTerm.base (Term.ret [Operand.imm 256 32]))]

noncomputable def mfn_136 : HFunc :=
  HFunc.mk "alloc__g1d2b" [] [Ty.struct "layout_0"] [b_1_27, b_1_54, b_1_55, b_1_81, b_1_82, b_1_146, b_1_147, b_1_84, b_1_148, b_1_149, HBlock.mk 2 [] [HStmt.mk [(2, Ty.int 256)] (HInst.extractConst (Operand.var 11) 0), HStmt.mk [] (HInst.base (Inst.call "zero_bytes" [Operand.var 2, Operand.imm 256 32]))] (HTerm.base (Term.ret [Operand.var 11]))]

noncomputable def mfn_137 : HFunc :=
  HFunc.mk "alloc__g03ed" [] [Ty.struct "layout_0"] [b_1_27, b_1_54, b_1_55, b_1_81, b_1_82, HBlock.mk 6 [] [HStmt.mk [(6, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 6) 7 8)), b_1_147, b_1_84, HBlock.mk 9 [] [HStmt.mk [(9, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 9) (Ty.int 256)))] (HTerm.base (Term.jump 10)), b_1_149, b_1_150, b_1_86, HBlock.mk 13 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 2) (Operand.imm 256 64)))] (HTerm.base (Term.jump 11)), b_1_151]

noncomputable def mfn_139 : HFunc :=
  HFunc.mk "alloc_uninit__g03ed" [] [Ty.struct "layout_0"] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(4, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 4) 5 6)), b_1_143, b_1_57, HBlock.mk 7 [] [HStmt.mk [(7, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 7) (Ty.int 256)))] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [HStmt.mk [(2, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 8)])] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_142 : HFunc :=
  HFunc.mk "encode_return_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] ((([b_1_27, b_1_60, b_1_56, b_1_57, b_1_83, b_1_84, b_1_90, b_1_85, b_1_144, b_1_86, b_1_28, b_1_29, HBlock.mk 15 [] [HStmt.mk [(8, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 8) 16 17)), HBlock.mk 16 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65)), b_1_31, b_1_32, b_1_92, b_1_33, b_1_87, HBlock.mk 22 [] [HStmt.mk [(11, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 23)), b_1_34, HBlock.mk 24 [] [HStmt.mk [(13, Ty.int 256)] (HInst.extractConst (Operand.var 11) 0)] (HTerm.base (Term.jump 25)), b_1_36, b_1_37, HBlock.mk 27 [] [HStmt.mk [(14, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 13), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 28)), b_1_38, b_1_39, b_1_152, b_1_40, b_1_41, b_1_94, HBlock.mk 34 [] [HStmt.mk [(16, Ty.int 256)] (HInst.extractConst (Operand.var 14) 1), HStmt.mk [(17, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 16)))] (HTerm.base (Term.br (Operand.var 17) 35 46))] ++ [b_1_43, b_1_153, HBlock.mk 37 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_154, HBlock.mk 39 [] [HStmt.mk [(22, Ty.int 256)] (HInst.extractConst (Operand.var 14) 0)] (HTerm.base (Term.jump 40)), b_1_45, b_1_46, b_1_47, b_1_48, HBlock.mk 44 [] [HStmt.mk [(23, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 22) (Operand.imm 256 0)))] (HTerm.base (Term.jump 45)), HBlock.mk 45 [] [HStmt.mk [(24, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 23), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 47)), HBlock.mk 46 [] [HStmt.mk [(18, Ty.int 256)] (HInst.extractConst (Operand.var 14) 1), HStmt.mk [(19, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 18) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 35 38)), HBlock.mk 47 [] [HStmt.mk [(25, Ty.int 256)] (HInst.extractConst (Operand.var 24) 0)] (HTerm.base (Term.jump 48)), b_1_96, b_1_52, b_1_155, b_1_53, HBlock.mk 52 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 25) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 53)), b_1_156, b_1_97, HBlock.mk 55 [] [] (HTerm.base (Term.jump 5)), HBlock.mk 5 [] [] (HTerm.base (Term.ret [Operand.var 11])), b_1_55, HBlock.mk 4 [] [] (HTerm.base (Term.jump 57)), b_1_100, HBlock.mk 58 [] [HStmt.mk [(26, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 0]))] (HTerm.base (Term.jump 59)), HBlock.mk 59 [] [] (HTerm.base (Term.jump 60)), HBlock.mk 60 [] [HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 26) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 27) 61 62)), HBlock.mk 61 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65)), b_1_157, b_1_104, HBlock.mk 64 [] [] (HTerm.base (Term.jump 65))]) ++ ([b_1_105, b_1_106, HBlock.mk 67 [] [HStmt.mk [(28, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 26]))] (HTerm.base (Term.jump 68)), b_1_107, HBlock.mk 69 [] [HStmt.mk [(29, Ty.int 256)] (HInst.extractConst (Operand.var 28) 0)] (HTerm.base (Term.jump 70)), b_1_158, b_1_159, HBlock.mk 72 [] [HStmt.mk [(30, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 29), AggArg.op (Operand.var 26)])] (HTerm.base (Term.jump 73)), b_1_108, b_1_109, HBlock.mk 75 [] [HStmt.mk [(31, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(32, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 31)))] (HTerm.base (Term.br (Operand.var 32) 76 79)), b_1_111, b_1_160, HBlock.mk 78 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_161, HBlock.mk 80 [] [HStmt.mk [(33, Ty.int 256)] (HInst.extractConst (Operand.var 30) 0)] (HTerm.base (Term.jump 81)), b_1_113, HBlock.mk 82 [] [] (HTerm.base (Term.jump 83)), b_1_114, b_1_115, HBlock.mk 85 [] [HStmt.mk [(34, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 33) (Operand.imm 256 32)))] (HTerm.base (Term.jump 86)), HBlock.mk 86 [] [HStmt.mk [(35, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(36, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 35) (Operand.imm 256 32))), HStmt.mk [(37, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 34), AggArg.op (Operand.var 36)])] (HTerm.base (Term.jump 87)), b_1_162, b_1_117, HBlock.mk 89 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 90 180)), b_1_118, b_1_119, b_1_163, b_1_164, HBlock.mk 94 [] [] (HTerm.base (Term.jump 95)), HBlock.mk 95 [] [HStmt.mk [(38, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1)] (HTerm.base (Term.jump 96)), b_1_165] ++ [b_1_121, HBlock.mk 98 [] [HStmt.mk [(39, Ty.int 256)] (HInst.extractConst (Operand.var 37) 1)] (HTerm.base (Term.jump 99)), HBlock.mk 99 [] [HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 38) (Operand.var 39)))] (HTerm.base (Term.jump 100)), b_1_123, b_1_166, b_1_124, HBlock.mk 103 [] [HStmt.mk [(41, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(42, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 41)))] (HTerm.base (Term.br (Operand.var 42) 104 115)), b_1_126, b_1_127, HBlock.mk 106 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), HBlock.mk 107 [] [] (HTerm.base (Term.jump 108)), HBlock.mk 108 [] [HStmt.mk [(46, Ty.int 256)] (HInst.extractConst (Operand.var 30) 0)] (HTerm.base (Term.jump 109)), b_1_167, b_1_128, b_1_129, b_1_130, HBlock.mk 113 [] [HStmt.mk [(47, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 46) (Operand.imm 256 0)))] (HTerm.base (Term.jump 114)), HBlock.mk 114 [] [HStmt.mk [(48, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 47), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 116)), HBlock.mk 115 [] [HStmt.mk [(43, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(44, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 43) (Operand.imm 256 0))), HStmt.mk [(45, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 44)))] (HTerm.base (Term.br (Operand.var 45) 104 107)), HBlock.mk 116 [] [HStmt.mk [(49, Ty.int 256)] (HInst.extractConst (Operand.var 48) 0)] (HTerm.base (Term.jump 117)), b_1_134, b_1_168, b_1_135, HBlock.mk 120 [] [] (HTerm.base (Term.jump 121)), HBlock.mk 121 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 49) (Operand.var 40) (Ty.int 256)))] (HTerm.base (Term.jump 122)), b_1_136, b_1_137, b_1_138, HBlock.mk 125 [] [HStmt.mk [(50, Ty.int 256)] (HInst.extractConst (Operand.var 37) 1), HStmt.mk [(51, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 50)))] (HTerm.base (Term.br (Operand.var 51) 126 137)), b_1_169, b_1_170, b_1_171])) ++ (([b_1_139, HBlock.mk 130 [] [HStmt.mk [(55, Ty.int 256)] (HInst.extractConst (Operand.var 37) 0)] (HTerm.base (Term.jump 131)), b_1_140, b_1_141, b_1_172, b_1_142, HBlock.mk 135 [] [HStmt.mk [(56, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 55) (Operand.imm 256 0)))] (HTerm.base (Term.jump 136)), HBlock.mk 136 [] [HStmt.mk [(57, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 56), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 138)), HBlock.mk 137 [] [HStmt.mk [(52, Ty.int 256)] (HInst.extractConst (Operand.var 37) 1), HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 52) (Operand.imm 256 0))), HStmt.mk [(54, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 53)))] (HTerm.base (Term.br (Operand.var 54) 126 129)), HBlock.mk 138 [] [] (HTerm.base (Term.jump 139)), b_1_173, b_1_174, b_1_175, b_1_176, HBlock.mk 143 [] [] (HTerm.base (Term.jump 144)), HBlock.mk 144 [] [HStmt.mk [(58, Ty.int 256)] (HInst.extractConst (Operand.var 57) 1), HStmt.mk [(59, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 58)))] (HTerm.base (Term.br (Operand.var 59) 145 156)), b_1_177, b_1_178, HBlock.mk 147 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_179, HBlock.mk 149 [] [HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 57) 0)] (HTerm.base (Term.jump 150)), HBlock.mk 150 [] [] (HTerm.base (Term.jump 151)), b_1_180, HBlock.mk 152 [] [] (HTerm.base (Term.jump 153)), b_1_181, HBlock.mk 154 [] [HStmt.mk [(64, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 63) (Operand.imm 256 0)))] (HTerm.base (Term.jump 155)), HBlock.mk 155 [] [HStmt.mk [(65, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 64), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 157)), HBlock.mk 156 [] [HStmt.mk [(60, Ty.int 256)] (HInst.extractConst (Operand.var 57) 1), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 60) (Operand.imm 256 0))), HStmt.mk [(62, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 61)))] (HTerm.base (Term.br (Operand.var 62) 145 148)), HBlock.mk 157 [] [HStmt.mk [(66, Ty.int 256)] (HInst.extractConst (Operand.var 65) 0)] (HTerm.base (Term.jump 158)), HBlock.mk 158 [] [] (HTerm.base (Term.jump 159)), HBlock.mk 159 [] [] (HTerm.base (Term.jump 160)), b_1_182] ++ [b_1_183, HBlock.mk 162 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 66) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 163)), b_1_184, b_1_185, b_1_186, HBlock.mk 166 [] [] (HTerm.base (Term.jump 167)), HBlock.mk 167 [] [HStmt.mk [(67, Ty.int 256)] (HInst.extractConst (Operand.var 37) 1), HStmt.mk [(68, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 67)))] (HTerm.base (Term.br (Operand.var 68) 168 171)), b_1_187, HBlock.mk 169 [] [] (HTerm.base (Term.jump 170)), HBlock.mk 170 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), HBlock.mk 171 [] [] (HTerm.base (Term.jump 172)), HBlock.mk 172 [] [HStmt.mk [(69, Ty.int 256)] (HInst.extractConst (Operand.var 37) 0)] (HTerm.base (Term.jump 173)), b_1_188, b_1_189, b_1_190, HBlock.mk 176 [] [] (HTerm.base (Term.jump 177)), HBlock.mk 177 [] [HStmt.mk [(70, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 69) (Operand.imm 256 32)))] (HTerm.base (Term.jump 178)), HBlock.mk 178 [] [HStmt.mk [(71, Ty.int 256)] (HInst.extractConst (Operand.var 37) 1), HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 71) (Operand.imm 256 32))), HStmt.mk [(73, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 70), AggArg.op (Operand.var 72)])] (HTerm.base (Term.jump 179)), HBlock.mk 179 [] [] (HTerm.base (Term.jump 224)), b_1_191, b_1_192, b_1_193, HBlock.mk 183 [] [HStmt.mk [(74, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(75, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 74)))] (HTerm.base (Term.br (Operand.var 75) 184 195)), HBlock.mk 184 [] [] (HTerm.base (Term.jump 185)), b_1_194, HBlock.mk 186 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_195, HBlock.mk 188 [] [HStmt.mk [(79, Ty.int 256)] (HInst.extractConst (Operand.var 30) 0)] (HTerm.base (Term.jump 189)), HBlock.mk 189 [] [] (HTerm.base (Term.jump 190)), b_1_196, b_1_197, HBlock.mk 192 [] [] (HTerm.base (Term.jump 193))]) ++ ([HBlock.mk 193 [] [HStmt.mk [(80, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 79) (Operand.imm 256 0)))] (HTerm.base (Term.jump 194)), HBlock.mk 194 [] [HStmt.mk [(81, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 80), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 196)), HBlock.mk 195 [] [HStmt.mk [(76, Ty.int 256)] (HInst.extractConst (Operand.var 30) 1), HStmt.mk [(77, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 76) (Operand.imm 256 0))), HStmt.mk [(78, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 77)))] (HTerm.base (Term.br (Operand.var 78) 184 187)), b_1_198, b_1_199, b_1_200, HBlock.mk 199 [] [] (HTerm.base (Term.jump 200)), HBlock.mk 200 [] [] (HTerm.base (Term.jump 201)), HBlock.mk 201 [] [] (HTerm.base (Term.jump 202)), HBlock.mk 202 [] [HStmt.mk [(82, Ty.int 256)] (HInst.extractConst (Operand.var 81) 1), HStmt.mk [(83, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 82)))] (HTerm.base (Term.br (Operand.var 83) 203 214)), b_1_201, b_1_202, HBlock.mk 205 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_1_203, HBlock.mk 207 [] [HStmt.mk [(87, Ty.int 256)] (HInst.extractConst (Operand.var 81) 0)] (HTerm.base (Term.jump 208)), HBlock.mk 208 [] [] (HTerm.base (Term.jump 209)), b_1_204, HBlock.mk 210 [] [] (HTerm.base (Term.jump 211)), b_1_205, HBlock.mk 212 [] [HStmt.mk [(88, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 87) (Operand.imm 256 0)))] (HTerm.base (Term.jump 213)), HBlock.mk 213 [] [HStmt.mk [(89, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 88), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 215)), HBlock.mk 214 [] [HStmt.mk [(84, Ty.int 256)] (HInst.extractConst (Operand.var 81) 1), HStmt.mk [(85, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 84) (Operand.imm 256 0))), HStmt.mk [(86, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 85)))] (HTerm.base (Term.br (Operand.var 86) 203 206)), HBlock.mk 215 [] [HStmt.mk [(90, Ty.int 256)] (HInst.extractConst (Operand.var 89) 0)] (HTerm.base (Term.jump 216)), HBlock.mk 216 [] [] (HTerm.base (Term.jump 217)), HBlock.mk 217 [] [] (HTerm.base (Term.jump 218)), b_1_206, b_1_207, HBlock.mk 220 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 90) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 221)), b_1_208, b_1_209, b_1_210, HBlock.mk 224 [Phi.mk 91 (Ty.struct "layout_4") [(Operand.var 73, 179), (Operand.var 37, 223)]] [] (HTerm.base (Term.jump 56))] ++ [HBlock.mk 56 [] [] (HTerm.base (Term.ret [Operand.var 28]))])))

noncomputable def mfn_144 : HFunc :=
  HFunc.mk "alloc__g1d2b" [] [Ty.struct "layout_0"] [b_1_27, b_1_54, b_1_55, b_1_81, b_1_82, b_1_146, b_1_147, b_1_84, b_1_148, b_1_149, b_1_150, b_1_86, HBlock.mk 13 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 2) (Operand.imm 256 32)))] (HTerm.base (Term.jump 11)), b_1_151]

noncomputable def mfn_145 : HFunc :=
  HFunc.mk "return_value" [(0, Ty.int 256)] [] ((([b_1_62, b_1_63, b_1_64, b_1_211, b_1_34, b_1_212, b_1_36, b_1_37, b_1_93, b_1_38, b_1_39, b_1_152, b_1_40, b_1_41, b_1_94, b_1_42, b_1_213, b_1_214, b_1_44, b_1_154, b_1_95, b_1_45, b_1_46, b_1_215, b_1_48, b_1_216, b_1_217, b_1_50, b_1_218, b_1_96, b_1_52, b_1_155] ++ [b_1_53, b_1_219, b_1_156, b_1_220, b_1_98, b_1_99, b_1_221, b_1_101, b_1_222, b_1_102, b_1_103, b_1_157, b_1_104, b_1_223, b_1_224, b_1_225, b_1_226, b_1_107, b_1_227, b_1_158, b_1_159, b_1_228, b_1_108, b_1_109, b_1_110, b_1_229, b_1_160, b_1_112, b_1_161, b_1_230, b_1_113, b_1_231]) ++ ([b_1_232, b_1_115, b_1_233, b_1_116, b_1_162, b_1_117, b_1_234, b_1_118, b_1_235, b_1_163, b_1_164, b_1_236, b_1_120, b_1_165, b_1_237, b_1_122, b_1_238, b_1_239, b_1_166, b_1_240, b_1_125, b_1_126, b_1_127, b_1_241, b_1_242, b_1_243, b_1_167, b_1_128, b_1_244, b_1_130, b_1_131, b_1_132] ++ ([b_1_245, b_1_133, b_1_246, b_1_168, b_1_135, b_1_247, b_1_248, b_1_136, b_1_137, b_1_138, b_1_249, b_1_169, b_1_170, b_1_171, b_1_139, b_1_250, b_1_140, b_1_141, b_1_172, b_1_142, b_1_251, b_1_252, b_1_253, b_1_254, b_1_173, b_1_174, b_1_175, b_1_176, b_1_255, b_1_256, b_1_177, b_1_178] ++ [b_1_257, b_1_179, b_1_258, b_1_259, b_1_180, b_1_260, b_1_181, b_1_261, b_1_262, b_1_263, b_1_264, b_1_265, b_1_266, b_1_182, b_1_183, b_1_267, b_1_184, b_1_185, b_1_186, b_1_268, b_1_269, b_1_187, b_1_270, b_1_271, b_1_272, b_1_273, b_1_188, b_1_189, b_1_190, b_1_274, b_1_275, b_1_276]))) ++ (([b_1_277, b_1_191, b_1_192, b_1_193, b_1_278, b_1_279, b_1_194, b_1_280, b_1_195, b_1_281, b_1_282, b_1_196, b_1_197, b_1_283, b_1_284, b_1_285, b_1_286, b_1_198, b_1_199, b_1_200, b_1_287, b_1_288, b_1_289, b_1_290, b_1_201, b_1_202, b_1_291, b_1_203, b_1_292, b_1_293, b_1_204, b_1_294] ++ [b_1_205, b_1_295, b_1_296, b_1_297, b_1_298, b_1_299, b_1_300, b_1_206, b_1_207, b_1_301, b_1_208, b_1_209, b_1_210, b_1_302, b_1_303, b_1_304, b_1_305, b_1_306, b_1_307, b_1_308, b_1_309, b_1_310, b_1_311, b_1_312, b_1_313, b_1_314, b_1_315, b_1_316, b_1_317, b_1_318, b_1_319, b_1_320]) ++ ([b_1_321, b_1_322, b_1_323, b_1_324, b_1_325, b_1_326, b_1_327, b_1_328, b_1_329, b_1_330, b_1_65, b_1_331, b_1_332, b_1_333, b_1_334, b_1_335, b_1_336, b_1_337, b_1_338, b_1_339, b_1_340, b_1_341, b_1_342, b_1_343, b_1_344, b_1_345, b_1_346, b_1_347, b_1_348, b_1_349, b_1_350, b_1_351] ++ ([b_1_352, b_1_353, b_1_354, b_1_355, b_1_356, b_1_357, b_1_358, b_1_359, b_1_360, b_1_361, b_1_362, b_1_363, b_1_364, b_1_365, b_1_366, b_1_367, b_1_368, b_1_369, b_1_370, b_1_371, b_1_372, b_1_373, b_1_374, b_1_375, b_1_376, b_1_377, b_1_378, b_1_379, b_1_380, b_1_381, b_1_382, b_1_66] ++ [b_1_67, b_1_68, b_1_69, b_1_383, b_1_70, b_1_71, b_1_72, b_1_384, b_1_73, b_1_74, b_1_75, b_1_76, b_1_77, b_1_78]))))

noncomputable def mfn_146 : HFunc :=
  HFunc.mk "return_value" [(0, Ty.int 256)] [] ((([b_1_62, b_1_63, b_1_64, b_1_211, b_1_34, b_1_212, b_1_36, b_1_37, b_1_93, b_1_38, b_1_39, b_1_152, b_1_40, b_1_41, b_1_94, b_1_42, b_1_213, b_1_214, b_1_44, b_1_154, b_1_95, b_1_45, b_1_46, b_1_215, b_1_48, b_1_216, b_1_217, b_1_50, b_1_218, b_1_96, b_1_52, b_1_155] ++ ([b_1_53, b_1_219, b_1_156, b_1_220, b_1_98, b_1_99, b_1_221, b_1_101, b_1_222, b_1_102, b_1_103, b_1_157, b_1_104, b_1_223, b_1_224, b_1_225, b_1_226, b_1_107, b_1_227, b_1_158, b_1_159, b_1_228, b_1_108, b_1_109, b_1_110, b_1_229, b_1_160, b_1_112, b_1_161, b_1_230, b_1_113, b_1_231] ++ [b_1_232, b_1_115, b_1_233, b_1_116, b_1_162, b_1_117, b_1_234, b_1_118, b_1_235, b_1_163, b_1_164, b_1_236, b_1_120, b_1_165, b_1_237, b_1_122, b_1_238, b_1_239, b_1_166, b_1_240, b_1_125, b_1_126, b_1_127, b_1_241, b_1_242, b_1_243, b_1_167, b_1_128, b_1_244, b_1_130, b_1_131, b_1_132])) ++ ([b_1_245, b_1_133, b_1_246, b_1_168, b_1_135, b_1_247, b_1_248, b_1_136, b_1_137, b_1_138, b_1_249, b_1_169, b_1_170, b_1_171, b_1_139, b_1_250, b_1_140, b_1_141, b_1_172, b_1_142, b_1_251, b_1_252, b_1_253, b_1_254, b_1_173, b_1_174, b_1_175, b_1_176, b_1_255, b_1_256, b_1_177, b_1_178] ++ ([b_1_257, b_1_179, b_1_258, b_1_259, b_1_180, b_1_260, b_1_181, b_1_261, b_1_262, b_1_263, b_1_264, b_1_265, b_1_266, b_1_182, b_1_183, b_1_267, b_1_184, b_1_185, b_1_186, b_1_268, b_1_269, b_1_187, b_1_270, b_1_271, b_1_272, b_1_273, b_1_188, b_1_189, b_1_190, b_1_274, b_1_275, b_1_276] ++ [b_1_277, b_1_191, b_1_192, b_1_193, b_1_278, b_1_279, b_1_194, b_1_280, b_1_195, b_1_281, b_1_282, b_1_196, b_1_197, b_1_283, b_1_284, b_1_285, b_1_286, b_1_198, b_1_199, b_1_200, b_1_287, b_1_288, b_1_289, b_1_290, b_1_201, b_1_202, b_1_291, b_1_203, b_1_292, b_1_293, b_1_204, b_1_294]))) ++ (([b_1_205, b_1_295, b_1_296, b_1_297, b_1_298, b_1_299, b_1_300, b_1_206, b_1_207, b_1_301, b_1_208, b_1_209, b_1_210, b_1_302, b_1_303, b_1_304, b_1_305, b_1_306, b_1_307, b_1_308, b_1_309, b_1_310, b_1_311, b_1_312, b_1_313, b_1_314, b_1_315, b_1_316, b_1_317, b_1_318, b_1_319, b_1_320] ++ ([b_1_321, b_1_322, b_1_323, b_1_324, b_1_325, b_1_326, b_1_327, b_1_328, b_1_329, b_1_330, b_1_65, b_1_331, b_1_332, b_1_333, b_1_334, b_1_335, b_1_336, b_1_337, b_1_338, b_1_339, b_1_340, b_1_341, b_1_342, b_1_343, b_1_344, b_1_345, b_1_346, b_1_347, b_1_348, b_1_349, b_1_350, b_1_351] ++ [b_1_352, b_1_353, b_1_354, b_1_355, b_1_356, b_1_357, b_1_358, b_1_359, b_1_360, b_1_361, b_1_362, b_1_363, b_1_364, b_1_365, b_1_366, b_1_367, b_1_368, b_1_369, b_1_370, b_1_371, b_1_372, b_1_373, b_1_374, b_1_375, b_1_376, b_1_377, b_1_378, b_1_379, b_1_380, b_1_381, b_1_382, b_1_66])) ++ ([b_1_385, b_1_386, b_1_387, b_1_388, b_1_389, b_1_390, b_1_391, b_1_392, b_1_393, b_1_394, b_1_395, b_1_396, b_1_397, b_1_398, b_1_399, b_1_400, b_1_401, b_1_402, b_1_403, b_1_404, b_1_405, b_1_406, b_1_407, b_1_408, b_1_409, b_1_410, b_1_411, b_1_412, b_1_413, b_1_414, b_1_415, b_1_416] ++ ([b_1_417, b_1_418, b_1_419, b_1_420, b_1_421, b_1_422, b_1_423, b_1_424, b_1_425, b_1_426, b_1_427, b_1_428, b_1_429, b_1_430, b_1_431, b_1_432, b_1_433, b_1_434, b_1_435, b_1_436, b_1_437, b_1_438, b_1_439, b_1_440, b_1_441, b_1_442, HBlock.mk 356 [] [HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 174]))] (HTerm.base (Term.jump 19)), b_1_69, b_1_383, b_1_70, b_1_71, b_1_72] ++ [b_1_384, b_1_73, b_1_443, b_1_75, b_1_76, b_1_77, b_1_78]))))

noncomputable def mfn_149 : HFunc :=
  HFunc.mk "decode_from_prechecked_head__gc273" [(0, Ty.struct "layout_1"), (1, Ty.int 256), (2, Ty.int 256)] [] [b_1_27, b_1_54, b_1_55, b_1_145, b_1_89]

noncomputable def mfn_150 : HFunc :=
  HFunc.mk "decode_runtime_args" [(0, Ty.objRef (Ty.struct "layout_3"))] [] ([b_1_27, b_1_54, b_1_55, b_1_81, b_1_82, HBlock.mk 6 [] [HStmt.mk [(6, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)])] (HTerm.base (Term.jump 7)), HBlock.mk 7 [] [] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [] (HTerm.base (Term.jump 9)), b_1_90, b_1_85, b_1_144, HBlock.mk 12 [] [HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.extractConst (Operand.var 6) 0), HStmt.mk [(9, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 8) (Operand.var 7)))] (HTerm.base (Term.br (Operand.var 9) 13 14)), HBlock.mk 13 [] [] (HTerm.base (Term.jump 15)), HBlock.mk 14 [] [HStmt.mk [(10, Ty.int 256)] (HInst.extractConst (Operand.var 6) 0), HStmt.mk [(11, Ty.int 256), (12, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 7) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 12) 16 17)), HBlock.mk 15 [Phi.mk 17 (Ty.int 64) [(Operand.imm 64 0, 13), (Operand.var 15, 17)]] [] (HTerm.base (Term.jump 18)), HBlock.mk 16 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17)), HBlock.mk 17 [] [HStmt.mk [(15, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 11]))] (HTerm.base (Term.jump 15)), HBlock.mk 18 [] [HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 17) (Ty.int 256)))] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [] (HTerm.base (Term.jump 20)), b_1_33, HBlock.mk 21 [] [HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.imm 256 0) (Operand.imm 256 0))), HStmt.mk [(20, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 19)))] (HTerm.base (Term.br (Operand.var 20) 22 29)), HBlock.mk 22 [] [HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 18) (Operand.imm 256 4)))] (HTerm.base (Term.jump 23)), b_1_34, b_1_35, b_1_36, b_1_37, b_1_93, HBlock.mk 28 [] [HStmt.mk [(22, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.slt (Operand.var 21) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 22) 31 32)), b_1_39, HBlock.mk 30 [] [] (HTerm.base (Term.jump 19)), HBlock.mk 31 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_1_41] ++ [HBlock.mk 33 [] [] (HTerm.base (Term.jump 30)), HBlock.mk 19 [] [] (HTerm.base (Term.jump 35)), b_1_43, b_1_153, b_1_44, b_1_154, HBlock.mk 39 [] [] (HTerm.base (Term.jump 34)), HBlock.mk 34 [] [] (HTerm.base (Term.ret []))])

noncomputable def mfn_152 : HFunc :=
  HFunc.mk "len__g8f43" [(0, Ty.struct "layout_1")] [Ty.int 256] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(6, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 6) (Operand.var 4)))] (HTerm.base (Term.br (Operand.var 7) 5 6)), HBlock.mk 5 [] [] (HTerm.base (Term.jump 7)), HBlock.mk 6 [] [HStmt.mk [(8, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(9, Ty.int 256), (10, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 4) (Operand.var 8)))] (HTerm.base (Term.br (Operand.var 10) 8 9)), HBlock.mk 7 [Phi.mk 15 (Ty.int 64) [(Operand.imm 64 0, 5), (Operand.var 13, 9)]] [] (HTerm.base (Term.jump 2)), HBlock.mk 8 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17)), HBlock.mk 9 [] [HStmt.mk [(13, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 9]))] (HTerm.base (Term.jump 7)), HBlock.mk 2 [] [HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 15) (Ty.int 256)))] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_153 : HFunc :=
  HFunc.mk "return_value" [(0, Ty.int 256)] [] ((([b_1_62, b_1_63, b_1_64, b_1_211, b_1_34, b_1_212, b_1_36, b_1_37, b_1_93, b_1_38, b_1_39, b_1_152, b_1_40, b_1_41, b_1_94, b_1_42, b_1_213, b_1_214, b_1_44, b_1_154, b_1_95, b_1_45, b_1_46, b_1_215, b_1_48, b_1_216, b_1_217, b_1_50, b_1_218, b_1_96, b_1_52, b_1_155] ++ ([b_1_53, b_1_219, b_1_156, b_1_220, b_1_98, b_1_99, b_1_221, b_1_101, b_1_222, b_1_102, b_1_103, b_1_157, b_1_104, b_1_223, b_1_224, b_1_225, b_1_226, b_1_107, b_1_227, b_1_158, b_1_159, b_1_228, b_1_108, b_1_109, b_1_110, b_1_229, b_1_160, b_1_112, b_1_161, b_1_230, b_1_113, b_1_231] ++ [b_1_232, b_1_115, b_1_233, b_1_116, b_1_162, b_1_117, b_1_234, b_1_118, b_1_235, b_1_163, b_1_164, b_1_236, b_1_120, b_1_165, b_1_237, b_1_122, b_1_238, b_1_239, b_1_166, b_1_240, b_1_125, b_1_126, b_1_127, b_1_241, b_1_242, b_1_243, b_1_167, b_1_128, b_1_244, b_1_130, b_1_131, b_1_132])) ++ ([b_1_245, b_1_133, b_1_246, b_1_168, b_1_135, b_1_247, b_1_248, b_1_136, b_1_137, b_1_138, b_1_249, b_1_169, b_1_170, b_1_171, b_1_139, b_1_250, b_1_140, b_1_141, b_1_172, b_1_142, b_1_251, b_1_252, b_1_253, b_1_254, b_1_173, b_1_174, b_1_175, b_1_176, b_1_255, b_1_256, b_1_177, b_1_178] ++ ([b_1_257, b_1_179, b_1_258, b_1_259, b_1_180, b_1_260, b_1_181, b_1_261, b_1_262, b_1_263, b_1_264, b_1_265, b_1_266, b_1_182, b_1_183, b_1_267, b_1_184, b_1_185, b_1_186, b_1_268, b_1_269, b_1_187, b_1_270, b_1_271, b_1_272, b_1_273, b_1_188, b_1_189, b_1_190, b_1_274, b_1_275, b_1_276] ++ [b_1_277, b_1_191, b_1_192, b_1_193, b_1_278, b_1_279, b_1_194, b_1_280, b_1_195, b_1_281, b_1_282, b_1_196, b_1_197, b_1_283, b_1_284, b_1_285, b_1_286, b_1_198, b_1_199, b_1_200, b_1_287, b_1_288, b_1_289, b_1_290, b_1_201, b_1_202, b_1_291, b_1_203, b_1_292, b_1_293, b_1_204, b_1_294]))) ++ (([b_1_205, b_1_295, b_1_296, b_1_297, b_1_298, b_1_299, b_1_300, b_1_206, b_1_207, b_1_301, b_1_208, b_1_209, b_1_210, b_1_302, b_1_303, b_1_304, b_1_305, b_1_306, b_1_307, b_1_308, b_1_309, b_1_310, b_1_311, b_1_312, b_1_313, b_1_314, b_1_315, b_1_316, b_1_317, b_1_318, b_1_319, b_1_320] ++ ([b_1_321, b_1_322, b_1_323, b_1_324, b_1_325, b_1_326, b_1_327, b_1_328, b_1_329, b_1_330, b_1_65, b_1_331, b_1_332, b_1_333, b_1_334, b_1_335, b_1_336, b_1_337, b_1_338, b_1_339, b_1_340, b_1_341, b_1_342, b_1_343, b_1_344, b_1_345, b_1_346, b_1_347, b_1_348, b_1_349, b_1_350, b_1_351] ++ [b_1_352, b_1_353, b_1_354, b_1_355, b_1_356, b_1_357, b_1_358, b_1_359, b_1_360, b_1_361, b_1_362, b_1_363, b_1_364, b_1_365, b_1_366, b_1_367, b_1_368, b_1_369, b_1_370, b_1_371, b_1_372, b_1_373, b_1_374, b_1_375, b_1_376, b_1_377, b_1_378, b_1_379, b_1_380, b_1_381, b_1_382, b_1_66])) ++ (([b_1_385, b_1_386, b_1_387, b_1_388, b_1_389, b_1_390, b_1_391, b_1_392, b_1_393, b_1_394, b_1_395, b_1_396, b_1_397, b_1_398, b_1_399, b_1_400, b_1_401, b_1_402, b_1_403, b_1_404, b_1_405, b_1_406, b_1_407, b_1_408, b_1_409, b_1_410, b_1_411, b_1_412, b_1_413, b_1_414, b_1_415, b_1_416] ++ [b_1_417, b_1_418, b_1_419, b_1_420, b_1_421, b_1_422, b_1_423, b_1_424, b_1_425, b_1_426, b_1_427, b_1_428, b_1_429, b_1_430, b_1_431, b_1_432, b_1_433, b_1_434, b_1_435, b_1_436, b_1_437, b_1_438, b_1_439, b_1_440, b_1_441, b_1_442, HBlock.mk 356 [] [] (HTerm.base (Term.jump 360)), HBlock.mk 360 [] [] (HTerm.base (Term.jump 361)), HBlock.mk 361 [] [] (HTerm.base (Term.jump 362)), HBlock.mk 362 [] [] (HTerm.base (Term.jump 363)), HBlock.mk 363 [] [] (HTerm.base (Term.jump 364)), HBlock.mk 364 [] [] (HTerm.base (Term.jump 365))]) ++ ([HBlock.mk 365 [] [HStmt.mk [(175, Ty.int 256)] (HInst.extractConst (Operand.var 174) 1), HStmt.mk [(176, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 175)))] (HTerm.base (Term.br (Operand.var 176) 366 377)), HBlock.mk 366 [] [] (HTerm.base (Term.jump 367)), HBlock.mk 367 [] [] (HTerm.base (Term.jump 368)), HBlock.mk 368 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), HBlock.mk 369 [] [] (HTerm.base (Term.jump 370)), HBlock.mk 370 [] [HStmt.mk [(180, Ty.int 256)] (HInst.extractConst (Operand.var 174) 0)] (HTerm.base (Term.jump 371)), HBlock.mk 371 [] [] (HTerm.base (Term.jump 372)), HBlock.mk 372 [] [] (HTerm.base (Term.jump 373)), HBlock.mk 373 [] [] (HTerm.base (Term.jump 374)), HBlock.mk 374 [] [] (HTerm.base (Term.jump 375)), HBlock.mk 375 [] [HStmt.mk [(181, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 180) (Operand.imm 256 0)))] (HTerm.base (Term.jump 376)), HBlock.mk 376 [] [HStmt.mk [(182, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 181), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 378)), HBlock.mk 377 [] [HStmt.mk [(177, Ty.int 256)] (HInst.extractConst (Operand.var 174) 1), HStmt.mk [(178, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 177) (Operand.imm 256 0))), HStmt.mk [(179, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 178)))] (HTerm.base (Term.br (Operand.var 179) 366 369)), HBlock.mk 378 [] [HStmt.mk [(183, Ty.int 256)] (HInst.extractConst (Operand.var 182) 0)] (HTerm.base (Term.jump 379)), HBlock.mk 379 [] [] (HTerm.base (Term.jump 380)), HBlock.mk 380 [] [] (HTerm.base (Term.jump 381)), HBlock.mk 381 [] [] (HTerm.base (Term.jump 382)), HBlock.mk 382 [] [] (HTerm.base (Term.jump 383)), HBlock.mk 383 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 183) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 384)), HBlock.mk 384 [] [] (HTerm.base (Term.jump 385)), HBlock.mk 385 [] [] (HTerm.base (Term.jump 359)), HBlock.mk 359 [] [] (HTerm.base (Term.jump 19)), HBlock.mk 10 [] [] (HTerm.base (Term.jump 387)), HBlock.mk 387 [] [] (HTerm.base (Term.jump 388)), HBlock.mk 388 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 1]))] (HTerm.base Term.unreachable), b_1_383, b_1_70, b_1_71, b_1_72, b_1_384, b_1_73, b_1_443] ++ [b_1_75, b_1_76, b_1_77, b_1_78]))))

noncomputable def mfn_158 : HFunc :=
  HFunc.mk "decode_from_bounded__g3cc8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_1"] ([b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [HStmt.mk [(9, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 9) 5 10)), b_1_82, b_1_57, b_1_0, b_1_84, HBlock.mk 9 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.imm 256 32)))] (HTerm.base (Term.jump 2)), HBlock.mk 10 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 2) (Operand.var 1))), HStmt.mk [(11, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 11) 5 8)), HBlock.mk 2 [] [] (HTerm.base (Term.jump 12)), b_1_86, b_1_28, b_1_29, HBlock.mk 15 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 16 28)), b_1_91, b_1_31, HBlock.mk 18 [] [HStmt.mk [(15, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(16, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 15)), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 16) (Operand.var 1))), HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 17]))] (HTerm.base (Term.jump 19)), b_1_92, b_1_33, HBlock.mk 21 [] [HStmt.mk [(20, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.var 1))), HStmt.mk [(21, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 18) (Operand.var 20)))] (HTerm.base (Term.br (Operand.var 21) 22 25)), b_1_88, b_1_34, HBlock.mk 24 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_1_36, HBlock.mk 26 [] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.var 18)))] (HTerm.base (Term.jump 27)), HBlock.mk 27 [] [HStmt.mk [(23, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 0, Operand.var 22, Operand.var 2]))] (HTerm.base (Term.jump 36)), b_1_38, b_1_39, b_1_152, b_1_40, b_1_41] ++ [HBlock.mk 33 [] [HStmt.mk [(24, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(25, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 24)), HStmt.mk [(26, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 25) (Operand.var 1))), HStmt.mk [(27, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 26]))] (HTerm.base (Term.jump 34)), b_1_42, b_1_43, HBlock.mk 36 [Phi.mk 28 (Ty.int 256) [(Operand.var 23, 27), (Operand.var 27, 35)]] [HStmt.mk [(29, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 28)])] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [] (HTerm.base (Term.ret [Operand.var 29]))])

noncomputable def mfn_159 : HFunc :=
  HFunc.mk "decode_from_prechecked_head__g3cc8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.struct "layout_1"] [b_1_27, b_1_54, b_1_55, HBlock.mk 4 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 5 17)), b_1_82, b_1_57, HBlock.mk 7 [] [HStmt.mk [(10, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(11, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 10)), HStmt.mk [(12, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 11) (Operand.var 1))), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 12]))] (HTerm.base (Term.jump 8)), b_1_84, b_1_90, HBlock.mk 10 [] [HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.var 1))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 13) (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 16) 11 14)), b_1_144, b_1_86, HBlock.mk 13 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_1_29, HBlock.mk 15 [] [HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.var 13)))] (HTerm.base (Term.jump 16)), HBlock.mk 16 [] [HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 0, Operand.var 17, Operand.var 2]))] (HTerm.base (Term.jump 2)), b_1_31, b_1_32, b_1_92, b_1_33, b_1_87, HBlock.mk 22 [] [HStmt.mk [(19, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(20, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 19)), HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 20) (Operand.var 1))), HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 21]))] (HTerm.base (Term.jump 23)), b_1_34, HBlock.mk 24 [] [] (HTerm.base (Term.jump 2)), HBlock.mk 2 [Phi.mk 23 (Ty.int 256) [(Operand.var 18, 16), (Operand.var 22, 24)]] [HStmt.mk [(7, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 23)])] (HTerm.base (Term.ret [Operand.var 7]))]

end Fe.Link2.O1v.FeCodeScalar
