import Fe.Sonatina.H.Syntax

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H

private noncomputable def b_0_0 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 1) (Operand.imm 256 4)))] (HTerm.base (Term.br (Operand.var 2) 3 2))

private noncomputable def b_0_1 : HBlock :=
  HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))), HStmt.mk [(7, Ty.int 32)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 6) (Ty.int 32)))] (HTerm.base (Term.brTable (Operand.var 7) (some 3) [(Operand.imm 32 1833756220, 6)]))

private noncomputable def b_0_2 : HBlock :=
  HBlock.mk 3 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_3 : HBlock :=
  HBlock.mk 6 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(12, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 12) 8 7))

private noncomputable def b_0_4 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_5 : HBlock :=
  HBlock.mk 8 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(14, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 13) (Ty.int 64))), HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 17])), HStmt.mk [(19, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(20, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(21, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(22, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.returnWord (Operand.var 18))

private noncomputable def b_0_6 : HBlock :=
  HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))), HStmt.mk [(7, Ty.int 32)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 6) (Ty.int 32)))] (HTerm.base (Term.brTable (Operand.var 7) (some 3) [(Operand.imm 32 1833756220, 4)]))

private noncomputable def b_0_7 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.jump 6))

private noncomputable def b_0_8 : HBlock :=
  HBlock.mk 4 [] [HStmt.mk [] (HInst.base (Inst.call "contract_recv_abi_FeCodeScalar_1833756220" []))] (HTerm.base Term.unreachable)

private noncomputable def b_0_9 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(176, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 1)))] (HTerm.base (Term.br (Operand.var 176) 3 2))

private noncomputable def b_0_10 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_11 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(9, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 9) 7 10))

private noncomputable def b_0_12 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 2) (Operand.var 1))), HStmt.mk [(11, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 11) 7 9))

private noncomputable def b_0_13 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 7) 7 9))

private noncomputable def b_0_14 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_15 : HBlock :=
  HBlock.mk 21 [] [HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 178])), HStmt.mk [(181, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 19) (Ty.int 256))), HStmt.mk [(182, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0)))] (HTerm.base (Term.jump 4))

private noncomputable def b_0_16 : HBlock :=
  HBlock.mk 282 [] [] (HTerm.returnWord (Operand.var 28))

private noncomputable def b_0_17 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 10) (Ty.int 64)))] (HTerm.base (Term.jump 4))

private noncomputable def b_0_18 : HBlock :=
  HBlock.mk 11 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_0_19 : HBlock :=
  HBlock.mk 18 [] [HStmt.mk [(178, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 11) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.imm 1 0) 20 21))

private noncomputable def b_0_20 : HBlock :=
  HBlock.mk 20 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_0_21 : HBlock :=
  HBlock.mk 4 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.base (Term.br (Operand.imm 1 1) 51 54))

private noncomputable def b_0_22 : HBlock :=
  HBlock.mk 51 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 282 283))

private noncomputable def b_0_23 : HBlock :=
  HBlock.mk 87 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_24 : HBlock :=
  HBlock.mk 89 [] [HStmt.mk [(103, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 95) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 103) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278))

private noncomputable def b_0_25 : HBlock :=
  HBlock.mk 110 [] [HStmt.mk [(106, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 28])), HStmt.mk [(107, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 106) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 107) 113 119))

private noncomputable def b_0_26 : HBlock :=
  HBlock.mk 113 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_27 : HBlock :=
  HBlock.mk 119 [] [HStmt.mk [(108, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 106])), HStmt.mk [(109, Ty.int 256)] (HInst.extractConst (Operand.var 108) 0), HStmt.mk [(112, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 106)))] (HTerm.base (Term.br (Operand.var 112) 130 132))

private noncomputable def b_0_28 : HBlock :=
  HBlock.mk 130 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_29 : HBlock :=
  HBlock.mk 158 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_30 : HBlock :=
  HBlock.mk 167 [] [HStmt.mk [(124, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 0))), HStmt.mk [(125, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 124)))] (HTerm.base (Term.br (Operand.var 125) 158 160))

private noncomputable def b_0_31 : HBlock :=
  HBlock.mk 180 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_32 : HBlock :=
  HBlock.mk 222 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_33 : HBlock :=
  HBlock.mk 224 [] [] (HTerm.base (Term.jump 278))

private noncomputable def b_0_34 : HBlock :=
  HBlock.mk 238 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_35 : HBlock :=
  HBlock.mk 278 [Phi.mk 172 (Ty.struct "layout_5") [(Operand.var 94, 89), (Operand.var 108, 224), (Operand.var 108, 259)]] [HStmt.mk [(173, Ty.int 256)] (HInst.extractConst (Operand.var 172) 0), HStmt.mk [(174, Ty.int 256)] (HInst.extractConst (Operand.var 172) 1), HStmt.mk [(175, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 173), AggArg.op (Operand.var 174)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 29) (Operand.var 175)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 29]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_36 : HBlock :=
  HBlock.mk 314 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_37 : HBlock :=
  HBlock.mk 316 [] [HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 40) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 53) (Operand.var 28) (Ty.int 256))), HStmt.mk [(57, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 40), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 30) (Operand.var 57)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 30]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_38 : HBlock :=
  HBlock.mk 367 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_39 : HBlock :=
  HBlock.mk 369 [] [HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 61) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 72) (Operand.var 28) (Ty.int 256))), HStmt.mk [(76, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 61), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 31) (Operand.var 76)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 31]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_40 : HBlock :=
  HBlock.mk 404 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_41 : HBlock :=
  HBlock.mk 406 [] [HStmt.mk [(86, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 78) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 86) (Operand.var 28) (Ty.int 256))), HStmt.mk [(89, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(90, Ty.int 256)] (HInst.extractConst (Operand.var 77) 1), HStmt.mk [(91, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 89), AggArg.op (Operand.var 90)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 32) (Operand.var 91)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 32]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_42 : HBlock :=
  HBlock.mk 4 [Phi.mk 12 (Ty.int 64) [(Operand.var 21, 13), (Operand.var 22, 3)]] [] (HTerm.base (Term.ret [Operand.var 12]))

private noncomputable def b_0_43 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 13) 19 18))

private noncomputable def b_0_44 : HBlock :=
  HBlock.mk 19 [Phi.mk 21 (Ty.int 64) [(Operand.imm 64 0, 3), (Operand.var 19, 21)]] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 21) (Ty.int 256))), HStmt.mk [(177, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 177) 4 26))

private noncomputable def b_0_45 : HBlock :=
  HBlock.mk 26 [] [HStmt.mk [(26, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.imm 256 4))), HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.slt (Operand.var 26) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 27) 35 4))

private noncomputable def b_0_46 : HBlock :=
  HBlock.mk 35 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_47 : HBlock :=
  HBlock.mk 54 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 65 110))

private noncomputable def b_0_48 : HBlock :=
  HBlock.mk 65 [] [HStmt.mk [(93, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 93) 66 72))

private noncomputable def b_0_49 : HBlock :=
  HBlock.mk 66 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_50 : HBlock :=
  HBlock.mk 72 [] [HStmt.mk [(94, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 94) 0), HStmt.mk [(98, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 98) 87 96))

private noncomputable def b_0_51 : HBlock :=
  HBlock.mk 96 [] [HStmt.mk [(100, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(101, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 100)))] (HTerm.base (Term.br (Operand.var 101) 87 89))

private noncomputable def b_0_52 : HBlock :=
  HBlock.mk 132 [] [HStmt.mk [(114, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 32))), HStmt.mk [(116, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.imm 1 0) 147 235))

private noncomputable def b_0_53 : HBlock :=
  HBlock.mk 147 [] [HStmt.mk [(120, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.var 116))), HStmt.mk [(122, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 106)))] (HTerm.base (Term.br (Operand.var 122) 158 167))

private noncomputable def b_0_54 : HBlock :=
  HBlock.mk 160 [] [HStmt.mk [(127, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 127) (Operand.var 120) (Ty.int 256))), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 131) 180 189))

private noncomputable def b_0_55 : HBlock :=
  HBlock.mk 182 [] [HStmt.mk [(136, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 114) (Operand.imm 256 0))), HStmt.mk [(139, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 139) 199 208))

private noncomputable def b_0_56 : HBlock :=
  HBlock.mk 189 [] [HStmt.mk [(133, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 116) (Operand.imm 256 0))), HStmt.mk [(134, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 133)))] (HTerm.base (Term.br (Operand.var 134) 180 182))

private noncomputable def b_0_57 : HBlock :=
  HBlock.mk 199 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_58 : HBlock :=
  HBlock.mk 201 [] [HStmt.mk [(144, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 136) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 144) (Operand.var 28) (Ty.int 256))), HStmt.mk [(148, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 148) 222 224))

private noncomputable def b_0_59 : HBlock :=
  HBlock.mk 208 [] [HStmt.mk [(141, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(142, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 141)))] (HTerm.base (Term.br (Operand.var 142) 199 201))

private noncomputable def b_0_60 : HBlock :=
  HBlock.mk 235 [] [HStmt.mk [(155, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 106)))] (HTerm.base (Term.br (Operand.var 155) 238 247))

private noncomputable def b_0_61 : HBlock :=
  HBlock.mk 240 [] [HStmt.mk [(160, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [(163, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 163) 257 266))

private noncomputable def b_0_62 : HBlock :=
  HBlock.mk 247 [] [HStmt.mk [(157, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 0))), HStmt.mk [(158, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 157)))] (HTerm.base (Term.br (Operand.var 158) 238 240))

private noncomputable def b_0_63 : HBlock :=
  HBlock.mk 257 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))

private noncomputable def b_0_64 : HBlock :=
  HBlock.mk 259 [] [HStmt.mk [(168, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 160) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 168) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278))

private noncomputable def b_0_65 : HBlock :=
  HBlock.mk 266 [] [HStmt.mk [(165, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(166, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 165)))] (HTerm.base (Term.br (Operand.var 166) 257 259))

private noncomputable def b_0_66 : HBlock :=
  HBlock.mk 283 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 290 336))

private noncomputable def b_0_67 : HBlock :=
  HBlock.mk 290 [] [HStmt.mk [(37, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 37) 291 293))

private noncomputable def b_0_68 : HBlock :=
  HBlock.mk 291 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_69 : HBlock :=
  HBlock.mk 293 [] [HStmt.mk [(39, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 39) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 40) (Operand.imm 256 32))), HStmt.mk [(47, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 47) 314 323))

private noncomputable def b_0_70 : HBlock :=
  HBlock.mk 323 [] [HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(50, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 49)))] (HTerm.base (Term.br (Operand.var 50) 314 316))

private noncomputable def b_0_71 : HBlock :=
  HBlock.mk 336 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 343 389))

private noncomputable def b_0_72 : HBlock :=
  HBlock.mk 343 [] [HStmt.mk [(59, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 59) 344 346))

private noncomputable def b_0_73 : HBlock :=
  HBlock.mk 344 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_74 : HBlock :=
  HBlock.mk 346 [] [HStmt.mk [(60, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 60) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 61) (Operand.imm 256 64))), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 67) 367 376))

private noncomputable def b_0_75 : HBlock :=
  HBlock.mk 376 [] [HStmt.mk [(69, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(70, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 69)))] (HTerm.base (Term.br (Operand.var 70) 367 369))

private noncomputable def b_0_76 : HBlock :=
  HBlock.mk 389 [] [HStmt.mk [(77, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(81, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 81) 404 413))

private noncomputable def b_0_77 : HBlock :=
  HBlock.mk 413 [] [HStmt.mk [(83, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(84, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 83)))] (HTerm.base (Term.br (Operand.var 84) 404 406))

private noncomputable def b_0_78 : HBlock :=
  HBlock.mk 0 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 10 3))

private noncomputable def b_0_79 : HBlock :=
  HBlock.mk 11 [] [HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.bin BinOp.xor (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 18446744073709551615))), HStmt.mk [(19, Ty.int 256)] (HInst.base (Inst.bin BinOp.or (Operand.var 13) (Operand.var 18)))] (HTerm.base (Term.jump 13))

private noncomputable def b_0_80 : HBlock :=
  HBlock.mk 13 [Phi.mk 20 (Ty.int 256) [(Operand.var 19, 11), (Operand.var 13, 10)]] [HStmt.mk [(21, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 20) (Ty.int 64)))] (HTerm.base (Term.jump 4))

private noncomputable def b_0_81 : HBlock :=
  HBlock.mk 21 [] [HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 15]))] (HTerm.base (Term.jump 19))

private noncomputable def b_0_82 : HBlock :=
  HBlock.mk 18 [] [HStmt.mk [(15, Ty.int 256), (16, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 11) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 16) 20 21))

private noncomputable def b_0_83 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(4, Ty.objRef (Ty.struct "layout_3"))] (HInst.objAlloc (Ty.struct "layout_3")), HStmt.mk [(10, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)]), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 13) 19 18))

private noncomputable def b_0_84 : HBlock :=
  HBlock.mk 72 [] [HStmt.mk [(94, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 94) 0), HStmt.mk [(96, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 95), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(98, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 98) 87 96))

private noncomputable def b_0_85 : HBlock :=
  HBlock.mk 89 [] [HStmt.mk [(103, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 95) (Operand.imm 256 0))), HStmt.mk [(104, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 103), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 103) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278))

private noncomputable def b_0_86 : HBlock :=
  HBlock.mk 119 [] [HStmt.mk [(108, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 106])), HStmt.mk [(109, Ty.int 256)] (HInst.extractConst (Operand.var 108) 0), HStmt.mk [(110, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 109), AggArg.op (Operand.var 106)]), HStmt.mk [(112, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 106)))] (HTerm.base (Term.br (Operand.var 112) 130 132))

private noncomputable def b_0_87 : HBlock :=
  HBlock.mk 132 [] [HStmt.mk [(114, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 32))), HStmt.mk [(116, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 32))), HStmt.mk [(117, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 114), AggArg.op (Operand.var 116)])] (HTerm.base (Term.br (Operand.imm 1 0) 147 235))

private noncomputable def b_0_88 : HBlock :=
  HBlock.mk 160 [] [HStmt.mk [(127, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [(128, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 127), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 127) (Operand.var 120) (Ty.int 256))), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 131) 180 189))

private noncomputable def b_0_89 : HBlock :=
  HBlock.mk 182 [] [HStmt.mk [(136, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 114) (Operand.imm 256 0))), HStmt.mk [(137, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 136), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(139, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 139) 199 208))

private noncomputable def b_0_90 : HBlock :=
  HBlock.mk 201 [] [HStmt.mk [(144, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 136) (Operand.imm 256 0))), HStmt.mk [(145, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 144), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 144) (Operand.var 28) (Ty.int 256))), HStmt.mk [(148, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 148) 222 224))

private noncomputable def b_0_91 : HBlock :=
  HBlock.mk 224 [] [HStmt.mk [(150, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 114) (Operand.imm 256 32))), HStmt.mk [(152, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 116) (Operand.imm 256 32))), HStmt.mk [(153, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 150), AggArg.op (Operand.var 152)])] (HTerm.base (Term.jump 278))

private noncomputable def b_0_92 : HBlock :=
  HBlock.mk 240 [] [HStmt.mk [(160, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [(161, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 160), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(163, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 163) 257 266))

private noncomputable def b_0_93 : HBlock :=
  HBlock.mk 259 [] [HStmt.mk [(168, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 160) (Operand.imm 256 0))), HStmt.mk [(169, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 168), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 168) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278))

private noncomputable def b_0_94 : HBlock :=
  HBlock.mk 293 [] [HStmt.mk [(39, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 39) (Ty.int 256))), HStmt.mk [(41, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 40)]), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 40) (Operand.imm 256 32))), HStmt.mk [(44, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 40), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(47, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 47) 314 323))

private noncomputable def b_0_95 : HBlock :=
  HBlock.mk 316 [] [HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 40) (Operand.imm 256 0))), HStmt.mk [(54, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 53), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 53) (Operand.var 28) (Ty.int 256))), HStmt.mk [(57, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 40), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 30) (Operand.var 57)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 30]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_96 : HBlock :=
  HBlock.mk 346 [] [HStmt.mk [(60, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 60) (Ty.int 256))), HStmt.mk [(62, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 61)]), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 61) (Operand.imm 256 64))), HStmt.mk [(65, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 61), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 67) 367 376))

private noncomputable def b_0_97 : HBlock :=
  HBlock.mk 369 [] [HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 61) (Operand.imm 256 0))), HStmt.mk [(73, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 72), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 72) (Operand.var 28) (Ty.int 256))), HStmt.mk [(76, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 61), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 31) (Operand.var 76)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 31]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_98 : HBlock :=
  HBlock.mk 389 [] [HStmt.mk [(77, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(79, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 78), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(81, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 81) 404 413))

private noncomputable def b_0_99 : HBlock :=
  HBlock.mk 406 [] [HStmt.mk [(86, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 78) (Operand.imm 256 0))), HStmt.mk [(87, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 86), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 86) (Operand.var 28) (Ty.int 256))), HStmt.mk [(89, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(90, Ty.int 256)] (HInst.extractConst (Operand.var 77) 1), HStmt.mk [(91, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 89), AggArg.op (Operand.var 90)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 32) (Operand.var 91)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 32]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_100 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 1) (Operand.imm 256 0))), HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 3) 2 3))

private noncomputable def b_0_101 : HBlock :=
  HBlock.mk 19 [Phi.mk 21 (Ty.int 64) [(Operand.imm 64 0, 3), (Operand.var 19, 21)]] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 21) (Ty.int 256))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.imm 256 0) (Operand.imm 256 0))), HStmt.mk [(24, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 23)))] (HTerm.base (Term.br (Operand.var 24) 26 4))

private noncomputable def b_0_102 : HBlock :=
  HBlock.mk 18 [] [HStmt.mk [(14, Ty.int 256)] (HInst.extractConst (Operand.var 10) 0), HStmt.mk [(15, Ty.int 256), (16, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 11) (Operand.var 14)))] (HTerm.base (Term.br (Operand.var 16) 20 21))

private noncomputable def b_0_103 : HBlock :=
  HBlock.mk 0 [] [] (HTerm.base (Term.jump 1))

private noncomputable def b_0_104 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.jump 3))

private noncomputable def b_0_105 : HBlock :=
  HBlock.mk 3 [] [] (HTerm.base (Term.jump 4))

private noncomputable def b_0_106 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.jump 5))

private noncomputable def b_0_107 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.base (Term.jump 6))

private noncomputable def b_0_108 : HBlock :=
  HBlock.mk 6 [] [] (HTerm.base (Term.jump 7))

private noncomputable def b_0_109 : HBlock :=
  HBlock.mk 9 [] [] (HTerm.base (Term.jump 10))

private noncomputable def b_0_110 : HBlock :=
  HBlock.mk 10 [] [] (HTerm.base (Term.jump 2))

private noncomputable def b_0_111 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 1) (Operand.imm 256 0))), HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 3) 2 3))

private noncomputable def b_0_112 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(4, Ty.objRef (Ty.struct "layout_3"))] (HInst.objAlloc (Ty.struct "layout_3"))] (HTerm.base (Term.jump 5))

private noncomputable def b_0_113 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.jump 8))

private noncomputable def b_0_114 : HBlock :=
  HBlock.mk 8 [] [] (HTerm.base (Term.jump 9))

private noncomputable def b_0_115 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [(10, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)])] (HTerm.base (Term.jump 11))

private noncomputable def b_0_116 : HBlock :=
  HBlock.mk 11 [] [] (HTerm.base (Term.jump 12))

private noncomputable def b_0_117 : HBlock :=
  HBlock.mk 12 [] [] (HTerm.base (Term.jump 13))

private noncomputable def b_0_118 : HBlock :=
  HBlock.mk 13 [] [] (HTerm.base (Term.jump 14))

private noncomputable def b_0_119 : HBlock :=
  HBlock.mk 14 [] [] (HTerm.base (Term.jump 15))

private noncomputable def b_0_120 : HBlock :=
  HBlock.mk 15 [] [] (HTerm.base (Term.jump 16))

private noncomputable def b_0_121 : HBlock :=
  HBlock.mk 16 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(12, Ty.int 256)] (HInst.extractConst (Operand.var 10) 0), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 12) (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 13) 17 18))

private noncomputable def b_0_122 : HBlock :=
  HBlock.mk 17 [] [] (HTerm.base (Term.jump 19))

private noncomputable def b_0_123 : HBlock :=
  HBlock.mk 19 [Phi.mk 21 (Ty.int 64) [(Operand.imm 64 0, 17), (Operand.var 19, 21)]] [] (HTerm.base (Term.jump 22))

private noncomputable def b_0_124 : HBlock :=
  HBlock.mk 22 [] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 21) (Ty.int 256)))] (HTerm.base (Term.jump 23))

private noncomputable def b_0_125 : HBlock :=
  HBlock.mk 23 [] [] (HTerm.base (Term.jump 24))

private noncomputable def b_0_126 : HBlock :=
  HBlock.mk 24 [] [] (HTerm.base (Term.jump 25))

private noncomputable def b_0_127 : HBlock :=
  HBlock.mk 25 [] [HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.imm 256 0) (Operand.imm 256 0))), HStmt.mk [(24, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 23)))] (HTerm.base (Term.br (Operand.var 24) 26 33))

private noncomputable def b_0_128 : HBlock :=
  HBlock.mk 26 [] [HStmt.mk [(26, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 22) (Operand.imm 256 4)))] (HTerm.base (Term.jump 27))

private noncomputable def b_0_129 : HBlock :=
  HBlock.mk 27 [] [] (HTerm.base (Term.jump 28))

private noncomputable def b_0_130 : HBlock :=
  HBlock.mk 28 [] [] (HTerm.base (Term.jump 29))

private noncomputable def b_0_131 : HBlock :=
  HBlock.mk 29 [] [] (HTerm.base (Term.jump 30))

private noncomputable def b_0_132 : HBlock :=
  HBlock.mk 30 [] [] (HTerm.base (Term.jump 31))

private noncomputable def b_0_133 : HBlock :=
  HBlock.mk 31 [] [] (HTerm.base (Term.jump 32))

private noncomputable def b_0_134 : HBlock :=
  HBlock.mk 32 [] [HStmt.mk [(27, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.slt (Operand.var 26) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 27) 35 36))

private noncomputable def b_0_135 : HBlock :=
  HBlock.mk 33 [] [] (HTerm.base (Term.jump 34))

private noncomputable def b_0_136 : HBlock :=
  HBlock.mk 34 [] [] (HTerm.base (Term.jump 38))

private noncomputable def b_0_137 : HBlock :=
  HBlock.mk 36 [] [] (HTerm.base (Term.jump 37))

private noncomputable def b_0_138 : HBlock :=
  HBlock.mk 37 [] [] (HTerm.base (Term.jump 34))

private noncomputable def b_0_139 : HBlock :=
  HBlock.mk 38 [] [] (HTerm.base (Term.jump 39))

private noncomputable def b_0_140 : HBlock :=
  HBlock.mk 39 [] [] (HTerm.base (Term.jump 40))

private noncomputable def b_0_141 : HBlock :=
  HBlock.mk 40 [] [] (HTerm.base (Term.jump 41))

private noncomputable def b_0_142 : HBlock :=
  HBlock.mk 41 [] [] (HTerm.base (Term.jump 42))

private noncomputable def b_0_143 : HBlock :=
  HBlock.mk 42 [] [] (HTerm.base (Term.jump 43))

private noncomputable def b_0_144 : HBlock :=
  HBlock.mk 43 [] [] (HTerm.base (Term.jump 44))

private noncomputable def b_0_145 : HBlock :=
  HBlock.mk 44 [] [] (HTerm.base (Term.jump 4))

private noncomputable def b_0_146 : HBlock :=
  HBlock.mk 4 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904)))] (HTerm.base (Term.jump 46))

private noncomputable def b_0_147 : HBlock :=
  HBlock.mk 46 [] [] (HTerm.base (Term.jump 47))

private noncomputable def b_0_148 : HBlock :=
  HBlock.mk 47 [] [HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8]))] (HTerm.base (Term.jump 45))

private noncomputable def b_0_149 : HBlock :=
  HBlock.mk 45 [] [] (HTerm.base (Term.jump 49))

private noncomputable def b_0_150 : HBlock :=
  HBlock.mk 49 [] [HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.base (Term.jump 50))

private noncomputable def b_0_151 : HBlock :=
  HBlock.mk 50 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 51 52))

private noncomputable def b_0_152 : HBlock :=
  HBlock.mk 51 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 279 283))

private noncomputable def b_0_153 : HBlock :=
  HBlock.mk 52 [] [] (HTerm.base (Term.jump 53))

private noncomputable def b_0_154 : HBlock :=
  HBlock.mk 53 [] [] (HTerm.base (Term.jump 54))

private noncomputable def b_0_155 : HBlock :=
  HBlock.mk 54 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 55 107))

private noncomputable def b_0_156 : HBlock :=
  HBlock.mk 55 [] [] (HTerm.base (Term.jump 56))

private noncomputable def b_0_157 : HBlock :=
  HBlock.mk 56 [] [] (HTerm.base (Term.jump 57))

private noncomputable def b_0_158 : HBlock :=
  HBlock.mk 57 [] [] (HTerm.base (Term.jump 58))

private noncomputable def b_0_159 : HBlock :=
  HBlock.mk 58 [] [] (HTerm.base (Term.jump 59))

private noncomputable def b_0_160 : HBlock :=
  HBlock.mk 59 [] [] (HTerm.base (Term.jump 60))

private noncomputable def b_0_161 : HBlock :=
  HBlock.mk 60 [] [] (HTerm.base (Term.jump 61))

private noncomputable def b_0_162 : HBlock :=
  HBlock.mk 61 [] [] (HTerm.base (Term.jump 62))

private noncomputable def b_0_163 : HBlock :=
  HBlock.mk 62 [] [] (HTerm.base (Term.jump 63))

private noncomputable def b_0_164 : HBlock :=
  HBlock.mk 63 [] [] (HTerm.base (Term.jump 64))

private noncomputable def b_0_165 : HBlock :=
  HBlock.mk 64 [] [] (HTerm.base (Term.jump 65))

private noncomputable def b_0_166 : HBlock :=
  HBlock.mk 65 [] [HStmt.mk [(93, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 93) 66 67))

private noncomputable def b_0_167 : HBlock :=
  HBlock.mk 67 [] [] (HTerm.base (Term.jump 68))

private noncomputable def b_0_168 : HBlock :=
  HBlock.mk 68 [] [] (HTerm.base (Term.jump 69))

private noncomputable def b_0_169 : HBlock :=
  HBlock.mk 69 [] [] (HTerm.base (Term.jump 70))

private noncomputable def b_0_170 : HBlock :=
  HBlock.mk 70 [] [] (HTerm.base (Term.jump 71))

private noncomputable def b_0_171 : HBlock :=
  HBlock.mk 71 [] [] (HTerm.base (Term.jump 72))

private noncomputable def b_0_172 : HBlock :=
  HBlock.mk 72 [] [HStmt.mk [(94, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 73))

private noncomputable def b_0_173 : HBlock :=
  HBlock.mk 73 [] [] (HTerm.base (Term.jump 74))

private noncomputable def b_0_174 : HBlock :=
  HBlock.mk 74 [] [HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 94) 0)] (HTerm.base (Term.jump 75))

private noncomputable def b_0_175 : HBlock :=
  HBlock.mk 75 [] [] (HTerm.base (Term.jump 76))

private noncomputable def b_0_176 : HBlock :=
  HBlock.mk 76 [] [] (HTerm.base (Term.jump 77))

private noncomputable def b_0_177 : HBlock :=
  HBlock.mk 77 [] [HStmt.mk [(96, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 95), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 78))

private noncomputable def b_0_178 : HBlock :=
  HBlock.mk 78 [] [] (HTerm.base (Term.jump 79))

private noncomputable def b_0_179 : HBlock :=
  HBlock.mk 79 [] [] (HTerm.base (Term.jump 80))

private noncomputable def b_0_180 : HBlock :=
  HBlock.mk 80 [] [] (HTerm.base (Term.jump 81))

private noncomputable def b_0_181 : HBlock :=
  HBlock.mk 81 [] [] (HTerm.base (Term.jump 82))

private noncomputable def b_0_182 : HBlock :=
  HBlock.mk 82 [] [] (HTerm.base (Term.jump 83))

private noncomputable def b_0_183 : HBlock :=
  HBlock.mk 83 [] [] (HTerm.base (Term.jump 84))

private noncomputable def b_0_184 : HBlock :=
  HBlock.mk 84 [] [HStmt.mk [(97, Ty.int 256)] (HInst.extractConst (Operand.var 96) 1), HStmt.mk [(98, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 97)))] (HTerm.base (Term.br (Operand.var 98) 85 96))

private noncomputable def b_0_185 : HBlock :=
  HBlock.mk 85 [] [] (HTerm.base (Term.jump 86))

private noncomputable def b_0_186 : HBlock :=
  HBlock.mk 86 [] [] (HTerm.base (Term.jump 87))

private noncomputable def b_0_187 : HBlock :=
  HBlock.mk 88 [] [] (HTerm.base (Term.jump 89))

private noncomputable def b_0_188 : HBlock :=
  HBlock.mk 89 [] [HStmt.mk [(102, Ty.int 256)] (HInst.extractConst (Operand.var 96) 0)] (HTerm.base (Term.jump 90))

private noncomputable def b_0_189 : HBlock :=
  HBlock.mk 90 [] [] (HTerm.base (Term.jump 91))

private noncomputable def b_0_190 : HBlock :=
  HBlock.mk 91 [] [] (HTerm.base (Term.jump 92))

private noncomputable def b_0_191 : HBlock :=
  HBlock.mk 92 [] [] (HTerm.base (Term.jump 93))

private noncomputable def b_0_192 : HBlock :=
  HBlock.mk 93 [] [] (HTerm.base (Term.jump 94))

private noncomputable def b_0_193 : HBlock :=
  HBlock.mk 94 [] [HStmt.mk [(103, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 102) (Operand.imm 256 0)))] (HTerm.base (Term.jump 95))

private noncomputable def b_0_194 : HBlock :=
  HBlock.mk 95 [] [HStmt.mk [(104, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 103), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 97))

private noncomputable def b_0_195 : HBlock :=
  HBlock.mk 96 [] [HStmt.mk [(99, Ty.int 256)] (HInst.extractConst (Operand.var 96) 1), HStmt.mk [(100, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 99) (Operand.imm 256 0))), HStmt.mk [(101, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 100)))] (HTerm.base (Term.br (Operand.var 101) 85 88))

private noncomputable def b_0_196 : HBlock :=
  HBlock.mk 97 [] [HStmt.mk [(105, Ty.int 256)] (HInst.extractConst (Operand.var 104) 0)] (HTerm.base (Term.jump 98))

private noncomputable def b_0_197 : HBlock :=
  HBlock.mk 98 [] [] (HTerm.base (Term.jump 99))

private noncomputable def b_0_198 : HBlock :=
  HBlock.mk 99 [] [] (HTerm.base (Term.jump 100))

private noncomputable def b_0_199 : HBlock :=
  HBlock.mk 100 [] [] (HTerm.base (Term.jump 101))

private noncomputable def b_0_200 : HBlock :=
  HBlock.mk 101 [] [] (HTerm.base (Term.jump 102))

private noncomputable def b_0_201 : HBlock :=
  HBlock.mk 102 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 105) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 103))

private noncomputable def b_0_202 : HBlock :=
  HBlock.mk 103 [] [] (HTerm.base (Term.jump 104))

private noncomputable def b_0_203 : HBlock :=
  HBlock.mk 104 [] [] (HTerm.base (Term.jump 105))

private noncomputable def b_0_204 : HBlock :=
  HBlock.mk 105 [] [] (HTerm.base (Term.jump 106))

private noncomputable def b_0_205 : HBlock :=
  HBlock.mk 106 [] [] (HTerm.base (Term.jump 278))

private noncomputable def b_0_206 : HBlock :=
  HBlock.mk 107 [] [] (HTerm.base (Term.jump 108))

private noncomputable def b_0_207 : HBlock :=
  HBlock.mk 108 [] [] (HTerm.base (Term.jump 109))

private noncomputable def b_0_208 : HBlock :=
  HBlock.mk 109 [] [] (HTerm.base (Term.jump 110))

private noncomputable def b_0_209 : HBlock :=
  HBlock.mk 110 [] [HStmt.mk [(106, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 28]))] (HTerm.base (Term.jump 111))

private noncomputable def b_0_210 : HBlock :=
  HBlock.mk 111 [] [] (HTerm.base (Term.jump 112))

private noncomputable def b_0_211 : HBlock :=
  HBlock.mk 112 [] [HStmt.mk [(107, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 106) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 107) 113 114))

private noncomputable def b_0_212 : HBlock :=
  HBlock.mk 114 [] [] (HTerm.base (Term.jump 115))

private noncomputable def b_0_213 : HBlock :=
  HBlock.mk 115 [] [] (HTerm.base (Term.jump 116))

private noncomputable def b_0_214 : HBlock :=
  HBlock.mk 116 [] [] (HTerm.base (Term.jump 117))

private noncomputable def b_0_215 : HBlock :=
  HBlock.mk 117 [] [] (HTerm.base (Term.jump 118))

private noncomputable def b_0_216 : HBlock :=
  HBlock.mk 118 [] [] (HTerm.base (Term.jump 119))

private noncomputable def b_0_217 : HBlock :=
  HBlock.mk 119 [] [HStmt.mk [(108, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 106]))] (HTerm.base (Term.jump 120))

private noncomputable def b_0_218 : HBlock :=
  HBlock.mk 120 [] [] (HTerm.base (Term.jump 121))

private noncomputable def b_0_219 : HBlock :=
  HBlock.mk 121 [] [HStmt.mk [(109, Ty.int 256)] (HInst.extractConst (Operand.var 108) 0)] (HTerm.base (Term.jump 122))

private noncomputable def b_0_220 : HBlock :=
  HBlock.mk 122 [] [] (HTerm.base (Term.jump 123))

private noncomputable def b_0_221 : HBlock :=
  HBlock.mk 123 [] [] (HTerm.base (Term.jump 124))

private noncomputable def b_0_222 : HBlock :=
  HBlock.mk 124 [] [HStmt.mk [(110, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 109), AggArg.op (Operand.var 106)])] (HTerm.base (Term.jump 125))

private noncomputable def b_0_223 : HBlock :=
  HBlock.mk 125 [] [] (HTerm.base (Term.jump 126))

private noncomputable def b_0_224 : HBlock :=
  HBlock.mk 126 [] [] (HTerm.base (Term.jump 127))

private noncomputable def b_0_225 : HBlock :=
  HBlock.mk 127 [] [HStmt.mk [(111, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(112, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 111)))] (HTerm.base (Term.br (Operand.var 112) 128 131))

private noncomputable def b_0_226 : HBlock :=
  HBlock.mk 128 [] [] (HTerm.base (Term.jump 129))

private noncomputable def b_0_227 : HBlock :=
  HBlock.mk 129 [] [] (HTerm.base (Term.jump 130))

private noncomputable def b_0_228 : HBlock :=
  HBlock.mk 131 [] [] (HTerm.base (Term.jump 132))

private noncomputable def b_0_229 : HBlock :=
  HBlock.mk 132 [] [HStmt.mk [(113, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0)] (HTerm.base (Term.jump 133))

private noncomputable def b_0_230 : HBlock :=
  HBlock.mk 133 [] [] (HTerm.base (Term.jump 134))

private noncomputable def b_0_231 : HBlock :=
  HBlock.mk 134 [] [] (HTerm.base (Term.jump 135))

private noncomputable def b_0_232 : HBlock :=
  HBlock.mk 135 [] [] (HTerm.base (Term.jump 136))

private noncomputable def b_0_233 : HBlock :=
  HBlock.mk 136 [] [] (HTerm.base (Term.jump 137))

private noncomputable def b_0_234 : HBlock :=
  HBlock.mk 137 [] [HStmt.mk [(114, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 113) (Operand.imm 256 32)))] (HTerm.base (Term.jump 138))

private noncomputable def b_0_235 : HBlock :=
  HBlock.mk 138 [] [HStmt.mk [(115, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(116, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 115) (Operand.imm 256 32))), HStmt.mk [(117, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 114), AggArg.op (Operand.var 116)])] (HTerm.base (Term.jump 139))

private noncomputable def b_0_236 : HBlock :=
  HBlock.mk 139 [] [] (HTerm.base (Term.jump 140))

private noncomputable def b_0_237 : HBlock :=
  HBlock.mk 140 [] [] (HTerm.base (Term.jump 141))

private noncomputable def b_0_238 : HBlock :=
  HBlock.mk 141 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 142 232))

private noncomputable def b_0_239 : HBlock :=
  HBlock.mk 142 [] [] (HTerm.base (Term.jump 143))

private noncomputable def b_0_240 : HBlock :=
  HBlock.mk 143 [] [] (HTerm.base (Term.jump 144))

private noncomputable def b_0_241 : HBlock :=
  HBlock.mk 144 [] [] (HTerm.base (Term.jump 145))

private noncomputable def b_0_242 : HBlock :=
  HBlock.mk 145 [] [] (HTerm.base (Term.jump 146))

private noncomputable def b_0_243 : HBlock :=
  HBlock.mk 146 [] [] (HTerm.base (Term.jump 147))

private noncomputable def b_0_244 : HBlock :=
  HBlock.mk 147 [] [HStmt.mk [(118, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1)] (HTerm.base (Term.jump 148))

private noncomputable def b_0_245 : HBlock :=
  HBlock.mk 148 [] [] (HTerm.base (Term.jump 149))

private noncomputable def b_0_246 : HBlock :=
  HBlock.mk 149 [] [] (HTerm.base (Term.jump 150))

private noncomputable def b_0_247 : HBlock :=
  HBlock.mk 150 [] [HStmt.mk [(119, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1)] (HTerm.base (Term.jump 151))

private noncomputable def b_0_248 : HBlock :=
  HBlock.mk 151 [] [HStmt.mk [(120, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 118) (Operand.var 119)))] (HTerm.base (Term.jump 152))

private noncomputable def b_0_249 : HBlock :=
  HBlock.mk 152 [] [] (HTerm.base (Term.jump 153))

private noncomputable def b_0_250 : HBlock :=
  HBlock.mk 153 [] [] (HTerm.base (Term.jump 154))

private noncomputable def b_0_251 : HBlock :=
  HBlock.mk 154 [] [] (HTerm.base (Term.jump 155))

private noncomputable def b_0_252 : HBlock :=
  HBlock.mk 155 [] [HStmt.mk [(121, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(122, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 121)))] (HTerm.base (Term.br (Operand.var 122) 156 167))

private noncomputable def b_0_253 : HBlock :=
  HBlock.mk 156 [] [] (HTerm.base (Term.jump 157))

private noncomputable def b_0_254 : HBlock :=
  HBlock.mk 157 [] [] (HTerm.base (Term.jump 158))

private noncomputable def b_0_255 : HBlock :=
  HBlock.mk 159 [] [] (HTerm.base (Term.jump 160))

private noncomputable def b_0_256 : HBlock :=
  HBlock.mk 160 [] [HStmt.mk [(126, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0)] (HTerm.base (Term.jump 161))

private noncomputable def b_0_257 : HBlock :=
  HBlock.mk 161 [] [] (HTerm.base (Term.jump 162))

private noncomputable def b_0_258 : HBlock :=
  HBlock.mk 162 [] [] (HTerm.base (Term.jump 163))

private noncomputable def b_0_259 : HBlock :=
  HBlock.mk 163 [] [] (HTerm.base (Term.jump 164))

private noncomputable def b_0_260 : HBlock :=
  HBlock.mk 164 [] [] (HTerm.base (Term.jump 165))

private noncomputable def b_0_261 : HBlock :=
  HBlock.mk 165 [] [HStmt.mk [(127, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 126) (Operand.imm 256 0)))] (HTerm.base (Term.jump 166))

private noncomputable def b_0_262 : HBlock :=
  HBlock.mk 166 [] [HStmt.mk [(128, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 127), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 168))

private noncomputable def b_0_263 : HBlock :=
  HBlock.mk 167 [] [HStmt.mk [(123, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(124, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 123) (Operand.imm 256 0))), HStmt.mk [(125, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 124)))] (HTerm.base (Term.br (Operand.var 125) 156 159))

private noncomputable def b_0_264 : HBlock :=
  HBlock.mk 168 [] [HStmt.mk [(129, Ty.int 256)] (HInst.extractConst (Operand.var 128) 0)] (HTerm.base (Term.jump 169))

private noncomputable def b_0_265 : HBlock :=
  HBlock.mk 169 [] [] (HTerm.base (Term.jump 170))

private noncomputable def b_0_266 : HBlock :=
  HBlock.mk 170 [] [] (HTerm.base (Term.jump 171))

private noncomputable def b_0_267 : HBlock :=
  HBlock.mk 171 [] [] (HTerm.base (Term.jump 172))

private noncomputable def b_0_268 : HBlock :=
  HBlock.mk 172 [] [] (HTerm.base (Term.jump 173))

private noncomputable def b_0_269 : HBlock :=
  HBlock.mk 173 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 129) (Operand.var 120) (Ty.int 256)))] (HTerm.base (Term.jump 174))

private noncomputable def b_0_270 : HBlock :=
  HBlock.mk 174 [] [] (HTerm.base (Term.jump 175))

private noncomputable def b_0_271 : HBlock :=
  HBlock.mk 175 [] [] (HTerm.base (Term.jump 176))

private noncomputable def b_0_272 : HBlock :=
  HBlock.mk 176 [] [] (HTerm.base (Term.jump 177))

private noncomputable def b_0_273 : HBlock :=
  HBlock.mk 177 [] [HStmt.mk [(130, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 130)))] (HTerm.base (Term.br (Operand.var 131) 178 189))

private noncomputable def b_0_274 : HBlock :=
  HBlock.mk 178 [] [] (HTerm.base (Term.jump 179))

private noncomputable def b_0_275 : HBlock :=
  HBlock.mk 179 [] [] (HTerm.base (Term.jump 180))

private noncomputable def b_0_276 : HBlock :=
  HBlock.mk 181 [] [] (HTerm.base (Term.jump 182))

private noncomputable def b_0_277 : HBlock :=
  HBlock.mk 182 [] [HStmt.mk [(135, Ty.int 256)] (HInst.extractConst (Operand.var 117) 0)] (HTerm.base (Term.jump 183))

private noncomputable def b_0_278 : HBlock :=
  HBlock.mk 183 [] [] (HTerm.base (Term.jump 184))

private noncomputable def b_0_279 : HBlock :=
  HBlock.mk 184 [] [] (HTerm.base (Term.jump 185))

private noncomputable def b_0_280 : HBlock :=
  HBlock.mk 185 [] [] (HTerm.base (Term.jump 186))

private noncomputable def b_0_281 : HBlock :=
  HBlock.mk 186 [] [] (HTerm.base (Term.jump 187))

private noncomputable def b_0_282 : HBlock :=
  HBlock.mk 187 [] [HStmt.mk [(136, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 135) (Operand.imm 256 0)))] (HTerm.base (Term.jump 188))

private noncomputable def b_0_283 : HBlock :=
  HBlock.mk 188 [] [HStmt.mk [(137, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 136), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 190))

private noncomputable def b_0_284 : HBlock :=
  HBlock.mk 189 [] [HStmt.mk [(132, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(133, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 132) (Operand.imm 256 0))), HStmt.mk [(134, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 133)))] (HTerm.base (Term.br (Operand.var 134) 178 181))

private noncomputable def b_0_285 : HBlock :=
  HBlock.mk 190 [] [] (HTerm.base (Term.jump 191))

private noncomputable def b_0_286 : HBlock :=
  HBlock.mk 191 [] [] (HTerm.base (Term.jump 192))

private noncomputable def b_0_287 : HBlock :=
  HBlock.mk 192 [] [] (HTerm.base (Term.jump 193))

private noncomputable def b_0_288 : HBlock :=
  HBlock.mk 193 [] [] (HTerm.base (Term.jump 194))

private noncomputable def b_0_289 : HBlock :=
  HBlock.mk 194 [] [] (HTerm.base (Term.jump 195))

private noncomputable def b_0_290 : HBlock :=
  HBlock.mk 195 [] [] (HTerm.base (Term.jump 196))

private noncomputable def b_0_291 : HBlock :=
  HBlock.mk 196 [] [HStmt.mk [(138, Ty.int 256)] (HInst.extractConst (Operand.var 137) 1), HStmt.mk [(139, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 138)))] (HTerm.base (Term.br (Operand.var 139) 197 208))

private noncomputable def b_0_292 : HBlock :=
  HBlock.mk 197 [] [] (HTerm.base (Term.jump 198))

private noncomputable def b_0_293 : HBlock :=
  HBlock.mk 198 [] [] (HTerm.base (Term.jump 199))

private noncomputable def b_0_294 : HBlock :=
  HBlock.mk 200 [] [] (HTerm.base (Term.jump 201))

private noncomputable def b_0_295 : HBlock :=
  HBlock.mk 201 [] [HStmt.mk [(143, Ty.int 256)] (HInst.extractConst (Operand.var 137) 0)] (HTerm.base (Term.jump 202))

private noncomputable def b_0_296 : HBlock :=
  HBlock.mk 202 [] [] (HTerm.base (Term.jump 203))

private noncomputable def b_0_297 : HBlock :=
  HBlock.mk 203 [] [] (HTerm.base (Term.jump 204))

private noncomputable def b_0_298 : HBlock :=
  HBlock.mk 204 [] [] (HTerm.base (Term.jump 205))

private noncomputable def b_0_299 : HBlock :=
  HBlock.mk 205 [] [] (HTerm.base (Term.jump 206))

private noncomputable def b_0_300 : HBlock :=
  HBlock.mk 206 [] [HStmt.mk [(144, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 143) (Operand.imm 256 0)))] (HTerm.base (Term.jump 207))

private noncomputable def b_0_301 : HBlock :=
  HBlock.mk 207 [] [HStmt.mk [(145, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 144), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 209))

private noncomputable def b_0_302 : HBlock :=
  HBlock.mk 208 [] [HStmt.mk [(140, Ty.int 256)] (HInst.extractConst (Operand.var 137) 1), HStmt.mk [(141, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 140) (Operand.imm 256 0))), HStmt.mk [(142, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 141)))] (HTerm.base (Term.br (Operand.var 142) 197 200))

private noncomputable def b_0_303 : HBlock :=
  HBlock.mk 209 [] [HStmt.mk [(146, Ty.int 256)] (HInst.extractConst (Operand.var 145) 0)] (HTerm.base (Term.jump 210))

private noncomputable def b_0_304 : HBlock :=
  HBlock.mk 210 [] [] (HTerm.base (Term.jump 211))

private noncomputable def b_0_305 : HBlock :=
  HBlock.mk 211 [] [] (HTerm.base (Term.jump 212))

private noncomputable def b_0_306 : HBlock :=
  HBlock.mk 212 [] [] (HTerm.base (Term.jump 213))

private noncomputable def b_0_307 : HBlock :=
  HBlock.mk 213 [] [] (HTerm.base (Term.jump 214))

private noncomputable def b_0_308 : HBlock :=
  HBlock.mk 214 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 146) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 215))

private noncomputable def b_0_309 : HBlock :=
  HBlock.mk 215 [] [] (HTerm.base (Term.jump 216))

private noncomputable def b_0_310 : HBlock :=
  HBlock.mk 216 [] [] (HTerm.base (Term.jump 217))

private noncomputable def b_0_311 : HBlock :=
  HBlock.mk 217 [] [] (HTerm.base (Term.jump 218))

private noncomputable def b_0_312 : HBlock :=
  HBlock.mk 218 [] [] (HTerm.base (Term.jump 219))

private noncomputable def b_0_313 : HBlock :=
  HBlock.mk 219 [] [HStmt.mk [(147, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(148, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 147)))] (HTerm.base (Term.br (Operand.var 148) 220 223))

private noncomputable def b_0_314 : HBlock :=
  HBlock.mk 220 [] [] (HTerm.base (Term.jump 221))

private noncomputable def b_0_315 : HBlock :=
  HBlock.mk 221 [] [] (HTerm.base (Term.jump 222))

private noncomputable def b_0_316 : HBlock :=
  HBlock.mk 223 [] [] (HTerm.base (Term.jump 224))

private noncomputable def b_0_317 : HBlock :=
  HBlock.mk 224 [] [HStmt.mk [(149, Ty.int 256)] (HInst.extractConst (Operand.var 117) 0)] (HTerm.base (Term.jump 225))

private noncomputable def b_0_318 : HBlock :=
  HBlock.mk 225 [] [] (HTerm.base (Term.jump 226))

private noncomputable def b_0_319 : HBlock :=
  HBlock.mk 226 [] [] (HTerm.base (Term.jump 227))

private noncomputable def b_0_320 : HBlock :=
  HBlock.mk 227 [] [] (HTerm.base (Term.jump 228))

private noncomputable def b_0_321 : HBlock :=
  HBlock.mk 228 [] [] (HTerm.base (Term.jump 229))

private noncomputable def b_0_322 : HBlock :=
  HBlock.mk 229 [] [HStmt.mk [(150, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 149) (Operand.imm 256 32)))] (HTerm.base (Term.jump 230))

private noncomputable def b_0_323 : HBlock :=
  HBlock.mk 230 [] [HStmt.mk [(151, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(152, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 151) (Operand.imm 256 32))), HStmt.mk [(153, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 150), AggArg.op (Operand.var 152)])] (HTerm.base (Term.jump 231))

private noncomputable def b_0_324 : HBlock :=
  HBlock.mk 231 [] [] (HTerm.base (Term.jump 276))

private noncomputable def b_0_325 : HBlock :=
  HBlock.mk 232 [] [] (HTerm.base (Term.jump 233))

private noncomputable def b_0_326 : HBlock :=
  HBlock.mk 233 [] [] (HTerm.base (Term.jump 234))

private noncomputable def b_0_327 : HBlock :=
  HBlock.mk 234 [] [] (HTerm.base (Term.jump 235))

private noncomputable def b_0_328 : HBlock :=
  HBlock.mk 235 [] [HStmt.mk [(154, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(155, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 154)))] (HTerm.base (Term.br (Operand.var 155) 236 247))

private noncomputable def b_0_329 : HBlock :=
  HBlock.mk 236 [] [] (HTerm.base (Term.jump 237))

private noncomputable def b_0_330 : HBlock :=
  HBlock.mk 237 [] [] (HTerm.base (Term.jump 238))

private noncomputable def b_0_331 : HBlock :=
  HBlock.mk 239 [] [] (HTerm.base (Term.jump 240))

private noncomputable def b_0_332 : HBlock :=
  HBlock.mk 240 [] [HStmt.mk [(159, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0)] (HTerm.base (Term.jump 241))

private noncomputable def b_0_333 : HBlock :=
  HBlock.mk 241 [] [] (HTerm.base (Term.jump 242))

private noncomputable def b_0_334 : HBlock :=
  HBlock.mk 242 [] [] (HTerm.base (Term.jump 243))

private noncomputable def b_0_335 : HBlock :=
  HBlock.mk 243 [] [] (HTerm.base (Term.jump 244))

private noncomputable def b_0_336 : HBlock :=
  HBlock.mk 244 [] [] (HTerm.base (Term.jump 245))

private noncomputable def b_0_337 : HBlock :=
  HBlock.mk 245 [] [HStmt.mk [(160, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 159) (Operand.imm 256 0)))] (HTerm.base (Term.jump 246))

private noncomputable def b_0_338 : HBlock :=
  HBlock.mk 246 [] [HStmt.mk [(161, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 160), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 248))

private noncomputable def b_0_339 : HBlock :=
  HBlock.mk 247 [] [HStmt.mk [(156, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(157, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 156) (Operand.imm 256 0))), HStmt.mk [(158, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 157)))] (HTerm.base (Term.br (Operand.var 158) 236 239))

private noncomputable def b_0_340 : HBlock :=
  HBlock.mk 248 [] [] (HTerm.base (Term.jump 249))

private noncomputable def b_0_341 : HBlock :=
  HBlock.mk 249 [] [] (HTerm.base (Term.jump 250))

private noncomputable def b_0_342 : HBlock :=
  HBlock.mk 250 [] [] (HTerm.base (Term.jump 251))

private noncomputable def b_0_343 : HBlock :=
  HBlock.mk 251 [] [] (HTerm.base (Term.jump 252))

private noncomputable def b_0_344 : HBlock :=
  HBlock.mk 252 [] [] (HTerm.base (Term.jump 253))

private noncomputable def b_0_345 : HBlock :=
  HBlock.mk 253 [] [] (HTerm.base (Term.jump 254))

private noncomputable def b_0_346 : HBlock :=
  HBlock.mk 254 [] [HStmt.mk [(162, Ty.int 256)] (HInst.extractConst (Operand.var 161) 1), HStmt.mk [(163, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 162)))] (HTerm.base (Term.br (Operand.var 163) 255 266))

private noncomputable def b_0_347 : HBlock :=
  HBlock.mk 255 [] [] (HTerm.base (Term.jump 256))

private noncomputable def b_0_348 : HBlock :=
  HBlock.mk 256 [] [] (HTerm.base (Term.jump 257))

private noncomputable def b_0_349 : HBlock :=
  HBlock.mk 258 [] [] (HTerm.base (Term.jump 259))

private noncomputable def b_0_350 : HBlock :=
  HBlock.mk 259 [] [HStmt.mk [(167, Ty.int 256)] (HInst.extractConst (Operand.var 161) 0)] (HTerm.base (Term.jump 260))

private noncomputable def b_0_351 : HBlock :=
  HBlock.mk 260 [] [] (HTerm.base (Term.jump 261))

private noncomputable def b_0_352 : HBlock :=
  HBlock.mk 261 [] [] (HTerm.base (Term.jump 262))

private noncomputable def b_0_353 : HBlock :=
  HBlock.mk 262 [] [] (HTerm.base (Term.jump 263))

private noncomputable def b_0_354 : HBlock :=
  HBlock.mk 263 [] [] (HTerm.base (Term.jump 264))

private noncomputable def b_0_355 : HBlock :=
  HBlock.mk 264 [] [HStmt.mk [(168, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 167) (Operand.imm 256 0)))] (HTerm.base (Term.jump 265))

private noncomputable def b_0_356 : HBlock :=
  HBlock.mk 265 [] [HStmt.mk [(169, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 168), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 267))

private noncomputable def b_0_357 : HBlock :=
  HBlock.mk 266 [] [HStmt.mk [(164, Ty.int 256)] (HInst.extractConst (Operand.var 161) 1), HStmt.mk [(165, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 164) (Operand.imm 256 0))), HStmt.mk [(166, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 165)))] (HTerm.base (Term.br (Operand.var 166) 255 258))

private noncomputable def b_0_358 : HBlock :=
  HBlock.mk 267 [] [HStmt.mk [(170, Ty.int 256)] (HInst.extractConst (Operand.var 169) 0)] (HTerm.base (Term.jump 268))

private noncomputable def b_0_359 : HBlock :=
  HBlock.mk 268 [] [] (HTerm.base (Term.jump 269))

private noncomputable def b_0_360 : HBlock :=
  HBlock.mk 269 [] [] (HTerm.base (Term.jump 270))

private noncomputable def b_0_361 : HBlock :=
  HBlock.mk 270 [] [] (HTerm.base (Term.jump 271))

private noncomputable def b_0_362 : HBlock :=
  HBlock.mk 271 [] [] (HTerm.base (Term.jump 272))

private noncomputable def b_0_363 : HBlock :=
  HBlock.mk 272 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 170) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 273))

private noncomputable def b_0_364 : HBlock :=
  HBlock.mk 273 [] [] (HTerm.base (Term.jump 274))

private noncomputable def b_0_365 : HBlock :=
  HBlock.mk 274 [] [] (HTerm.base (Term.jump 275))

private noncomputable def b_0_366 : HBlock :=
  HBlock.mk 275 [] [] (HTerm.base (Term.jump 276))

private noncomputable def b_0_367 : HBlock :=
  HBlock.mk 277 [] [] (HTerm.base (Term.jump 278))

private noncomputable def b_0_368 : HBlock :=
  HBlock.mk 278 [Phi.mk 172 (Ty.struct "layout_5") [(Operand.var 94, 106), (Operand.var 108, 277)]] [] (HTerm.base (Term.jump 426))

private noncomputable def b_0_369 : HBlock :=
  HBlock.mk 279 [] [] (HTerm.base (Term.jump 280))

private noncomputable def b_0_370 : HBlock :=
  HBlock.mk 280 [] [] (HTerm.base (Term.jump 281))

private noncomputable def b_0_371 : HBlock :=
  HBlock.mk 281 [] [] (HTerm.base (Term.jump 282))

private noncomputable def b_0_372 : HBlock :=
  HBlock.mk 283 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 284 336))

private noncomputable def b_0_373 : HBlock :=
  HBlock.mk 284 [] [] (HTerm.base (Term.jump 285))

private noncomputable def b_0_374 : HBlock :=
  HBlock.mk 285 [] [] (HTerm.base (Term.jump 286))

private noncomputable def b_0_375 : HBlock :=
  HBlock.mk 286 [] [] (HTerm.base (Term.jump 287))

private noncomputable def b_0_376 : HBlock :=
  HBlock.mk 287 [] [] (HTerm.base (Term.jump 288))

private noncomputable def b_0_377 : HBlock :=
  HBlock.mk 288 [] [] (HTerm.base (Term.jump 289))

private noncomputable def b_0_378 : HBlock :=
  HBlock.mk 289 [] [] (HTerm.base (Term.jump 290))

private noncomputable def b_0_379 : HBlock :=
  HBlock.mk 290 [] [HStmt.mk [(37, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 37) 291 292))

private noncomputable def b_0_380 : HBlock :=
  HBlock.mk 292 [] [] (HTerm.base (Term.jump 293))

private noncomputable def b_0_381 : HBlock :=
  HBlock.mk 293 [] [HStmt.mk [(39, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 39) (Ty.int 256)))] (HTerm.base (Term.jump 294))

private noncomputable def b_0_382 : HBlock :=
  HBlock.mk 294 [] [HStmt.mk [(41, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 40)])] (HTerm.base (Term.jump 295))

private noncomputable def b_0_383 : HBlock :=
  HBlock.mk 295 [] [HStmt.mk [(42, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0)] (HTerm.base (Term.jump 296))

private noncomputable def b_0_384 : HBlock :=
  HBlock.mk 296 [] [] (HTerm.base (Term.jump 297))

private noncomputable def b_0_385 : HBlock :=
  HBlock.mk 297 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 42) (Operand.imm 256 32)))] (HTerm.base (Term.jump 298))

private noncomputable def b_0_386 : HBlock :=
  HBlock.mk 298 [] [] (HTerm.base (Term.jump 299))

private noncomputable def b_0_387 : HBlock :=
  HBlock.mk 299 [] [] (HTerm.base (Term.jump 300))

private noncomputable def b_0_388 : HBlock :=
  HBlock.mk 300 [] [] (HTerm.base (Term.jump 301))

private noncomputable def b_0_389 : HBlock :=
  HBlock.mk 301 [] [HStmt.mk [(43, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0)] (HTerm.base (Term.jump 302))

private noncomputable def b_0_390 : HBlock :=
  HBlock.mk 302 [] [] (HTerm.base (Term.jump 303))

private noncomputable def b_0_391 : HBlock :=
  HBlock.mk 303 [] [] (HTerm.base (Term.jump 304))

private noncomputable def b_0_392 : HBlock :=
  HBlock.mk 304 [] [HStmt.mk [(44, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 43), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 305))

private noncomputable def b_0_393 : HBlock :=
  HBlock.mk 305 [] [] (HTerm.base (Term.jump 306))

private noncomputable def b_0_394 : HBlock :=
  HBlock.mk 306 [] [] (HTerm.base (Term.jump 307))

private noncomputable def b_0_395 : HBlock :=
  HBlock.mk 307 [] [] (HTerm.base (Term.jump 308))

private noncomputable def b_0_396 : HBlock :=
  HBlock.mk 308 [] [] (HTerm.base (Term.jump 309))

private noncomputable def b_0_397 : HBlock :=
  HBlock.mk 309 [] [] (HTerm.base (Term.jump 310))

private noncomputable def b_0_398 : HBlock :=
  HBlock.mk 310 [] [] (HTerm.base (Term.jump 311))

private noncomputable def b_0_399 : HBlock :=
  HBlock.mk 311 [] [HStmt.mk [(46, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(47, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 46)))] (HTerm.base (Term.br (Operand.var 47) 312 323))

private noncomputable def b_0_400 : HBlock :=
  HBlock.mk 312 [] [] (HTerm.base (Term.jump 313))

private noncomputable def b_0_401 : HBlock :=
  HBlock.mk 313 [] [] (HTerm.base (Term.jump 314))

private noncomputable def b_0_402 : HBlock :=
  HBlock.mk 315 [] [] (HTerm.base (Term.jump 316))

private noncomputable def b_0_403 : HBlock :=
  HBlock.mk 316 [] [HStmt.mk [(52, Ty.int 256)] (HInst.extractConst (Operand.var 44) 0)] (HTerm.base (Term.jump 317))

private noncomputable def b_0_404 : HBlock :=
  HBlock.mk 317 [] [] (HTerm.base (Term.jump 318))

private noncomputable def b_0_405 : HBlock :=
  HBlock.mk 318 [] [] (HTerm.base (Term.jump 319))

private noncomputable def b_0_406 : HBlock :=
  HBlock.mk 319 [] [] (HTerm.base (Term.jump 320))

private noncomputable def b_0_407 : HBlock :=
  HBlock.mk 320 [] [] (HTerm.base (Term.jump 321))

private noncomputable def b_0_408 : HBlock :=
  HBlock.mk 321 [] [HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 52) (Operand.imm 256 0)))] (HTerm.base (Term.jump 322))

private noncomputable def b_0_409 : HBlock :=
  HBlock.mk 322 [] [HStmt.mk [(54, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 53), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 324))

private noncomputable def b_0_410 : HBlock :=
  HBlock.mk 323 [] [HStmt.mk [(48, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 48) (Operand.imm 256 0))), HStmt.mk [(50, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 49)))] (HTerm.base (Term.br (Operand.var 50) 312 315))

private noncomputable def b_0_411 : HBlock :=
  HBlock.mk 324 [] [HStmt.mk [(55, Ty.int 256)] (HInst.extractConst (Operand.var 54) 0)] (HTerm.base (Term.jump 325))

private noncomputable def b_0_412 : HBlock :=
  HBlock.mk 325 [] [] (HTerm.base (Term.jump 326))

private noncomputable def b_0_413 : HBlock :=
  HBlock.mk 326 [] [] (HTerm.base (Term.jump 327))

private noncomputable def b_0_414 : HBlock :=
  HBlock.mk 327 [] [] (HTerm.base (Term.jump 328))

private noncomputable def b_0_415 : HBlock :=
  HBlock.mk 328 [] [] (HTerm.base (Term.jump 329))

private noncomputable def b_0_416 : HBlock :=
  HBlock.mk 329 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 55) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 330))

private noncomputable def b_0_417 : HBlock :=
  HBlock.mk 330 [] [] (HTerm.base (Term.jump 331))

private noncomputable def b_0_418 : HBlock :=
  HBlock.mk 331 [] [] (HTerm.base (Term.jump 332))

private noncomputable def b_0_419 : HBlock :=
  HBlock.mk 332 [] [] (HTerm.base (Term.jump 333))

private noncomputable def b_0_420 : HBlock :=
  HBlock.mk 333 [] [] (HTerm.base (Term.jump 334))

private noncomputable def b_0_421 : HBlock :=
  HBlock.mk 334 [] [HStmt.mk [(56, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0)] (HTerm.base (Term.jump 335))

private noncomputable def b_0_422 : HBlock :=
  HBlock.mk 335 [] [] (HTerm.base (Term.jump 430))

private noncomputable def b_0_423 : HBlock :=
  HBlock.mk 336 [] [] (HTerm.base (Term.br (Operand.imm 1 1) 337 389))

private noncomputable def b_0_424 : HBlock :=
  HBlock.mk 337 [] [] (HTerm.base (Term.jump 338))

private noncomputable def b_0_425 : HBlock :=
  HBlock.mk 338 [] [] (HTerm.base (Term.jump 339))

private noncomputable def b_0_426 : HBlock :=
  HBlock.mk 339 [] [] (HTerm.base (Term.jump 340))

private noncomputable def b_0_427 : HBlock :=
  HBlock.mk 340 [] [] (HTerm.base (Term.jump 341))

private noncomputable def b_0_428 : HBlock :=
  HBlock.mk 341 [] [] (HTerm.base (Term.jump 342))

private noncomputable def b_0_429 : HBlock :=
  HBlock.mk 342 [] [] (HTerm.base (Term.jump 343))

private noncomputable def b_0_430 : HBlock :=
  HBlock.mk 343 [] [HStmt.mk [(59, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 59) 344 345))

private noncomputable def b_0_431 : HBlock :=
  HBlock.mk 345 [] [] (HTerm.base (Term.jump 346))

private noncomputable def b_0_432 : HBlock :=
  HBlock.mk 346 [] [HStmt.mk [(60, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 60) (Ty.int 256)))] (HTerm.base (Term.jump 347))

private noncomputable def b_0_433 : HBlock :=
  HBlock.mk 347 [] [HStmt.mk [(62, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 61)])] (HTerm.base (Term.jump 348))

private noncomputable def b_0_434 : HBlock :=
  HBlock.mk 348 [] [HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0)] (HTerm.base (Term.jump 349))

private noncomputable def b_0_435 : HBlock :=
  HBlock.mk 349 [] [] (HTerm.base (Term.jump 350))

private noncomputable def b_0_436 : HBlock :=
  HBlock.mk 350 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 63) (Operand.imm 256 64)))] (HTerm.base (Term.jump 351))

private noncomputable def b_0_437 : HBlock :=
  HBlock.mk 351 [] [] (HTerm.base (Term.jump 352))

private noncomputable def b_0_438 : HBlock :=
  HBlock.mk 352 [] [] (HTerm.base (Term.jump 353))

private noncomputable def b_0_439 : HBlock :=
  HBlock.mk 353 [] [] (HTerm.base (Term.jump 354))

private noncomputable def b_0_440 : HBlock :=
  HBlock.mk 354 [] [HStmt.mk [(64, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0)] (HTerm.base (Term.jump 355))

private noncomputable def b_0_441 : HBlock :=
  HBlock.mk 355 [] [] (HTerm.base (Term.jump 356))

private noncomputable def b_0_442 : HBlock :=
  HBlock.mk 356 [] [] (HTerm.base (Term.jump 357))

private noncomputable def b_0_443 : HBlock :=
  HBlock.mk 357 [] [HStmt.mk [(65, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 64), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 358))

private noncomputable def b_0_444 : HBlock :=
  HBlock.mk 358 [] [] (HTerm.base (Term.jump 359))

private noncomputable def b_0_445 : HBlock :=
  HBlock.mk 359 [] [] (HTerm.base (Term.jump 360))

private noncomputable def b_0_446 : HBlock :=
  HBlock.mk 360 [] [] (HTerm.base (Term.jump 361))

private noncomputable def b_0_447 : HBlock :=
  HBlock.mk 361 [] [] (HTerm.base (Term.jump 362))

private noncomputable def b_0_448 : HBlock :=
  HBlock.mk 362 [] [] (HTerm.base (Term.jump 363))

private noncomputable def b_0_449 : HBlock :=
  HBlock.mk 363 [] [] (HTerm.base (Term.jump 364))

private noncomputable def b_0_450 : HBlock :=
  HBlock.mk 364 [] [HStmt.mk [(66, Ty.int 256)] (HInst.extractConst (Operand.var 65) 1), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 66)))] (HTerm.base (Term.br (Operand.var 67) 365 376))

private noncomputable def b_0_451 : HBlock :=
  HBlock.mk 365 [] [] (HTerm.base (Term.jump 366))

private noncomputable def b_0_452 : HBlock :=
  HBlock.mk 366 [] [] (HTerm.base (Term.jump 367))

private noncomputable def b_0_453 : HBlock :=
  HBlock.mk 368 [] [] (HTerm.base (Term.jump 369))

private noncomputable def b_0_454 : HBlock :=
  HBlock.mk 369 [] [HStmt.mk [(71, Ty.int 256)] (HInst.extractConst (Operand.var 65) 0)] (HTerm.base (Term.jump 370))

private noncomputable def b_0_455 : HBlock :=
  HBlock.mk 370 [] [] (HTerm.base (Term.jump 371))

private noncomputable def b_0_456 : HBlock :=
  HBlock.mk 371 [] [] (HTerm.base (Term.jump 372))

private noncomputable def b_0_457 : HBlock :=
  HBlock.mk 372 [] [] (HTerm.base (Term.jump 373))

private noncomputable def b_0_458 : HBlock :=
  HBlock.mk 373 [] [] (HTerm.base (Term.jump 374))

private noncomputable def b_0_459 : HBlock :=
  HBlock.mk 374 [] [HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 71) (Operand.imm 256 0)))] (HTerm.base (Term.jump 375))

private noncomputable def b_0_460 : HBlock :=
  HBlock.mk 375 [] [HStmt.mk [(73, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 72), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 377))

private noncomputable def b_0_461 : HBlock :=
  HBlock.mk 376 [] [HStmt.mk [(68, Ty.int 256)] (HInst.extractConst (Operand.var 65) 1), HStmt.mk [(69, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 68) (Operand.imm 256 0))), HStmt.mk [(70, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 69)))] (HTerm.base (Term.br (Operand.var 70) 365 368))

private noncomputable def b_0_462 : HBlock :=
  HBlock.mk 377 [] [HStmt.mk [(74, Ty.int 256)] (HInst.extractConst (Operand.var 73) 0)] (HTerm.base (Term.jump 378))

private noncomputable def b_0_463 : HBlock :=
  HBlock.mk 378 [] [] (HTerm.base (Term.jump 379))

private noncomputable def b_0_464 : HBlock :=
  HBlock.mk 379 [] [] (HTerm.base (Term.jump 380))

private noncomputable def b_0_465 : HBlock :=
  HBlock.mk 380 [] [] (HTerm.base (Term.jump 381))

private noncomputable def b_0_466 : HBlock :=
  HBlock.mk 381 [] [] (HTerm.base (Term.jump 382))

private noncomputable def b_0_467 : HBlock :=
  HBlock.mk 382 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 74) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 383))

private noncomputable def b_0_468 : HBlock :=
  HBlock.mk 383 [] [] (HTerm.base (Term.jump 384))

private noncomputable def b_0_469 : HBlock :=
  HBlock.mk 384 [] [] (HTerm.base (Term.jump 385))

private noncomputable def b_0_470 : HBlock :=
  HBlock.mk 385 [] [] (HTerm.base (Term.jump 386))

private noncomputable def b_0_471 : HBlock :=
  HBlock.mk 386 [] [] (HTerm.base (Term.jump 387))

private noncomputable def b_0_472 : HBlock :=
  HBlock.mk 387 [] [HStmt.mk [(75, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0)] (HTerm.base (Term.jump 388))

private noncomputable def b_0_473 : HBlock :=
  HBlock.mk 388 [] [] (HTerm.base (Term.jump 432))

private noncomputable def b_0_474 : HBlock :=
  HBlock.mk 389 [] [HStmt.mk [(77, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 390))

private noncomputable def b_0_475 : HBlock :=
  HBlock.mk 390 [] [] (HTerm.base (Term.jump 391))

private noncomputable def b_0_476 : HBlock :=
  HBlock.mk 391 [] [HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0)] (HTerm.base (Term.jump 392))

private noncomputable def b_0_477 : HBlock :=
  HBlock.mk 392 [] [] (HTerm.base (Term.jump 393))

private noncomputable def b_0_478 : HBlock :=
  HBlock.mk 393 [] [] (HTerm.base (Term.jump 394))

private noncomputable def b_0_479 : HBlock :=
  HBlock.mk 394 [] [HStmt.mk [(79, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 78), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 395))

private noncomputable def b_0_480 : HBlock :=
  HBlock.mk 395 [] [] (HTerm.base (Term.jump 396))

private noncomputable def b_0_481 : HBlock :=
  HBlock.mk 396 [] [] (HTerm.base (Term.jump 397))

private noncomputable def b_0_482 : HBlock :=
  HBlock.mk 397 [] [] (HTerm.base (Term.jump 398))

private noncomputable def b_0_483 : HBlock :=
  HBlock.mk 398 [] [] (HTerm.base (Term.jump 399))

private noncomputable def b_0_484 : HBlock :=
  HBlock.mk 399 [] [] (HTerm.base (Term.jump 400))

private noncomputable def b_0_485 : HBlock :=
  HBlock.mk 400 [] [] (HTerm.base (Term.jump 401))

private noncomputable def b_0_486 : HBlock :=
  HBlock.mk 401 [] [HStmt.mk [(80, Ty.int 256)] (HInst.extractConst (Operand.var 79) 1), HStmt.mk [(81, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 80)))] (HTerm.base (Term.br (Operand.var 81) 402 413))

private noncomputable def b_0_487 : HBlock :=
  HBlock.mk 402 [] [] (HTerm.base (Term.jump 403))

private noncomputable def b_0_488 : HBlock :=
  HBlock.mk 403 [] [] (HTerm.base (Term.jump 404))

private noncomputable def b_0_489 : HBlock :=
  HBlock.mk 405 [] [] (HTerm.base (Term.jump 406))

private noncomputable def b_0_490 : HBlock :=
  HBlock.mk 406 [] [HStmt.mk [(85, Ty.int 256)] (HInst.extractConst (Operand.var 79) 0)] (HTerm.base (Term.jump 407))

private noncomputable def b_0_491 : HBlock :=
  HBlock.mk 407 [] [] (HTerm.base (Term.jump 408))

private noncomputable def b_0_492 : HBlock :=
  HBlock.mk 408 [] [] (HTerm.base (Term.jump 409))

private noncomputable def b_0_493 : HBlock :=
  HBlock.mk 409 [] [] (HTerm.base (Term.jump 410))

private noncomputable def b_0_494 : HBlock :=
  HBlock.mk 410 [] [] (HTerm.base (Term.jump 411))

private noncomputable def b_0_495 : HBlock :=
  HBlock.mk 411 [] [HStmt.mk [(86, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 85) (Operand.imm 256 0)))] (HTerm.base (Term.jump 412))

private noncomputable def b_0_496 : HBlock :=
  HBlock.mk 412 [] [HStmt.mk [(87, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 86), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 414))

private noncomputable def b_0_497 : HBlock :=
  HBlock.mk 413 [] [HStmt.mk [(82, Ty.int 256)] (HInst.extractConst (Operand.var 79) 1), HStmt.mk [(83, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 82) (Operand.imm 256 0))), HStmt.mk [(84, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 83)))] (HTerm.base (Term.br (Operand.var 84) 402 405))

private noncomputable def b_0_498 : HBlock :=
  HBlock.mk 414 [] [HStmt.mk [(88, Ty.int 256)] (HInst.extractConst (Operand.var 87) 0)] (HTerm.base (Term.jump 415))

private noncomputable def b_0_499 : HBlock :=
  HBlock.mk 415 [] [] (HTerm.base (Term.jump 416))

private noncomputable def b_0_500 : HBlock :=
  HBlock.mk 416 [] [] (HTerm.base (Term.jump 417))

private noncomputable def b_0_501 : HBlock :=
  HBlock.mk 417 [] [] (HTerm.base (Term.jump 418))

private noncomputable def b_0_502 : HBlock :=
  HBlock.mk 418 [] [] (HTerm.base (Term.jump 419))

private noncomputable def b_0_503 : HBlock :=
  HBlock.mk 419 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 88) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 420))

private noncomputable def b_0_504 : HBlock :=
  HBlock.mk 420 [] [] (HTerm.base (Term.jump 421))

private noncomputable def b_0_505 : HBlock :=
  HBlock.mk 421 [] [] (HTerm.base (Term.jump 422))

private noncomputable def b_0_506 : HBlock :=
  HBlock.mk 422 [] [] (HTerm.base (Term.jump 434))

private noncomputable def b_0_507 : HBlock :=
  HBlock.mk 423 [] [] (HTerm.base (Term.jump 424))

private noncomputable def b_0_508 : HBlock :=
  HBlock.mk 424 [] [] (HTerm.base (Term.jump 425))

private noncomputable def b_0_509 : HBlock :=
  HBlock.mk 425 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 29]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_510 : HBlock :=
  HBlock.mk 426 [] [HStmt.mk [(173, Ty.int 256)] (HInst.extractConst (Operand.var 172) 0), HStmt.mk [(174, Ty.int 256)] (HInst.extractConst (Operand.var 172) 1)] (HTerm.base (Term.jump 428))

private noncomputable def b_0_511 : HBlock :=
  HBlock.mk 427 [] [] (HTerm.base (Term.jump 423))

private noncomputable def b_0_512 : HBlock :=
  HBlock.mk 428 [] [HStmt.mk [(175, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 173), AggArg.op (Operand.var 174)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 29) (Operand.var 175))] (HTerm.base (Term.jump 427))

private noncomputable def b_0_513 : HBlock :=
  HBlock.mk 429 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 30]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_514 : HBlock :=
  HBlock.mk 430 [] [HStmt.mk [(57, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 56), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 30) (Operand.var 57))] (HTerm.base (Term.jump 429))

private noncomputable def b_0_515 : HBlock :=
  HBlock.mk 431 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 31]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_516 : HBlock :=
  HBlock.mk 432 [] [HStmt.mk [(76, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 75), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 31) (Operand.var 76))] (HTerm.base (Term.jump 431))

private noncomputable def b_0_517 : HBlock :=
  HBlock.mk 433 [] [HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 32]))] (HTerm.base Term.unreachable)

private noncomputable def b_0_518 : HBlock :=
  HBlock.mk 434 [] [HStmt.mk [(89, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(90, Ty.int 256)] (HInst.extractConst (Operand.var 77) 1)] (HTerm.base (Term.jump 436))

private noncomputable def b_0_519 : HBlock :=
  HBlock.mk 435 [] [] (HTerm.base (Term.jump 433))

private noncomputable def b_0_520 : HBlock :=
  HBlock.mk 436 [] [HStmt.mk [(91, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 89), AggArg.op (Operand.var 90)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 32) (Operand.var 91))] (HTerm.base (Term.jump 435))

private noncomputable def b_0_521 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.jump 5))

private noncomputable def b_0_522 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.jump 9))

private noncomputable def b_0_523 : HBlock :=
  HBlock.mk 18 [] [] (HTerm.base (Term.jump 19))

private noncomputable def b_0_524 : HBlock :=
  HBlock.mk 6 [] [HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 7) 7 8))

private noncomputable def b_0_525 : HBlock :=
  HBlock.mk 9 [] [HStmt.mk [(10, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 0))), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 10) (Ty.int 256)))] (HTerm.base (Term.jump 10))

private noncomputable def b_0_526 : HBlock :=
  HBlock.mk 10 [] [HStmt.mk [(12, Ty.struct "layout_5")] (HInst.aggMake (Ty.struct "layout_5") [AggArg.op (Operand.var 11), AggArg.op (Operand.var 0), AggArg.op (Operand.var 0)])] (HTerm.base (Term.jump 2))

private noncomputable def b_0_527 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 3) 2 3))

private noncomputable def b_0_528 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_529 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.ret [Operand.var 0]))

private noncomputable def b_0_530 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(5, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 0) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 5) 2 5))

private noncomputable def b_0_531 : HBlock :=
  HBlock.mk 2 [] [HStmt.mk [] (HInst.base (Inst.call "decode_error" []))] (HTerm.base Term.unreachable)

private noncomputable def b_0_532 : HBlock :=
  HBlock.mk 4 [] [HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 0) (Operand.var 1)))] (HTerm.base (Term.ret [Operand.var 8]))

private noncomputable def b_0_533 : HBlock :=
  HBlock.mk 5 [] [HStmt.mk [(12, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 2) (Operand.var 0))), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 12)))] (HTerm.base (Term.br (Operand.var 13) 2 3))

private noncomputable def b_0_534 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.var 0))), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 6)))] (HTerm.base (Term.br (Operand.var 7) 2 3))

private noncomputable def b_0_535 : HBlock :=
  HBlock.mk 4 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 0) (Operand.var 1)))] (HTerm.base (Term.ret [Operand.var 10]))

private noncomputable def b_0_536 : HBlock :=
  HBlock.mk 0 [] [HStmt.mk [(0, Ty.objRef (Ty.struct "layout_1"))] (HInst.objAlloc (Ty.struct "layout_1"))] (HTerm.base (Term.jump 1))

private noncomputable def b_0_537 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 2) (Operand.imm 256 0))), HStmt.mk [(4, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 3)))] (HTerm.base (Term.br (Operand.var 4) 2 3))

private noncomputable def b_0_538 : HBlock :=
  HBlock.mk 3 [] [HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.symSize ".")), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 6) (Operand.var 5)))] (HTerm.base (Term.br (Operand.var 7) 4 5))

private noncomputable def b_0_539 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_540 : HBlock :=
  HBlock.mk 5 [] [HStmt.mk [(10, Ty.int 256), (11, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 6) (Operand.var 5)))] (HTerm.base (Term.br (Operand.var 11) 6 7))

private noncomputable def b_0_541 : HBlock :=
  HBlock.mk 6 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17))

private noncomputable def b_0_542 : HBlock :=
  HBlock.mk 8 [] [HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.var 25))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 28) (Operand.var 24) (Ty.int 256)))] (HTerm.base (Term.ret [Operand.var 21]))

private noncomputable def b_0_543 : HBlock :=
  HBlock.mk 1 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 2 3))

private noncomputable def b_0_544 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(3, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0)] (HTerm.base (Term.ret [Operand.var 3]))

private noncomputable def b_0_545 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(5, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(6, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 5)))] (HTerm.base (Term.br (Operand.var 6) 2 3))

private noncomputable def b_0_546 : HBlock :=
  HBlock.mk 1 [] [HStmt.mk [(5, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 2) (Operand.imm 256 0))), HStmt.mk [(6, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 5)))] (HTerm.base (Term.br (Operand.var 6) 2 3))

private noncomputable def b_0_547 : HBlock :=
  HBlock.mk 4 [] [] (HTerm.base (Term.ret []))

private noncomputable def b_0_548 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))

private noncomputable def b_0_549 : HBlock :=
  HBlock.mk 7 [] [] (HTerm.base (Term.jump 4))

private noncomputable def b_0_550 : HBlock :=
  HBlock.mk 2 [] [] (HTerm.base (Term.jump 6))

private noncomputable def b_0_551 : HBlock :=
  HBlock.mk 10 [] [] (HTerm.base (Term.jump 11))

private noncomputable def b_0_552 : HBlock :=
  HBlock.mk 5 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65))

private noncomputable def b_0_553 : HBlock :=
  HBlock.mk 21 [] [] (HTerm.base (Term.jump 22))

private noncomputable def b_0_554 : HBlock :=
  HBlock.mk 25 [] [] (HTerm.base (Term.jump 26))

private noncomputable def b_0_555 : HBlock :=
  HBlock.mk 26 [] [] (HTerm.base (Term.jump 27))

private noncomputable def b_0_556 : HBlock :=
  HBlock.mk 35 [] [] (HTerm.base (Term.jump 36))

private noncomputable def b_0_557 : HBlock :=
  HBlock.mk 37 [] [] (HTerm.base (Term.jump 38))

private noncomputable def b_0_558 : HBlock :=
  HBlock.mk 44 [] [] (HTerm.base (Term.jump 45))

private noncomputable def b_0_559 : HBlock :=
  HBlock.mk 45 [] [] (HTerm.base (Term.jump 46))

private noncomputable def b_0_560 : HBlock :=
  HBlock.mk 48 [] [] (HTerm.base (Term.jump 49))

private noncomputable def b_0_561 : HBlock :=
  HBlock.mk 20 [] [] (HTerm.base (Term.jump 21))

private noncomputable def b_0_562 : HBlock :=
  HBlock.mk 32 [] [] (HTerm.base (Term.jump 33))

private noncomputable def b_0_563 : HBlock :=
  HBlock.mk 34 [] [] (HTerm.base (Term.jump 35))

private noncomputable def b_0_564 : HBlock :=
  HBlock.mk 17 [] [] (HTerm.base (Term.jump 18))

noncomputable def mfn_1 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_0, b_0_1, b_0_2, b_0_3, b_0_4, HBlock.mk 8 [] [HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 17]))] (HTerm.returnWord (Operand.var 18))]

noncomputable def mfn_2 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_0, b_0_1, b_0_2, b_0_3, b_0_4, HBlock.mk 8 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 17]))] (HTerm.returnWord (Operand.var 18))]

noncomputable def mfn_5 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_0, b_0_1, b_0_2, b_0_3, b_0_4, b_0_5]

noncomputable def mfn_6 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_0, b_0_6, b_0_2, b_0_7, b_0_3, b_0_4, b_0_5]

noncomputable def mfn_7 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_0, b_0_6, b_0_2, b_0_8]

noncomputable def mfn_8 : HFunc :=
  HFunc.mk "abi_single_root_size" [(0, Ty.int 256)] [Ty.int 256] [HBlock.mk 0 [] [] (HTerm.base (Term.ret [Operand.imm 256 32]))]

noncomputable def mfn_9 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 11])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.returnWord (Operand.var 28))]

noncomputable def mfn_10 : HFunc :=
  HFunc.mk "decode_from_bounded__g52b8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_11, b_0_4, HBlock.mk 9 [] [HStmt.mk [(14, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(15, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 14)), HStmt.mk [(16, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.var 1))), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 16]))] (HTerm.base (Term.ret [Operand.var 17])), b_0_12]

noncomputable def mfn_11 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 0) (Ty.int 64)))] (HTerm.base (Term.ret [Operand.var 22]))]

noncomputable def mfn_12 : HFunc :=
  HFunc.mk "impl_MemBuffer__new" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_13, b_0_14, HBlock.mk 9 [] [HStmt.mk [(10, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 0))), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 10) (Ty.int 256))), HStmt.mk [(12, Ty.struct "layout_5")] (HInst.aggMake (Ty.struct "layout_5") [AggArg.op (Operand.var 11), AggArg.op (Operand.var 0), AggArg.op (Operand.var 0)]), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 11) (Operand.var 0)))] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_14 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(205, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 11) (Ty.int 64))), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.returnWord (Operand.var 28))]

noncomputable def mfn_15 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 10) (Ty.int 64)))] (HTerm.base (Term.ret [Operand.var 22]))]

noncomputable def mfn_16 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 11])), HStmt.mk [(181, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 19) (Ty.int 256))), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.returnWord (Operand.var 28))]

noncomputable def mfn_17 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 10) (Ty.int 64)))] (HTerm.base (Term.ret [Operand.var 22]))]

noncomputable def mfn_19 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 11))), HStmt.mk [(179, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.imm 64 0) (Ty.int 256))), HStmt.mk [(180, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0))), HStmt.mk [(178, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 11) (Operand.imm 256 0))), HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 178])), HStmt.mk [(181, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 19) (Ty.int 256))), HStmt.mk [(182, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0))), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.returnWord (Operand.var 28))]

noncomputable def mfn_20 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(25, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 24) (Operand.imm 256 0))), HStmt.mk [(26, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 25))), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 10) (Ty.int 64)))] (HTerm.base (Term.ret [Operand.var 22]))]

noncomputable def mfn_22 : HFunc :=
  HFunc.mk "abi_single_root_size" [(0, Ty.int 256)] [Ty.int 256] [HBlock.mk 0 [] [] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [] (HTerm.base (Term.ret [Operand.imm 256 32]))]

noncomputable def mfn_23 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 11))), HStmt.mk [(179, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.imm 64 0) (Ty.int 256))), HStmt.mk [(180, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0)))] (HTerm.base (Term.jump 18)), HBlock.mk 18 [] [HStmt.mk [(178, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 11) (Operand.imm 256 0)))] (HTerm.base (Term.jump 21)), b_0_15, HBlock.mk 4 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(28, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8])), HStmt.mk [(29, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(30, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(31, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4")), HStmt.mk [(32, Ty.objRef (Ty.struct "layout_4"))] (HInst.objAlloc (Ty.struct "layout_4"))] (HTerm.base (Term.jump 51)), HBlock.mk 51 [] [] (HTerm.base (Term.jump 282)), b_0_16]

noncomputable def mfn_24 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(25, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 24) (Operand.imm 256 0))), HStmt.mk [(26, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 25)))] (HTerm.base (Term.jump 3)), b_0_17, HBlock.mk 4 [] [] (HTerm.base (Term.ret [Operand.var 22]))]

noncomputable def mfn_26 : HFunc :=
  HFunc.mk "abi_single_root_size" [(0, Ty.int 256)] [Ty.int 256] [HBlock.mk 0 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 8 2)), HBlock.mk 8 [] [HStmt.mk [(5, Ty.int 256), (6, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.imm 256 32) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 6) 11 2)), b_0_18, HBlock.mk 2 [Phi.mk 9 (Ty.int 256) [(Operand.var 5, 8), (Operand.imm 256 32, 0)]] [] (HTerm.base (Term.ret [Operand.var 9]))]

noncomputable def mfn_27 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_9, b_0_10, HBlock.mk 3 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 11))), HStmt.mk [(179, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.imm 64 0) (Ty.int 256))), HStmt.mk [(180, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 13) 4 18)), b_0_19, b_0_20, b_0_15, b_0_21, b_0_22, HBlock.mk 54 [] [HStmt.mk [(183, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.imm 1 0) 72 110)), HBlock.mk 72 [] [HStmt.mk [(94, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 94) 0), HStmt.mk [(98, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(184, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(185, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 184)))] (HTerm.base (Term.br (Operand.var 98) 87 89)), b_0_23, b_0_24, b_0_25, b_0_26, b_0_27, b_0_28, HBlock.mk 132 [] [HStmt.mk [(114, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 32))), HStmt.mk [(116, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 32))), HStmt.mk [(186, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.var 116))), HStmt.mk [(187, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 106))), HStmt.mk [(192, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 106)))] (HTerm.base (Term.br (Operand.imm 1 0) 167 247)), b_0_29, HBlock.mk 160 [] [HStmt.mk [(127, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 127) (Operand.var 186) (Ty.int 256))), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 131) 180 189)), b_0_30, b_0_31, HBlock.mk 189 [] [HStmt.mk [(133, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 116) (Operand.imm 256 0))), HStmt.mk [(134, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 133))), HStmt.mk [(188, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 114) (Operand.imm 256 0))), HStmt.mk [(189, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(190, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(191, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 190)))] (HTerm.base (Term.br (Operand.var 134) 180 201)), HBlock.mk 201 [] [HStmt.mk [(144, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 188) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 144) (Operand.var 28) (Ty.int 256))), HStmt.mk [(148, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 116)))] (HTerm.base (Term.br (Operand.var 148) 222 224)), b_0_32, b_0_33, b_0_34, HBlock.mk 247 [] [HStmt.mk [(157, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 106) (Operand.imm 256 0))), HStmt.mk [(158, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 157))), HStmt.mk [(193, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 109) (Operand.imm 256 0))), HStmt.mk [(194, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(195, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(196, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 195)))] (HTerm.base (Term.br (Operand.var 158) 238 259)), HBlock.mk 259 [] [HStmt.mk [(168, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 193) (Operand.imm 256 0))), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 168) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278)), b_0_35, b_0_16, HBlock.mk 283 [] [HStmt.mk [(197, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.imm 1 0) 293 336)), HBlock.mk 293 [] [HStmt.mk [(39, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 39) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 40) (Operand.imm 256 32))), HStmt.mk [(47, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(198, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(199, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 198)))] (HTerm.base (Term.br (Operand.var 47) 314 316))] ++ [b_0_36, b_0_37, HBlock.mk 336 [] [HStmt.mk [(200, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 64) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.imm 1 1) 346 389)), HBlock.mk 346 [] [HStmt.mk [(60, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 60) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 61) (Operand.imm 256 64))), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(201, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(202, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 201)))] (HTerm.base (Term.br (Operand.var 67) 367 369)), b_0_38, b_0_39, HBlock.mk 389 [] [HStmt.mk [(77, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(81, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.imm 256 32))), HStmt.mk [(203, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 32) (Operand.imm 256 0))), HStmt.mk [(204, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 203)))] (HTerm.base (Term.br (Operand.var 81) 404 406)), b_0_40, b_0_41])

noncomputable def mfn_28 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [HBlock.mk 0 [] [HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(25, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 24) (Operand.imm 256 0))), HStmt.mk [(26, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 25)))] (HTerm.base (Term.br (Operand.imm 1 0) 13 3)), HBlock.mk 13 [] [HStmt.mk [(21, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 24) (Ty.int 64)))] (HTerm.base (Term.jump 4)), b_0_17, b_0_42]

noncomputable def mfn_29 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_9, b_0_10, b_0_43, b_0_19, b_0_44, b_0_20, HBlock.mk 21 [] [HStmt.mk [(19, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 178]))] (HTerm.base (Term.jump 19)), b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_50, b_0_23, b_0_24, b_0_51, b_0_25, b_0_26, b_0_27, b_0_28, b_0_52, b_0_53, b_0_29, b_0_54, b_0_30, b_0_31, b_0_55, b_0_56, b_0_57, b_0_58] ++ [b_0_59, b_0_32, b_0_33, b_0_60, b_0_34, b_0_61, b_0_62, b_0_63, b_0_64, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_69, b_0_36, b_0_37, b_0_70, b_0_71, b_0_72, b_0_73, b_0_74, b_0_38, b_0_39, b_0_75, b_0_76, b_0_40, b_0_41, b_0_77])

noncomputable def mfn_30 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_78, HBlock.mk 10 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 13) (Operand.imm 256 0))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 14)))] (HTerm.base (Term.br (Operand.var 23) 13 11)), b_0_79, b_0_80, b_0_17, b_0_42]

noncomputable def mfn_33 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_9, b_0_10, b_0_43, HBlock.mk 18 [] [HStmt.mk [(178, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 11) (Operand.imm 256 0))), HStmt.mk [(15, Ty.int 256), (16, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 11) (Operand.imm 256 0)))] (HTerm.base (Term.br (Operand.var 16) 20 21)), b_0_44, b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_50, b_0_23, b_0_24, b_0_51, b_0_25, b_0_26, b_0_27, b_0_28, b_0_52, b_0_53, b_0_29, b_0_54, b_0_30, b_0_31, b_0_55, b_0_56, b_0_57, b_0_58] ++ [b_0_59, b_0_32, b_0_33, b_0_60, b_0_34, b_0_61, b_0_62, b_0_63, b_0_64, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_69, b_0_36, b_0_37, b_0_70, b_0_71, b_0_72, b_0_73, b_0_74, b_0_38, b_0_39, b_0_75, b_0_76, b_0_40, b_0_41, b_0_77])

noncomputable def mfn_34 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_9, b_0_10, b_0_43, b_0_82, b_0_44, b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_50, b_0_23, b_0_24, b_0_51, b_0_25, b_0_26, b_0_27, b_0_28, b_0_52, b_0_53, b_0_29, b_0_54, b_0_30, b_0_31, b_0_55, b_0_56, b_0_57, b_0_58] ++ [b_0_59, b_0_32, b_0_33, b_0_60, b_0_34, b_0_61, b_0_62, b_0_63, b_0_64, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_69, b_0_36, b_0_37, b_0_70, b_0_71, b_0_72, b_0_73, b_0_74, b_0_38, b_0_39, b_0_75, b_0_76, b_0_40, b_0_41, b_0_77])

noncomputable def mfn_38 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_9, b_0_10, b_0_83, b_0_82, b_0_44, b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_84, b_0_23, b_0_85, b_0_51, b_0_25, b_0_26, b_0_86, b_0_28, b_0_87, b_0_53, b_0_29, b_0_88, b_0_30, b_0_31, b_0_89, b_0_56, b_0_57, b_0_90] ++ [b_0_59, b_0_32, b_0_91, b_0_60, b_0_34, b_0_92, b_0_62, b_0_63, b_0_93, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_94, b_0_36, b_0_95, b_0_70, b_0_71, b_0_72, b_0_73, b_0_96, b_0_38, b_0_97, b_0_75, b_0_98, b_0_40, b_0_99, b_0_77])

noncomputable def mfn_39 : HFunc :=
  HFunc.mk "decode_from_bounded__g52b8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_11, b_0_4, HBlock.mk 9 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.imm 256 32))), HStmt.mk [(14, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(15, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 14)), HStmt.mk [(16, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.var 1))), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 16]))] (HTerm.base (Term.ret [Operand.var 17])), b_0_12]

noncomputable def mfn_43 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(176, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 1))), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 1) (Operand.imm 256 0))), HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 3) 2 3)), b_0_10, b_0_83, b_0_82, HBlock.mk 19 [Phi.mk 21 (Ty.int 64) [(Operand.imm 64 0, 3), (Operand.var 19, 21)]] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 21) (Ty.int 256))), HStmt.mk [(177, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.imm 256 0) (Operand.imm 256 0))), HStmt.mk [(24, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 23)))] (HTerm.base (Term.br (Operand.var 24) 26 4)), b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_84, b_0_23, b_0_85, b_0_51, b_0_25, b_0_26, b_0_86, b_0_28, b_0_87, b_0_53, b_0_29, b_0_88, b_0_30, b_0_31, b_0_89, b_0_56, b_0_57, b_0_90] ++ [b_0_59, b_0_32, b_0_91, b_0_60, b_0_34, b_0_92, b_0_62, b_0_63, b_0_93, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_94, b_0_36, b_0_95, b_0_70, b_0_71, b_0_72, b_0_73, b_0_96, b_0_38, b_0_97, b_0_75, b_0_98, b_0_40, b_0_99, b_0_77])

noncomputable def mfn_44 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(176, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 1))), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 1) (Operand.imm 256 0))), HStmt.mk [(3, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 176) 3 2)), b_0_10, b_0_83, b_0_82, HBlock.mk 19 [Phi.mk 21 (Ty.int 64) [(Operand.imm 64 0, 3), (Operand.var 19, 21)]] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.cast CastOp.zext (Operand.var 21) (Ty.int 256))), HStmt.mk [(177, Ty.int 1)] (HInst.base (Inst.isZero (Operand.imm 256 0))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.imm 256 0) (Operand.imm 256 0))), HStmt.mk [(24, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 23)))] (HTerm.base (Term.br (Operand.var 177) 4 26)), b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_84, b_0_23, b_0_85, b_0_51, b_0_25, b_0_26, b_0_86, b_0_28, b_0_87, b_0_53, b_0_29, b_0_88, b_0_30, b_0_31, b_0_89, b_0_56, b_0_57, b_0_90] ++ [b_0_59, b_0_32, b_0_91, b_0_60, b_0_34, b_0_92, b_0_62, b_0_63, b_0_93, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_94, b_0_36, b_0_95, b_0_70, b_0_71, b_0_72, b_0_73, b_0_96, b_0_38, b_0_97, b_0_75, b_0_98, b_0_40, b_0_99, b_0_77])

noncomputable def mfn_45 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_100, b_0_10, b_0_83, b_0_82, b_0_101, b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, b_0_84, b_0_23, b_0_85, b_0_51, b_0_25, b_0_26, b_0_86, b_0_28, b_0_87, b_0_53, b_0_29, b_0_88, b_0_30, b_0_31, b_0_89, b_0_56, b_0_57, b_0_90] ++ [b_0_59, b_0_32, b_0_91, b_0_60, b_0_34, b_0_92, b_0_62, b_0_63, b_0_93, b_0_65, b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, b_0_94, b_0_36, b_0_95, b_0_70, b_0_71, b_0_72, b_0_73, b_0_96, b_0_38, b_0_97, b_0_75, b_0_98, b_0_40, b_0_99, b_0_77])

noncomputable def mfn_46 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_78, HBlock.mk 10 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 13) (Operand.imm 256 0))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 14))), HStmt.mk [(15, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 14) (Operand.imm 256 0))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 16) 11 13)), b_0_79, b_0_80, b_0_17, b_0_42]

noncomputable def mfn_47 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_78, HBlock.mk 10 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 13) (Operand.imm 256 0))), HStmt.mk [(23, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 14))), HStmt.mk [(15, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 14) (Operand.imm 256 0))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 23) 13 11)), b_0_79, b_0_80, b_0_17, b_0_42]

noncomputable def mfn_48 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_78, HBlock.mk 10 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 13) (Operand.imm 256 0))), HStmt.mk [(15, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 14) (Operand.imm 256 0))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 16) 11 13)), b_0_79, b_0_80, b_0_17, b_0_42]

noncomputable def mfn_50 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ([b_0_100, b_0_10, HBlock.mk 3 [] [HStmt.mk [(4, Ty.objRef (Ty.struct "layout_3"))] (HInst.objAlloc (Ty.struct "layout_3")), HStmt.mk [(10, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)]), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(12, Ty.int 256)] (HInst.extractConst (Operand.var 10) 0), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 12) (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 13) 19 18)), b_0_102, b_0_101, b_0_20, b_0_81, b_0_45, b_0_46, b_0_21, b_0_22, b_0_47, b_0_48, b_0_49, HBlock.mk 72 [] [HStmt.mk [(94, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(95, Ty.int 256)] (HInst.extractConst (Operand.var 94) 0), HStmt.mk [(96, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 95), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(97, Ty.int 256)] (HInst.extractConst (Operand.var 96) 1), HStmt.mk [(98, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 97)))] (HTerm.base (Term.br (Operand.var 98) 87 96)), b_0_23, HBlock.mk 89 [] [HStmt.mk [(102, Ty.int 256)] (HInst.extractConst (Operand.var 96) 0), HStmt.mk [(103, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 102) (Operand.imm 256 0))), HStmt.mk [(104, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 103), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(105, Ty.int 256)] (HInst.extractConst (Operand.var 104) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 105) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278)), HBlock.mk 96 [] [HStmt.mk [(99, Ty.int 256)] (HInst.extractConst (Operand.var 96) 1), HStmt.mk [(100, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 99) (Operand.imm 256 0))), HStmt.mk [(101, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 100)))] (HTerm.base (Term.br (Operand.var 101) 87 89)), b_0_25, b_0_26, HBlock.mk 119 [] [HStmt.mk [(108, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 106])), HStmt.mk [(109, Ty.int 256)] (HInst.extractConst (Operand.var 108) 0), HStmt.mk [(110, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 109), AggArg.op (Operand.var 106)]), HStmt.mk [(111, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(112, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 111)))] (HTerm.base (Term.br (Operand.var 112) 130 132)), b_0_28, HBlock.mk 132 [] [HStmt.mk [(113, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0), HStmt.mk [(114, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 113) (Operand.imm 256 32))), HStmt.mk [(115, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(116, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 115) (Operand.imm 256 32))), HStmt.mk [(117, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 114), AggArg.op (Operand.var 116)])] (HTerm.base (Term.br (Operand.imm 1 0) 147 235)), HBlock.mk 147 [] [HStmt.mk [(118, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(119, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(120, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 118) (Operand.var 119))), HStmt.mk [(121, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(122, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 121)))] (HTerm.base (Term.br (Operand.var 122) 158 167)), b_0_29, HBlock.mk 160 [] [HStmt.mk [(126, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0), HStmt.mk [(127, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 126) (Operand.imm 256 0))), HStmt.mk [(128, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 127), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(129, Ty.int 256)] (HInst.extractConst (Operand.var 128) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 129) (Operand.var 120) (Ty.int 256))), HStmt.mk [(130, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(131, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 130)))] (HTerm.base (Term.br (Operand.var 131) 180 189)), HBlock.mk 167 [] [HStmt.mk [(123, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(124, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 123) (Operand.imm 256 0))), HStmt.mk [(125, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 124)))] (HTerm.base (Term.br (Operand.var 125) 158 160)), b_0_31, HBlock.mk 182 [] [HStmt.mk [(135, Ty.int 256)] (HInst.extractConst (Operand.var 117) 0), HStmt.mk [(136, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 135) (Operand.imm 256 0))), HStmt.mk [(137, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 136), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(138, Ty.int 256)] (HInst.extractConst (Operand.var 137) 1), HStmt.mk [(139, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 138)))] (HTerm.base (Term.br (Operand.var 139) 199 208)), HBlock.mk 189 [] [HStmt.mk [(132, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(133, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 132) (Operand.imm 256 0))), HStmt.mk [(134, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 133)))] (HTerm.base (Term.br (Operand.var 134) 180 182)), b_0_57, HBlock.mk 201 [] [HStmt.mk [(143, Ty.int 256)] (HInst.extractConst (Operand.var 137) 0), HStmt.mk [(144, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 143) (Operand.imm 256 0))), HStmt.mk [(145, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 144), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(146, Ty.int 256)] (HInst.extractConst (Operand.var 145) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 146) (Operand.var 28) (Ty.int 256))), HStmt.mk [(147, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(148, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 147)))] (HTerm.base (Term.br (Operand.var 148) 222 224))] ++ [HBlock.mk 208 [] [HStmt.mk [(140, Ty.int 256)] (HInst.extractConst (Operand.var 137) 1), HStmt.mk [(141, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 140) (Operand.imm 256 0))), HStmt.mk [(142, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 141)))] (HTerm.base (Term.br (Operand.var 142) 199 201)), b_0_32, HBlock.mk 224 [] [HStmt.mk [(149, Ty.int 256)] (HInst.extractConst (Operand.var 117) 0), HStmt.mk [(150, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 149) (Operand.imm 256 32))), HStmt.mk [(151, Ty.int 256)] (HInst.extractConst (Operand.var 117) 1), HStmt.mk [(152, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 151) (Operand.imm 256 32))), HStmt.mk [(153, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 150), AggArg.op (Operand.var 152)])] (HTerm.base (Term.jump 278)), HBlock.mk 235 [] [HStmt.mk [(154, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(155, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 154)))] (HTerm.base (Term.br (Operand.var 155) 238 247)), b_0_34, HBlock.mk 240 [] [HStmt.mk [(159, Ty.int 256)] (HInst.extractConst (Operand.var 110) 0), HStmt.mk [(160, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 159) (Operand.imm 256 0))), HStmt.mk [(161, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 160), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(162, Ty.int 256)] (HInst.extractConst (Operand.var 161) 1), HStmt.mk [(163, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 162)))] (HTerm.base (Term.br (Operand.var 163) 257 266)), HBlock.mk 247 [] [HStmt.mk [(156, Ty.int 256)] (HInst.extractConst (Operand.var 110) 1), HStmt.mk [(157, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 156) (Operand.imm 256 0))), HStmt.mk [(158, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 157)))] (HTerm.base (Term.br (Operand.var 158) 238 240)), b_0_63, HBlock.mk 259 [] [HStmt.mk [(167, Ty.int 256)] (HInst.extractConst (Operand.var 161) 0), HStmt.mk [(168, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 167) (Operand.imm 256 0))), HStmt.mk [(169, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 168), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(170, Ty.int 256)] (HInst.extractConst (Operand.var 169) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 170) (Operand.var 28) (Ty.int 256)))] (HTerm.base (Term.jump 278)), HBlock.mk 266 [] [HStmt.mk [(164, Ty.int 256)] (HInst.extractConst (Operand.var 161) 1), HStmt.mk [(165, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 164) (Operand.imm 256 0))), HStmt.mk [(166, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 165)))] (HTerm.base (Term.br (Operand.var 166) 257 259)), b_0_35, b_0_16, b_0_66, b_0_67, b_0_68, HBlock.mk 293 [] [HStmt.mk [(39, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 39) (Ty.int 256))), HStmt.mk [(41, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 40)]), HStmt.mk [(42, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 42) (Operand.imm 256 32))), HStmt.mk [(43, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0), HStmt.mk [(44, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 43), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(46, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(47, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 46)))] (HTerm.base (Term.br (Operand.var 47) 314 323)), b_0_36, HBlock.mk 316 [] [HStmt.mk [(52, Ty.int 256)] (HInst.extractConst (Operand.var 44) 0), HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 52) (Operand.imm 256 0))), HStmt.mk [(54, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 53), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(55, Ty.int 256)] (HInst.extractConst (Operand.var 54) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 55) (Operand.var 28) (Ty.int 256))), HStmt.mk [(56, Ty.int 256)] (HInst.extractConst (Operand.var 41) 0), HStmt.mk [(57, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 56), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 30) (Operand.var 57)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 30]))] (HTerm.base Term.unreachable), HBlock.mk 323 [] [HStmt.mk [(48, Ty.int 256)] (HInst.extractConst (Operand.var 44) 1), HStmt.mk [(49, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 48) (Operand.imm 256 0))), HStmt.mk [(50, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 49)))] (HTerm.base (Term.br (Operand.var 50) 314 316)), b_0_71, b_0_72, b_0_73, HBlock.mk 346 [] [HStmt.mk [(60, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 64))), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 60) (Ty.int 256))), HStmt.mk [(62, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 61)]), HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 63) (Operand.imm 256 64))), HStmt.mk [(64, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0), HStmt.mk [(65, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 64), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(66, Ty.int 256)] (HInst.extractConst (Operand.var 65) 1), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 66)))] (HTerm.base (Term.br (Operand.var 67) 367 376)), b_0_38, HBlock.mk 369 [] [HStmt.mk [(71, Ty.int 256)] (HInst.extractConst (Operand.var 65) 0), HStmt.mk [(72, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 71) (Operand.imm 256 0))), HStmt.mk [(73, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 72), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(74, Ty.int 256)] (HInst.extractConst (Operand.var 73) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 74) (Operand.var 28) (Ty.int 256))), HStmt.mk [(75, Ty.int 256)] (HInst.extractConst (Operand.var 62) 0), HStmt.mk [(76, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 75), AggArg.op (Operand.imm 256 32)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 31) (Operand.var 76)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 31]))] (HTerm.base Term.unreachable), HBlock.mk 376 [] [HStmt.mk [(68, Ty.int 256)] (HInst.extractConst (Operand.var 65) 1), HStmt.mk [(69, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 68) (Operand.imm 256 0))), HStmt.mk [(70, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 69)))] (HTerm.base (Term.br (Operand.var 70) 367 369)), HBlock.mk 389 [] [HStmt.mk [(77, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32])), HStmt.mk [(78, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(79, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 78), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(80, Ty.int 256)] (HInst.extractConst (Operand.var 79) 1), HStmt.mk [(81, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 80)))] (HTerm.base (Term.br (Operand.var 81) 404 413)), b_0_40, HBlock.mk 406 [] [HStmt.mk [(85, Ty.int 256)] (HInst.extractConst (Operand.var 79) 0), HStmt.mk [(86, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 85) (Operand.imm 256 0))), HStmt.mk [(87, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 86), AggArg.op (Operand.imm 256 32)]), HStmt.mk [(88, Ty.int 256)] (HInst.extractConst (Operand.var 87) 0), HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 88) (Operand.var 28) (Ty.int 256))), HStmt.mk [(89, Ty.int 256)] (HInst.extractConst (Operand.var 77) 0), HStmt.mk [(90, Ty.int 256)] (HInst.extractConst (Operand.var 77) 1), HStmt.mk [(91, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 89), AggArg.op (Operand.var 90)]), HStmt.mk [] (HInst.objStore (Ty.struct "layout_4") (Operand.var 32) (Operand.var 91)), HStmt.mk [] (HInst.base (Inst.call "return_data" [Operand.var 32]))] (HTerm.base Term.unreachable), HBlock.mk 413 [] [HStmt.mk [(82, Ty.int 256)] (HInst.extractConst (Operand.var 79) 1), HStmt.mk [(83, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 82) (Operand.imm 256 0))), HStmt.mk [(84, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 83)))] (HTerm.base (Term.br (Operand.var 84) 404 406))])

noncomputable def mfn_51 : HFunc :=
  HFunc.mk "impl_MemBuffer__new" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_13, b_0_14, HBlock.mk 9 [] [HStmt.mk [(10, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.var 0))), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 10) (Ty.int 256))), HStmt.mk [(12, Ty.struct "layout_5")] (HInst.aggMake (Ty.struct "layout_5") [AggArg.op (Operand.var 11), AggArg.op (Operand.var 0), AggArg.op (Operand.var 0)]), HStmt.mk [(4, Ty.int 256)] (HInst.extractConst (Operand.var 12) 0), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 4) (Operand.var 0)))] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_53 : HFunc :=
  HFunc.mk "contract_runtime_root_FeCodeScalar" [] [] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 1) (Operand.imm 256 4)))] (HTerm.base (Term.br (Operand.var 2) 3 2)), b_0_6, b_0_2, b_0_8]

noncomputable def mfn_54 : HFunc :=
  HFunc.mk "abi_single_root_size" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_104, b_0_105, b_0_106, b_0_107, b_0_108, HBlock.mk 7 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 8 9)), HBlock.mk 8 [] [HStmt.mk [(5, Ty.int 256), (6, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.uaddo (Operand.imm 256 32) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 6) 11 12)), b_0_109, b_0_110, b_0_18, HBlock.mk 12 [] [] (HTerm.base (Term.jump 2)), HBlock.mk 2 [Phi.mk 9 (Ty.int 256) [(Operand.var 5, 12), (Operand.imm 256 32, 10)]] [] (HTerm.base (Term.ret [Operand.var 9]))]

noncomputable def mfn_55 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ((([b_0_103, b_0_111, b_0_10, b_0_112, b_0_107, b_0_108, b_0_113, b_0_114, b_0_109, b_0_115, b_0_116, b_0_117, b_0_118, b_0_119, b_0_120, b_0_121, b_0_122, b_0_102, b_0_123, b_0_20, b_0_81, b_0_124, b_0_125, b_0_126, b_0_127, b_0_128, b_0_129, b_0_130, b_0_131, b_0_132, b_0_133, b_0_134] ++ ([b_0_135, b_0_136, b_0_46, b_0_137, b_0_138, b_0_139, b_0_140, b_0_141, b_0_142, b_0_143, b_0_144, b_0_145, b_0_146, b_0_147, b_0_148, b_0_149, b_0_150, b_0_151, b_0_152, b_0_153, b_0_154, b_0_155, b_0_156, b_0_157, b_0_158, b_0_159, b_0_160, b_0_161, b_0_162, b_0_163, b_0_164, b_0_165] ++ [b_0_166, b_0_49, b_0_167, b_0_168, b_0_169, b_0_170, b_0_171, b_0_172, b_0_173, b_0_174, b_0_175, b_0_176, b_0_177, b_0_178, b_0_179, b_0_180, b_0_181, b_0_182, b_0_183, b_0_184, b_0_185, b_0_186, b_0_23, b_0_187, b_0_188, b_0_189, b_0_190, b_0_191, b_0_192, b_0_193, b_0_194, b_0_195])) ++ (([b_0_196, b_0_197, b_0_198, b_0_199, b_0_200, b_0_201, b_0_202, b_0_203, b_0_204, b_0_205, b_0_206, b_0_207, b_0_208, b_0_209, b_0_210, b_0_211, b_0_26, b_0_212, b_0_213, b_0_214, b_0_215, b_0_216, b_0_217, b_0_218, b_0_219, b_0_220, b_0_221, b_0_222, b_0_223, b_0_224, b_0_225, b_0_226] ++ [b_0_227, b_0_28, b_0_228, b_0_229, b_0_230, b_0_231, b_0_232, b_0_233, b_0_234, b_0_235, b_0_236, b_0_237, b_0_238, b_0_239, b_0_240, b_0_241, b_0_242, b_0_243, b_0_244, b_0_245, b_0_246, b_0_247, b_0_248, b_0_249, b_0_250, b_0_251, b_0_252, b_0_253, b_0_254, b_0_29, b_0_255, b_0_256]) ++ ([b_0_257, b_0_258, b_0_259, b_0_260, b_0_261, b_0_262, b_0_263, b_0_264, b_0_265, b_0_266, b_0_267, b_0_268, b_0_269, b_0_270, b_0_271, b_0_272, b_0_273, b_0_274, b_0_275, b_0_31, b_0_276, b_0_277, b_0_278, b_0_279, b_0_280, b_0_281, b_0_282, b_0_283, b_0_284, b_0_285, b_0_286, b_0_287] ++ [b_0_288, b_0_289, b_0_290, b_0_291, b_0_292, b_0_293, b_0_57, b_0_294, b_0_295, b_0_296, b_0_297, b_0_298, b_0_299, b_0_300, b_0_301, b_0_302, b_0_303, b_0_304, b_0_305, b_0_306, b_0_307, b_0_308, b_0_309, b_0_310, b_0_311, b_0_312, b_0_313, b_0_314, b_0_315, b_0_32, b_0_316, b_0_317]))) ++ (([b_0_318, b_0_319, b_0_320, b_0_321, b_0_322, b_0_323, b_0_324, b_0_325, b_0_326, b_0_327, b_0_328, b_0_329, b_0_330, b_0_34, b_0_331, b_0_332, b_0_333, b_0_334, b_0_335, b_0_336, b_0_337, b_0_338, b_0_339, b_0_340, b_0_341, b_0_342, b_0_343, b_0_344, b_0_345, b_0_346, b_0_347, b_0_348] ++ ([b_0_63, b_0_349, b_0_350, b_0_351, b_0_352, b_0_353, b_0_354, b_0_355, b_0_356, b_0_357, b_0_358, b_0_359, b_0_360, b_0_361, b_0_362, b_0_363, b_0_364, b_0_365, b_0_366, HBlock.mk 276 [] [] (HTerm.base (Term.jump 277)), b_0_367, b_0_368, b_0_369, b_0_370, b_0_371, b_0_16, b_0_372, b_0_373, b_0_374, b_0_375, b_0_376, b_0_377] ++ [b_0_378, b_0_379, b_0_68, b_0_380, b_0_381, b_0_382, b_0_383, b_0_384, b_0_385, b_0_386, b_0_387, b_0_388, b_0_389, b_0_390, b_0_391, b_0_392, b_0_393, b_0_394, b_0_395, b_0_396, b_0_397, b_0_398, b_0_399, b_0_400, b_0_401, b_0_36, b_0_402, b_0_403, b_0_404, b_0_405, b_0_406, b_0_407])) ++ (([b_0_408, b_0_409, b_0_410, b_0_411, b_0_412, b_0_413, b_0_414, b_0_415, b_0_416, b_0_417, b_0_418, b_0_419, b_0_420, b_0_421, b_0_422, b_0_423, b_0_424, b_0_425, b_0_426, b_0_427, b_0_428, b_0_429, b_0_430, b_0_73, b_0_431, b_0_432, b_0_433, b_0_434, b_0_435, b_0_436, b_0_437, b_0_438] ++ [b_0_439, b_0_440, b_0_441, b_0_442, b_0_443, b_0_444, b_0_445, b_0_446, b_0_447, b_0_448, b_0_449, b_0_450, b_0_451, b_0_452, b_0_38, b_0_453, b_0_454, b_0_455, b_0_456, b_0_457, b_0_458, b_0_459, b_0_460, b_0_461, b_0_462, b_0_463, b_0_464, b_0_465, b_0_466, b_0_467, b_0_468, b_0_469]) ++ ([b_0_470, b_0_471, b_0_472, b_0_473, b_0_474, b_0_475, b_0_476, b_0_477, b_0_478, b_0_479, b_0_480, b_0_481, b_0_482, b_0_483, b_0_484, b_0_485, b_0_486, b_0_487, b_0_488, b_0_40, b_0_489, b_0_490, b_0_491, b_0_492, b_0_493, b_0_494, b_0_495, b_0_496, b_0_497, b_0_498, b_0_499, b_0_500] ++ [b_0_501, b_0_502, b_0_503, b_0_504, b_0_505, b_0_506, b_0_507, b_0_508, b_0_509, b_0_510, b_0_511, b_0_512, b_0_513, b_0_514, b_0_515, b_0_516, b_0_517, b_0_518, b_0_519, b_0_520]))))

noncomputable def mfn_56 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] ((([b_0_103, b_0_111, b_0_10, b_0_112, b_0_107, b_0_108, b_0_113, b_0_114, b_0_109, b_0_115, b_0_116, b_0_117, b_0_118, b_0_119, b_0_120, b_0_121, b_0_122, b_0_102, b_0_123, b_0_20, b_0_81, b_0_124, b_0_125, b_0_126, b_0_127, b_0_128, b_0_129, b_0_130, b_0_131, b_0_132, b_0_133, b_0_134] ++ ([b_0_135, b_0_136, b_0_46, b_0_137, b_0_138, b_0_139, b_0_140, b_0_141, b_0_142, b_0_143, b_0_144, b_0_145, b_0_146, b_0_147, b_0_148, b_0_149, b_0_150, b_0_151, b_0_152, b_0_153, b_0_154, b_0_155, b_0_156, b_0_157, b_0_158, b_0_159, b_0_160, b_0_161, b_0_162, b_0_163, b_0_164, b_0_165] ++ [b_0_166, b_0_49, b_0_167, b_0_168, b_0_169, b_0_170, b_0_171, b_0_172, b_0_173, b_0_174, b_0_175, b_0_176, b_0_177, b_0_178, b_0_179, b_0_180, b_0_181, b_0_182, b_0_183, b_0_184, b_0_185, b_0_186, b_0_23, b_0_187, b_0_188, b_0_189, b_0_190, b_0_191, b_0_192, b_0_193, b_0_194, b_0_195])) ++ (([b_0_196, b_0_197, b_0_198, b_0_199, b_0_200, b_0_201, b_0_202, b_0_203, b_0_204, b_0_205, b_0_206, b_0_207, b_0_208, b_0_209, b_0_210, b_0_211, b_0_26, b_0_212, b_0_213, b_0_214, b_0_215, b_0_216, b_0_217, b_0_218, b_0_219, b_0_220, b_0_221, b_0_222, b_0_223, b_0_224, b_0_225, b_0_226] ++ [b_0_227, b_0_28, b_0_228, b_0_229, b_0_230, b_0_231, b_0_232, b_0_233, b_0_234, b_0_235, b_0_236, b_0_237, b_0_238, b_0_239, b_0_240, b_0_241, b_0_242, b_0_243, b_0_244, b_0_245, b_0_246, b_0_247, b_0_248, b_0_249, b_0_250, b_0_251, b_0_252, b_0_253, b_0_254, b_0_29, b_0_255, b_0_256]) ++ ([b_0_257, b_0_258, b_0_259, b_0_260, b_0_261, b_0_262, b_0_263, b_0_264, b_0_265, b_0_266, b_0_267, b_0_268, b_0_269, b_0_270, b_0_271, b_0_272, b_0_273, b_0_274, b_0_275, b_0_31, b_0_276, b_0_277, b_0_278, b_0_279, b_0_280, b_0_281, b_0_282, b_0_283, b_0_284, b_0_285, b_0_286, b_0_287] ++ [b_0_288, b_0_289, b_0_290, b_0_291, b_0_292, b_0_293, b_0_57, b_0_294, b_0_295, b_0_296, b_0_297, b_0_298, b_0_299, b_0_300, b_0_301, b_0_302, b_0_303, b_0_304, b_0_305, b_0_306, b_0_307, b_0_308, b_0_309, b_0_310, b_0_311, b_0_312, b_0_313, b_0_314, b_0_315, b_0_32, b_0_316, b_0_317]))) ++ (([b_0_318, b_0_319, b_0_320, b_0_321, b_0_322, b_0_323, b_0_324, b_0_325, b_0_326, b_0_327, b_0_328, b_0_329, b_0_330, b_0_34, b_0_331, b_0_332, b_0_333, b_0_334, b_0_335, b_0_336, b_0_337, b_0_338, b_0_339, b_0_340, b_0_341, b_0_342, b_0_343, b_0_344, b_0_345, b_0_346, b_0_347, b_0_348] ++ ([b_0_63, b_0_349, b_0_350, b_0_351, b_0_352, b_0_353, b_0_354, b_0_355, b_0_356, b_0_357, b_0_358, b_0_359, b_0_360, b_0_361, b_0_362, b_0_363, b_0_364, b_0_365, b_0_366, HBlock.mk 276 [Phi.mk 171 (Ty.struct "layout_4") [(Operand.var 153, 231), (Operand.var 117, 275)]] [] (HTerm.base (Term.jump 277)), b_0_367, b_0_368, b_0_369, b_0_370, b_0_371, b_0_16, b_0_372, b_0_373, b_0_374, b_0_375, b_0_376, b_0_377] ++ [b_0_378, b_0_379, b_0_68, b_0_380, b_0_381, b_0_382, b_0_383, b_0_384, b_0_385, b_0_386, b_0_387, b_0_388, b_0_389, b_0_390, b_0_391, b_0_392, b_0_393, b_0_394, b_0_395, b_0_396, b_0_397, b_0_398, b_0_399, b_0_400, b_0_401, b_0_36, b_0_402, b_0_403, b_0_404, b_0_405, b_0_406, b_0_407])) ++ (([b_0_408, b_0_409, b_0_410, b_0_411, b_0_412, b_0_413, b_0_414, b_0_415, b_0_416, b_0_417, b_0_418, b_0_419, b_0_420, b_0_421, b_0_422, b_0_423, b_0_424, b_0_425, b_0_426, b_0_427, b_0_428, b_0_429, b_0_430, b_0_73, b_0_431, b_0_432, b_0_433, b_0_434, b_0_435, b_0_436, b_0_437, b_0_438] ++ [b_0_439, b_0_440, b_0_441, b_0_442, b_0_443, b_0_444, b_0_445, b_0_446, b_0_447, b_0_448, b_0_449, b_0_450, b_0_451, b_0_452, b_0_38, b_0_453, b_0_454, b_0_455, b_0_456, b_0_457, b_0_458, b_0_459, b_0_460, b_0_461, b_0_462, b_0_463, b_0_464, b_0_465, b_0_466, b_0_467, b_0_468, b_0_469]) ++ ([b_0_470, b_0_471, b_0_472, b_0_473, b_0_474, b_0_475, b_0_476, b_0_477, b_0_478, b_0_479, b_0_480, b_0_481, b_0_482, b_0_483, b_0_484, b_0_485, b_0_486, b_0_487, b_0_488, b_0_40, b_0_489, b_0_490, b_0_491, b_0_492, b_0_493, b_0_494, b_0_495, b_0_496, b_0_497, b_0_498, b_0_499, b_0_500] ++ [b_0_501, b_0_502, b_0_503, b_0_504, b_0_505, b_0_506, b_0_507, b_0_508, b_0_509, b_0_510, b_0_511, b_0_512, b_0_513, b_0_514, b_0_515, b_0_516, b_0_517, b_0_518, b_0_519, b_0_520]))))

noncomputable def mfn_57 : HFunc :=
  HFunc.mk "decode_from_bounded__g52b8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_104, b_0_105, HBlock.mk 4 [] [HStmt.mk [(9, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 1) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 9) 5 10)), b_0_107, b_0_108, b_0_4, b_0_114, HBlock.mk 9 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.imm 256 32)))] (HTerm.base (Term.jump 2)), HBlock.mk 10 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 2) (Operand.var 1))), HStmt.mk [(11, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 11) 5 8)), HBlock.mk 2 [] [] (HTerm.base (Term.jump 12)), b_0_117, b_0_118, b_0_119, HBlock.mk 15 [] [HStmt.mk [(14, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(15, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 14)), HStmt.mk [(16, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 15) (Operand.var 1))), HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 16]))] (HTerm.base (Term.jump 16)), HBlock.mk 16 [] [] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [] (HTerm.base (Term.ret [Operand.var 17]))]

noncomputable def mfn_58 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_103, HBlock.mk 1 [] [] (HTerm.base (Term.jump 6)), b_0_108, b_0_521, HBlock.mk 5 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 2 3)), b_0_522, b_0_109, HBlock.mk 10 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615))), HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 13) (Operand.imm 256 0))), HStmt.mk [(15, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 14) (Operand.imm 256 0))), HStmt.mk [(16, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 15)))] (HTerm.base (Term.br (Operand.var 16) 11 12)), b_0_79, b_0_117, HBlock.mk 13 [Phi.mk 20 (Ty.int 256) [(Operand.var 19, 11), (Operand.var 13, 12)]] [] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [] (HTerm.base (Term.jump 15)), b_0_120, HBlock.mk 16 [] [HStmt.mk [(21, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 20) (Ty.int 64)))] (HTerm.base (Term.jump 14)), HBlock.mk 14 [] [] (HTerm.base (Term.jump 4)), HBlock.mk 3 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.jump 18)), b_0_523, HBlock.mk 19 [] [HStmt.mk [(22, Ty.int 64)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 10) (Ty.int 64)))] (HTerm.base (Term.jump 17)), HBlock.mk 17 [] [] (HTerm.base (Term.jump 4)), HBlock.mk 4 [Phi.mk 12 (Ty.int 64) [(Operand.var 21, 14), (Operand.var 22, 17)]] [] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_59 : HFunc :=
  HFunc.mk "impl_MemBuffer__new" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_103, b_0_104, b_0_105, b_0_106, b_0_107, b_0_524, b_0_14, b_0_114, b_0_525, b_0_526, HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.extractConst (Operand.var 12) 0)] (HTerm.base (Term.jump 12)), b_0_117, HBlock.mk 13 [] [HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 4) (Operand.var 0)))] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_62 : HFunc :=
  HFunc.mk "abi_single_root_size" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "abi_field_size" [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_63 : HFunc :=
  HFunc.mk "contract_recv_abi_FeCodeScalar_1833756220" [] [] [b_0_103, b_0_111, b_0_10, HBlock.mk 3 [] [HStmt.mk [(4, Ty.objRef (Ty.struct "layout_3"))] (HInst.objAlloc (Ty.struct "layout_3")), HStmt.mk [] (HInst.base (Inst.call "decode_runtime_args" [Operand.var 4])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeSize [])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 6) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639904))), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.call "__FeCodeScalar_recv_0_0" [Operand.var 8])), HStmt.mk [] (HInst.base (Inst.call "return_value" [Operand.var 9]))] (HTerm.base Term.unreachable)]

noncomputable def mfn_64 : HFunc :=
  HFunc.mk "decode_from_bounded__g52b8" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.call "checked_frame_end" [Operand.var 1, Operand.imm 256 32, Operand.var 2])), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.call "decode_from__gda3b" [Operand.var 0, Operand.var 1]))] (HTerm.base (Term.ret [Operand.var 8]))]

noncomputable def mfn_65 : HFunc :=
  HFunc.mk "downcast_truncate" [(0, Ty.int 256)] [Ty.int 64] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "to_word" [Operand.var 0]))] (HTerm.base (Term.br (Operand.imm 1 0) 2 3)), HBlock.mk 2 [] [HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.call "sign_extend" [Operand.var 2, Operand.imm 256 18446744073709551615, Operand.imm 256 0])), HStmt.mk [(8, Ty.int 64)] (HInst.base (Inst.call "impl_trait_u64__from_word" [Operand.var 7]))] (HTerm.base (Term.jump 4)), HBlock.mk 3 [] [HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 2) (Operand.imm 256 18446744073709551615))), HStmt.mk [(11, Ty.int 64)] (HInst.base (Inst.call "impl_trait_u64__from_word" [Operand.var 10]))] (HTerm.base (Term.jump 4)), HBlock.mk 4 [Phi.mk 12 (Ty.int 64) [(Operand.var 8, 2), (Operand.var 11, 3)]] [] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_66 : HFunc :=
  HFunc.mk "impl_MemBuffer__new" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.struct "layout_5")] (HInst.base (Inst.call "new_uninit" [Operand.var 0])), HStmt.mk [(4, Ty.int 256)] (HInst.extractConst (Operand.var 2) 0), HStmt.mk [] (HInst.base (Inst.call "zero_bytes" [Operand.var 4, Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_68 : HFunc :=
  HFunc.mk "__FeCodeScalar_init" [(0, Ty.int 256), (1, Ty.objRef (Ty.int 256))] [] [b_0_103, HBlock.mk 1 [] [HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 1) (Operand.var 0))] (HTerm.base (Term.ret []))]

noncomputable def mfn_75 : HFunc :=
  HFunc.mk "alloc_uninit__g1d2b" [] [Ty.struct "layout_0"] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.call "alloc_bytes" [Operand.imm 256 32])), HStmt.mk [(2, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 1)])] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_77 : HFunc :=
  HFunc.mk "allocation_len" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_527, b_0_528, b_0_105, HBlock.mk 4 [] [HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.call "word_to_usize" [Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 7]))]

noncomputable def mfn_78 : HFunc :=
  HFunc.mk "cast" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_529]

noncomputable def mfn_79 : HFunc :=
  HFunc.mk "checked_frame_end" [(0, Ty.int 256), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_530, b_0_531, b_0_105, b_0_532, b_0_533]

noncomputable def mfn_80 : HFunc :=
  HFunc.mk "checked_tail" [(0, Ty.int 256), (1, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_534, b_0_531, b_0_105, b_0_535]

noncomputable def mfn_81 : HFunc :=
  HFunc.mk "contract_init_abi_FeCodeScalar" [] [Ty.int 256] [b_0_536, b_0_537, b_0_10, b_0_538, b_0_539, b_0_540, b_0_541, HBlock.mk 7 [] [HStmt.mk [(15, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 15) (Operand.var 5)), HStmt.mk [(17, Ty.struct "layout_1")] (HInst.base (Inst.call "decode_from_bounded__g3cc8" [Operand.var 0, Operand.imm 256 0, Operand.var 10])), HStmt.mk [(18, Ty.int 256)] (HInst.extractConst (Operand.var 17) 0), HStmt.mk [(20, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 20) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 21) (Operand.imm 256 32))), HStmt.mk [(23, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256)), HStmt.mk [] (HInst.base (Inst.call "__FeCodeScalar_init" [Operand.var 18, Operand.var 23])), HStmt.mk [(24, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 23)), HStmt.mk [(25, Ty.int 256), (26, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 26) 6 8)), b_0_542]

noncomputable def mfn_83 : HFunc :=
  HFunc.mk "decode_field_from_prechecked_head" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256), (3, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_543, HBlock.mk 2 [] [HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.call "word_at" [Operand.var 0, Operand.var 2])), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.call "checked_tail" [Operand.var 1, Operand.var 7])), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 0, Operand.var 9, Operand.var 3]))] (HTerm.base (Term.ret [Operand.var 11])), b_0_105, HBlock.mk 4 [] [HStmt.mk [(14, Ty.int 256)] (HInst.base (Inst.call "decode_from__gda3b" [Operand.var 0, Operand.var 2]))] (HTerm.base (Term.ret [Operand.var 14]))]

noncomputable def mfn_85 : HFunc :=
  HFunc.mk "decode_from__gda3b" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.call "word_at" [Operand.var 0, Operand.var 1]))] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_91 : HFunc :=
  HFunc.mk "encode_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "abi_payload_size" [Operand.var 0])), HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.call "allocation_len" [Operand.var 2])), HStmt.mk [(4, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 3])), HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.call "impl_MemBuffer__ptr" [Operand.var 4])), HStmt.mk [(6, Ty.struct "layout_4")] (HInst.base (Inst.call "from_raw_parts" [Operand.var 5, Operand.var 2])), HStmt.mk [] (HInst.base (Inst.call "encode" [Operand.var 0, Operand.var 6]))] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_94 : HFunc :=
  HFunc.mk "encode_single_root_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 0])), HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.call "allocation_len" [Operand.var 2])), HStmt.mk [(4, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 3])), HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.call "impl_MemBuffer__ptr" [Operand.var 4])), HStmt.mk [(6, Ty.struct "layout_4")] (HInst.base (Inst.call "from_raw_parts" [Operand.var 5, Operand.var 2])), HStmt.mk [(9, Ty.struct "layout_4")] (HInst.base (Inst.call "tail" [Operand.var 6, Operand.imm 256 32])), HStmt.mk [(10, Ty.struct "layout_4")] (HInst.base (Inst.call "encode_field" [Operand.var 0, Operand.var 6, Operand.imm 256 0, Operand.var 9]))] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_95 : HFunc :=
  HFunc.mk "encode_word" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_529]

noncomputable def mfn_99 : HFunc :=
  HFunc.mk "index_out_of_bounds" [] [] [b_0_103, HBlock.mk 1 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))]

noncomputable def mfn_100 : HFunc :=
  HFunc.mk "input" [] [Ty.struct "layout_1"] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(0, Ty.struct "layout_1")] (HInst.base (Inst.call "impl_CallData__new" []))] (HTerm.base (Term.ret [Operand.var 0]))]

noncomputable def mfn_102 : HFunc :=
  HFunc.mk "impl_AbiFrame__len" [(0, Ty.struct "layout_4")] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(3, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1)] (HTerm.base (Term.ret [Operand.var 3]))]

noncomputable def mfn_103 : HFunc :=
  HFunc.mk "len__g79ff" [(0, Ty.objRef (Ty.struct "layout_4"))] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(3, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 1]), HStmt.mk [(4, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 3))] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_107 : HFunc :=
  HFunc.mk "ptr__g1d2b" [(0, Ty.struct "layout_0")] [Ty.int 256] [b_0_103, b_0_544]

noncomputable def mfn_108 : HFunc :=
  HFunc.mk "impl_MemBuffer__ptr" [(0, Ty.struct "layout_5")] [Ty.int 256] [b_0_103, b_0_544]

noncomputable def mfn_109 : HFunc :=
  HFunc.mk "ptr__g79ff" [(0, Ty.objRef (Ty.struct "layout_4"))] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(3, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_4") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(4, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 3))] (HTerm.base (Term.ret [Operand.var 4]))]

noncomputable def mfn_110 : HFunc :=
  HFunc.mk "ptr__g03ed" [(0, Ty.struct "layout_0")] [Ty.int 256] [b_0_103, b_0_544]

noncomputable def mfn_111 : HFunc :=
  HFunc.mk "ptr_offset" [(0, Ty.int 256), (1, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.call "word_to_usize" [Operand.var 1])), HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 0) (Operand.var 3)))] (HTerm.base (Term.ret [Operand.var 5]))]

noncomputable def mfn_114 : HFunc :=
  HFunc.mk "sign_extend" [(0, Ty.int 256), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 0) (Operand.var 1))), HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.bin BinOp.and (Operand.var 5) (Operand.var 2))), HStmt.mk [(9, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.eq (Operand.var 7) (Operand.imm 256 0))), HStmt.mk [(10, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 9)))] (HTerm.base (Term.br (Operand.var 10) 2 3)), HBlock.mk 2 [] [HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.xor (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.var 1))), HStmt.mk [(15, Ty.int 256)] (HInst.base (Inst.bin BinOp.or (Operand.var 5) (Operand.var 13)))] (HTerm.base (Term.jump 4)), b_0_105, HBlock.mk 4 [Phi.mk 17 (Ty.int 256) [(Operand.var 15, 2), (Operand.var 5, 3)]] [] (HTerm.base (Term.ret [Operand.var 17]))]

noncomputable def mfn_115 : HFunc :=
  HFunc.mk "size" [(0, Ty.struct "layout_1")] [Ty.int 64] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(4, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(5, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 4) (Operand.var 1)))] (HTerm.base (Term.br (Operand.var 5) 2 3)), HBlock.mk 2 [] [] (HTerm.base (Term.jump 4)), HBlock.mk 3 [] [HStmt.mk [(8, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(10, Ty.int 256), (11, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.usubo (Operand.var 1) (Operand.var 8)))] (HTerm.base (Term.br (Operand.var 11) 5 6)), HBlock.mk 4 [Phi.mk 15 (Ty.int 64) [(Operand.imm 64 0, 2), (Operand.var 14, 6)]] [] (HTerm.base (Term.ret [Operand.var 15])), HBlock.mk 5 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 17)), HBlock.mk 6 [] [HStmt.mk [(14, Ty.int 64)] (HInst.base (Inst.call "downcast_truncate" [Operand.var 10]))] (HTerm.base (Term.jump 4))]

noncomputable def mfn_119 : HFunc :=
  HFunc.mk "tail" [(0, Ty.struct "layout_4"), (1, Ty.int 256)] [Ty.struct "layout_4"] [b_0_103, b_0_545, HBlock.mk 2 [] [HStmt.mk [] (HInst.base (Inst.call "index_out_of_bounds" []))] (HTerm.base Term.unreachable), b_0_105, HBlock.mk 4 [] [HStmt.mk [(9, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0), HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.call "ptr_offset" [Operand.var 9, Operand.var 1])), HStmt.mk [(12, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 12) (Operand.var 1))), HStmt.mk [(14, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 11), AggArg.op (Operand.var 13)])] (HTerm.base (Term.ret [Operand.var 14]))]

noncomputable def mfn_121 : HFunc :=
  HFunc.mk "validate_runtime_head" [(0, Ty.int 256), (1, Ty.int 256), (2, Ty.int 256)] [] [b_0_103, b_0_546, HBlock.mk 2 [] [HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 0) (Operand.var 1))), HStmt.mk [(10, Ty.int 256)] (HInst.base (Inst.call "impl_trait_i256__from_word" [Operand.var 9])), HStmt.mk [(12, Ty.int 256)] (HInst.base (Inst.call "impl_trait_i256__from_word" [Operand.var 2])), HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.slt (Operand.var 10) (Operand.var 12)))] (HTerm.base (Term.br (Operand.var 13) 5 6)), b_0_105, b_0_547, b_0_548, b_0_108, b_0_549]

noncomputable def mfn_122 : HFunc :=
  HFunc.mk "word_at" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256)] [Ty.int 256] [b_0_103, HBlock.mk 1 [] [HStmt.mk [(4, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(5, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 4)), HStmt.mk [(7, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 5) (Operand.var 1))), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 7]))] (HTerm.base (Term.ret [Operand.var 8]))]

noncomputable def mfn_123 : HFunc :=
  HFunc.mk "word_to_usize" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_529]

noncomputable def mfn_125 : HFunc :=
  HFunc.mk "impl_MemBuffer__new" [(0, Ty.int 256)] [Ty.struct "layout_5"] [b_0_103, b_0_104, b_0_105, b_0_106, b_0_107, b_0_524, b_0_14, b_0_114, b_0_525, b_0_526, HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.extractConst (Operand.var 12) 0), HStmt.mk [] (HInst.base (Inst.call "zero_bytes" [Operand.var 4, Operand.var 0]))] (HTerm.base (Term.ret [Operand.var 12]))]

noncomputable def mfn_129 : HFunc :=
  HFunc.mk "ptr_offset" [(0, Ty.int 256), (1, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_104, b_0_105, HBlock.mk 4 [] [] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [HStmt.mk [(5, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 0) (Operand.var 1)))] (HTerm.base (Term.ret [Operand.var 5]))]

noncomputable def mfn_133 : HFunc :=
  HFunc.mk "tail" [(0, Ty.struct "layout_4"), (1, Ty.int 256)] [Ty.struct "layout_4"] [b_0_103, b_0_545, b_0_550, b_0_108, HBlock.mk 7 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_0_105, HBlock.mk 4 [] [HStmt.mk [(9, Ty.int 256)] (HInst.extractConst (Operand.var 0) 0)] (HTerm.base (Term.jump 9)), b_0_109, b_0_551, b_0_116, b_0_117, HBlock.mk 13 [] [HStmt.mk [(17, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 9) (Operand.var 1)))] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [HStmt.mk [(12, Ty.int 256)] (HInst.extractConst (Operand.var 0) 1), HStmt.mk [(13, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 12) (Operand.var 1))), HStmt.mk [(14, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 17), AggArg.op (Operand.var 13)])] (HTerm.base (Term.ret [Operand.var 14]))]

noncomputable def mfn_138 : HFunc :=
  HFunc.mk "alloc_uninit__g1d2b" [] [Ty.struct "layout_0"] [b_0_103, b_0_104, b_0_105, HBlock.mk 4 [] [HStmt.mk [(4, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 18446744073709551615)))] (HTerm.base (Term.br (Operand.var 4) 5 6)), b_0_552, b_0_108, HBlock.mk 7 [] [HStmt.mk [(7, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 7) (Ty.int 256)))] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [HStmt.mk [(2, Ty.struct "layout_0")] (HInst.aggMake (Ty.struct "layout_0") [AggArg.op (Operand.var 8)])] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_140 : HFunc :=
  HFunc.mk "allocation_len" [(0, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_527, b_0_528, b_0_105, b_0_7, b_0_108, b_0_521, HBlock.mk 5 [] [] (HTerm.base (Term.ret [Operand.var 0]))]

noncomputable def mfn_141 : HFunc :=
  HFunc.mk "encode_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] ([b_0_103, b_0_104, b_0_105, b_0_106, b_0_107, b_0_108, HBlock.mk 7 [] [] (HTerm.base (Term.jump 2)), b_0_522, b_0_109, HBlock.mk 10 [] [HStmt.mk [(10, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 10) 11 12)), HBlock.mk 11 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 65)), b_0_117, b_0_118, b_0_119, b_0_120, HBlock.mk 16 [] [] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [HStmt.mk [(4, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.imm 256 32]))] (HTerm.base (Term.jump 18)), b_0_523, HBlock.mk 19 [] [HStmt.mk [(14, Ty.int 256)] (HInst.extractConst (Operand.var 4) 0)] (HTerm.base (Term.jump 17)), HBlock.mk 17 [] [] (HTerm.base (Term.jump 21)), b_0_553, HBlock.mk 22 [] [HStmt.mk [(15, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 14), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 20)), HBlock.mk 20 [] [] (HTerm.base (Term.jump 24)), b_0_126, b_0_554, b_0_555, b_0_129, b_0_130, HBlock.mk 29 [] [HStmt.mk [(17, Ty.int 256)] (HInst.extractConst (Operand.var 15) 1), HStmt.mk [(18, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 17)))] (HTerm.base (Term.br (Operand.var 18) 30 41)), b_0_132, b_0_133, HBlock.mk 32 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50))] ++ [b_0_135, HBlock.mk 34 [] [HStmt.mk [(23, Ty.int 256)] (HInst.extractConst (Operand.var 15) 0)] (HTerm.base (Term.jump 35)), b_0_556, b_0_137, b_0_557, b_0_139, HBlock.mk 39 [] [HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 23) (Operand.imm 256 0)))] (HTerm.base (Term.jump 40)), HBlock.mk 40 [] [HStmt.mk [(25, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 24), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 42)), HBlock.mk 41 [] [HStmt.mk [(19, Ty.int 256)] (HInst.extractConst (Operand.var 15) 1), HStmt.mk [(20, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 19) (Operand.imm 256 0))), HStmt.mk [(21, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 20)))] (HTerm.base (Term.br (Operand.var 21) 30 33)), HBlock.mk 42 [] [HStmt.mk [(26, Ty.int 256)] (HInst.extractConst (Operand.var 25) 0)] (HTerm.base (Term.jump 43)), b_0_144, b_0_558, b_0_559, b_0_147, HBlock.mk 47 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 26) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 48)), b_0_560, HBlock.mk 49 [] [] (HTerm.base (Term.jump 23)), HBlock.mk 23 [] [] (HTerm.base (Term.ret [Operand.var 4]))])

noncomputable def mfn_143 : HFunc :=
  HFunc.mk "encode_single_root_alloc" [(0, Ty.int 256)] [Ty.struct "layout_5"] (([b_0_103, HBlock.mk 1 [] [HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.call "abi_single_root_size" [Operand.var 0]))] (HTerm.base (Term.jump 3)), b_0_105, HBlock.mk 4 [] [HStmt.mk [(12, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 2) (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)))] (HTerm.base (Term.br (Operand.var 12) 5 6)), b_0_552, b_0_108, b_0_113, b_0_114, b_0_109, b_0_110, HBlock.mk 2 [] [HStmt.mk [(4, Ty.struct "layout_5")] (HInst.base (Inst.call "impl_MemBuffer__new" [Operand.var 2]))] (HTerm.base (Term.jump 12)), b_0_117, HBlock.mk 13 [] [HStmt.mk [(15, Ty.int 256)] (HInst.extractConst (Operand.var 4) 0)] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [] (HTerm.base (Term.jump 15)), b_0_120, HBlock.mk 16 [] [HStmt.mk [(16, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 15), AggArg.op (Operand.var 2)])] (HTerm.base (Term.jump 14)), HBlock.mk 14 [] [] (HTerm.base (Term.jump 18)), b_0_523, HBlock.mk 19 [] [HStmt.mk [(18, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(19, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 18)))] (HTerm.base (Term.br (Operand.var 19) 20 23)), b_0_561, b_0_553, HBlock.mk 22 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_0_125, HBlock.mk 24 [] [HStmt.mk [(21, Ty.int 256)] (HInst.extractConst (Operand.var 16) 0)] (HTerm.base (Term.jump 25)), b_0_554, b_0_555, b_0_129, b_0_130, HBlock.mk 29 [] [HStmt.mk [(22, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 21) (Operand.imm 256 32)))] (HTerm.base (Term.jump 30)), HBlock.mk 30 [] [HStmt.mk [(23, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(24, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 23) (Operand.imm 256 32))), HStmt.mk [(25, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 22), AggArg.op (Operand.var 24)])] (HTerm.base (Term.jump 17)), HBlock.mk 17 [] [] (HTerm.base (Term.jump 32)), b_0_562] ++ ([HBlock.mk 33 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 34 124)), b_0_563, b_0_556, b_0_137, b_0_557, b_0_139, HBlock.mk 39 [] [HStmt.mk [(27, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1)] (HTerm.base (Term.jump 40)), b_0_141, b_0_142, HBlock.mk 42 [] [HStmt.mk [(28, Ty.int 256)] (HInst.extractConst (Operand.var 25) 1)] (HTerm.base (Term.jump 43)), HBlock.mk 43 [] [HStmt.mk [(29, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 27) (Operand.var 28)))] (HTerm.base (Term.jump 44)), b_0_558, b_0_559, b_0_147, HBlock.mk 47 [] [HStmt.mk [(30, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(31, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 30)))] (HTerm.base (Term.br (Operand.var 31) 48 59)), b_0_560, HBlock.mk 49 [] [] (HTerm.base (Term.jump 50)), HBlock.mk 50 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), HBlock.mk 51 [] [] (HTerm.base (Term.jump 52)), HBlock.mk 52 [] [HStmt.mk [(35, Ty.int 256)] (HInst.extractConst (Operand.var 16) 0)] (HTerm.base (Term.jump 53)), b_0_154, HBlock.mk 54 [] [] (HTerm.base (Term.jump 55)), b_0_156, b_0_157, HBlock.mk 57 [] [HStmt.mk [(36, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 35) (Operand.imm 256 0)))] (HTerm.base (Term.jump 58)), HBlock.mk 58 [] [HStmt.mk [(37, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 36), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 60)), HBlock.mk 59 [] [HStmt.mk [(32, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(33, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 32) (Operand.imm 256 0))), HStmt.mk [(34, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 33)))] (HTerm.base (Term.br (Operand.var 34) 48 51)), HBlock.mk 60 [] [HStmt.mk [(38, Ty.int 256)] (HInst.extractConst (Operand.var 37) 0)] (HTerm.base (Term.jump 61)), b_0_162, b_0_163, b_0_164, b_0_165] ++ [HBlock.mk 65 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 38) (Operand.var 29) (Ty.int 256)))] (HTerm.base (Term.jump 66)), HBlock.mk 66 [] [] (HTerm.base (Term.jump 67)), b_0_167, b_0_168, HBlock.mk 69 [] [HStmt.mk [(39, Ty.int 256)] (HInst.extractConst (Operand.var 25) 1), HStmt.mk [(40, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 39)))] (HTerm.base (Term.br (Operand.var 40) 70 81)), b_0_170, b_0_171, HBlock.mk 72 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_0_173, HBlock.mk 74 [] [HStmt.mk [(44, Ty.int 256)] (HInst.extractConst (Operand.var 25) 0)] (HTerm.base (Term.jump 75)), b_0_175, b_0_176, HBlock.mk 77 [] [] (HTerm.base (Term.jump 78)), b_0_178, HBlock.mk 79 [] [HStmt.mk [(45, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 44) (Operand.imm 256 0)))] (HTerm.base (Term.jump 80)), HBlock.mk 80 [] [HStmt.mk [(46, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 45), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 82)), HBlock.mk 81 [] [HStmt.mk [(41, Ty.int 256)] (HInst.extractConst (Operand.var 25) 1), HStmt.mk [(42, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 41) (Operand.imm 256 0))), HStmt.mk [(43, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 42)))] (HTerm.base (Term.br (Operand.var 43) 70 73)), b_0_182, b_0_183, HBlock.mk 84 [] [] (HTerm.base (Term.jump 85)), b_0_185, b_0_186, HBlock.mk 87 [] [] (HTerm.base (Term.jump 88)), HBlock.mk 88 [] [HStmt.mk [(47, Ty.int 256)] (HInst.extractConst (Operand.var 46) 1), HStmt.mk [(48, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 47)))] (HTerm.base (Term.br (Operand.var 48) 89 100)), HBlock.mk 89 [] [] (HTerm.base (Term.jump 90)), b_0_189, HBlock.mk 91 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_0_191, HBlock.mk 93 [] [HStmt.mk [(52, Ty.int 256)] (HInst.extractConst (Operand.var 46) 0)] (HTerm.base (Term.jump 94)), HBlock.mk 94 [] [] (HTerm.base (Term.jump 95)), HBlock.mk 95 [] [] (HTerm.base (Term.jump 96)), HBlock.mk 96 [] [] (HTerm.base (Term.jump 97))])) ++ ([HBlock.mk 97 [] [] (HTerm.base (Term.jump 98)), HBlock.mk 98 [] [HStmt.mk [(53, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 52) (Operand.imm 256 0)))] (HTerm.base (Term.jump 99)), HBlock.mk 99 [] [HStmt.mk [(54, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 53), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 101)), HBlock.mk 100 [] [HStmt.mk [(49, Ty.int 256)] (HInst.extractConst (Operand.var 46) 1), HStmt.mk [(50, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 49) (Operand.imm 256 0))), HStmt.mk [(51, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 50)))] (HTerm.base (Term.br (Operand.var 51) 89 92)), HBlock.mk 101 [] [HStmt.mk [(55, Ty.int 256)] (HInst.extractConst (Operand.var 54) 0)] (HTerm.base (Term.jump 102)), HBlock.mk 102 [] [] (HTerm.base (Term.jump 103)), b_0_202, b_0_203, b_0_204, HBlock.mk 106 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 55) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 107)), b_0_206, b_0_207, b_0_208, HBlock.mk 110 [] [] (HTerm.base (Term.jump 111)), HBlock.mk 111 [] [HStmt.mk [(56, Ty.int 256)] (HInst.extractConst (Operand.var 25) 1), HStmt.mk [(57, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 56)))] (HTerm.base (Term.br (Operand.var 57) 112 115)), HBlock.mk 112 [] [] (HTerm.base (Term.jump 113)), HBlock.mk 113 [] [] (HTerm.base (Term.jump 114)), HBlock.mk 114 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), b_0_213, HBlock.mk 116 [] [HStmt.mk [(58, Ty.int 256)] (HInst.extractConst (Operand.var 25) 0)] (HTerm.base (Term.jump 117)), b_0_215, b_0_216, HBlock.mk 119 [] [] (HTerm.base (Term.jump 120)), b_0_218, HBlock.mk 121 [] [HStmt.mk [(59, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 58) (Operand.imm 256 32)))] (HTerm.base (Term.jump 122)), HBlock.mk 122 [] [HStmt.mk [(60, Ty.int 256)] (HInst.extractConst (Operand.var 25) 1), HStmt.mk [(61, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 60) (Operand.imm 256 32))), HStmt.mk [(62, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 59), AggArg.op (Operand.var 61)])] (HTerm.base (Term.jump 123)), HBlock.mk 123 [] [] (HTerm.base (Term.jump 31)), HBlock.mk 124 [] [] (HTerm.base (Term.jump 125)), b_0_223, b_0_224, HBlock.mk 127 [] [HStmt.mk [(63, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(64, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 63)))] (HTerm.base (Term.br (Operand.var 64) 128 139)), b_0_226] ++ ([b_0_227, b_0_28, b_0_228, HBlock.mk 132 [] [HStmt.mk [(68, Ty.int 256)] (HInst.extractConst (Operand.var 16) 0)] (HTerm.base (Term.jump 133)), b_0_230, b_0_231, b_0_232, b_0_233, HBlock.mk 137 [] [HStmt.mk [(69, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 68) (Operand.imm 256 0)))] (HTerm.base (Term.jump 138)), HBlock.mk 138 [] [HStmt.mk [(70, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 69), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 140)), HBlock.mk 139 [] [HStmt.mk [(65, Ty.int 256)] (HInst.extractConst (Operand.var 16) 1), HStmt.mk [(66, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 65) (Operand.imm 256 0))), HStmt.mk [(67, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 66)))] (HTerm.base (Term.br (Operand.var 67) 128 131)), b_0_237, HBlock.mk 141 [] [] (HTerm.base (Term.jump 142)), b_0_239, b_0_240, b_0_241, b_0_242, HBlock.mk 146 [] [HStmt.mk [(71, Ty.int 256)] (HInst.extractConst (Operand.var 70) 1), HStmt.mk [(72, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 71)))] (HTerm.base (Term.br (Operand.var 72) 147 158)), HBlock.mk 147 [] [] (HTerm.base (Term.jump 148)), b_0_245, HBlock.mk 149 [] [] (HTerm.revertWord (Operand.imm 32 1313373041) (Operand.imm 256 50)), HBlock.mk 150 [] [] (HTerm.base (Term.jump 151)), HBlock.mk 151 [] [HStmt.mk [(76, Ty.int 256)] (HInst.extractConst (Operand.var 70) 0)] (HTerm.base (Term.jump 152)), b_0_249, b_0_250, b_0_251, HBlock.mk 155 [] [] (HTerm.base (Term.jump 156)), HBlock.mk 156 [] [HStmt.mk [(77, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 76) (Operand.imm 256 0)))] (HTerm.base (Term.jump 157)), HBlock.mk 157 [] [HStmt.mk [(78, Ty.struct "layout_4")] (HInst.aggMake (Ty.struct "layout_4") [AggArg.op (Operand.var 77), AggArg.op (Operand.imm 256 32)])] (HTerm.base (Term.jump 159)), HBlock.mk 158 [] [HStmt.mk [(73, Ty.int 256)] (HInst.extractConst (Operand.var 70) 1), HStmt.mk [(74, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 73) (Operand.imm 256 0))), HStmt.mk [(75, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 74)))] (HTerm.base (Term.br (Operand.var 75) 147 150)), HBlock.mk 159 [] [HStmt.mk [(79, Ty.int 256)] (HInst.extractConst (Operand.var 78) 0)] (HTerm.base (Term.jump 160)), HBlock.mk 160 [] [] (HTerm.base (Term.jump 161))] ++ [b_0_257, b_0_258, b_0_259, HBlock.mk 164 [] [HStmt.mk [] (HInst.base (Inst.mstore (Operand.var 79) (Operand.var 0) (Ty.int 256)))] (HTerm.base (Term.jump 165)), HBlock.mk 165 [] [] (HTerm.base (Term.jump 166)), HBlock.mk 166 [] [] (HTerm.base (Term.jump 167)), HBlock.mk 167 [] [] (HTerm.base (Term.jump 31)), HBlock.mk 31 [Phi.mk 80 (Ty.struct "layout_4") [(Operand.var 62, 123), (Operand.var 25, 167)]] [] (HTerm.base (Term.ret [Operand.var 4]))])))

noncomputable def mfn_147 : HFunc :=
  HFunc.mk "checked_frame_end" [(0, Ty.int 256), (1, Ty.int 256), (2, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_530, HBlock.mk 2 [] [] (HTerm.base (Term.jump 7)), b_0_113, HBlock.mk 8 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_0_105, b_0_532, b_0_533]

noncomputable def mfn_148 : HFunc :=
  HFunc.mk "decode_from__gda3b" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_104, b_0_105, HBlock.mk 4 [] [HStmt.mk [(6, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(7, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 6)), HStmt.mk [(8, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 7) (Operand.var 1))), HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 8]))] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [] (HTerm.base (Term.ret [Operand.var 9]))]

noncomputable def mfn_151 : HFunc :=
  HFunc.mk "input" [] [Ty.struct "layout_1"] [b_0_103, b_0_104, b_0_105, HBlock.mk 4 [] [HStmt.mk [(2, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.imm 256 0)])] (HTerm.base (Term.jump 2)), HBlock.mk 2 [] [] (HTerm.base (Term.ret [Operand.var 2]))]

noncomputable def mfn_154 : HFunc :=
  HFunc.mk "validate_runtime_head" [(0, Ty.int 256), (1, Ty.int 256), (2, Ty.int 256)] [] [b_0_103, b_0_546, HBlock.mk 2 [] [HStmt.mk [(9, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 0) (Operand.var 1)))] (HTerm.base (Term.jump 9)), b_0_109, HBlock.mk 10 [] [] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [] (HTerm.base (Term.jump 12)), b_0_117, HBlock.mk 13 [] [] (HTerm.base (Term.jump 11)), HBlock.mk 11 [] [HStmt.mk [(13, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.slt (Operand.var 9) (Operand.var 2)))] (HTerm.base (Term.br (Operand.var 13) 5 6)), b_0_105, b_0_547, b_0_548, b_0_108, b_0_549]

noncomputable def mfn_155 : HFunc :=
  HFunc.mk "checked_tail" [(0, Ty.int 256), (1, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_534, b_0_550, b_0_108, b_0_4, b_0_105, b_0_535]

noncomputable def mfn_156 : HFunc :=
  HFunc.mk "contract_init_abi_FeCodeScalar" [] [Ty.int 256] ([b_0_536, b_0_537, b_0_10, b_0_538, b_0_539, b_0_540, b_0_541, HBlock.mk 7 [] [HStmt.mk [(15, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 15) (Operand.var 5))] (HTerm.base (Term.jump 10)), b_0_551, b_0_116, b_0_117, HBlock.mk 13 [] [HStmt.mk [(30, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 0) (Operand.var 10)))] (HTerm.base (Term.br (Operand.var 30) 14 19)), b_0_119, b_0_120, HBlock.mk 16 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_0_564, HBlock.mk 18 [] [HStmt.mk [(33, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.jump 20)), HBlock.mk 19 [] [HStmt.mk [(31, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.var 10) (Operand.imm 256 0))), HStmt.mk [(32, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.imm 256 32) (Operand.var 31)))] (HTerm.base (Term.br (Operand.var 32) 14 17)), b_0_561, b_0_553, HBlock.mk 22 [] [] (HTerm.base (Term.jump 23)), b_0_125, HBlock.mk 24 [] [] (HTerm.base (Term.br (Operand.imm 1 0) 25 37)), b_0_554, b_0_555, HBlock.mk 27 [] [HStmt.mk [(35, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(36, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 35)), HStmt.mk [(37, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 36) (Operand.imm 256 0))), HStmt.mk [(38, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 37]))] (HTerm.base (Term.jump 28)), b_0_130, b_0_131, HBlock.mk 30 [] [HStmt.mk [(40, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.imm 256 0))), HStmt.mk [(41, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 38) (Operand.var 40)))] (HTerm.base (Term.br (Operand.var 41) 31 34)), b_0_133, b_0_562, HBlock.mk 33 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)))] ++ [b_0_563, HBlock.mk 35 [] [HStmt.mk [(42, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.imm 256 0) (Operand.var 38)))] (HTerm.base (Term.jump 36)), HBlock.mk 36 [] [HStmt.mk [(43, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 0, Operand.var 42, Operand.var 10]))] (HTerm.base (Term.jump 45)), b_0_557, b_0_139, b_0_140, b_0_141, b_0_142, HBlock.mk 42 [] [HStmt.mk [(44, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(45, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 44)), HStmt.mk [(46, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 45) (Operand.imm 256 0))), HStmt.mk [(47, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 46]))] (HTerm.base (Term.jump 43)), b_0_144, b_0_558, HBlock.mk 45 [Phi.mk 48 (Ty.int 256) [(Operand.var 43, 36), (Operand.var 47, 44)]] [HStmt.mk [(49, Ty.struct "layout_1")] (HInst.aggMake (Ty.struct "layout_1") [AggArg.op (Operand.var 48)])] (HTerm.base (Term.jump 46)), HBlock.mk 46 [] [] (HTerm.base (Term.jump 9)), HBlock.mk 9 [] [HStmt.mk [(18, Ty.int 256)] (HInst.extractConst (Operand.var 49) 0), HStmt.mk [(20, Ty.ptr (Ty.int 8))] (HInst.base (Inst.malloc (Operand.imm 256 32))), HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.cast CastOp.ptrToInt (Operand.var 20) (Ty.int 256))), HStmt.mk [] (HInst.base (Inst.memzero (Operand.var 21) (Operand.imm 256 32))), HStmt.mk [(23, Ty.objRef (Ty.int 256))] (HInst.objAlloc (Ty.int 256))] (HTerm.base (Term.jump 48)), b_0_560, HBlock.mk 49 [] [HStmt.mk [] (HInst.objStore (Ty.int 256) (Operand.var 23) (Operand.var 18))] (HTerm.base (Term.jump 47)), HBlock.mk 47 [] [HStmt.mk [(24, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 23)), HStmt.mk [(25, Ty.int 256), (26, Ty.int 1)] (HInst.base (Inst.ovf OvfOp.umulo (Operand.imm 256 0) (Operand.imm 256 32)))] (HTerm.base (Term.br (Operand.var 26) 6 8)), b_0_542])

noncomputable def mfn_157 : HFunc :=
  HFunc.mk "decode_field_from_prechecked_head" [(0, Ty.objRef (Ty.struct "layout_1")), (1, Ty.int 256), (2, Ty.int 256), (3, Ty.int 256)] [Ty.int 256] [b_0_103, b_0_543, b_0_550, b_0_108, HBlock.mk 7 [] [HStmt.mk [(16, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(17, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 16)), HStmt.mk [(18, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 17) (Operand.var 2))), HStmt.mk [(19, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 18]))] (HTerm.base (Term.jump 5)), HBlock.mk 5 [] [] (HTerm.base (Term.jump 9)), b_0_109, HBlock.mk 10 [] [HStmt.mk [(21, Ty.int 256)] (HInst.base (Inst.bin BinOp.sub (Operand.imm 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Operand.var 1))), HStmt.mk [(22, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.gt (Operand.var 19) (Operand.var 21)))] (HTerm.base (Term.br (Operand.var 22) 11 14)), b_0_116, b_0_117, HBlock.mk 13 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), b_0_119, HBlock.mk 15 [] [HStmt.mk [(23, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 1) (Operand.var 19)))] (HTerm.base (Term.jump 8)), HBlock.mk 8 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.call "decode_from_bounded__g52b8" [Operand.var 0, Operand.var 23, Operand.var 3]))] (HTerm.base (Term.ret [Operand.var 11])), b_0_105, HBlock.mk 4 [] [] (HTerm.base (Term.jump 17)), b_0_564, b_0_523, HBlock.mk 19 [] [] (HTerm.base (Term.jump 20)), HBlock.mk 20 [] [HStmt.mk [(24, Ty.objRef (Ty.int 256))] (HInst.objProj (Ty.struct "layout_1") (Operand.var 0) [Operand.imm 256 0]), HStmt.mk [(25, Ty.int 256)] (HInst.objLoad (Ty.int 256) (Operand.var 24)), HStmt.mk [(26, Ty.int 256)] (HInst.base (Inst.bin BinOp.add (Operand.var 25) (Operand.var 2))), HStmt.mk [(27, Ty.int 256)] (HInst.base (Inst.evm EvmOp.codeLoad [Operand.var 26]))] (HTerm.base (Term.jump 21)), HBlock.mk 21 [] [] (HTerm.base (Term.jump 16)), HBlock.mk 16 [] [] (HTerm.base (Term.ret [Operand.var 27]))]

end Fe.Link2.O1v.FeCodeScalar
