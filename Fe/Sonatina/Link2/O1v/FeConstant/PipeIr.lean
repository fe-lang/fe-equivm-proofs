import Fe.Sonatina.Stage3.Steps.PipeData

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

private noncomputable def irmod_f0 : HFunc :=
  HFunc.mk "contract_init_root_FeConstant" [] [] [HBlock.mk 0 [] [HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 3)))] (HTerm.base (Term.br (Operand.var 7) 2 5)), HBlock.mk 5 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 2 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeConstant_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeConstant_runtime"))] (HTerm.returnCode (Operand.var 1) (Operand.var 2))]

private noncomputable def irmod_f1 : HFunc :=
  HFunc.mk "contract_runtime_root_FeConstant" [] [] [HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 1) (Operand.imm 256 4)))] (HTerm.base (Term.br (Operand.var 2) 3 2)), HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))), HStmt.mk [(7, Ty.int 32)] (HInst.base (Inst.cast CastOp.trunc (Operand.var 6) (Ty.int 32)))] (HTerm.base (Term.brTable (Operand.var 7) (some 3) [(Operand.imm 32 2243657065, 6)])), HBlock.mk 3 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 6 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(12, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 12) 8 7)), HBlock.mk 7 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 8 [] [] (HTerm.returnWord (Operand.imm 256 42))]

noncomputable def ir : Select.Handover :=
  { module := { structs := [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])], fixedLimit := some 0, globals := [], funcs := [irmod_f0, irmod_f1] }, initEntry := "contract_init_root_FeConstant", runtimeEntry := "contract_runtime_root_FeConstant" }

end Fe.Link2.O1v.FeConstant
