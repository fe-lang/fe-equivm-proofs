import Fe.Sonatina.Stage3.Place.SidecarCheck

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

private noncomputable def hinit_f0 : HFunc :=
  HFunc.mk "contract_init_root_FeConstant" [] [] [HBlock.mk 0 [] [HStmt.mk [(3, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(7, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 3)))] (HTerm.base (Term.br (Operand.var 7) 2 5)), HBlock.mk 5 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 2 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.symAddr "&FeConstant_runtime")), HStmt.mk [(2, Ty.int 256)] (HInst.base (Inst.symSize "&FeConstant_runtime"))] (HTerm.returnCode (Operand.var 1) (Operand.var 2))]

private noncomputable def hrt_f0 : HFunc :=
  HFunc.mk "contract_runtime_root_FeConstant" [] [] [HBlock.mk 0 [] [HStmt.mk [(1, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataSize [])), HStmt.mk [(2, Ty.int 1)] (HInst.base (Inst.cmp CmpOp.lt (Operand.var 1) (Operand.imm 256 4)))] (HTerm.base (Term.br (Operand.var 2) 9 2)), HBlock.mk 2 [] [HStmt.mk [(4, Ty.int 256)] (HInst.base (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0])), HStmt.mk [(6, Ty.int 256)] (HInst.base (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4)))] (HTerm.base (Term.brTable (Operand.var 6) (some 10) [(Operand.imm 256 2243657065, 6)])), HBlock.mk 9 [] [] (HTerm.base (Term.jump 3)), HBlock.mk 10 [] [] (HTerm.base (Term.jump 3)), HBlock.mk 3 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 6 [] [HStmt.mk [(11, Ty.int 256)] (HInst.base (Inst.evm EvmOp.callValue [])), HStmt.mk [(12, Ty.int 1)] (HInst.base (Inst.isZero (Operand.var 11)))] (HTerm.base (Term.br (Operand.var 12) 8 7)), HBlock.mk 7 [] [] (HTerm.base (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0))), HBlock.mk 8 [] [] (HTerm.returnWord (Operand.imm 256 42))]

noncomputable def h : H.Object :=
  { init := { entry := "contract_init_root_FeConstant", symbols := [("%contract_init_root_FeConstant", 0, 19), (".", 0, 64), ("&FeConstant_runtime", 19, 45)], module := { structs := [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])], fixedLimit := some 0, globals := [], funcs := [hinit_f0] } }, runtime := { entry := "contract_runtime_root_FeConstant", symbols := [("%contract_runtime_root_FeConstant", 0, 45), (".", 0, 45)], module := { structs := [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])], fixedLimit := some 0, globals := [], funcs := [hrt_f0] } } }

noncomputable def rr : Record :=
  { arenaBase := 0, heapLo := 0, funcs := [{ name := "contract_runtime_root_FeConstant", allocas := [], mallocs := [], restoresFp := false, dynFrame := false, lazyFrame := false, callPreserves := 0, dynSpClamp := false, reserves := [], slots := [], blockMap := (some ([(0, 0), (2, 1), (9, 2), (10, 3), (3, 4), (6, 5), (7, 6), (8, 7)])), mfunc := 0, calls := [[], [], [], [], [], [], [], []], vmCert := (some ([(1, Fe.Sonatina.Operand.var 0), (2, Fe.Sonatina.Operand.var 2), (4, Fe.Sonatina.Operand.var 4), (6, Fe.Sonatina.Operand.var 6), (11, Fe.Sonatina.Operand.var 8), (12, Fe.Sonatina.Operand.var 9)])), liveCert := (some ([(0, []), (2, []), (9, []), (10, []), (3, []), (6, []), (7, []), (8, [])])), origCert := (some ([])) }], fixedSlots := false, flagsCert := (some ([])), fpCert := (some ([(0, [])])), derivedCert := (some (([], [], []))) }

noncomputable def ri : Record :=
  { arenaBase := 0, heapLo := 0, funcs := [{ name := "contract_init_root_FeConstant", allocas := [], mallocs := [], restoresFp := false, dynFrame := false, lazyFrame := false, callPreserves := 0, dynSpClamp := false, reserves := [], slots := [], blockMap := (some ([(0, 0), (5, 1), (2, 2)])), mfunc := 0, calls := [[], [], []], vmCert := (some ([(3, Fe.Sonatina.Operand.var 0), (7, Fe.Sonatina.Operand.var 1), (1, Fe.Sonatina.Operand.var 2), (2, Fe.Sonatina.Operand.var 3)])), liveCert := (some ([(0, []), (5, []), (2, [])])), origCert := (some ([])) }], fixedSlots := false, flagsCert := (some ([])), fpCert := (some ([(0, [])])), derivedCert := (some (([], [], []))) }

noncomputable def planRuntime : SpillPlan :=
  []

noncomputable def planInit : SpillPlan :=
  []

noncomputable def plan (sec : String) : SpillPlan :=
  if sec == "runtime" then planRuntime else if sec == "init" then planInit else []

end Fe.Link2.O1v.FeConstant
