import Fe.Sonatina.Stage3.Place.SidecarCheck

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

private noncomputable def sec1_bc : ByteArray :=
  ByteArray.mk (Array.mk [54, 96, 4, 144, 16, 96, 32, 87, 95, 53, 96, 224, 28, 99, 133, 187, 125, 105, 129, 20, 96, 26, 87, 96, 32, 86, 91, 52, 21, 96, 36, 87, 91, 95, 95, 253, 91, 96, 42, 95, 82, 96, 32, 95, 243])

private noncomputable def sec1_mach_f0 : Func :=
  Func.mk "contract_runtime_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.calldataSize []), Stmt.mk [(2, Ty.int 256)] (Inst.cmp CmpOp.lt (Operand.var 0) (Operand.imm 256 4))] (Term.br (Operand.var 2) 8 1), Block.mk 1 [] [Stmt.mk [(4, Ty.int 256)] (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0]), Stmt.mk [(6, Ty.int 256)] (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))] (Term.brTable (Operand.var 6) (some 9) [(Operand.imm 256 2243657065, 5)]), Block.mk 8 [] [] (Term.jump 4), Block.mk 9 [] [] (Term.jump 4), Block.mk 4 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 5 [] [Stmt.mk [(8, Ty.int 256)] (Inst.evm EvmOp.callValue [])] (Term.br (Operand.var 8) 6 7), Block.mk 6 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 7 [] [Stmt.mk [] (Inst.evm EvmOp.mstore [Operand.imm 256 0, Operand.imm 256 42])] (Term.evmReturn (Operand.imm 256 0) (Operand.imm 256 32))]

private noncomputable def sec1_fh0 : FuncHint :=
  { name := "contract_runtime_root_FeConstant", offset := some 0, blocks := [{ block := 0, sources := [0], offset := some 0, aliasOf := none, entryStack := [] }, { block := 1, sources := [2], offset := some 8, aliasOf := none, entryStack := [] }, { block := 8, sources := [], offset := none, aliasOf := some 4, entryStack := [] }, { block := 9, sources := [], offset := none, aliasOf := some 4, entryStack := [] }, { block := 4, sources := [3], offset := none, aliasOf := none, entryStack := [] }, { block := 5, sources := [6], offset := some 26, aliasOf := none, entryStack := [] }, { block := 6, sources := [7], offset := some 32, aliasOf := none, entryStack := [] }, { block := 7, sources := [8], offset := some 36, aliasOf := none, entryStack := [] }], spills := [], frame := ({ dynamicFrame := false, lazyFrame := false, dynSpInit := false, callPreserves := 0 }) }

private noncomputable def sec1_low0 : Steps.FuncSnap :=
  { func := Func.mk "contract_runtime_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.calldataSize []), Stmt.mk [(2, Ty.int 256)] (Inst.cmp CmpOp.lt (Operand.var 0) (Operand.imm 256 4))] (Term.br (Operand.var 2) 2 1), Block.mk 1 [] [Stmt.mk [(4, Ty.int 256)] (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0]), Stmt.mk [(6, Ty.int 256)] (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))] (Term.brTable (Operand.var 6) (some 3) [(Operand.imm 256 2243657065, 5)]), Block.mk 2 [] [] (Term.jump 4), Block.mk 3 [] [] (Term.jump 4), Block.mk 4 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 5 [] [Stmt.mk [(8, Ty.int 256)] (Inst.evm EvmOp.callValue []), Stmt.mk [(9, Ty.int 256)] (Inst.isZero (Operand.var 8))] (Term.br (Operand.var 9) 7 6), Block.mk 6 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 7 [] [Stmt.mk [] (Inst.evm EvmOp.mstore [Operand.imm 256 0, Operand.imm 256 42])] (Term.evmReturn (Operand.imm 256 0) (Operand.imm 256 32))], funcRef := 14, insts := [[0, 1, 2], [3, 4, 5], [13], [12], [14], [6, 7, 8], [9], [10, 11]] }

private noncomputable def sec1_pass0 : Steps.Pass :=
  { name := "cfg_cleanup", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [{ kind := (Fe.Sonatina.Steps.StepKind.cfgCleanup), funcs := [{ func := "contract_runtime_root_FeConstant", out := { func := Func.mk "contract_runtime_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.calldataSize []), Stmt.mk [(2, Ty.int 256)] (Inst.cmp CmpOp.lt (Operand.var 0) (Operand.imm 256 4))] (Term.br (Operand.var 2) 4 1), Block.mk 1 [] [Stmt.mk [(4, Ty.int 256)] (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0]), Stmt.mk [(6, Ty.int 256)] (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))] (Term.brTable (Operand.var 6) (some 4) [(Operand.imm 256 2243657065, 5)]), Block.mk 4 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 5 [] [Stmt.mk [(8, Ty.int 256)] (Inst.evm EvmOp.callValue []), Stmt.mk [(9, Ty.int 256)] (Inst.isZero (Operand.var 8))] (Term.br (Operand.var 9) 7 6), Block.mk 6 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 7 [] [Stmt.mk [] (Inst.evm EvmOp.mstore [Operand.imm 256 0, Operand.imm 256 42])] (Term.evmReturn (Operand.imm 256 0) (Operand.imm 256 32))], funcRef := 14, insts := [[0, 1, 2], [3, 4, 5], [14], [6, 7, 8], [9], [10, 11]] }, facts := { knownBits := [], demanded := none, consts := none, deadEdges := [], finiteLoops := [], gvn := none, unread := [] } }] }] }

private noncomputable def sec1_pass1 : Steps.Pass :=
  { name := "branch_canonicalize", funcBehavior := none, steps := [{ kind := (Fe.Sonatina.Steps.StepKind.branchCanonicalize), funcs := [{ func := "contract_runtime_root_FeConstant", out := { func := Func.mk "contract_runtime_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.calldataSize []), Stmt.mk [(2, Ty.int 256)] (Inst.cmp CmpOp.lt (Operand.var 0) (Operand.imm 256 4))] (Term.br (Operand.var 2) 4 1), Block.mk 1 [] [Stmt.mk [(4, Ty.int 256)] (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0]), Stmt.mk [(6, Ty.int 256)] (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))] (Term.brTable (Operand.var 6) (some 4) [(Operand.imm 256 2243657065, 5)]), Block.mk 4 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 5 [] [Stmt.mk [(8, Ty.int 256)] (Inst.evm EvmOp.callValue [])] (Term.br (Operand.var 8) 6 7), Block.mk 6 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 7 [] [Stmt.mk [] (Inst.evm EvmOp.mstore [Operand.imm 256 0, Operand.imm 256 42])] (Term.evmReturn (Operand.imm 256 0) (Operand.imm 256 32))], funcRef := 14, insts := [[0, 1, 2], [3, 4, 5], [14], [6, 8], [9], [10, 11]] }, facts := { knownBits := [], demanded := none, consts := none, deadEdges := [], finiteLoops := [], gvn := none, unread := [] } }] }] }

private noncomputable def sec1_pass2 : Steps.Pass :=
  { name := "scalar_canonicalize", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec1_pass3 : Steps.Pass :=
  { name := "known_bits_simplify", funcBehavior := none, steps := [] }

private noncomputable def sec1_pass4 : Steps.Pass :=
  { name := "sccp", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec1_pass5 : Steps.Pass :=
  { name := "gvn", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec1_pass6 : Steps.Pass :=
  { name := "adce", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec1_pass7 : Steps.Pass :=
  { name := "cfg_cleanup", funcBehavior := (some ([{ func := "contract_runtime_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec1_pass8 : Steps.Pass :=
  { name := "lower_switches", funcBehavior := none, steps := [] }

private noncomputable def sec1_pass9 : Steps.Pass :=
  { name := "coalesce_copies", funcBehavior := none, steps := [] }

private noncomputable def sec1_pass10 : Steps.Pass :=
  { name := "edge_split", funcBehavior := none, steps := [{ kind := (Fe.Sonatina.Steps.StepKind.edgeSplit), funcs := [{ func := "contract_runtime_root_FeConstant", out := { func := Func.mk "contract_runtime_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.calldataSize []), Stmt.mk [(2, Ty.int 256)] (Inst.cmp CmpOp.lt (Operand.var 0) (Operand.imm 256 4))] (Term.br (Operand.var 2) 8 1), Block.mk 1 [] [Stmt.mk [(4, Ty.int 256)] (Inst.evm EvmOp.calldataLoad [Operand.imm 256 0]), Stmt.mk [(6, Ty.int 256)] (Inst.bin BinOp.shr (Operand.imm 256 224) (Operand.var 4))] (Term.brTable (Operand.var 6) (some 9) [(Operand.imm 256 2243657065, 5)]), Block.mk 8 [] [] (Term.jump 4), Block.mk 9 [] [] (Term.jump 4), Block.mk 4 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 5 [] [Stmt.mk [(8, Ty.int 256)] (Inst.evm EvmOp.callValue [])] (Term.br (Operand.var 8) 6 7), Block.mk 6 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 7 [] [Stmt.mk [] (Inst.evm EvmOp.mstore [Operand.imm 256 0, Operand.imm 256 42])] (Term.evmReturn (Operand.imm 256 0) (Operand.imm 256 32))], funcRef := 14, insts := [[0, 1, 2], [3, 4, 5], [15], [16], [14], [6, 8], [9], [10, 11]] }, facts := { knownBits := [], demanded := none, consts := none, deadEdges := [], finiteLoops := [], gvn := none, unread := [] } }] }] }

private noncomputable def sec1_low : Lowering :=
  { source := none, machine := { structs := [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])], funcs := [sec1_mach_f0] }, codeSize := 45, arenaBase := 0, dynBase := 0, entryFreePtr := none, funcs := [sec1_fh0], units := [], redirects := [(Fe.Sonatina.CodeLabel.block "contract_runtime_root_FeConstant" 4, Fe.Sonatina.CodeLabel.block "contract_runtime_root_FeConstant" 6)], machineSteps := { profile := "speed", lowered := [sec1_low0], passes := [sec1_pass0, sec1_pass1, sec1_pass2, sec1_pass3, sec1_pass4, sec1_pass5, sec1_pass6, sec1_pass7, sec1_pass8, sec1_pass9, sec1_pass10] } }

noncomputable def s_sec_1 : CodeSection :=
  { name := "runtime", bytecode := sec1_bc, symbols := [("%contract_runtime_root_FeConstant", 0, 45), (".", 0, 45)], lowering := some sec1_low }

end Fe.Link2.O1v.FeConstant
