import Fe.Sonatina.Stage3.Place.SidecarCheck

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

private noncomputable def sec0_bc : ByteArray :=
  ByteArray.mk (Array.mk [52, 21, 96, 8, 87, 95, 95, 253, 91, 96, 19, 96, 45, 128, 145, 95, 57, 95, 243, 54, 96, 4, 144, 16, 96, 32, 87, 95, 53, 96, 224, 28, 99, 133, 187, 125, 105, 129, 20, 96, 26, 87, 96, 32, 86, 91, 52, 21, 96, 36, 87, 91, 95, 95, 253, 91, 96, 42, 95, 82, 96, 32, 95, 243])

private noncomputable def sec0_mach_f0 : Func :=
  Func.mk "contract_init_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.callValue [])] (Term.br (Operand.var 0) 1 2), Block.mk 1 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 2 [] [Stmt.mk [(2, Ty.int 256)] (Inst.symAddr "&FeConstant_runtime"), Stmt.mk [(3, Ty.int 256)] (Inst.symSize "&FeConstant_runtime"), Stmt.mk [] (Inst.evm EvmOp.codeCopy [Operand.imm 256 0, Operand.var 2, Operand.var 3])] (Term.evmReturn (Operand.imm 256 0) (Operand.var 3))]

private noncomputable def sec0_fh0 : FuncHint :=
  { name := "contract_init_root_FeConstant", offset := some 0, blocks := [{ block := 0, sources := [0], offset := some 0, aliasOf := none, entryStack := [] }, { block := 1, sources := [5], offset := some 5, aliasOf := none, entryStack := [] }, { block := 2, sources := [2], offset := some 8, aliasOf := none, entryStack := [] }], spills := [], frame := ({ dynamicFrame := false, lazyFrame := false, dynSpInit := false, callPreserves := 0 }) }

private noncomputable def sec0_low0 : Steps.FuncSnap :=
  { func := Func.mk "contract_init_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.callValue []), Stmt.mk [(1, Ty.int 256)] (Inst.isZero (Operand.var 0))] (Term.br (Operand.var 1) 2 1), Block.mk 1 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 2 [] [Stmt.mk [(2, Ty.int 256)] (Inst.symAddr "&FeConstant_runtime"), Stmt.mk [(3, Ty.int 256)] (Inst.symSize "&FeConstant_runtime"), Stmt.mk [] (Inst.evm EvmOp.codeCopy [Operand.imm 256 0, Operand.var 2, Operand.var 3])] (Term.evmReturn (Operand.imm 256 0) (Operand.var 3))], funcRef := 12, insts := [[0, 1, 2], [7], [3, 4, 5, 6]] }

private noncomputable def sec0_pass0 : Steps.Pass :=
  { name := "cfg_cleanup", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass1 : Steps.Pass :=
  { name := "branch_canonicalize", funcBehavior := none, steps := [{ kind := (Fe.Sonatina.Steps.StepKind.branchCanonicalize), funcs := [{ func := "contract_init_root_FeConstant", out := { func := Func.mk "contract_init_root_FeConstant" [] [] [Block.mk 0 [] [Stmt.mk [(0, Ty.int 256)] (Inst.evm EvmOp.callValue [])] (Term.br (Operand.var 0) 1 2), Block.mk 1 [] [] (Term.evmRevert (Operand.imm 256 0) (Operand.imm 256 0)), Block.mk 2 [] [Stmt.mk [(2, Ty.int 256)] (Inst.symAddr "&FeConstant_runtime"), Stmt.mk [(3, Ty.int 256)] (Inst.symSize "&FeConstant_runtime"), Stmt.mk [] (Inst.evm EvmOp.codeCopy [Operand.imm 256 0, Operand.var 2, Operand.var 3])] (Term.evmReturn (Operand.imm 256 0) (Operand.var 3))], funcRef := 12, insts := [[0, 2], [7], [3, 4, 5, 6]] }, facts := { knownBits := [], demanded := none, consts := none, deadEdges := [], finiteLoops := [], gvn := none, unread := [] } }] }] }

private noncomputable def sec0_pass2 : Steps.Pass :=
  { name := "scalar_canonicalize", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass3 : Steps.Pass :=
  { name := "known_bits_simplify", funcBehavior := none, steps := [] }

private noncomputable def sec0_pass4 : Steps.Pass :=
  { name := "sccp", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass5 : Steps.Pass :=
  { name := "gvn", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass6 : Steps.Pass :=
  { name := "adce", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass7 : Steps.Pass :=
  { name := "cfg_cleanup", funcBehavior := (some ([{ func := "contract_init_root_FeConstant", noreturn := true, willReturn := false, reads := true, writes := true, mutates := true }])), steps := [] }

private noncomputable def sec0_pass8 : Steps.Pass :=
  { name := "lower_switches", funcBehavior := none, steps := [] }

private noncomputable def sec0_pass9 : Steps.Pass :=
  { name := "coalesce_copies", funcBehavior := none, steps := [] }

private noncomputable def sec0_pass10 : Steps.Pass :=
  { name := "edge_split", funcBehavior := none, steps := [] }

private noncomputable def sec0_low : Lowering :=
  { source := none, machine := { structs := [("layout_0", [Fe.Sonatina.Ty.int 256]), ("layout_1", [Fe.Sonatina.Ty.int 256]), ("layout_2", []), ("layout_3", [Fe.Sonatina.Ty.struct "layout_2"]), ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]), ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])], funcs := [sec0_mach_f0] }, codeSize := 19, arenaBase := 0, dynBase := 0, entryFreePtr := none, funcs := [sec0_fh0], units := [], redirects := [], machineSteps := { profile := "speed", lowered := [sec0_low0], passes := [sec0_pass0, sec0_pass1, sec0_pass2, sec0_pass3, sec0_pass4, sec0_pass5, sec0_pass6, sec0_pass7, sec0_pass8, sec0_pass9, sec0_pass10] } }

noncomputable def s_sec_0 : CodeSection :=
  { name := "init", bytecode := sec0_bc, symbols := [("%contract_init_root_FeConstant", 0, 19), (".", 0, 64), ("&FeConstant_runtime", 19, 45)], lowering := some sec0_low }

end Fe.Link2.O1v.FeConstant
