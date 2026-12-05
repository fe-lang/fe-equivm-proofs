import Fe.Sonatina.Stage3.Steps.BranchPruneRange

/-!
# A real optimized function that only the claims about the words decide (`s3/wordclaims`, `range_branch_simplify`)

`return_value__g7f54` of `WETH9` (corpus v21 `feproofs/O1`), before and after its `range_branch_simplify` step, as the handover reader
reads them.  `v247 = add 32 v245` of an `i256` parameter, which may hold a pointer: the integer claims say nothing of it.  The false
edge of `lt v247 32` bounds its word below by `32` and that of `gt v247 2 ^ 64 − 1` above, so `gt 32 v247`, made after an `evm_malloc`
(which allocates a block: the word of a pointer into an existing block is the same), is false, and the step made its branch the jump to
`block111`.  `ret_check` is the checker decided by the kernel; `ret_int` that the integer claims alone do not decide it; `ret_funcSim`
what `checkFuncR_sound` gives (a simulation at the relation that carries pointer validity, `FuncSimV`), with no hypothesis but that
decision and the bound on the calldata.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.WordKernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def retPre : HFunc :=
    { name := "return_value__g7f54",
      params := [(243, Fe.Sonatina.Ty.int 256), (245, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(247, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 245)) },
                            { dsts := [(248, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 248) 431 434) },
                 { id := 431,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 434,
                   phis := [],
                   body := [{ dsts := [(239, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 239) 435 436) },
                 { id := 435,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 65) },
                 { id := 436,
                   phis := [],
                   body := [{ dsts := [(240, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 247)) },
                            { dsts := [(241, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 240)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.var 247)) },
                            { dsts := [(83, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 247)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 83) 109 111) },
                 { id := 109,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 111,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(85, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 85,
                                           Fe.Sonatina.Operand.var 243,
                                           Fe.Sonatina.Operand.var 245]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 241) (Fe.Sonatina.Operand.var 247)) }] }

def retPost : HFunc :=
    { name := "return_value__g7f54",
      params := [(243, Fe.Sonatina.Ty.int 256), (245, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(247, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 245)) },
                            { dsts := [(248, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 248) 431 434) },
                 { id := 431,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 434,
                   phis := [],
                   body := [{ dsts := [(239, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 239) 435 436) },
                 { id := 435,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 65) },
                 { id := 436,
                   phis := [],
                   body := [{ dsts := [(240, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 247)) },
                            { dsts := [(241, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 240)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.var 247)) },
                            { dsts := [(83, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 247)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 111) },
                 { id := 111,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(85, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 85,
                                           Fe.Sonatina.Operand.var 243,
                                           Fe.Sonatina.Operand.var 245]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmReturn (Fe.Sonatina.Operand.var 241) (Fe.Sonatina.Operand.var 247)) }] }

theorem ret_check : checkFuncR [] [] [] retPre retPost = true := by decide +kernel

/-- The integer claims alone decide no condition the step made a jump: `wfRB` with no claim about the words refuses. -/
theorem ret_int : (match decideOf retPre retPost with
    | some L => wfRB retPre (deriveHint retPre []) [] L
    | none => true) = false := by decide +kernel

theorem ret_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I retPost retPre :=
  checkFuncR_sound ret_check c I hc hg hcf

-- the other way round is no refinement the check accepts
example : checkFuncR [] [] [] retPost retPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.BranchPrune.WordKernel
