import Fe.Sonatina.Stage3.Steps.KbAlias

/-!
# A real decoder step that only the guarded difference justifies (`s3/wordclaims`, tier 2, `known_bits_simplify`)

`array_view__g82cf` of `Viewer` (corpus v21 `top265/abi_array_view`), before and after its first `known_bits_simplify` step, as the
handover reader reads them.  `v58` is an `i256` parameter, which may hold a pointer, and `v6` the calldata size; block 10 is entered
only on the false edge of `gt v58 v6`, so `word v58 ≤ v6`, and there `v57 = sub v6 v58` is the integer `v6 − word v58`, below
`2 ^ 64`: the step removed `v61 = and v57 (2 ^ 64 − 1)` (and the identity `v62 = or v16 0`).  No interval of `v58` is known, so the
integer claims say nothing of `v57`.  `view_check` is the checker decided by the kernel (no record); `view_int` that without the
claims about the words (which keep the comparison) the checker refuses; `view_funcSim` what `checkFunc_sound` gives (a simulation at
the relation that carries pointer validity, `FuncSimV`), with no hypothesis but that decision and the bound on the calldata.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.GuardKernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def viewPre : HFunc :=
    { name := "array_view__g82cf",
      params := [(58, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(8, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 6)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 8) 11 10) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Operand.var 58)) },
                            { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 57)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 11) },
                 { id := 11,
                   phis := [{ dst := 16,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 61, 10)] }],
                   body := [{ dsts := [(62, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.or)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.var 62)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 28 31) },
                 { id := 28,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 30,
                   phis := [],
                   body := [{ dsts := [(28, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 28]) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 62)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 33) 48 51) },
                 { id := 31,
                   phis := [],
                   body := [{ dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 62)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 25) 28 30) },
                 { id := 48,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 50,
                   phis := [],
                   body := [{ dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(38, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 29)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 38]) },
                            { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 62)
                                          (Fe.Sonatina.Operand.var 36)) },
                            { dsts := [(48, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 53)) },
                            { dsts := [(49, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.var 48)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 49) 58 60) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 62)
                                          (Fe.Sonatina.Operand.var 29)) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 34)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 35) 48 50) },
                 { id := 58,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 60,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.var 58, Fe.Sonatina.Operand.var 36, Fe.Sonatina.Operand.var 39]) }] }

def viewPost : HFunc :=
    { name := "array_view__g82cf",
      params := [(58, Fe.Sonatina.Ty.int 256), (1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(8, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 6)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 8) 11 10) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Operand.var 58)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 11) },
                 { id := 11,
                   phis := [{ dst := 16,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 57, 10)] }],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 22) 28 31) },
                 { id := 28,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 30,
                   phis := [],
                   body := [{ dsts := [(28, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 28]) },
                            { dsts := [(33, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 33) 48 51) },
                 { id := 31,
                   phis := [],
                   body := [{ dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.var 1)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 25) 28 30) },
                 { id := 48,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 50,
                   phis := [],
                   body := [{ dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(38, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 58)
                                          (Fe.Sonatina.Operand.var 29)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 38]) },
                            { dsts := [(53, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.var 36)) },
                            { dsts := [(48, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 53)) },
                            { dsts := [(49, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.var 48)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 49) 58 60) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Operand.var 29)) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 34)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 35) 48 50) },
                 { id := 58,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 60,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.var 58, Fe.Sonatina.Operand.var 36, Fe.Sonatina.Operand.var 39]) }] }

theorem view_check : checkFunc false [] [] [] viewPre viewPost = true := by decide +kernel

/-- Without claims about the words the comparison `gt v58 v6` is not kept (`v58` has no claim), so the mask is not redundant. -/
theorem view_int : aliasWf .int viewPre (deriveHint viewPre []) [] (aliases .int viewPre (deriveHint viewPre []) viewPost) = false := by
  decide +kernel

theorem view_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I viewPost viewPre :=
  checkFunc_sound view_check c I hc hg hcf fun h => by cases h

example : checkFunc false [] [] [] viewPost viewPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.KbAlias.GuardKernel
