import Fe.Sonatina.Stage3.Steps.BranchPruneRange

/-!
# A real optimized function that only the definition of an operand decides (`s3/rangerel`, `range_branch_simplify`)

`tail_input` of `abi_bounded_input_len_untrusted`'s `Decoder` (corpus v21 `top265`), before and after its `range_branch_simplify`
step, as the handover reader reads them.  `v114 = sub v108 v102` of two `ptr_to_int`s (pointers in H, so no integer claim), then in
`block7` `v116 = sub v114 32` and the branch on `lt v114 32`, whose false edge bounds `v114`'s word below by `32`; in `block8`,
`lt v114 v116` is false: `v116` is `v114 - 32` by its definition, which does not wrap where `v114 ≥ 32`
(`RangeRel.decidedRel`), and the step made the branch the jump to `block51`.  The intervals alone do not decide it (`tail_claims`:
`v116`'s word may be anything).  `tail_check` is the checker decided by the kernel; `tail_funcSim` what `checkFuncR_sound` gives, with no
hypothesis but that decision and the bound on the calldata.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH

def tailPre : HFunc :=
    { name := "tail_input",
      params := [(113, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(101, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(102, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 101)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(107, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(108, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 107)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.imm 256 6210279)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(114, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.var 102)) },
                            { dsts := [(115, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.var 102)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 115) 6 7) },
                 { id := 6,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(116, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(117, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 117) 6 8) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(119, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.var 116)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 119) 6 51) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(136, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 136)
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(137, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 137)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(138, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 138)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(139, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1,
                                         Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 139)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(140, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1,
                                         Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 140)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def tailPost : HFunc :=
    { name := "tail_input",
      params := [(113, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(101, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(102, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 101)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(107, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(108, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 107)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.imm 256 6210279)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(114, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.var 102)) },
                            { dsts := [(115, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Operand.var 102)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 115) 6 7) },
                 { id := 6,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 7,
                   phis := [],
                   body := [{ dsts := [(116, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(117, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 117) 6 8) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(119, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Operand.var 116)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 51) },
                 { id := 51,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Operand.var 114)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(136, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 136)
                                          (Fe.Sonatina.Operand.var 102)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(137, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 137)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(138, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 138)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(139, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1,
                                         Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 139)
                                          (Fe.Sonatina.Operand.var 108)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(140, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_8"))
                                        (Fe.Sonatina.Operand.var 113)
                                        [Fe.Sonatina.Operand.imm 64 0,
                                         Fe.Sonatina.Operand.imm 64 1,
                                         Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 140)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

theorem tail_check : checkFuncR [] [] [] tailPre tailPost = true := by decide +kernel

/-- The claims alone (integer or word) do not decide `lt v114 v116` in `block8`. -/
theorem tail_claims : ((tailPre.block? 8).bind fun b => b.body.head?.map fun s =>
    decidedIW (deriveHint tailPre []) (wordHint tailPre []) b 0 s 119) = some none := by decide +kernel

theorem tail_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I tailPost tailPre :=
  checkFuncR_sound tail_check c I hc hg hcf

-- the other way round is no refinement the check accepts
example : checkFuncR [] [] [] tailPost tailPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel
