import Fe.Sonatina.Stage3.Steps.BranchPruneRange

/-!
# Real optimized functions that only the definitions of operands decide (`s3/rangerel`, `range_branch_simplify`)

`tail_input` of `abi_bounded_input_len_untrusted`'s `Decoder` (corpus v21 `top265`), before and after its `range_branch_simplify`
step, as the handover reader reads them.  `v114 = sub v108 v102` of two `ptr_to_int`s (pointers in H, so no integer claim), then in
`block7` `v116 = sub v114 32` and the branch on `lt v114 32`, whose false edge bounds `v114`'s word below by `32`; in `block8`,
`lt v114 v116` is false: `v116` is `v114 - 32` by its definition, which does not wrap where `v114 ≥ 32`
(`RangeRel.decidedRel`), and the step made the branch the jump to `block51`.  The intervals alone do not decide it (`tail_claims`:
`v116`'s word may be anything).  `tail_check` is the checker decided by the kernel; `tail_funcSim` what `checkFuncR_sound` gives, with no
hypothesis but that decision and the bound on the calldata.

`from_slice` of `mem_vec`'s `VecContract` (corpus v21 `top265`), with the record of its step (`vecRec`, the compiler's claims, which the
check does not trust): in `block159`, `is_zero (and v288 31)` is true, `v288 = add 32 v283` and `v283 = shl 5 v281` being multiples of
`32` (`RangeRel.decidedAlign`: the low zero bits of a definition, here across three blocks), and in `block314`, `lt (add v276 1) v276` is
false, the recorded loop bound `v276 ≤ 2 ^ 256 - 2` excluding the wrap (`RangeRel.decidedRel`).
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
    decidedIW (deriveHint tailPre []) (wordHint tailPre (hintPre tailPre) []) b 0 s 119) = some none := by decide +kernel

theorem tail_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I tailPost tailPre :=
  checkFuncR_sound tail_check c I hc hg hcf

-- the other way round is no refinement the check accepts
example : checkFuncR [] [] [] tailPost tailPre = false := by decide +kernel

/-- The record of `from_slice`'s step (the compiler's unsigned claims at the blocks' entries, `RangeRecord.hintOf`). -/
def vecRec : Hint :=
    [(0, []),
     (40,
      [(283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 })]),
     (52, []),
     (54,
      [(283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 })]),
     (103, []),
     (104, [(283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 })]),
     (123,
      [(276, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639934 }),
       (281, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }),
       (283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 }),
       (293, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 })]),
     (136, []),
     (140, [(288, { lo := 32, hi := 18446744073709551584 })]),
     (147, [(288, { lo := 32, hi := 18446744073709551584 })]),
     (149, [(288, { lo := 32, hi := 18446744073709551584 })]),
     (154, [(281, { lo := 0, hi := 0 }), (288, { lo := 32, hi := 18446744073709551584 })]),
     (159, [(288, { lo := 32, hi := 18446744073709551584 })]),
     (167,
      [(276, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639934 }),
       (281, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }),
       (283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 })]),
     (22, []),
     (25,
      [(184, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (276, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639934 }),
       (281, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }),
       (283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 })]),
     (293, []),
     (302,
      [(184, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (276, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639934 }),
       (281, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }),
       (283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 })]),
     (314,
      [(276, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639934 }),
       (281, { lo := 1, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639935 }),
       (283, { lo := 0, hi := 115792089237316195423570985008687907853269984665640564039457584007913129639904 }),
       (288, { lo := 32, hi := 18446744073709551584 })])]

def vecPre : HFunc :=
    { name := "from_slice",
      params := [(280, Fe.Sonatina.Ty.int 256), (281, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(283, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 281)) },
                            { dsts := [(284, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 251)
                                          (Fe.Sonatina.Operand.var 281)) },
                            { dsts := [(295, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 284)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 295) 104 103) },
                 { id := 40,
                   phis := [],
                   body := [{ dsts := [(140, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 140) 52 54) },
                 { id := 52,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 65) },
                 { id := 54,
                   phis := [],
                   body := [{ dsts := [(141, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 288)) },
                            { dsts := [(142, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 141)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.var 288)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.var 281)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(279, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 279) 159 167) },
                 { id := 103,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 104,
                   phis := [],
                   body := [{ dsts := [(288, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 283)) },
                            { dsts := [(289, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 289) 103 40) },
                 { id := 122,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 123,
                   phis := [],
                   body := [{ dsts := [(278, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 293)
                                          (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 278) 167 159) },
                 { id := 136, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
                 { id := 140,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 142, Fe.Sonatina.Operand.var 288]) },
                 { id := 147,
                   phis := [],
                   body := [{ dsts := [(174, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 142) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(175, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 174)
                                          (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 175) 140 136) },
                 { id := 149,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 279) 154 147) },
                 { id := 154,
                   phis := [],
                   body := [{ dsts := [(172, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 172) 147 136) },
                 { id := 159,
                   phis := [],
                   body := [{ dsts := [(164, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 31)) },
                            { dsts := [(256, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 164)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 256) 149 136) },
                 { id := 167,
                   phis := [{ dst := 276,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 54), (Fe.Sonatina.Operand.var 293, 123)] }],
                   body := [{ dsts := [(184, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(185, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 280)
                                          (Fe.Sonatina.Operand.var 184)) },
                            { dsts := [(291, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 251)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(296, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 291)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 296) 25 22) },
                 { id := 22,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 25,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 185) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(234, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 184)
                                          (Fe.Sonatina.Operand.var 283)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 234) 293 302) },
                 { id := 293,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 302,
                   phis := [],
                   body := [{ dsts := [(236, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 283)
                                          (Fe.Sonatina.Operand.var 184)) },
                            { dsts := [(237, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 236)) },
                            { dsts := [(266, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 9)
                                          (Fe.Sonatina.Operand.var 184)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 237) 293 314) },
                 { id := 314,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 266)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(293, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 276)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(294, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 293)
                                          (Fe.Sonatina.Operand.var 276)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 294) 122 123) }] }

def vecPost : HFunc :=
    { name := "from_slice",
      params := [(280, Fe.Sonatina.Ty.int 256), (281, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(283, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 281)) },
                            { dsts := [(284, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 251)
                                          (Fe.Sonatina.Operand.var 281)) },
                            { dsts := [(295, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 284)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 295) 104 103) },
                 { id := 40,
                   phis := [],
                   body := [{ dsts := [(140, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 140) 52 54) },
                 { id := 52,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 65) },
                 { id := 54,
                   phis := [],
                   body := [{ dsts := [(141, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 288)) },
                            { dsts := [(142, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 141)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.var 288)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.var 281)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 142)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(279, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 279) 159 167) },
                 { id := 103,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 104,
                   phis := [],
                   body := [{ dsts := [(288, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 283)) },
                            { dsts := [(289, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 289) 103 40) },
                 { id := 123,
                   phis := [],
                   body := [{ dsts := [(278, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 293)
                                          (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 278) 167 159) },
                 { id := 136, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
                 { id := 140,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 142, Fe.Sonatina.Operand.var 288]) },
                 { id := 147,
                   phis := [],
                   body := [{ dsts := [(174, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 142) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(175, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 174)
                                          (Fe.Sonatina.Operand.var 281)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 175) 140 136) },
                 { id := 149,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 279) 154 147) },
                 { id := 154,
                   phis := [],
                   body := [{ dsts := [(172, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 32)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 172) 147 136) },
                 { id := 159,
                   phis := [],
                   body := [{ dsts := [(164, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 288)
                                          (Fe.Sonatina.Operand.imm 256 31)) },
                            { dsts := [(256, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 164)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 149) },
                 { id := 167,
                   phis := [{ dst := 276,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 54), (Fe.Sonatina.Operand.var 293, 123)] }],
                   body := [{ dsts := [(184, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(185, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 280)
                                          (Fe.Sonatina.Operand.var 184)) },
                            { dsts := [(291, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 251)
                                          (Fe.Sonatina.Operand.var 276)) },
                            { dsts := [(296, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 291)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 296) 25 22) },
                 { id := 22,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 25,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 185) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(234, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 184)
                                          (Fe.Sonatina.Operand.var 283)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 234) 293 302) },
                 { id := 293,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 302,
                   phis := [],
                   body := [{ dsts := [(236, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 283)
                                          (Fe.Sonatina.Operand.var 184)) },
                            { dsts := [(237, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.imm 256 32)
                                          (Fe.Sonatina.Operand.var 236)) },
                            { dsts := [(266, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 9)
                                          (Fe.Sonatina.Operand.var 184)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 237) 293 314) },
                 { id := 314,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 266)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(293, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 276)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(294, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 293)
                                          (Fe.Sonatina.Operand.var 276)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 123) }] }

theorem vec_check : checkFuncR [] [] vecRec vecPre vecPost = true := by decide +kernel

/-- Without the definitions, the claims decide neither condition: `is_zero` of a value in `[0, 31]`. -/
theorem vec_claims : ((vecPre.block? 159).bind fun b => b.body[1]?.map fun s =>
    decidedIW (deriveHint vecPre vecRec) (wordHint vecPre (hintPre vecPre) vecRec) b 1 s 256) = some none := by decide +kernel

theorem vec_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I vecPost vecPre :=
  checkFuncR_sound vec_check c I hc hg hcf

/-- Without the record too: the bound `v276 ≤ 2 ^ 256 - 2` of the loop's header phi is found by the claims around loops
    (`RangeH.loopHintT`). -/
theorem vec_check_nil : checkFuncR [] [] [] vecPre vecPost = true := by decide +kernel

theorem vec_funcSim_nil (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) (hcf : CalldataFits I) :
    FuncSimV c I vecPost vecPre :=
  checkFuncR_sound vec_check_nil c I hc hg hcf

end Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel
