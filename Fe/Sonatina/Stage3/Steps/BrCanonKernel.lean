import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.Stage3.Steps.GepFold

/-!
# Real optimized functions, checked by the kernel (`s3/brcanon`)

Four functions of corpus v20 at `-O1`, before and after their step, as the handover reader reads them: `bump_halt` of
`top265/lane_holds_before_halts/C` (`ne x y` to `eq x y`), `copy_from` of `feproofs/O1/Precompiles/Modexp` (`ne x 0` to `is_zero x`),
`try_new_zeroed` of the same (`eq x 1.i1` to `x`), and `hash_calldata` of `top265/encode_msg_calldata/Echo` (`gep v 0 0` to
`bitcast v`, at the struct table of its section).  Each `*_check` is the checker decided by the kernel; each `*_funcSim` is what
`checkFunc_sound` gives from it, with no hypothesis but that decision.
-/

namespace Fe.Sonatina.Stage3.Place.BrCanon.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def neEqPre : HFunc :=
    { name := "bump_halt",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256)),
                 (1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_4"))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 0) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(14, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 14)
                                          (Fe.Sonatina.Operand.imm 256 255)) },
                            { dsts := [(17, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 14)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 17) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "standalone_lane_holds_before_halts__lane_holds_before_halts__halt_fef3"
                                          [Fe.Sonatina.Operand.var 1]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def neEqPost : HFunc :=
    { name := "bump_halt",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256)),
                 (1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_4"))],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 0) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(14, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 14)
                                          (Fe.Sonatina.Operand.imm 256 255)) },
                            { dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 14)
                                          (Fe.Sonatina.Operand.var 16)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 3 2) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 3,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.var 16)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "standalone_lane_holds_before_halts__lane_holds_before_halts__halt_fef3"
                                          [Fe.Sonatina.Operand.var 1]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def neZeroPre : HFunc :=
    { name := "copy_from",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1")),
                 (46, Fe.Sonatina.Ty.int 256),
                 (47, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 8) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(10, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 47)
                                          (Fe.Sonatina.Operand.var 9)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 10) 4 15) },
                 { id := 15,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(14, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(15, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 47)) },
                            { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 253)
                                          (Fe.Sonatina.Operand.var 47)) },
                            { dsts := [(53, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 52)
                                          (Fe.Sonatina.Operand.imm 256 0)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 53) 40 8) },
                 { id := 40,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 15,
                                           Fe.Sonatina.Operand.var 46,
                                           Fe.Sonatina.Operand.var 51]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def neZeroPost : HFunc :=
    { name := "copy_from",
      params := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1")),
                 (46, Fe.Sonatina.Ty.int 256),
                 (47, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 8) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(10, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 47)
                                          (Fe.Sonatina.Operand.var 9)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 10) 4 15) },
                 { id := 15,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(14, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(15, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 14) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(51, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 47)) },
                            { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 253)
                                          (Fe.Sonatina.Operand.var 47)) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 52)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 54) 8 40) },
                 { id := 40,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mcopy)
                                          [Fe.Sonatina.Operand.var 15,
                                           Fe.Sonatina.Operand.var 46,
                                           Fe.Sonatina.Operand.var 51]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def eqOnePre : HFunc :=
    { name := "try_new_zeroed",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(15, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.imm 256 2305843009213693951)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 22 11) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(60, Fe.Sonatina.Ty.int 1), (61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_alloc_bytes" [Fe.Sonatina.Operand.var 44]) },
                            { dsts := [(54, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 60)
                                          (Fe.Sonatina.Operand.imm 1 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 54) 13 22) },
                 { id := 13,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.var 44)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 61, Fe.Sonatina.Operand.var 0]) },
                 { id := 22,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) }] }

def eqOnePost : HFunc :=
    { name := "try_new_zeroed",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(15, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.imm 256 2305843009213693951)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 15) 22 11) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [(44, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(60, Fe.Sonatina.Ty.int 1), (61, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_alloc_bytes" [Fe.Sonatina.Operand.var 44]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 60) 13 22) },
                 { id := 13,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 61)
                                          (Fe.Sonatina.Operand.var 44)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 61, Fe.Sonatina.Operand.var 0]) },
                 { id := 22,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) }] }


theorem neEq_check : checkFunc neEqPre neEqPost = true := by decide +kernel
theorem neZero_check : checkFunc neZeroPre neZeroPost = true := by decide +kernel
theorem eqOne_check : checkFunc eqOnePre eqOnePost = true := by decide +kernel

theorem neEq_funcSim (c : H.Ctx) (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injSub c I) neEqPost neEqPre :=
  checkFunc_sound neEq_check c I

theorem neZero_funcSim (c : H.Ctx) (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injSub c I) neZeroPost neZeroPre :=
  checkFunc_sound neZero_check c I

theorem eqOne_funcSim (c : H.Ctx) (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injSub c I) eqOnePost eqOnePre :=
  checkFunc_sound eqOne_check c I

/-- A section made of the function, and the same for an object. -/
def sec (f : HFunc) : HSection := ⟨⟨[], [f], none, []⟩, "neZero", []⟩

theorem neZero_checkUpdate : checkUpdate ⟨sec neZeroPost, sec neZeroPost⟩ [neZeroPre] [neZeroPre] = true := by
  decide +kernel

theorem neZero_objRefines :
    ObjRefines ⟨(sec neZeroPost).update [neZeroPre], (sec neZeroPost).update [neZeroPre]⟩
      ⟨sec neZeroPost, sec neZeroPost⟩ :=
  checkUpdate_sound neZero_checkUpdate

/-- The other direction is refused; a changed return type too. -/
example : checkFunc neEqPost neEqPre = false := by decide +kernel
example : checkFunc eqOnePre { eqOnePost with rets := [.int 256] } = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.BrCanon.Kernel

namespace Fe.Sonatina.Stage3.Place.GepFold.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The struct types the function names (its section's table, as far as it is used). -/
def structs : List (String × List Ty) := [("layout_0", [.int 256]), ("layout_1", [.int 256, .int 256, .int 256])]

def echoPre : HFunc :=
    { name := "hash_calldata",
      params := [],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(33, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 34)
                                          (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(44, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 44)
                                          (Fe.Sonatina.Operand.var 34)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(45, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.var 22)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(46, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 46)
                                          (Fe.Sonatina.Operand.var 22)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "calldatacopy"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 22]) },
                            { dsts := [(13, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(14, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 13) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 34, Fe.Sonatina.Operand.var 14]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 27]) }] }

def echoPost : HFunc :=
    { name := "hash_calldata",
      params := [],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(0, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(33, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 33)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 34)
                                          (Fe.Sonatina.Operand.var 22)) },
                            { dsts := [(44, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 44)
                                          (Fe.Sonatina.Operand.var 34)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(45, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.var 22)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(46, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 46)
                                          (Fe.Sonatina.Operand.var 22)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "calldatacopy"
                                          [Fe.Sonatina.Operand.var 0,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.imm 256 0,
                                           Fe.Sonatina.Operand.var 22]) },
                            { dsts := [(13, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 0)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(14, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 13) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(27, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.keccak256)
                                          [Fe.Sonatina.Operand.var 34, Fe.Sonatina.Operand.var 14]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 27]) }] }

theorem echo_check : checkFunc structs echoPre echoPost = true := by decide +kernel

theorem echo_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) echoPost echoPre :=
  checkFunc_sound echo_check c I hc

/-- Without the struct table the offset of the `gep` through the struct is not defined, and the pair is refused. -/
example : checkFunc [] echoPre echoPost = false := by decide +kernel

/-- The other direction is refused. -/
example : checkFunc structs echoPost echoPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.GepFold.Kernel
