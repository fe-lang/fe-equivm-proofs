import Fe.Sonatina.Stage3.Steps.GvnPrune

/-!
# Real functions with branches `gvn_prune` decided, checked by the kernel (`s3/gvn`, stage G4)

Two functions of the corpus (v21, place 47, the `gvn` pass) before and after their `gvn_prune` step, as the handover reader reads them.
`decode_from__ge547` of `msg_struct_sol_compat/Wrapper` (`top265`, runtime section): `block0` ends in `br v44 block31 block32` with
`v44 = lt v43 v1`, `v43 = add v1 32`; `block32` is entered only on the slot `v44 = 0` and holds `v18 = lt v43 v1`, the same
instruction, whose `br v18 block13 block23` the step makes `jump block23` (`block13` is still reached from `block23`).
`return_value__g7f54` of `WETH9/WETH9` (`feproofs/O1`, runtime section): `v247 = add 32 v245`, `v87 = sub v247 32` is `v245`, so
`v106 = gt v245 v87` compares a value with itself and `br v106 block156 block158` becomes `jump block158`, with the revert block `block156`
removed.  `*_check` is the checker decided by the kernel (the section's struct types and globals); `*_funcSim` is what
`checkFunc_sound` gives from it: the output refines the input at `Rel.eqSubV` (for the calls that keep pointers valid), for every
context that has that module's structs and globals, with no other hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.GvnPrune.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The pin: `decode_from__ge547` -/

namespace Pin

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.struct "layout_0", Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_4", [Fe.Sonatina.Ty.struct "layout_0"]),
     ("layout_5", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.struct "layout_0") 2]),
     ("layout_6", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_7", []),
     ("layout_8", [Fe.Sonatina.Ty.struct "layout_7"]),
     ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_10", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    []

/-- The function before the step. -/
def pre : HFunc :=
    { name := "decode_from__ge547",
      params := [(1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(44, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 44) 31 32) },
                 { id := 13,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 15,
                   phis := [],
                   body := [{ dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 1]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 34]) },
                 { id := 23,
                   phis := [],
                   body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 19)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 29) 13 15) },
                 { id := 31,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 32,
                   phis := [],
                   body := [{ dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 18) 13 23) }] }

/-- The function after the step. -/
def post : HFunc :=
    { name := "decode_from__ge547",
      params := [(1, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(43, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(44, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 44) 31 32) },
                 { id := 13,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
                 { id := 15,
                   phis := [],
                   body := [{ dsts := [(34, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.calldataLoad)
                                          [Fe.Sonatina.Operand.var 1]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 34]) },
                 { id := 23,
                   phis := [],
                   body := [{ dsts := [(19, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                            { dsts := [(29, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 19)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 29) 13 15) },
                 { id := 31,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 32,
                   phis := [],
                   body := [{ dsts := [(18, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 43)
                                          (Fe.Sonatina.Operand.var 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 23) }] }

theorem pin_check : checkFunc structs globals pre post = true := by decide +kernel

theorem pin_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSimV c I post pre :=
  checkFunc_sound pin_check c I hc hg

-- the other way round is no refinement the check accepts (the output has the branch the input decided)
example : checkFunc structs globals post pre = false := by decide +kernel

end Pin

/-! ## A value against itself: `return_value__g7f54` -/

namespace Self

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_5", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 256]),
     ("layout_6", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 256]),
     ("layout_7", [Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_8", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_9", []),
     ("layout_10", [Fe.Sonatina.Ty.struct "layout_9"]),
     ("layout_11", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256]),
     ("layout_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    []

/-- The function before the step. -/
def pre : HFunc :=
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
                   body := [{ dsts := [(87, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(222, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.var 87)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.var 222)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(106, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 245)
                                          (Fe.Sonatina.Operand.var 87)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 106) 156 158) },
                 { id := 156,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 158,
                   phis := [],
                   body := [{ dsts := [(85, Fe.Sonatina.Ty.int 256)],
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

/-- The function after the step. -/
def post : HFunc :=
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
                   body := [{ dsts := [(87, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.imm 256 32)) },
                            { dsts := [(222, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 247)
                                          (Fe.Sonatina.Operand.var 87)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 241)
                                          (Fe.Sonatina.Operand.var 222)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(106, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 245)
                                          (Fe.Sonatina.Operand.var 87)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 158) },
                 { id := 158,
                   phis := [],
                   body := [{ dsts := [(85, Fe.Sonatina.Ty.int 256)],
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

theorem self_check : checkFunc structs globals pre post = true := by decide +kernel

theorem self_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSimV c I post pre :=
  checkFunc_sound self_check c I hc hg

-- the other way round is no refinement the check accepts (the output has the branch the input decided)
example : checkFunc structs globals post pre = false := by decide +kernel

end Self

end Fe.Sonatina.Stage3.Place.GvnPrune.Kernel
