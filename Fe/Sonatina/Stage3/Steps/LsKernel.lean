import Fe.Sonatina.Stage3.Steps.LoadStore

/-!
# A real `load_store` step checked by the kernel (`s3/loops`)

`contract_runtime_root_Decoder` of `abi_decode_input_len_bound/Decoder` (corpus v21 `top265`, the runtime section, place 34), before and
after its `load_store` step, as the handover reader reads them: the step removes a dead `evm_malloc` of 32 bytes, its `ptr_to_int` and the
`mstore` of a constant through it, before a revert (hops 3 and 4 of the check: a store into a write-only root, then the allocation).
`check` is `LoadStore.checkFunc` decided by the kernel, `checkUpdate` the step's check on the section, and `objRefines` what
`checkUpdate_sound` gives from it: the object with the function put back is refined by the object after the step under the conditions of
the frame (`ObjRefinesQ`; the check uses only the code owner's account, for a stored value forwarded to a load), with no hypothesis on
the calldata, the code or the loops.
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Decoder

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def structs : List (String × List Ty) :=
[("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_1", [Fe.Sonatina.Ty.int 256]),
 ("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_3", [Fe.Sonatina.Ty.int 256]),
 ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_5", []),
 ("layout_6", [Fe.Sonatina.Ty.struct "layout_5"])]
def globals : List HGlobal :=
[]
def pre : HFunc :=
{ name := "contract_runtime_root_Decoder",
  params := [],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.imm 256 4)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
             { id := 2,
               phis := [],
               body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 0]) },
                        { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 224)
                                      (Fe.Sonatina.Operand.var 4)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 6)
                           (some 3)
                           [(Fe.Sonatina.Operand.imm 256 1, 9),
                            (Fe.Sonatina.Operand.imm 256 2, 118),
                            (Fe.Sonatina.Operand.imm 256 3, 226)]) },
             { id := 3,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 9,
               phis := [],
               body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(139, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 139) 11 10) },
             { id := 10,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 11,
               phis := [],
               body := [{ dsts := [(179, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(180, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 179)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 180)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551553)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 118,
               phis := [],
               body := [{ dsts := [(81, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 81)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 120 119) },
             { id := 119,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 120,
               phis := [],
               body := [{ dsts := [(184, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(185, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 184)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 185)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551553)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 226,
               phis := [],
               body := [{ dsts := [(195, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(196, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 195)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 196) 228 227) },
             { id := 227,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 228,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert
                           (Fe.Sonatina.Operand.imm 256 0)
                           (Fe.Sonatina.Operand.imm 256 0)) }] }
def post : HFunc :=
{ name := "contract_runtime_root_Decoder",
  params := [],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(2, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.imm 256 4)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2) 3 2) },
             { id := 2,
               phis := [],
               body := [{ dsts := [(4, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 0]) },
                        { dsts := [(6, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 224)
                                      (Fe.Sonatina.Operand.var 4)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 6)
                           (some 3)
                           [(Fe.Sonatina.Operand.imm 256 1, 9),
                            (Fe.Sonatina.Operand.imm 256 2, 118),
                            (Fe.Sonatina.Operand.imm 256 3, 226)]) },
             { id := 3,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 9,
               phis := [],
               body := [{ dsts := [(11, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(139, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 11)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 139) 11 10) },
             { id := 10,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 11,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 118,
               phis := [],
               body := [{ dsts := [(81, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(142, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 81)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 142) 120 119) },
             { id := 119,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 120,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 226,
               phis := [],
               body := [{ dsts := [(195, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(196, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 195)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 196) 228 227) },
             { id := 227,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 228,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert
                           (Fe.Sonatina.Operand.imm 256 0)
                           (Fe.Sonatina.Operand.imm 256 0)) }] }

theorem check : LoadStore.checkFunc structs globals pre post = true := by decide +kernel

/-- A section made of the function after the step, and the object of two of them. -/
def sec : HSection := ⟨⟨structs, [post], none, globals⟩, "contract_runtime_root_Decoder", []⟩

theorem checkUpdate : LoadStore.checkUpdate ⟨sec, sec⟩ [pre] [pre] = true := by decide +kernel

theorem objRefines (rc ic : ByteArray) :
    ObjRefinesQ rc ic ⟨sec.update [pre], sec.update [pre]⟩ ⟨sec, sec⟩ :=
  LoadStore.checkUpdate_sound rc ic checkUpdate

-- the other way round is no refinement the check accepts (the output lacks a statement the input has)
example : LoadStore.checkFunc structs globals post pre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Decoder

namespace Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Forward

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! Three small pairs, as the handover reader reads their text (`LsTests.lean`): a load forwarded from an `mstore` of the same block with
the store kept (hops 1 and 2), the same with the store and the `alloca` dead (all four hops), and an aggregate stored and loaded back.
And a storage load forwarded from an `evm_sstore` of the same slot (hop 0 with facts from stores), with its mutants. -/

def structs : List (String × List Ty) := [("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256])]

def keepPre : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 0)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 1]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 2]) }] }

def keepPost : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 0)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 1]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 0]) }] }

def deadPre : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 0)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(2, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1) (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 2]) }] }

def deadPost : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 0]) }] }

def aggPre : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.struct "layout_2")],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_2"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_2")) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 0)
                                      (Fe.Sonatina.Ty.struct "layout_2")) },
                        { dsts := [(4, Fe.Sonatina.Ty.struct "layout_2")],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Ty.struct "layout_2")) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 4]) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 1]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmStop) }] }

def aggPost : HFunc :=
{ name := "f",
  params := [(0, Fe.Sonatina.Ty.struct "layout_2")],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(1, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_2"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_2")) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 1)
                                      (Fe.Sonatina.Operand.var 0)
                                      (Fe.Sonatina.Ty.struct "layout_2")) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 0]) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.call "g" [Fe.Sonatina.Operand.var 1]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmStop) }] }

theorem keep_check : LoadStore.checkFunc [] [] keepPre keepPost = true := by decide +kernel
theorem dead_check : LoadStore.checkFunc [] [] deadPre deadPost = true := by decide +kernel
theorem agg_check : LoadStore.checkFunc structs [] aggPre aggPost = true := by decide +kernel

/-- A section made of a function, and the step's object. -/
def sec (f : HFunc) : HSection := ⟨⟨structs, [f], none, []⟩, "f", []⟩

theorem dead_objRefines (rc ic : ByteArray) :
    ObjRefinesQ rc ic ⟨(sec deadPost).update [deadPre], (sec deadPost).update [deadPre]⟩ ⟨sec deadPost, sec deadPost⟩ :=
  LoadStore.checkUpdate_sound rc ic (by decide +kernel)

-- the mutants of `LsTests.lean`: the value forwarded across a call, a wrong value, the store removed while the load reads it
example : LoadStore.checkFunc [] [] keepPre { keepPost with blocks := keepPost.blocks.map fun b =>
    { b with term := .base (.ret [.imm 256 1]) } } = false := by decide +kernel
example : LoadStore.checkFunc [] [] keepPost keepPre = false := by decide +kernel
example : LoadStore.checkFunc [] [] deadPre { deadPre with blocks := deadPre.blocks.map fun b =>
    { b with body := b.body.drop 1 } } = false := by decide +kernel

/-- A function `f(v0.i256) -> i256` of one block, the body `bs`, returning `r`. -/
def stoFn (bs : List HStmt) (r : Operand) : HFunc :=
  { name := "f", params := [(0, .int 256)], rets := [.int 256],
    blocks := [{ id := 0, phis := [], body := bs, term := .base (.ret [r]) }] }

def mul1 : HStmt := { dsts := [(1, .int 256)], inst := .base (.bin .mul (.var 0) (.imm 256 2)) }
def sstore0 (v : Operand) : HStmt := { dsts := [], inst := .base (.evm .sstore [.imm 256 0, v]) }
def sload2 : HStmt := { dsts := [(2, .int 256)], inst := .base (.evm .sload [.imm 256 0]) }
def callG : HStmt := { dsts := [], inst := .base (.call "g" [.var 0]) }

/-- `v1 = mul v0 2`, stored at slot 0 and loaded back as `v2`, which is returned; after the step, `v1` is returned. -/
def stoPre : HFunc := stoFn [mul1, sstore0 (.var 1), sload2] (.var 2)
def stoPost : HFunc := stoFn [mul1, sstore0 (.var 1)] (.var 1)

theorem sto_check : LoadStore.checkFunc [] [] stoPre stoPost = true := by decide +kernel

/-- The store-to-load step refines at an account that exists (without it the store writes nothing and the load reads 0). -/
theorem sto_objRefines (rc ic : ByteArray) :
    ObjRefinesQ rc ic ⟨(sec stoPost).update [stoPre], (sec stoPost).update [stoPre]⟩ ⟨sec stoPost, sec stoPost⟩ :=
  LoadStore.checkUpdate_sound rc ic (by decide +kernel)

-- mutants: a stored parameter (it may be a pointer, which a load reads back as an integer), a call between the store and the load
example : LoadStore.checkFunc [] [] (stoFn [sstore0 (.var 0), sload2] (.var 2)) (stoFn [sstore0 (.var 0)] (.var 0)) = false := by
  decide +kernel
example : LoadStore.checkFunc [] [] (stoFn [mul1, sstore0 (.var 1), callG, sload2] (.var 2))
    (stoFn [mul1, sstore0 (.var 1), callG] (.var 1)) = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Forward
