import Fe.Sonatina.Stage3.Steps.Gvn

/-!
# A real function with a phi inserted, checked by the kernel (`s3/gvn`, stage G3)

`try_alloc_bytes` of `Precompiles/Modexp` (corpus v21 `feproofs/O1`, the runtime section, place 47), before and after its `gvn_rewrite` step,
as the handover reader reads them: `v29.i1 = bitcast v30 i1`, with `v30 = phi (0.i256 block4) (1.i256 block6)` a phi of `v29`'s own block,
is removed and its use reads the phi the step inserts in front of that block's phis, `v33.i1 = phi (0.i1 block4) (1.i1 block6)`: the
phi is added by `AddFresh`, `v29 ↦ v33` is an entry at `v29`'s statement, and `v33`'s fact (`bitcast v30 i1`) holds on entering the
block from each predecessor, the `bitcast` of the immediate folding to `v33`'s operand from it.  `phi_check` is the checker decided by
the kernel (the section's struct types and globals, and the symbols the section declares); `phi_funcSim` is what `checkFunc_sound` gives
from it: the output refines the input at `Rel.eqSubV` (for the calls that keep pointers valid), for every context that has that module's
structs and globals and declares those symbols, with no other hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn.PhiKernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_1", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_2", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_5", [Fe.Sonatina.Ty.struct "layout_4", Fe.Sonatina.Ty.int 256]),
     ("layout_7", []),
     ("layout_8", [Fe.Sonatina.Ty.struct "layout_7", Fe.Sonatina.Ty.int 256]),
     ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_10", [Fe.Sonatina.Ty.int 8, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_3"]),
     ("layout_11",
      [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_12", [Fe.Sonatina.Ty.struct "layout_1", Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_17", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("__enum_lowered_layout_6_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.struct "layout_1"]),
     ("__enum_lowered_layout_13_19", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_6", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_6#0", Fe.Sonatina.Ty.struct "layout_6#1"]),
     ("layout_6#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_6#0", []),
     ("layout_6#1", [Fe.Sonatina.Ty.struct "layout_1"]),
     ("layout_13", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_13#0", Fe.Sonatina.Ty.struct "layout_13#1"]),
     ("layout_13#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_13#0", []),
     ("layout_13#1", [Fe.Sonatina.Ty.int 256]),
     ("layout_14", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_14#0", Fe.Sonatina.Ty.struct "layout_14#1"]),
     ("layout_14#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_14#0", []),
     ("layout_14#1", [Fe.Sonatina.Ty.struct "layout_11"]),
     ("layout_15", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_15#0", Fe.Sonatina.Ty.struct "layout_15#1"]),
     ("layout_15#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_15#0", []),
     ("layout_15#1", [Fe.Sonatina.Ty.struct "layout_3"]),
     ("layout_16", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_16#0", Fe.Sonatina.Ty.struct "layout_16#1"]),
     ("layout_16#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_16#0", []),
     ("layout_16#1", [Fe.Sonatina.Ty.struct "layout_2"])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    [{ name := "$const_region_0",
       ty := Fe.Sonatina.Ty.struct "layout_4",
       init := Fe.Sonatina.GInit.struct
                 [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_1",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.struct "layout_4") 64,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0],
                  Fe.Sonatina.GInit.struct
                    [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0]] },
     { name := "$const_region_2",
       ty := Fe.Sonatina.Ty.struct "layout_4",
       init := Fe.Sonatina.GInit.struct
                 [Fe.Sonatina.GInit.int 1, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] }]

/-- The symbols the section declares. -/
def syms : List String :=
    ["%contract_runtime_root_Modexp", ".", "%input_word", "%try_alloc_bytes", "%input_limbs", "%try_new_zeroed",
 "%precompiles__lib__modexp__small_power_of_2440", "%precompiles__lib__modexp__impl_Wide_7f45__of_22a3",
 "%window_width", "%r2__g6c2d", "%precompiles__lib__modexp__impl_Small_40b1__mul__g6c2d_9ce5", "%window",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__g6c2d_1f2c__constref_a2_g2", "%r2__g276b",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__g276b_397d",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__g276b_5722__constref_a2_g2", "%r2__g0068",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__g0068_8947",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__g0068_2f0b__constref_a2_g2", "%r2__ga0f0",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__ga0f0_656a",
 "%precompiles__lib__modexp__impl_Small_40b1__mul__ga0f0_fd4d__constref_a2_g2", "%reciprocal_3by2", "%reduce",
 "%large_power", "%impl_Montgomery__mul", "%copy_from", "%even_power", "%low_power", "%low_product",
 "%precompiles__lib__modexp__odd_power_140f", "%precompiles__lib__modexp__small_power_of_4c58"]

/-- The function before the step. -/
def pre : HFunc :=
    { name := "try_alloc_bytes",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(3, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 3) 2 4) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.imm 1 0, Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 7)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 16) 7 6) },
                 { id := 6, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 7) },
                 { id := 7,
                   phis := [{ dst := 30,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4), (Fe.Sonatina.Operand.imm 256 1, 6)] },
                            { dst := 31,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4), (Fe.Sonatina.Operand.var 7, 6)] }],
                   body := [{ dsts := [(29, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Ty.int 1)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 29, Fe.Sonatina.Operand.var 31]) }] }

/-- The function after the step. -/
def post : HFunc :=
    { name := "try_alloc_bytes",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(3, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 0)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 3) 2 4) },
                 { id := 2,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.imm 1 0, Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(7, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.ptrToInt)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(16, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 7)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 16) 7 6) },
                 { id := 6, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 7) },
                 { id := 7,
                   phis := [{ dst := 33,
                              ty := Fe.Sonatina.Ty.int 1,
                              incoming := [(Fe.Sonatina.Operand.imm 1 0, 4), (Fe.Sonatina.Operand.imm 1 1, 6)] },
                            { dst := 30,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4), (Fe.Sonatina.Operand.imm 256 1, 6)] },
                            { dst := 31,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 4), (Fe.Sonatina.Operand.var 7, 6)] }],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 33, Fe.Sonatina.Operand.var 31]) }] }

theorem phi_check : checkFunc structs globals syms pre post = true := by decide +kernel

theorem phi_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hs : AdceH.SymsDeclared c syms) : FuncSimV c I post pre :=
  checkFunc_sound phi_check c I hc hg hs

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc structs globals syms post pre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Gvn.PhiKernel
