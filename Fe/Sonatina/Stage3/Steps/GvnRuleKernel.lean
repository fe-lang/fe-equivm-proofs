import Fe.Sonatina.Stage3.Steps.Gvn

/-!
# A real function with identities, cancellations and folds, checked by the kernel (`s3/gvn`, stage G2c)

`large_power` of `Precompiles/Modexp` (corpus v21 `feproofs/O1`, the runtime section, place 47), before and after its `gvn_rewrite`
step, as the handover reader reads them.  The step removes a chain its symbolic evaluation finds constant, every operand declared `i256`
(so each may hold a pointer in H): `v1634 = sub v2145 1` is merged into the identical `v2407` (R-same; its only use is lost, so the
inference fills it), `v1635 = sub v1634 v2407` is `sub x x`, 0; `v1637 = and 0 63`, `v1642 = shr 6 0`, `v1643 = shl 3 0` fold to 0
(R-const, `ImmFold.foldOf`); `v1644 = add v2143 0` is `v2143` (`identityBin`); `v1647 = shr v1637 v1645`, read through the aliases
`shr 0 v1645`, is `v1645`, the result of an `evm_mload_bytes` (an integer); and the comparisons `v2422`, `v2432 = ne v4 0` are merged
into `v2454` (R-same).  `rule_check` is the checker decided by the kernel (the section's struct types and globals, and the symbols the
section declares); `rule_funcSim` is what `checkFunc_sound` gives from it: the output refines the input at `Rel.eqSubV` (for the calls
that keep pointers valid), for every context that has that module's structs and globals and declares those symbols, with no other
hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn.RuleKernel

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
    { name := "large_power",
      params := [(2143, Fe.Sonatina.Ty.int 256),
                 (2144, Fe.Sonatina.Ty.int 256),
                 (2145, Fe.Sonatina.Ty.int 256),
                 (2054, Fe.Sonatina.Ty.int 256),
                 (2055, Fe.Sonatina.Ty.int 256),
                 (2, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_11")),
                 (2311, Fe.Sonatina.Ty.int 256),
                 (2312, Fe.Sonatina.Ty.int 256),
                 (4, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(18, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(28, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(39, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(41, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(46, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(48, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(50, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(2318, Fe.Sonatina.Ty.int 1),
                                       (2319, Fe.Sonatina.Ty.int 256),
                                       (2320, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2318) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [{ dsts := [(2346, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2347, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2470, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2347)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2470) 474 473) },
                 { id := 3,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(2481, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2481)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2482, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2482)
                                          (Fe.Sonatina.Operand.var 2334)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2350, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.var 2144)) },
                            { dsts := [(2351, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.var 2144)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2351) 473 476) },
                 { id := 5,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 743,
                   phis := [],
                   body := [{ dsts := [(1829, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_11"))
                                        (Fe.Sonatina.Operand.var 2)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(1830, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1829) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1834, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2055)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1834) 747 750) },
                 { id := 747, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
                 { id := 749,
                   phis := [],
                   body := [{ dsts := [(2050, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2050) 774 753) },
                 { id := 750,
                   phis := [],
                   body := [{ dsts := [(1840, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(1841, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2334)
                                          (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1841) 749 747) },
                 { id := 753,
                   phis := [{ dst := 2022,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 749), (Fe.Sonatina.Operand.var 1861, 753)] }],
                   body := [{ dsts := [(1852, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2022)) },
                            { dsts := [(1853, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1852)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1853, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1854, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1854, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1855, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1855, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1856, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1856, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1857, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1857, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1858, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1858, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1859, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1859, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1860, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1860, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1861, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2022)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2024, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1861)
                                          (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2024) 753 774) },
                 { id := 774,
                   phis := [],
                   body := [{ dsts := [(2051, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2051) 756 755) },
                 { id := 755,
                   phis := [{ dst := 2019,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 774), (Fe.Sonatina.Operand.var 1943, 759)] }],
                   body := [{ dsts := [(1864, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2019)) },
                            { dsts := [(1865, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1864)) },
                            { dsts := [(1866, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1865)
                                        (Fe.Sonatina.Operand.imm 256 8) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 758) },
                 { id := 756,
                   phis := [],
                   body := [{ dsts := [(2357, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(2358, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2357)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "reduce"
                                          [Fe.Sonatina.Operand.var 2,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 2358]) },
                            { dsts := [(333, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2334)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 333) 573 115) },
                 { id := 758,
                   phis := [{ dst := 2014,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 755), (Fe.Sonatina.Operand.var 1913, 758)] },
                            { dst := 2013,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 755), (Fe.Sonatina.Operand.var 1916, 758)] }],
                   body := [{ dsts := [(1872, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2013)) },
                            { dsts := [(1873, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1872)) },
                            { dsts := [(1874, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1873)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2361, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 1866)
                                          (Fe.Sonatina.Operand.var 1874)) },
                            { dsts := [(1878, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.var 2013)) },
                            { dsts := [(1879, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 1878)) },
                            { dsts := [(1880, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1879)) },
                            { dsts := [(1881, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1880)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2366, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2361)
                                          (Fe.Sonatina.Operand.var 1881)) },
                            { dsts := [(2369, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2366)
                                          (Fe.Sonatina.Operand.var 2014)) },
                            { dsts := [(2372, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2369)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2374, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1880, Fe.Sonatina.Operand.var 2374]) },
                            { dsts := [(2375, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1894, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1894, Fe.Sonatina.Operand.var 2375]) },
                            { dsts := [(2376, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1897, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1897, Fe.Sonatina.Operand.var 2376]) },
                            { dsts := [(2377, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1900, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1900, Fe.Sonatina.Operand.var 2377]) },
                            { dsts := [(2378, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1903, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1903, Fe.Sonatina.Operand.var 2378]) },
                            { dsts := [(2379, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1906, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1906, Fe.Sonatina.Operand.var 2379]) },
                            { dsts := [(2380, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1909, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1909, Fe.Sonatina.Operand.var 2380]) },
                            { dsts := [(1911, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1911, Fe.Sonatina.Operand.var 2369]) },
                            { dsts := [(1913, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 2369)) },
                            { dsts := [(1916, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2013)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2016, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1916)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2016) 758 759) },
                 { id := 759,
                   phis := [],
                   body := [{ dsts := [(1917, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(1918, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 1917)) },
                            { dsts := [(1919, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1918)) },
                            { dsts := [(2386, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1919, Fe.Sonatina.Operand.var 2386]) },
                            { dsts := [(2387, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1925, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1925, Fe.Sonatina.Operand.var 2387]) },
                            { dsts := [(2388, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1928, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1928, Fe.Sonatina.Operand.var 2388]) },
                            { dsts := [(2389, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1931, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1931, Fe.Sonatina.Operand.var 2389]) },
                            { dsts := [(2390, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1934, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1934, Fe.Sonatina.Operand.var 2390]) },
                            { dsts := [(2391, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1937, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1937, Fe.Sonatina.Operand.var 2391]) },
                            { dsts := [(2392, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1940, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1940, Fe.Sonatina.Operand.var 2392]) },
                            { dsts := [(1942, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1942, Fe.Sonatina.Operand.var 1913]) },
                            { dsts := [(1943, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2021, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1943)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2021) 755 756) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(2395, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(1947, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2312)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1947) 765 766) },
                 { id := 763,
                   phis := [{ dst := 2032,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 1949, 766), (Fe.Sonatina.Operand.var 2401, 763)] },
                            { dst := 2031,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 766), (Fe.Sonatina.Operand.var 1957, 763)] }],
                   body := [{ dsts := [(2396, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 1949)
                                          (Fe.Sonatina.Operand.var 2032)) },
                            { dsts := [(2397, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2396)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2398, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 2)
                                          (Fe.Sonatina.Operand.var 2397)) },
                            { dsts := [(2399, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2398)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2400, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2032)
                                          (Fe.Sonatina.Operand.var 2399)) },
                            { dsts := [(2401, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2400)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(1957, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2031)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2034, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1957)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2034) 763 764) },
                 { id := 764,
                   phis := [],
                   body := [{ dsts := [(2402, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Operand.var 2401)) },
                            { dsts := [(2403, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2402)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(96, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "window_width" [Fe.Sonatina.Operand.var 2350]) },
                            { dsts := [(2404, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 96)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2405, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 96)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2405) 473 478) },
                 { id := 765,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 766,
                   phis := [],
                   body := [{ dsts := [(1949, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 2311)
                                        (Fe.Sonatina.Operand.imm 256 8) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 763) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(2407, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2408, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2408) 473 732) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(1584, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(1588, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(2053, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2053) 15 13) },
                 { id := 11,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 13,
                   phis := [{ dst := 2028,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 10), (Fe.Sonatina.Operand.var 1558, 669)] }],
                   body := [{ dsts := [(1585, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1584) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1586, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.var 1585)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1586) 587 585) },
                 { id := 15,
                   phis := [],
                   body := [{ dsts := [(2410, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 2395)) },
                            { dsts := [(2411, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2410)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2471, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 2410)
                                          (Fe.Sonatina.Operand.var 2411)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2471) 481 473) },
                 { id := 16,
                   phis := [],
                   body := [{ dsts := [(137, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 100)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 137) 151 740) },
                 { id := 17,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 740,
                   phis := [],
                   body := [{ dsts := [(2026, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 100)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2026) 265 24) },
                 { id := 24,
                   phis := [],
                   body := [{ dsts := [(1822, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2144)
                                          (Fe.Sonatina.Operand.var 2145)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1822) 26 768) },
                 { id := 26,
                   phis := [{ dst := 1821,
                              ty := Fe.Sonatina.Ty.int 1,
                              incoming := [(Fe.Sonatina.Operand.var 986, 37), (Fe.Sonatina.Operand.imm 1 0, 24)] },
                            { dst := 1820,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 2323, 37), (Fe.Sonatina.Operand.var 2144, 24)] }],
                   body := [{ dsts := [(2323, Fe.Sonatina.Ty.int 256),
                                       (2324, Fe.Sonatina.Ty.int 256),
                                       (2325, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "window"
                                          [Fe.Sonatina.Operand.var 2143,
                                           Fe.Sonatina.Operand.var 2145,
                                           Fe.Sonatina.Operand.var 1820,
                                           Fe.Sonatina.Operand.var 96]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1821) 549 30) },
                 { id := 768,
                   phis := [],
                   body := [{ dsts := [(2416, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2329)) },
                            { dsts := [(2417, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 253)
                                          (Fe.Sonatina.Operand.var 2329)) },
                            { dsts := [(2472, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2417)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2472) 771 770) },
                 { id := 770,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 771,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.var 2416)) },
                            { dsts := [(1650, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2329)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1650) 562 564) },
                 { id := 30,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2325) 35 37) },
                 { id := 549,
                   phis := [{ dst := 1817,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 1820, 26), (Fe.Sonatina.Operand.var 1572, 32)] }],
                   body := [{ dsts := [(1570, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1817)
                                          (Fe.Sonatina.Operand.var 2323)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1570) 32 30) },
                 { id := 32,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2500, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 49)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2500)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2501, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 49)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2501)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 49,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(1572, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1817)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(1819, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1820)
                                          (Fe.Sonatina.Operand.var 1572)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1819) 30 549) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(2421, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2324)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2422, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(2423, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2421)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2424, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2423)
                                          (Fe.Sonatina.Operand.var 2324)) },
                            { dsts := [(2425, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2422)
                                          (Fe.Sonatina.Operand.var 2424)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2425) 473 82) },
                 { id := 37,
                   phis := [{ dst := 986,
                              ty := Fe.Sonatina.Ty.int 1,
                              incoming := [(Fe.Sonatina.Operand.var 1821, 30),
                                           (Fe.Sonatina.Operand.imm 1 1, 102),
                                           (Fe.Sonatina.Operand.var 1821, 94)] }],
                   body := [{ dsts := [(1823, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2323)
                                          (Fe.Sonatina.Operand.var 2145)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1823) 26 768) },
                 { id := 562,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 564,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 2328, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(244, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 244, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(248, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 248, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(253, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 253, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(258, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 258, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(263, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 263, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(268, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 268, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(271, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 271, Fe.Sonatina.Operand.imm 256 1]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 2328,
                                           Fe.Sonatina.Operand.var 2329,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2506, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 48)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2506)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2507, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 48)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2507)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 48,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 2319, Fe.Sonatina.Operand.var 2320]) },
                 { id := 82,
                   phis := [],
                   body := [{ dsts := [(471, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2421)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 471) 614 198) },
                 { id := 94,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 1597,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2504, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 46)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2504)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2505, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 46)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2505)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 46,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 37) },
                 { id := 102,
                   phis := [],
                   body := [{ dsts := [(2502, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 18)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2502)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2503, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 18)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2503)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 18,
                                           Fe.Sonatina.Operand.var 1597,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 37) },
                 { id := 573,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 115,
                   phis := [],
                   body := [{ dsts := [(2483, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 28)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2483)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2484, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 28)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2484)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 28,
                                           Fe.Sonatina.Operand.var 2333,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 2319, Fe.Sonatina.Operand.var 2320]) },
                 { id := 585,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 587,
                   phis := [],
                   body := [{ dsts := [(1589, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1588) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1590, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2028)) },
                            { dsts := [(1591, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1589)
                                          (Fe.Sonatina.Operand.var 1590)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1591, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(345, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 345, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(348, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 348, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(351, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 351, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(354, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 354, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(357, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 357, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(360, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 360, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(362, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 362, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1600, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.var 2055)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1600) 628 626) },
                 { id := 596,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 135,
                   phis := [],
                   body := [{ dsts := [(730, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 730) 678 339) },
                 { id := 151,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2338,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 2338,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2493, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 41)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2493)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2494, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 41)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2494)
                                          (Fe.Sonatina.Operand.var 2329)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 41,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 740) },
                 { id := 614,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 197,
                   phis := [],
                   body := [{ dsts := [(1596, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2421)) },
                            { dsts := [(1597, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Operand.var 1596)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1821) 94 102) },
                 { id := 198,
                   phis := [],
                   body := [{ dsts := [(1806, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2339)
                                          (Fe.Sonatina.Operand.var 2421)) },
                            { dsts := [(485, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 1806)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 485) 614 197) },
                 { id := 626,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 628,
                   phis := [],
                   body := [{ dsts := [(1605, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1590)) },
                            { dsts := [(513, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1605)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2429, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2028)) },
                            { dsts := [(2430, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2429)
                                          (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2430) 473 664) },
                 { id := 265,
                   phis := [{ dst := 2289,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 2338, 740), (Fe.Sonatina.Operand.var 1631, 465)] },
                            { dst := 2288,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 1, 740), (Fe.Sonatina.Operand.var 1564, 465)] }],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2289,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 2328,
                                           Fe.Sonatina.Operand.var 2329,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2431, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2288)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2432, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(2433, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2431)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2434, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2433)
                                          (Fe.Sonatina.Operand.var 2288)) },
                            { dsts := [(2435, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2432)
                                          (Fe.Sonatina.Operand.var 2434)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2435) 473 438) },
                 { id := 664,
                   phis := [],
                   body := [{ dsts := [(1614, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2429)
                                          (Fe.Sonatina.Operand.var 1585)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1614) 669 667) },
                 { id := 667,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 669,
                   phis := [],
                   body := [{ dsts := [(1618, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2429)) },
                            { dsts := [(1619, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1589)
                                          (Fe.Sonatina.Operand.var 1618)) },
                            { dsts := [(2437, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1619, Fe.Sonatina.Operand.var 2437]) },
                            { dsts := [(2438, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(686, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 686, Fe.Sonatina.Operand.var 2438]) },
                            { dsts := [(2439, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(689, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 689, Fe.Sonatina.Operand.var 2439]) },
                            { dsts := [(2440, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(692, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 692, Fe.Sonatina.Operand.var 2440]) },
                            { dsts := [(2441, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(695, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 695, Fe.Sonatina.Operand.var 2441]) },
                            { dsts := [(2442, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(698, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 698, Fe.Sonatina.Operand.var 2442]) },
                            { dsts := [(2443, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(701, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 701, Fe.Sonatina.Operand.var 2443]) },
                            { dsts := [(703, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 703, Fe.Sonatina.Operand.var 513]) },
                            { dsts := [(1558, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2030, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1558)
                                          (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2030) 13 15) },
                 { id := 678,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 339,
                   phis := [],
                   body := [{ dsts := [(2488, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 39)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2488)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2489, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 39)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2489)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 39,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(2327, Fe.Sonatina.Ty.int 1),
                                       (2328, Fe.Sonatina.Ty.int 256),
                                       (2329, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2327) 16 17) },
                 { id := 438,
                   phis := [],
                   body := [{ dsts := [(921, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2431)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 921) 723 466) },
                 { id := 723,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 465,
                   phis := [],
                   body := [{ dsts := [(1630, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2431)) },
                            { dsts := [(1631, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Operand.var 1630)) },
                            { dsts := [(2498, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 50)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2498)
                                          (Fe.Sonatina.Operand.var 1631)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2499, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 50)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2499)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 50,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(1564, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2288)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2027, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1564)
                                          (Fe.Sonatina.Operand.var 100)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2027) 265 24) },
                 { id := 466,
                   phis := [],
                   body := [{ dsts := [(1815, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2339)
                                          (Fe.Sonatina.Operand.var 2431)) },
                            { dsts := [(935, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 1815)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 935) 723 465) },
                 { id := 473,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 474,
                   phis := [],
                   body := [{ dsts := [(2448, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2346)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2449, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2448)
                                          (Fe.Sonatina.Operand.var 2346)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2449) 473 475) },
                 { id := 475,
                   phis := [],
                   body := [{ dsts := [(2332, Fe.Sonatina.Ty.int 1),
                                       (2333, Fe.Sonatina.Ty.int 256),
                                       (2334, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 2448]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2332) 4 5) },
                 { id := 476,
                   phis := [],
                   body := [{ dsts := [(80, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 2350)
                                          (Fe.Sonatina.Operand.imm 256 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 80) 9 8) },
                 { id := 478,
                   phis := [],
                   body := [{ dsts := [(100, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 2404)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2453, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 100)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2454, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(2455, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2453)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2456, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2455)
                                          (Fe.Sonatina.Operand.var 100)) },
                            { dsts := [(2457, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2454)
                                          (Fe.Sonatina.Operand.var 2456)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2457) 473 479) },
                 { id := 479,
                   phis := [],
                   body := [{ dsts := [(2337, Fe.Sonatina.Ty.int 1),
                                       (2338, Fe.Sonatina.Ty.int 256),
                                       (2339, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 2453]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2337) 10 11) },
                 { id := 732,
                   phis := [],
                   body := [{ dsts := [(1634, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(1635, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 1634)
                                          (Fe.Sonatina.Operand.var 2407)) },
                            { dsts := [(1637, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 1635)
                                          (Fe.Sonatina.Operand.imm 256 63)) },
                            { dsts := [(1642, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 6)
                                          (Fe.Sonatina.Operand.var 1635)) },
                            { dsts := [(1643, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 1642)) },
                            { dsts := [(1644, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2143)
                                          (Fe.Sonatina.Operand.var 1643)) },
                            { dsts := [(1645, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1644)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(1647, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.var 1637)
                                          (Fe.Sonatina.Operand.var 1645)) },
                            { dsts := [(1648, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 1647)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(1651, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1648)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1651) 743 8) },
                 { id := 481,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "reduce"
                                          [Fe.Sonatina.Operand.var 2,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 2411]) },
                            { dsts := [(206, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1588) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(208, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1584) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(390, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 208)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 390) 596 135) }] }

/-- The function after the step. -/
def post : HFunc :=
    { name := "large_power",
      params := [(2143, Fe.Sonatina.Ty.int 256),
                 (2144, Fe.Sonatina.Ty.int 256),
                 (2145, Fe.Sonatina.Ty.int 256),
                 (2054, Fe.Sonatina.Ty.int 256),
                 (2055, Fe.Sonatina.Ty.int 256),
                 (2, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_11")),
                 (2311, Fe.Sonatina.Ty.int 256),
                 (2312, Fe.Sonatina.Ty.int 256),
                 (4, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(6, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(18, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(28, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(39, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(41, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(46, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(48, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(49, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(50, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "layout_1")) },
                            { dsts := [(2318, Fe.Sonatina.Ty.int 1),
                                       (2319, Fe.Sonatina.Ty.int 256),
                                       (2320, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2318) 2 3) },
                 { id := 2,
                   phis := [],
                   body := [{ dsts := [(2346, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2347, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2470, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2347)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2470) 474 473) },
                 { id := 3,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(2481, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2481)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2482, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2482)
                                          (Fe.Sonatina.Operand.var 2334)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2350, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.var 2144)) },
                            { dsts := [(2351, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.var 2144)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2351) 473 476) },
                 { id := 5,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 743,
                   phis := [],
                   body := [{ dsts := [(1829, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_11"))
                                        (Fe.Sonatina.Operand.var 2)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(1830, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1829) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1834, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2055)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1834) 747 750) },
                 { id := 747, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.evmInvalid) },
                 { id := 749,
                   phis := [],
                   body := [{ dsts := [(2050, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2050) 774 753) },
                 { id := 750,
                   phis := [],
                   body := [{ dsts := [(1840, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(1841, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2334)
                                          (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1841) 749 747) },
                 { id := 753,
                   phis := [{ dst := 2022,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 749), (Fe.Sonatina.Operand.var 1861, 753)] }],
                   body := [{ dsts := [(1852, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2022)) },
                            { dsts := [(1853, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1852)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1853, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1854, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1854, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1855, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1855, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1856, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1856, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1857, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1857, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1858, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1858, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1859, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1859, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1860, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1853)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1860, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1861, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2022)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2024, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1861)
                                          (Fe.Sonatina.Operand.var 1840)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2024) 753 774) },
                 { id := 774,
                   phis := [],
                   body := [{ dsts := [(2051, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2051) 756 755) },
                 { id := 755,
                   phis := [{ dst := 2019,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 774), (Fe.Sonatina.Operand.var 1943, 759)] }],
                   body := [{ dsts := [(1864, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2019)) },
                            { dsts := [(1865, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1864)) },
                            { dsts := [(1866, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1865)
                                        (Fe.Sonatina.Operand.imm 256 8) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 758) },
                 { id := 756,
                   phis := [],
                   body := [{ dsts := [(2357, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(2358, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2357)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "reduce"
                                          [Fe.Sonatina.Operand.var 2,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 2358]) },
                            { dsts := [(333, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2334)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 333) 573 115) },
                 { id := 758,
                   phis := [{ dst := 2014,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 755), (Fe.Sonatina.Operand.var 1913, 758)] },
                            { dst := 2013,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 755), (Fe.Sonatina.Operand.var 1916, 758)] }],
                   body := [{ dsts := [(1872, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2013)) },
                            { dsts := [(1873, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1872)) },
                            { dsts := [(1874, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1873)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2361, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 1866)
                                          (Fe.Sonatina.Operand.var 1874)) },
                            { dsts := [(1878, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.var 2013)) },
                            { dsts := [(1879, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 1878)) },
                            { dsts := [(1880, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1879)) },
                            { dsts := [(1881, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1880)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2366, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2361)
                                          (Fe.Sonatina.Operand.var 1881)) },
                            { dsts := [(2369, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2366)
                                          (Fe.Sonatina.Operand.var 2014)) },
                            { dsts := [(2372, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2369)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2374, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1880, Fe.Sonatina.Operand.var 2374]) },
                            { dsts := [(2375, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1894, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1894, Fe.Sonatina.Operand.var 2375]) },
                            { dsts := [(2376, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1897, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1897, Fe.Sonatina.Operand.var 2376]) },
                            { dsts := [(2377, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1900, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1900, Fe.Sonatina.Operand.var 2377]) },
                            { dsts := [(2378, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1903, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1903, Fe.Sonatina.Operand.var 2378]) },
                            { dsts := [(2379, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1906, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1906, Fe.Sonatina.Operand.var 2379]) },
                            { dsts := [(2380, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 2372)) },
                            { dsts := [(1909, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1909, Fe.Sonatina.Operand.var 2380]) },
                            { dsts := [(1911, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1880)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1911, Fe.Sonatina.Operand.var 2369]) },
                            { dsts := [(1913, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 64)
                                          (Fe.Sonatina.Operand.var 2369)) },
                            { dsts := [(1916, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2013)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2016, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1916)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2016) 758 759) },
                 { id := 759,
                   phis := [],
                   body := [{ dsts := [(1917, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.var 1830)) },
                            { dsts := [(1918, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 1917)) },
                            { dsts := [(1919, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2333)
                                          (Fe.Sonatina.Operand.var 1918)) },
                            { dsts := [(2386, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1919, Fe.Sonatina.Operand.var 2386]) },
                            { dsts := [(2387, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1925, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1925, Fe.Sonatina.Operand.var 2387]) },
                            { dsts := [(2388, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1928, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1928, Fe.Sonatina.Operand.var 2388]) },
                            { dsts := [(2389, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1931, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1931, Fe.Sonatina.Operand.var 2389]) },
                            { dsts := [(2390, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1934, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1934, Fe.Sonatina.Operand.var 2390]) },
                            { dsts := [(2391, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1937, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1937, Fe.Sonatina.Operand.var 2391]) },
                            { dsts := [(2392, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 1913)) },
                            { dsts := [(1940, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1940, Fe.Sonatina.Operand.var 2392]) },
                            { dsts := [(1942, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1919)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1942, Fe.Sonatina.Operand.var 1913]) },
                            { dsts := [(1943, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2019)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2021, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1943)
                                          (Fe.Sonatina.Operand.var 1830)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2021) 755 756) },
                 { id := 8,
                   phis := [],
                   body := [{ dsts := [(2395, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(1947, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2312)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1947) 765 766) },
                 { id := 763,
                   phis := [{ dst := 2032,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 1949, 766), (Fe.Sonatina.Operand.var 2401, 763)] },
                            { dst := 2031,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 766), (Fe.Sonatina.Operand.var 1957, 763)] }],
                   body := [{ dsts := [(2396, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 1949)
                                          (Fe.Sonatina.Operand.var 2032)) },
                            { dsts := [(2397, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2396)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2398, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 2)
                                          (Fe.Sonatina.Operand.var 2397)) },
                            { dsts := [(2399, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2398)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2400, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2032)
                                          (Fe.Sonatina.Operand.var 2399)) },
                            { dsts := [(2401, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2400)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(1957, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2031)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2034, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1957)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2034) 763 764) },
                 { id := 764,
                   phis := [],
                   body := [{ dsts := [(2402, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.imm 256 0)
                                          (Fe.Sonatina.Operand.var 2401)) },
                            { dsts := [(2403, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2402)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(96, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "window_width" [Fe.Sonatina.Operand.var 2350]) },
                            { dsts := [(2404, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 96)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2405, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 96)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2405) 473 478) },
                 { id := 765,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 766,
                   phis := [],
                   body := [{ dsts := [(1949, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 2311)
                                        (Fe.Sonatina.Operand.imm 256 8) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 763) },
                 { id := 9,
                   phis := [],
                   body := [{ dsts := [(2407, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2408, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2145)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2408) 473 732) },
                 { id := 10,
                   phis := [],
                   body := [{ dsts := [(1584, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 6)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                            { dsts := [(1588, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cast
                                          (Fe.Sonatina.CastOp.bitcast)
                                          (Fe.Sonatina.Operand.var 6)
                                          (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))) },
                            { dsts := [(2053, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2053) 15 13) },
                 { id := 11,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 13,
                   phis := [{ dst := 2028,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 10), (Fe.Sonatina.Operand.var 1558, 669)] }],
                   body := [{ dsts := [(1585, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1584) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1586, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.var 1585)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1586) 587 585) },
                 { id := 15,
                   phis := [],
                   body := [{ dsts := [(2410, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 2395)) },
                            { dsts := [(2411, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2410)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [(2471, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 2410)
                                          (Fe.Sonatina.Operand.var 2411)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2471) 481 473) },
                 { id := 16,
                   phis := [],
                   body := [{ dsts := [(137, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 100)
                                          (Fe.Sonatina.Operand.imm 256 1)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 137) 151 740) },
                 { id := 17,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 0,
                                Fe.Sonatina.Operand.imm 256 0,
                                Fe.Sonatina.Operand.imm 256 0]) },
                 { id := 740,
                   phis := [],
                   body := [{ dsts := [(2026, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.imm 256 1)
                                          (Fe.Sonatina.Operand.var 100)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2026) 265 24) },
                 { id := 24,
                   phis := [],
                   body := [{ dsts := [(1822, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2144)
                                          (Fe.Sonatina.Operand.var 2145)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1822) 26 768) },
                 { id := 26,
                   phis := [{ dst := 1821,
                              ty := Fe.Sonatina.Ty.int 1,
                              incoming := [(Fe.Sonatina.Operand.var 986, 37), (Fe.Sonatina.Operand.imm 1 0, 24)] },
                            { dst := 1820,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 2323, 37), (Fe.Sonatina.Operand.var 2144, 24)] }],
                   body := [{ dsts := [(2323, Fe.Sonatina.Ty.int 256),
                                       (2324, Fe.Sonatina.Ty.int 256),
                                       (2325, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "window"
                                          [Fe.Sonatina.Operand.var 2143,
                                           Fe.Sonatina.Operand.var 2145,
                                           Fe.Sonatina.Operand.var 1820,
                                           Fe.Sonatina.Operand.var 96]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1821) 549 30) },
                 { id := 768,
                   phis := [],
                   body := [{ dsts := [(2416, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2329)) },
                            { dsts := [(2417, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shr)
                                          (Fe.Sonatina.Operand.imm 256 253)
                                          (Fe.Sonatina.Operand.var 2329)) },
                            { dsts := [(2472, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2417)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2472) 771 770) },
                 { id := 770,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 771,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.memzero
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.var 2416)) },
                            { dsts := [(1650, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 2329)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1650) 562 564) },
                 { id := 30,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2325) 35 37) },
                 { id := 549,
                   phis := [{ dst := 1817,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 1820, 26), (Fe.Sonatina.Operand.var 1572, 32)] }],
                   body := [{ dsts := [(1570, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1817)
                                          (Fe.Sonatina.Operand.var 2323)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1570) 32 30) },
                 { id := 32,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2500, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 49)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2500)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2501, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 49)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2501)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 49,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(1572, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1817)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(1819, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 1820)
                                          (Fe.Sonatina.Operand.var 1572)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1819) 30 549) },
                 { id := 35,
                   phis := [],
                   body := [{ dsts := [(2421, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2324)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2423, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2421)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2424, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2423)
                                          (Fe.Sonatina.Operand.var 2324)) },
                            { dsts := [(2425, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2454)
                                          (Fe.Sonatina.Operand.var 2424)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2425) 473 82) },
                 { id := 37,
                   phis := [{ dst := 986,
                              ty := Fe.Sonatina.Ty.int 1,
                              incoming := [(Fe.Sonatina.Operand.var 1821, 30),
                                           (Fe.Sonatina.Operand.imm 1 1, 102),
                                           (Fe.Sonatina.Operand.var 1821, 94)] }],
                   body := [{ dsts := [(1823, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2323)
                                          (Fe.Sonatina.Operand.var 2145)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1823) 26 768) },
                 { id := 562,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 564,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 2328, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(244, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 244, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(248, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 248, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(253, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 253, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(258, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 258, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(263, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 263, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(268, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 268, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(271, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 271, Fe.Sonatina.Operand.imm 256 1]) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 2328,
                                           Fe.Sonatina.Operand.var 2329,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2506, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 48)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2506)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2507, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 48)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2507)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 48,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 2319, Fe.Sonatina.Operand.var 2320]) },
                 { id := 82,
                   phis := [],
                   body := [{ dsts := [(471, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2421)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 471) 614 198) },
                 { id := 94,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2319,
                                           Fe.Sonatina.Operand.var 2320,
                                           Fe.Sonatina.Operand.var 1597,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2504, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 46)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2504)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2505, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 46)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2505)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 46,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 37) },
                 { id := 102,
                   phis := [],
                   body := [{ dsts := [(2502, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 18)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2502)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2503, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 18)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2503)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 18,
                                           Fe.Sonatina.Operand.var 1597,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 37) },
                 { id := 573,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 115,
                   phis := [],
                   body := [{ dsts := [(2483, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 28)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2483)
                                          (Fe.Sonatina.Operand.var 2319)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2484, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 28)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2484)
                                          (Fe.Sonatina.Operand.var 2320)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 28,
                                           Fe.Sonatina.Operand.var 2333,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.ret
                               [Fe.Sonatina.Operand.imm 1 1, Fe.Sonatina.Operand.var 2319, Fe.Sonatina.Operand.var 2320]) },
                 { id := 585,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 587,
                   phis := [],
                   body := [{ dsts := [(1589, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1588) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(1590, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2028)) },
                            { dsts := [(1591, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1589)
                                          (Fe.Sonatina.Operand.var 1590)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1591, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(345, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 345, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(348, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 348, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(351, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 351, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(354, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 354, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(357, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 357, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(360, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 360, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(362, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1591)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 362, Fe.Sonatina.Operand.imm 256 0]) },
                            { dsts := [(1600, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.var 2055)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1600) 628 626) },
                 { id := 596,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 135,
                   phis := [],
                   body := [{ dsts := [(730, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 730) 678 339) },
                 { id := 151,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2338,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 2338,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2493, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 41)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2493)
                                          (Fe.Sonatina.Operand.var 2328)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2494, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 41)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2494)
                                          (Fe.Sonatina.Operand.var 2329)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 41,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 740) },
                 { id := 614,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 197,
                   phis := [],
                   body := [{ dsts := [(1596, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2421)) },
                            { dsts := [(1597, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Operand.var 1596)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1821) 94 102) },
                 { id := 198,
                   phis := [],
                   body := [{ dsts := [(1806, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2339)
                                          (Fe.Sonatina.Operand.var 2421)) },
                            { dsts := [(485, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 1806)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 485) 614 197) },
                 { id := 626,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 628,
                   phis := [],
                   body := [{ dsts := [(1605, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2054)
                                          (Fe.Sonatina.Operand.var 1590)) },
                            { dsts := [(513, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 1605)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(2429, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 2028)) },
                            { dsts := [(2430, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2429)
                                          (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2430) 473 664) },
                 { id := 265,
                   phis := [{ dst := 2289,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 2338, 740), (Fe.Sonatina.Operand.var 1631, 465)] },
                            { dst := 2288,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 1, 740), (Fe.Sonatina.Operand.var 1564, 465)] }],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "impl_Montgomery__mul"
                                          [Fe.Sonatina.Operand.var 2311,
                                           Fe.Sonatina.Operand.var 2312,
                                           Fe.Sonatina.Operand.var 2395,
                                           Fe.Sonatina.Operand.var 2403,
                                           Fe.Sonatina.Operand.var 2289,
                                           Fe.Sonatina.Operand.var 4,
                                           Fe.Sonatina.Operand.var 2328,
                                           Fe.Sonatina.Operand.var 2329,
                                           Fe.Sonatina.Operand.var 6]) },
                            { dsts := [(2431, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 2288)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2433, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2431)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2434, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2433)
                                          (Fe.Sonatina.Operand.var 2288)) },
                            { dsts := [(2435, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2454)
                                          (Fe.Sonatina.Operand.var 2434)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2435) 473 438) },
                 { id := 664,
                   phis := [],
                   body := [{ dsts := [(1614, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2429)
                                          (Fe.Sonatina.Operand.var 1585)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1614) 669 667) },
                 { id := 667,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 669,
                   phis := [],
                   body := [{ dsts := [(1618, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2429)) },
                            { dsts := [(1619, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1589)
                                          (Fe.Sonatina.Operand.var 1618)) },
                            { dsts := [(2437, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 24)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 1619, Fe.Sonatina.Operand.var 2437]) },
                            { dsts := [(2438, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 25)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(686, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 686, Fe.Sonatina.Operand.var 2438]) },
                            { dsts := [(2439, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 26)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(689, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 2)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 689, Fe.Sonatina.Operand.var 2439]) },
                            { dsts := [(2440, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 27)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(692, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 3)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 692, Fe.Sonatina.Operand.var 2440]) },
                            { dsts := [(2441, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 28)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(695, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 4)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 695, Fe.Sonatina.Operand.var 2441]) },
                            { dsts := [(2442, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 29)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(698, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 5)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 698, Fe.Sonatina.Operand.var 2442]) },
                            { dsts := [(2443, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmByte)
                                          (Fe.Sonatina.Operand.imm 256 30)
                                          (Fe.Sonatina.Operand.var 513)) },
                            { dsts := [(701, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 6)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 701, Fe.Sonatina.Operand.var 2443]) },
                            { dsts := [(703, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1619)
                                          (Fe.Sonatina.Operand.imm 256 7)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.mstore8)
                                          [Fe.Sonatina.Operand.var 703, Fe.Sonatina.Operand.var 513]) },
                            { dsts := [(1558, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2028)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2030, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1558)
                                          (Fe.Sonatina.Operand.var 4)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2030) 13 15) },
                 { id := 678,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 339,
                   phis := [],
                   body := [{ dsts := [(2488, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 39)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2488)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2489, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 39)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2489)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 39,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(2327, Fe.Sonatina.Ty.int 1),
                                       (2328, Fe.Sonatina.Ty.int 256),
                                       (2329, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 4]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2327) 16 17) },
                 { id := 438,
                   phis := [],
                   body := [{ dsts := [(921, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 2431)
                                          (Fe.Sonatina.Operand.var 2339)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 921) 723 466) },
                 { id := 723,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 50) },
                 { id := 465,
                   phis := [],
                   body := [{ dsts := [(1630, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.var 2431)) },
                            { dsts := [(1631, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2338)
                                          (Fe.Sonatina.Operand.var 1630)) },
                            { dsts := [(2498, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 50)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2498)
                                          (Fe.Sonatina.Operand.var 1631)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(2499, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "layout_1"))
                                        (Fe.Sonatina.Operand.var 50)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 2499)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "copy_from"
                                          [Fe.Sonatina.Operand.var 50,
                                           Fe.Sonatina.Operand.var 206,
                                           Fe.Sonatina.Operand.var 4]) },
                            { dsts := [(1564, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2288)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2027, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 1564)
                                          (Fe.Sonatina.Operand.var 100)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2027) 265 24) },
                 { id := 466,
                   phis := [],
                   body := [{ dsts := [(1815, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sub)
                                          (Fe.Sonatina.Operand.var 2339)
                                          (Fe.Sonatina.Operand.var 2431)) },
                            { dsts := [(935, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 1815)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 935) 723 465) },
                 { id := 473,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 474,
                   phis := [],
                   body := [{ dsts := [(2448, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 2346)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2449, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 2448)
                                          (Fe.Sonatina.Operand.var 2346)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2449) 473 475) },
                 { id := 475,
                   phis := [],
                   body := [{ dsts := [(2332, Fe.Sonatina.Ty.int 1),
                                       (2333, Fe.Sonatina.Ty.int 256),
                                       (2334, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 2448]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2332) 4 5) },
                 { id := 476,
                   phis := [],
                   body := [{ dsts := [(80, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.eq)
                                          (Fe.Sonatina.Operand.var 2350)
                                          (Fe.Sonatina.Operand.imm 256 2)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 80) 9 8) },
                 { id := 478,
                   phis := [],
                   body := [{ dsts := [(100, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.var 2404)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(2453, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.mul)
                                          (Fe.Sonatina.Operand.var 100)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2454, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.imm 256 0)) },
                            { dsts := [(2455, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.evmUdiv)
                                          (Fe.Sonatina.Operand.var 2453)
                                          (Fe.Sonatina.Operand.var 4)) },
                            { dsts := [(2456, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.ne)
                                          (Fe.Sonatina.Operand.var 2455)
                                          (Fe.Sonatina.Operand.var 100)) },
                            { dsts := [(2457, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 2454)
                                          (Fe.Sonatina.Operand.var 2456)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2457) 473 479) },
                 { id := 479,
                   phis := [],
                   body := [{ dsts := [(2337, Fe.Sonatina.Ty.int 1),
                                       (2338, Fe.Sonatina.Ty.int 256),
                                       (2339, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call "try_new_zeroed" [Fe.Sonatina.Operand.var 2453]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 2337) 10 11) },
                 { id := 732,
                   phis := [],
                   body := [{ dsts := [(1645, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.mloadBytes
                                        (Fe.Sonatina.Operand.var 2143)
                                        (Fe.Sonatina.Operand.imm 256 8) },
                            { dsts := [(1648, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 1645)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(1651, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 1648)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 1651) 743 8) },
                 { id := 481,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.call
                                          "reduce"
                                          [Fe.Sonatina.Operand.var 2,
                                           Fe.Sonatina.Operand.var 6,
                                           Fe.Sonatina.Operand.var 2411]) },
                            { dsts := [(206, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1588) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(208, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 1584) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(390, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.gt)
                                          (Fe.Sonatina.Operand.var 4)
                                          (Fe.Sonatina.Operand.var 208)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 390) 596 135) }] }

theorem rule_check : checkFunc structs globals syms pre post = true := by decide +kernel

theorem rule_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hs : AdceH.SymsDeclared c syms) : FuncSimV c I post pre :=
  checkFunc_sound rule_check c I hc hg hs

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc structs globals syms post pre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Gvn.RuleKernel
