import Fe.Sonatina.Stage3.Steps.Gvn

/-!
# A real function checked by the kernel (`s3/gvn`)

`add_if_negative` of `Precompiles/Ecrecover` (corpus v21 `feproofs/O1`, the runtime section, place 47), before and after its `gvn_rewrite`
step, as the handover reader reads them: the step merges one `gep` of a variable base with immediate indices into an earlier identical
one and renames the uses.  `gvn_check` is the checker decided by the kernel (the section's struct types and globals, and the symbols the
section declares); `gvn_funcSim` is what `checkFunc_sound` gives from it (at `Rel.eqSubV`, for the calls that keep pointers valid), for
every context that has that module's structs and globals and declares those symbols at addresses below `2 ^ 256`, with no other
hypothesis: no loop, calldata or code condition.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The struct types of the section. -/
def structs : List (String × List Ty) :=
    [("layout_0", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_1", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_2", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_3", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2"]),
     ("layout_4", [Fe.Sonatina.Ty.int 256]),
     ("layout_5", [Fe.Sonatina.Ty.int 256]),
     ("layout_6", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_7", []),
     ("layout_8", [Fe.Sonatina.Ty.struct "layout_7"]),
     ("layout_9", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.int 64]),
     ("layout_10", [Fe.Sonatina.Ty.int 64, Fe.Sonatina.Ty.struct "layout_9"]),
     ("layout_11", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_13", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.int 64]),
     ("layout_14", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
     ("layout_16", [Fe.Sonatina.Ty.struct "layout_2", Fe.Sonatina.Ty.struct "layout_2"]),
     ("layout_17", [Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5, Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5]),
     ("layout_15", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_15#0", Fe.Sonatina.Ty.struct "layout_15#1"]),
     ("layout_15#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
     ("layout_15#0", []),
     ("layout_15#1", [Fe.Sonatina.Ty.struct "layout_14"])]

/-- The constant globals of the section. -/
def globals : List HGlobal :=
    [{ name := "$const_region_0",
       ty := Fe.Sonatina.Ty.struct "layout_0",
       init := Fe.Sonatina.GInit.struct [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_1",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_2",
       ty := Fe.Sonatina.Ty.struct "layout_2",
       init := Fe.Sonatina.GInit.struct
                 [Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0, Fe.Sonatina.GInit.int 0] },
     { name := "$const_region_3",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 4611686014132419631,
                  Fe.Sonatina.GInit.int 4611686018427387903,
                  Fe.Sonatina.GInit.int 4611686018427387903,
                  Fe.Sonatina.GInit.int 4611686018427387903,
                  Fe.Sonatina.GInit.int 255] },
     { name := "$const_region_4",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 64) 5,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 4598842128380346689,
                  Fe.Sonatina.GInit.int 3079181878673178862,
                  Fe.Sonatina.GInit.int 4611686018427387883,
                  Fe.Sonatina.GInit.int 4611686018427387903,
                  Fe.Sonatina.GInit.int 255] },
     { name := "$const_region_5",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 3,
       init := Fe.Sonatina.GInit.array [Fe.Sonatina.GInit.int 4, Fe.Sonatina.GInit.int 8, Fe.Sonatina.GInit.int 12] },
     { name := "$__sonatina_const_words_const_region_4_4",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 8) 160,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-46),
                  Fe.Sonatina.GInit.int 94,
                  Fe.Sonatina.GInit.int (-116),
                  Fe.Sonatina.GInit.int (-48),
                  Fe.Sonatina.GInit.int 54,
                  Fe.Sonatina.GInit.int 65,
                  Fe.Sonatina.GInit.int 65,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 42,
                  Fe.Sonatina.GInit.int (-69),
                  Fe.Sonatina.GInit.int 115,
                  Fe.Sonatina.GInit.int (-102),
                  Fe.Sonatina.GInit.int (-67),
                  Fe.Sonatina.GInit.int 34,
                  Fe.Sonatina.GInit.int (-128),
                  Fe.Sonatina.GInit.int (-18),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-21),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int (-1)] },
     { name := "$__sonatina_const_words_const_region_3_3",
       ty := Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 8) 160,
       init := Fe.Sonatina.GInit.array
                 [Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-2),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-4),
                  Fe.Sonatina.GInit.int 47,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 63,
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int (-1),
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int 0,
                  Fe.Sonatina.GInit.int (-1)] }]

/-- The symbols the section declares. -/
def syms : List String :=
    ["%contract_runtime_root_Ecrecover", ".", "%new__g2ce8", "%mul__g2ce8", "%add__g2ce8", "%value__g2ce8", "%sub__g2ce8",
 "%new__g1cee", "%mul__g1cee", "%invert_256__constref_a4_g4", "%add_if_negative", "%carry", "%inverse__g2ce8",
 "%invert_256__constref_a4_g3", "%value__g1cee", "%double__g06db", "%is_zero__g2ce8", "%add__g06db",
 "$__sonatina_const_words_const_region_4_4", "$__sonatina_const_words_const_region_3_3"]

/-- The function before the step. -/
def gvnPre : HFunc :=
    { name := "add_if_negative",
      params := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (59, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (1, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(74, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [(75, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(63, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 75)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sar)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 63)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 65)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 3) },
                 { id := 3,
                   phis := [{ dst := 45,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 39, 3)] }],
                   body := [{ dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 45)) },
                            { dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.var 56)) },
                            { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 53,
                                           Fe.Sonatina.Operand.var 57,
                                           Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(55, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 55)
                                          (Fe.Sonatina.Operand.var 67)) },
                            { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(68, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.var 25)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 68)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 69)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(47, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 47) 3 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(79, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 79) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(82, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [(83, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 82) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(85, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [(86, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 85) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(87, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 87) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(89, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 89)
                                          (Fe.Sonatina.Operand.var 77)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(90, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 90)
                                          (Fe.Sonatina.Operand.var 80)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Operand.var 83)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 92)
                                          (Fe.Sonatina.Operand.var 86)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 93)
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

/-- The function after the step. -/
def gvnPost : HFunc :=
    { name := "add_if_negative",
      params := [(58, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (59, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5)),
                 (1, Fe.Sonatina.Ty.int 256)],
      rets := [],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(74, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [(75, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(63, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 192)
                                          (Fe.Sonatina.Operand.var 75)) },
                            { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.sar)
                                          (Fe.Sonatina.Operand.imm 256 255)
                                          (Fe.Sonatina.Operand.var 63)) },
                            { dsts := [(67, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 65)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 3) },
                 { id := 3,
                   phis := [{ dst := 45,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.imm 256 0, 0), (Fe.Sonatina.Operand.var 39, 3)] }],
                   body := [{ dsts := [(56, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.shl)
                                          (Fe.Sonatina.Operand.imm 256 5)
                                          (Fe.Sonatina.Operand.var 45)) },
                            { dsts := [(57, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 1)
                                          (Fe.Sonatina.Operand.var 56)) },
                            { dsts := [(53, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.codeCopy)
                                          [Fe.Sonatina.Operand.var 53,
                                           Fe.Sonatina.Operand.var 57,
                                           Fe.Sonatina.Operand.imm 256 32]) },
                            { dsts := [(55, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 53) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 55)
                                          (Fe.Sonatina.Operand.var 67)) },
                            { dsts := [(29, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.var 45] },
                            { dsts := [(30, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 29) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(68, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 30)
                                          (Fe.Sonatina.Operand.var 25)) },
                            { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 68)
                                          (Fe.Sonatina.Operand.imm 256 18446744073709551615)) },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 29)
                                          (Fe.Sonatina.Operand.var 69)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(39, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 45)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(47, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 39)
                                          (Fe.Sonatina.Operand.imm 256 5)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 47) 3 4) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(76, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 76) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(79, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [(80, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 79) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(82, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [(83, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 82) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(85, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 59)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [(86, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 85) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 74) (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(89, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 89)
                                          (Fe.Sonatina.Operand.var 77)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(90, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 90)
                                          (Fe.Sonatina.Operand.var 80)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(91, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 91)
                                          (Fe.Sonatina.Operand.var 83)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(92, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 3] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 92)
                                          (Fe.Sonatina.Operand.var 86)
                                          (Fe.Sonatina.Ty.int 256)) },
                            { dsts := [(93, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                              inst := Fe.Sonatina.H.HInst.gep
                                        (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.array (Fe.Sonatina.Ty.int 256) 5))
                                        (Fe.Sonatina.Operand.var 58)
                                        [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 4] },
                            { dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.mstore
                                          (Fe.Sonatina.Operand.var 93)
                                          (Fe.Sonatina.Operand.var 88)
                                          (Fe.Sonatina.Ty.int 256)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

theorem gvn_check : checkFunc structs globals syms gvnPre gvnPost = true := by decide +kernel

theorem gvn_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hs : AdceH.SymsDeclared c syms) : FuncSimV c I gvnPost gvnPre :=
  checkFunc_sound gvn_check c I hc hg hs

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc structs globals syms gvnPost gvnPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Gvn.Kernel
