import Fe.Sonatina.Stage3.Steps.LoadStore

/-!
# A real `load_store` step across blocks, checked by the kernel (`s3/loops`, tier B)

`contract_runtime_root_Wallet` of `signature/Wallet` (corpus v21 `top265`, the runtime section, place 51), before and after its `load_store`
step, as the handover reader reads them.  The step removes two `mload`s of a struct (`__enum_lowered_layout_10_12`, an `alloca` of the
function) that read, in the next blocks, what the join block 347 stored from its phis: block 349 reads the field at offset 32 of the
root (a `gep` and two bitcasts) and block 351 the one at offset 64 (a `gep` of the bitcast); the compiler uses the phis `v450` and `v451` instead.
The facts hold at the entry of blocks 349 and 351 (claimed by `availHint`, checked by `hintOk`: the one predecessor of each ends with
them), and the three stores into the root, no longer read, go with the root (hops 3 and 4).
`check` is `LoadStore.checkFunc` decided by the kernel, `checkUpdate` the step's check on the section, and `objRefines` what
`checkUpdate_sound` gives from it (under the conditions of the frame, `ObjRefinesQ`).  `forwards` and `claims` are what hops 1 and 2 need: the two loads are forwarded, from the claims.
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Wallet

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def structs : List (String × List Ty) :=
[("layout_0", [Fe.Sonatina.Ty.int 256]),
 ("layout_1", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_2", [Fe.Sonatina.Ty.int 256]),
 ("layout_3", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_5", [Fe.Sonatina.Ty.struct "layout_0", Fe.Sonatina.Ty.struct "layout_1"]),
 ("layout_6", []),
 ("layout_7", [Fe.Sonatina.Ty.struct "layout_6"]),
 ("layout_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_14", [Fe.Sonatina.Ty.int 256]),
 ("__enum_lowered_layout_10_12", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("__enum_lowered_layout_8_10", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("__enum_lowered_layout_9_11", [Fe.Sonatina.Ty.int 256]),
 ("layout_8", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_8#0", Fe.Sonatina.Ty.struct "layout_8#1"]),
 ("layout_8#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_8#0", []),
 ("layout_8#1", [Fe.Sonatina.Ty.int 256]),
 ("layout_9", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_9#0", Fe.Sonatina.Ty.struct "layout_9#1"]),
 ("layout_9#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_9#0", []),
 ("layout_9#1", []),
 ("layout_10", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_10#0", Fe.Sonatina.Ty.struct "layout_10#1"]),
 ("layout_10#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_10#0", [Fe.Sonatina.Ty.enum "layout_8"]),
 ("layout_10#1", [Fe.Sonatina.Ty.enum "layout_9"]),
 ("layout_11", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_11#0", Fe.Sonatina.Ty.struct "layout_11#1"]),
 ("layout_11#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_11#0", []),
 ("layout_11#1", [Fe.Sonatina.Ty.int 8]),
 ("layout_13", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_13#0", Fe.Sonatina.Ty.struct "layout_13#1"]),
 ("layout_13#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_13#0", []),
 ("layout_13#1", [Fe.Sonatina.Ty.struct "layout_12"]),
 ("layout_15", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_15#0", Fe.Sonatina.Ty.struct "layout_15#1"]),
 ("layout_15#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_15#0", []),
 ("layout_15#1", [Fe.Sonatina.Ty.struct "layout_14"])]
def globals : List HGlobal :=
[]
def pre : HFunc :=
{ name := "contract_runtime_root_Wallet",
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
                           [(Fe.Sonatina.Operand.imm 256 371636862, 7)]) },
             { id := 3,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 7,
               phis := [],
               body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(196, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 9)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 196) 9 8) },
             { id := 8,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 9,
               phis := [],
               body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 14)
                                      (Fe.Sonatina.Operand.imm 256 4)) },
                        { dsts := [(30, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.slt)
                                      (Fe.Sonatina.Operand.var 29)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 30) 40 51) },
             { id := 40,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 51,
               phis := [],
               body := [{ dsts := [(31, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(107, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 36]) },
                        { dsts := [(109, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 107)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907853269984665640564039457584007913129639931)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 109) 171 173) },
             { id := 171,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 173,
               phis := [],
               body := [{ dsts := [(110, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 4)
                                      (Fe.Sonatina.Operand.var 107)) },
                        { dsts := [(242, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 110)
                                      (Fe.Sonatina.Operand.var 31)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 242) 310 312) },
             { id := 310,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 311,
               phis := [],
               body := [{ dsts := [(247, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.var 110]) },
                        { dsts := [(367, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 110)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(414, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 367)) },
                        { dsts := [(415, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 367)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 415) 322 324) },
             { id := 312,
               phis := [],
               body := [{ dsts := [(243, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 110)) },
                        { dsts := [(244, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 243)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 244) 310 311) },
             { id := 313,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 314,
               phis := [],
               body := [{ dsts := [(256, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 63)) },
                        { dsts := [(258, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 256)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907853269984665640564039457584007913129639904)) },
                        { dsts := [(259, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 258)) },
                        { dsts := [(260, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 259)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(368, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 247)) },
                        { dsts := [(416, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 258)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(417, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 258)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 417) 318 319) },
             { id := 318,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 319,
               phis := [],
               body := [{ dsts := [(265, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 260)
                                      (Fe.Sonatina.Operand.var 416)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 265)
                                      (Fe.Sonatina.Operand.imm 256 0)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataCopy)
                                      [Fe.Sonatina.Operand.var 260,
                                       Fe.Sonatina.Operand.var 110,
                                       Fe.Sonatina.Operand.var 368]) },
                        { dsts := [(271, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 271) 328 329) },
             { id := 321,
               phis := [],
               body := [{ dsts := [(254, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551552)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 254) 313 314) },
             { id := 322,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 324,
               phis := [],
               body := [{ dsts := [(252, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.var 414)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 252) 313 321) },
             { id := 328,
               phis := [],
               body := [{ dsts := [(175, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 260)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(277, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 175) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(278, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 175)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(279, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 278) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(280, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 65)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 280) 330 331) },
             { id := 329,
               phis := [],
               body := [{ dsts := [(273, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 65)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 273) 328 307) },
             { id := 330,
               phis := [],
               body := [{ dsts := [(289, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 175)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(290, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.mloadBytes
                                    (Fe.Sonatina.Operand.var 289)
                                    (Fe.Sonatina.Operand.imm 256 1) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 294) },
             { id := 331,
               phis := [],
               body := [{ dsts := [(282, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 255)
                                      (Fe.Sonatina.Operand.var 279)) },
                        { dsts := [(284, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 282)
                                      (Fe.Sonatina.Operand.imm 256 27)) },
                        { dsts := [(286, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 279)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        57896044618658097711785492504343953926634992332820282019728792003956564819967)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 294) },
             { id := 289, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 307) },
             { id := 294,
               phis := [{ dst := 374,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 279, 330), (Fe.Sonatina.Operand.var 286, 331)] },
                        { dst := 369,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 290, 330), (Fe.Sonatina.Operand.var 284, 331)] }],
               body := [{ dsts := [(296, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12")) },
                        { dsts := [(298, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Operand.imm 256 27)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 298) 337 338) },
             { id := 334,
               phis := [],
               body := [{ dsts := [(308, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 374)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        57896044618658097711785492504343953926418782139537452191302581570759080747168)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 308) 347 340) },
             { id := 335,
               phis := [],
               body := [{ dsts := [(306, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 374)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 306) 347 334) },
             { id := 336,
               phis := [],
               body := [{ dsts := [(304, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 277)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907852837564279074904382605163141518161494337)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 335 347) },
             { id := 337,
               phis := [],
               body := [{ dsts := [(302, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 277)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 302) 347 336) },
             { id := 338,
               phis := [],
               body := [{ dsts := [(300, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Operand.imm 256 28)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 300) 337 347) },
             { id := 340,
               phis := [],
               body := [{ dsts := [(310, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 128)) },
                        { dsts := [(311, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 310)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 4]) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.var 88)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(312, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 312)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 277)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(315, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 315)
                                      (Fe.Sonatina.Operand.var 374)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(316, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.gas) []) },
                        { dsts := [(317, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.staticCall)
                                      [Fe.Sonatina.Operand.var 316,
                                       Fe.Sonatina.Operand.imm 256 1,
                                       Fe.Sonatina.Operand.var 311,
                                       Fe.Sonatina.Operand.imm 256 128,
                                       Fe.Sonatina.Operand.var 311,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(318, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 317)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 318) 347 342) },
             { id := 342,
               phis := [],
               body := [{ dsts := [(321, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.returnDataSize) []) },
                        { dsts := [(322, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 321)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 322) 347 344) },
             { id := 344,
               phis := [],
               body := [{ dsts := [(325, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 311) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(326, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 325)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 326) 347 346) },
             { id := 346, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 347) },
             { id := 347,
               phis := [{ dst := 463,
                          ty := Fe.Sonatina.Ty.int 1,
                          incoming := [(Fe.Sonatina.Operand.imm 1 0, 334),
                                       (Fe.Sonatina.Operand.imm 1 0, 335),
                                       (Fe.Sonatina.Operand.imm 1 0, 336),
                                       (Fe.Sonatina.Operand.imm 1 0, 337),
                                       (Fe.Sonatina.Operand.imm 1 0, 338),
                                       (Fe.Sonatina.Operand.imm 1 1, 340),
                                       (Fe.Sonatina.Operand.imm 1 0, 342),
                                       (Fe.Sonatina.Operand.imm 1 0, 344),
                                       (Fe.Sonatina.Operand.imm 1 0, 346)] },
                        { dst := 449,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 1, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.imm 256 0, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] },
                        { dst := 450,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.imm 256 1, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] },
                        { dst := 451,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.var 325, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] }],
               body := [{ dsts := [(460, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 460)
                                      (Fe.Sonatina.Operand.var 449)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(461, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 461)
                                      (Fe.Sonatina.Operand.var 450)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(462, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 462)
                                      (Fe.Sonatina.Operand.var 451)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 463)
                           (some 307)
                           [(Fe.Sonatina.Operand.imm 1 0, 349)]) },
             { id := 349,
               phis := [],
               body := [{ dsts := [(401, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                        { dsts := [(402, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 401)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))) },
                        { dsts := [(403, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 1))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 402)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 1))) },
                        { dsts := [(447, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 403) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(448, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.truncNuw (Fe.Sonatina.Operand.var 447) (Fe.Sonatina.Ty.int 1) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 448)
                           (some 307)
                           [(Fe.Sonatina.Operand.imm 1 1, 351)]) },
             { id := 351,
               phis := [],
               body := [{ dsts := [(407, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))
                                    (Fe.Sonatina.Operand.var 402)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                        { dsts := [(344, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 407) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(193, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 344)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        1390849295786071768276380950238675083608645509734)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 193) 307 289) },
             { id := 307,
               phis := [{ dst := 195,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm
                                          256
                                          10019309979067222254582373821846632475949454479833780424560900009889672200192,
                                        351),
                                       (Fe.Sonatina.Operand.imm 256 0, 289),
                                       (Fe.Sonatina.Operand.imm 256 0, 329),
                                       (Fe.Sonatina.Operand.imm 256 0, 347),
                                       (Fe.Sonatina.Operand.imm 256 0, 349)] }],
               body := [{ dsts := [(354, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(355, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 354)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 355)
                                      (Fe.Sonatina.Operand.var 195)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmReturn
                           (Fe.Sonatina.Operand.var 355)
                           (Fe.Sonatina.Operand.imm 256 32)) }] }
def post : HFunc :=
{ name := "contract_runtime_root_Wallet",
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
                           [(Fe.Sonatina.Operand.imm 256 371636862, 7)]) },
             { id := 3,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 7,
               phis := [],
               body := [{ dsts := [(9, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.callValue) []) },
                        { dsts := [(196, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 9)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 196) 9 8) },
             { id := 8,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 9,
               phis := [],
               body := [{ dsts := [(14, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(29, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 14)
                                      (Fe.Sonatina.Operand.imm 256 4)) },
                        { dsts := [(30, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.slt)
                                      (Fe.Sonatina.Operand.var 29)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 30) 40 51) },
             { id := 40,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 51,
               phis := [],
               body := [{ dsts := [(31, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.calldataSize) []) },
                        { dsts := [(107, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 36]) },
                        { dsts := [(109, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 107)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907853269984665640564039457584007913129639931)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 109) 171 173) },
             { id := 171,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 173,
               phis := [],
               body := [{ dsts := [(110, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 4)
                                      (Fe.Sonatina.Operand.var 107)) },
                        { dsts := [(242, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 110)
                                      (Fe.Sonatina.Operand.var 31)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 242) 310 312) },
             { id := 310,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 311,
               phis := [],
               body := [{ dsts := [(247, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.var 110]) },
                        { dsts := [(367, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 110)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(414, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 367)) },
                        { dsts := [(415, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 367)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 415) 322 324) },
             { id := 312,
               phis := [],
               body := [{ dsts := [(243, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 31)
                                      (Fe.Sonatina.Operand.var 110)) },
                        { dsts := [(244, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 243)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 244) 310 311) },
             { id := 313,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmRevert (Fe.Sonatina.Operand.imm 256 0) (Fe.Sonatina.Operand.imm 256 0)) },
             { id := 314,
               phis := [],
               body := [{ dsts := [(256, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 63)) },
                        { dsts := [(258, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 256)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907853269984665640564039457584007913129639904)) },
                        { dsts := [(259, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.var 258)) },
                        { dsts := [(260, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 259)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(368, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm 256 32)
                                      (Fe.Sonatina.Operand.var 247)) },
                        { dsts := [(416, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.sub)
                                      (Fe.Sonatina.Operand.var 258)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(417, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 258)
                                      (Fe.Sonatina.Operand.imm 256 32)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 417) 318 319) },
             { id := 318,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 319,
               phis := [],
               body := [{ dsts := [(265, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 260)
                                      (Fe.Sonatina.Operand.var 416)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 265)
                                      (Fe.Sonatina.Operand.imm 256 0)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataCopy)
                                      [Fe.Sonatina.Operand.var 260,
                                       Fe.Sonatina.Operand.var 110,
                                       Fe.Sonatina.Operand.var 368]) },
                        { dsts := [(271, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 64)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 271) 328 329) },
             { id := 321,
               phis := [],
               body := [{ dsts := [(254, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551552)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 254) 313 314) },
             { id := 322,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 17) },
             { id := 324,
               phis := [],
               body := [{ dsts := [(252, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.var 414)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 252) 313 321) },
             { id := 328,
               phis := [],
               body := [{ dsts := [(175, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 260)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(277, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 175) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(278, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 175)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(279, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 278) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(280, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 65)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 280) 330 331) },
             { id := 329,
               phis := [],
               body := [{ dsts := [(273, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 247)
                                      (Fe.Sonatina.Operand.imm 256 65)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 273) 328 307) },
             { id := 330,
               phis := [],
               body := [{ dsts := [(289, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 175)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [(290, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.mloadBytes
                                    (Fe.Sonatina.Operand.var 289)
                                    (Fe.Sonatina.Operand.imm 256 1) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 294) },
             { id := 331,
               phis := [],
               body := [{ dsts := [(282, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 255)
                                      (Fe.Sonatina.Operand.var 279)) },
                        { dsts := [(284, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 282)
                                      (Fe.Sonatina.Operand.imm 256 27)) },
                        { dsts := [(286, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 279)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        57896044618658097711785492504343953926634992332820282019728792003956564819967)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 294) },
             { id := 289, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 307) },
             { id := 294,
               phis := [{ dst := 374,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 279, 330), (Fe.Sonatina.Operand.var 286, 331)] },
                        { dst := 369,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.var 290, 330), (Fe.Sonatina.Operand.var 284, 331)] }],
               body := [{ dsts := [(296, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12")) },
                        { dsts := [(298, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Operand.imm 256 27)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 298) 337 338) },
             { id := 334,
               phis := [],
               body := [{ dsts := [(308, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.gt)
                                      (Fe.Sonatina.Operand.var 374)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        57896044618658097711785492504343953926418782139537452191302581570759080747168)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 308) 347 340) },
             { id := 335,
               phis := [],
               body := [{ dsts := [(306, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 374)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 306) 347 334) },
             { id := 336,
               phis := [],
               body := [{ dsts := [(304, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 277)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        115792089237316195423570985008687907852837564279074904382605163141518161494337)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 304) 335 347) },
             { id := 337,
               phis := [],
               body := [{ dsts := [(302, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 277)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 302) 347 336) },
             { id := 338,
               phis := [],
               body := [{ dsts := [(300, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Operand.imm 256 28)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 300) 337 347) },
             { id := 340,
               phis := [],
               body := [{ dsts := [(310, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 128)) },
                        { dsts := [(311, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 310)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(88, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.calldataLoad)
                                      [Fe.Sonatina.Operand.imm 256 4]) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.var 88)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(312, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 312)
                                      (Fe.Sonatina.Operand.var 369)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(313, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 64)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 313)
                                      (Fe.Sonatina.Operand.var 277)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(315, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 311)
                                      (Fe.Sonatina.Operand.imm 256 96)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 315)
                                      (Fe.Sonatina.Operand.var 374)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(316, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.gas) []) },
                        { dsts := [(317, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.staticCall)
                                      [Fe.Sonatina.Operand.var 316,
                                       Fe.Sonatina.Operand.imm 256 1,
                                       Fe.Sonatina.Operand.var 311,
                                       Fe.Sonatina.Operand.imm 256 128,
                                       Fe.Sonatina.Operand.var 311,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(318, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 317)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 318) 347 342) },
             { id := 342,
               phis := [],
               body := [{ dsts := [(321, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.returnDataSize) []) },
                        { dsts := [(322, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 321)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 322) 347 344) },
             { id := 344,
               phis := [],
               body := [{ dsts := [(325, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 311) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(326, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.isZero (Fe.Sonatina.Operand.var 325)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 326) 347 346) },
             { id := 346, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 347) },
             { id := 347,
               phis := [{ dst := 463,
                          ty := Fe.Sonatina.Ty.int 1,
                          incoming := [(Fe.Sonatina.Operand.imm 1 0, 334),
                                       (Fe.Sonatina.Operand.imm 1 0, 335),
                                       (Fe.Sonatina.Operand.imm 1 0, 336),
                                       (Fe.Sonatina.Operand.imm 1 0, 337),
                                       (Fe.Sonatina.Operand.imm 1 0, 338),
                                       (Fe.Sonatina.Operand.imm 1 1, 340),
                                       (Fe.Sonatina.Operand.imm 1 0, 342),
                                       (Fe.Sonatina.Operand.imm 1 0, 344),
                                       (Fe.Sonatina.Operand.imm 1 0, 346)] },
                        { dst := 449,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 1, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.imm 256 0, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] },
                        { dst := 450,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.imm 256 1, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] },
                        { dst := 451,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm 256 0, 340),
                                       (Fe.Sonatina.Operand.imm 256 0, 342),
                                       (Fe.Sonatina.Operand.imm 256 0, 344),
                                       (Fe.Sonatina.Operand.var 325, 346),
                                       (Fe.Sonatina.Operand.imm 256 0, 334),
                                       (Fe.Sonatina.Operand.imm 256 0, 335),
                                       (Fe.Sonatina.Operand.imm 256 0, 336),
                                       (Fe.Sonatina.Operand.imm 256 0, 337),
                                       (Fe.Sonatina.Operand.imm 256 0, 338)] }],
               body := [{ dsts := [(460, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 0] },
                        { dsts := [(461, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 1] },
                        { dsts := [(462, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 64 0, Fe.Sonatina.Operand.imm 64 2] }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 463)
                           (some 307)
                           [(Fe.Sonatina.Operand.imm 1 0, 349)]) },
             { id := 349,
               phis := [],
               body := [{ dsts := [(401, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_10_12"))
                                    (Fe.Sonatina.Operand.var 296)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                        { dsts := [(402, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 401)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))) },
                        { dsts := [(403, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 1))],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.bitcast)
                                      (Fe.Sonatina.Operand.var 402)
                                      (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 1))) },
                        { dsts := [(448, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.truncNuw (Fe.Sonatina.Operand.var 450) (Fe.Sonatina.Ty.int 1) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.brTable
                           (Fe.Sonatina.Operand.var 448)
                           (some 307)
                           [(Fe.Sonatina.Operand.imm 1 1, 351)]) },
             { id := 351,
               phis := [],
               body := [{ dsts := [(407, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.gep
                                    (Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.struct "__enum_lowered_layout_8_10"))
                                    (Fe.Sonatina.Operand.var 402)
                                    [Fe.Sonatina.Operand.imm 256 0, Fe.Sonatina.Operand.imm 256 1] },
                        { dsts := [(193, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.eq)
                                      (Fe.Sonatina.Operand.var 451)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        1390849295786071768276380950238675083608645509734)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 193) 307 289) },
             { id := 307,
               phis := [{ dst := 195,
                          ty := Fe.Sonatina.Ty.int 256,
                          incoming := [(Fe.Sonatina.Operand.imm
                                          256
                                          10019309979067222254582373821846632475949454479833780424560900009889672200192,
                                        351),
                                       (Fe.Sonatina.Operand.imm 256 0, 289),
                                       (Fe.Sonatina.Operand.imm 256 0, 329),
                                       (Fe.Sonatina.Operand.imm 256 0, 347),
                                       (Fe.Sonatina.Operand.imm 256 0, 349)] }],
               body := [{ dsts := [(354, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 32)) },
                        { dsts := [(355, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cast
                                      (Fe.Sonatina.CastOp.ptrToInt)
                                      (Fe.Sonatina.Operand.var 354)
                                      (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mstore
                                      (Fe.Sonatina.Operand.var 355)
                                      (Fe.Sonatina.Operand.var 195)
                                      (Fe.Sonatina.Ty.int 256)) }],
               term := Fe.Sonatina.H.HTerm.base
                         (Fe.Sonatina.Term.evmReturn
                           (Fe.Sonatina.Operand.var 355)
                           (Fe.Sonatina.Operand.imm 256 32)) }] }

theorem check : LoadStore.checkFunc structs globals pre post = true := by decide +kernel

/-- The loads the output lacks that the scan forwards from the claims at the entry of each block, with their values. -/
theorem forwards : (LsPlan.fwdList structs pre post).map (fun p => p.1) = [447, 344] := by decide +kernel

/-- The claims the checker finds are inductive, and a block that forwards a load has them: three at the entry of block 349. -/
theorem claims :
    MemAvail.hintOk structs pre (MemAvail.privRoots structs pre)
      (MemAvail.availHint structs pre (MemAvail.privRoots structs pre)) = true := by decide +kernel

/-- A section made of the function after the step, and the object of two of them. -/
def sec : HSection := ⟨⟨structs, [post], none, globals⟩, "contract_runtime_root_Wallet", []⟩

theorem checkUpdate : LoadStore.checkUpdate ⟨sec, sec⟩ [pre] [pre] = true := by decide +kernel

theorem objRefines (rc ic : ByteArray) :
    ObjRefinesQ rc ic ⟨sec.update [pre], sec.update [pre]⟩ ⟨sec, sec⟩ :=
  LoadStore.checkUpdate_sound rc ic checkUpdate

-- the other way round is no refinement the check accepts (the output lacks a statement the input has)
example : LoadStore.checkFunc structs globals post pre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Wallet
