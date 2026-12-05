import Fe.Sonatina.Stage3.Steps.SccpAlias

/-!
# A real optimized function, checked by the kernel (`s3/prune`, `sccp_fold`)

`tested` of `known_product_destructure_storage/Store` (corpus v20 `top265`, `-O1`), before and after its `sccp_fold` step, as the handover
reader reads them: the fold `v22 = add 3 1` is replaced by its constant, so `v23 = evm_sload v22` becomes `evm_sload 4` and the phi
argument `v22` becomes `4`, and the dead `add` is removed.  `tested_check` is the checker decided by the kernel; `tested_funcSim` is what
`checkFunc_sound` gives from it, with no hypothesis but that decision.
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def testedPre : HFunc :=
    { name := "tested",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 3]) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Operand.imm 256 255)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.brTable
                               (Fe.Sonatina.Operand.var 35)
                               (some 9)
                               [(Fe.Sonatina.Operand.imm 256 0, 2), (Fe.Sonatina.Operand.imm 256 1, 4)]) },
                 { id := 2,
                   phis := [{ dst := 17,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 36, 11), (Fe.Sonatina.Operand.imm 256 0, 0)] }],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 17]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(22, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.imm 256 3)
                                          (Fe.Sonatina.Operand.imm 256 1)) },
                            { dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 22]) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(37, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 37) 10 11) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 33) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.var 22, Fe.Sonatina.Operand.var 36]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 2) }] }

def testedPost : HFunc :=
    { name := "tested",
      params := [(0, Fe.Sonatina.Ty.int 256)],
      rets := [Fe.Sonatina.Ty.int 256],
      blocks := [{ id := 0,
                   phis := [],
                   body := [{ dsts := [(8, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 3]) },
                            { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.and)
                                          (Fe.Sonatina.Operand.var 8)
                                          (Fe.Sonatina.Operand.imm 256 255)) }],
                   term := Fe.Sonatina.H.HTerm.base
                             (Fe.Sonatina.Term.brTable
                               (Fe.Sonatina.Operand.var 35)
                               (some 9)
                               [(Fe.Sonatina.Operand.imm 256 0, 2), (Fe.Sonatina.Operand.imm 256 1, 4)]) },
                 { id := 2,
                   phis := [{ dst := 17,
                              ty := Fe.Sonatina.Ty.int 256,
                              incoming := [(Fe.Sonatina.Operand.var 36, 11), (Fe.Sonatina.Operand.imm 256 0, 0)] }],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 17]) },
                 { id := 4,
                   phis := [],
                   body := [{ dsts := [(23, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.imm 256 4]) },
                            { dsts := [(36, Fe.Sonatina.Ty.int 256)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.bin
                                          (Fe.Sonatina.BinOp.add)
                                          (Fe.Sonatina.Operand.var 23)
                                          (Fe.Sonatina.Operand.var 0)) },
                            { dsts := [(37, Fe.Sonatina.Ty.int 1)],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.cmp
                                          (Fe.Sonatina.CmpOp.lt)
                                          (Fe.Sonatina.Operand.var 36)
                                          (Fe.Sonatina.Operand.var 23)) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 37) 10 11) },
                 { id := 9,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 33) },
                 { id := 10,
                   phis := [],
                   body := [],
                   term := Fe.Sonatina.H.HTerm.revertWord
                             (Fe.Sonatina.Operand.imm 256 1313373041)
                             (Fe.Sonatina.Operand.imm 256 17) },
                 { id := 11,
                   phis := [],
                   body := [{ dsts := [],
                              inst := Fe.Sonatina.H.HInst.base
                                        (Fe.Sonatina.Inst.evm
                                          (Fe.Sonatina.EvmOp.sstore)
                                          [Fe.Sonatina.Operand.imm 256 4, Fe.Sonatina.Operand.var 36]) }],
                   term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 2) }] }

theorem tested_check : checkFunc [] [] testedPre testedPost = true := by decide +kernel

theorem tested_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = []) (hg : c.globals = []) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) testedPost testedPre :=
  checkFunc_sound tested_check c I hc hg

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc [] [] testedPost testedPre = false := by decide +kernel

/-! ## The hash of an immediate word, a real function checked by the kernel (`s3/smallfix`)

`push__g79ff` of `lane_holds_before_halts/C` (corpus v21 `top265`, `-O1`, the runtime section, place 37), before and after its `sccp_fold`
step, as the handover reader reads them: `v77 = evm_keccak256_words 100.i256` is replaced by its value, the 256-bit immediate
`keccakOfWords [100]` (`0x2670…08d2`), in its use `v43 = add v77 v42`, and the dead statement is removed.  `kec_check` is the checker decided by
the kernel, which evaluates the hash (about 5 s with the pinned EVMLean: one Keccak block); `kec_funcSim` is what `checkFunc_sound` gives from it. -/

def kecStructs : List (String × List Ty) :=
[("layout_0", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_1", [Fe.Sonatina.Ty.int 256]),
 ("layout_2", [Fe.Sonatina.Ty.int 256]),
 ("layout_3", [Fe.Sonatina.Ty.int 256]),
 ("layout_4", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_5", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_6", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 1]),
 ("layout_7", []),
 ("layout_8", [Fe.Sonatina.Ty.struct "layout_7"]),
 ("layout_9", [Fe.Sonatina.Ty.int 256, Fe.Sonatina.Ty.int 256]),
 ("layout_10", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_10#0", Fe.Sonatina.Ty.struct "layout_10#1"]),
 ("layout_10#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_10#0", []),
 ("layout_10#1", [Fe.Sonatina.Ty.objRef (Fe.Sonatina.Ty.int 8)]),
 ("layout_11", [Fe.Sonatina.Ty.int 1, Fe.Sonatina.Ty.struct "layout_11#0", Fe.Sonatina.Ty.struct "layout_11#1"]),
 ("layout_11#names", [Fe.Sonatina.Ty.struct "variant_0", Fe.Sonatina.Ty.struct "variant_1"]),
 ("layout_11#0", []),
 ("layout_11#1", [Fe.Sonatina.Ty.int 256])]
def kecGlobals : List HGlobal :=
[]
def kecPre : HFunc :=
{ name := "push__g79ff",
  params := [(1, Fe.Sonatina.Ty.int 256)],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sload)
                                      [Fe.Sonatina.Operand.imm 256 100]) },
                        { dsts := [(5, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 5) 4 9) },
             { id := 9,
               phis := [],
               body := [{ dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.call
                                      "std__lib__evm__effects__revert_error__geb2e_7e36"
                                      [Fe.Sonatina.Operand.imm 256 65]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.unreachable) },
             { id := 4,
               phis := [],
               body := [{ dsts := [(75, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sstore)
                                      [Fe.Sonatina.Operand.imm 256 100, Fe.Sonatina.Operand.var 75]) },
                        { dsts := [(77, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.keccakWords [Fe.Sonatina.Operand.imm 256 100]) },
                        { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 3)) },
                        { dsts := [(43, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 77)
                                      (Fe.Sonatina.Operand.var 42)) },
                        { dsts := [(46, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 31)) },
                        { dsts := [(47, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 3)
                                      (Fe.Sonatina.Operand.var 46)) },
                        { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 43]) },
                        { dsts := [(60, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.var 47)
                                      (Fe.Sonatina.Operand.imm 256 255)) },
                        { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.not (Fe.Sonatina.Operand.var 60)) },
                        { dsts := [(62, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 21)
                                      (Fe.Sonatina.Operand.var 61)) },
                        { dsts := [(64, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.var 47)
                                      (Fe.Sonatina.Operand.var 1)) },
                        { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 64)
                                      (Fe.Sonatina.Operand.var 60)) },
                        { dsts := [(66, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.or)
                                      (Fe.Sonatina.Operand.var 62)
                                      (Fe.Sonatina.Operand.var 65)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sstore)
                                      [Fe.Sonatina.Operand.var 43, Fe.Sonatina.Operand.var 66]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }
def kecPost : HFunc :=
{ name := "push__g79ff",
  params := [(1, Fe.Sonatina.Ty.int 256)],
  rets := [],
  blocks := [{ id := 0,
               phis := [],
               body := [{ dsts := [(3, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sload)
                                      [Fe.Sonatina.Operand.imm 256 100]) },
                        { dsts := [(5, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 18446744073709551615)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 5) 4 9) },
             { id := 9,
               phis := [],
               body := [{ dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.call
                                      "std__lib__evm__effects__revert_error__geb2e_7e36"
                                      [Fe.Sonatina.Operand.imm 256 65]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.unreachable) },
             { id := 4,
               phis := [],
               body := [{ dsts := [(75, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sstore)
                                      [Fe.Sonatina.Operand.imm 256 100, Fe.Sonatina.Operand.var 75]) },
                        { dsts := [(42, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shr)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 3)) },
                        { dsts := [(43, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.imm
                                        256
                                        17385872270140913825666367956517731270094621555228275961425792378517567244498)
                                      (Fe.Sonatina.Operand.var 42)) },
                        { dsts := [(46, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 3)
                                      (Fe.Sonatina.Operand.imm 256 31)) },
                        { dsts := [(47, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 3)
                                      (Fe.Sonatina.Operand.var 46)) },
                        { dsts := [(21, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 43]) },
                        { dsts := [(60, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.var 47)
                                      (Fe.Sonatina.Operand.imm 256 255)) },
                        { dsts := [(61, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.not (Fe.Sonatina.Operand.var 60)) },
                        { dsts := [(62, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 21)
                                      (Fe.Sonatina.Operand.var 61)) },
                        { dsts := [(64, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.var 47)
                                      (Fe.Sonatina.Operand.var 1)) },
                        { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.and)
                                      (Fe.Sonatina.Operand.var 64)
                                      (Fe.Sonatina.Operand.var 60)) },
                        { dsts := [(66, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.or)
                                      (Fe.Sonatina.Operand.var 62)
                                      (Fe.Sonatina.Operand.var 65)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.sstore)
                                      [Fe.Sonatina.Operand.var 43, Fe.Sonatina.Operand.var 66]) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

theorem kec_check : checkFunc kecStructs kecGlobals kecPre kecPost = true := by decide +kernel

theorem kec_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = kecStructs) (hg : c.globals = kecGlobals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) kecPost kecPre :=
  checkFunc_sound kec_check c I hc hg

-- the other way round is no refinement the check accepts (the output defines a statement the input lacks)
example : checkFunc kecStructs kecGlobals kecPost kecPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.SccpAlias.Kernel
