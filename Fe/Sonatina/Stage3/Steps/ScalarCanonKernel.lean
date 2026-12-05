import Fe.Sonatina.Stage3.Steps.ScalarCanon

/-!
# A real block with a nested shift rewritten, checked by the kernel (`s3/cfgphi`)

The `scalar_canonicalize` step of `compress` of `Precompiles/Blake2F` (corpus v21 `top265`, the runtime section, place 35) changes one
statement of a function of 3,337 statements, `v15453 = shl 5 v17229` to `v15453 = shl 9 v97`, with `v17229 = shl 4 v97` two statements
above it and a hoisted `sym_addr` (`v15452`) between the two.  The whole function takes the kernel more than twenty minutes (the strict-SSA
check of `AdceH` over 3,337 statements), so this is an EXCERPT of the real text: block 51 of `compress` as it is (statement for statement,
from `v97 = evm_umod v15368 10` to the branch on `v112`), its two successors cut to the real `block53` (the revert) and the first four
statements of the real `block55` (which reads `v17229` again and is not a shift pair: `shl 5 (add v17229 1)`), and the phi of `v15368`
replaced by the parameter `v15368`.  `pre` is that function before the step, `post` after it, both as the handover reader reads them;
`tested_check` is the checker decided by the kernel and `tested_funcSim` is what `checkFunc_sound` gives from it, for every context that has
the module's struct types and globals (none are used), with no other hypothesis.
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon.Kernel

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def structs : List (String × List Ty) := []

def globals : List HGlobal := []

def pre : HFunc :=
{ name := "compress",
  params := [(15368, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 51) },
             { id := 51,
               phis := [],
               body := [{ dsts := [(97, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.evmUmod)
                                      (Fe.Sonatina.Operand.var 15368)
                                      (Fe.Sonatina.Operand.imm 256 10)) },
                        { dsts := [(17229, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 4)
                                      (Fe.Sonatina.Operand.var 97)) },
                        { dsts := [(15452, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_2_2") },
                        { dsts := [(15453, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 17229)) },
                        { dsts := [(15454, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 15452)
                                      (Fe.Sonatina.Operand.var 15453)) },
                        { dsts := [(15455, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.codeCopy)
                                      [Fe.Sonatina.Operand.var 15455,
                                       Fe.Sonatina.Operand.var 15454,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(15456, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 15455) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(112, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 15456)
                                      (Fe.Sonatina.Operand.imm 256 16)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 112) 55 53) },
             { id := 53,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 55,
               phis := [],
               body := [{ dsts := [(11860, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 17229)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(15457, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_2_2") },
                        { dsts := [(15458, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 11860)) },
                        { dsts := [(15459, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 15457)
                                      (Fe.Sonatina.Operand.var 15458)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 15459]) }] }

def post : HFunc :=
{ name := "compress",
  params := [(15368, Fe.Sonatina.Ty.int 256)],
  rets := [Fe.Sonatina.Ty.int 256],
  blocks := [{ id := 0, phis := [], body := [], term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.jump 51) },
             { id := 51,
               phis := [],
               body := [{ dsts := [(97, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.evmUmod)
                                      (Fe.Sonatina.Operand.var 15368)
                                      (Fe.Sonatina.Operand.imm 256 10)) },
                        { dsts := [(17229, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 4)
                                      (Fe.Sonatina.Operand.var 97)) },
                        { dsts := [(15452, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_2_2") },
                        { dsts := [(15453, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 9)
                                      (Fe.Sonatina.Operand.var 97)) },
                        { dsts := [(15454, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 15452)
                                      (Fe.Sonatina.Operand.var 15453)) },
                        { dsts := [(15455, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                          inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.alloca (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.evm
                                      (Fe.Sonatina.EvmOp.codeCopy)
                                      [Fe.Sonatina.Operand.var 15455,
                                       Fe.Sonatina.Operand.var 15454,
                                       Fe.Sonatina.Operand.imm 256 32]) },
                        { dsts := [(15456, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.mload (Fe.Sonatina.Operand.var 15455) (Fe.Sonatina.Ty.int 256)) },
                        { dsts := [(112, Fe.Sonatina.Ty.int 1)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.cmp
                                      (Fe.Sonatina.CmpOp.lt)
                                      (Fe.Sonatina.Operand.var 15456)
                                      (Fe.Sonatina.Operand.imm 256 16)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 112) 55 53) },
             { id := 53,
               phis := [],
               body := [],
               term := Fe.Sonatina.H.HTerm.revertWord
                         (Fe.Sonatina.Operand.imm 256 1313373041)
                         (Fe.Sonatina.Operand.imm 256 50) },
             { id := 55,
               phis := [],
               body := [{ dsts := [(11860, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 17229)
                                      (Fe.Sonatina.Operand.imm 256 1)) },
                        { dsts := [(15457, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.symAddr "$__sonatina_const_words_const_region_2_2") },
                        { dsts := [(15458, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.shl)
                                      (Fe.Sonatina.Operand.imm 256 5)
                                      (Fe.Sonatina.Operand.var 11860)) },
                        { dsts := [(15459, Fe.Sonatina.Ty.int 256)],
                          inst := Fe.Sonatina.H.HInst.base
                                    (Fe.Sonatina.Inst.bin
                                      (Fe.Sonatina.BinOp.add)
                                      (Fe.Sonatina.Operand.var 15457)
                                      (Fe.Sonatina.Operand.var 15458)) }],
               term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret [Fe.Sonatina.Operand.var 15459]) }] }

theorem tested_check : checkFunc structs globals pre post = true := by decide +kernel

theorem tested_funcSim (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) post pre :=
  checkFunc_sound tested_check c I hc hg

-- the other way round is no refinement the check accepts
example : checkFunc structs globals post pre = false := by decide +kernel

/-- `g` with `v15453` computed as `shl c x`. -/
def reshift (c x : Nat) (g : HFunc) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.map fun s =>
    if (s.dsts.map Prod.fst) = [15453] then { s with inst := .base (.bin .shl (.imm 256 c) (.var x)) } else s } }

/-- `g` with the statement `v15452` between the two shifts computing `i`. -/
def midAs (i : HInst) (g : HFunc) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.map fun s =>
    if (s.dsts.map Prod.fst) = [15452] then { s with inst := i } else s } }

-- the wrong sum, the sum of another operand, and `shl 5` kept as it is (not rewritten): each is refused
example : checkFunc structs globals pre (reshift 10 97 pre) = false := by decide +kernel
example : checkFunc structs globals pre (reshift 9 15368 pre) = false := by decide +kernel
example : checkFunc structs globals pre pre = false := by decide +kernel

-- across a statement that may change the state (a call, an allocation) the pair is not rewritten: the same output is refused
example : checkFunc structs globals (midAs (.base (.call "g" [])) pre) (midAs (.base (.call "g" [])) post) = false := by decide +kernel
example : checkFunc structs globals (midAs (.base (.alloca (.int 256))) pre) (midAs (.base (.alloca (.int 256))) post) = false := by
  decide +kernel

-- another `sym_addr` between them is still rewritten
example : checkFunc structs globals (midAs (.base (.symAddr "s")) pre) (midAs (.base (.symAddr "s")) post) = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.ScalarCanon.Kernel
