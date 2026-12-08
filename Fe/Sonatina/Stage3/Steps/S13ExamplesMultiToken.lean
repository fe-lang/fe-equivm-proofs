import Fe.Sonatina.Stage3.Place.ExamplesSpill
import Fe.Sonatina.Stage3.Steps.S13Examples
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.Slice3g

/-!
# MultiToken's bytes to the module `ir` (`s3/front2`)

`slice3f_sound` for MultiToken (`top265-O0/erc721_erc1155_try_transfer`), the smallest contract with an `obj_byval_abi` step that
passes every check: its runtime has 8 functions that pass by value or return an aggregate through a hidden output, which
`ObjByval.checkUpdate` accepts (unfolded modes), 23 that `obj_lower` lowers (`ObjLower.checkUpdate`), and a function with a memory
spill (the Slice 1 hypotheses are those of `ExamplesSpill.lean`).  The bytes the compiler wrote (the `.bin` files) refine the
object the module of its own `ir` denotes; every hypothesis is decided by the kernel, and the deployment and globals links are
instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture MultiToken "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
select_fixture MultiToken.ir "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
select_unoptimized MultiToken.irU "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json" like MultiToken.ir

/-- `ir` and `ir_unoptimized` of MultiToken are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem MultiToken.irU_eq : MultiToken.irU = MultiToken.ir := rfl

/-- The four early passes of MultiToken are accepted (every one empty). -/
theorem MultiToken.pre_check : Pre.check MultiToken.pre MultiToken.before = true := by
  decide +kernel

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13 fixture's). -/
theorem MultiToken.s13_check_h : check MultiToken.before _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.h = true := by
  decide +kernel

/-- The memory legalization of MultiToken, accepted by the kernel. -/
theorem MultiToken.mem_check : Mem.check MultiToken.mem (MultiToken.pre.before MultiToken.before) = true := by
  decide +kernel

/-- The five early passes after `evm_legalize` of MultiToken, accepted by the kernel. -/
theorem MultiToken.early_check :
    Early.check MultiToken.early (MultiToken.mem.before (MultiToken.pre.before MultiToken.before)) = true := by
  decide +kernel

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of MultiToken, accepted by the kernel. -/
theorem MultiToken.head_check :
    Early.Head.check MultiToken.head (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))) = true := by
  decide +kernel

/-- The eight passes `constref_specialize` to `obj_lower` of MultiToken, accepted by the kernel: `obj_byval_abi` by `ObjByval.checkUpdate`
on its 8 functions, `obj_lower` by `ObjLower.checkUpdate` on its 23, the other six empty. -/
theorem MultiToken.front_check :
    Early.Front.check MultiToken.front (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of MultiToken for the entries of
its object declaration, accepted by the kernel. -/
theorem MultiToken.select_check :
    Select.check MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))) = true := by
  decide +kernel

/-- MultiToken's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem MultiToken.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.s.code "runtime") (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.s.code "init") (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.check _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.placeCheck MultiToken.s13_check_h MultiToken.pre_check
    MultiToken.mem_check MultiToken.early_check MultiToken.head_check MultiToken.front_check MultiToken.select_check

/-- `MultiToken.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem MultiToken.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.runtimeBin (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.initBin (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_init]
  exact MultiToken.refines_code_ir

/-- MultiToken's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`MultiToken.irU_eq`, `ModOpt.check_of_eq`). -/
theorem MultiToken.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.runtimeBin (Object.ofModule MultiToken.irU.module MultiToken.irU.initEntry MultiToken.irU.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.initBin (Object.ofModule MultiToken.irU.module MultiToken.irU.initEntry MultiToken.irU.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.check _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.placeCheck MultiToken.s13_check_h MultiToken.pre_check
    MultiToken.mem_check MultiToken.early_check MultiToken.head_check MultiToken.front_check MultiToken.select_check
    (ModOpt.check_of_eq (mo := []) MultiToken.irU_eq rfl _ _)

/-- A deployment by MultiToken's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its module
denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem MultiToken.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.check _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.placeCheck _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.deployTail MultiToken.s13_check_h
    MultiToken.pre_check MultiToken.mem_check MultiToken.early_check MultiToken.head_check MultiToken.front_check
    MultiToken.select_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`: `placeCheck` includes
`embedsGlobals`). -/
theorem MultiToken.globalsRead_ir :
    (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.runtimeBin ∧
      (Object.ofModule MultiToken.ir.module MultiToken.ir.initEntry MultiToken.ir.runtimeEntry (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).init.symbols (MultiToken.front.before (MultiToken.head.before (MultiToken.early.before (MultiToken.mem.before (MultiToken.pre.before MultiToken.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.code_init]
  exact slice3f_globalsRead (r := MultiToken.pre) (m := MultiToken.mem) (e := MultiToken.early) (d := MultiToken.head)
    (f := MultiToken.front) _root_.Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.placeCheck MultiToken.s13_check_h MultiToken.head_check MultiToken.front_check
    MultiToken.select_check

end Fe.Sonatina.Stage3.Place.S13.Examples
