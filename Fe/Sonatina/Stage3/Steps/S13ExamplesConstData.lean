import Fe.Sonatina.Stage3.Place.ExamplesConstData
import Fe.Sonatina.Stage3.Steps.S13Examples
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.Slice3g

/-!
# FieldProj's bytes to the module `ir` (`s3/constdata`)

`slice3f_sound` for FieldProj (`top265-O0/contract_field_projection_types`), the smallest contract of corpus v20 at `-O0` whose
`const_data` step lists a function and passes every check of the frame: the pass replaces the constant references of `1` function
(`Early.Front.checkConstData`: `ConstData.check` of the object before it against the one after, and the declarations agreeing),
`obj_lower` lowers 9 (`ObjLower.checkUpdate`), and the other six steps are empty.  The bytes the compiler wrote (the `.bin`
files) refine the object the module of its own `ir` denotes; every hypothesis is decided by the kernel, and the deployment and
globals links are instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture FieldProj "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
select_fixture FieldProj.ir "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
select_unoptimized FieldProj.irU "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json" like FieldProj.ir

/-- `ir` and `ir_unoptimized` of FieldProj are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FieldProj.irU_eq : FieldProj.irU = FieldProj.ir := rfl

/-- The four early passes of FieldProj are accepted (every one empty). -/
theorem FieldProj.pre_check : Pre.check FieldProj.pre FieldProj.before = true := by
  decide +kernel

/-- The split, from the object before it to the Slice-1 fixture's (the same sidecar file as the S13 fixture's). -/
theorem FieldProj.s13_check_h : check FieldProj.before _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.h = true := by
  decide +kernel

/-- The memory legalization of FieldProj, accepted by the kernel. -/
theorem FieldProj.mem_check : Mem.check FieldProj.mem (FieldProj.pre.before FieldProj.before) = true := by
  decide +kernel

/-- The five early passes after `evm_legalize` of FieldProj, accepted by the kernel. -/
theorem FieldProj.early_check :
    Early.check FieldProj.early (FieldProj.mem.before (FieldProj.pre.before FieldProj.before)) = true := by
  decide +kernel

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of FieldProj, accepted by the kernel. -/
theorem FieldProj.head_check :
    Early.Head.check FieldProj.head (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))) = true := by
  decide +kernel

/-- The eight passes `constref_specialize` to `obj_lower` of FieldProj, accepted by the kernel: `const_data` by `ConstData.check`
on its function, `obj_lower` by `ObjLower.checkUpdate` on its 9, the other six empty. -/
theorem FieldProj.front_check :
    Early.Front.check FieldProj.front (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FieldProj for the entries of
its object declaration, accepted by the kernel. -/
theorem FieldProj.select_check :
    Select.check FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))) = true := by
  decide +kernel

/-- FieldProj's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem FieldProj.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.s.code "runtime") (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.s.code "init") (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.check _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.placeCheck FieldProj.s13_check_h FieldProj.pre_check
    FieldProj.mem_check FieldProj.early_check FieldProj.head_check FieldProj.front_check FieldProj.select_check

/-- `FieldProj.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem FieldProj.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.runtimeBin (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.initBin (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_init]
  exact FieldProj.refines_code_ir

/-- FieldProj's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`FieldProj.irU_eq`, `ModOpt.check_of_eq`). -/
theorem FieldProj.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.runtimeBin (Object.ofModule FieldProj.irU.module FieldProj.irU.initEntry FieldProj.irU.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.initBin (Object.ofModule FieldProj.irU.module FieldProj.irU.initEntry FieldProj.irU.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.check _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.placeCheck FieldProj.s13_check_h FieldProj.pre_check
    FieldProj.mem_check FieldProj.early_check FieldProj.head_check FieldProj.front_check FieldProj.select_check
    (ModOpt.check_of_eq (mo := []) FieldProj.irU_eq rfl _ _)

/-- A deployment by FieldProj's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its module
denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem FieldProj.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.validate _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.check _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.placeCheck _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.deployTail FieldProj.s13_check_h
    FieldProj.pre_check FieldProj.mem_check FieldProj.early_check FieldProj.head_check FieldProj.front_check
    FieldProj.select_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`: `placeCheck` includes
`embedsGlobals`). -/
theorem FieldProj.globalsRead_ir :
    (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.runtimeBin ∧
      (Object.ofModule FieldProj.ir.module FieldProj.ir.initEntry FieldProj.ir.runtimeEntry (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).init.symbols (FieldProj.front.before (FieldProj.head.before (FieldProj.early.before (FieldProj.mem.before (FieldProj.pre.before FieldProj.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.code_init]
  exact slice3f_globalsRead (r := FieldProj.pre) (m := FieldProj.mem) (e := FieldProj.early) (d := FieldProj.head)
    (f := FieldProj.front) _root_.Fe.Sonatina.Stage3.Place.ExamplesConstData.FieldProj.placeCheck FieldProj.s13_check_h FieldProj.head_check FieldProj.front_check
    FieldProj.select_check

end Fe.Sonatina.Stage3.Place.S13.Examples
