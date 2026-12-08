import Fe.Sonatina.Stage3.Steps.S13ExamplesHead
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.Slice3g

/-!
# FeConstant's and FeERC20's bytes to the module `ir` (`s3/front1`)

`slice3f_sound` for FeConstant and FeERC20 as corpus v18 builds them at `-O0`, now that `obj_lower` is checked by
`ObjLower.checkUpdate` in the frame: the bytes the compiler wrote (the `.bin` files) refine the object the module of their
own `ir` denotes, `Object.ofModule` of the module `select_fixture` reads, its two entries and the sidecar's symbol tables.
Every hypothesis is decided by the kernel: those of `slice3d_sound` (`S13ExamplesHead.lean`), the eight passes
`constref_specialize` to `obj_lower` (`Early.Front.check`: the first seven are empty, `obj_lower` is the object lowering
of the functions it lists, `ObjLower.checkUpdate`), and the selection from the module (`Select.check`).  The deployment and
globals links are instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## FeConstant -/

select_fixture FeConstant.ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json"
select_unoptimized FeConstant.irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json" like FeConstant.ir

/-- `ir` and `ir_unoptimized` of FeConstant are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FeConstant.irU_eq : FeConstant.irU = FeConstant.ir := rfl

/-- The eight passes `constref_specialize` to `obj_lower` of FeConstant, accepted by the kernel: the first seven empty,
`obj_lower` by `ObjLower.checkUpdate` on the functions it lists. -/
theorem FeConstant.front_check :
    Early.Front.check FeConstant.front (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FeConstant for the
entries of its object declaration, accepted by the kernel. -/
theorem FeConstant.select_check :
    Select.check FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))) = true := by
  decide +kernel

/-- FeConstant's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem FeConstant.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "runtime") (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "init") (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h FeConstant.pre_check
    FeConstant.mem_check FeConstant.early_check FeConstant.head_check FeConstant.front_check FeConstant.select_check

/-- `FeConstant.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem FeConstant.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact FeConstant.refines_code_ir

/-- FeConstant's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`FeConstant.irU_eq`, `ModOpt.check_of_eq`). -/
theorem FeConstant.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin (Object.ofModule FeConstant.irU.module FeConstant.irU.initEntry FeConstant.irU.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin (Object.ofModule FeConstant.irU.module FeConstant.irU.initEntry FeConstant.irU.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h FeConstant.pre_check
    FeConstant.mem_check FeConstant.early_check FeConstant.head_check FeConstant.front_check FeConstant.select_check
    (ModOpt.check_of_eq (mo := []) FeConstant.irU_eq rfl _ _)

/-- A deployment by FeConstant's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its
module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem FeConstant.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.deployTail FeConstant.s13_check_h
    FeConstant.pre_check FeConstant.mem_check FeConstant.early_check FeConstant.head_check FeConstant.front_check
    FeConstant.select_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem FeConstant.globalsRead_ir :
    (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∧
      (Object.ofModule FeConstant.ir.module FeConstant.ir.initEntry FeConstant.ir.runtimeEntry (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).init.symbols (FeConstant.front.before (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact slice3f_globalsRead (r := FeConstant.pre) (m := FeConstant.mem) (e := FeConstant.early) (d := FeConstant.head)
    (f := FeConstant.front) _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h FeConstant.head_check FeConstant.front_check
    FeConstant.select_check

/-! ## FeERC20 -/

select_fixture FeERC20.ir "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"
select_unoptimized FeERC20.irU "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json" like FeERC20.ir

/-- `ir` and `ir_unoptimized` of FeERC20 are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem FeERC20.irU_eq : FeERC20.irU = FeERC20.ir := rfl

/-- The eight passes `constref_specialize` to `obj_lower` of FeERC20, accepted by the kernel: the first seven empty,
`obj_lower` by `ObjLower.checkUpdate` on the functions it lists. -/
theorem FeERC20.front_check :
    Early.Front.check FeERC20.front (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of FeERC20 for the
entries of its object declaration, accepted by the kernel. -/
theorem FeERC20.select_check :
    Select.check FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))) = true := by
  decide +kernel

/-- FeERC20's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem FeERC20.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "runtime") (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "init") (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h FeERC20.pre_check
    FeERC20.mem_check FeERC20.early_check FeERC20.head_check FeERC20.front_check FeERC20.select_check

/-- `FeERC20.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact FeERC20.refines_code_ir

/-- FeERC20's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`FeERC20.irU_eq`, `ModOpt.check_of_eq`). -/
theorem FeERC20.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin (Object.ofModule FeERC20.irU.module FeERC20.irU.initEntry FeERC20.irU.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin (Object.ofModule FeERC20.irU.module FeERC20.irU.initEntry FeERC20.irU.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h FeERC20.pre_check
    FeERC20.mem_check FeERC20.early_check FeERC20.head_check FeERC20.front_check FeERC20.select_check
    (ModOpt.check_of_eq (mo := []) FeERC20.irU_eq rfl _ _)

/-- A deployment by FeERC20's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its
module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem FeERC20.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.deployTail FeERC20.s13_check_h
    FeERC20.pre_check FeERC20.mem_check FeERC20.early_check FeERC20.head_check FeERC20.front_check
    FeERC20.select_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem FeERC20.globalsRead_ir :
    (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∧
      (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact slice3f_globalsRead (r := FeERC20.pre) (m := FeERC20.mem) (e := FeERC20.early) (d := FeERC20.head)
    (f := FeERC20.front) _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h FeERC20.head_check FeERC20.front_check
    FeERC20.select_check

end Fe.Sonatina.Stage3.Place.S13.Examples
