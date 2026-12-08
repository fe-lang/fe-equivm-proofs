import Fe.Sonatina.Stage3.Place.Examples
import Fe.Sonatina.Stage3.Steps.S13Examples
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.Slice3g

/-!
# StorageOther's bytes to the module `ir` (`s3/select`)

`slice3f_sound` for `StorageOther` (`top265-O0/storage_layout_agreement/Other`), the one `-O0` sidecar of corpus v18
whose every pass is empty: the bytes the compiler wrote (the `.bin` files beside the sidecar) refine the object its
module `ir` denotes, `Object.ofModule` of the module read from `ir` (`select_fixture`, `Select.moduleOf`), its two
entries and the sidecar's symbol tables.  Every hypothesis is decided by the kernel: the three of Slice 1
(`validate`, `check`, `placeCheck`), the split, the four early passes and the memory legalization (empty), the five
early passes after `evm_legalize`, the three of `expand_abi` to `evm_legalize`, the eight of `constref_specialize` to
`obj_lower`, and the selection from the module.  The deployment and globals links are instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

slice1_fixture StorageOther "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.sidecar.json"
hex_bytes StorageOther.runtimeBin "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.runtime.bin"
hex_bytes StorageOther.initBin "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.bin"

theorem StorageOther.code_runtime : StorageOther.s.code "runtime" = StorageOther.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem StorageOther.code_init : StorageOther.s.code "init" = StorageOther.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem StorageOther.validate_runtime : Steps.validate (StorageOther.s.symbolsOf "runtime")
    (StorageOther.s.stepsOf "runtime") (StorageOther.s.machineOf "runtime") = true := by
  decide +kernel

theorem StorageOther.validate_init : Steps.validate (StorageOther.s.symbolsOf "init")
    (StorageOther.s.stepsOf "init") (StorageOther.s.machineOf "init") = true := by
  decide +kernel

theorem StorageOther.validate : StorageOther.s.validate = true := by
  rw [Sidecar.validate, StorageOther.validate_runtime, StorageOther.validate_init, Bool.and_self]

theorem StorageOther.check : Check.checkSpills StorageOther.s = true := by decide +kernel

theorem StorageOther.place_runtime :
    placeSec StorageOther.s.asLowered StorageOther.h.runtime "runtime" StorageOther.rr = true := by
  decide +kernel

theorem StorageOther.place_init :
    placeSec StorageOther.s.asLowered StorageOther.h.init "init" StorageOther.ri = true := by
  decide +kernel

theorem StorageOther.placeCheck :
    StorageOther.s.placeCheck StorageOther.h StorageOther.rr StorageOther.ri = true := by
  exact Sidecar.placeCheck_intro StorageOther.place_runtime StorageOther.place_init (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem StorageOther.deployTail : StorageOther.s.deployTail StorageOther.h = some 0 := by decide +kernel

end Fe.Sonatina.Stage3.Place.Examples

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

select_fixture StorageOther.ir "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.sidecar.json"
select_unoptimized StorageOther.irU "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.sidecar.json" like StorageOther.ir

/-- `ir` and `ir_unoptimized` of StorageOther are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem StorageOther.irU_eq : StorageOther.irU = StorageOther.ir := rfl

/-- The split, from the object before it to the Slice-1 fixture's. -/
theorem StorageOther.s13_check_h :
    check StorageOther.before _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.h = true := by
  decide +kernel

/-- The five early passes after `evm_legalize`, accepted by the kernel. -/
theorem StorageOther.early_check :
    Early.check StorageOther.early (StorageOther.mem.before (StorageOther.pre.before StorageOther.before)) = true := by
  decide +kernel

/-- `expand_abi`, `prune_funcs` and `evm_legalize`, accepted by the kernel. -/
theorem StorageOther.head_check :
    Early.Head.check StorageOther.head (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))) = true := by
  decide +kernel

/-- The eight passes `constref_specialize` to `obj_lower` (every step empty), accepted by the kernel. -/
theorem StorageOther.front_check :
    Early.Front.check StorageOther.front (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` for the entries of its
object declaration, accepted by the kernel. -/
theorem StorageOther.select_check :
    Select.check StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))) = true := by
  decide +kernel

/-- StorageOther's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem StorageOther.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.s.code "runtime") (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.s.code "init") (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.validate _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.check _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.placeCheck StorageOther.s13_check_h StorageOther.pre_check
    StorageOther.mem_check StorageOther.early_check StorageOther.head_check StorageOther.front_check StorageOther.select_check

/-- `StorageOther.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem StorageOther.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.runtimeBin (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.initBin (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_init]
  exact StorageOther.refines_code_ir

/-- StorageOther's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`StorageOther.irU_eq`, `ModOpt.check_of_eq`). -/
theorem StorageOther.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.runtimeBin (Object.ofModule StorageOther.irU.module StorageOther.irU.initEntry StorageOther.irU.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.initBin (Object.ofModule StorageOther.irU.module StorageOther.irU.initEntry StorageOther.irU.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.validate _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.check _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.placeCheck StorageOther.s13_check_h StorageOther.pre_check
    StorageOther.mem_check StorageOther.early_check StorageOther.head_check StorageOther.front_check StorageOther.select_check
    (ModOpt.check_of_eq (mo := []) StorageOther.irU_eq rfl _ _)

/-- A deployment by StorageOther's init bytes that succeeds deploys its runtime bytes, unless the init section of the object
its module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem StorageOther.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.validate _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.check _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.deployTail StorageOther.s13_check_h
    StorageOther.pre_check StorageOther.mem_check StorageOther.early_check StorageOther.head_check StorageOther.front_check
    StorageOther.select_check hI ho hperm hcf hcs hx

/-- The bytes embed the sections' globals (`placeCheck` has `embedsGlobals`), so the code reads each global of the object
the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem StorageOther.globalsRead_ir :
    (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.runtimeBin ∧
      (Object.ofModule StorageOther.ir.module StorageOther.ir.initEntry StorageOther.ir.runtimeEntry (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).init.symbols (StorageOther.front.before (StorageOther.head.before (StorageOther.early.before (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.code_init]
  exact slice3f_globalsRead (r := StorageOther.pre) (m := StorageOther.mem) (e := StorageOther.early) (d := StorageOther.head)
    (f := StorageOther.front) _root_.Fe.Sonatina.Stage3.Place.Examples.StorageOther.placeCheck StorageOther.s13_check_h
    StorageOther.head_check StorageOther.front_check StorageOther.select_check

end Fe.Sonatina.Stage3.Place.S13.Examples
