import Fe.Sonatina.Stage3.Steps.S13ExamplesEarlyWETH9
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.Stage3.Steps.Slice3g

/-!
# WETH9's bytes to the module `ir` (`s3/front1`)

`slice3f_sound` for WETH9 at `-O0`: `evm_legalize` accepts it (`EvmLeg.check`: the overflow-reporting division of
`round_up_words`), `obj_lower` is accepted by `ObjLower.checkUpdate` (62 functions), the module of its `ir` is read and each
section of the object just before `constref_specialize` is a selection from it.  The bytes the compiler wrote refine the
object the module denotes; the deployment and globals links are instantiated at the same object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-- The three passes `expand_abi`, `prune_funcs` and `evm_legalize` of WETH9, accepted by the kernel. -/
theorem WETH9.head_check :
    Early.Head.check WETH9.head (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true := by
  decide +kernel

/-! ## WETH9 -/

select_fixture WETH9.ir "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"
select_unoptimized WETH9.irU "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json" like WETH9.ir

/-- `ir` and `ir_unoptimized` of WETH9 are the same text (`S13.irIsUnoptimized` holds: `select_unoptimized` checks it), so the module read from
either is the same (`Select.moduleOfUnoptimized_eq`). -/
theorem WETH9.irU_eq : WETH9.irU = WETH9.ir := rfl

/-- The eight passes `constref_specialize` to `obj_lower` of WETH9, accepted by the kernel: the first seven empty,
`obj_lower` by `ObjLower.checkUpdate` on the functions it lists. -/
theorem WETH9.front_check :
    Early.Front.check WETH9.front (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before)))) = true := by
  decide +kernel

/-- Each section of the object just before `constref_specialize` is a selection from the module `ir` of WETH9 for the
entries of its object declaration, accepted by the kernel. -/
theorem WETH9.select_check :
    Select.check WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))) = true := by
  decide +kernel

/-- WETH9's bytes refine the object its module `ir` denotes, on every call and deployment. -/
theorem WETH9.refines_code_ir :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "runtime") (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "init") (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3f_sound _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h WETH9.pre_check
    WETH9.mem_check WETH9.early_check WETH9.head_check WETH9.front_check WETH9.select_check

/-- `WETH9.refines_code_ir` of the bytes of the corpus `.bin` files. -/
theorem WETH9.refines_bin_ir :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact WETH9.refines_code_ir

/-- WETH9's bytes refine the object its module `ir_unoptimized` denotes (`slice3g_sound`), with the module optimizer's record
in which nothing changed: `ir` and `ir_unoptimized` are the same text at `-O0` (`WETH9.irU_eq`, `ModOpt.check_of_eq`). -/
theorem WETH9.refines_bin_ir_unoptimized :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin (Object.ofModule WETH9.irU.module WETH9.irU.initEntry WETH9.irU.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin (Object.ofModule WETH9.irU.module WETH9.irU.initEntry WETH9.irU.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact slice3g_sound _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h WETH9.pre_check
    WETH9.mem_check WETH9.early_check WETH9.head_check WETH9.front_check WETH9.select_check
    (ModOpt.check_of_eq (mo := []) WETH9.irU_eq rfl _ _)

/-- A deployment by WETH9's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its
module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem WETH9.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.deployTail WETH9.s13_check_h
    WETH9.pre_check WETH9.mem_check WETH9.early_check WETH9.head_check WETH9.front_check
    WETH9.select_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object the module denotes at its symbol (`slice3f_globalsRead`). -/
theorem WETH9.globalsRead_ir :
    (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∧
      (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact slice3f_globalsRead (r := WETH9.pre) (m := WETH9.mem) (e := WETH9.early) (d := WETH9.head)
    (f := WETH9.front) _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h WETH9.head_check WETH9.front_check
    WETH9.select_check

end Fe.Sonatina.Stage3.Place.S13.Examples
