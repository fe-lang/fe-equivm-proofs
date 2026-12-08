import Fe.Sonatina.Stage3.Steps.S13ExamplesEarly
import Fe.Sonatina.Stage3.Steps.Slice3d

/-!
# FeConstant's and FeERC20's bytes to the IR before `expand_abi`

`slice3d_sound` for FeConstant and FeERC20 as corpus v18 builds them at `-O0`: the hypotheses of `slice3c_sound`
decided in `S13ExamplesBin.lean` and `S13ExamplesEarly.lean`, and the three passes before `evm_legalize_adce`
(`Early.Head.check`: `expand_abi` by `ExpandAbi.checkUpdate`, `prune_funcs` by `Prune.checkUpdate`, `evm_legalize`
by `EvmLeg.check` with the frame's `globalsOk`) decided here by the kernel.  The bytes the compiler wrote (the `.bin`
files) refine the object just before `expand_abi`, `X.head.before (X.early.before (X.mem.before (X.pre.before
X.before)))`; the deployment and globals links are instantiated at the same object.  WETH9 and Identity are not
here: `evm_legalize` refuses them (an overflow-reporting division, a narrow typed load).
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## FeConstant -/

/-- The three early passes before `evm_legalize_adce` of FeConstant, accepted by the kernel: `expand_abi`
(`ExpandAbi.checkUpdate`), `prune_funcs` (`Prune.checkUpdate`) and `evm_legalize` (`EvmLeg.check` of the object
before it and the object after it, and the frame's `globalsOk`). -/
theorem FeConstant.head_check :
    Early.Head.check FeConstant.head (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) = true := by
  decide +kernel

/-- FeConstant's bytes refine the IR just before `expand_abi`, on every call and deployment. -/
theorem FeConstant.refines_code_head :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "runtime") (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "init") (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3d_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h FeConstant.pre_check FeConstant.mem_check
    FeConstant.early_check FeConstant.head_check

/-- `FeConstant.refines_code_head` of the bytes of the corpus `.bin` files. -/
theorem FeConstant.refines_bin_head :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact FeConstant.refines_code_head

/-- A deployment by FeConstant's init bytes that succeeds deploys its runtime bytes, unless the init section of the object
just before `expand_abi` has a run that is `ub` or `exhausted` under the call's real feed (`slice3d_deploy_code`). -/
theorem FeConstant.deploy_code_bin_head {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))).Deploy args I (World.init σ A feed) .ub ∨
          (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3d_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.deployTail FeConstant.s13_check_h
    FeConstant.pre_check FeConstant.mem_check FeConstant.early_check FeConstant.head_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just before `expand_abi` at its symbol (`slice3d_globalsRead`). -/
theorem FeConstant.globalsRead_head :
    (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∧
      (FeConstant.head.before (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)))).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact slice3d_globalsRead (r := FeConstant.pre) (m := FeConstant.mem) (e := FeConstant.early) (d := FeConstant.head) _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h
    FeConstant.head_check

/-! ## FeERC20 -/

/-- The three early passes before `evm_legalize_adce` of FeERC20, accepted by the kernel: `expand_abi`
(`ExpandAbi.checkUpdate`), `prune_funcs` (`Prune.checkUpdate`) and `evm_legalize` (`EvmLeg.check` of the object
before it and the object after it, and the frame's `globalsOk`). -/
theorem FeERC20.head_check :
    Early.Head.check FeERC20.head (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) = true := by
  decide +kernel

/-- FeERC20's bytes refine the IR just before `expand_abi`, on every call and deployment. -/
theorem FeERC20.refines_code_head :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "runtime") (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "init") (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3d_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h FeERC20.pre_check FeERC20.mem_check
    FeERC20.early_check FeERC20.head_check

/-- `FeERC20.refines_code_head` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin_head :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact FeERC20.refines_code_head

/-- A deployment by FeERC20's init bytes that succeeds deploys its runtime bytes, unless the init section of the object
just before `expand_abi` has a run that is `ub` or `exhausted` under the call's real feed (`slice3d_deploy_code`). -/
theorem FeERC20.deploy_code_bin_head {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))).Deploy args I (World.init σ A feed) .ub ∨
          (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3d_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.deployTail FeERC20.s13_check_h
    FeERC20.pre_check FeERC20.mem_check FeERC20.early_check FeERC20.head_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just before `expand_abi` at its symbol (`slice3d_globalsRead`). -/
theorem FeERC20.globalsRead_head :
    (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))).runtime.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∧
      (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))).init.GlobalsRead _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact slice3d_globalsRead (r := FeERC20.pre) (m := FeERC20.mem) (e := FeERC20.early) (d := FeERC20.head) _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h
    FeERC20.head_check

end Fe.Sonatina.Stage3.Place.S13.Examples
