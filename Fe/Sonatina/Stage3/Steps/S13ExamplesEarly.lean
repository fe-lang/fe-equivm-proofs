import Fe.Sonatina.Stage3.Steps.S13ExamplesBin
import Fe.Sonatina.Stage3.Steps.Slice3c

/-!
# FeConstant's and FeERC20's bytes to the IR after EVM legalization

`slice3c_sound` for FeConstant and FeERC20 as corpus v18 builds them at `-O0`, with the hypotheses of `slice3b_sound`
decided in `S13ExamplesBin.lean` and the five early passes after `evm_legalize`
decided here by the kernel (`Early.check`: `evm_legalize_adce`, `evm_legalize_cfg_cleanup` on every function
of each section, `post_evm_legalize_cfg_cleanup`, `aggregate_cleanup`, `post_validate_prune`).  The bytes the
compiler wrote (the `.bin` files) refine the object just after `evm_legalize`, `X.early.before
(X.mem.before (X.pre.before X.before))`; the deployment and globals links are instantiated at the same
object.

Kernel cost (R, measured): FeConstant's five checks take about 4 s (`checkMerge` on its 54 functions 1 s, the dead code
check 3 s), FeERC20's about 20 s (5 s and 15 s); the other three passes cost nothing measurable.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## FeConstant -/

/-- The five early passes after `evm_legalize` of FeConstant, accepted by the kernel: `evm_legalize_adce`,
`evm_legalize_cfg_cleanup` (every function of the section), `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup` and `post_validate_prune`. -/
theorem FeConstant.early_check :
    Early.check FeConstant.early (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) = true := by
  decide +kernel

/-- FeConstant's bytes refine the IR just after `evm_legalize`, on every call and deployment. -/
theorem FeConstant.refines_code_early :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "runtime")
        (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.s.code "init")
        (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3c_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h FeConstant.pre_check FeConstant.mem_check FeConstant.early_check

/-- `FeConstant.refines_code_early` of the bytes of the corpus `.bin` files. -/
theorem FeConstant.refines_bin_early :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin
        (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin
        (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact FeConstant.refines_code_early

/-- A deployment by FeConstant's init bytes that succeeds deploys its runtime bytes, unless the init section of
the object just after `evm_legalize` has a run that is `ub` or `exhausted` under the call's real feed
(`slice3c_deploy_code`). -/
theorem FeConstant.deploy_code_bin_early {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))).Deploy args I
            (World.init σ A feed) .ub ∨
          (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3c_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.deployTail FeConstant.s13_check_h
    FeConstant.pre_check FeConstant.mem_check FeConstant.early_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just after `evm_legalize` at its symbol
(`slice3c_globalsRead`). -/
theorem FeConstant.globalsRead_early :
    (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.runtimeBin ∧
      (FeConstant.early.before (FeConstant.mem.before (FeConstant.pre.before FeConstant.before))).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.code_init]
  exact slice3c_globalsRead (r := FeConstant.pre) (m := FeConstant.mem) (e := FeConstant.early) _root_.Fe.Sonatina.Stage3.Place.Examples.FeConstant.placeCheck FeConstant.s13_check_h

/-! ## FeERC20 -/

/-- The five early passes after `evm_legalize` of FeERC20, accepted by the kernel: `evm_legalize_adce`,
`evm_legalize_cfg_cleanup` (every function of the section), `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup` and `post_validate_prune`. -/
theorem FeERC20.early_check :
    Early.check FeERC20.early (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) = true := by
  decide +kernel

/-- FeERC20's bytes refine the IR just after `evm_legalize`, on every call and deployment. -/
theorem FeERC20.refines_code_early :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "runtime")
        (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.s.code "init")
        (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3c_sound _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h FeERC20.pre_check FeERC20.mem_check FeERC20.early_check

/-- `FeERC20.refines_code_early` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin_early :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin
        (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin
        (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact FeERC20.refines_code_early

/-- A deployment by FeERC20's init bytes that succeeds deploys its runtime bytes, unless the init section of
the object just after `evm_legalize` has a run that is `ub` or `exhausted` under the call's real feed
(`slice3c_deploy_code`). -/
theorem FeERC20.deploy_code_bin_early {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))).Deploy args I
            (World.init σ A feed) .ub ∨
          (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3c_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.check _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.deployTail FeERC20.s13_check_h
    FeERC20.pre_check FeERC20.mem_check FeERC20.early_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just after `evm_legalize` at its symbol
(`slice3c_globalsRead`). -/
theorem FeERC20.globalsRead_early :
    (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.runtimeBin ∧
      (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.code_init]
  exact slice3c_globalsRead (r := FeERC20.pre) (m := FeERC20.mem) (e := FeERC20.early) _root_.Fe.Sonatina.Stage3.Place.Examples.FeERC20.placeCheck FeERC20.s13_check_h

end Fe.Sonatina.Stage3.Place.S13.Examples
