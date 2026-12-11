import Fe.Sonatina.Stage3.Steps.S13ExamplesBinWETH9
import Fe.Sonatina.Stage3.Steps.S13ExamplesEarlyWETH9Check
import Fe.Sonatina.Stage3.Steps.Slice3c

/-!
# WETH9's bytes to the IR after EVM legalization

`slice3c_sound` for WETH9 as corpus v18 builds it at `-O0`, with the hypotheses of `slice3b_sound`
decided in `S13ExamplesBinWETH9.lean` and the five early passes after `evm_legalize`
decided here by the kernel (`Early.check`: `evm_legalize_adce`, `evm_legalize_cfg_cleanup` on every function
of each section, `post_evm_legalize_cfg_cleanup`, `aggregate_cleanup`, `post_validate_prune`).  The bytes the
compiler wrote (the `.bin` files) refine the object just after `evm_legalize`, `X.early.before
(X.mem.before (X.pre.before X.before))`; the deployment and globals links are instantiated at the same
object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## WETH9 -/

/-- The five early passes after `evm_legalize` of WETH9, accepted by the kernel: `evm_legalize_adce`,
`evm_legalize_cfg_cleanup` (every function of the section), `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup` and `post_validate_prune`. -/
theorem WETH9.early_check :
    Early.check WETH9.early (WETH9.mem.before (WETH9.pre.before WETH9.before)) = true :=
  Early.check_of_checkCore WETH9.early_core WETH9.early_agg_len WETH9.early_agg_empty

/-- WETH9's bytes refine the IR just after `evm_legalize`, on every call and deployment. -/
theorem WETH9.refines_code_early :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "runtime")
        (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.s.code "init")
        (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3c_sound _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h WETH9.pre_check WETH9.mem_check WETH9.early_check

/-- `WETH9.refines_code_early` of the bytes of the corpus `.bin` files. -/
theorem WETH9.refines_bin_early :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin
        (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin
        (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact WETH9.refines_code_early

/-- A deployment by WETH9's init bytes that succeeds deploys its runtime bytes, unless the init section of
the object just after `evm_legalize` has a run that is `ub` or `exhausted` under the call's real feed
(`slice3c_deploy_code`). -/
theorem WETH9.deploy_code_bin_early {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))).Deploy args I
            (World.init σ A feed) .ub ∨
          (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3c_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.check _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.deployTail WETH9.s13_check_h
    WETH9.pre_check WETH9.mem_check WETH9.early_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just after `evm_legalize` at its symbol
(`slice3c_globalsRead`). -/
theorem WETH9.globalsRead_early :
    (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.runtimeBin ∧
      (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.code_init]
  exact slice3c_globalsRead (r := WETH9.pre) (m := WETH9.mem) (e := WETH9.early) _root_.Fe.Sonatina.Stage3.Place.Examples.WETH9.placeCheck WETH9.s13_check_h

end Fe.Sonatina.Stage3.Place.S13.Examples
