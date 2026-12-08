import Fe.Sonatina.Stage3.Steps.S13ExamplesBinIdentity
import Fe.Sonatina.Stage3.Steps.Slice3c

/-!
# Identity's bytes to the IR after EVM legalization

`slice3c_sound` for the `Identity` precompile (its entry function collapses a branch: `AdceNorm` accepts it) as corpus v18 builds it at `-O0`, with the hypotheses of `slice3b_sound`
decided in `S13ExamplesBinIdentity.lean` and the five early passes after `evm_legalize`
decided here by the kernel (`Early.check`: `evm_legalize_adce`, `evm_legalize_cfg_cleanup` on every function
of each section, `post_evm_legalize_cfg_cleanup`, `aggregate_cleanup`, `post_validate_prune`).  The bytes the
compiler wrote (the `.bin` files) refine the object just after `evm_legalize`, `X.early.before
(X.mem.before (X.pre.before X.before))`; the deployment and globals links are instantiated at the same
object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## Identity -/

/-- The five early passes after `evm_legalize` of Identity, accepted by the kernel: `evm_legalize_adce`,
`evm_legalize_cfg_cleanup` (every function of the section), `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup` and `post_validate_prune`. -/
theorem Identity.early_check :
    Early.check Identity.early (Identity.mem.before (Identity.pre.before Identity.before)) = true := by
  decide +kernel

/-- Identity's bytes refine the IR just after `evm_legalize`, on every call and deployment. -/
theorem Identity.refines_code_early :
    RefinesOnH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.Identity.s.code "runtime")
        (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))) CalldataFits ∧
      RefinesDeployH .P1 (_root_.Fe.Sonatina.Stage3.Place.Examples.Identity.s.code "init")
        (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) :=
  slice3c_sound _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.validate _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.check
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.placeCheck Identity.s13_check_h Identity.pre_check Identity.mem_check Identity.early_check

/-- `Identity.refines_code_early` of the bytes of the corpus `.bin` files. -/
theorem Identity.refines_bin_early :
    RefinesOnH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin
        (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))) CalldataFits ∧
      RefinesDeployH .P1 _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin
        (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init]
  exact Identity.refines_code_early

/-- A deployment by Identity's init bytes that succeeds deploys its runtime bytes, unless the init section of
the object just after `evm_legalize` has a run that is `ub` or `exhausted` under the call's real feed
(`slice3c_deploy_code`). -/
theorem Identity.deploy_code_bin_early {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧
        ((Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))).Deploy args I
            (World.init σ A feed) .ub ∨
          (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))).Deploy args I
            (World.init σ A feed) .exhausted) := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init] at hI
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3c_deploy_code _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.validate
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.check _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.placeCheck
    _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.deployTail Identity.s13_check_h
    Identity.pre_check Identity.mem_check Identity.early_check hI ho hperm hcf hcs hx

/-- The code reads each global of the object just after `evm_legalize` at its symbol
(`slice3c_globalsRead`). -/
theorem Identity.globalsRead_early :
    (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))).runtime.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.runtimeBin ∧
      (Identity.early.before (Identity.mem.before (Identity.pre.before Identity.before))).init.GlobalsRead
        _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.initBin := by
  rw [← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_runtime, ← _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.code_init]
  exact slice3c_globalsRead (r := Identity.pre) (m := Identity.mem) (e := Identity.early) _root_.Fe.Sonatina.Stage3.Place.Examples.Identity.placeCheck Identity.s13_check_h

end Fe.Sonatina.Stage3.Place.S13.Examples
