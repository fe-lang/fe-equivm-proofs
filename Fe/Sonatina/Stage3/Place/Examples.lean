import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Place.ExamplesFeConstantCheck
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Validate
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Check
import Fe.Sonatina.Stage3.Place.ExamplesFeERC20Place

/-!
# Slice 1 on real contracts

`slice1_sound` for FeConstant and FeERC20 as the compiler of corpus v18 builds them at `-O0`
(`Tests/*.O0.sidecar.json`, the corpus sidecars): the three hypotheses are decided by the
kernel, so each contract's bytes refine its handover object with no hypothesis left.  The bytes
are the ones the compiler wrote: `Tests/*.O0.runtime.bin` and `Tests/*.O0.bin` are the corpus
`.bin` files, and `code_runtime`/`code_init` show the sidecar's sections hold them, so
`refines_bin` is about those files' bytes.  `deployTail` (`Deploy.lean`) ties the two halves:
`deploy_code`, a deployment by the init bytes that succeeds deploys the runtime bytes.

Each contract's fixture and kernel checks live in lightweight sibling modules so they run without
importing `Deploy.lean`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

/-! ## FeConstant -/

/-- FeConstant's bytes refine its handover object on every call and deployment. -/
theorem FeConstant.refines : RefinesOnH .P1 (FeConstant.s.code "runtime") FeConstant.h CalldataFits ∧
    RefinesDeployH .P1 (FeConstant.s.code "init") FeConstant.h (fun _ => True) CalldataFits :=
  slice1_sound FeConstant.validate FeConstant.check FeConstant.placeCheck

/-- `FeConstant.refines` of the bytes of the corpus `.bin` files. -/
theorem FeConstant.refines_bin : RefinesOnH .P1 FeConstant.runtimeBin FeConstant.h CalldataFits ∧
    RefinesDeployH .P1 FeConstant.initBin FeConstant.h (fun _ => True) CalldataFits := by
  rw [← FeConstant.code_runtime, ← FeConstant.code_init]; exact FeConstant.refines

/-- A deployment by FeConstant's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem FeConstant.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = FeConstant.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = FeConstant.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (FeConstant.h.Deploy args I (World.init σ A feed) .ub ∨
        FeConstant.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← FeConstant.code_init] at hI
  rw [← FeConstant.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code FeConstant.validate FeConstant.check FeConstant.placeCheck FeConstant.deployTail hI ho hperm hcf hx

/-! ## FeERC20 -/

/-- FeERC20's bytes refine its handover object on every call and deployment. -/
theorem FeERC20.refines : RefinesOnH .P1 (FeERC20.s.code "runtime") FeERC20.h CalldataFits ∧
    RefinesDeployH .P1 (FeERC20.s.code "init") FeERC20.h (fun _ => True) CalldataFits :=
  slice1_sound FeERC20.validate FeERC20.check FeERC20.placeCheck

/-- `FeERC20.refines` of the bytes of the corpus `.bin` files. -/
theorem FeERC20.refines_bin : RefinesOnH .P1 FeERC20.runtimeBin FeERC20.h CalldataFits ∧
    RefinesDeployH .P1 FeERC20.initBin FeERC20.h (fun _ => True) CalldataFits := by
  rw [← FeERC20.code_runtime, ← FeERC20.code_init]; exact FeERC20.refines

/-- A deployment by FeERC20's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem FeERC20.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = FeERC20.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = FeERC20.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (FeERC20.h.Deploy args I (World.init σ A feed) .ub ∨
        FeERC20.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← FeERC20.code_init] at hI
  rw [← FeERC20.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code FeERC20.validate FeERC20.check FeERC20.placeCheck FeERC20.deployTail hI ho hperm hcf hx

end Fe.Sonatina.Stage3.Place.Examples
