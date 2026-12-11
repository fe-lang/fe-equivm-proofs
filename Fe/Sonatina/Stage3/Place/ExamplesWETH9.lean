import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Validate
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Check
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Place

/-!
# Slice 1 on WETH9

`Examples.lean` for a third contract of another shape: WETH9 as corpus v18 builds it at `-O0`
(`Tests/WETH9.O0.sidecar.json`, the corpus sidecar; the `.bin` files are the corpus ones), whose
runtime has 226 functions (FeERC20's 125) and whose constructor stores through `evm_sstore`.

The fixture and kernel checks live in `ExamplesWETH9Fixture`, `ExamplesWETH9Validate`,
`ExamplesWETH9Check`, and `ExamplesWETH9Place` so each check runs in a lightweight module.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

/-! ## WETH9 -/

/-- WETH9's bytes refine its handover object on every call and deployment. -/
theorem WETH9.refines : RefinesOnH .P1 (WETH9.s.code "runtime") WETH9.h CalldataFits ∧
    RefinesDeployH .P1 (WETH9.s.code "init") WETH9.h (fun _ => True) CalldataFits :=
  slice1_sound WETH9.validate WETH9.check WETH9.placeCheck

/-- `WETH9.refines` of the bytes of the corpus `.bin` files. -/
theorem WETH9.refines_bin : RefinesOnH .P1 WETH9.runtimeBin WETH9.h CalldataFits ∧
    RefinesDeployH .P1 WETH9.initBin WETH9.h (fun _ => True) CalldataFits := by
  rw [← WETH9.code_runtime, ← WETH9.code_init]; exact WETH9.refines

/-- A deployment by WETH9's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem WETH9.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = WETH9.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = WETH9.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (WETH9.h.Deploy args I (World.init σ A feed) .ub ∨
        WETH9.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← WETH9.code_init] at hI
  rw [← WETH9.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code WETH9.validate WETH9.check WETH9.placeCheck WETH9.deployTail hI ho hperm hcf hx

end Fe.Sonatina.Stage3.Place.Examples
