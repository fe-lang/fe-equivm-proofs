import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Code
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Validate
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.CheckSpills
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.PlaceCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.MemCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.EarlyCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.HeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.FrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.DeployCheck

/-!
# FeERC20 at `-O1`: a deployment deploys the runtime bytes (`slice3f_deploy_code`)

With `Sidecar.deployTail` decided by the kernel (`DeployCheck.lean`) and the ten hypotheses of `slice3f_sound`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- A deployment by FeERC20's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its
module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem FeERC20.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = FeERC20.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = FeERC20.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule FeERC20.ir.module FeERC20.ir.initEntry FeERC20.ir.runtimeEntry (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).init.symbols (FeERC20.front.before (FeERC20.head.before (FeERC20.early.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← FeERC20.code_init] at hI
  rw [← FeERC20.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code FeERC20.validate FeERC20.check FeERC20.placeCheck FeERC20.deployTail FeERC20.s13_check_h FeERC20.pre_check FeERC20.mem_check FeERC20.early_check FeERC20.head_check FeERC20.front_check FeERC20.select_check hI ho hperm hcf hcs hx

end Fe.Sonatina.Stage3.Place.O1Examples
