import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Code
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Validate
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.CheckSpills
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.PlaceCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.MemCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.EarlyCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.HeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.FrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.DeployCheck

/-!
# WETH9 at `-O1`: a deployment deploys the runtime bytes (`slice3f_deploy_code`)

With `Sidecar.deployTail` decided by the kernel (`DeployCheck.lean`) and the ten hypotheses of `slice3f_sound`.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- A deployment by WETH9's init bytes that succeeds deploys its runtime bytes, unless the init section of the object its
module denotes has a run that is `ub` or `exhausted` under the call's real feed (`slice3f_deploy_code`). -/
theorem WETH9.deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = WETH9.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = WETH9.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule WETH9.ir.module WETH9.ir.initEntry WETH9.ir.runtimeEntry (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).init.symbols (WETH9.front.before (WETH9.head.before (WETH9.early.before (WETH9.mem.before (WETH9.pre.before WETH9.before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← WETH9.code_init] at hI
  rw [← WETH9.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code WETH9.validate WETH9.check WETH9.placeCheck WETH9.deployTail WETH9.s13_check_h WETH9.pre_check WETH9.mem_check WETH9.early_check WETH9.head_check WETH9.front_check WETH9.select_check hI ho hperm hcf hcs hx

end Fe.Sonatina.Stage3.Place.O1Examples
