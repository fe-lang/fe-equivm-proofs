import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Code
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Validate
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.CheckSpills
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.PlaceCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.S13Check
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.PreCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.MemCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.EarlyCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.HeadCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.FrontCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.SelectCheck
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.DeployTail

/-!
# FeCodeScalar at `-O1`: the deployed contract behaves as the object its module denotes (`slice3f_deployed`)

FeCodeScalar keeps one `u256` immutable field, which its constructor appends to the runtime bytes.  With the ten
hypotheses of `slice3f_sound` and `Sidecar.deployTail` (`K = 32`) decided by the kernel in this directory: when a
deployment by the init bytes of corpus v21's `-O1` build succeeds with some code, either the constructor of the object its
module `ir` denotes has a run that is `ub` or `exhausted` under the call's real feed, or it has one that ends as the
bytes do, the code is the runtime bytes followed by 32 bytes, and every call of an account with that code is refined by
the same object's runtime section, whose code reads see those 32 bytes.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- FeCodeScalar deployed by its `.bin` bytes: `slice3f_deployed` for corpus v23's `-O1` build. -/
theorem FeCodeScalar.deployed_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = FeCodeScalar.initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, (Object.ofModule FeCodeScalar.ir.module FeCodeScalar.ir.initEntry FeCodeScalar.ir.runtimeEntry (FeCodeScalar.front.before (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))))).init.symbols (FeCodeScalar.front.before (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = FeCodeScalar.runtimeBin ++ tail ∧ tail.size = 32) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1 (Object.ofModule FeCodeScalar.ir.module FeCodeScalar.ir.initEntry FeCodeScalar.ir.runtimeEntry (FeCodeScalar.front.before (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))))).init.symbols (FeCodeScalar.front.before (FeCodeScalar.head.before (FeCodeScalar.early.before (FeCodeScalar.mem.before (FeCodeScalar.pre.before FeCodeScalar.before))))).runtime.symbols) σ₁ σ₁₀ g₁ A₁ I₁) := by
  rw [← FeCodeScalar.code_init] at hI
  rw [← FeCodeScalar.code_runtime]
  exact slice3f_deployed FeCodeScalar.validate FeCodeScalar.check FeCodeScalar.placeCheck FeCodeScalar.s13_check_h
    FeCodeScalar.pre_check FeCodeScalar.mem_check FeCodeScalar.early_check FeCodeScalar.head_check
    FeCodeScalar.front_check FeCodeScalar.select_check FeCodeScalar.deployTail hI ho hperm hcf hcs hx

end Fe.Sonatina.Stage3.Place.O1Examples
