import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Place.ExamplesProbeCheck
import Fe.Sonatina.Stage3.Place.ExamplesMultiTokenCheck

/-!
# Slice 1 on a contract with a memory spill

`slice1_sound` for two contracts of corpus v18 at `-O0` whose runtime has a function with memory
spills and whose init section has none: `Probe` (`top265-O0/event_many_fields`; `encode__gc98e`,
two spilled values in a reserve of three words; the machine pipeline's step `coalesce_copies`) and
`MultiToken` (below; both steps).  The hypotheses are decided
by the kernel: `Check.checkSpills` (the byte checker with the spill plan's stores), `placeCheck`
(S14 of each section, and for the spilled one the link of its plan to the placement record:
`fpClosed`, `spillPlanOk`), and `validate`.  The bytes are the corpus `.bin`
files, so `refines_bin` and `deploy_code` are about those files.

Each contract's fixture and kernel checks live in lightweight sibling modules so they run without
importing `Deploy.lean`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

/-- Probe's bytes refine its handover object on every call and deployment, with a spill in the
    runtime. -/
theorem Probe.refines : RefinesOnH .P1 (Probe.s.code "runtime") Probe.h CalldataFits ∧
    RefinesDeployH .P1 (Probe.s.code "init") Probe.h (fun _ => True) CalldataFits :=
  slice1_sound Probe.validate Probe.check Probe.placeCheck

/-- `Probe.refines` of the bytes of the corpus `.bin` files. -/
theorem Probe.refines_bin : RefinesOnH .P1 Probe.runtimeBin Probe.h CalldataFits ∧
    RefinesDeployH .P1 Probe.initBin Probe.h (fun _ => True) CalldataFits := by
  rw [← Probe.code_runtime, ← Probe.code_init]; exact Probe.refines

/-- A deployment by Probe's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem Probe.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = Probe.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = Probe.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (Probe.h.Deploy args I (World.init σ A feed) .ub ∨
        Probe.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← Probe.code_init] at hI
  rw [← Probe.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code Probe.validate Probe.check Probe.placeCheck Probe.deployTail hI ho
    hperm hcf hx

/-! ## MultiToken

`MultiToken` (`top265-O0/erc721_erc1155_try_transfer`): its runtime has one spilled function
(`contract_recv_abi_MultiToken_783467222`, one spilled value, one reserve word), and the machine
pipeline has both steps, `coalesce_copies` and `edge_split`. -/

/-- MultiToken's bytes refine its handover object on every call and deployment, with a spill in the
    runtime. -/
theorem MultiToken.refines : RefinesOnH .P1 (MultiToken.s.code "runtime") MultiToken.h CalldataFits ∧
    RefinesDeployH .P1 (MultiToken.s.code "init") MultiToken.h (fun _ => True) CalldataFits :=
  slice1_sound MultiToken.validate MultiToken.check MultiToken.placeCheck

/-- `MultiToken.refines` of the bytes of the corpus `.bin` files. -/
theorem MultiToken.refines_bin : RefinesOnH .P1 MultiToken.runtimeBin MultiToken.h CalldataFits ∧
    RefinesDeployH .P1 MultiToken.initBin MultiToken.h (fun _ => True) CalldataFits := by
  rw [← MultiToken.code_runtime, ← MultiToken.code_init]; exact MultiToken.refines

/-- A deployment by MultiToken's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem MultiToken.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = MultiToken.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = MultiToken.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (MultiToken.h.Deploy args I (World.init σ A feed) .ub ∨
        MultiToken.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← MultiToken.code_init] at hI
  rw [← MultiToken.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code MultiToken.validate MultiToken.check MultiToken.placeCheck MultiToken.deployTail hI ho
    hperm hcf hx

end Fe.Sonatina.Stage3.Place.ExamplesSpill
