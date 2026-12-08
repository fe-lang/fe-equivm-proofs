import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Deploy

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

This is a separate file from `Examples.lean`, whose kernel checks rebuild on any change of
`Inv.lean`; here they rebuild on any change of the spill route.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesSpill

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

set_option maxRecDepth 1000000

slice1_fixture Probe "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"
hex_bytes Probe.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.runtime.bin"
hex_bytes Probe.initBin "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.bin"

theorem Probe.code_runtime : Probe.s.code "runtime" = Probe.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem Probe.code_init : Probe.s.code "init" = Probe.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

/-- The runtime section has memory spills and a plan that names words; the init section has none. -/
theorem Probe.spilled_runtime : Probe.s.secNoSpills "runtime" = false ∧
    (Probe.s.spillPlan "runtime").isEmpty = false := by
  decide +kernel

theorem Probe.unspilled_init : Probe.s.secNoSpills "init" = true := by decide +kernel

theorem Probe.validate_runtime : Steps.validate (Probe.s.symbolsOf "runtime")
    (Probe.s.stepsOf "runtime") (Probe.s.machineOf "runtime") = true := by
  decide +kernel

theorem Probe.validate_init : Steps.validate (Probe.s.symbolsOf "init")
    (Probe.s.stepsOf "init") (Probe.s.machineOf "init") = true := by
  decide +kernel

theorem Probe.validate : Probe.s.validate = true := by
  rw [Sidecar.validate, Probe.validate_runtime, Probe.validate_init, Bool.and_self]

theorem Probe.check : Check.checkSpills Probe.s = true := by decide +kernel

theorem Probe.place_runtime :
    placeSec Probe.s.asLowered Probe.h.runtime "runtime" Probe.rr = true := by
  decide +kernel

theorem Probe.place_init :
    placeSec Probe.s.asLowered Probe.h.init "init" Probe.ri = true := by
  decide +kernel

theorem Probe.link_runtime : spillLinkSec Probe.s Probe.h.runtime "runtime" Probe.rr = true := by
  decide +kernel

theorem Probe.link_init : spillLinkSec Probe.s Probe.h.init "init" Probe.ri = true := by
  decide +kernel

theorem Probe.embeds : Probe.s.embedsGlobals Probe.h = true := by decide +kernel

theorem Probe.placeCheck : Probe.s.placeCheck Probe.h Probe.rr Probe.ri = true := by
  simp only [Sidecar.placeCheck, Probe.place_runtime, Probe.place_init, Probe.link_runtime,
    Probe.link_init, Probe.embeds, Bool.and_self]

/-- Probe's bytes refine its handover object on every call and deployment, with a spill in the
    runtime. -/
theorem Probe.refines : RefinesOnH .P1 (Probe.s.code "runtime") Probe.h CalldataFits ∧
    RefinesDeployH .P1 (Probe.s.code "init") Probe.h (fun _ => True) CalldataFits :=
  slice1_sound Probe.validate Probe.check Probe.placeCheck

/-- `Probe.refines` of the bytes of the corpus `.bin` files. -/
theorem Probe.refines_bin : RefinesOnH .P1 Probe.runtimeBin Probe.h CalldataFits ∧
    RefinesDeployH .P1 Probe.initBin Probe.h (fun _ => True) CalldataFits := by
  rw [← Probe.code_runtime, ← Probe.code_init]; exact Probe.refines

theorem Probe.deployTail : Probe.s.deployTail Probe.h = some 0 := by decide +kernel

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

slice1_fixture MultiToken "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
hex_bytes MultiToken.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.runtime.bin"
hex_bytes MultiToken.initBin "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.bin"

theorem MultiToken.code_runtime : MultiToken.s.code "runtime" = MultiToken.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem MultiToken.code_init : MultiToken.s.code "init" = MultiToken.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

/-- The runtime section has memory spills and a plan that names words; the init section has none. -/
theorem MultiToken.spilled_runtime : MultiToken.s.secNoSpills "runtime" = false ∧
    (MultiToken.s.spillPlan "runtime").isEmpty = false := by
  decide +kernel

theorem MultiToken.unspilled_init : MultiToken.s.secNoSpills "init" = true := by decide +kernel

theorem MultiToken.validate_runtime : Steps.validate (MultiToken.s.symbolsOf "runtime")
    (MultiToken.s.stepsOf "runtime") (MultiToken.s.machineOf "runtime") = true := by
  decide +kernel

theorem MultiToken.validate_init : Steps.validate (MultiToken.s.symbolsOf "init")
    (MultiToken.s.stepsOf "init") (MultiToken.s.machineOf "init") = true := by
  decide +kernel

theorem MultiToken.validate : MultiToken.s.validate = true := by
  rw [Sidecar.validate, MultiToken.validate_runtime, MultiToken.validate_init, Bool.and_self]

theorem MultiToken.check : Check.checkSpills MultiToken.s = true := by decide +kernel

theorem MultiToken.place_runtime :
    placeSec MultiToken.s.asLowered MultiToken.h.runtime "runtime" MultiToken.rr = true := by
  decide +kernel

theorem MultiToken.place_init :
    placeSec MultiToken.s.asLowered MultiToken.h.init "init" MultiToken.ri = true := by
  decide +kernel

theorem MultiToken.link_runtime : spillLinkSec MultiToken.s MultiToken.h.runtime "runtime" MultiToken.rr = true := by
  decide +kernel

theorem MultiToken.link_init : spillLinkSec MultiToken.s MultiToken.h.init "init" MultiToken.ri = true := by
  decide +kernel

theorem MultiToken.embeds : MultiToken.s.embedsGlobals MultiToken.h = true := by decide +kernel

theorem MultiToken.placeCheck : MultiToken.s.placeCheck MultiToken.h MultiToken.rr MultiToken.ri = true := by
  simp only [Sidecar.placeCheck, MultiToken.place_runtime, MultiToken.place_init, MultiToken.link_runtime,
    MultiToken.link_init, MultiToken.embeds, Bool.and_self]

/-- MultiToken's bytes refine its handover object on every call and deployment, with a spill in the
    runtime. -/
theorem MultiToken.refines : RefinesOnH .P1 (MultiToken.s.code "runtime") MultiToken.h CalldataFits ∧
    RefinesDeployH .P1 (MultiToken.s.code "init") MultiToken.h (fun _ => True) CalldataFits :=
  slice1_sound MultiToken.validate MultiToken.check MultiToken.placeCheck

/-- `MultiToken.refines` of the bytes of the corpus `.bin` files. -/
theorem MultiToken.refines_bin : RefinesOnH .P1 MultiToken.runtimeBin MultiToken.h CalldataFits ∧
    RefinesDeployH .P1 MultiToken.initBin MultiToken.h (fun _ => True) CalldataFits := by
  rw [← MultiToken.code_runtime, ← MultiToken.code_init]; exact MultiToken.refines

theorem MultiToken.deployTail : MultiToken.s.deployTail MultiToken.h = some 0 := by decide +kernel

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
