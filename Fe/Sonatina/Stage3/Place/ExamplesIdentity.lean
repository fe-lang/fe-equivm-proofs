import Fe.Sonatina.Stage3.Place.Examples

/-!
# Slice 1 on Identity

`Examples.lean` for the `Identity` precompile of the corpus (`top265-O0/Precompiles/Identity`, corpus
v18 at `-O0`; `Tests/Identity.O0.sidecar.json`, the corpus sidecar; the `.bin` files are the
corpus ones): the smallest sidecar of the corpus whose memory legalization has an aggregate `phi`
(`try_alloc_bytes`), and which every check of `slice3b_sound` accepts.  `S13ExamplesBinIdentity.lean`
takes its bytes to the IR before the memory legalization.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## Identity -/

slice1_fixture Identity "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json"
hex_bytes Identity.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.runtime.bin"
hex_bytes Identity.initBin "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.bin"

theorem Identity.code_runtime : Identity.s.code "runtime" = Identity.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem Identity.code_init : Identity.s.code "init" = Identity.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem Identity.validate_runtime : Steps.validate (Identity.s.symbolsOf "runtime")
    (Identity.s.stepsOf "runtime") (Identity.s.machineOf "runtime") = true := by
  decide +kernel

theorem Identity.validate_init : Steps.validate (Identity.s.symbolsOf "init")
    (Identity.s.stepsOf "init") (Identity.s.machineOf "init") = true := by
  decide +kernel

theorem Identity.validate : Identity.s.validate = true := by
  rw [Sidecar.validate, Identity.validate_runtime, Identity.validate_init, Bool.and_self]

theorem Identity.check : Check.checkSpills Identity.s = true := by decide +kernel

theorem Identity.place_runtime :
    placeSec Identity.s.asLowered Identity.h.runtime "runtime" Identity.rr = true := by
  decide +kernel

theorem Identity.place_init :
    placeSec Identity.s.asLowered Identity.h.init "init" Identity.ri = true := by
  decide +kernel

theorem Identity.placeCheck : Identity.s.placeCheck Identity.h Identity.rr Identity.ri = true := by
  exact Sidecar.placeCheck_intro Identity.place_runtime Identity.place_init (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Identity's bytes refine its handover object on every call and deployment. -/
theorem Identity.refines : RefinesOnH .P1 (Identity.s.code "runtime") Identity.h CalldataFits ∧
    RefinesDeployH .P1 (Identity.s.code "init") Identity.h (fun _ => True) CalldataFits :=
  slice1_sound Identity.validate Identity.check Identity.placeCheck

/-- `Identity.refines` of the bytes of the corpus `.bin` files. -/
theorem Identity.refines_bin : RefinesOnH .P1 Identity.runtimeBin Identity.h CalldataFits ∧
    RefinesDeployH .P1 Identity.initBin Identity.h (fun _ => True) CalldataFits := by
  rw [← Identity.code_runtime, ← Identity.code_init]; exact Identity.refines

theorem Identity.deployTail : Identity.s.deployTail Identity.h = some 0 := by decide +kernel

/-- A deployment by Identity's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem Identity.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = Identity.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = Identity.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (Identity.h.Deploy args I (World.init σ A feed) .ub ∨
        Identity.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← Identity.code_init] at hI
  rw [← Identity.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code Identity.validate Identity.check Identity.placeCheck Identity.deployTail hI ho hperm hcf hx

end Fe.Sonatina.Stage3.Place.Examples
