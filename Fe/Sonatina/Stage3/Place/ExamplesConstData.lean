import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.Deploy

/-!
# Slice 1 on a contract with a `const_data` step

`FieldProj` (`top265-O0/contract_field_projection_types`), the smallest contract of corpus v20 at `-O0` whose `const_data`
step lists a function and passes every check of the frame (`S13ExamplesConstData.lean`): its runtime embeds the blob the pass
added, which `ConstData.check` reads the constants' words from.  The Slice 1 hypotheses, decided by the kernel.
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesConstData

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

set_option maxRecDepth 1000000

slice1_fixture FieldProj "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.sidecar.json"
hex_bytes FieldProj.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.runtime.bin"
hex_bytes FieldProj.initBin "Fe/Sonatina/Stage3/Place/Tests/FieldProj.O0.bin"

theorem FieldProj.code_runtime : FieldProj.s.code "runtime" = FieldProj.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FieldProj.code_init : FieldProj.s.code "init" = FieldProj.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem FieldProj.validate_runtime : Steps.validate (FieldProj.s.symbolsOf "runtime")
    (FieldProj.s.stepsOf "runtime") (FieldProj.s.machineOf "runtime") = true := by
  decide +kernel

theorem FieldProj.validate_init : Steps.validate (FieldProj.s.symbolsOf "init")
    (FieldProj.s.stepsOf "init") (FieldProj.s.machineOf "init") = true := by
  decide +kernel

theorem FieldProj.validate : FieldProj.s.validate = true := by
  rw [Sidecar.validate, FieldProj.validate_runtime, FieldProj.validate_init, Bool.and_self]

theorem FieldProj.check : Check.checkSpills FieldProj.s = true := by decide +kernel

theorem FieldProj.place_runtime :
    placeSec FieldProj.s.asLowered FieldProj.h.runtime "runtime" FieldProj.rr = true := by
  decide +kernel

theorem FieldProj.place_init :
    placeSec FieldProj.s.asLowered FieldProj.h.init "init" FieldProj.ri = true := by
  decide +kernel

/-- The bytes hold each global's initializer where the symbol table puts it. -/
theorem FieldProj.embeds : FieldProj.s.embedsGlobals FieldProj.h = true := by decide +kernel

theorem FieldProj.placeCheck : FieldProj.s.placeCheck FieldProj.h FieldProj.rr FieldProj.ri = true :=
  Sidecar.placeCheck_intro FieldProj.place_runtime FieldProj.place_init (by decide +kernel)
    (by decide +kernel) FieldProj.embeds

/-- FieldProj's bytes refine its handover object on every call and deployment. -/
theorem FieldProj.refines : RefinesOnH .P1 (FieldProj.s.code "runtime") FieldProj.h CalldataFits ∧
    RefinesDeployH .P1 (FieldProj.s.code "init") FieldProj.h (fun _ => True) CalldataFits :=
  slice1_sound FieldProj.validate FieldProj.check FieldProj.placeCheck

/-- `FieldProj.refines` of the bytes of the corpus `.bin` files. -/
theorem FieldProj.refines_bin : RefinesOnH .P1 FieldProj.runtimeBin FieldProj.h CalldataFits ∧
    RefinesDeployH .P1 FieldProj.initBin FieldProj.h (fun _ => True) CalldataFits := by
  rw [← FieldProj.code_runtime, ← FieldProj.code_init]; exact FieldProj.refines

/-- The code reads each global of FieldProj's sections at its symbol: from `placeCheck` alone. -/
theorem FieldProj.globalsRead : FieldProj.h.runtime.GlobalsRead FieldProj.runtimeBin ∧
    FieldProj.h.init.GlobalsRead FieldProj.initBin := by
  rw [← FieldProj.code_runtime, ← FieldProj.code_init]
  exact globalsRead_of_placeCheck FieldProj.placeCheck

theorem FieldProj.deployTail : FieldProj.s.deployTail FieldProj.h = some 0 := by decide +kernel

/-- A deployment by FieldProj's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem FieldProj.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = FieldProj.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = FieldProj.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (FieldProj.h.Deploy args I (World.init σ A feed) .ub ∨
        FieldProj.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← FieldProj.code_init] at hI
  rw [← FieldProj.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code FieldProj.validate FieldProj.check FieldProj.placeCheck FieldProj.deployTail hI
    ho hperm hcf hx

end Fe.Sonatina.Stage3.Place.ExamplesConstData
