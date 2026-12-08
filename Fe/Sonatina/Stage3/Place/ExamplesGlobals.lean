import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Globals

/-!
# Slice 1 on contracts with constant globals

`Sidecar.embedsGlobals` (part of `placeCheck`) decided by the kernel on two contracts of corpus v18
at `-O0` whose symbol table locates a global (`$name`).  The contracts of `Examples.lean` and the
others have no such symbol, so their `embedsGlobals` reduced to `globals = []`.

- `Lottery` (`top265-O0/random`), the smallest with one: the runtime embeds one global; the whole
  of Slice 1, with the bytes of the corpus `.bin` files, `placeCheck` having the globals, and the
  code reads of its global from `placeCheck` alone (`globalsRead_of_placeCheck`).
- `Blake2F` (`feproofs/O0/Precompiles`): the runtime embeds `$__sonatina_const_words_const_region_2_2`,
  a 5,120-byte blob at offset 6,808 of its 12,184 bytes, and a 256-byte one; `embedsGlobals` and
  that the symbols are there.  Its other checks are outside the kernel's reach (the precompiles are
  large), and they are not made.

`Modexp` (76 KB of runtime, 21 MB sidecar) is not a fixture: its `embedsGlobals` was decided by the
kernel in 6.7 s outside the repository (`slice1_fixture` itself needs more heartbeats than a committed
file may raise for it).
-/

namespace Fe.Sonatina.Stage3.Place.ExamplesGlobals

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

/-! ## Lottery -/

slice1_fixture Lottery "Fe/Sonatina/Stage3/Place/Tests/Lottery.O0.sidecar.json"
hex_bytes Lottery.runtimeBin "Fe/Sonatina/Stage3/Place/Tests/Lottery.O0.runtime.bin"
hex_bytes Lottery.initBin "Fe/Sonatina/Stage3/Place/Tests/Lottery.O0.bin"

theorem Lottery.code_runtime : Lottery.s.code "runtime" = Lottery.runtimeBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

theorem Lottery.code_init : Lottery.s.code "init" = Lottery.initBin :=
  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))

/-- The runtime's symbol table locates a global. -/
theorem Lottery.has_global_symbol :
    Lottery.h.runtime.symbols.any (·.1.startsWith "$") = true := by
  decide +kernel

theorem Lottery.validate_runtime : Steps.validate (Lottery.s.symbolsOf "runtime")
    (Lottery.s.stepsOf "runtime") (Lottery.s.machineOf "runtime") = true := by
  decide +kernel

theorem Lottery.validate_init : Steps.validate (Lottery.s.symbolsOf "init")
    (Lottery.s.stepsOf "init") (Lottery.s.machineOf "init") = true := by
  decide +kernel

theorem Lottery.validate : Lottery.s.validate = true := by
  rw [Sidecar.validate, Lottery.validate_runtime, Lottery.validate_init, Bool.and_self]

theorem Lottery.check : Check.checkSpills Lottery.s = true := by decide +kernel

theorem Lottery.place_runtime :
    placeSec Lottery.s.asLowered Lottery.h.runtime "runtime" Lottery.rr = true := by
  decide +kernel

theorem Lottery.place_init :
    placeSec Lottery.s.asLowered Lottery.h.init "init" Lottery.ri = true := by
  decide +kernel

/-- The bytes hold each global's initializer where the symbol table puts it. -/
theorem Lottery.embeds : Lottery.s.embedsGlobals Lottery.h = true := by decide +kernel

theorem Lottery.placeCheck : Lottery.s.placeCheck Lottery.h Lottery.rr Lottery.ri = true :=
  Sidecar.placeCheck_intro Lottery.place_runtime Lottery.place_init (by decide +kernel)
    (by decide +kernel) Lottery.embeds

/-- Lottery's bytes refine its handover object on every call and deployment. -/
theorem Lottery.refines : RefinesOnH .P1 (Lottery.s.code "runtime") Lottery.h CalldataFits ∧
    RefinesDeployH .P1 (Lottery.s.code "init") Lottery.h (fun _ => True) CalldataFits :=
  slice1_sound Lottery.validate Lottery.check Lottery.placeCheck

/-- `Lottery.refines` of the bytes of the corpus `.bin` files. -/
theorem Lottery.refines_bin : RefinesOnH .P1 Lottery.runtimeBin Lottery.h CalldataFits ∧
    RefinesDeployH .P1 Lottery.initBin Lottery.h (fun _ => True) CalldataFits := by
  rw [← Lottery.code_runtime, ← Lottery.code_init]; exact Lottery.refines

/-- The code reads each global of Lottery's sections at its symbol: from `placeCheck` alone. -/
theorem Lottery.globalsRead : Lottery.h.runtime.GlobalsRead Lottery.runtimeBin ∧
    Lottery.h.init.GlobalsRead Lottery.initBin := by
  rw [← Lottery.code_runtime, ← Lottery.code_init]
  exact globalsRead_of_placeCheck Lottery.placeCheck

theorem Lottery.deployTail : Lottery.s.deployTail Lottery.h = some 0 := by decide +kernel

/-- A deployment by Lottery's init bytes that succeeds deploys its runtime bytes, unless H's init
    section has a run that is `ub` or `exhausted` under the call's real feed. -/
theorem Lottery.deploy_code {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {args : ByteArray} (hI : I.code = Lottery.initBin ++ args) (ho : OwnerExists σ I)
    (hperm : I.perm = true) (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256}
    {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = Lottery.runtimeBin ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (Lottery.h.Deploy args I (World.init σ A feed) .ub ∨
        Lottery.h.Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← Lottery.code_init] at hI
  rw [← Lottery.code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice1_deploy_code Lottery.validate Lottery.check Lottery.placeCheck Lottery.deployTail hI
    ho hperm hcf hx

/-! ## Blake2F -/

slice1_fixture Blake2F "Fe/Sonatina/Stage3/Place/Tests/Blake2F.O0.sidecar.json"

/-- The runtime's symbol table locates a 5,120-byte blob and a 256-byte one. -/
theorem Blake2F.has_blobs :
    (Blake2F.h.runtime.symbols.any fun (n, _, size) =>
        n.startsWith "$__sonatina_const_words" && size == 5120) = true ∧
      (Blake2F.h.runtime.symbols.any fun (n, _, size) =>
        n.startsWith "$__sonatina_const_words" && size == 256) = true := by
  decide +kernel

/-- The bytes hold the blobs' initializers where the symbol table puts them. -/
theorem Blake2F.embeds : Blake2F.s.embedsGlobals Blake2F.h = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.ExamplesGlobals
