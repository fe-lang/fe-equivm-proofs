import Fe.EVM.SpecHostLemmas
import Fe.Sonatina.H.Compose

/-!
# Link 2's statement: the handover module against Fe's meaning (`s4/link2/POC-PLAN.md` §1)

The chain's top theorem (`slice3g_sound`) says the bytes refine, under H, the object Fe's handover module denotes
(`RefinesOnH`, `RefinesDeployH`): on every call the bytes run out of gas or of stack, or, under the call's real feed,
some run of the handover object is `ub` or `exhausted`, or ends as the bytes do.  Link 2 relates that object to the
meaning of the Fe program the module was lowered from: fe-spec's interpreter of the program's normalized IR on the EVM
host (`specHost`).

- `feModel P initLen runtimeLen creations`: the Fe program `P` as a contract model, fe-spec's runtime entry
  (`Fe.Sem.runtime`) and deployment entry (`Fe.Sem.initEntry`) on `specHost`, from reserved memory, a `SpecError` (the
  specification giving up: unsupported, malformed, a broken obligation) taken as divergence.
- `HRefinesFe h m admits`: every run of the handover object's runtime section on an admitted call, for every address and
  fresh-byte choice H makes, is neither `ub` nor `exhausted`, and ends as the model's runtime entry does under the same
  call and feed.  `HRefinesDeployFe` is the same for deployments.  The direction is "every H run is matched by the
  model's one run": the chain hands over *some* H run, so only a statement about every H run can use it.
- `RefinesOnH.toFe`, `RefinesDeployH.toFe`: the composition, proved once for any model.  The `ub` and `exhausted`
  excuses of `RefinesOnH` are discharged by link 2 (an H run that is either contradicts `HRefinesFe`), so the result is
  `RefinesOnFut` / `RefinesDeployFutOn` of the model, whose only excuse is the chain's `Exhausted` (out of gas or of
  stack).  Nothing else is excused.  `RefinesOnFut` speaks of the runtime bytes followed by the `K` bytes of the
  model's immutable fields, `RefinesOnH` of any code shorter than `2 ^ 256` bytes that starts with the runtime bytes,
  so `RefinesOnH.toFe` asks that the two together are shorter than `2 ^ 256` bytes.
- `RefinesDeployFutOn`: `RefinesDeployFut` on the calls `admits` holds of, as `RefinesDeployH` is stated.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina.H

/-- The Fe program `P` on the EVM host as a contract model: fe-spec's runtime and deployment entries on `specHost`,
    each from reserved memory and no cells, a `SpecError` taken as divergence (`specEntry`, and the same for the
    deployment entry).  The hosts' parameters are the compiled code's, as `specRuntime` and `specInit` take them
    (`Fe/EVM/SpecHost.lean`): `initLen` is the init section's own code length (the symbol `.` of its symbol
    table), which `initEntry` reads as the creation code's region (`currentCodeRegionLen`), the constructor arguments
    following it; `runtimeLen` is the runtime section's, the immutable fields following it; `creations` are the creation
    codes of the contracts `P` may deploy, by name.  The constructor's arguments are read from the running code, as
    the init section reads them, so the model's `init` ignores its argument.  The immutable fields take
    `codeSlotCount` words: the bytes `initEntry` returns, and the tail of the deployed code `fieldRef` reads them
    from. -/
def feModel (P : Fe.IR.Program) (initLen runtimeLen : Nat) (creations : List (String × ByteArray) := []) :
    ContractModel where
  runtime := specEntry (Fe.Sem.runtime P (specHost runtimeLen creations))
  init := fun _ => do
    reserve
    match ← ((Fe.Sem.initEntry P (specHost initLen creations)).run {}).run with
    | .ok (immutables, _) => pure immutables
    | .error _ => Fe.M.diverge
  immutables := P.contract.codeSlotCount * 32

/-- Link 2 on calls: every run of the handover object `h`'s runtime section on a call `admits` holds of, at an account
    that exists, for every address and fresh-byte choice, is neither `ub` nor `exhausted`, and ends as the model's
    runtime entry ends under the same call and feed. -/
def HRefinesFe (h : Object) (m : ContractModel) (admits : ExecutionEnv → Prop) : Prop :=
  ∀ I σ A feed out, OwnerExists σ I → admits I → h.Runtime I (World.init σ A feed) out →
    ∃ r, out = .ends r ∧ EndsAs (m.runtime.exec I (World.init σ A feed)) (some r)

/-- Link 2 on deployments: every run of `h`'s init section on a deployment by `creation ++ args` (`validArgs args`), at
    an account that exists, not in a static frame, that `admits` holds of, is neither `ub` nor `exhausted`, and ends as
    the model's constructor, its result put after `runtime`, ends under the same call and feed. -/
def HRefinesDeployFe (h : Object) (m : ContractModel) (creation runtime : ByteArray)
    (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop) : Prop :=
  ∀ I σ A feed args out, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true →
    admits I → h.Deploy args I (World.init σ A feed) out →
    ∃ r, out = .ends r ∧
      EndsAs ((m.init args >>= fun tail => pure (runtime ++ tail)).exec I (World.init σ A feed)) (some r)

end Fe.Link2

namespace Fe.EVM

open Ethereum Ethereum.EVM

/-- `RefinesDeployFut` on the deployments `admits` holds of, as `RefinesDeployH` is stated. -/
def RefinesDeployFutOn (p : Profile) (creation runtime : ByteArray) (m : ContractModel)
    (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop) : Prop :=
  ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true →
    admits I → RefinesDeployForFut p runtime m args σ σ₀ g A I

end Fe.EVM

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM

/-- The chain's top composed with link 2 on calls: if the bytes refine the handover object `h` and `h`'s every run ends
    as the model `m` does, the bytes refine `m` under each call's real feed.  `RefinesOnFut` speaks of the code followed by
    the model's immutable fields, `K` bytes (`himm`), and `RefinesOnH` of the code followed by any bytes, when the whole is
    shorter than `2 ^ 256` bytes (`hs`). -/
theorem RefinesOnH.toFe {p : Profile} {code : ByteArray} {h : Object} {m : ContractModel}
    {admits : ExecutionEnv → Prop} (hb : RefinesOnH p code h admits) (hl : Fe.Link2.HRefinesFe h m admits)
    {K : Nat} (himm : m.immutables = K) (hs : code.size + K < 2 ^ 256) : RefinesOnFut p code m admits := by
  intro σ σ₀ g A I tail hc ht ho ha
  have hsz : I.code.size < 2 ^ 256 := by
    rw [hc, ByteArray.size_append, ht, himm]
    exact hs
  rcases hb σ σ₀ g A I tail hc hsz ho ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨r, rfl, hend⟩ := hl I σ A feed out ho ha hout
    rcases hcase with h | h | ⟨r', h, hag⟩
    · cases h
    · cases h
    · cases h
      exact .inr ⟨feed, hreal, Agrees.of_endsAs hend hag⟩

/-- The chain's top composed with link 2 on deployments, for any runtime bytes the model's result is put after. -/
theorem RefinesDeployH.toFe {p : Profile} {creation runtime : ByteArray} {h : Object} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admits : ExecutionEnv → Prop}
    (hb : RefinesDeployH p creation h validArgs admits)
    (hl : Fe.Link2.HRefinesDeployFe h m creation runtime validArgs admits) :
    RefinesDeployFutOn p creation runtime m validArgs admits := by
  intro σ σ₀ g A I args hv hc ho hp ha
  rcases hb σ σ₀ g A I args hv hc ho hp ha with hx | ⟨feed, hreal, out, hout, hcase⟩
  · exact .inl hx
  · obtain ⟨r, rfl, hend⟩ := hl I σ A feed args out hv hc ho hp ha hout
    rcases hcase with h | h | ⟨r', h, hag⟩
    · cases h
    · cases h
    · cases h
      exact .inr ⟨feed, hreal, Agrees.of_endsAs hend hag⟩

end Fe.Sonatina.H
