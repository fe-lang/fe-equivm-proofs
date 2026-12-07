import Fe.Sonatina.H.Sem
import Fe.Sonatina.RealFeed

/-!
# The bytes refine the handover object (design §7.4)

`RefinesForH`, `RefinesOnH` and `RefinesDeployH` are `RefinesForFut`, `RefinesOnFut` and
`RefinesDeployFut` (`Fe/Sonatina/RealFeed.lean`) with H's handover object in the place of a
model: on every call the bytes run out of gas or of stack, or, under the call's real feed, some
run of the handover IR is `ub` or `exhausted`, or ends as the bytes do.  The excuses hold under
the real feed only (review 22, C1).

`RefinesOnH` speaks of every code that starts with the runtime bytes and is shorter than `2 ^ 256`
bytes: a constructor may append immutable fields after them, which the runtime reads as code.
`RefinesDeployFut.toH` composes the deployment halves: links 4 and 5 (the bytes refine a model of
the IR right after lowering, under the real feed) with Stage 3 (that model implements the handover
object under H, `ImplementsDeployH`), for any model, runtime bytes and arguments.  The design's
`RefinesDeployH` has no `validArgs`; this one takes it, as `RefinesDeployFut` does, so that the
composition holds for any; the design's form is `validArgs := fun _ => True`.  `RefinesDeployH`
and `ImplementsDeployH` are stated on the calls `admits` holds of, as `RefinesOnH` and
`ImplementsH` are: Slice 1 needs `CalldataFits` for deployments too, as machine lowering's
`memzero` copies from calldata at `calldatasize` (review 25, C3); `RefinesDeployFut` holds on
every call, so it composes for any.  `RefinesOnH.exact` is `RefinesOnH` on calls of exactly the
runtime bytes, when they are shorter than `2 ^ 256` bytes.
`stage3_sound` and `o0_sound` are not stated: they need Stage 3's checker.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM

/-- The bytes refine the handover object on one call (§7.4): they run out of gas or stack; or,
    under the call's real feed, some run of the handover IR is `ub` or `exhausted`, or ends as
    the bytes do. -/
def RefinesForH (p : Profile) (h : Object) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate)
    (I : ExecutionEnv) : Prop :=
  Exhausted (Ξ σ σ₀ g A I) ∨
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, h.Runtime I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨ ∃ r, out = .ends r ∧ Agrees p (Ξ σ σ₀ g A I) (some r))

/-- `RefinesForH` on every call of a code that starts with `code`, whatever follows it (the
    immutable fields a constructor appends), and that is shorter than `2 ^ 256` bytes, at an account
    that exists, that `admits` holds of (§7.4). -/
def RefinesOnH (p : Profile) (code : ByteArray) (h : Object) (admits : ExecutionEnv → Prop) :
    Prop :=
  ∀ σ σ₀ g A I tail, I.code = code ++ tail → I.code.size < 2 ^ 256 → OwnerExists σ I → admits I →
    RefinesForH p h σ σ₀ g A I

/-- `RefinesOnH` on every call of exactly `code`, when `code` is shorter than `2 ^ 256` bytes. -/
theorem RefinesOnH.exact {p : Profile} {code : ByteArray} {h : Object} {admits : ExecutionEnv → Prop}
    (hb : RefinesOnH p code h admits) (hs : code.size < 2 ^ 256) :
    ∀ σ σ₀ g A I, I.code = code → OwnerExists σ I → admits I → RefinesForH p h σ σ₀ g A I := by
  intro σ σ₀ g A I hc ho ha
  exact hb σ σ₀ g A I .empty (by rw [hc, ByteArray.append_empty]) (by rw [hc]; exact hs) ho ha

/-- The creation bytes refine the handover object's constructor on every deployment with
    arguments `validArgs` holds of (§7.4, with `validArgs` as `RefinesDeployFut` has it) that
    `admits` holds of, as `RefinesOnH` has it. -/
def RefinesDeployH (p : Profile) (creation : ByteArray) (h : Object)
    (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop) : Prop :=
  ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I →
    I.perm = true → admits I →
    Exhausted (Ξ σ σ₀ g A I) ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, h.Deploy args I (World.init σ A feed) out ∧
        (out = .ub ∨ out = .exhausted ∨ ∃ r, out = .ends r ∧ Agrees p (Ξ σ σ₀ g A I) (some r))

/-- A handover outcome that matches a machine result the bytes agree with is an excuse or
    agrees with the bytes itself. -/
theorem Matches.agrees {p : Profile} {evm : EvmResult} {out : Outcome}
    {r : Except (Exit World) (ByteArray × World)} (hm : Matches out r)
    (hag : Agrees p evm (some r)) :
    out = .ub ∨ out = .exhausted ∨ ∃ r', out = .ends r' ∧ Agrees p evm (some r') := by
  rcases hm with h | h | ⟨r', e, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨r', e, Agrees.of_endsAs he hag⟩)

end Fe.Sonatina.H

namespace Fe.EVM

open Ethereum Ethereum.EVM Fe Fe.Sonatina.H

/-- Links 4 and 5 composed with Stage 3 on deployments, for any runtime bytes the model's
    result is put after, any arguments and any calls `admits` holds of. -/
theorem RefinesDeployFut.toH {p : Profile} {creation runtime : ByteArray} {m : ContractModel}
    {h : Object} {validArgs : ByteArray → Prop} {admits : ExecutionEnv → Prop}
    (hb : RefinesDeployFut p creation runtime m validArgs)
    (hm : ImplementsDeployH h m creation runtime validArgs admits) :
    RefinesDeployH p creation h validArgs admits := by
  intro σ σ₀ g A I args hv hc ho hp ha
  rcases hb σ σ₀ g A I args hv hc ho hp with hx | ⟨feed, hreal, hag⟩
  · exact .inl hx
  · cases hrun : (m.init args >>= fun tail => pure (runtime ++ tail)).exec I
        (World.init σ A feed) with
    | none => rw [hrun] at hag; exact hag.elim
    | some r =>
      rw [hrun] at hag
      obtain ⟨out, hout, hmat⟩ := hm I σ A feed args r hv hc ho hp ha hrun
      exact .inr ⟨feed, hreal, out, hout, hmat.agrees hag⟩

end Fe.EVM
