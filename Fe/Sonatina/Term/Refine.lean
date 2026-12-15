import Fe.Sonatina.Term.Sound
import Fe.Sonatina.Link2.Statement

/-!
# Refinement with enough gas

`RefinesOnFut` and `RefinesDeployFutOn` excuse a run that ends for want of gas or of stack, so bytes that always do
satisfy them.  With `EndsFrom` the excuse goes: from `G` gas on, the bytes end with a result of their own and the model
ends as they do.  The model cannot run forever there either: `Agrees` holds of no model run without an end.

Open by design: calls with less than `G` gas, and the contracts `Term.check` refuses (`Reason`), those that call or
create contracts, that loop for a number of rounds the bytes do not fix, or whose use of memory it cannot bound.
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe Fe.EVM

/-- The bytes are not cut short for want of gas or of stack, and under the feed their run supplies the model `run` has
    an end, `r`, and it agrees with theirs. -/
def EndsWithModel (p : Profile) (run : FeM ByteArray) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate)
    (I : ExecutionEnv) : Prop :=
  ¬ Exhausted (Ξ σ σ₀ g A I) ∧
    ∃ feed r, RealFeed σ σ₀ g A I feed ∧ run.exec I (World.init σ A feed) = some r ∧ Agrees p (Ξ σ σ₀ g A I) (some r)

/-- `RefinesOnFut` without the excuse: on every call that `admits` holds of and that has at least `G` gas, the bytes
    end as the model does, and not for want of gas or of stack.  `G` is in the statement to be read: it says something
    of real calls only if a block can supply it. -/
def EndsOn (p : Profile) (code : ByteArray) (m : ContractModel) (admits : ExecutionEnv → Prop) (G : Nat) : Prop :=
  ∀ (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv) (tail : ByteArray), I.code = code ++ tail →
    tail.size = m.immutables → OwnerExists σ I → admits I → G ≤ g.toNat → EndsWithModel p m.runtime σ σ₀ g A I

/-- `RefinesDeployFutOn` without the excuse, for the deployments with at least `G` gas to run the creation code.  The
    200 gas a byte that the EVM charges for the deployed code come on top: `Ξ` does not charge them. -/
def EndsDeployOn (p : Profile) (creation runtime : ByteArray) (m : ContractModel) (validArgs : ByteArray → Prop)
    (admits : ExecutionEnv → Prop) (G : Nat) : Prop :=
  ∀ (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv) (args : ByteArray), validArgs args →
    I.code = creation ++ args → OwnerExists σ I → I.perm = true → admits I → G ≤ g.toNat →
      EndsWithModel p (m.init args >>= fun tail => pure (runtime ++ tail)) σ σ₀ g A I

theorem endsWithModel {p : Profile} {run : FeM ByteArray} {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} (hn : ¬ Exhausted (Ξ σ σ₀ g A I))
    (h : Exhausted (Ξ σ σ₀ g A I) ∨
      ∃ feed, RealFeed σ σ₀ g A I feed ∧ Agrees p (Ξ σ σ₀ g A I) (run.exec I (World.init σ A feed))) :
    EndsWithModel p run σ σ₀ g A I := by
  rcases h with h | ⟨feed, hr, ha⟩
  · exact absurd h hn
  · cases hm : run.exec I (World.init σ A feed) with
    | none => rw [hm] at ha; exact ha.elim
    | some r => rw [hm] at ha; exact ⟨hn, feed, r, hr, hm, ha⟩

/-- **Refinement and enough gas.**  `admits'` is the calls spoken of: those the refinement admits whose calldata
    and code are within the sizes the gas bound is for. -/
theorem EndsFrom.refines {p : Profile} {code : ByteArray} {m : ContractModel} {admits admits' : ExecutionEnv → Prop}
    {cd cs G : Nat} (h : EndsFrom code cd cs G) (hr : RefinesOnFut p code m admits)
    (ha : ∀ I, admits' I → admits I ∧ I.calldata.size ≤ cd) (hs : code.size + m.immutables ≤ cs) :
    EndsOn p code m admits' G := by
  intro σ σ₀ g A I tail hc ht ho hadm hg
  obtain ⟨h1, h2⟩ := ha I hadm
  exact endsWithModel (h σ σ₀ g A I tail hc h2 (by rw [hc, ByteArray.size_append, ht]; exact hs) hg)
    (hr σ σ₀ g A I tail hc ht ho h1)

/-- **Deployment and enough gas.**  `admits'` may be narrower than the refinement's `admits`, for code that copies
    all that follows it to memory: `CodeFits` allows `2 ^ 64` bytes of them, whose copy no block could pay for, so the
    instances of such code take `I.code.size ≤ 49152`, the EVM's own limit on creation code (EIP-3860).  This takes
    nothing from `RefinesDeployFutOn`: the conclusion is a separate statement, and the refinement keeps its premise. -/
theorem EndsFrom.refinesDeploy {p : Profile} {creation runtime : ByteArray} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admits admits' : ExecutionEnv → Prop} {cd cs G : Nat}
    (h : EndsFrom creation cd cs G) (hr : RefinesDeployFutOn p creation runtime m validArgs admits)
    (ha : ∀ I, admits' I → admits I ∧ I.calldata.size ≤ cd ∧ I.code.size ≤ cs) :
    EndsDeployOn p creation runtime m validArgs admits' G := by
  intro σ σ₀ g A I args hv hc ho hp hadm hg
  obtain ⟨h1, h2, h3⟩ := ha I hadm
  exact endsWithModel (h σ σ₀ g A I args hc h2 h3 hg) (hr σ σ₀ g A I args hv hc ho hp h1)

end Fe.Sonatina.Term
