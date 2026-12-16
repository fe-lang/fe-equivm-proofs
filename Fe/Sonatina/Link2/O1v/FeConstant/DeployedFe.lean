import Fe.Sonatina.Link2.Deployed
import Fe.Sonatina.Link2.O1v.FeConstant.RefinesFe

namespace Fe.Link2.O1v.FeConstant

open Ethereum Ethereum.EVM Ethereum.EVM.Invariant Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- **The deployed contract behaves as the program `P` means.**  When a deployment by `initBin` and any argument bytes
succeeds, the code it returns is `runtimeBin`; fe-spec's `initEntry` under the deployment's
real feed succeeds with the same accounts and the same logs; and every call that runs that code runs out of gas or of
stack, or ends as fe-spec's `runtime` does under that call's real feed.
`creations := []`: as in `deploy_refines_fe`. -/
theorem deployed_refines_fe :
    RefinesDeployed .P1 initBin runtimeBin (Fe.Link2.feModel P initBin.size runtimeBin.size (creations := []))
      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) CalldataFits :=
  Fe.Sonatina.H.deployed_refines_fe refines_bin_unopt.2 deploy_hrefines_fe refines_bin_unopt.1 runtime_hrefines_fe
    (by rw [link2_immutables]; exact link2_runtime_size)
    (fun σ σ₀ g A I args _ hI ho hp ha accounts g' A' code hx => by
      rw [link2_immutables]
      exact (deploy_code_bin_unopt hI ho hp ha.1 ha.2 hx).imp_left fun h => ⟨.empty, by rw [h]; simp, rfl⟩)

/-- The same at a creation: a creation `L` by an account that exists, not in a static frame, whose init code is `initBin`
and any argument bytes, at most 49152 bytes in all, and that succeeds, leaves at `L.addr` an account with that code, and the
account map and logs fe-spec's `initEntry` ends with; and every call that runs that code refines fe-spec's `runtime`. -/
theorem created_refines_fe {L : LambdaCall} {args : ByteArray} (hi : L.i = initBin ++ args) (hsz : L.i.size ≤ 49152)
    (hs : ∃ acc, L.σ[L.s]? = some acc) (hw : L.w = true) (hz : L.run.2.2.2.2.1 = true) :
    L.run.1 = L.addr ∧ (∃ acc, L.run.2.1[L.addr]? = some acc ∧ acc.code = runtimeBin) ∧
      (∃ feed w, RealFeed L.frame.1 L.σ₀ L.g L.frame.2.1 L.frame.2.2 feed ∧
        (Fe.Link2.feModel P initBin.size runtimeBin.size (creations := [])).Constructs runtimeBin args
          L.frame.2.2 (World.init L.frame.1 L.frame.2.1 feed) .empty w ∧
        L.run.2.1 = w.accounts.insert L.addr { w.accounts.getD L.addr default with code := runtimeBin } ∧
        w.logs = L.run.2.2.2.1.logSeries) ∧
      ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = runtimeBin → OwnerExists σ₁ I₁ → CalldataFits I₁ →
        RefinesForFut .P1 (Fe.Link2.feModel P initBin.size runtimeBin.size (creations := [])) σ₁ σ₁₀ g₁ A₁ I₁ := by
  obtain ⟨ha, tail, ht, hacc, ⟨feed, w, hreal, hcon, hrun, hlog⟩, hcalls⟩ :=
    deployed_refines_fe.create trivial hi hs hw (LambdaCall.frame_fits hsz) hz
  rw [link2_immutables] at ht
  obtain rfl := ByteArray.size_eq_zero_iff.mp ht
  simp only [ByteArray.append_empty] at hacc hrun hcalls
  exact ⟨ha, hacc, ⟨feed, w, hreal, hcon, hrun, hlog rfl⟩, hcalls⟩

end Fe.Link2.O1v.FeConstant
