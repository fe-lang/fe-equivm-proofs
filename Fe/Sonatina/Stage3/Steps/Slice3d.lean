import Fe.Sonatina.Stage3.Steps.Slice3c
import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# Slice 3d: the passes `expand_abi`, `prune_funcs` and `evm_legalize` (`s3/early2`)

`slice3c_sound` takes the bytes to the object `e.before (m.before (r.before h))` just after `evm_legalize`.
The sidecar's record of the three passes before the last five (`Early.Head.Rec`, `EarlyHead.lean`:
`expand_abi`, `prune_funcs`, `evm_legalize`) gives the object `d.before (e.before (m.before (r.before h)))` just
before `expand_abi`, and `Early.Head.check d (e.before (m.before (r.before h)))` accepts them when each step's
checker does.  Today each is checked as an empty step but `prune_funcs`' (`Prune.checkUpdate`), so no real
contract passes: `slice3c_*` and the capstones that instantiate them stay the statements about the corpus,
and `slice3d_*` are the frame the real checkers of the three passes plug into (`EarlyHead.lean`: one definition
and one soundness lemma each, `checkWith_sound` for any three).

`slice3d_sound` is `slice3c_sound` with one more hypothesis, `Early.Head.check d _`, and the object it ends at
is `d.before _` of the one `slice3c_sound` ends at; likewise the other two.  `slice3c_*` are unchanged.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Slice 3d: the bytes refine the handover object `d.before (e.before (m.before (r.before h)))` just before the
    compiler's `expand_abi`, when `slice3c_sound`'s hypotheses hold and each of the three passes before them is
    accepted (`Early.Head.check d (e.before (m.before (r.before h)))`). -/
theorem slice3d_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true) :
    RefinesOnH .P1 (s.code "runtime") (d.before (e.before (m.before (r.before h)))) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (d.before (e.before (m.before (r.before h)))) (fun _ => True)
        (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3c_sound hv hc hp he hpre hmem hearly
  have hm := Early.Head.check_sound (s.code "runtime") (s.code "init") hhead
  exact ⟨hR.of_frame hm, hD.of_frame hm⟩

/-- `slice3c_deploy_code` for the object `d.before (e.before (m.before (r.before h)))` just before `expand_abi`:
    a deployment by the init bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless, under the call's
    real feed, that object's init section has a run that is `ub` or `exhausted`. -/
theorem slice3d_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((d.before (e.before (m.before (r.before h)))).Deploy args I (World.init σ A feed) .ub ∨
        (d.before (e.before (m.before (r.before h)))).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice3c_deploy_code hv hc hp hd he hpre hmem hearly hI ho hperm hcf hcs hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Early.Head.check_sound (s.code "runtime") (s.code "init") hhead).deploy_excuse hI hcf hcs hex ho⟩

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of the object just before
    `expand_abi`: through `slice3c_globalsRead`, then the three steps (`Early.Head.globalsRead_before`: the
    declarations before `evm_legalize` agree with the section's on the globals, which its checker asserts). -/
theorem slice3d_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {rr ri : Record} (hp : s.placeCheck h' rr ri = true)
    (he : S13.check h h' = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true) :
    (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
      (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
  Early.Head.globalsRead_before hhead (slice3c_globalsRead (m := m) (r := r) (e := e) hp he)

end Fe.Sonatina.Stage3.Place
