import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.Slice3b

/-!
# Slice 3c: the passes after EVM legalization

`slice3b_sound` takes the bytes to the handover object `m.before (r.before h)` before the memory
legalization.  The sidecar's record of the five early passes that run after `evm_legalize`
(`Early.Rec`, `Early.lean`: `evm_legalize_adce`, `evm_legalize_cfg_cleanup`,
`post_evm_legalize_cfg_cleanup`, `aggregate_cleanup`, `post_validate_prune`) gives the object
`e.before (m.before (r.before h))` just after `evm_legalize`; `Early.check e (m.before (r.before h))`
accepts them when each step's checker does (dead code elimination with the empty blocks it leaves
removed, merged and forwarding blocks, the cut after a call that never returns, no change at all
for `aggregate_cleanup`, the dropped functions of the prune), and `slice3c_sound` is `slice3b_sound`
for the object before them.  The three passes before them (`expand_abi`, `prune_funcs`, `evm_legalize`) are
`Early.Head.Rec` (`EarlyHead.lean`) and `slice3d_sound` (`Slice3d.lean`) is `slice3c_sound` for the object before
those; the eight before are strings in the reader (`S13.EarlyRec`) until their checkers land.  This theorem and
its capstones stay the statement at the object just after `evm_legalize`, whatever the three checkers say.

As in Slices 3a and 3b, nothing ties `e`, `m`, `r` and `h` to the compiler's IR (they are what the
trusted reader builds from the sidecar, `S13.objectsOf`) until the steps are checked.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Slice 3c: the bytes refine the handover object `e.before (m.before (r.before h))` just after the
    compiler's `evm_legalize`, when `slice3b_sound`'s hypotheses hold and each of the five early passes
    after it is accepted (`Early.check e (m.before (r.before h))`). -/
theorem slice3c_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true) :
    RefinesOnH .P1 (s.code "runtime") (e.before (m.before (r.before h))) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (e.before (m.before (r.before h))) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3b_sound hv hc hp he hpre hmem
  have hm := Early.check_sound (s.code "runtime") (s.code "init") hearly
  exact ⟨hR.of_frame hm, hD.of_frame hm⟩

/-- `slice3b_deploy_code` for the object `e.before (m.before (r.before h))` just after `evm_legalize`: a
    deployment by the init bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless, under the
    call's real feed, that object's init section has a run that is `ub` or `exhausted`. -/
theorem slice3c_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((e.before (m.before (r.before h))).Deploy args I (World.init σ A feed) .ub ∨
        (e.before (m.before (r.before h))).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice3b_deploy_code hv hc hp hd he hpre hmem hI ho hperm hcf hcs hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Early.check_sound (s.code "runtime") (s.code "init") hearly).deploy_excuse hI hcf hcs hex ho⟩

/-- An accepted edge split: the code reads each global of the sections of `h'` at its symbol (`placeCheck`
    has `embedsGlobals`), so it does those of `h`, of `r.before h`, of `m.before (r.before h)` and of
    `e.before (m.before (r.before h))`.  This carries what the bytes embed to the object just after
    `evm_legalize`. -/
theorem slice3c_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {rr ri : Record} (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true) :
    (e.before (m.before (r.before h))).runtime.GlobalsRead (s.code "runtime") ∧
      (e.before (m.before (r.before h))).init.GlobalsRead (s.code "init") :=
  Early.globalsRead_before e (slice3b_globalsRead (m := m) (r := r) hp he)

end Fe.Sonatina.Stage3.Place
