import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.Slice3d

/-!
# Slice 3e: the passes `constref_specialize` to `obj_lower` (`s3/early5`, `s3/front1`)

`slice3d_sound` takes the bytes to the object `d.before (e.before (m.before (r.before h)))` just before `expand_abi`.
The sidecar's record of the thirteen passes before it (`Early.Front.Rec`, `EarlyFront.lean`: the six of the constref group,
`const_data`, `object_combine`, `obj_out_param`, `obj_byval_abi`, `obj_abi_elide`, `obj_load_store`, `obj_lower`) gives
the object `f.before (d.before (…))` just before `constref_specialize`: its functions are the sidecar's `lowered`
texts, the functions of the section right after its selection, and its declarations are `start_decls` (the reader
checks it when every step is read: `S13.checkFuncsOf`, `S13.checkFrontEnd`).  `Early.Front.check f (d.before (…)) = true`
accepts the thirteen when each step's checker does: the checkers of the constref group, `ConstData.check` for `const_data`,
`ObjByval.checkUpdate` for `obj_byval_abi`, `ObjLower.checkUpdate` for `obj_lower` and the empty one for the rest (a pass
that listed a function is refused).  `slice3e_sound` is `slice3d_sound` with that hypothesis (the runtime bytes' size, which
`ConstData.check_sound` asks, comes from `checkSpills`); `slice3c_*`, `slice3d_*` and their capstones are unchanged.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Slice 3e: the bytes refine the handover object `f.before (d.before (e.before (m.before (r.before h))))` just before
    the compiler's `constref_specialize`, the functions right after the section's selection, when `slice3d_sound`'s
    hypotheses hold and each of the thirteen passes before them is accepted
    (`Early.Front.check f (d.before (e.before (m.before (r.before h))))`). -/
theorem slice3e_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true) :
    RefinesOnH .P1 (s.code "runtime") (f.before (d.before (e.before (m.before (r.before h))))) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (f.before (d.before (e.before (m.before (r.before h)))))
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3d_sound hv hc hp he hpre hmem hearly hhead
  have hm := Early.Front.check_sound (s.code "runtime") (s.code "init") (Fe.Sonatina.Check.checkSpills_code_lt hc).1 hfront
    (slice3d_globalsRead (m := m) (r := r) (e := e) (d := d) hp he hhead)
  exact ⟨hR.of_frame hm, hD.of_frame hm⟩

/-- `slice3d_deploy_code` for the object `f.before (d.before (e.before (m.before (r.before h))))` just before
    `constref_specialize`: a deployment by the init bytes that succeeds returns the runtime bytes as the code,
    unless, under the call's real feed, that object's init section has a run that is `ub` or `exhausted`. -/
theorem slice3e_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (hd : s.deployCheck h' = true)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    code = s.code "runtime" ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((f.before (d.before (e.before (m.before (r.before h))))).Deploy args I (World.init σ A feed) .ub ∨
        (f.before (d.before (e.before (m.before (r.before h))))).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice3d_deploy_code hv hc hp hd he hpre hmem hearly hhead hI ho hperm hcf hcs hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Early.Front.check_sound (s.code "runtime") (s.code "init") (Fe.Sonatina.Check.checkSpills_code_lt hc).1 hfront
    (slice3d_globalsRead (m := m) (r := r) (e := e) (d := d) hp he hhead)).deploy_excuse hI hcf hcs hex⟩

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of the object just before
    `constref_specialize`: through `slice3d_globalsRead`, then the eight steps (`Early.Front.globalsRead_before`: the
    declarations before `const_data` and `obj_lower` agree with the section's on the globals, which their checkers
    assert). -/
theorem slice3e_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} (hp : s.placeCheck h' rr ri = true)
    (he : S13.check h h' = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true) :
    (f.before (d.before (e.before (m.before (r.before h))))).runtime.GlobalsRead (s.code "runtime") ∧
      (f.before (d.before (e.before (m.before (r.before h))))).init.GlobalsRead (s.code "init") :=
  Early.Front.globalsRead_before hfront
    (slice3d_globalsRead (m := m) (r := r) (e := e) (d := d) hp he hhead)

end Fe.Sonatina.Stage3.Place
