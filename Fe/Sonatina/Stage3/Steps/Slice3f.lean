import Fe.Sonatina.Stage3.Steps.Select
import Fe.Sonatina.Stage3.Steps.Slice3e

/-!
# Slice 3f: the module `ir` (`s3/select`)

`slice3e_sound` takes the bytes to the object `B := f.before (d.before (e.before (m.before (r.before h))))`, whose
sections hold the functions right after the compiler's section selection (`lowered`) and the declarations of
`start_decls`.  `Select.check M ei er B = true` says each section of `B` is a selection from the module `M` (the sidecar's
`ir`, read by `SelectRead.moduleOf`) for the entries `ei` and `er` of its `object` declaration, and then the bytes refine
`H.Object.ofModule M ei er B.init.symbols B.runtime.symbols`: the object the module denotes (`H/OfModule.lean`), whose
sections hold all of `M`'s functions, with the symbol tables of the sidecar.  The object is built from the module alone
and the symbol tables.  `slice3c_*`, `slice3d_*`, `slice3e_*` and their capstones are unchanged.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Slice 3f: the bytes refine the object the handover module `M` denotes, when `slice3e_sound`'s hypotheses hold and each
    section of the object `B` just before `constref_specialize` is a selection from `M` for the entries `ei` and `er`
    (`Select.check M ei er B`). -/
theorem slice3f_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    RefinesOnH .P1 (s.code "runtime") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3e_sound hv hc hp he hpre hmem hearly hhead hfront
  have hm := Select.check_sound hsel
  exact ⟨hR.of_refines hm, hD.of_refines hm⟩

/-- `slice3e_deploy_code` for the object the module denotes: a deployment by the init bytes that succeeds returns the
    runtime bytes followed by `K` bytes as the code, unless, under the call's real feed, that object's init section has a run that is `ub` or
    `exhausted`. -/
theorem slice3f_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice3e_deploy_code hv hc hp hd he hpre hmem hearly hhead hfront hI ho hperm hcf hcs hx with
    hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Select.check_sound hsel).deploy_excuse hex⟩

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of the object the module denotes:
    through `slice3e_globalsRead`, then `Select.globalsRead_of_check` (the module's globals, struct types and the
    symbols are those of the selection). -/
theorem slice3f_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {M : HModule} {ei er : String} {rr ri : Record}
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).runtime.GlobalsRead (s.code "runtime") ∧
      (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).init.GlobalsRead (s.code "init") :=
  Select.globalsRead_of_check hsel (slice3e_globalsRead hp he hhead hfront)

end Fe.Sonatina.Stage3.Place
