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

`slice3f_deployed` joins the two halves with the deployed code (`deployed_of`): when a deployment by the init bytes
succeeds, the code it installs is the runtime bytes followed by the `K` bytes `Sidecar.deployTail` accepts (a
contract's immutable fields), and every later call of that code is refined by the same object's runtime section.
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

/-- The two halves of the bytes' theorem and the deployed code joined: when a deployment by the creation bytes `ic`
    succeeds with the code `code`, some run of the object's constructor under the call's real feed is `ub` or
    `exhausted`, or ends as the bytes do, `code` is the runtime bytes `rc` followed by `K` bytes, and every call of an
    account whose code is `code` is refined by the same object's runtime section. -/
theorem deployed_of {rc ic : ByteArray} {top : H.Object} {K : Nat}
    (hR : RefinesOnH .P1 rc top CalldataFits)
    (hD : RefinesDeployH .P1 ic top (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I))
    (hsz : rc.size + K < 2 ^ 256)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = ic ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I)
    (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code))
    (hcode : (∃ tail, code = rc ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (top.Deploy args I (World.init σ A feed) .ub ∨ top.Deploy args I (World.init σ A feed) .exhausted)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, top.Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = rc ++ tail ∧ tail.size = K) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1 top σ₁ σ₁₀ g₁ A₁ I₁) := by
  rcases hcode with ⟨tail, hc, ht⟩ | ⟨feed, hreal, hx' | hx'⟩
  · rcases hD σ σ₀ g A I args trivial hI ho hperm ⟨hcf, hcs⟩ with hex | ⟨feed, hreal, out, hout, hcase⟩
    · rcases hex with hex | hex <;> rw [hx] at hex <;> cases hex
    refine ⟨feed, hreal, out, hout, ?_⟩
    rcases hcase with h | h | ⟨r, hr, hag⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨⟨r, hr, hag⟩, ⟨tail, hc, ht⟩, fun σ₁ σ₁₀ g₁ A₁ I₁ hI₁ ho₁ hcf₁ => ?_⟩)
      refine hR σ₁ σ₁₀ g₁ A₁ I₁ tail (hI₁.trans hc) ?_ ho₁ hcf₁
      rw [hI₁, hc, ByteArray.size_append, ht]
      exact hsz
  · exact ⟨feed, hreal, .ub, hx', .inl rfl⟩
  · exact ⟨feed, hreal, .exhausted, hx', .inr (.inl rfl)⟩

/-- **The deployed contract** (`s4/immutables/DESIGN.md` §4.2): under `slice3f_sound`'s hypotheses and the deployment
    check (`Sidecar.deployTail`, `K` the bytes the constructor appends, its immutable fields), when a deployment by the
    init bytes succeeds with the code `code`, then under the call's real feed the constructor of the object the module
    `M` denotes has a run that is `ub` or `exhausted`, or one that ends as the bytes do, `code` is the runtime bytes
    followed by `K` bytes, and every call of an account whose code is `code` runs out of gas or stack or is matched by a
    run of the same object's runtime section, whose code reads see those `K` bytes.  `K = 0` is a contract with no
    immutable fields.  The creation wrapper (the size limit, `0xEF`) stays outside: the statement is about the code `Ξ`
    returns. -/
theorem slice3f_deployed {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true)
    {K : Nat} (hd : s.deployTail h' = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1 (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) σ₁ σ₁₀ g₁ A₁ I₁) :=
  deployed_of (slice3f_sound hv hc hp he hpre hmem hearly hhead hfront hsel).1
    (slice3f_sound hv hc hp he hpre hmem hearly hhead hfront hsel).2 (Sidecar.deployTail_size hd) hI ho hperm hcf hcs hx
    (slice3f_deploy_code hv hc hp hd he hpre hmem hearly hhead hfront hsel hI ho hperm hcf hcs hx)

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
