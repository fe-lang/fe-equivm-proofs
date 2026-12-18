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

private theorem globalsRead_of_placeCheckWith {plan : String → SpillPlan} {s : Sidecar}
    {h : H.Object} {rr ri : Record} (hp : s.placeCheckWith plan h rr ri = true) :
    h.runtime.GlobalsRead (s.code "runtime") ∧ h.init.GlobalsRead (s.code "init") :=
  embedsGlobals_read (Sidecar.embedsGlobals_of_placeCheckWith hp)

private theorem deploy_runtime_with {plan : String → SpillPlan} {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hp : s.placeCheckWith plan h rr ri = true) {K : Nat}
    (hd : s.deployTail h = some K) {args : ByteArray} {I : ExecutionEnv} {w : World}
    {out : Outcome} (hI : I.code = s.code "init" ++ args) (hr : h.Deploy args I w out) :
    StopsWithTail (s.code "runtime") K out := by
  unfold Sidecar.deployTail at hd
  split at hd
  · next he =>
    obtain ⟨hd, -⟩ := Option.filter_eq_some_iff.mp hd
    obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read he
    unfold Sidecar.runtimeAt at hat
    cases hsym : s.runtimeSym with
    | none => rw [hsym] at hd; cases hd
    | some sym =>
      rw [hsym] at hat hd
      simp only [Option.bind_some] at hat hd
      simp only [Sidecar.placeCheckWith, Bool.and_eq_true] at hp
      have hsy := placeSec_symbols hp.1.2
      rw [asLowered_symbols] at hsy
      rw [hsy, Option.getD_some] at hat
      have := deploy_stop_data hd hat hr
      rwa [hI, hread] at this
  · cases hd

private theorem slice1_deploy_code_with {plan : String → SpillPlan} {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h rr ri = true) {K : Nat} (hd : s.deployTail h = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Deploy args I (World.init σ A feed) .ub ∨
        h.Deploy args I (World.init σ A feed) .exhausted) := by
  obtain ⟨_, hD⟩ := slice1_sound_with hv hc hp
  rcases hD σ σ₀ g A I args trivial hI ho hperm hcf with hex | ⟨feed, hreal, out, hout, hcase⟩
  · rcases hex with hex | hex <;> rw [hx] at hex <;> cases hex
  have hstop := deploy_runtime_with hp hd hI hout
  rcases hcase with rfl | rfl | ⟨r, rfl, hag⟩
  · exact .inr ⟨feed, hreal, .inl hout⟩
  · exact .inr ⟨feed, hreal, .inr hout⟩
  · left
    rcases r with e | ⟨d, w⟩
    · cases e with
      | stop d w =>
        obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he; exact hstop _ _ (.inr rfl)
      | revert => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | panic => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | _ => simp only [Agrees] at hag; rw [hx] at hag; cases hag
    · obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he; exact hstop _ _ (.inl rfl)

/-- Witness-passing Slice 3f: exact same refinement conclusion as `slice3f_sound`, parameterized
    by an explicit untrusted spill plan `plan` so neither `Check.checkWith` nor
    `Sidecar.placeCheckWith` runs `walkBlock` inside the kernel. -/
theorem slice3f_sound_with {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    RefinesOnH .P1 (s.code "runtime") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice1_sound_with hv hc hp
  have h1 := S13.check_sound (s.code "runtime") (s.code "init") he
  have h2 := Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre
  have h3 := Mem.check_sound (s.code "runtime") (s.code "init") hmem
  have h4 := Early.check_sound (s.code "runtime") (s.code "init") hearly
  have h5 := Early.Head.check_sound (s.code "runtime") (s.code "init") hhead
  have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
      (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
    Early.Head.globalsRead_before hhead
      (Early.globalsRead_before e
        (Mem.globalsRead_before m
          (Pre.globalsRead_before r
            (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
  have h6 := Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d
  have h7 := Select.check_sound hsel
  exact ⟨((((((hR.of_frame h1).of_frame h2).of_frame h3).of_frame h4).of_frame h5).of_frame h6).of_refines h7,
         (((((((hD.mono fun _ h => h.1).of_frame h1).of_frame h2).of_frame h3).of_frame h4).of_frame h5).of_frame h6).of_refines h7⟩

/-- Witness-passing `slice3f_deploy_code`. -/
theorem slice3f_deploy_code_with {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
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
  rcases slice1_deploy_code_with hv hc hp hd hI ho hperm hcf hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · have h1 := (S13.check_sound (s.code "runtime") (s.code "init") he).deploy_excuse hI hcf hcs hex ho
    have h2 := (Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre).deploy_excuse hI hcf hcs h1 ho
    have h3 := (Mem.check_sound (s.code "runtime") (s.code "init") hmem).deploy_excuse hI hcf hcs h2 ho
    have h4 := (Early.check_sound (s.code "runtime") (s.code "init") hearly).deploy_excuse hI hcf hcs h3 ho
    have h5 := (Early.Head.check_sound (s.code "runtime") (s.code "init") hhead).deploy_excuse hI hcf hcs h4 ho
    have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
        (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
      Early.Head.globalsRead_before hhead
        (Early.globalsRead_before e
          (Mem.globalsRead_before m
            (Pre.globalsRead_before r
              (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
    have h6 := (Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d).deploy_excuse hI hcf hcs h5 ho
    exact .inr ⟨feed, hreal, (Select.check_sound hsel).deploy_excuse h6⟩

/-- Witness-passing Slice 3f taking explicit `ObjRefinesQ` proofs for `Mem` and `Early`
    (supporting split witness-verified group passes without changing any capstone statement). -/
theorem slice3f_sound_with_refines {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init") (e.before (m.before (r.before h))) (m.before (r.before h)))
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    RefinesOnH .P1 (s.code "runtime") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice1_sound_with hv hc hp
  have h1 := S13.check_sound (s.code "runtime") (s.code "init") he
  have h2 := Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre
  have h5 := Early.Head.check_sound (s.code "runtime") (s.code "init") hhead
  have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
      (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
    Early.Head.globalsRead_before hhead
      (Early.globalsRead_before e
        (Mem.globalsRead_before m
          (Pre.globalsRead_before r
            (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
  have h6 := Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d
  have h7 := Select.check_sound hsel
  exact ⟨((((((hR.of_frame h1).of_frame h2).of_frame hmem).of_frame hearly).of_frame h5).of_frame h6).of_refines h7,
         (((((((hD.mono fun _ h => h.1).of_frame h1).of_frame h2).of_frame hmem).of_frame hearly).of_frame h5).of_frame h6).of_refines h7⟩

/-- Witness-passing `slice3f_deploy_code` taking explicit `ObjRefinesQ` proofs for `Mem` and `Early`. -/
theorem slice3f_deploy_code_with_refines {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init") (e.before (m.before (r.before h))) (m.before (r.before h)))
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
  rcases slice1_deploy_code_with hv hc hp hd hI ho hperm hcf hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · have h1 := (S13.check_sound (s.code "runtime") (s.code "init") he).deploy_excuse hI hcf hcs hex ho
    have h2 := (Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre).deploy_excuse hI hcf hcs h1 ho
    have h3 := hmem.deploy_excuse hI hcf hcs h2 ho
    have h4 := hearly.deploy_excuse hI hcf hcs h3 ho
    have h5 := (Early.Head.check_sound (s.code "runtime") (s.code "init") hhead).deploy_excuse hI hcf hcs h4 ho
    have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
        (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
      Early.Head.globalsRead_before hhead
        (Early.globalsRead_before e
          (Mem.globalsRead_before m
            (Pre.globalsRead_before r
              (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
    have h6 := (Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d).deploy_excuse hI hcf hcs h5 ho
    exact .inr ⟨feed, hreal, (Select.check_sound hsel).deploy_excuse h6⟩

/-- Witness-passing `slice3f_globalsRead`. -/
theorem slice3f_globalsRead_with {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {M : HModule} {ei er : String} {rr ri : Record}
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).runtime.GlobalsRead (s.code "runtime") ∧
      (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).init.GlobalsRead (s.code "init") :=
  Select.globalsRead_of_check hsel
    (Early.Front.globalsRead_before hfront
      (Early.Head.globalsRead_before hhead
        (Early.globalsRead_before e
          (Mem.globalsRead_before m
            (Pre.globalsRead_before r
              (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))))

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

/-- Witness-passing `slice3f_deployed`: exact same deployed-contract conclusion as
    `slice3f_deployed`, parameterized by an explicit untrusted spill plan `plan`. -/
theorem slice3f_deployed_with {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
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
  deployed_of (slice3f_sound_with hv hc hp he hpre hmem hearly hhead hfront hsel).1
    (slice3f_sound_with hv hc hp he hpre hmem hearly hhead hfront hsel).2 (Sidecar.deployTail_size hd) hI ho hperm hcf hcs hx
    (slice3f_deploy_code_with hv hc hp hd he hpre hmem hearly hhead hfront hsel hI ho hperm hcf hcs hx)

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

/-! ## Entry-preserving Slice 3f (`Sidecar.validateEntry`) -/

private theorem slice1_deploy_code_with_entry {plan : String → SpillPlan} {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hv : s.validateEntry = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h rr ri = true) {K : Nat} (hd : s.deployTail h = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Deploy args I (World.init σ A feed) .ub ∨
        h.Deploy args I (World.init σ A feed) .exhausted) := by
  obtain ⟨_, hD⟩ := slice1_sound_with_entry hv hc hp
  rcases hD σ σ₀ g A I args trivial hI ho hperm hcf with hex | ⟨feed, hreal, out, hout, hcase⟩
  · rcases hex with hex | hex <;> rw [hx] at hex <;> cases hex
  have hstop := deploy_runtime_with hp hd hI hout
  rcases hcase with rfl | rfl | ⟨r, rfl, hag⟩
  · exact .inr ⟨feed, hreal, .inl hout⟩
  · exact .inr ⟨feed, hreal, .inr hout⟩
  · left
    rcases r with e | ⟨d, w⟩
    · cases e with
      | stop d w =>
        obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he; exact hstop _ _ (.inr rfl)
      | revert => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | panic => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | _ => simp only [Agrees] at hag; rw [hx] at hag; cases hag
    · obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he; exact hstop _ _ (.inl rfl)

theorem slice3f_sound_with_refines_entry {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validateEntry = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init") (e.before (m.before (r.before h))) (m.before (r.before h)))
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M ei er (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    RefinesOnH .P1 (s.code "runtime") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (Object.ofModule M ei er (f.before (d.before (e.before (m.before (r.before h))))).init.symbols (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice1_sound_with_entry hv hc hp
  have h1 := S13.check_sound (s.code "runtime") (s.code "init") he
  have h2 := Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre
  have h5 := Early.Head.check_sound (s.code "runtime") (s.code "init") hhead
  have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
      (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
    Early.Head.globalsRead_before hhead
      (Early.globalsRead_before e
        (Mem.globalsRead_before m
          (Pre.globalsRead_before r
            (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
  have h6 := Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d
  have h7 := Select.check_sound hsel
  exact ⟨((((((hR.of_frame h1).of_frame h2).of_frame hmem).of_frame hearly).of_frame h5).of_frame h6).of_refines h7,
         (((((((hD.mono fun _ h => h.1).of_frame h1).of_frame h2).of_frame hmem).of_frame hearly).of_frame h5).of_frame h6).of_refines h7⟩

theorem slice3f_deploy_code_with_refines_entry {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {M : HModule} {ei er : String}
    (hv : s.validateEntry = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init") (e.before (m.before (r.before h))) (m.before (r.before h)))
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
  rcases slice1_deploy_code_with_entry hv hc hp hd hI ho hperm hcf hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · have h1 := (S13.check_sound (s.code "runtime") (s.code "init") he).deploy_excuse hI hcf hcs hex ho
    have h2 := (Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre).deploy_excuse hI hcf hcs h1 ho
    have h3 := hmem.deploy_excuse hI hcf hcs h2 ho
    have h4 := hearly.deploy_excuse hI hcf hcs h3 ho
    have h5 := (Early.Head.check_sound (s.code "runtime") (s.code "init") hhead).deploy_excuse hI hcf hcs h4 ho
    have hgr_d : (d.before (e.before (m.before (r.before h)))).runtime.GlobalsRead (s.code "runtime") ∧
        (d.before (e.before (m.before (r.before h)))).init.GlobalsRead (s.code "init") :=
      Early.Head.globalsRead_before hhead
        (Early.globalsRead_before e
          (Mem.globalsRead_before m
            (Pre.globalsRead_before r
              (S13.globalsRead_of_check he (globalsRead_of_placeCheckWith hp)))))
    have h6 := (Early.Front.check_sound (s.code "runtime") (s.code "init") hfront hgr_d).deploy_excuse hI hcf hcs h5 ho
    exact .inr ⟨feed, hreal, (Select.check_sound hsel).deploy_excuse h6⟩

end Fe.Sonatina.Stage3.Place
