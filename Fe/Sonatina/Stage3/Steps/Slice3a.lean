import Fe.Sonatina.Stage3.Steps.Pre
import Fe.Sonatina.Stage3.Steps.S13

/-!
# Slice 3a: the four passes before the edge split

`slice2_sound` takes the bytes to the handover object `h` before the last edge split.  The
sidecar's record of the four earlier passes (`Pre.Rec`, `Pre.lean`) gives the object `r.before h`
before `fold_fresh`; `Pre.check r h` accepts `fold_fresh` and `unit_erasure` only when they changed nothing,
so that their object is the one after them (`Pre.Changed.before_of_isEmpty`), `keccak_words` when
`S11a.checkUpdate` accepts it and `promote_mallocs` when `S11b.checkUpdate` accepts it; `slice3a_sound` is
`slice2_sound` for the object before them.  Each pass has its own
soundness lemma, `checkX h c = true → ObjRefines (c.before h) h` for the object `h` after the pass,
the shape a pass with a real checker proves in its place; `check_sound` chains them, so that the
theorems keep their statements when a pass gets one.

As in Slice 2a, nothing ties `r` and `h` to the compiler's IR (they are what the trusted reader
builds from the sidecar, `S13.objectsOf`) until a later slice checks those passes.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

namespace Pre

/-- A pass that changed nothing leaves the object as it was: the object before it is the object
    after it. -/
theorem Changed.before_of_isEmpty {c : Changed} (hc : c.isEmpty = true) (h : H.Object) :
    c.before h = h := by
  simp only [Changed.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at hc
  simp [Changed.before_eq, hc.1, hc.2]

theorem checkFoldFresh_sound {h : H.Object} {c : Changed} (hc : checkFoldFresh h c = true) :
    ObjRefines (c.before h) h := by
  rw [Changed.before_of_isEmpty hc]
  exact ObjRefines.refl h

theorem checkKeccakWords_sound {h : H.Object} {c : Changed} (hc : checkKeccakWords h c = true) :
    ObjRefines (c.before h) h := by
  rw [Changed.before_eq]
  exact S11a.checkUpdate_sound hc

theorem checkPromoteMallocs_sound {h : H.Object} {c : Changed}
    (hc : checkPromoteMallocs h c = true) : ObjRefines (c.before h) h := by
  rw [Changed.before_eq]
  exact S11b.checkUpdate_sound hc

theorem checkUnitErasure_sound {h : H.Object} {c : Changed} (hc : checkUnitErasure h c = true) :
    ObjRefines (c.before h) h := by
  rw [Changed.before_of_isEmpty hc]
  exact ObjRefines.refl h

/-- An accepted record is a step: every run of `h`'s runtime and constructor, `h` being the object
    before the edge split, is matched by a run of the object before `fold_fresh`. -/
theorem check_sound (rc ic : ByteArray) {r : Rec} {h : H.Object} (hc : check r h = true) :
    ObjRefinesQ rc ic (r.before h) h := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
  exact (checkFoldFresh_sound h₁).toIf.trans ((checkKeccakWords_sound h₂).toIf.trans
    ((checkPromoteMallocs_sound h₃).toIf.trans (checkUnitErasure_sound h₄).toIf))

/-- A record with no step leaves the object as it was: the object before `fold_fresh` is the one
    before the edge split. -/
theorem Rec.before_of_isEmpty {r : Rec} (hr : r.isEmpty = true) (h : H.Object) :
    r.before h = h := by
  simp only [Rec.isEmpty, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hr
  simp only [Rec.before, Changed.before_of_isEmpty h₁, Changed.before_of_isEmpty h₂,
    Changed.before_of_isEmpty h₃, Changed.before_of_isEmpty h₄]

/-- The code reads each global of `h`'s sections at its symbol, so it does those of `r.before h`:
    putting functions back keeps the globals, struct types and symbols (the three things
    `GlobalsRead` reads), whatever the record is. -/
theorem globalsRead_before (r : Rec) {h : H.Object} {rc ic : ByteArray}
    (hr : h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic) :
    (r.before h).runtime.GlobalsRead rc ∧ (r.before h).init.GlobalsRead ic := hr

end Pre

/-- Slice 3a: the bytes refine the handover object `r.before h` before the compiler's `fold_fresh`,
    when they refine the one `h'` after the last edge split (`slice1_sound`'s three checks), `h'`
    is an edge split of `h` (`S13.check`) and each of the four passes between is accepted
    (`Pre.check r h`). -/
theorem slice3a_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) :
    RefinesOnH .P1 (s.code "runtime") (r.before h) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (r.before h) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice2_sound hv hc hp he
  have hr := Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre
  exact ⟨hR.of_frame hr, hD.of_frame hr⟩

/-- `slice2_deploy_code` for the object `r.before h` before `fold_fresh`: a deployment by the init
    bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless, under the call's real feed,
    that object's init section has a run that is `ub` or `exhausted`. -/
theorem slice3a_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((r.before h).Deploy args I (World.init σ A feed) .ub ∨
        (r.before h).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice2_deploy_code hv hc hp hd he hI ho hperm hcf hcs hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Pre.check_sound (s.code "runtime") (s.code "init") (h := h) hpre).deploy_excuse hI hcf hcs hex⟩

/-- An accepted edge split: the code reads each global of the sections of `h'` at its symbol (`placeCheck`
    has `embedsGlobals`: `globalsRead_of_placeCheck`), so it does those of `h` (`S13.globalsRead_of_check`)
    and of `r.before h`.  This carries what the bytes embed to the object before `fold_fresh`. -/
theorem slice3a_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {rr ri : Record}
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true) :
    (r.before h).runtime.GlobalsRead (s.code "runtime") ∧
      (r.before h).init.GlobalsRead (s.code "init") :=
  Pre.globalsRead_before r (S13.globalsRead_of_check he (globalsRead_of_placeCheck hp))

end Fe.Sonatina.Stage3.Place
