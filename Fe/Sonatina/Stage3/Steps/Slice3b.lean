import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.Slice3a

/-!
# Slice 3b: the memory legalization

`slice3a_sound` takes the bytes to the handover object `r.before h` before `fold_fresh`.  The
sidecar's record of the four steps of the memory legalization (`Mem.Rec`, `Mem.lean`) gives the
object `m.before (r.before h)` before it; `Mem.check m (r.before h)` accepts `legalize_edge_split`
when `S13.checkUpdate` does (each function it lists is the function after it or its edge split), the
composite step (`mem_legalize` with its statement cleanup) when `MemLeg.checkUpdate` does (tier 2b),
the `mem_cfg_cleanup` steps when `Tunnel.checkUpdate` does (each function they list is the function
after them or has empty `jump` blocks removed), and `raw_memory_cleanup` only when it changed nothing,
so that its object is the one after it (`Pre.Changed.before_of_isEmpty`); `slice3b_sound` is
`slice3a_sound` for the object before them.
Each step has its own soundness lemma, `checkX h c = true → ObjRefines (c.before h) h` for the
object `h` after the step; `check_sound` chains them, so that the theorems keep their statements
when a step gets a checker.

As in Slice 3a, nothing ties `m`, `r` and `h` to the compiler's IR (they are what the trusted
reader builds from the sidecar, `S13.objectsOf`) until the steps are checked.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

namespace Mem

theorem checkLegalizeEdgeSplit_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkLegalizeEdgeSplit h c = true) : ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact S13.checkUpdate_sound hc

theorem checkMemLegalize_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkMemLegalize h c = true) : ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact MemLegTunnel.checkUpdate_sound hc

theorem checkMemCfgCleanup_sound {h : H.Object} {c : Pre.Changed}
    (hc : checkMemCfgCleanup h c = true) : ObjRefines (c.before h) h := by
  rw [Pre.Changed.before_eq]
  exact Tunnel.checkUpdate_sound hc

/-- An accepted record is a step: every run of `h₀`'s runtime and constructor, `h₀` being the object
    before `fold_fresh`, is matched by a run of the object before the memory legalization. -/
theorem check_sound (rc ic : ByteArray) {m : Rec} {h₀ : H.Object} (hc : check m h₀ = true) :
    ObjRefinesQ rc ic (m.before h₀) h₀ := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
  exact (checkLegalizeEdgeSplit_sound h₁).toQ.trans
    ((checkMemLegalize_sound h₂).toQ.trans
      ((checkMemCfgCleanup_sound h₃).toQ.trans (Group.check_sound rc ic h₄)))

/-- A record with no step leaves the object as it was: the object before the memory legalization is
    the one before `fold_fresh`. -/
theorem Rec.before_of_isEmpty {m : Rec} (hm : m.isEmpty = true) (h₀ : H.Object) :
    m.before h₀ = h₀ := by
  simp only [Rec.isEmpty, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hm
  simp only [Rec.before, Pre.Changed.before_of_isEmpty h₁, Pre.Changed.before_of_isEmpty h₂,
    Pre.Changed.before_of_isEmpty h₃, Group.before_of_allEmpty h₄]

/-- The code reads each global of `h₀`'s sections at its symbol, so it does those of `m.before h₀`:
    putting functions back keeps the globals, struct types and symbols (the three things
    `GlobalsRead` reads), whatever the record is. -/
theorem globalsRead_before (m : Rec) {h₀ : H.Object} {rc ic : ByteArray}
    (hr : h₀.runtime.GlobalsRead rc ∧ h₀.init.GlobalsRead ic) :
    (m.before h₀).runtime.GlobalsRead rc ∧ (m.before h₀).init.GlobalsRead ic :=
  Group.globalsRead_before m.rawMemoryCleanup (h := h₀) hr

end Mem

/-- Slice 3b: the bytes refine the handover object `m.before (r.before h)` before the compiler's
    memory legalization, when `slice3a_sound`'s hypotheses hold and each of the four steps of the
    legalization is accepted (`Mem.check m (r.before h)`). -/
theorem slice3b_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true) :
    RefinesOnH .P1 (s.code "runtime") (m.before (r.before h)) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") (m.before (r.before h)) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3a_sound hv hc hp he hpre
  have hm := Mem.check_sound (s.code "runtime") (s.code "init") hmem
  exact ⟨hR.of_frame hm, hD.of_frame hm⟩

/-- `slice3a_deploy_code` for the object `m.before (r.before h)` before the memory legalization: a
    deployment by the init bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless, under
    the call's real feed, that object's init section has a run that is `ub` or `exhausted`. -/
theorem slice3b_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec}
    {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((m.before (r.before h)).Deploy args I (World.init σ A feed) .ub ∨
        (m.before (r.before h)).Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice3a_deploy_code hv hc hp hd he hpre hI ho hperm hcf hcs hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (Mem.check_sound (s.code "runtime") (s.code "init") hmem).deploy_excuse hI hcf hcs hex ho⟩

/-- An accepted edge split: the code reads each global of the sections of `h'` at its symbol (`placeCheck`
    has `embedsGlobals`), so it does those of `h`, of `r.before h` and of `m.before (r.before h)`.  This
    carries what the bytes embed to the object before the memory legalization. -/
theorem slice3b_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec}
    {rr ri : Record} (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true) :
    (m.before (r.before h)).runtime.GlobalsRead (s.code "runtime") ∧
      (m.before (r.before h)).init.GlobalsRead (s.code "init") :=
  Mem.globalsRead_before m (slice3a_globalsRead (r := r) hp he)

end Fe.Sonatina.Stage3.Place
