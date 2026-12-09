import Fe.Sonatina.Stage3.Place.SidecarCheck
import Fe.Sonatina.Stage3.Place.Sound
import Fe.Sonatina.H.Compose
import Fe.Sonatina.Steps.Machine

/-!
# Slice 1 for a sidecar (PLAN §0)

`Sidecar.placeCheck s h rr ri` checks both sections of the handover object `h` against the
sidecar as lowering made it (`s.asLowered`): S14 (`check`) of each section's source against its
lowered machine module, under its entry free pointer and the placement record (`rr` for the
runtime, `ri` for the init section), and that H's section has the sidecar's symbols and entry,
so that H's `sym_addr`/`sym_size` and the machine's agree and both run the same function, and
that its module declares the fixed memory limit 0 (`evm_fixed_memory_limit = 0x0`): H has no
fixed region, every access of nonzero length through an integer address is `ub`, which is
Sonatina's E2 for that limit and for no other, so a module that declares another limit or none
is rejected.
And that both sections' bytes hold each global's initializer where the section's symbol table puts it
(`Sidecar.embedsGlobals`, `Globals.lean`), so that `placeCheck` alone gives the code reads of H's
`evm_code_copy` and `evm_code_load` of a global (`globalsRead_of_placeCheck`).
`place_sidecar_sound`: the lowered model then implements `h` under H; `slice1_sound`
(`SpillJoin.lean`) composes it with the spill links and the byte checker: the bytes refine `h`.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum

/-- The link between section `name`'s spill plan and its placement record `rec` against `hs`: a
    section without memory spills has none to link; else the spill plan, over the machine IR the
    plan is for (`s.machineOf name`), agrees with the record's reserves and footprints
    (`fpClosed`, `spillPlanOk`). -/
def spillLinkSec (s : Sidecar) (hs : HSection) (name : String) (rec : Record) : Bool :=
  s.secNoSpills name ||
    (fpClosed (s.machineOf name) (resTable hs rec) (slotTable hs rec) (fpTable hs rec) &&
      spillPlanOk ((s.plans.lookup name).getD []) (s.machineOf name) (resTable hs rec)
        (slotTable hs rec) (fpTable hs rec))

/-- Slice 1's check of a sidecar against the handover object `h`, with the placement records
    of its runtime and init sections: S14 of each section against its lowered machine IR, the
    link between its spill plan and its record, and the sections' bytes holding each global's
    initializer (`embedsGlobals`). -/
def _root_.Fe.Sonatina.Sidecar.placeCheck (s : Sidecar) (h : H.Object) (rr ri : Record) : Bool :=
  (placeSec s.asLowered h.runtime "runtime" rr && placeSec s.asLowered h.init "init" ri) &&
    (spillLinkSec s h.runtime "runtime" rr && spillLinkSec s h.init "init" ri && s.embedsGlobals h)

theorem spillLinkSec_implies_with {s : Sidecar} {hs : HSection} {name : String} {rec : Record}
    (h : spillLinkSec s hs name rec = true) : spillLinkSecWith (s.spillPlan name) s hs name rec = true := by
  unfold spillLinkSec at h
  unfold spillLinkSecWith
  rcases Bool.or_eq_true_iff.mp h with hns | hok
  · rw [spillPlan_eq_nil_of_sec hns]; rfl
  · rw [Sidecar.plans_lookup] at hok
    exact Bool.or_eq_true_iff.mpr (.inr hok)

theorem _root_.Fe.Sonatina.Sidecar.placeCheck_implies_with {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hp : s.placeCheck h rr ri = true) :
    s.placeCheckWith s.spillPlan h rr ri = true := by
  simp only [Sidecar.placeCheck, Sidecar.placeCheckWith, Bool.and_eq_true] at hp ⊢
  exact ⟨hp.1, ⟨spillLinkSec_implies_with hp.2.1.1, spillLinkSec_implies_with hp.2.1.2⟩, hp.2.2⟩

/-- `placeCheckWith` has `embedsGlobals`. -/
theorem _root_.Fe.Sonatina.Sidecar.embedsGlobals_of_placeCheckWith {plan : String → SpillPlan}
    {s : Sidecar} {h : H.Object} {rr ri : Record} (hp : s.placeCheckWith plan h rr ri = true) :
    s.embedsGlobals h = true := by
  simp only [Sidecar.placeCheckWith, Bool.and_eq_true] at hp
  exact hp.2.2

/-- A sidecar whose sections have no memory spills passes `placeCheck` when both pass S14 and the
    bytes embed the globals. -/
theorem _root_.Fe.Sonatina.Sidecar.placeCheck_intro {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hr : placeSec s.asLowered h.runtime "runtime" rr = true)
    (hi : placeSec s.asLowered h.init "init" ri = true)
    (hlr : s.secNoSpills "runtime" = true) (hli : s.secNoSpills "init" = true)
    (hg : s.embedsGlobals h = true) :
    s.placeCheck h rr ri = true := by
  simp only [Sidecar.placeCheck, spillLinkSec, hlr, hli, hr, hi, hg, Bool.true_or, Bool.and_self]

/-- `placeCheck` has `embedsGlobals`. -/
theorem _root_.Fe.Sonatina.Sidecar.embedsGlobals_of_placeCheck {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hp : s.placeCheck h rr ri = true) : s.embedsGlobals h = true := by
  simp only [Sidecar.placeCheck, Bool.and_eq_true] at hp
  exact hp.2.2

/-- A section `placeSec` accepts runs as `runLowered` of a module S14 accepts. -/
theorem placeSec_run {t : Sidecar} {hs : HSection} {name : String} {rec : Record}
    (hp : placeSec t hs name rec = true) :
    ∃ low efp symbols entry, check hs low efp rec = true ∧ symbols = hs.symbols ∧
      entry = hs.entry ∧ t.runSection name .machine = runLowered low efp symbols entry := by
  unfold placeSec at hp
  split at hp
  · cases hp
  · next obj hobj =>
    split at hp
    · cases hp
    · next sec hsec =>
      split at hp
      · cases hp
      · next code hcode =>
        split at hp
        · cases hp
        · next l hl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨⟨⟨hc, hsym⟩, hen⟩, -⟩ := hp
          refine ⟨l.machine, l.entryFreePtr, code.symbols, sec.entry, hc, hsym.symm, hen.symm, ?_⟩
          simp only [Sidecar.runSection, Sidecar.runSectionWith, hobj, hsec, hcode,
            Sidecar.moduleAt, hl, Option.map_some, Option.bind_some]
          rfl

/-- The lowered model of a sidecar `placeCheckWith` accepts implements the handover object under H,
    given S14 for one section. -/
theorem place_sidecar_sound_with_of (hL : PlaceLowerSound) {plan : String → SpillPlan}
    {s : Sidecar} {h : H.Object} {rr ri : Record} (hp : s.placeCheckWith plan h rr ri = true) :
    ImplementsH h (s.asLowered.model .machine) CalldataFits ∧
      ImplementsDeployH h (s.asLowered.model .machine) (s.code "init") .empty (fun _ => True)
        CalldataFits := by
  simp only [Sidecar.placeCheckWith, Bool.and_eq_true] at hp
  obtain ⟨lr, er, sr, nr, hcr, hsr, hnr, hrun⟩ := placeSec_run hp.1.1
  obtain ⟨li, ei, si, ni, hci, hsi, hni, hini⟩ := placeSec_run hp.1.2
  have hfits : ∀ I : ExecutionEnv, CalldataFits I → I.calldata.size < 2 ^ 256 := fun I hI =>
    lt_of_lt_of_le hI (by norm_num)
  refine ⟨fun I σ A feed r _ hI hr => ?_, fun I σ A feed args r _ _ _ _ hI hr => ?_⟩
  · have hr' : (runLowered lr er sr nr).exec I (World.init σ A feed) = some r := by
      rw [← hrun]; exact hr
    exact hL hcr hsr hnr I σ A feed r (hfits I hI) hr'
  · have hm : (s.asLowered.model .machine).init args = runLowered li ei si ni := hini
    rw [hm] at hr
    rcases exec_bind_some hr with ⟨ex, h1, rfl⟩ | ⟨v, w', h1, -⟩
    · exact hL hci hsi hni I σ A feed _ (hfits I hI) h1
    · rw [← hm] at h1
      exact absurd h1 (Fe.Sonatina.Check.runSectionWith_not_ok s.asLowered "init" .machine
        (fun m => (m, .none)) I _ v w')

/-- The lowered model of a sidecar `placeCheck` accepts implements the handover object under H,
    given S14 for one section. -/
theorem place_sidecar_sound_of (hL : PlaceLowerSound) {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hp : s.placeCheck h rr ri = true) :
    ImplementsH h (s.asLowered.model .machine) CalldataFits ∧
      ImplementsDeployH h (s.asLowered.model .machine) (s.code "init") .empty (fun _ => True)
        CalldataFits :=
  place_sidecar_sound_with_of hL (Sidecar.placeCheck_implies_with hp)

/-- The lowered model of a sidecar `placeCheck` accepts implements the handover object under H
    (PLAN §0). -/
theorem place_sidecar_sound {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hp : s.placeCheck h rr ri = true) :
    ImplementsH h (s.asLowered.model .machine) CalldataFits ∧
      ImplementsDeployH h (s.asLowered.model .machine) (s.code "init") .empty (fun _ => True)
        CalldataFits :=
  place_sidecar_sound_of (fun hc hsym hentry => place_lower_sound hc hsym hentry) hp

end Fe.Sonatina.Stage3.Place
