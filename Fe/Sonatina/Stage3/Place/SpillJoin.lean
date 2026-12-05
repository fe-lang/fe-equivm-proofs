import Fe.Sonatina.Stage3.Place.Sidecar
import Fe.Sonatina.Stage3.Place.SpillFn
import Fe.Sonatina.Steps.SpillValidate
import Fe.Sonatina.SpillBridge
import Fe.Sonatina.H.NoPanic

/-!
# The spilled model implements the handover object (S-4) and the join

The sidecar's spilled model runs its machine IR with the spills its plan names
(`Sidecar.spilledModel`).  For a section with spills, its run is related to H's by the four links:

- S-1 (`spilled_run_execSp`): the instrumented run is an `ExecSp` run of the machine IR, or
  `ExecSp` has a run that ends in the panic `spillClobbered`;
- S-2 (`validate_execSp`): an `ExecSp` run of the machine IR is one of the module right after
  lowering, with the same result or the panic;
- S-3 (`place_lower_sound_spills`): an `ExecSp` run of the lowered module is matched by a run of
  H, a panic by H's `ub`;
- the panic is no result of H (`Object.runtime_noPanic`), so a panic of the instrumented run is
  matched by an H run that is `ub` or `exhausted`.

A section whose plan names no reserve word (no spills, or spills to registers only) is run by the
machine IR itself: its run is the lowered module's by
`machine_implementsP_same`, and H's by `place_lower_sound`.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- A machine-level run of a section that ends is its prologue, the free-pointer store, and then
    the entry function's run, which ends in an exit (the section's entry never returns). -/
theorem runSectionWith_ends {s : Sidecar} {name : String} {prep : Module → Module × Guard}
    {I : ExecutionEnv} {w : World} {r : Except (Exit World) (ByteArray × World)}
    (h : (s.runSectionWith name .machine prep).exec I w = some r) :
    ∃ obj sec code low, s.objects.find? (·.name == s.object) = some obj ∧
      obj.sections.find? (·.name == name) = some sec ∧ s.section? name = some code ∧
      code.lowering = some low ∧
      ∃ w₁, (match low.entryFreePtr with
          | some ptr => mstore (UInt256.ofNat 0x40) (UInt256.ofNat ptr)
          | none => pure () : FeM Unit).exec I w = some (.ok ((), w₁)) ∧
        ∃ e, r = .error e ∧
          (runFuncG (prep low.machine).2 (prep low.machine).1
            ⟨(code.symbols.lookup ·), low.machine.fixedEnd, low.machine.structs⟩ [] sec.entry []).exec
              I w₁ = some (.error e) := by
  unfold Sidecar.runSectionWith at h
  obtain ⟨obj, hobj⟩ : ∃ obj, s.objects.find? (·.name == s.object) = some obj := by
    cases hx : s.objects.find? (·.name == s.object) with
    | none => simp [hx, stuck] at h
    | some obj => exact ⟨obj, rfl⟩
  obtain ⟨sec, hsec⟩ : ∃ sec, obj.sections.find? (·.name == name) = some sec := by
    cases hx : obj.sections.find? (·.name == name) with
    | none => simp [hobj, hx, stuck] at h
    | some sec => exact ⟨sec, rfl⟩
  obtain ⟨code, hcode⟩ : ∃ code, s.section? name = some code := by
    cases hx : s.section? name with
    | none => simp [hobj, hsec, hx, stuck] at h
    | some code => exact ⟨code, rfl⟩
  obtain ⟨low, hlow⟩ : ∃ low, code.lowering = some low := by
    cases hx : code.lowering with
    | none => simp [hobj, hsec, hcode, hx, Sidecar.moduleAt, stuck] at h
    | some low => exact ⟨low, rfl⟩
  simp only [hobj, hsec, hcode, Sidecar.moduleAt, hlow, Option.map_some, Option.bind_some,
    show (Level.machine == Level.machine) = true from rfl, ite_true] at h
  refine ⟨obj, sec, code, low, hobj, hsec, hcode, hlow, ?_⟩
  cases hp : low.entryFreePtr with
  | none =>
    simp only [hp, Fe.M.exec_bind, Fe.M.exec_pure] at h ⊢
    refine ⟨w, rfl, ?_⟩
    split at h
    · cases h
    · next e hx =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨e, rfl, hx⟩
    · next a w' hx => simp [stuck] at h
  | some ptr =>
    simp only [hp, Fe.M.exec_bind, exec_mstore64] at h ⊢
    refine ⟨_, exec_mstore64 I w ptr, ?_⟩
    split at h
    · cases h
    · next e hx =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨e, rfl, hx⟩
    · next a w' hx => simp [stuck] at h

theorem section?_name {s : Sidecar} {n : String} {c : CodeSection} (h : s.section? n = some c) :
    c.name = n := by simpa [Sidecar.section?] using List.find?_some h

/-- `t` is `s` with section `name`'s machine IR replaced by `M`. -/
structure LoweredAt (s t : Sidecar) (name : String) (M : Module) : Prop where
  object : t.object = s.object
  objects : t.objects = s.objects
  sec : ∀ code, s.section? name = some code →
    t.section? name = some { code with lowering := code.lowering.map fun l => { l with machine := M } }

theorem lowered_runtime (s : Sidecar) (rr ri : MachineSteps) :
    LoweredAt s (s.lowered rr ri) "runtime" (rr.module (s.machineOf "runtime").structs) where
  object := rfl
  objects := rfl
  sec code hc := by
    have hn := section?_name hc
    unfold Sidecar.lowered
    rw [withMachine_section?, withMachine_section?, hc]
    simp [hn]

theorem lowered_init (s : Sidecar) (rr ri : MachineSteps) :
    LoweredAt s (s.lowered rr ri) "init" (ri.module (s.machineOf "init").structs) where
  object := rfl
  objects := rfl
  sec code hc := by
    have hn := section?_name hc
    unfold Sidecar.lowered
    rw [withMachine_section?, withMachine_section?, hc]
    simp [hn]

/-- What `placeSec` accepts, against a sidecar with section `name`'s machine IR replaced. -/
theorem placeSec_spec {s t : Sidecar} {hs : HSection} {name : String} {rec : Record} {M : Module}
    (hL : LoweredAt s t name M) (hp : placeSec t hs name rec = true) {sec : Section}
    {code : CodeSection} {low : Lowering} {obj : Object}
    (hobj : s.objects.find? (·.name == s.object) = some obj)
    (hsec : obj.sections.find? (·.name == name) = some sec) (hcode : s.section? name = some code)
    (hlow : code.lowering = some low) :
    check hs M low.entryFreePtr rec = true ∧ hs.symbols = code.symbols ∧ hs.entry = sec.entry := by
  unfold placeSec at hp
  rw [hL.objects, hL.object, hobj] at hp
  simp only [hsec, hL.sec code hcode, hlow, Option.map_some, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨hc, hsym⟩, hen⟩, -⟩ := hp
  exact ⟨hc, hsym, hen⟩

/-- Exits related by `ExitRel` end alike. -/
theorem endsAs_of_exitRel {e e'' : Exit World} (h : ExitRel e e'') :
    EndsAs (some (.error e'')) (some (.error e)) := by
  cases e <;> cases e'' <;> simp only [ExitRel, reduceCtorEq] at h
  case stop.stop d w d'' w'' =>
    obtain ⟨rfl, hw⟩ := h
    exact .stop_stop hw.1.symm hw.2.symm hw.6.symm
  all_goals first | (subst h; exact .exit _) | (cases h; exact .exit _)

/-- The handover outcome that matches the lowered module's result matches the instrumented run's,
    or excuses it: the lowered module's panic is excused by an outcome that is no panic. -/
theorem matches_spill {out : Outcome} {e e'' : Exit World}
    {r1 : Except (Exit World) (List Val × World)} (hnp : out.NP) (hm : Matches out (.error e''))
    (hr1 : r1 = .error e ∨ r1 = .error (.panic spillClobbered)) (hres : SpResV Eq r1 (.error e'')) :
    Matches out (.error e) := by
  by_cases hp : e'' = .panic spillClobbered
  · subst hp
    rcases hm with h | h | ⟨r', rfl, hend⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have := hend.panic_of
      rw [Option.some.injEq] at this
      subst this
      exact hnp.elim
  · rcases hres with h | h
    · cases h; exact absurd rfl hp
    · rcases hr1 with rfl | rfl
      · rcases hm with h' | h' | ⟨r', rfl, hend⟩
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨r', rfl, hend.trans (endsAs_of_exitRel h)⟩)
      · exact absurd (ExitRel.panic_eq h) hp

/-- Each function of the plan of a section spills a word (`CodeSection.spillPlan` leaves out the
    others). -/
theorem spillPlan_ne_nil {s : Sidecar} {name : String} {x : String × FuncPlan}
    (hx : x ∈ s.spillPlan name) : x.2 ≠ [] := by
  unfold Sidecar.spillPlan at hx
  split at hx
  · next code entry hcode hentry =>
    unfold CodeSection.spillPlan at hx
    split at hx
    · cases hx
    · obtain ⟨hint, -, hh⟩ := List.mem_filterMap.mp hx
      split at hh
      · cases hh
      · next hne =>
        cases hh
        simpa [List.isEmpty_iff] using hne
  · cases hx

/-- A plan that names a word has a section with a spill reserve: a function of the plan has a
    word in its reserve in the table the record gives. -/
theorem reserve_of_plan {s : Sidecar} {name : String} {m : Module} {hs : HSection} {rec : Record}
    (hne : (s.spillPlan name).isEmpty = false)
    (hpo : spillPlanOk (s.spillPlan name) m (resTable hs rec) (fpTable hs rec) = true) :
    ∃ kf ∈ secP hs rec, ¬ kf.2.2.reserves.isEmpty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hne)
  obtain ⟨n, p⟩ := x
  obtain ⟨sp, hsp⟩ := List.exists_mem_of_ne_nil p (spillPlan_ne_nil hx)
  unfold spillPlanOk at hpo
  have h1 := List.all_eq_true.mp hpo (n, p) hx
  simp only at h1
  split at h1
  · next f hf =>
    unfold Func.spillOk at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.1 sp hsp
    simp only [List.any_eq_true, decide_eq_true_eq] at h2
    obtain ⟨rg, hrg, -⟩ := h2.1
    unfold RangeTable.get at hrg
    cases hl : (resTable hs rec).lookup n with
    | none => simp [hl] at hrg
    | some v =>
      rw [hl] at hrg
      have hm := mem_of_lookup hl
      unfold resTable at hm
      obtain ⟨⟨k, f', fr⟩, hkf, hkv⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hkv
      refine ⟨(k, f', fr), hkf, fun hemp => ?_⟩
      have hnil : fr.reserves = [] := List.isEmpty_iff.mp hemp
      have : v = [] := by
        rw [← hkv.2]
        simp [reserveRanges, hnil]
      simp [this] at hrg
  · cases h1

/-- A section with spills: the instrumented machine IR's run that ends is matched by a run of H of
    the section (S-1, S-2, S-3 and H's having no panic).  `hL`: the section's lowered module, in
    a sidecar `placeSec` accepts; `hv`, `hk`, `hfc`, `hpo`: its record validates, uses only the
    kinds the spill route handles, and the plan agrees with the reserves and footprints; `hne`:
    the plan names a reserve word. -/
theorem spilled_section_implements {s t : Sidecar} {hs : HSection}
    {name : String} {rec : Record} {M : Module} (hL : LoweredAt s t name M)
    (hM : M = (s.stepsOf name).module (s.machineOf name).structs)
    (hv : Steps.validate (s.symbolsOf name) (s.stepsOf name) (s.machineOf name) = true)
    (hp : placeSec t hs name rec = true) (hk : spillKindsOk (s.stepsOf name) = true)
    (hfc : fpClosed (s.machineOf name) (resTable hs rec) (fpTable hs rec) = true)
    (hpo : spillPlanOk (s.spillPlan name) (s.machineOf name) (resTable hs rec) (fpTable hs rec) = true)
    (hne : (s.spillPlan name).isEmpty = false)
    {I : ExecutionEnv} {σ : AccountMap} {A : Substate} {feed : List Supply}
    {r : Except (Exit World) (ByteArray × World)} (hcd : I.calldata.size < 2 ^ 256)
    (hr : (s.runSectionWith name .machine (s.spillPlan name).prepare).exec I
      (World.init σ A feed) = some r) :
    ∃ out, ExecFunc hs I hs.entry [] (State.init (World.init σ A feed)) (.halt out) ∧
      Matches out r := by
  obtain ⟨obj, sec, code, low, hobj, hsec, hcode, hlow, w₁, hpre, e, rfl, hrun⟩ :=
    runSectionWith_ends hr
  obtain ⟨hcheck, hsym, hentry⟩ := placeSec_spec hL hp hobj hsec hcode hlow
  have hmach : s.machineOf name = low.machine := by simp [Sidecar.machineOf, hcode, hlow]
  rw [hmach] at hv hfc hpo hM
  let E : SpEnv := ⟨low.machine, ⟨(code.symbols.lookup ·), low.machine.fixedEnd,
    low.machine.structs⟩, I, (resTable hs rec).get, (fpTable hs rec).get⟩
  have H1 : BridgeHyp (s.spillPlan name) low.machine E (resTable hs rec) (fpTable hs rec) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, hpo, hfc⟩
  obtain ⟨r1, hr1, hr1'⟩ := spilled_run_execSp H1 (inh := []) (name := sec.entry) (args := [])
    (fun _ h => absurd h (List.not_mem_nil)) hrun
  have hsy : s.symbolsOf name = code.symbols.map (·.1) := by simp [Sidecar.symbolsOf, hcode]
  obtain ⟨r2, hr2, hres⟩ := validate_execSp (syms := s.symbolsOf name) hk hv E
    (hsy ▸ lookup_has _ _ code.symbols) [] sec.entry [] w₁ r1 (by rfl) hr1
  have hMm : M.machine = true := by
    simp only [Steps.validate, validateWith, Bool.and_eq_true] at hv
    rw [hM]
    exact Module.wf_machine hv.1.1.2
  rcases r2 with e'' | ⟨vs, w''⟩
  swap
  · rcases hr1' with rfl | rfl <;> simp [SpResV] at hres
  have hr3 := ExecSp.ctx (c' := ⟨(hs.symbols.lookup ·), M.fixedEnd, M.structs⟩)
    (E := { E with m := M }) (by rw [hsym]) (by simpa [hM] using hMm) (by rw [hM]; exact hr2)
  have hsp := reserve_of_plan hne hpo
  obtain ⟨out, hx, hm⟩ := place_lower_sound_spills (src := hs) (low := M) (efp := low.entryFreePtr)
    (rec := rec) (symbols := hs.symbols) (entry := hs.entry) hcheck hsp rfl rfl I σ A feed
    (.error e'') hcd ⟨w₁, hpre, e'', rfl, by rw [hentry]; exact hr3⟩
  exact ⟨out, hx, matches_spill (ExecFunc.np hx) hm hr1' hres⟩

/-! ## A section without spills: through the lowered module, as before -/

theorem Matches.of_endsAs {out : Outcome} {r' r : Except (Exit World) (ByteArray × World)}
    (hm : Matches out r') (h : EndsAs (some r') (some r)) : Matches out r := by
  rcases hm with h' | h' | ⟨r'', rfl, hend⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨r'', rfl, hend.trans h⟩)

theorem ImplementsH.of_implementsPSame {h : H.Object} {model ir : ContractModel}
    {admits : ExecutionEnv → Prop} (hP : ImplementsPSame model ir admits)
    (hI : ImplementsH h model admits) : ImplementsH h ir admits := by
  intro I σ A feed r ho ha hrun
  have hp := hP I σ A feed ho ha
  rw [hrun] at hp
  rcases hp with hn | hend
  · cases hn
  cases hm : model.runtime.exec I (World.init σ A feed) with
  | none => rw [hm] at hend; cases hend
  | some r' =>
    rw [hm] at hend
    obtain ⟨out, hout, hmat⟩ := hI I σ A feed r' ho ha hm
    exact ⟨out, hout, Matches.of_endsAs hmat hend⟩

theorem ImplementsDeployH.of_implementsDeployPSame {h : H.Object} {model ir : ContractModel}
    {creation : ByteArray} {admits : ExecutionEnv → Prop}
    (hP : ImplementsDeployPSame model ir creation .empty .empty (fun _ => True))
    (hI : ImplementsDeployH h model creation .empty (fun _ => True) admits) :
    ImplementsDeployH h ir creation .empty (fun _ => True) admits := by
  intro I σ A feed args r hv hc ho hperm ha hrun
  have hp := hP I σ A feed args hv hc ho hperm
  rw [hrun] at hp
  rcases hp with hn | hend
  · cases hn
  cases hm : (model.init args >>= fun tail => pure (ByteArray.empty ++ tail)).exec I
      (World.init σ A feed) with
  | none => rw [hm] at hend; cases hend
  | some r' =>
    rw [hm] at hend
    obtain ⟨out, hout, hmat⟩ := hI I σ A feed args r' hv hc ho hperm ha hm
    exact ⟨out, hout, Matches.of_endsAs hmat hend⟩

theorem spilledModel_runtime_nil {s : Sidecar} (h : s.spillPlan "runtime" = []) :
    (s.spilledModel s.spillPlan).runtime = (s.model .machine).runtime := by
  simp only [Sidecar.spilledModel, Sidecar.model, Sidecar.runSection, h, SpillPlan.prepare_nil]

theorem spilledModel_init_nil {s : Sidecar} (h : s.spillPlan "init" = []) :
    (s.spilledModel s.spillPlan).init = (s.model .machine).init := by
  simp only [Sidecar.spilledModel, Sidecar.model, Sidecar.runSection, h, SpillPlan.prepare_nil]

theorem spillLinkSec_spec {s : Sidecar} {hs : HSection} {name : String} {rec : Record}
    (h : spillLinkSec s hs name rec = true) (hns : s.secNoSpills name = false) :
    spillKindsOk (s.stepsOf name) = true ∧
      fpClosed (s.machineOf name) (resTable hs rec) (fpTable hs rec) = true ∧
      spillPlanOk (s.spillPlan name) (s.machineOf name) (resTable hs rec) (fpTable hs rec) = true := by
  simp only [spillLinkSec, hns, Bool.false_or, Bool.and_eq_true, Sidecar.plans_lookup] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The spilled model implements the handover object -/

theorem calldata_lt {I : ExecutionEnv} (hI : CalldataFits I) : I.calldata.size < 2 ^ 256 :=
  lt_of_lt_of_le hI (by norm_num)

theorem implementsH_runtime {s : Sidecar}
    {h : H.Object} {rr ri : Record} (hv : s.validate = true)
    (hp : s.placeCheck h rr ri = true) :
    ImplementsH h (s.spilledModel s.spillPlan) CalldataFits := by
  have hp0 := hp
  simp only [Sidecar.placeCheck, Bool.and_eq_true] at hp0
  obtain ⟨⟨hpr, hpi⟩, ⟨hlr, hli⟩, -⟩ := hp0
  simp only [Sidecar.validate, Bool.and_eq_true] at hv
  by_cases hns : (s.spillPlan "runtime").isEmpty = true
  · -- the plan names no word: the machine IR's run is the lowered module's
    have hP := (machine_implementsP_same (allowed := StepKind.proved) StepKind.proved_sound
      (s := s) (rr := s.stepsOf "runtime") (ri := s.stepsOf "init") hv.1 hv.2).1
    have hI := (place_sidecar_sound_of (fun hc hsym hentry => place_lower_sound hc hsym hentry)
      hp).1
    have := ImplementsH.of_implementsPSame hP hI
    intro I σ A feed r ho ha hrun
    rw [spilledModel_runtime_nil (List.isEmpty_iff.mp hns)] at hrun
    exact this I σ A feed r ho ha hrun
  · have hne : (s.spillPlan "runtime").isEmpty = false := by simpa using hns
    have hns' : s.secNoSpills "runtime" = false := by
      cases h : s.secNoSpills "runtime"
      · rfl
      · rw [spillPlan_eq_nil_of_sec h] at hne; cases hne
    obtain ⟨hk, hfc, hpo⟩ := spillLinkSec_spec hlr hns'
    intro I σ A feed r _ hI hr
    exact spilled_section_implements (lowered_runtime s (s.stepsOf "runtime") (s.stepsOf "init"))
      rfl hv.1 hpr hk hfc hpo hne (calldata_lt hI) hr

theorem implementsDeployH_init {s : Sidecar}
    {h : H.Object} {rr ri : Record} (hv : s.validate = true)
    (hp : s.placeCheck h rr ri = true) :
    ImplementsDeployH h (s.spilledModel s.spillPlan) (s.code "init") .empty (fun _ => True)
      CalldataFits := by
  have hp0 := hp
  simp only [Sidecar.placeCheck, Bool.and_eq_true] at hp0
  obtain ⟨⟨hpr, hpi⟩, ⟨hlr, hli⟩, -⟩ := hp0
  simp only [Sidecar.validate, Bool.and_eq_true] at hv
  by_cases hns : (s.spillPlan "init").isEmpty = true
  · have hP := (machine_implementsP_same (allowed := StepKind.proved) StepKind.proved_sound
      (s := s) (rr := s.stepsOf "runtime") (ri := s.stepsOf "init") hv.1 hv.2).2
    have hI := (place_sidecar_sound_of (fun hc hsym hentry => place_lower_sound hc hsym hentry)
      hp).2
    have := ImplementsDeployH.of_implementsDeployPSame hP hI
    intro I σ A feed args r hva hc ho hperm ha hrun
    rw [spilledModel_init_nil (List.isEmpty_iff.mp hns)] at hrun
    exact this I σ A feed args r hva hc ho hperm ha hrun
  · have hne : (s.spillPlan "init").isEmpty = false := by simpa using hns
    have hns' : s.secNoSpills "init" = false := by
      cases h : s.secNoSpills "init"
      · rfl
      · rw [spillPlan_eq_nil_of_sec h] at hne; cases hne
    obtain ⟨hk, hfc, hpo⟩ := spillLinkSec_spec hli hns'
    intro I σ A feed args r _ _ _ _ hI hr
    rcases exec_bind_some hr with ⟨ex, h1, rfl⟩ | ⟨v, w', h1, -⟩
    · exact spilled_section_implements (lowered_init s (s.stepsOf "runtime") (s.stepsOf "init"))
        rfl hv.2 hpi hk hfc hpo hne (calldata_lt hI) h1
    · exact absurd h1 (Fe.Sonatina.Check.runSectionWith_not_ok s "init" .machine _ I _ v w')

/-- **S-4.**  The spilled model implements the handover object (S-3 and S14). -/
theorem implementsH_spilled {s : Sidecar}
    {h : H.Object} {rr ri : Record} (hv : s.validate = true)
    (hp : s.placeCheck h rr ri = true) :
    ImplementsH h (s.spilledModel s.spillPlan) CalldataFits ∧
      ImplementsDeployH h (s.spilledModel s.spillPlan) (s.code "init") .empty (fun _ => True)
        CalldataFits :=
  ⟨implementsH_runtime hv hp, implementsDeployH_init hv hp⟩

/-! ## The join: the bytes refine the handover object, with no new hypothesis -/

/-- The runtime half: `ImplementsH` of the spilled model, and the checker.  Either H has a run
    that is `ub` or `exhausted` under a real feed (then `RefinesOnH` holds by that run), or none
    has, and then the spilled model's run never panics: a panic is matched by an H run that ends in
    the same panic, which H has none of. -/
theorem refinesOnH_spilled {s : Sidecar} {h : H.Object} (hc : Check.checkSpills s = true)
    (hi : ImplementsH h (s.spilledModel s.spillPlan) CalldataFits) :
    RefinesOnH .P1 (s.code "runtime") h CalldataFits := by
  intro σ σ₀ g A I tail hI ht ho ha
  classical
  by_cases hE : ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Runtime I (World.init σ A feed) .ub ∨ h.Runtime I (World.init σ A feed) .exhausted)
  · obtain ⟨feed, hr, hx | hx⟩ := hE
    · exact .inr ⟨feed, hr, .ub, hx, .inl rfl⟩
    · exact .inr ⟨feed, hr, .exhausted, hx, .inr (.inl rfl)⟩
  · push Not at hE
    have hc' := Check.checkSpills_checkWith hc
    obtain ⟨-, -, hrt⟩ := Check.checkWith_ok hc'
    have hnp : ∀ feed, RealFeed σ σ₀ g A I feed →
        Check.NoPanicAt ((s.runSectionWith "runtime" .machine (s.spillPlan "runtime").prepare).exec I
          (World.init σ A feed)) := by
      intro feed hr c hpan
      obtain ⟨out, hout, hm⟩ := hi I σ A feed _ ho ha hpan
      rcases hm with hm | hm | ⟨r', rfl, hend⟩
      · exact (hE feed hr).1 (hm ▸ hout)
      · exact (hE feed hr).2 (hm ▸ hout)
      · have := hend.panic_of
        rw [Option.some.injEq] at this
        subst this
        exact Object.runtime_noPanic h I _ c hout
    rcases (Check.section_sound_fut hc' hrt hI hnp).1 with hx | ⟨feed, hr, hag⟩
    · exact .inl hx
    · cases hrun : (s.runSectionWith "runtime" .machine (s.spillPlan "runtime").prepare).exec I
          (World.init σ A feed) with
      | none => rw [hrun] at hag; exact hag.elim
      | some r =>
        rw [hrun] at hag
        obtain ⟨out, hout, hmat⟩ := hi I σ A feed r ho ha hrun
        exact .inr ⟨feed, hr, out, hout, hmat.agrees hag⟩

/-- The deployment half. -/
theorem refinesDeployH_spilled {s : Sidecar} {h : H.Object} (hc : Check.checkSpills s = true)
    (hi : ImplementsDeployH h (s.spilledModel s.spillPlan) (s.code "init") .empty
      (fun _ => True) CalldataFits) :
    RefinesDeployH .P1 (s.code "init") h (fun _ => True) CalldataFits := by
  intro σ σ₀ g A I args hv hI ho hperm ha
  classical
  by_cases hE : ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Deploy args I (World.init σ A feed) .ub ∨ h.Deploy args I (World.init σ A feed) .exhausted)
  · obtain ⟨feed, hr, hx | hx⟩ := hE
    · exact .inr ⟨feed, hr, .ub, hx, .inl rfl⟩
    · exact .inr ⟨feed, hr, .exhausted, hx, .inr (.inl rfl)⟩
  · push Not at hE
    have hc' := Check.checkSpills_checkWith hc
    obtain ⟨-, hinit, -⟩ := Check.checkWith_ok hc'
    have hnp : ∀ feed, RealFeed σ σ₀ g A I feed →
        Check.NoPanicAt ((s.runSectionWith "init" .machine (s.spillPlan "init").prepare).exec I
          (World.init σ A feed)) := by
      intro feed hr c hpan
      have hb : (((s.spilledModel s.spillPlan).init args >>= fun tail =>
          pure (ByteArray.empty ++ tail)).exec I (World.init σ A feed)) =
          some (.error (.panic c)) := by
        simp only [Sidecar.spilledModel]
        rw [Check.init_bind_exec, hpan]
      obtain ⟨out, hout, hm⟩ := hi I σ A feed args _ hv hI ho hperm ha hb
      rcases hm with hm | hm | ⟨r', rfl, hend⟩
      · exact (hE feed hr).1 (hm ▸ hout)
      · exact (hE feed hr).2 (hm ▸ hout)
      · have := hend.panic_of
        rw [Option.some.injEq] at this
        subst this
        exact Object.deploy_noPanic h args I _ c hout
    rcases (Check.section_sound_fut hc' hinit hI hnp).1 with hx | ⟨feed, hr, hag⟩
    · exact .inl hx
    · have hag' := Check.init_agrees (s := s) (plan := s.spillPlan) (args := args) hag
      cases hrun : ((s.spilledModel s.spillPlan).init args >>= fun tail =>
          pure (ByteArray.empty ++ tail)).exec I (World.init σ A feed) with
      | none => rw [hrun] at hag'; exact hag'.elim
      | some r =>
        rw [hrun] at hag'
        obtain ⟨out, hout, hmat⟩ := hi I σ A feed args r hv hI ho hperm ha hrun
        exact .inr ⟨feed, hr, out, hout, hmat.agrees hag'⟩

/-- **Slice 1 (PLAN §0)**: when the machine records validate, the byte checker accepts the
    sidecar (`Check.checkSpills`, which a sidecar without memory spills passes as `Check.check`
    does) and S14 with the spill link accepts both sections against the handover object, the
    bytes refine the handover object on every call and deployment. -/
theorem slice1_sound {s : Sidecar} {h : H.Object}
    {rr ri : Record} (hv : s.validate = true) (hc : Check.checkSpills s = true)
    (hp : s.placeCheck h rr ri = true) :
    RefinesOnH .P1 (s.code "runtime") h CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") h (fun _ => True) CalldataFits :=
  ⟨refinesOnH_spilled hc (implementsH_spilled hv hp).1,
   refinesDeployH_spilled hc (implementsH_spilled hv hp).2⟩

end Fe.Sonatina.Stage3.Place
