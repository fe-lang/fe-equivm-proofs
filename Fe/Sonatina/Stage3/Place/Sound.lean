import Fe.Sonatina.Stage3.Place.SpillFn
import Fe.Sonatina.SpillBridge
import Fe.Sonatina.H.NoPanic
import Fe.Sonatina.CheckCert

/-!
# S14 for one section (`place_lower_sound`, PLAN §0)

Every run of the lowered machine module that ends, from the entry free-pointer store and the
section entry (`runLowered`, the machine level of `Sidecar.runSectionWith`), is matched by a run
of H of the section.  The plain run is an `ExecSp` run with no reserve: under the empty spill plan
the instrumented module is the module and its guard protects nothing, so S-1
(`spilled_run_execSp`) gives one, with the empty reserve table and a footprint table of empty
entries (`fpEmpty`); with no reserve no call protects a word, so the footprints do not matter
(`ExecSp.fp_irrel`).  Then `place_lower_sound_spills` with no reserve; a run S-1 ends in its
panic instead is matched too, since H does not panic.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum

/-- The machine run of a lowered section: the entry free pointer stored at `0x40`, then the
    entry function, which ends the call itself (`Sidecar.runSectionWith` at the machine level). -/
def runLowered (low : Module) (efp : Option Nat) (symbols : List (String × Nat × Nat))
    (entry : String) : FeM ByteArray := do
  if let some ptr := efp then
    mstore (UInt256.ofNat 0x40) (UInt256.ofNat ptr)
  let _ ← runFuncG .none low ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩ [] entry []
  stuck

/-! ## A plain run is an `ExecSp` run with no reserve -/

mutual

theorem ExecSpBody.fp_irrel {E : SpEnv} (hR : ∀ n, E.Res n = []) (hS : ∀ n, E.Slots n = [])
    (FP : String → List (Nat × Nat)) {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) :
    ExecSpBody { E with FP } Cl f inh sl env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.fp_irrel hR hS FP h)
  | .step hc hr hk hb hs hsl h => .step hc hr hk hb hs hsl (ExecSpBody.fp_irrel hR hS FP h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws _ hg hb hs hsl h =>
    .call hi ha hws (fun x hx => by
      rcases hws x hx with ⟨r, hr, -⟩ | hx' <;> simp [hR, hS] at *) hg hb hs hsl
      (ExecSpBody.fp_irrel hR hS FP h)
  | .callExit hi ha hws _ hg =>
    .callExit hi ha hws (fun x hx => by
      rcases hws x hx with ⟨r, hr, -⟩ | hx' <;> simp [hR, hS] at *) hg

theorem ExecSpBlocks.fp_irrel {E : SpEnv} (hR : ∀ n, E.Res n = []) (hS : ∀ n, E.Slots n = [])
    (FP : String → List (Nat × Nat)) {Cl : SpCallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ExecSpBlocks { E with FP } Cl f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb he hs₀ (ExecSpBody.fp_irrel hR hS FP hbody) hs₂ hsf ht
      (ExecSpBlocks.fp_irrel hR hS FP h)
  | .done hb he hs₀ hbody hs₂ hsf ht =>
    .done hb he hs₀ (ExecSpBody.fp_irrel hR hS FP hbody) hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht =>
    .termExit hb he hs₀ (ExecSpBody.fp_irrel hR hS FP hbody) hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody => .bodyExit hb he hs₀ (ExecSpBody.fp_irrel hR hS FP hbody)

end

/-- With no reserve and no fixed slots no call protects a word, so the footprints do not matter: a
    run `ExecSp` allows is one under any footprint table. -/
theorem ExecSp.fp_irrel {E : SpEnv} (hR : ∀ n, E.Res n = []) (hS : ∀ n, E.Slots n = [])
    (FP : String → List (Nat × Nat)) {inh : List Nat} {name : String} {args : List Val}
    {w : World} {r : Except (Exit World) (List Val × World)} (h : ExecSp E inh name args w r) :
    ExecSp { E with FP } inh name args w r :=
  ExecSp.induction (E := E) (P := ExecSp { E with FP })
    (fun _ _ _ _ _ ⟨f, entry, env, hf, he, hb, hr⟩ =>
      ExecSp.run ⟨f, entry, env, hf, he, hb, ExecSpBlocks.fp_irrel hR hS FP hr⟩) h

/-- A footprint table with an empty entry for every function of `m` and every function it calls. -/
def fpEmpty (m : Module) : RangeTable :=
  m.funcs.flatMap fun f => (f.name, []) :: f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.inst with
    | .call g _ => some (g, [])
    | _ => none

theorem fpEmpty_vals {m : Module} : ∀ p ∈ fpEmpty m, p.2 = [] := by
  intro p hp
  simp only [fpEmpty, List.mem_flatMap, List.mem_cons, List.mem_filterMap] at hp
  obtain ⟨f, -, rfl | ⟨b, -, s, -, hs⟩⟩ := hp
  · rfl
  · split at hs
    · cases hs; rfl
    · cases hs

theorem RangeTable.get_nil : ∀ {l : RangeTable}, (∀ p ∈ l, p.2 = []) → ∀ n, l.get n = []
  | [], _, _ => rfl
  | (k, v) :: l, h, n => by
    have hv : v = [] := h (k, v) List.mem_cons_self
    have ih := RangeTable.get_nil (l := l) (fun p hp => h p (List.mem_cons_of_mem _ hp)) n
    unfold RangeTable.get at ih ⊢
    simp only [List.lookup]
    split
    · exact hv
    · exact ih

theorem RangeTable.lookup_isSome : ∀ {l : RangeTable} {n : String} {v : List (Nat × Nat)},
    (n, v) ∈ l → (l.lookup n).isSome = true
  | [], _, _, h => by cases h
  | (k, v') :: l, n, v, h => by
    simp only [List.lookup]
    split
    · rfl
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h
        rw [h.1] at hne
        simp at hne
      · exact RangeTable.lookup_isSome h

/-- The table of empty footprints is closed. -/
theorem fpClosed_empty (m : Module) : fpClosed m [] [] (fpEmpty m) = true := by
  have hget := RangeTable.get_nil (fpEmpty_vals (m := m))
  unfold fpClosed
  simp only [List.all_eq_true, Bool.and_eq_true]
  intro f hf
  refine ⟨⟨⟨RangeTable.lookup_isSome (v := [])
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩), by simp [RangeTable.get]⟩,
    by simp [SlotTable.get]⟩, fun b hb s hs => ?_⟩
  split
  · next g args hi =>
    simp only [Bool.and_eq_true]
    refine ⟨RangeTable.lookup_isSome (v := []) (List.mem_flatMap.mpr ⟨f, hf,
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨s, hs, ?_⟩⟩)⟩),
      by simp [hget]⟩
    simp [hi]
  · rfl

/-! ## The section -/

/-- S14 for one section (PLAN §0): every run of the lowered section that ends, from the entry
    free-pointer store, is matched by a run of H of the section on the same call and feed. -/
theorem place_lower_sound {src : HSection} {low : Module} {efp : Option Nat} {rec : Record}
    {symbols : List (String × Nat × Nat)} {entry : String}
    (hc : check src low efp rec = true) (hsym : symbols = src.symbols) (hentry : entry = src.entry) :
    ∀ I σ A feed r, I.calldata.size < 2 ^ 256 →
      (runLowered low efp symbols entry).exec I (World.init σ A feed) = some r →
      ∃ out, ExecFunc src I src.entry [] (State.init (World.init σ A feed)) (.halt out) ∧
        Matches out r := by
  intro I σ A feed r hcd h
  set cM : Ctx := ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩ with hcMdef
  set w := World.init σ A feed with hw
  -- The free-pointer store, then the entry.
  obtain ⟨w₁, hpre, hw₁⟩ : ∃ w₁, (match efp with
      | some ptr => mstore (UInt256.ofNat 0x40) (UInt256.ofNat ptr)
      | none => pure () : FeM Unit).exec I w = some (.ok ((), w₁)) ∧
      (runLowered low efp symbols entry).exec I w =
        (runFuncG .none low cM [] entry [] >>= fun _ => (stuck : FeM ByteArray)).exec I w₁ := by
    cases efp with
    | none => exact ⟨w, rfl, by simp only [runLowered]; rfl⟩
    | some ep =>
      exact ⟨_, exec_mstore64 I w ep, by simp only [runLowered]; rw [exec_bind_ok (exec_mstore64 I w ep)]⟩
  rw [hw₁] at h
  rcases exec_bind_some h with ⟨ex, h1, rfl⟩ | ⟨v, w₂, h1, h2⟩
  swap
  · simp [stuck] at h2
  -- The entry's run is an `ExecSp` run with no reserve (S-1 at the empty plan).
  let E₀ : SpEnv := ⟨low, cM, I, fun _ => [], (fpEmpty low).get, fun _ => []⟩
  have H₀ : BridgeHyp [] low E₀ [] [] (fpEmpty low) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fpClosed_empty low⟩
  obtain ⟨r', hr', hrr⟩ := spilled_run_execSp H₀ (inh := []) (name := entry) (args := [])
    (fun _ h => absurd h List.not_mem_nil) h1
  have hr'' := ExecSp.fp_irrel (E := E₀) (fun _ => rfl) (fun _ => rfl) (fpTable src rec).get hr'
  -- Its end: the run's, or S-1's panic, which only an outcome that excuses everything matches.
  obtain ⟨e', rfl, hm'⟩ : ∃ e', r' = .error e' ∧
      ∀ out : Outcome, out.NP → Matches out (.error e') → Matches out (.error ex) := by
    rcases hrr with rfl | rfl
    · exact ⟨ex, rfl, fun _ _ hm => hm⟩
    · refine ⟨_, rfl, fun out hnp hm => ?_⟩
      rcases hm with hm | hm | ⟨r', rfl, hend⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · have := hend.panic_of
        rw [Option.some.injEq] at this
        subst this
        exact hnp.elim
  obtain ⟨out, hx, hm⟩ := place_lower_sound_spills (res := fun _ => []) (slots := fun _ => []) hc
    (Or.inr ⟨rfl, rfl⟩) hsym hentry
    I σ A feed (.error e') hcd ⟨w₁, hpre, e', rfl, hr''⟩
  exact ⟨out, hx, hm' out (ExecFunc.np hx) hm⟩

/-- `place_lower_sound`'s statement, for every section. -/
def PlaceLowerSound : Prop :=
  ∀ {src : HSection} {low : Module} {efp : Option Nat} {rec : Record}
    {symbols : List (String × Nat × Nat)} {entry : String},
    check src low efp rec = true → symbols = src.symbols → entry = src.entry →
    ∀ I σ A feed r, I.calldata.size < 2 ^ 256 →
      (runLowered low efp symbols entry).exec I (World.init σ A feed) = some r →
      ∃ out, ExecFunc src I src.entry [] (State.init (World.init σ A feed)) (.halt out) ∧
        Matches out r

end Fe.Sonatina.Stage3.Place
