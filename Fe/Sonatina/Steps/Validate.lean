import Fe.Sonatina.Steps.ValidateCheck
import Fe.Sonatina.Cfg.EdgeSplitM
import Fe.Sonatina.Steps.Run
import Fe.Sonatina.Steps.Summary
import Fe.Sonatina.Steps.SchemasCheck

/-!
# Validating a record of machine steps

`validateWith allowed syms r final` replays the record: from the lowered module, each pass's
steps in order, each step checked (`checkStep`) and its functions substituted (`Module.update`),
and the composed module compared with `final`, the sidecar's machine IR.  It rejects records
with a step kind outside `allowed`.  The lowered module is checked well formed (`Module.wf`)
against the section's symbol names `syms`, and so is every step's output function, which keeps
its input's signature: so every module of the replay is well formed (`stepOut_wf`).
`validate` is `validateWith StepKind.proved`, the kinds with a `StepSound` proof.

The replay also carries each function's instruction ids (`IdTab`), which the module does not
hold: a step's check reads its input's ids.  Each pass first checks its summary table against
its input (`SummariesOk`, `Summary.lean`).

`StepSound k`: a step of kind `k` that the check accepts on a well-formed module gives, for
every function, an output that approximates the input on integers under any oracle that
approximates itself, returns integers, and never returns from a function the pass's table
claims does not return (`NoRetHolds`), in any context with the symbols.  `stepSound_of_stepSp`
(`SpillStepSound.lean`) gives it from a kind's simulation against `ExecSp` (`StepSp`), for every
kind, and `StepKind.proved_sound` (`Machine.lean`) collects them; `validate_sound` takes it as a hypothesis on the allowed kinds.  Within a pass
every step runs calls by the pass input's semantics, the module the table is checked against;
C1 (`modRefines_of_funcs`) closes each pass, and passes compose by `ModRefines.trans`.
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

/-- `k`'s check is sound: each function of an accepted step's output, its calls run by an
    oracle that approximates itself, returns integers on integers and never returns from a
    function the table `O` claims does not return, approximates the same function of the input
    on integers, in any context with the symbols. -/
def StepSound (k : StepKind) : Prop :=
  ∀ (syms : List String) (O : Option (List Summary)) (M : Module) (I : IdTab)
    (fs : List FuncStep), M.wf syms = true → checkStep k syms O M I fs = true →
    ∀ (o : Oracle) (c : Ctx), c.Has syms → Oracle.Mono o → o.IntRet → NoRetHolds O o →
      ∀ name, FuncRef o c ((stepOut M fs).func? name) (M.func? name)

/-- A function approximates itself under an oracle that does and returns integers. -/
theorem FuncRef.refl {o : Oracle} (ho : Oracle.Mono o) (hoi : o.IntRet) (c : Ctx) {f : Func}
    (hf : f.machine = true) : FuncRef o c (some f) (some f) := by
  have blocks : ∀ env prev id, EnvInt env →
      Approx Eq (runBlocksO o c f env prev id) (runBlocksO o c f env prev id) := by
    refine runBlocksO.fixpoint_induct o c f
      (fun G => ∀ env prev id, EnvInt env → Approx Eq (G env prev id) (runBlocksO o c f env prev id))
      ?_ ?_
    · exact Fe.M.admissible_arrow (fun env (G : Option Nat → Nat → FeM (List Val)) =>
          ∀ prev id, EnvInt env → Approx Eq (G prev id) (runBlocksO o c f env prev id))
        fun env => Fe.M.admissible_arrow (fun prev (G : Nat → FeM (List Val)) =>
          ∀ id, EnvInt env → Approx Eq (G id) (runBlocksO o c f env prev id))
        fun prev => Fe.M.admissible_arrow (fun id (x : FeM (List Val)) =>
          EnvInt env → Approx Eq x (runBlocksO o c f env prev id)) fun id => admissible_approx _ _ _
    · intro G hG env prev id he
      rw [runBlocksO]
      exact Approx.bind (Approx.strengthen (Approx.stepBlock ho hoi rfl hf env he prev id)
        (returns_stepBlock hoi c hf he prev id)) fun n n₀ ⟨e, hn⟩ => by
          cases e
          cases n with
          | goto env' d => exact hG _ _ _ hn
          | done v => exact Approx.pure_eq _
  intro args hargs
  unfold runFuncO
  dsimp only
  cases f.blocks.head? with
  | none => exact Approx.stuck _
  | some e =>
    exact Approx.bind (Approx.strengthen (Approx.bindVals _ _ _)
      (returns_bind_int EnvInt.empty hargs)) fun env env₀ ⟨e₁, he⟩ => by
        cases e₁; exact blocks env none e.id he

theorem FuncRef.none (o : Oracle) (c : Ctx) : FuncRef o c none none := fun _ _ => Approx.stuck _

theorem checkStep_spec {k : StepKind} {syms : List String} {O : Option (List Summary)}
    {M : Module} {I : IdTab} {fs : List FuncStep} (h : checkStep k syms O M I fs = true) :
    ∀ s ∈ fs, s.out.func.name = s.func ∧ s.out.func.wf M.sig syms = true ∧
      ∃ f, M.func? s.func = some f ∧ sameSig f s.out.func = true ∧
        checkFunc k O f (I.lookup s.func) s.out s.facts = true := by
  intro s hs
  have := List.all_eq_true.mp h s hs
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, FuncSnap.wf] at this
  obtain ⟨⟨hn, hw, _⟩, f, hMf, hsig, hck⟩ := this
  exact ⟨hn, hw, f, hMf, hsig, hck⟩

/-- A step's output function, if any, of the name of a function `g` of the input: one with the
    signature of `g`, well formed in the input. -/
theorem stepOut_func {k : StepKind} {syms : List String} {O : Option (List Summary)} {M : Module}
    {I : IdTab} {fs : List FuncStep} (h : checkStep k syms O M I fs = true) {name : String}
    {g : Func} (hg : M.func? name = some g) :
    (fs.map (·.out.func)).find? (·.name == g.name) = none ∨
      ∃ s ∈ fs, (fs.map (·.out.func)).find? (·.name == g.name) = some s.out.func ∧
        s.out.func.name = g.name ∧ sameSig g s.out.func = true ∧ s.out.func.wf M.sig syms = true ∧
        checkFunc k O g (I.lookup s.func) s.out s.facts = true := by
  cases hr : (fs.map (·.out.func)).find? (·.name == g.name) with
  | none => exact Or.inl rfl
  | some r =>
    right
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
    have hsn : s.out.func.name = g.name := by simpa using List.find?_some hr
    have hgname : g.name = name := by simpa using List.find?_some hg
    obtain ⟨hname, hw, f, hf, hsig, hck⟩ := checkStep_spec h s hs
    rw [← hname, hsn, hgname, hg] at hf
    cases hf
    exact ⟨s, hs, rfl, hsn, hsig, hw, hck⟩

/-- A step's output module has the signatures of its input. -/
theorem stepOut_sig {k : StepKind} {syms : List String} {O : Option (List Summary)} {M : Module}
    {I : IdTab} {fs : List FuncStep} (h : checkStep k syms O M I fs = true) :
    (stepOut M fs).sig = M.sig := by
  funext name
  unfold Module.sig
  rw [stepOut, Module.update_func?]
  cases hg : M.func? name with
  | none => rfl
  | some g =>
    simp only [Option.map_some]
    rcases stepOut_func h hg with hr | ⟨s, _, hr, _, hsig, _⟩
    · rw [hr]; rfl
    · rw [hr]
      simp only [sameSig, Bool.and_eq_true, decide_eq_true_eq] at hsig
      simp only [Option.getD_some, hsig.1, hsig.2]

/-- A step's output module is well formed when its input is. -/
theorem stepOut_wf {k : StepKind} {syms : List String} {O : Option (List Summary)} {M : Module}
    {I : IdTab} {fs : List FuncStep} (hM : M.wf syms = true)
    (h : checkStep k syms O M I fs = true) : (stepOut M fs).wf syms = true := by
  unfold Module.wf
  rw [stepOut_sig h]
  refine List.all_eq_true.mpr fun g' hg' => ?_
  simp only [stepOut, Module.update, List.mem_map] at hg'
  obtain ⟨g, hg, rfl⟩ := hg'
  cases hr : (fs.map (·.out.func)).find? (·.name == g.name) with
  | none => exact List.all_eq_true.mp hM g hg
  | some r =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
    exact (checkStep_spec h s hs).2.1

/-! ## Soundness of replaying a record -/

theorem validatePass_sound {syms : List String} {p : Pass}
    (hk : ∀ st ∈ p.steps, StepSound st.kind) :
    ∀ {MI MI' : Module × IdTab}, MI.1.wf syms = true → validatePass p syms MI = some MI' →
      MI'.1.wf syms = true ∧ ModRefines syms MI'.1 MI.1 := by
  intro MI MI' hM h
  unfold validatePass at h
  split at h
  case isFalse => cases h
  next hS =>
  let M := MI.1
  have hMm := Module.wf_machine hM
  -- Within the pass, every step runs calls by `M`'s semantics, of which the table holds.
  suffices H : ∀ (steps : List Step), (∀ st ∈ steps, StepSound st.kind) → ∀ N N',
      N.1.wf syms = true →
      (∀ c : Ctx, c.Has syms → ∀ name, FuncRef (runFunc M c) c (N.1.func? name) (M.func? name)) →
      steps.foldlM (validateStep p syms) N = some N' →
      N'.1.wf syms = true ∧
        ∀ c : Ctx, c.Has syms → ∀ name, FuncRef (runFunc M c) c (N'.1.func? name) (M.func? name) by
    obtain ⟨hm', href⟩ := H p.steps hk MI MI' hM (fun c _ name => by
      cases h : M.func? name with
      | none => exact FuncRef.none _ c
      | some g =>
        exact FuncRef.refl (runFunc_mono hMm c) (runFunc_intRet hMm c) c
          (Module.machine_func hMm h)) h
    exact ⟨hm', modRefines_of_funcs hMm (Module.wf_machine hm') href⟩
  intro steps
  induction steps with
  | nil =>
    intro _ N N' hN href h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, href⟩
  | cons st rest ih =>
    intro hks N N' hN href h
    simp only [List.foldlM_cons] at h
    unfold validateStep at h
    split at h
    · next hc =>
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      refine ih (fun s hs => hks s (List.mem_cons_of_mem _ hs)) _ N' (stepOut_wf hN hc)
        (fun c hcs name => ?_) h
      exact (hks st (List.mem_cons_self ..) syms p.funcBehavior N.1 N.2 st.funcs hN hc
        (runFunc M c) c hcs (runFunc_mono hMm c) (runFunc_intRet hMm c)
        (summariesOk_sound hS c) name).trans (href c hcs name)
    · simp at h

/-- A record that validates: the final machine IR refines the lowered module on the section's
    symbols, function by function, given the soundness of each step kind it uses; both are
    well formed. -/
theorem validate_sound {allowed : List StepKind} {syms : List String} {r : MachineSteps}
    {final : Module} (hk : ∀ k ∈ allowed, StepSound k) (h : validateWith allowed syms r final = true) :
    (r.module final.structs).wf syms = true ∧ final.wf syms = true ∧
      ModRefines syms final (r.module final.structs) := by
  simp only [validateWith, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hkinds, hlm⟩, _⟩, hfold⟩ := h
  have hks : ∀ p ∈ r.passes, ∀ st ∈ p.steps, StepSound st.kind := fun p hp st hst =>
    hk _ (hkinds _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨st, hst, rfl⟩⟩))
  suffices H : ∀ (ps : List Pass), (∀ p ∈ ps, ∀ st ∈ p.steps, StepSound st.kind) → ∀ N N',
      N.1.wf syms = true → ps.foldlM (fun MI p => validatePass p syms MI) N = some N' →
      N'.1.wf syms = true ∧ ModRefines syms N'.1 N.1 by
    split at hfold
    · next MI hM =>
      let M := MI.1
      obtain ⟨hm, href⟩ := H r.passes hks _ MI hlm hM
      have hfm := sameFuncs_wf hfold hm
      have hmm := Module.wf_machine hm
      refine ⟨hlm, hfm, (modRefines_of_funcs hmm (Module.wf_machine hfm) fun c _ name => ?_).trans
        href⟩
      rw [sameFuncs_func? hfold]
      cases hg : M.func? name with
      | none => exact FuncRef.none _ c
      | some g =>
        exact FuncRef.refl (runFunc_mono hmm c) (runFunc_intRet hmm c) c
          (Module.machine_func hmm hg)
    · cases hfold
  intro ps
  induction ps with
  | nil =>
    intro _ N N' hN h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, ModRefines.refl (Module.wf_machine hN)⟩
  | cons p rest ih =>
    intro hks N N' hN h
    simp only [List.foldlM_cons] at h
    rcases hp : validatePass p syms N with _ | N₁
    · rw [hp] at h; cases h
    rw [hp] at h
    obtain ⟨hm₁, hr₁⟩ := validatePass_sound (hks p (List.mem_cons_self ..)) hN hp
    obtain ⟨hm', hr'⟩ := ih (fun q hq => hks q (List.mem_cons_of_mem _ hq)) N₁ N' hm₁ h
    exact ⟨hm', hr'.trans hr₁⟩

end Fe.Sonatina.Steps
