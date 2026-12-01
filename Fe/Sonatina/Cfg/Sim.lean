import Fe.Sonatina.Cfg.Sem

/-!
# Simulation, the fundamental lemma, and composition (`s3/slice2/SHARED.md` §8)

`Sim L C' C f' f Q E`: from block states related by `Q`, one block of the output `f'` (its calls
answered by `C'`) is matched by the input `f` (calls by `C`): the input halts with an excuse; or
the output goes on to a state `Q`-related to one from which the input's runs are runs from the
original state (any number of input blocks, none included); or the output ends and the input
ends `E`-related.  `Sim.run`: the output's run is then refined by an input run.  `Q` and `E` are
arbitrary: block states carry the state, so a relation that grows (a block injection) is a `Q`.

`ExecBlocksO.fund`, `FuncSim.refl`: the same code, from inputs related by a relation whose
primitives respect it (`Rel.Fund`), with calls `CallLe`-related, ends related or excused.

`FuncSimAt L R C f' f`: `f'` refines `f` with the input's calls answered by the one relation `C`
and the output's by any relation below it; `FuncSim` is that at every `C`.

`ExecFunc.of_funcs_at` (C1): if each function of `P'` is a `FuncSimAt L R (ExecFunc L P)` of the
function of its name of `P`, then `P'`'s calls are `CallLe`-related to `P`'s; each function's proof
may use facts about the input's calls (a callee that never returns).  `ExecFunc.of_funcs`: the same
for a `FuncSim`.  By induction on the call depth (`Depth`), so no reflexivity or transitivity of
the relation is needed.
-/

namespace Fe.Sonatina.Cfg

variable {F B S T : Type} {Y : Syn F B S T}

/-- `Q` is a simulation of `f` (calls by `C`) by `f'` (calls by `C'`), results related by `E`
    (output first). -/
def Sim (L : Lang Y) (C' C : CallRel L) (f' f : F) (Q : L.BState → L.BState → Prop)
    (E : L.FO → L.FO → Prop) : Prop :=
  ∀ s' s n', Q s' s → OneBlock L C' f' s' n' →
    (∃ x, L.Excuse x ∧ ExecBlocksO L C f s (.halt x)) ∨
      match n' with
      | .next t' => ∃ t, Q t' t ∧ ∀ o, ExecBlocksO L C f t o → ExecBlocksO L C f s o
      | .done o' => ∃ o, ExecBlocksO L C f s o ∧ E o' o

theorem Sim.run {L : Lang Y} {C' C : CallRel L} {f' f : F} {Q : L.BState → L.BState → Prop}
    {E : L.FO → L.FO → Prop} (h : Sim L C' C f' f Q E) {s' : L.BState} {o' : L.FO}
    (hx : ExecBlocksO L C' f' s' o') :
    ∀ s, Q s' s → ∃ o, ExecBlocksO L C f s o ∧ ((∃ x, o = .halt x ∧ L.Excuse x) ∨ E o' o) := by
  induction hx with
  | next h₁ _ ih =>
    intro s hQ
    rcases h _ s _ hQ h₁ with ⟨x, hx, hs⟩ | ⟨t, hQt, hfol⟩
    · exact ⟨_, hs, .inl ⟨x, rfl, hx⟩⟩
    · obtain ⟨o, ho, e⟩ := ih t hQt
      exact ⟨o, hfol o ho, e⟩
  | done h₁ =>
    intro s hQ
    rcases h _ s _ hQ h₁ with ⟨x, hx, hs⟩ | ⟨o, ho, e⟩
    · exact ⟨_, hs, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨o, ho, .inr e⟩

/-! ## The fundamental lemma for blocks and functions -/

section fund

variable {L : Lang Y} {R : Rel L} {C' C : CallRel L}

/-- Block states related at a world: the same block, entered from the same block. -/
def Rel.cfg (R : Rel L) (ρ : R.W) (s' s : L.BState) : Prop :=
  s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ R.env ρ s'.1 s.1 ∧ R.st ρ s'.2.2.2 s.2.2.2

/-- Where one block of each goes, related. -/
def Rel.next (R : Rel L) (ρ : R.W) : Next L → Next L → Prop
  | .next t', .next t => ∃ ρ', R.le ρ ρ' ∧ R.cfg ρ' t' t
  | .done o', .done o => R.fres ρ o' o
  | _, _ => False

theorem OneBlock.fund (hF : R.Fund) (hC : CallLe R C' C) {f : F} {s' : L.BState} {n' : Next L}
    (h : OneBlock L C' f s' n') (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    (∃ x, L.Excuse x ∧ OneBlock L C f s (.done (.halt x))) ∨
      ∃ n, OneBlock L C f s n ∧ R.next ρ n' n := by
  obtain ⟨e, p, i, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund hF hC ρ e₁ st hr₁ hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | goto d st₃ =>
        obtain ⟨rfl, ρ'', hle', hst₃⟩ := hrr
        exact .inr ⟨_, .goto hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', rfl, rfl,
          hF.env_mono hle' he₂, hst₃⟩
      | ret vs st₃ => simp [Rel.tres] at hrr
      | halt x => simp [Rel.tres] at hrr
  | ret hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund hF hC ρ e₁ st hr₁ hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | ret vs st₃ =>
        obtain ⟨ρ'', hle', hvs, hst₃⟩ := hrr
        exact .inr ⟨_, .ret hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', hvs, hst₃⟩
      | goto d st₃ => simp [Rel.tres] at hrr
      | halt x => simp [Rel.tres] at hrr
  | halt hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund hF hC ρ e₁ st hr₁ hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | halt x => exact .inr ⟨_, .halt hb he₁ hb₀ hr, hrr⟩
      | goto d st₃ => simp [Rel.tres] at hrr
      | ret vs st₃ => simp [Rel.tres] at hrr
  | bodyHalt hb he hbody =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund hF hC ρ e₁ st hr₁ hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | cont e₂ st₂ => simp [Rel.bres] at hbr
    | halt x => exact .inr ⟨_, .bodyHalt hb he₁ hb₀, hbr⟩

theorem ExecBlocksO.fund (hF : R.Fund) (hC : CallLe R C' C) {f : F} {s' : L.BState} {o' : L.FO}
    (h : ExecBlocksO L C' f s' o') (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    ∃ o, ExecBlocksO L C f s o ∧ R.ref ρ o' o := by
  have sim : Sim L C' C f f (fun s' s => ∃ ρ', R.le ρ ρ' ∧ R.cfg ρ' s' s) (R.fres ρ) := by
    intro s' s n' ⟨ρ', hle, hs⟩ h₁
    rcases h₁.fund hF hC ρ' s hs with ⟨x, hx, h₂⟩ | ⟨n, h₂, hn⟩
    · exact .inl ⟨x, hx, .done h₂⟩
    · right
      cases n' <;> cases n <;> simp only [Rel.next] at hn
      · obtain ⟨ρ'', hle', ht⟩ := hn
        exact ⟨_, ⟨ρ'', R.le_trans hle hle', ht⟩, fun o ho => .next h₂ ho⟩
      · exact ⟨_, .done h₂, Rel.fres_weaken hle hn⟩
  obtain ⟨o, ho, e⟩ := sim.run h s ⟨ρ, R.le_refl ρ, hs⟩
  exact ⟨o, ho, e⟩

/-- A per-function refinement of `f` by `f'`, the input's calls answered by `C` and the output's
    by any `C'` that `CallLe` relates to it. -/
def FuncSimAt (L : Lang Y) (R : Rel L) (C : CallRel L) (f' f : F) : Prop :=
  ∀ C', CallLe R C' C → ∀ ρ args' args st' st o', List.Forall₂ (R.val ρ) args' args →
    R.st ρ st' st → ExecFuncO L C' f' args' st' o' → ∃ o, ExecFuncO L C f args st o ∧ R.ref ρ o' o

/-- A per-function refinement of `f` by `f'`, parametric in the calls. -/
abbrev FuncSim (L : Lang Y) (R : Rel L) (f' f : F) : Prop := ∀ C, FuncSimAt L R C f' f

/-- The fundamental lemma: a function refines itself. -/
theorem FuncSim.refl (hF : R.Fund) (f : F) : FuncSim L R f f := by
  intro C C' hC ρ args' args st' st o' hargs hst ⟨e, env', he, hp, hr⟩
  obtain ⟨env, hp₀, henv⟩ := hF.bindV (hF.env_empty ρ) hargs hp
  obtain ⟨o, ho, hor⟩ := hr.fund hF hC ρ (env, none, Y.bid e, st) ⟨rfl, rfl, henv, hst⟩
  exact ⟨o, ⟨e, env, he, hp₀, ho⟩, hor⟩

end fund

/-! ## Composition (C1) by call depth -/

section depth

variable {L : Lang Y}

theorem ExecBodyO.weaken {C₁ C₂ : CallRel L} (hC : ∀ g vs st o, C₁ g vs st o → C₂ g vs st o)
    {env : L.Env} {body : List S} {st : L.St} {b : L.BO} (h : ExecBodyO L C₁ env body st b) :
    ExecBodyO L C₂ env body st b := by
  induction h with
  | nil => exact .nil
  | step hs hb _ ih => exact .step hs hb ih
  | halt hs => exact .halt hs
  | call hs ha hc hb _ ih => exact .call hs ha (hC _ _ _ _ hc) hb ih
  | callHalt hs ha hc => exact .callHalt hs ha (hC _ _ _ _ hc)

theorem OneBlock.weaken {C₁ C₂ : CallRel L} (hC : ∀ g vs st o, C₁ g vs st o → C₂ g vs st o)
    {f : F} {s : L.BState} {n : Next L} (h : OneBlock L C₁ f s n) : OneBlock L C₂ f s n := by
  cases h with
  | goto hb he hbody ht => exact .goto hb he (hbody.weaken hC) ht
  | ret hb he hbody ht => exact .ret hb he (hbody.weaken hC) ht
  | halt hb he hbody ht => exact .halt hb he (hbody.weaken hC) ht
  | bodyHalt hb he hbody => exact .bodyHalt hb he (hbody.weaken hC)

theorem ExecBlocksO.weaken {C₁ C₂ : CallRel L} (hC : ∀ g vs st o, C₁ g vs st o → C₂ g vs st o)
    {f : F} {s : L.BState} {o : L.FO} (h : ExecBlocksO L C₁ f s o) : ExecBlocksO L C₂ f s o := by
  induction h with
  | next h₁ _ ih => exact .next (h₁.weaken hC) ih
  | done h₁ => exact .done (h₁.weaken hC)

/-- Calls of the module `P` answered with depth at most `n`. -/
def Depth (L : Lang Y) (P : String → Option F) : Nat → CallRel L
  | 0 => fun _ _ _ _ => False
  | n + 1 => fun g vs st o => ∃ f, P g = some f ∧ ExecFuncO L (Depth L P n) f vs st o

variable {P : String → Option F}

theorem Depth.succ : ∀ n g vs st o, Depth L P n g vs st o → Depth L P (n + 1) g vs st o
  | 0, _, _, _, _, h => h.elim
  | n + 1, _, _, _, _, ⟨f, hf, e, env, he, hp, hr⟩ =>
    ⟨f, hf, e, env, he, hp, hr.weaken (Depth.succ n)⟩

theorem Depth.mono {n m : Nat} (h : n ≤ m) :
    ∀ g vs st o, Depth L P n g vs st o → Depth L P m g vs st o := by
  induction h with
  | refl => exact fun _ _ _ _ h => h
  | step _ ih => exact fun g vs st o h => Depth.succ _ g vs st o (ih g vs st o h)

/-- Every run of the module has a finite call depth. -/
theorem ExecFunc.depth {g : String} {args : List L.V} {st : L.St} {o : L.FO}
    (h : ExecFunc L P g args st o) : ∃ n, Depth L P n g args st o := by
  refine ExecFunc.rec
    (motive_1 := fun env body st b _ => ∃ n, ExecBodyO L (Depth L P n) env body st b)
    (motive_2 := fun f s o _ => ∃ n, ExecBlocksO L (Depth L P n) f s o)
    (motive_3 := fun g args st o _ => ∃ n, Depth L P n g args st o)
    (nil := ⟨0, .nil⟩)
    (step := fun hs hb _ ⟨n, hr⟩ => ⟨n, .step hs hb hr⟩)
    (halt := fun hs => ⟨0, .halt hs⟩)
    (call := fun hs ha _ hb _ ⟨n₁, hc⟩ ⟨n₂, hr⟩ =>
      ⟨max n₁ n₂, .call hs ha (Depth.mono (Nat.le_max_left _ _) _ _ _ _ hc) hb
        (hr.weaken (Depth.mono (Nat.le_max_right _ _)))⟩)
    (callHalt := fun hs ha _ ⟨n, hc⟩ => ⟨n, .callHalt hs ha hc⟩)
    (goto := fun hb he _ ht _ ⟨n₁, hbody⟩ ⟨n₂, hr⟩ =>
      ⟨max n₁ n₂, .next (.goto hb he (hbody.weaken (Depth.mono (Nat.le_max_left _ _))) ht)
        (hr.weaken (Depth.mono (Nat.le_max_right _ _)))⟩)
    (ret := fun hb he _ ht ⟨n, hbody⟩ => ⟨n, .done (.ret hb he hbody ht)⟩)
    (thalt := fun hb he _ ht ⟨n, hbody⟩ => ⟨n, .done (.halt hb he hbody ht)⟩)
    (bodyHalt := fun hb he _ ⟨n, hbody⟩ => ⟨n, .done (.bodyHalt hb he hbody)⟩)
    (mk := fun hf he hp _ ⟨n, hr⟩ => ⟨n + 1, _, hf, _, _, he, hp, hr⟩)
    h

/-- Composition (C1): when each function of `P'` is a `FuncSimAt` the calls of `P` of the function
    of its name of `P`, the two modules answer related calls relatedly. -/
theorem ExecFunc.of_funcs_at {R : Rel L} {P' : String → Option F}
    (hP : ∀ g f', P' g = some f' → ∃ f, P g = some f ∧ FuncSimAt L R (ExecFunc L P) f' f) :
    CallLe R (ExecFunc L P') (ExecFunc L P) := by
  have key : ∀ n, CallLe R (Depth L P' n) (ExecFunc L P) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ _ _ h; exact h.elim
    | succ n ih =>
      intro ρ g vs' vs st' st o' hv hs ⟨f', hf', hx⟩
      obtain ⟨f, hf, hsim⟩ := hP g f' hf'
      obtain ⟨o, ho, hr⟩ := hsim _ ih ρ vs' vs st' st o' hv hs hx
      exact ⟨o, ho.inline hf, hr⟩
  intro ρ g vs' vs st' st o' hv hs h
  obtain ⟨n, hd⟩ := h.depth
  exact key n ρ g vs' vs st' st o' hv hs hd

/-- Composition (C1): when each function of `P'` is a `FuncSim` of the function of its name of
    `P`, the two modules answer related calls relatedly. -/
theorem ExecFunc.of_funcs {R : Rel L} {P' : String → Option F}
    (hP : ∀ g f', P' g = some f' → ∃ f, P g = some f ∧ FuncSim L R f' f) :
    CallLe R (ExecFunc L P') (ExecFunc L P) :=
  ExecFunc.of_funcs_at fun g f' hg => by
    obtain ⟨f, hf, hsim⟩ := hP g f' hg
    exact ⟨f, hf, hsim _⟩

end depth

end Fe.Sonatina.Cfg
