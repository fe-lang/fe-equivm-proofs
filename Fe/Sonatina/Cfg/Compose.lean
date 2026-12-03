import Fe.Sonatina.Cfg.Tunnel

/-!
# Composing two function checkers through an inferred intermediate function (`s3/merge`)

A step of a pass that does two kinds of edit at once (dead code elimination that also removes the
blocks it empties, `CfgCleanup`'s merges and removals after a statement-level cleanup) can be checked
as two hops: `f` to an intermediate function `g` by one checker, `g` to the output `f'` by another.  The
intermediate function is inferred by an untrusted function from the pair `(f, f')`; each hop is checked
by a proved checker, and the soundness of the composition is the composition of the two `FuncSim`s.

- `FuncSim.trans_eqWith`: `FuncSim` composes, for the relations that relate values, states and
  outcomes by equality and differ only in their environments (`Rel.eqWith`: `Rel.eq` and `Rel.eqSub`).
  `FuncSim`'s statement does not mention the environment relation (it is used inside its proof), so the
  two hops may be at different ones (equal environments; the output's binding less) and the composition
  is at either.
- `checkVia c₁ c₂ infer f f'`: the wrapper.  `infer f f'` returns `g`; `c₁ f g` (the checker of the
  first hop: `g` is the output of `f`) and `c₂ g f'` (`f'` is the output of `g`) must both hold.
  `checkVia_funcSim` says that when each checker is sound (accepted pairs are `FuncSim`s, in the language
  `L`) the composition is.  Nothing is assumed of `infer`.
-/

namespace Fe.Sonatina.Cfg

variable {F B S T : Type} {Y : Syn F B S T}

/-- A call relation answers related calls, related by equality, by itself. -/
theorem CallLe.refl_eqWith {L : Lang Y} {E : L.Env → L.Env → Prop} (C : CallRel L) :
    CallLe (Rel.eqWith L E) C C := by
  intro ρ g vs' vs st' st o' hv hs hc
  obtain rfl := Rel.eqWith_vals hv
  obtain rfl : st' = st := hs
  exact ⟨o', hc, .inr (Rel.eqWith_fres_refl o')⟩

/-- The input's result excuses the output's, or they are equal: `ref` for the relations by equality. -/
theorem Rel.eqWith_ref {L : Lang Y} {E : L.Env → L.Env → Prop} {ρ : Unit} {o' o : L.FO} :
    (Rel.eqWith L E).ref ρ o' o ↔ ((∃ x, o = .halt x ∧ L.Excuse x) ∨ o' = o) := by
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr (Rel.eqWith_fres h)
  · rintro (h | rfl)
    · exact .inl h
    · exact .inr (Rel.eqWith_fres_refl o')

/-- `FuncSim` composes: `f'` refines `g` and `g` refines `f`, so `f'` refines `f`.  The three
    relations may differ in their environments. -/
theorem FuncSim.trans_eqWith {L : Lang Y} {E₁ E₂ E₃ : L.Env → L.Env → Prop} {f' g f : F}
    (h₁ : FuncSim L (Rel.eqWith L E₁) f' g) (h₂ : FuncSim L (Rel.eqWith L E₂) g f) :
    FuncSim L (Rel.eqWith L E₃) f' f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨og, hg, hog⟩ := h₁ C C' hC ρ args' args' st' st' o' (Rel.forall₂_eq _) rfl h
  obtain ⟨o, ho, hoo⟩ := h₂ C C (CallLe.refl_eqWith C) ρ args' args' st' st' og
    (Rel.forall₂_eq _) rfl hg
  refine ⟨o, ho, Rel.eqWith_ref.2 ?_⟩
  rcases Rel.eqWith_ref.1 hoo with hx | rfl
  · exact .inl hx
  · rcases Rel.eqWith_ref.1 hog with ⟨x, rfl, hx⟩ | rfl
    · exact .inl ⟨x, rfl, hx⟩
    · exact .inr rfl

/-- The check of two hops through an inferred intermediate function: `infer f f'` gives `g`, the
    first checker accepts `f` to `g` (`g` is the output of `f`) and the second `g` to `f'`. -/
def checkVia (c₁ c₂ : F → F → Bool) (infer : F → F → Option F) (f f' : F) : Bool :=
  match infer f f' with
  | some g => c₁ f g && c₂ g f'
  | none => false

/-- Two sound checkers composed through any inferred function are sound: the pair is a `FuncSim`
    in the language `L`, at the relation by equality of either environment relation. -/
theorem checkVia_funcSim {L : Lang Y} {E₁ E₂ E₃ : L.Env → L.Env → Prop} {c₁ c₂ : F → F → Bool}
    (s₁ : ∀ f g, c₁ f g = true → FuncSim L (Rel.eqWith L E₁) g f)
    (s₂ : ∀ g f', c₂ g f' = true → FuncSim L (Rel.eqWith L E₂) f' g)
    {infer : F → F → Option F} {f f' : F} (h : checkVia c₁ c₂ infer f f' = true) :
    FuncSim L (Rel.eqWith L E₃) f' f := by
  unfold checkVia at h
  rcases hg : infer f f' with _ | g
  · rw [hg] at h; cases h
  · rw [hg] at h
    simp only [Bool.and_eq_true] at h
    exact FuncSim.trans_eqWith (s₂ g f' h.2) (s₁ f g h.1)

/-- Three hops: the same through two inferred functions. -/
def checkVia3 (c₁ c₂ c₃ : F → F → Bool) (infer : F → F → Option (F × F)) (f f' : F) : Bool :=
  match infer f f' with
  | some (g₁, g₂) => c₁ f g₁ && c₂ g₁ g₂ && c₃ g₂ f'
  | none => false

theorem checkVia3_funcSim {L : Lang Y} {E : L.Env → L.Env → Prop} {c₁ c₂ c₃ : F → F → Bool}
    (s₁ : ∀ f g, c₁ f g = true → FuncSim L (Rel.eqWith L E) g f)
    (s₂ : ∀ f g, c₂ f g = true → FuncSim L (Rel.eqWith L E) g f)
    (s₃ : ∀ f g, c₃ f g = true → FuncSim L (Rel.eqWith L E) g f)
    {infer : F → F → Option (F × F)} {f f' : F} (h : checkVia3 c₁ c₂ c₃ infer f f' = true) :
    FuncSim L (Rel.eqWith L E) f' f := by
  unfold checkVia3 at h
  rcases hg : infer f f' with _ | ⟨g₁, g₂⟩
  · rw [hg] at h; cases h
  · rw [hg] at h
    simp only [Bool.and_eq_true] at h
    exact FuncSim.trans_eqWith (E₁ := E) (E₂ := E) (E₃ := E) (s₃ g₂ f' h.2)
      (FuncSim.trans_eqWith (E₁ := E) (E₂ := E) (E₃ := E) (s₂ g₁ g₂ h.1.2) (s₁ f g₁ h.1.1))

end Fe.Sonatina.Cfg
