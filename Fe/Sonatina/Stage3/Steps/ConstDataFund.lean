import Fe.Sonatina.Stage3.Steps.ConstDataFunc

/-!
# The fundamental lemma for the statements a predicate holds of (`s3/constdata`, stage 3)

`Cfg/Conv.lean`'s `Fund` and the lemmas built on it (`ExecBodyO.fund2` to `funcSimConv_refl`) with the law for statements asked only of
the statements `good` holds of: a function left alone by a pass that changes the context (the globals and the symbols) runs the same in
both, as far as its statements read none of what changed.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-- `Fund`, with the statement law for the statements `good` holds of. -/
structure FundOn {L' L : Lang Y} (good : S → Prop) (R : Rel2 L' L) : Prop where
  env_mono : ∀ {ρ ρ' e' e}, R.le ρ ρ' → R.env ρ e' e → R.env ρ' e' e
  env_empty : ∀ ρ, R.env ρ {} {}
  evalOp : ∀ {ρ e' e o v'}, R.env ρ e' e → L'.evalOp e' o = some v' →
    ∃ v, L.evalOp e o = some v ∧ R.val ρ v' v
  bindV : ∀ {ρ e' e ds vs' vs e₁'}, R.env ρ e' e → List.Forall₂ (R.val ρ) vs' vs →
    L'.bindV e' ds vs' = some e₁' → ∃ e₁, L.bindV e ds vs = some e₁ ∧ R.env ρ e₁' e₁
  stmt : ∀ {ρ e' e st' st s r'}, good s → R.env ρ e' e → R.st ρ st' st → L'.stmt e' st' s r' →
    ∃ r, L.stmt e st s r ∧ R.sres ρ r' r
  term : ∀ {ρ e' e st' st t r'}, R.env ρ e' e → R.st ρ st' st → L'.term e' st' t r' →
    ∃ r, L.term e st t r ∧ R.tres ρ r' r

section fundOn

variable {L' L : Lang Y} {R : Rel2 L' L} {good : S → Prop} {C' : CallRel L'} {C : CallRel L}

theorem FundOn.mapM (hF : FundOn good R) {ρ : R.W} {e' : L'.Env} {e : L.Env} (he : R.env ρ e' e) :
    ∀ {as : List Operand} {vs' : List L'.V}, as.mapM (L'.evalOp e') = some vs' →
      ∃ vs, as.mapM (L.evalOp e) = some vs ∧ List.Forall₂ (R.val ρ) vs' vs
  | [], vs', h => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : L'.evalOp e' a with _ | v'
    · rw [ha] at h; simp at h
    rcases hl : as.mapM (L'.evalOp e') with _ | ws'
    · rw [ha, hl] at h; simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := hF.evalOp he ha
    obtain ⟨ws, hws, hrs⟩ := hF.mapM he hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩


theorem FundOn.enter (hF : FundOn good R) {ρ : R.W} {e' : L'.Env} {e : L.Env} (he : R.env ρ e' e)
    (prev : Option Nat) (b : B) {e₁' : L'.Env} (h : L'.enter e' prev b = some e₁') :
    ∃ e₁, L.enter e prev b = some e₁ ∧ R.env ρ e₁' e₁ := by
  unfold Lang.enter at h ⊢
  rcases hm : (Y.phis b).mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') with _ | vs'
  · rw [hm] at h; cases h
  rw [hm] at h
  have key : ∀ (ps : List Phi) {vs' : List L'.V},
      ps.mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') = some vs' →
      ∃ vs, ps.mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e) = some vs ∧
        List.Forall₂ (R.val ρ) vs' vs := by
    intro ps
    induction ps with
    | nil => intro vs' h; simp at h; subst h; exact ⟨[], rfl, .nil⟩
    | cons φ ps ih =>
      intro vs' h
      rw [List.mapM_cons] at h
      rcases hφ : prev >>= Steps.inc φ >>= L'.evalOp e' with _ | v'
      · rw [hφ] at h; simp at h
      rcases hl : ps.mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') with _ | ws'
      · rw [hφ, hl] at h; simp at h
      rw [hφ, hl] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨ws, hws, hrs⟩ := ih hl
      rcases hp : prev >>= Steps.inc φ with _ | o
      · rw [hp] at hφ; cases hφ
      rw [hp] at hφ
      obtain ⟨v, hv, hr⟩ := hF.evalOp he hφ
      refine ⟨v :: ws, ?_, .cons hr hrs⟩
      rw [List.mapM_cons, hp, hws]
      simp [hv]
  obtain ⟨vs, hvs, hr⟩ := key _ hm
  rw [hvs]
  exact hF.bindV he hr h


theorem ExecBodyO.fundOn {G : String → Prop} (hF : FundOn good R) (hC : CallLe2 R G C' C)
    {e' : L'.Env} {body : List S} {st' : L'.St} {b' : L'.BO}
    (h : ExecBodyO L' C' e' body st' b') :
    (∀ s ∈ body, ∀ g as, Y.call? s = some (g, as) → G g) → (∀ s ∈ body, good s) →
    ∀ ρ e st, R.env ρ e' e → R.st ρ st' st →
      ∃ b, ExecBodyO L C e body st b ∧ R.bref ρ b' b := by
  induction h with
  | nil => intro _ _ ρ e st he hs; exact ⟨_, .nil, .inr ⟨ρ, R.le_refl ρ, he, hs⟩⟩
  | step h hb _ ih =>
    intro hG hgd ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt (hgd _ (List.mem_cons_self ..)) he hs h
    cases r with
    | halt x => exact ⟨_, .halt hr, .inl ⟨x, rfl, hrel⟩⟩
    | ok vs st₁ =>
      obtain ⟨ρ', hle, hvs, hst⟩ := hrel
      obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hvs hb
      obtain ⟨b, hrest, hbr⟩ := ih (fun s hs => hG s (List.mem_cons_of_mem _ hs)) (fun s hs => hgd s (List.mem_cons_of_mem _ hs)) ρ' e₁ st₁
        hrel₁ hst
      exact ⟨b, .step hr he₁ hrest, Rel2.bref_weaken hle hbr⟩
  | halt h =>
    intro hG hgd ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt (hgd _ (List.mem_cons_self ..)) he hs h
    cases r with
    | ok vs st₁ => simp [Rel2.sres] at hrel
    | halt x => exact ⟨_, .halt hr, .inr hrel⟩
  | call hs ha hc hb _ ih =>
    intro hG hgd ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ (hG _ (List.mem_cons_self ..) _ _ hs) hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | halt x => simp [Rel2.fres] at hor
      | ret rs st₁ =>
        obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
        obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hrs hb
        obtain ⟨b, hrest, hbr⟩ := ih (fun s hs => hG s (List.mem_cons_of_mem _ hs)) (fun s hs => hgd s (List.mem_cons_of_mem _ hs)) ρ' e₁ st₁
          hrel₁ hst₁
        exact ⟨b, .call hs hvs ho he₁ hrest, Rel2.bref_weaken hle hbr⟩
  | callHalt hs ha hc =>
    intro hG hgd ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ (hG _ (List.mem_cons_self ..) _ _ hs) hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | ret rs st₁ => simp [Rel2.fres] at hor
      | halt x => exact ⟨_, .callHalt hs hvs ho, .inr hor⟩


theorem OneBlock.fundOn {G : String → Prop} (hF : FundOn good R) (hC : CallLe2 R G C' C) {f : F}
    {s' : L'.BState} {n' : Next L'} (h : OneBlock L' C' f s' n') (hG : CallsIn Y G f) (hgd : ∀ b ∈ Y.blocks f, ∀ s ∈ Y.body b, good s)
    (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    (∃ x, L.Excuse x ∧ OneBlock L C f s (.done (.halt x))) ∨
      ∃ n, OneBlock L C f s n ∧ R.next ρ n' n := by
  obtain ⟨e, p, i, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fundOn hF hC (hG _ (List.mem_of_find?_eq_some hb)) (hgd _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | goto d st₃ =>
        obtain ⟨rfl, ρ'', hle', hst₃⟩ := hrr
        exact .inr ⟨_, .goto hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', rfl, rfl,
          hF.env_mono hle' he₂, hst₃⟩
      | ret vs st₃ => simp [Rel2.tres] at hrr
      | halt x => simp [Rel2.tres] at hrr
  | ret hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fundOn hF hC (hG _ (List.mem_of_find?_eq_some hb)) (hgd _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | ret vs st₃ =>
        obtain ⟨ρ'', hle', hvs, hst₃⟩ := hrr
        exact .inr ⟨_, .ret hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', hvs, hst₃⟩
      | goto d st₃ => simp [Rel2.tres] at hrr
      | halt x => simp [Rel2.tres] at hrr
  | halt hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fundOn hF hC (hG _ (List.mem_of_find?_eq_some hb)) (hgd _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | halt x => exact .inr ⟨_, .halt hb he₁ hb₀ hr, hrr⟩
      | goto d st₃ => simp [Rel2.tres] at hrr
      | ret vs st₃ => simp [Rel2.tres] at hrr
  | bodyHalt hb he hbody =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fundOn hF hC (hG _ (List.mem_of_find?_eq_some hb)) (hgd _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | cont e₂ st₂ => simp [Rel2.bres] at hbr
    | halt x => exact .inr ⟨_, .bodyHalt hb he₁ hb₀, hbr⟩


theorem ExecBlocksO.fundOn {G : String → Prop} (hF : FundOn good R) (hC : CallLe2 R G C' C) {f : F}
    {s' : L'.BState} {o' : L'.FO} (h : ExecBlocksO L' C' f s' o') (hG : CallsIn Y G f) (hgd : ∀ b ∈ Y.blocks f, ∀ s ∈ Y.body b, good s)
    (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    ∃ o, ExecBlocksO L C f s o ∧ R.ref ρ o' o := by
  have sim : Sim2 L' L C' C f f (fun s' s => ∃ ρ', R.le ρ ρ' ∧ R.cfg ρ' s' s) (R.fres ρ) := by
    intro s' s n' ⟨ρ', hle, hs⟩ h₁
    rcases h₁.fundOn hF hC hG hgd ρ' s hs with ⟨x, hx, h₂⟩ | ⟨n, h₂, hn⟩
    · exact .inl ⟨x, hx, .done h₂⟩
    · right
      cases n' <;> cases n <;> simp only [Rel2.next] at hn
      · obtain ⟨ρ'', hle', ht⟩ := hn
        exact ⟨_, ⟨ρ'', R.le_trans hle hle', ht⟩, fun o ho => .next h₂ ho⟩
      · exact ⟨_, .done h₂, Rel2.fres_weaken hle hn⟩
  obtain ⟨o, ho, e⟩ := sim.run h s ⟨ρ, R.le_refl ρ, hs⟩
  exact ⟨o, ho, e⟩


/-- `funcSimConv_refl` for the statements `good` holds of. -/
theorem funcSimConv_reflOn {G : String → Prop} (hF : FundOn good R) {K : String → Conv R} {g : String}
    {C : CallRel L} {f : F} (hg : (Conv.id R).Serves (K g))
    (hK : ∀ g', G g' → (K g').Serves (Conv.id R)) (hG : CallsIn Y G f) (hgd : ∀ b ∈ Y.blocks f, ∀ s ∈ Y.body b, good s) :
    FuncSimConv K g C f f := by
  intro C' hC ρ c o' hpre ⟨e, env', he, hp, hr⟩
  obtain ⟨hargs, hst⟩ := hg.1 ρ c hpre
  obtain ⟨env, hp₀, henv⟩ := hF.bindV (hF.env_empty ρ) hargs hp
  obtain ⟨o, ho, hor⟩ := hr.fundOn hF (hC.callLe2 hK) hG hgd ρ (env, none, Y.bid e, c.st)
    ⟨rfl, rfl, henv, hst⟩
  exact ⟨o, ⟨e, env, he, hp₀, ho⟩, hor.imp id fun h => hg.2 ρ c o' o ((Conv.id_post R _ _ _ _).mpr h)⟩


end fundOn

end Fe.Sonatina.Cfg
