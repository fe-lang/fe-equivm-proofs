import Fe.Sonatina.Cfg.HInst

/-!
# The values a run binds fit the types they are declared at

H is typed (`Sem.lean` I10): `bindVals` binds a value to a variable only if it fits the declared type.  So along
any run of a function whose variables are each declared once (SSA), every bound variable holds a value of its
declared type: `EnvFits structs f env`.  The run of a block keeps it: the phis and the statements bind through
`bindVals`, and a call binds its results the same way.  A pass that reads a variable's value as of a type it is
declared at (the operand of an `i256` store is of width 256) needs no other fact about the run.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The declarations of a function: its parameters, then block by block the results of its phis and of its
    statements. -/
def declsOf (f : H.HFunc) : List (Nat × Ty) :=
  f.params ++ f.blocks.flatMap fun b => b.phis.map (fun φ => (φ.dst, φ.ty)) ++ b.body.flatMap (·.dsts)

/-- Each variable of the function is declared once. -/
def DeclsNodup (f : H.HFunc) : Prop := ((declsOf f).map (·.1)).Nodup

instance (f : H.HFunc) : Decidable (DeclsNodup f) := inferInstanceAs (Decidable (List.Nodup _))

/-- Every variable the function declares that the environment binds holds a value of its declared type. -/
def EnvFits (structs : List (String × List Ty)) (f : H.HFunc) (env : H.HEnv) : Prop :=
  ∀ x ty v, (x, ty) ∈ declsOf f → env[x]? = some v → v.fitsIn structs ty = true

theorem EnvFits.empty (structs : List (String × List Ty)) (f : H.HFunc) : EnvFits structs f {} := by
  intro x ty v _ h
  simp at h

theorem declsOf_param {f : H.HFunc} {d : Nat × Ty} (h : d ∈ f.params) : d ∈ declsOf f :=
  List.mem_append_left _ h

theorem declsOf_phi {f : H.HFunc} {b : H.HBlock} (hb : b ∈ f.blocks) {φ : Phi} (h : φ ∈ b.phis) :
    (φ.dst, φ.ty) ∈ declsOf f := by
  unfold declsOf
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ ?_⟩)
  exact List.mem_map.mpr ⟨φ, h, rfl⟩

theorem declsOf_dst {f : H.HFunc} {b : H.HBlock} (hb : b ∈ f.blocks) {s : H.HStmt} (hs : s ∈ b.body)
    {d : Nat × Ty} (h : d ∈ s.dsts) : d ∈ declsOf f := by
  unfold declsOf
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ ?_⟩)
  exact List.mem_flatMap.mpr ⟨s, hs, h⟩

theorem nodup_map_inj {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → g a = g b → a = b := by
  intro l
  induction l with
  | nil => intro _ a b ha; cases ha
  | cons x l ih =>
    intro hn a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hx, hn'⟩ := hn
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', hab.symm⟩ hx
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd ⟨a, ha', hab⟩ hx
      · exact ih hn' ha' hb' hab

theorem foldl_insert_get :
    ∀ (l : List ((Nat × Ty) × H.Val)) (env : H.HEnv) (x : Nat) (v : H.Val),
      (l.foldl (fun env p => env.insert p.1.1 p.2) env)[x]? = some v →
      (∃ p ∈ l, p.1.1 = x ∧ p.2 = v) ∨ env[x]? = some v
  | [], env, x, v, h => Or.inr h
  | p :: l, env, x, v, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_get l _ x v h with ⟨q, hq, hx, hv⟩ | h'
    · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hx, hv⟩
    · rw [insert_get] at h'
      by_cases hc : p.1.1 = x
      · simp only [hc, ite_true] at h'
        exact Or.inl ⟨p, List.mem_cons_self .., hc, Option.some.inj h'⟩
      · simp only [hc, ite_false] at h'
        exact Or.inr h'

/-- Binding values to declared variables keeps `EnvFits`: a value is bound only if it fits its type. -/
theorem EnvFits.bindVals {structs : List (String × List Ty)} {f : H.HFunc} {env env' : H.HEnv}
    {dsts : List (Nat × Ty)} {vals : List H.Val} (hn : DeclsNodup f)
    (hd : ∀ d ∈ dsts, d ∈ declsOf f) (h : EnvFits structs f env)
    (hb : H.bindVals structs env dsts vals = some env') : EnvFits structs f env' := by
  unfold H.bindVals at hb
  split at hb
  · next hc =>
    cases hb
    intro x ty v hx hv
    rcases foldl_insert_get _ _ x v hv with ⟨p, hp, hpx, hpv⟩ | h0
    · simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hfit := hc.2 p hp
      have hpd : p.1 ∈ dsts := (List.of_mem_zip hp).1
      have hty : p.1 = (x, ty) := nodup_map_inj hn (hd _ hpd) hx hpx
      rw [← hpv]
      rw [hty] at hfit
      exact hfit
    · exact h x ty v hx h0
  · cases hb

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- Entering a block keeps `EnvFits`. -/
theorem EnvFits.enter {f : H.HFunc} (hn : DeclsNodup f) {b : H.HBlock} (hb : b ∈ f.blocks)
    {env env₁ : H.HEnv} {prev : Option Nat} (h : EnvFits c.structs f env)
    (he : (HLang c I).enter env prev b = some env₁) : EnvFits c.structs f env₁ := by
  unfold Lang.enter at he
  obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp he
  refine EnvFits.bindVals hn (fun d hd => ?_) h hbv
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
  exact declsOf_phi hb hφ

/-- The parameters bound at a call keep `EnvFits`. -/
theorem EnvFits.entry {f : H.HFunc} (hn : DeclsNodup f) {args : List H.Val} {env : H.HEnv}
    (he : (HLang c I).bindV {} (hSyn.params f) args = some env) : EnvFits c.structs f env :=
  EnvFits.bindVals hn (fun _ hd => declsOf_param hd) (EnvFits.empty _ _) he

/-- A run of statements of a block of the function keeps `EnvFits`, calls included: a call binds its
    results through `bindVals`. -/
theorem EnvFits.execBodyO {C : CallRel (HLang c I)} {f : H.HFunc} (hn : DeclsNodup f) {b : H.HBlock}
    (hb : b ∈ f.blocks) {env : (HLang c I).Env} {ss : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env ss st o) :
    (∀ s ∈ ss, s ∈ b.body) → EnvFits c.structs f env → ∀ env' st', o = .cont env' st' →
      EnvFits c.structs f env' := by
  induction h with
  | nil => intro _ hf env' st' h; cases h; exact hf
  | step hs hb' _ ih =>
    intro hss hf env' st' h
    exact ih (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (EnvFits.bindVals hn (fun d hd => declsOf_dst hb (hss _ (List.mem_cons_self ..)) hd) hf hb')
      env' st' h
  | halt hs => intro _ _ env' st' h; cases h
  | call hs ha hc hb' _ ih =>
    intro hss hf env' st' h
    exact ih (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (EnvFits.bindVals hn (fun d hd => declsOf_dst hb (hss _ (List.mem_cons_self ..)) hd) hf hb')
      env' st' h
  | callHalt hs ha hc => intro _ _ env' st' h; cases h

/-- A block of the function that goes on keeps `EnvFits`. -/
theorem EnvFits.oneBlock {C : CallRel (HLang c I)} {f : H.HFunc} (hn : DeclsNodup f)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n)
    (hs : EnvFits c.structs f s.1) : ∀ t, n = .next t → EnvFits c.structs f t.1 := by
  cases h with
  | goto hb he hbody ht =>
    intro t h
    cases h
    have hbm : _ ∈ f.blocks := List.mem_of_find?_eq_some hb
    exact EnvFits.execBodyO hn hbm hbody (fun _ h => h) (EnvFits.enter hn hbm hs he) _ _ rfl
  | ret hb he hbody ht => intro t h; cases h
  | halt hb he hbody ht => intro t h; cases h
  | bodyHalt hb he hbody => intro t h; cases h

end run

end Fe.Sonatina.Cfg
