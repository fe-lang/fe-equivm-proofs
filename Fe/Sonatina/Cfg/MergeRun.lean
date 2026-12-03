import Fe.Sonatina.Cfg.MergeCheck

/-!
# The runs the merging check matches (`s3/merge`)

The input's runs that stand for one output block, for the check of `Cfg/MergeCheck.lean`:

- `chain_run`, `chain_halt`: the output block's statements are those of a run of input blocks
  (`ChainOK`); the input runs the blocks one after the other, each entered from the one before with no
  phi, and the last block's terminator is where the output block's goes.
- `path_run`: from a slot's target through the removed forwarding blocks (`PathOK`) to the block the
  output has.  A removed block's phis are evaluated by the input (one operand per phi, at the block it
  is entered from), and the output never does; the input's environment grows by their destinations.
  The input run exists when the output's `enter` of the target succeeds: each phi of a removed block is
  used by the next block's phis (`hopsOk`, `ch`), so the output evaluates its operand (resolved through
  the earlier blocks, `resolveOp`) and the value fits the type that the output binds it at.
- `arrive`: the target's `enter` in the input, from the end of the path, is the output's, with an
  environment that has all of the output's.

The laws of a language this needs (`MergeLang`) are those of its environments: an operand is a
variable or an immediate, `bindV` changes the destinations only, binds them to their values when they
are distinct, and succeeds when each value fits its type.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-! ## Laws -/

/-- What the merging check needs of a language: `Tunnel`'s (binding nothing keeps the environment, a
    `jump` always goes to its target), and about its environments. -/
structure MergeLang {Y : Syn F B S T} (L : Lang Y) : Prop extends TunLang L where
  evalOp_var : ∀ (e : L.Env) (k : Nat), L.evalOp e (.var k) = e[k]?
  evalOp_imm : ∀ (e e' : L.Env) (b n : Nat), L.evalOp e (.imm b n) = L.evalOp e' (.imm b n)
  bindV_ne : ∀ {e : L.Env} {ds : List (Nat × Ty)} {vs : List L.V} {e₁ : L.Env},
    L.bindV e ds vs = some e₁ → ∀ k, k ∉ ds.map (·.1) → e₁[k]? = e[k]?
  bindV_get : ∀ {e : L.Env} {ds : List (Nat × Ty)} {vs : List L.V} {e₁ : L.Env},
    L.bindV e ds vs = some e₁ → (ds.map (·.1)).Nodup →
      ∀ {j : Nat} {d : Nat × Ty} {v : L.V}, ds[j]? = some d → vs[j]? = some v → e₁[d.1]? = some v
  fits : ∃ Fits : Ty → L.V → Prop, ∀ (e : L.Env) (ds : List (Nat × Ty)) (vs : List L.V),
    (∃ e₁, L.bindV e ds vs = some e₁) ↔
      (ds.length = vs.length ∧ List.Forall₂ (fun d v => Fits d.2 v) ds vs)

/-! ## Small list lemmas -/

theorem mg_forall₂_and {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ S l m →
      List.Forall₂ (fun a b => R a b ∧ S a b) l m
  | _, _, .nil, .nil => .nil
  | _, _, .cons h hs, .cons h' hs' => .cons ⟨h, h'⟩ (mg_forall₂_and hs hs')

theorem mg_forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {a : α}, a ∈ l → ∃ b, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h hs, _, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, h⟩
    · exact mg_forall₂_mem_left hs ha

theorem mg_forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {j : Nat} {a : α}, l[j]? = some a →
      ∃ b, m[j]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h hs, 0, a, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, j + 1, a, ha => by
    simp only [List.getElem?_cons_succ] at ha ⊢
    exact mg_forall₂_getElem? hs ha

theorem mg_mapM_forall₂ {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM g = some bs ↔ List.Forall₂ (fun a b => g a = some b) l bs
  | [], bs => by
    constructor
    · intro h
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact .nil
    · intro h
      cases h; rfl
  | a :: l, bs => by
    constructor
    · intro h
      rw [List.mapM_cons] at h
      rcases hg : g a with _ | b
      · rw [hg] at h; simp at h
      rcases hl : l.mapM g with _ | bs'
      · rw [hg, hl] at h; simp at h
      rw [hg, hl] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact .cons hg (mg_mapM_forall₂.1 hl)
    · intro h
      cases h with
      | cons hg hs =>
        rw [List.mapM_cons, hg, mg_mapM_forall₂.2 hs]
        rfl

theorem mg_mapM_exists {α β : Type} {g : α → Option β} {P : α → β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, g a = some b ∧ P a b) →
      ∃ bs, l.mapM g = some bs ∧ List.Forall₂ P l bs
  | [], _ => ⟨[], rfl, .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb, hP⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs, hPs⟩ := mg_mapM_exists (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    refine ⟨b :: bs, ?_, .cons hP hPs⟩
    rw [List.mapM_cons, hb, hbs]
    rfl

theorem mg_find_dst {ps : List Phi} (hnd : (ps.map (·.dst)).Nodup) {φ : Phi} (hφ : φ ∈ ps) :
    ps.find? (·.dst == φ.dst) = some φ := by
  induction ps with
  | nil => cases hφ
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hp : p.dst = φ.dst
    · have : p = φ := by
        rcases List.mem_cons.1 hφ with h | h
        · exact h.symm
        · exact absurd (hp ▸ List.mem_map_of_mem h) hnd.1
      simp [this]
    · have hne : (p.dst == φ.dst) = false := by simpa using hp
      rw [hne]
      refine ih hnd.2 ?_
      rcases List.mem_cons.1 hφ with h | h
      · exact absurd (h ▸ rfl) hp
      · exact h

theorem removedFresh_facts {X : MCtx B} {f' : F} {rb : B}
    (h : removedFresh Y X f' rb = true) (hk : X.kept (Y.bid rb) = false) :
    ((Y.phis rb).map (·.dst)).Nodup ∧ ∀ φ ∈ Y.phis rb, defsB Y f' φ.dst = false := by
  unfold removedFresh at h
  simp only [hk, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨hnd, hall⟩
  · rw [h]; simp
  · exact ⟨hnd, hall⟩

theorem Syn.block?_bid {f : F} {id : Nat} {b : B} (h : Y.block? f id = some b) : Y.bid b = id := by
  unfold Syn.block? at h
  simpa using List.find?_some h

theorem Syn.block?_mem {f : F} {id : Nat} {b : B} (h : Y.block? f id = some b) : b ∈ Y.blocks f :=
  List.mem_of_find?_eq_some h

theorem hopsOk_tail {tin : List Phi} {rb : B} {p : Nat} {hs : List (B × Nat)}
    (h : hopsOk Y tin ((rb, p) :: hs) = true) : hopsOk Y tin hs = true := by
  cases hs with
  | nil => rfl
  | cons h₂ hs =>
    obtain ⟨rb₂, p₂⟩ := h₂
    simp only [hopsOk, Bool.and_eq_true] at h
    exact h.2

theorem phisAgreeR_forall₂ {hops : List (B × Nat)} {q last : Nat} :
    ∀ {ps' ps : List Phi}, phisAgreeR Y hops q last ps' ps = true →
      List.Forall₂ (fun p' p => (Steps.inc p last).bind (resolveOp Y hops) = Steps.inc p' q) ps' ps
  | [], [], _ => .nil
  | p' :: ps', p :: ps, h => by
    simp only [phisAgreeR, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (phisAgreeR_forall₂ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [phisAgreeR] at h

/-! ## Statements run in sequence, and an environment of the output's definitions -/

section body

variable {L : Lang Y} {C : CallRel L}

/-- A run of statements one after the other: either the first part halts, or it goes on and the second
    ends the run. -/
theorem ExecBodyO.append_inv : ∀ {xs ys : List S} {env : L.Env} {st : L.St} {o : L.BO},
    ExecBodyO L C env (xs ++ ys) st o →
    (∃ x, o = .halt x ∧ ExecBodyO L C env xs st (.halt x)) ∨
      ∃ e₂ st₂, ExecBodyO L C env xs st (.cont e₂ st₂) ∧ ExecBodyO L C e₂ ys st₂ o
  | [], ys, env, st, o, h => .inr ⟨env, st, .nil, h⟩
  | s :: xs, ys, env, st, o, h => by
    rw [List.cons_append] at h
    cases h with
    | step hs hb hr =>
      rcases ExecBodyO.append_inv hr with ⟨x, rfl, hx⟩ | ⟨e₂, st₂, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .step hs hb hx⟩
      · exact .inr ⟨e₂, st₂, .step hs hb h₁, h₂⟩
    | halt hs => exact .inl ⟨_, rfl, .halt hs⟩
    | call hs ha hc hb hr =>
      rcases ExecBodyO.append_inv hr with ⟨x, rfl, hx⟩ | ⟨e₂, st₂, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .call hs ha hc hb hx⟩
      · exact .inr ⟨e₂, st₂, .call hs ha hc hb h₁, h₂⟩
    | callHalt hs ha hc => exact .inl ⟨_, rfl, .callHalt hs ha hc⟩

/-- A run of statements that halts in a prefix halts. -/
theorem ExecBodyO.append_halt : ∀ {xs ys : List S} {env : L.Env} {st : L.St} {x : L.H},
    ExecBodyO L C env xs st (.halt x) → ExecBodyO L C env (xs ++ ys) st (.halt x)
  | _, ys, env, st, x, h => by
    generalize ho : BOut.halt x = o at h
    induction h with
    | nil => cases ho
    | step hs hb hr ih => exact .step hs hb (ih ho)
    | halt hs => cases ho; exact .halt hs
    | call hs ha hc hb hr ih => exact .call hs ha hc hb (ih ho)
    | callHalt hs ha hc => cases ho; exact .callHalt hs ha hc

/-- The environment of a run of statements binds only identifiers the statements define, if it starts
    with such. -/
def DomOf (Y : Syn F B S T) (f' : F) {L : Lang Y} (e : L.Env) : Prop :=
  ∀ k v, e[k]? = some v → defsB Y f' k = true

theorem dom_bind (hL : MergeLang L) {f' : F} {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V}
    (hb : L.bindV e ds vs = some e₁) (hds : ∀ d ∈ ds, defsB Y f' d.1 = true)
    (hd : DomOf Y f' e) : DomOf Y f' e₁ := by
  intro k v hk
  by_cases hm : k ∈ ds.map (·.1)
  · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hm
    exact hds d hd'
  · rw [hL.bindV_ne hb k hm] at hk
    exact hd k v hk

theorem dom_body (hL : MergeLang L) {f' : F} {e : L.Env} {body : List S} {st : L.St} {o : L.BO}
    (h : ExecBodyO L C e body st o) {e₂ : L.Env} {st₂ : L.St} (ho : o = .cont e₂ st₂)
    (hds : ∀ s ∈ body, ∀ d ∈ Y.dsts s, defsB Y f' d.1 = true) (hd : DomOf Y f' e) :
    DomOf Y f' e₂ := by
  induction h generalizing e₂ st₂ with
  | nil => cases ho; exact hd
  | step hs hb hr ih =>
    exact ih ho (fun s hs' => hds s (List.mem_cons_of_mem _ hs'))
      (dom_bind hL hb (hds _ (List.mem_cons_self ..)) hd)
  | halt hs => cases ho
  | call hs ha hc hb hr ih =>
    exact ih ho (fun s hs' => hds s (List.mem_cons_of_mem _ hs'))
      (dom_bind hL hb (hds _ (List.mem_cons_self ..)) hd)
  | callHalt hs ha hc => cases ho

end body

/-! ## Entering blocks -/

section enter

variable {L : Lang Y}

theorem enter_nil_phis (hL : TunLang L) {e : L.Env} {p : Option Nat} {b : B} (h : Y.phis b = []) :
    L.enter e p b = some e := by
  unfold Lang.enter
  rw [h]
  simpa using hL.bindV_nil e

/-- Entering from nowhere binds nothing: the block has no phi. -/
theorem enter_none (hL : TunLang L) {e e₁ : L.Env} {b : B} (h : L.enter e none b = some e₁) :
    Y.phis b = [] ∧ e₁ = e := by
  cases hph : Y.phis b with
  | nil =>
    rw [enter_nil_phis hL hph] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons φ ps =>
    unfold Lang.enter at h
    rw [hph, List.mapM_cons] at h
    simp at h

/-- The value of an operand after entering a removed block `rb` from `p` is that of the operand it
    stands for before (`substPhis`). -/
theorem eval_after_enter (hL : MergeLang L) {rb : B} {p : Nat} {E E' : L.Env}
    (hnd : ((Y.phis rb).map (·.dst)).Nodup) (he : L.enter E (some p) rb = some E') :
    ∀ x, L.evalOp E' x = (substPhis p (Y.phis rb) x).bind (L.evalOp E) := by
  unfold Lang.enter at he
  rcases hm : (Y.phis rb).mapM (fun φ => (some p) >>= Steps.inc φ >>= L.evalOp E) with _ | vals
  · rw [hm] at he; simp at he
  rw [hm] at he
  simp only [Option.bind_eq_bind, Option.bind_some] at he
  have hF₂ := mg_mapM_forall₂.1 hm
  intro x
  cases x with
  | imm b n => simp only [substPhis, Option.bind_some]; exact hL.evalOp_imm E' E b n
  | var v =>
    rw [hL.evalOp_var]
    unfold substPhis
    rcases hf : (Y.phis rb).find? (·.dst == v) with _ | φ
    · have hv : v ∉ ((Y.phis rb).map fun φ => (φ.dst, φ.ty)).map (·.1) := by
        intro hmem
        simp only [List.map_map, List.mem_map, Function.comp] at hmem
        obtain ⟨φ, hφ, hd⟩ := hmem
        have := List.find?_eq_none.1 hf φ hφ
        simp [hd] at this
      simp only [hf, Option.bind_some]
      rw [hL.bindV_ne he v hv, ← hL.evalOp_var]
    · have hmem := List.mem_of_find?_eq_some hf
      have hd : φ.dst = v := by simpa using List.find?_some hf
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
      obtain ⟨w, hw, hg⟩ := mg_forall₂_getElem? hF₂ hj
      have hnd' : (((Y.phis rb).map fun φ => (φ.dst, φ.ty)).map (·.1)).Nodup := by
        rw [List.map_map]; exact hnd
      have hget := hL.bindV_get he hnd' (j := j) (d := (φ.dst, φ.ty)) (v := w)
        (by simp [List.getElem?_map, hj]) hw
      rw [hd] at hget
      simp only [hf, Option.bind_eq_bind] at hg ⊢
      rw [hget]
      simpa using hg.symm

end enter

end Fe.Sonatina.Cfg
