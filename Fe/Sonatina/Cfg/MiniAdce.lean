import Fe.Sonatina.Cfg.HInst

/-!
# A mini-ADCE: a test of the shared layer (`s3/slice2/SHARED.md` §8.4)

Not a pass to ship.  It tests what edge split does not: a statement the input runs and the
output does not, which may be `ub` in the input (the excuse disjuncts of `Sim` and `Rel.ref`); an
environment relation that is not equality (the output binds less); and an excuse arising inside
a callee, carried to its callers by the relational C1 (`ExecFunc.of_funcs`).

`RmSpec dead f' f`: `f'` is `f` with, in some blocks, one statement `s` removed, `s` dead after
the statements `pre` before it (`dead pre s`, the instance's removability), and none of `s`'s
values defined anywhere in `f'`.  `rm_sim`: such an `f'` is a `FuncSim` of `f`, under `RmLaws`:
the fundamental law; a binding changes only its own keys; and a dead statement, after an input
run of `pre`, gives values in the same state that bind, or halts with an excuse.

The H instance (`deadH`): `s` is `trunc_nuw a T` to an integer value type `T`, its one value
declared `T`, `a` an immediate or a value a statement of `pre` defines.  `rmH_stepRefines`: a
section whose functions are such removals of another's refines it; a callee's `ub` is excused
in its callers by `ExecFunc.of_funcs` with no further argument.

What the removal forced (the invariant): the input must not be stuck at the removed statement,
so its operand must be bound there and its result must fit its declared type.  Here that is
block-local (`a` defined earlier in the block, the type checked syntactically); in a real ADCE it
is the definedness and typing invariant over the dominator tree.  And the output must never
bind the removed value (`OutDef`, from "defined nowhere in `f'`"), so that "the output binds
less" survives the input's binding.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-! ## Statements, split -/

section append

variable {L : Lang Y} {C : CallRel L}

theorem ExecBodyO.append :
    ∀ {l₁ l₂ : List S} {e e₁ : L.Env} {st st₁ : L.St} {b : L.BO},
      ExecBodyO L C e l₁ st (.cont e₁ st₁) → ExecBodyO L C e₁ l₂ st₁ b →
      ExecBodyO L C e (l₁ ++ l₂) st b
  | [], _, _, _, _, _, _, h₁, h₂ => by cases h₁; exact h₂
  | _ :: _, _, _, _, _, _, _, h₁, h₂ => by
    cases h₁ with
    | step hs hbv hr => exact .step hs hbv (ExecBodyO.append hr h₂)
    | call hs ha hc hbv hr => exact .call hs ha hc hbv (ExecBodyO.append hr h₂)

theorem ExecBodyO.append_halt :
    ∀ {l₁ l₂ : List S} {e : L.Env} {st : L.St} {x : L.H},
      ExecBodyO L C e l₁ st (.halt x) → ExecBodyO L C e (l₁ ++ l₂) st (.halt x)
  | [], _, _, _, _, h₁ => by cases h₁
  | _ :: _, _, _, _, _, h₁ => by
    cases h₁ with
    | step hs hbv hr => exact .step hs hbv (ExecBodyO.append_halt hr)
    | halt hs => exact .halt hs
    | call hs ha hc hbv hr => exact .call hs ha hc hbv (ExecBodyO.append_halt hr)
    | callHalt hs ha hc => exact .callHalt hs ha hc

theorem ExecBodyO.split :
    ∀ {l₁ l₂ : List S} {e : L.Env} {st : L.St} {b : L.BO}, ExecBodyO L C e (l₁ ++ l₂) st b →
      (∃ x, b = .halt x ∧ ExecBodyO L C e l₁ st (.halt x)) ∨
        ∃ e₁ st₁, ExecBodyO L C e l₁ st (.cont e₁ st₁) ∧ ExecBodyO L C e₁ l₂ st₁ b
  | [], _, _, _, _, h => .inr ⟨_, _, .nil, h⟩
  | _ :: _, _, _, _, _, h => by
    cases h with
    | step hs hbv hr =>
      rcases ExecBodyO.split hr with ⟨x, rfl, h₁⟩ | ⟨e₁, st₁, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .step hs hbv h₁⟩
      · exact .inr ⟨e₁, st₁, .step hs hbv h₁, h₂⟩
    | halt hs => exact .inl ⟨_, rfl, .halt hs⟩
    | call hs ha hc hbv hr =>
      rcases ExecBodyO.split hr with ⟨x, rfl, h₁⟩ | ⟨e₁, st₁, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .call hs ha hc hbv h₁⟩
      · exact .inr ⟨e₁, st₁, .call hs ha hc hbv h₁, h₂⟩
    | callHalt hs ha hc => exact .inl ⟨_, rfl, .callHalt hs ha hc⟩

/-- A run of statements keeps what is bound, where each binding does. -/
theorem ExecBodyO.keeps (hk : ∀ {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V},
      L.bindV e ds vs = some e₁ → ∀ k : Nat, (e[k]?).isSome = true → (e₁[k]?).isSome = true) :
    ∀ {pre : List S} {e e₁ : L.Env} {st st₁ : L.St} {k : Nat},
      ExecBodyO L C e pre st (.cont e₁ st₁) → (e[k]?).isSome = true → (e₁[k]?).isSome = true
  | [], _, _, _, _, _, h, hk' => by cases h; exact hk'
  | _ :: _, _, _, _, _, _, h, hk' => by
    cases h with
    | step _ hb hr => exact ExecBodyO.keeps hk hr (hk hb _ hk')
    | call _ _ _ hb hr => exact ExecBodyO.keeps hk hr (hk hb _ hk')

/-- A run of statements binds their values, where each binding binds its own. -/
theorem ExecBodyO.binds (hk : ∀ {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V},
      L.bindV e ds vs = some e₁ → ∀ k : Nat, (e[k]?).isSome = true → (e₁[k]?).isSome = true)
    (hb : ∀ {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V},
      L.bindV e ds vs = some e₁ → ∀ d ∈ ds, (e₁[d.1]?).isSome = true) :
    ∀ {pre : List S} {e e₁ : L.Env} {st st₁ : L.St},
      ExecBodyO L C e pre st (.cont e₁ st₁) → ∀ s ∈ pre, ∀ d ∈ Y.dsts s, (e₁[d.1]?).isSome = true
  | [], _, _, _, _, _, _, hs => by cases hs
  | s₀ :: _, _, _, _, _, h, s, hs => by
    intro d hd
    cases h with
    | step _ hbv hr =>
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ExecBodyO.keeps hk hr (hb hbv d hd)
      · exact ExecBodyO.binds hk hb hr s hs d hd
    | call _ _ _ hbv hr =>
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ExecBodyO.keeps hk hr (hb hbv d hd)
      · exact ExecBodyO.binds hk hb hr s hs d hd

/-- A run of statements: a value of the final environment is one a statement bound at one of its
    declared types, or the old one when no statement binds the key, where each binding is. -/
theorem ExecBodyO.typed {P : Ty → L.V → Prop}
    (hb : ∀ {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V},
      L.bindV e ds vs = some e₁ → ∀ (k : Nat) (x : L.V), e₁[k]? = some x →
        (∃ d ∈ ds, d.1 = k ∧ P d.2 x) ∨ ((∀ d ∈ ds, d.1 ≠ k) ∧ e[k]? = some x)) :
    ∀ {pre : List S} {e e₁ : L.Env} {st st₁ : L.St},
      ExecBodyO L C e pre st (.cont e₁ st₁) → ∀ (k : Nat) (x : L.V), e₁[k]? = some x →
        (∃ s ∈ pre, ∃ d ∈ Y.dsts s, d.1 = k ∧ P d.2 x) ∨
          ((∀ s ∈ pre, ∀ d ∈ Y.dsts s, d.1 ≠ k) ∧ e[k]? = some x)
  | [], _, _, _, _, h, k, x, hx => by cases h; exact .inr ⟨(fun s hs => nomatch hs), hx⟩
  | s₀ :: _, _, _, _, _, h, k, x, hx => by
    cases h with
    | step _ hbv hr =>
      rcases ExecBodyO.typed hb hr k x hx with ⟨s, hs, d, hd, hk, hp⟩ | ⟨hno, he'⟩
      · exact .inl ⟨s, List.mem_cons_of_mem _ hs, d, hd, hk, hp⟩
      · rcases hb hbv k x he' with ⟨d, hd, hk, hp⟩ | ⟨hno', he''⟩
        · exact .inl ⟨s₀, List.mem_cons_self .., d, hd, hk, hp⟩
        · refine .inr ⟨fun s hs => ?_, he''⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hno'
          · exact hno s hs
    | call _ _ _ hbv hr =>
      rcases ExecBodyO.typed hb hr k x hx with ⟨s, hs, d, hd, hk, hp⟩ | ⟨hno, he'⟩
      · exact .inl ⟨s, List.mem_cons_of_mem _ hs, d, hd, hk, hp⟩
      · rcases hb hbv k x he' with ⟨d, hd, hk, hp⟩ | ⟨hno', he''⟩
        · exact .inl ⟨s₀, List.mem_cons_self .., d, hd, hk, hp⟩
        · refine .inr ⟨fun s hs => ?_, he''⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hno'
          · exact hno s hs

end append

/-! ## The removal and its laws -/

/-- `f` defines the value `k`: a parameter, a phi's or a statement's. -/
def Defines (Y : Syn F B S T) (f : F) (k : Nat) : Prop :=
  k ∈ (Y.params f).map (·.1) ∨ ∃ b ∈ Y.blocks f,
    k ∈ (Y.phis b).map (·.dst) ∨ ∃ s ∈ Y.body b, k ∈ (Y.dsts s).map (·.1)

/-- A block's statements: the same, or one statement `s` removed, `s` dead after the statements
    before it and its values defined nowhere in `f'`. -/
def RmBody (Y : Syn F B S T) (dead : List S → S → Prop) (f' : F) (body' body : List S) : Prop :=
  body' = body ∨ ∃ pre s post, body = pre ++ s :: post ∧ body' = pre ++ post ∧ dead pre s ∧
    ∀ d ∈ Y.dsts s, ¬Defines Y f' d.1

/-- Block `b'` of `f'` is block `b` of `f`, its statements as `RmBody` says. -/
def RmBlock (Y : Syn F B S T) (dead : List S → S → Prop) (f' : F) (b' b : B) : Prop :=
  Y.bid b' = Y.bid b ∧ Y.phis b' = Y.phis b ∧ Y.term b' = Y.term b ∧
    RmBody Y dead f' (Y.body b') (Y.body b)

/-- `f'` is `f` with dead statements removed, block by block. -/
structure RmSpec (Y : Syn F B S T) (dead : List S → S → Prop) (f' f : F) : Prop where
  params : Y.params f' = Y.params f
  blocks : List.Forall₂ (RmBlock Y dead f') (Y.blocks f') (Y.blocks f)

/-- What the removal needs of a relation and an instance: the fundamental law; a binding
    changes only its own keys; and a dead statement, after the input ran the statements before
    it, gives values that bind, in the same state, or halts with an excuse. -/
structure RmLaws (L : Lang Y) (R : Rel L) (dead : List S → S → Prop) : Prop where
  fund : R.Fund
  /-- Environments stay related when the input binds more, leaving alone what the output
      binds. -/
  env_frame : ∀ {ρ : R.W} {e' e e₁ : L.Env}, R.env ρ e' e →
    (∀ (k : Nat) (v' : L.V), e'[k]? = some v' → e₁[k]? = e[k]?) → R.env ρ e' e₁
  frame : ∀ {e e₁ : L.Env} {ds : List (Nat × Ty)} {vs : List L.V}, L.bindV e ds vs = some e₁ →
    ∀ k, k ∉ ds.map (·.1) → e₁[k]? = e[k]?
  dead : ∀ {C : CallRel L} {pre : List S} {s : S} {e₀ e₁ : L.Env} {st₀ st₁ : L.St}, dead pre s →
    ExecBodyO L C e₀ pre st₀ (.cont e₁ st₁) →
    (∃ vs e₂, L.stmt e₁ st₁ s (.ok vs st₁) ∧ L.bindV e₁ (Y.dsts s) vs = some e₂) ∨
      ∃ x, L.stmt e₁ st₁ s (.halt x) ∧ L.Excuse x

/-! ## Soundness -/

section sound

variable {L : Lang Y} {R : Rel L} {dead : List S → S → Prop}

/-- The output binds only what `f'` defines. -/
def OutDef (Y : Syn F B S T) (f' : F) {L : Lang Y} (e : L.Env) : Prop :=
  ∀ k, ¬Defines Y f' k → e[k]? = none

theorem OutDef.bind (hL : RmLaws L R dead) {f' : F} {e e₁ : L.Env} {ds : List (Nat × Ty)}
    {vs : List L.V} (he : OutDef Y f' e) (hds : ∀ d ∈ ds, Defines Y f' d.1)
    (h : L.bindV e ds vs = some e₁) : OutDef Y f' e₁ := by
  intro k hk
  rw [hL.frame h k fun hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact hk (hds d hd)]
  exact he k hk

theorem OutDef.body (hL : RmLaws L R dead) {f' : F} {C : CallRel L} :
    ∀ {body : List S} {e e₁ : L.Env} {st st₁ : L.St},
      ExecBodyO L C e body st (.cont e₁ st₁) → (∀ s ∈ body, ∀ d ∈ Y.dsts s, Defines Y f' d.1) →
      OutDef Y f' e → OutDef Y f' e₁
  | [], _, _, _, _, h, _, he => by cases h; exact he
  | s :: _, _, _, _, _, h, hds, he => by
    cases h with
    | step _ hbv hr =>
      exact OutDef.body hL hr (fun s' hs => hds s' (List.mem_cons_of_mem _ hs))
        (he.bind hL (hds s (List.mem_cons_self ..)) hbv)
    | call _ _ _ hbv hr =>
      exact OutDef.body hL hr (fun s' hs => hds s' (List.mem_cons_of_mem _ hs))
        (he.bind hL (hds s (List.mem_cons_self ..)) hbv)

theorem rm_find {f' : F} {id : Nat} :
    ∀ {l' l : List B} {b' : B}, List.Forall₂ (RmBlock Y dead f') l' l →
      l'.find? (Y.bid · == id) = some b' → ∃ b, l.find? (Y.bid · == id) = some b ∧ RmBlock Y dead f' b' b
  | _, _, _, .nil, hb => by cases hb
  | a' :: _, a :: _, _, .cons hr hl, hb => by
    simp only [List.find?_cons] at hb ⊢
    rw [hr.1] at hb
    cases hid : (Y.bid a == id) with
    | true => rw [hid] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hid] at hb; exact rm_find hl hb

theorem rm_head {f' : F} :
    ∀ {l' l : List B} {b' : B}, List.Forall₂ (RmBlock Y dead f') l' l → l'.head? = some b' →
      ∃ b, l.head? = some b ∧ Y.bid b' = Y.bid b
  | _, _, _, .nil, h => by cases h
  | _ :: _, b :: _, _, .cons hr _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-- A block's statements with one removed, from related environments and states: the input's
    run relates or excuses. -/
theorem rm_body (hL : RmLaws L R dead) {C' C : CallRel L} (hC : CallLe R C' C) {f' : F}
    {body' body : List S} (hbody : RmBody Y dead f' body' body)
    (hdef : ∀ s ∈ body', ∀ d ∈ Y.dsts s, Defines Y f' d.1)
    {ρ : R.W} {e' e : L.Env} {st' st : L.St} (he : R.env ρ e' e) (hst : R.st ρ st' st)
    (hod : OutDef Y f' e') {bo' : L.BO} (h : ExecBodyO L C' e' body' st' bo') :
    ∃ bo, ExecBodyO L C e body st bo ∧ R.bref ρ bo' bo := by
  have hF := hL.fund
  rcases hbody with rfl | ⟨pre, s, post, rfl, rfl, hd, hfresh⟩
  · exact h.fund hF hC ρ e st he hst
  rcases ExecBodyO.split h with ⟨x', rfl, h₁⟩ | ⟨e₃', st₃', h₁, h₂⟩
  · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e st he hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact ⟨_, hbo.append_halt, .inl ⟨x, rfl, hx⟩⟩
    cases bo with
    | cont _ _ => exact hbr.elim
    | halt x => exact ⟨_, hbo.append_halt, .inr hbr⟩
  · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e st he hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact ⟨_, hbo.append_halt, .inl ⟨x, rfl, hx⟩⟩
    cases bo with
    | halt x => exact hbr.elim
    | cont e₃ st₃ =>
      obtain ⟨ρ₂, hle₂, he₃, hst₃⟩ := hbr
      have hod₃ : OutDef Y f' e₃' :=
        OutDef.body hL h₁ (fun s hs => hdef s (List.mem_append_left _ hs)) hod
      rcases hL.dead hd hbo with ⟨vs, e₄, hs₄, hb₄⟩ | ⟨x, hs₄, hx⟩
      · -- The input binds the removed values, which the output never binds.
        have he₄ : R.env ρ₂ e₃' e₄ := hL.env_frame he₃ fun k v' hk => by
          have hkd : k ∉ (Y.dsts s).map (·.1) := fun hm => by
            obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hm
            rw [hod₃ _ (hfresh d hd')] at hk
            cases hk
          exact hL.frame hb₄ k hkd
        obtain ⟨bo, hbo₂, hbr₂⟩ := h₂.fund hF hC ρ₂ e₄ st₃ he₄ hst₃
        exact ⟨bo, hbo.append (.step hs₄ hb₄ hbo₂), Rel.bref_weaken hle₂ hbr₂⟩
      · -- The input's removed statement halts with an excuse.
        exact ⟨_, hbo.append (.halt hs₄), .inl ⟨x, rfl, hx⟩⟩

/-- The removal is a refinement, parametric in the calls. -/
theorem rm_sim {f' f : F} (hs : RmSpec Y dead f' f) (hL : RmLaws L R dead) : FuncSim L R f' f := by
  intro C C' hC ρ args' args st' st o' ha hst ⟨e₀', env', he₀', hp', hr'⟩
  have hF := hL.fund
  have hdefB : ∀ b ∈ Y.blocks f', (∀ φ ∈ Y.phis b, Defines Y f' φ.dst) ∧
      ∀ s ∈ Y.body b, ∀ d ∈ Y.dsts s, Defines Y f' d.1 := fun b hb =>
    ⟨fun φ hφ => .inr ⟨b, hb, .inl (List.mem_map_of_mem hφ)⟩,
     fun s hs d hd => .inr ⟨b, hb, .inr ⟨s, hs, List.mem_map_of_mem hd⟩⟩⟩
  let Q : L.BState → L.BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ OutDef Y f' e' ∧ ∃ ρ', R.le ρ ρ' ∧ R.env ρ' e' e ∧ R.st ρ' st' st
  have sim : Sim L C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hod, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, hph, htm, hbody⟩ := rm_find hs.blocks hob
    have hobm := List.mem_of_find?_eq_some hob
    have he₁'' : L.enter e' p bb = some e₁' := by
      unfold Lang.enter at he₁' ⊢
      rw [← hph]
      exact he₁'
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter he p bb he₁''
    have hod₁ : OutDef Y f' e₁' := by
      unfold Lang.enter at he₁'
      rcases hm : (Y.phis ob).mapM (fun φ => p >>= Steps.inc φ >>= L.evalOp e') with _ | vs
      · rw [hm] at he₁'; cases he₁'
      rw [hm] at he₁'
      refine hod.bind hL (fun d hd => ?_) he₁'
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact (hdefB ob hobm).1 φ hφ
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨bo, hbo, hbr⟩ := rm_body hL hC hbody (hdefB ob hobm).2 hr₁ hst₁ hod₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := rm_body hL hC hbody (hdefB ob hobm).2 hr₁ hst₁ hod₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
        rw [htm] at ht'
        obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht'
        have hod₂ : OutDef Y f' e₂' := OutDef.body hL hb' (hdefB ob hobm).2 hod₁
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            exact .inr ⟨_, ⟨rfl, rfl, hod₂, ρ₃, R.le_trans hle (R.le_trans hle₂ hle₃),
              hF.env_mono hle₃ he₂, hst₃⟩, fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              R.le_trans hle (R.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- The entry.
  have hod₀ : OutDef Y f' env' :=
    OutDef.bind hL (fun k _ => by simp) (fun d hd => .inl (List.mem_map_of_mem hd)) hp'
  rw [hs.params] at hp'
  obtain ⟨env, hp, henv⟩ := hF.bindV (hF.env_empty ρ) ha hp'
  obtain ⟨e₀, hh, hid⟩ := rm_head hs.blocks he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, Y.bid e₀, st)
    ⟨rfl, hid, hod₀, ρ, R.le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

end sound

/-! ## The H instance: a dead `trunc_nuw` -/

/-- The test's dead statement of H: `trunc_nuw a T`, `T` an integer value type, its one value
    declared `T`, `a` an immediate or a value a statement before it defines, every statement
    before it that defines it at a scalar type (an aggregate operand is stuck, not `ub`: removing
    the statement would not refine). -/
def deadH (pre : List H.HStmt) (s : H.HStmt) : Prop :=
  ∃ a n d, s.inst = .truncNuw a (.int n) ∧ H.Ty.value (.int n) = true ∧ s.dsts = [(d, .int n)] ∧
    ∀ v, a = .var v → (∃ s₀ ∈ pre, v ∈ s₀.dsts.map (·.1)) ∧
      ∀ s₀ ∈ pre, ∀ d ∈ s₀.dsts, d.1 = v → H.Ty.value d.2 = true

section laws

theorem fold_insert_other {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat)
    (val : β → H.Val) (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) (e : H.HEnv) (k : Nat), k ∉ l.map key → (l.foldl g e)[k]? = e[k]?
  | [], _, _, _ => rfl
  | x :: l, e, k, hk => by
    have hx : key x ≠ k := fun h => hk (by rw [← h]; exact List.mem_cons_self ..)
    rw [List.foldl_cons, fold_insert_other key val hg l _ k
      (fun h => hk (List.mem_cons_of_mem _ h)), hg, insert_get, if_neg hx]

theorem fold_insert_keeps {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat)
    (val : β → H.Val) (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) (e : H.HEnv) {k : Nat}, (e[k]?).isSome = true → ((l.foldl g e)[k]?).isSome = true
  | [], _, _, h => h
  | x :: l, e, k, h => by
    rw [List.foldl_cons]
    refine fold_insert_keeps key val hg l _ ?_
    rw [hg, insert_get]
    split
    · rfl
    · exact h

theorem fold_insert_binds {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat)
    (val : β → H.Val) (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) (e : H.HEnv) {k : Nat}, k ∈ l.map key → ((l.foldl g e)[k]?).isSome = true
  | [], _, _, h => by cases h
  | x :: l, e, k, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · refine fold_insert_keeps key val hg l _ ?_
      rw [hg, insert_get, if_pos h.symm]
      rfl
    · exact fold_insert_binds key val hg l _ h

theorem bindVals_hg (m : H.HEnv) (x : (Nat × Ty) × H.Val) :
    (fun (env : H.HEnv) (x : (Nat × Ty) × H.Val) => match x with | (d, v) => env.insert d.1 v) m x =
      m.insert x.1.1 x.2 := by
  rcases x with ⟨⟨_, _⟩, _⟩; rfl

theorem bindVals_frame {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) (k : Nat) (hk : k ∉ ds.map (·.1)) : e₁[k]? = e[k]? := by
  unfold H.bindVals at h
  split at h
  · cases h
    refine fold_insert_other (fun x => x.1.1) (fun x => x.2) (fun m x => by
      rcases x with ⟨⟨_, _⟩, _⟩; rfl) _ e k fun hm => hk ?_
    obtain ⟨⟨d, v⟩, hx, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map_of_mem (List.of_mem_zip hx).1
  · cases h

theorem bindVals_keys {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) : ∀ d ∈ ds, (e₁[d.1]?).isSome = true := by
  unfold H.bindVals at h
  split at h
  · next hc =>
    cases h
    intro d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [← List.map_fst_zip (by omega : ds.length ≤ vs.length)] at hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact fold_insert_binds (fun x => x.1.1) (fun x => x.2) (fun m x => by
      rcases x with ⟨⟨_, _⟩, _⟩; rfl) _ e (List.mem_map_of_mem hx)
  · cases h

theorem bindVals_keeps {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) {k : Nat} (hk : (e[k]?).isSome = true) :
    (e₁[k]?).isSome = true := by
  unfold H.bindVals at h
  split at h
  · cases h
    exact fold_insert_keeps (fun x => x.1.1) (fun x => x.2) (fun m x => by
      rcases x with ⟨⟨_, _⟩, _⟩; rfl) _ e hk
  · cases h

/-- A foldl of `bindVals`'s inserts: the value of a key is one inserted, or the old one. -/
theorem fold_insert_find {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat)
    (val : β → H.Val) (hg : ∀ m x, g m x = m.insert (key x) (val x)) (v : Nat) (w : H.Val) :
    ∀ (l : List β) (e : H.HEnv), (l.foldl g e)[v]? = some w →
      (∃ x ∈ l, key x = v ∧ val x = w) ∨ ((∀ x ∈ l, key x ≠ v) ∧ e[v]? = some w)
  | [], e, h => .inr ⟨(fun _ hx => nomatch hx), h⟩
  | x :: l, e, h => by
    rw [List.foldl_cons] at h
    rcases fold_insert_find key val hg v w l _ h with ⟨y, hy, hk, hv⟩ | ⟨hno, he⟩
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hk, hv⟩
    · rw [hg, insert_get] at he
      by_cases hx : key x = v
      · rw [if_pos hx] at he
        exact .inl ⟨x, List.mem_cons_self .., hx, Option.some.inj he⟩
      · rw [if_neg hx] at he
        refine .inr ⟨fun y hy => ?_, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hno y hy

/-- Binding gives a key a value that fits one of its entries' types, or leaves it. -/
theorem bindVals_cases {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs e ds vs = some e₁) (k : Nat) (x : H.Val)
    (hx : e₁[k]? = some x) :
    (∃ d ∈ ds, d.1 = k ∧ x.fitsIn structs d.2 = true) ∨ ((∀ d ∈ ds, d.1 ≠ k) ∧ e[k]? = some x) := by
  unfold H.bindVals at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    rcases fold_insert_find (fun q : (Nat × Ty) × H.Val => q.1.1) (fun q => q.2)
      (fun m q => by rcases q with ⟨⟨_, _⟩, _⟩; rfl) k x _ e hx with ⟨q, hq, hk, hv⟩ | ⟨hno, he⟩
    · subst hv
      exact .inl ⟨q.1, (List.of_mem_zip hq).1, hk, hc.2 q hq⟩
    · refine .inr ⟨fun d hd => ?_, he⟩
      rw [← List.map_fst_zip (by have := hc.1; omega : ds.length ≤ vs.length)] at hd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
      exact hno q hq
  · cases h

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- A dead `trunc_nuw`, after its block's statements before it: a value that fits, or `ub`. -/
theorem deadH_run {pre : List H.HStmt} {s : H.HStmt} {e₀ e₁ : H.HEnv} {st₀ st₁ : H.State}
    (hd : deadH pre s) (h : ExecBodyO (HLang c I) C e₀ pre st₀ (.cont e₁ st₁)) :
    (∃ vs e₂, HStep c I e₁ st₁ s (.ok vs st₁) ∧ H.bindVals c.structs e₁ s.dsts vs = some e₂) ∨
      ∃ x, HStep c I e₁ st₁ s (.halt x) ∧ (x = .ub ∨ x = .exhausted) := by
  obtain ⟨a, n, d, hi, hv, hds, ha⟩ := hd
  obtain ⟨x, hx, hsc⟩ : ∃ x, H.evalOp e₁ a = some x ∧ x.isScalar = true := by
    cases a with
    | var v =>
      obtain ⟨⟨s₀, hs₀, hm⟩, hty⟩ := ha v rfl
      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hm
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ExecBodyO.binds
        (fun hb _ hk => bindVals_keeps hb hk) (fun hb => bindVals_keys hb) h s₀ hs₀ dd hdd)
      refine ⟨x, hx, ?_⟩
      rcases ExecBodyO.typed (P := fun (ty : Ty) (x : H.Val) => x.fitsIn c.structs ty = true)
        (fun hb k x hx => bindVals_cases hb k x hx) h _ x hx with
        ⟨s₁, hs₁, d₁, hd₁, hk₁, hfit⟩ | ⟨hno, _⟩
      · rw [H.Val.fitsIn_eq_fits_of_value (hty s₁ hs₁ d₁ hd₁ hk₁)] at hfit
        exact H.Val.isScalar_of_fits hfit
      · exact absurd rfl (hno s₀ hs₀ dd hdd)
    | imm b v => exact ⟨_, rfl, rfl⟩
  by_cases hpn : x.isPtr = true ∧ n < 256
  · refine .inr ⟨.ub, .ub ?_, .inl rfl⟩
    rw [hi, H.stepInst_truncNuw hx hsc hv, if_pos hpn]
  by_cases hlt : st₁.word x < 2 ^ n
  · refine .inl ⟨[.int n (st₁.word x)], e₁.insert d (.int n (st₁.word x)), .ok ?_, ?_⟩
    · rw [hi, H.stepInst_truncNuw hx hsc hv, if_neg hpn, if_pos hlt]
    · rw [hds]
      simp [H.bindVals, H.Val.fitsIn, hlt]
  · refine .inr ⟨.ub, .ub ?_, .inl rfl⟩
    rw [hi, H.stepInst_truncNuw hx hsc hv, if_neg hpn, if_neg hlt]

theorem rmLawsH (c : H.Ctx) (I : ExecutionEnv) : RmLaws (HLang c I) (Rel.eqSub _) deadH where
  fund := fundH c I
  env_frame he hk := fun k v' hk' => by
    obtain ⟨v, hv, hvv⟩ := he k v' hk'
    exact ⟨v, by rw [hk k v' hk']; exact hv, hvv⟩
  frame h k hk := bindVals_frame h k hk
  dead hd h := deadH_run hd h

end laws

/-- The test at module level: a section whose functions are those of another, each with dead
    `trunc_nuw`s removed, refines it.  Where a removed `trunc_nuw` is `ub` in the input, the
    input's run halts `ub` there (`rm_body`); where that is in a callee, the input's caller
    halts `ub` at the call (`ExecBodyO.fund`'s `callHalt`, through `ExecFunc.of_funcs`). -/
theorem rmH_stepRefines {S S' : H.HSection} (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' →
      ∃ f, S.module.func? g = some f ∧ RmSpec hSyn deadH f' f) :
    H.StepRefines S S' :=
  stepRefinesH_of_funcSim (R := fun _ => Rel.eqSub _) (fun _ => ())
    (fun _ args _ => ⟨Rel.forall₂_eq args, rfl⟩)
    (fun _ _ _ h => by rw [← Rel.eqWith_fres h, fIn_fOut]) hentry hsym hstr hglob
    fun g f' hg => by
    obtain ⟨f, hfS, hs⟩ := hf g f' hg
    exact ⟨f, hfS, fun I => rm_sim hs (rmLawsH S.ctx I) _⟩

end Fe.Sonatina.Cfg
