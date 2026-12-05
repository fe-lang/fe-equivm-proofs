import Fe.Sonatina.Steps.Defined
import Mathlib.Data.List.Forall2

/-!
# The terminator relation of `edge_split`, `cfg_cleanup` and `adce` (design §4.11)

`termRel P t' t`: the output's terminator against the input's, slot by slot: the same kind and
operands, each output target related by `P` to the input's in the same slot.  `edge_split` (`P`
relates a slot to the input's target or a new block that jumps to it) lets a `br`, or a `br_table`
with a default, become a `jump` to the target every slot relates to; `cfg_cleanup`, `adce` and the
branch passes share it.  `approx_runTerm`: a terminator `termRel P` accepts, run in an environment
that binds less, approximates the input's, targets related by `P`, when the input's operands are
integers (a collapsed branch's condition is defined by the definedness invariant, `Defined.lean`).

The check of `edge_split` is the shared layer's (`Cfg/EdgeSplit.lean`), at the machine IR in
`Cfg/EdgeSplitM.lean`; its proof is `edgeSplit_stepSp` (`SpillEdgeSplit.lean`), from which
`edgeSplit_stepSound` follows (`SpillStepSound.lean`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

/-- An optional target of the output against the input's, related by `P`. -/
def optRel (P : Nat → Nat → Bool) : Option Nat → Option Nat → Bool
  | some t', some t => P t' t
  | none, none => true
  | _, _ => false

/-- The output's terminator against the input's, slot by slot: the same kind and operands, each
    output target related by `P` to the input's in the same slot; a `br`, or a `br_table` with a
    default, may become a `jump` to a target every slot relates to. -/
def termRel (P : Nat → Nat → Bool) : Term → Term → Bool
  | .jump d', .jump d => P d' d
  | .jump d', .br _ nz z => P d' nz && P d' z
  | .jump d', .brTable _ d cs => d.any (P d') && cs.all (P d' ·.2)
  | .br c' nz' z', .br c nz z => decide (c' = c) && P nz' nz && P z' z
  | .brTable s' d' cs', .brTable s d cs =>
    decide (s' = s) && optRel P d' d && cs'.length == cs.length &&
      (cs'.zip cs).all fun (c', c) => decide (c'.1 = c.1) && P c'.2 c.2
  | .ret vs', .ret vs => decide (vs' = vs)
  | .evmReturn a' l', .evmReturn a l => decide (a' = a ∧ l' = l)
  | .evmRevert a' l', .evmRevert a l => decide (a' = a ∧ l' = l)
  | .evmSelfDestruct a', .evmSelfDestruct a => decide (a' = a)
  | .evmStop, .evmStop | .evmInvalid, .evmInvalid | .unreachable, .unreachable => true
  | _, _ => false


/-- How two terminators' results correspond: environments related by `E` and targets by `P`,
    or the same values. -/
def NextTgt (E : Env → Env → Prop) (P : Nat → Nat → Prop) : Next → Next → Prop
  | .goto env' d', .goto env d => E env' env ∧ P d' d
  | .done v', .done v => v' = v
  | _, _ => False

theorem Approx.mono {α : Type} {R S : α → α → Prop} {x' x : FeM α} (h : Approx R x' x)
    (hRS : ∀ a' a, R a' a → S a' a) : Approx S x' x := by
  intro I w' w hw
  have := h I w' w hw
  revert this
  rcases x'.exec I w' with _ | (_ | ⟨a', _⟩) <;> rcases x.exec I w with _ | (_ | ⟨a, _⟩) <;>
    simp only [ResRel] <;> first | exact id | exact fun h => ⟨hRS _ _ h.1, h.2⟩ | exact fun h => h

/-- `mapM` of related lists by related functions gives related lists. -/
theorem Approx.mapM_rel {α β : Type} {P : α → α → Prop} {Q : β → β → Prop}
    {f' f : α → FeM β} (hf : ∀ a' a, P a' a → Approx Q (f' a') (f a)) :
    ∀ {l' l : List α}, List.Forall₂ P l' l → Approx (List.Forall₂ Q) (l'.mapM f') (l.mapM f)
  | [], [], .nil => by simpa using Approx.pure List.Forall₂.nil
  | a' :: l', a :: l, .cons hp hl => by
    rw [List.mapM_cons, List.mapM_cons]
    exact Approx.bind (hf a' a hp) fun b' b hb =>
      Approx.bind (mapM_rel hf hl) fun bs' bs hbs => Approx.pure (.cons hb hbs)

/-- A find in lists whose keys agree finds related entries. -/
theorem find_rel {P : Nat → Nat → Prop} (v : Nat) :
    ∀ {l' l : List (Nat × Nat)}, List.Forall₂ (fun a' a => a'.1 = a.1 ∧ P a'.2 a.2) l' l →
      ((l'.find? (·.1 == v)).map (·.2) = none ∧ (l.find? (·.1 == v)).map (·.2) = none) ∨
      ∃ d' d, (l'.find? (·.1 == v)).map (·.2) = some d' ∧ (l.find? (·.1 == v)).map (·.2) = some d ∧
        P d' d
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | a' :: l', a :: l, .cons ⟨hk, hp⟩ hl => by
    simp only [List.find?_cons, hk]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hp⟩
    · exact find_rel v hl

/-- A `list` related to another by `Forall₂` has each element of the second related to one of
    the first. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => nomatch h
  | a :: _, _ :: _, .cons hr hl, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self .., hr⟩
    · obtain ⟨a', ha', hr'⟩ := forall₂_mem_right hl h
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩

/-- A terminator `termRel P` accepts, run in an environment that binds less, approximates the
    input's, targets related by `P`, when the input's operands are integers. -/
theorem approx_runTerm (P : Nat → Nat → Bool) {env' env : Env} (hr : EnvSub env' env)
    (t' t : Term) (h : termRel P t' t = true) (hdef : ∀ op ∈ t.args, ∃ v, intVal env op = some v) :
    Approx (NextTgt (fun e' e => e' = env' ∧ e = env) fun d' d => P d' d = true)
      (runTerm env' t') (runTerm env t) := by
  cases t' <;> cases t <;> simp only [termRel, Bool.false_eq_true] at h
  case jump.jump d' d => exact Approx.pure ⟨⟨rfl, rfl⟩, h⟩
  case jump.br d' c nz z =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := hdef c (List.mem_singleton_self _)
    refine Approx.pure_total ?_
    unfold runTerm
    refine Total.bind (P := fun _ => True) (by rw [evalInt_eq, hv]; exact Total.lift rfl trivial)
      fun x _ => ?_
    rcases x with ⟨_, n⟩
    refine Total.pure ⟨⟨rfl, rfl⟩, ?_⟩
    dsimp only
    split
    · exact h.1
    · exact h.2
  case jump.brTable d' s dflt cs =>
    cases dflt with
    | none => simp at h
    | some d =>
    simp only [Option.any, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨htgt, hall⟩ := h
    obtain ⟨vs, hvs⟩ := hdef s (List.mem_cons_self ..)
    refine Approx.pure_total ?_
    unfold runTerm
    refine Total.bind (P := fun _ => True) (by rw [evalInt_eq, hvs]; exact Total.lift rfl trivial)
      fun x _ => ?_
    rcases x with ⟨_, v⟩
    dsimp only
    refine Total.bind (P := fun vals => List.Forall₂ (fun c p => p.2 = c.2) cs vals)
      (Total.mapM fun cse hc => ?_) fun vals hvals => ?_
    · rcases cse with ⟨o, dest⟩
      obtain ⟨vo, hvo⟩ := hdef o (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
      exact Total.bind (P := fun _ => True) (by rw [evalInt_eq, hvo]; exact Total.lift rfl trivial)
        fun y _ => Total.pure rfl
    · cases hf : (vals.find? (·.1 == v)).map (·.2) with
      | none => exact Total.pure ⟨⟨rfl, rfl⟩, htgt⟩
      | some x =>
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
        obtain ⟨c, hc, hpc⟩ := forall₂_mem_right hvals (List.mem_of_find?_eq_some hp)
        refine Total.pure ⟨⟨rfl, rfl⟩, ?_⟩
        rw [hpc]; exact hall c hc
  case br.br c' nz' z' c nz z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    unfold runTerm
    refine Approx.bind (Approx.evalInt hr c') fun ⟨_, v⟩ _ e => e ▸ ?_
    exact Approx.pure ⟨⟨rfl, rfl⟩, by split <;> assumption⟩
  case brTable.brTable s' d' cs' s d cs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hd⟩, hlen⟩, hcs⟩ := h
    have hF : List.Forall₂ (fun (c' c : Operand × Nat) => c'.1 = c.1 ∧ P c'.2 c.2 = true)
        cs' cs := by
      rw [List.forall₂_iff_zip]
      exact ⟨hlen, fun hm => by
        have := hcs _ hm
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using this⟩
    unfold runTerm
    refine Approx.bind (Approx.evalInt hr s') fun ⟨_, v⟩ _ e => e ▸ ?_
    refine Approx.bind (R := List.Forall₂ fun (a' a : Nat × Nat) =>
        a'.1 = a.1 ∧ P a'.2 a.2 = true) (Approx.mapM_rel ?_ hF) fun vals' vals hv => ?_
    · rintro ⟨o', t'⟩ ⟨o, t⟩ ⟨ho, ht⟩
      simp only at ho ht
      subst ho
      exact Approx.bind (Approx.evalInt hr o') fun _ _ e => e ▸ Approx.pure ⟨rfl, ht⟩
    · rcases find_rel (P := fun d' d => P d' d = true) v hv with ⟨h₁, h₂⟩ | ⟨e', e, h₁, h₂, he⟩
      · rw [h₁, h₂]
        cases d' <;> cases d <;> simp only [optRel, Bool.false_eq_true] at hd
        · exact Approx.stuck _
        · exact Approx.pure ⟨⟨rfl, rfl⟩, hd⟩
      · rw [h₁, h₂]
        exact Approx.pure ⟨⟨rfl, rfl⟩, he⟩
  case ret.ret vs' vs =>
    simp only [decide_eq_true_eq] at h
    subst h
    unfold runTerm
    exact Approx.bind (Approx.mapM' (Approx.evalOperand hr) _) fun _ _ e => e ▸ Approx.pure rfl
  case evmReturn.evmReturn a' l' a l =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold runTerm
    exact Approx.bind (Approx.evalWord hr a') fun _ _ e => e ▸ Approx.bind (Approx.evalWord hr l')
      fun _ _ e => e ▸ Approx.bind (approx_returnData _ _) fun e _ _ => nomatch e
  case evmRevert.evmRevert a' l' a l =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold runTerm
    exact Approx.bind (Approx.evalWord hr a') fun _ _ e => e ▸ Approx.bind (Approx.evalWord hr l')
      fun _ _ e => e ▸ Approx.bind (approx_revertData _ _) fun e _ _ => nomatch e
  case evmSelfDestruct.evmSelfDestruct a' a =>
    simp only [decide_eq_true_eq] at h
    subst h
    unfold runTerm
    exact Approx.bind (Approx.evalWord hr a') fun _ _ e => e ▸
      Approx.bind (approx_selfdestruct _) fun e _ _ => nomatch e
  case evmStop.evmStop => unfold runTerm; exact Approx.bind approx_stopCall fun e _ _ => nomatch e
  case evmInvalid.evmInvalid => unfold runTerm; exact Approx.bind approx_trap fun e _ _ => nomatch e
  case unreachable.unreachable =>
    unfold runTerm; exact Approx.bind approx_trap fun e _ _ => nomatch e

end Fe.Sonatina.Steps
