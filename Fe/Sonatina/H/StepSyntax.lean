import Fe.Sonatina.H.Sem
import Fe.Sonatina.Steps.EdgeSplit

/-!
# Syntax utilities for steps on H

- Decidable equality of H's syntax, as `Steps/Eq.lean` gives the machine IR's: the checkers
  compare statements and terminators, and their soundness needs the comparison to be equality.
- `HModule.update`, `HSection.update`: a module (section) with some functions replaced by name,
  as a step's output is built from its input (`Module.update` of the machine IR), with
  `HModule.update_func?`; a section's entry, symbols and context stay.
- `HTerm.relabel g`: a terminator with each target `d` replaced by `g d`; `stepTerm_relabel`: it
  runs to the input's result, relabelled.
- `termRelH P t' t`: `t'` is `t` slot by slot (the same kind and operands), each target of `t'`
  related by `P` to `t`'s in the same slot; no `br`/`br_table` collapses to a `jump` (the
  machine IR's `termRel` allows that, and needs the definedness invariant for it).
  `stepTerm_rel`: the two run to the same result, or both go on, to targets related by `P`.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

deriving instance DecidableEq for HInst
deriving instance DecidableEq for HTerm
deriving instance DecidableEq for HStmt
deriving instance DecidableEq for HBlock
deriving instance DecidableEq for HFunc
deriving instance DecidableEq for HModule
deriving instance DecidableEq for HSection
deriving instance DecidableEq for Object

/-! ## Replacing functions -/

/-- The module with the functions `fs` in place of those of the same name. -/
def HModule.update (M : HModule) (fs : List HFunc) : HModule :=
  { M with funcs := M.funcs.map fun g => (fs.find? (·.name == g.name)).getD g }

theorem HModule.update_func? (M : HModule) (fs : List HFunc) (name : String) :
    (M.update fs).func? name =
      (M.func? name).map fun g => (fs.find? (·.name == g.name)).getD g := by
  unfold HModule.update HModule.func?
  rw [List.find?_map]
  congr 2
  funext g
  simp only [Function.comp]
  cases h : fs.find? (·.name == g.name) with
  | none => rfl
  | some r =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    simp [this]

@[simp] theorem HModule.update_structs (M : HModule) (fs : List HFunc) :
    (M.update fs).structs = M.structs := rfl

@[simp] theorem HModule.update_fixedLimit (M : HModule) (fs : List HFunc) :
    (M.update fs).fixedLimit = M.fixedLimit := rfl

@[simp] theorem HModule.update_globals (M : HModule) (fs : List HFunc) :
    (M.update fs).globals = M.globals := rfl

/-- The section with the functions `fs` in place of those of the same name. -/
def HSection.update (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := S.module.update fs }

@[simp] theorem HSection.update_entry (S : HSection) (fs : List HFunc) :
    (S.update fs).entry = S.entry := rfl

@[simp] theorem HSection.update_symbols (S : HSection) (fs : List HFunc) :
    (S.update fs).symbols = S.symbols := rfl

/-- Replacing functions keeps the context instructions run in. -/
@[simp] theorem HSection.update_ctx (S : HSection) (fs : List HFunc) :
    (S.update fs).ctx = S.ctx := rfl

/-! ## Relabelling targets -/

/-- The terminator with each target `d` replaced by `g d`. -/
def HTerm.relabel (g : Nat → Nat) : HTerm → HTerm
  | .base (.jump d) => .base (.jump (g d))
  | .base (.br c nz z) => .base (.br c (g nz) (g z))
  | .base (.brTable s d cs) => .base (.brTable s (d.map g) (cs.map fun c => (c.1, g c.2)))
  | t => t

/-- A terminator's result with its target, if it goes on, replaced by `g` of it. -/
def TRes.relabel (g : Nat → Nat) : TRes → TRes
  | .goto d => .goto (g d)
  | r => r

/-! ## Terminators slot by slot -/

/-- `t'` is `t` slot by slot: the same kind and operands, each target of `t'` related by `P` to
    `t`'s in the same slot.  A terminator without targets must be the same. -/
def termRelH (P : Nat → Nat → Bool) : HTerm → HTerm → Bool
  | .base (.jump d'), .base (.jump d) => P d' d
  | .base (.br c' nz' z'), .base (.br c nz z) => decide (c' = c) && P nz' nz && P z' z
  | .base (.brTable s' d' cs'), .base (.brTable s d cs) =>
    decide (s' = s) && Steps.optRel P d' d && cs'.length == cs.length &&
      (cs'.zip cs).all fun (c', c) => decide (c'.1 = c.1) && P c'.2 c.2
  | t', t => t.succs.isEmpty && decide (t' = t)

/-- How two terminators' results correspond: both go on, to targets related by `P`, or they are
    the same. -/
def TRes.Rel (P : Nat → Nat → Bool) : TRes → TRes → Prop
  | .goto d', .goto d => P d' d = true
  | .goto _, _ => False
  | r', r => r' = r

/-! ## Running relabelled and related terminators -/

/-- A terminator without targets does not go on. -/
theorem stepTerm_ne_goto (I : ExecutionEnv) (env : HEnv) (st : State) {t : HTerm}
    (h : t.succs = []) (d : Nat) : stepTerm I env st t ≠ .goto d := by
  cases t with
  | base t =>
    cases t with
    | jump d => simp [HTerm.succs, Term.succs] at h
    | br c nz z => simp [HTerm.succs, Term.succs] at h
    | brTable s dflt cs =>
      simp only [HTerm.succs, Term.succs, List.append_eq_nil_iff, Option.toList_eq_nil_iff,
        List.map_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [stepTerm, List.mapM_nil]
      repeat' split
      all_goals simp_all
    | _ =>
      simp only [stepTerm]
      repeat' split
      all_goals simp_all
  | returnCode o l => simp only [stepTerm]; repeat' split; all_goals simp
  | revertWord s w => simp only [stepTerm]; repeat' split; all_goals simp
  | returnWord w => simp only [stepTerm]; repeat' split; all_goals simp
  | revertBareWord w => simp only [stepTerm]; repeat' split; all_goals simp

/-- A result that does not go on is related to itself. -/
theorem TRes.Rel.refl_of {P : Nat → Nat → Bool} {r : TRes} (h : ∀ d, r ≠ .goto d) :
    TRes.Rel P r r := by
  cases r with
  | goto d => exact absurd rfl (h d)
  | _ => rfl

/-- A result that does not go on is its own relabelling. -/
theorem TRes.relabel_of_ne {g : Nat → Nat} {r : TRes} (h : ∀ d, r ≠ .goto d) : r.relabel g = r := by
  cases r with
  | goto d => exact absurd rfl (h d)
  | _ => rfl

/-! ### The cases of a `br_table`

`stepTerm` evaluates a `br_table`'s cases by a function `F` of each case that pairs a key `K o`
of its operand with its target; the lemmas take `F` with that property (`hF`), so that they apply
to the function `stepTerm` builds. -/

theorem mapM_cases_relabel {F : Operand × Nat → Option (Nat × Nat)} {K : Operand → Option Nat}
    (hF : ∀ o b, F (o, b) = (K o).map (·, b)) (g : Nat → Nat) :
    ∀ cs : List (Operand × Nat),
      (cs.map fun c => (c.1, g c.2)).mapM F = (cs.mapM F).map (List.map fun c => (c.1, g c.2))
  | [] => rfl
  | (o, b) :: cs => by
    simp only [List.map_cons, List.mapM_cons, mapM_cases_relabel hF g cs, hF]
    cases K o <;> cases cs.mapM F <;> rfl

theorem mapM_cases_none {F : Operand × Nat → Option (Nat × Nat)} {K : Operand → Option Nat}
    (hF : ∀ o b, F (o, b) = (K o).map (·, b)) {P : Nat → Nat → Prop} :
    ∀ {cs' cs : List (Operand × Nat)}, List.Forall₂ (fun c' c => c'.1 = c.1 ∧ P c'.2 c.2) cs' cs →
      cs'.mapM F = none → cs.mapM F = none
  | [], [], .nil, h => by cases h
  | (o', b') :: cs', (o, b) :: cs, .cons ⟨ho, _⟩ hl, h => by
    simp only at ho
    subst ho
    simp only [List.mapM_cons, hF] at h ⊢
    cases hk : K o' with
    | none => rfl
    | some k =>
      rw [hk] at h
      cases hm : cs'.mapM F with
      | none => simp [mapM_cases_none hF hl hm]
      | some vs => rw [hm] at h; cases h

theorem mapM_cases_some {F : Operand × Nat → Option (Nat × Nat)} {K : Operand → Option Nat}
    (hF : ∀ o b, F (o, b) = (K o).map (·, b)) {P : Nat → Nat → Prop} :
    ∀ {cs' cs : List (Operand × Nat)} {vs' : List (Nat × Nat)},
      List.Forall₂ (fun c' c => c'.1 = c.1 ∧ P c'.2 c.2) cs' cs → cs'.mapM F = some vs' →
      ∃ vs, cs.mapM F = some vs ∧ List.Forall₂ (fun a' a => a'.1 = a.1 ∧ P a'.2 a.2) vs' vs
  | [], [], _, .nil, h => by cases h; exact ⟨[], rfl, .nil⟩
  | (o', b') :: cs', (o, b) :: cs, vs', .cons ⟨ho, hb⟩ hl, h => by
    simp only at ho hb
    subst ho
    simp only [List.mapM_cons, hF] at h ⊢
    cases hk : K o' with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      cases hm : cs'.mapM F with
      | none => rw [hm] at h; cases h
      | some ws' =>
        rw [hm] at h
        cases h
        obtain ⟨ws, hws, hr⟩ := mapM_cases_some hF hl hm
        exact ⟨(k, b) :: ws, by simp [hws], .cons ⟨rfl, hb⟩ hr⟩

theorem find_relabel (v : Nat) (g : Nat → Nat) (l : List (Nat × Nat)) :
    ((l.map fun c => (c.1, g c.2)).find? (·.1 == v)).map (·.2) =
      ((l.find? (·.1 == v)).map (·.2)).map g := by
  rw [List.find?_map, Option.map_map, Option.map_map]
  rfl

/-- How `stepTerm` evaluates a `br_table` case: its operand's word (an aggregate has none), and
    its target. -/
theorem evalCase (env : HEnv) (w : Val → Nat) (o : Operand) (b : Nat) :
    caseEval w env (o, b) = ((evalOp env o).bind (scalarWord w)).map (·, b) := rfl

/-- A relabelled terminator runs to the input's result, relabelled. -/
theorem stepTerm_relabel (I : ExecutionEnv) (env : HEnv) (st : State) (g : Nat → Nat) (t : HTerm) :
    stepTerm I env st (t.relabel g) = (stepTerm I env st t).relabel g := by
  cases t with
  | base t =>
    cases t with
    | jump d => rfl
    | br c nz z =>
      simp only [HTerm.relabel, stepTerm]
      cases evalOp env c with
      | none => rfl
      | some x =>
        by_cases hx : x.isScalar = true
        · simp only [hx, ↓reduceIte, TRes.relabel]; split <;> rfl
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, TRes.relabel]
    | brTable s d cs =>
      simp only [HTerm.relabel, stepTerm]
      rw [mapM_cases_relabel ?hF g]
      case hF => exact fun o b => evalCase env st.word o b
      cases evalOp env s with
      | none => rfl
      | some x =>
        cases hm : cs.mapM (caseEval st.word env) with
        | none => rfl
        | some vals =>
          by_cases hx : x.isScalar = true
          · simp only [Option.map_some, find_relabel, hx, ↓reduceIte]
            cases (vals.find? (·.1 == st.word x)).map (·.2) <;> cases d <;> rfl
          · simp only [Option.map_some, hx, Bool.false_eq_true, ↓reduceIte, TRes.relabel]
    | ret vs => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | evmReturn a l => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | evmRevert a l => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | evmStop => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | evmInvalid => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | evmSelfDestruct a => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
    | unreachable => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
  | returnCode o l => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
  | revertWord s w => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
  | returnWord w => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm
  | revertBareWord w => exact (TRes.relabel_of_ne (stepTerm_ne_goto I env st rfl)).symm

/-- Terminators `termRelH P` relates run, in one environment and state, to related results. -/
theorem stepTerm_rel {P : Nat → Nat → Bool} {t' t : HTerm} (h : termRelH P t' t = true)
    (I : ExecutionEnv) (env : HEnv) (st : State) :
    TRes.Rel P (stepTerm I env st t') (stepTerm I env st t) := by
  unfold termRelH at h
  split at h
  · exact h
  · next c' nz' z' c nz z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    simp only [stepTerm]
    cases evalOp env c' with
    | none => rfl
    | some x =>
      by_cases hx : x.isScalar = true
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, TRes.Rel]; split <;> assumption
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, TRes.Rel]
  · next s' d' cs' s d cs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hd⟩, hlen⟩, hcs⟩ := h
    have hF : List.Forall₂ (fun (c' c : Operand × Nat) => c'.1 = c.1 ∧ P c'.2 c.2 = true)
        cs' cs := by
      rw [List.forall₂_iff_zip]
      exact ⟨hlen, fun hm => by
        have := hcs _ hm
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using this⟩
    simp only [stepTerm]
    cases evalOp env s' with
    | none => rfl
    | some x =>
      cases hm' : cs'.mapM (caseEval st.word env) with
      | none =>
        rw [mapM_cases_none (fun o b => evalCase env st.word o b)
          (P := fun d' d => P d' d = true) hF hm']
        rfl
      | some vs' =>
        obtain ⟨vs, hm, hr⟩ := mapM_cases_some (fun o b => evalCase env st.word o b)
          (P := fun d' d => P d' d = true) hF hm'
        rw [hm]
        dsimp only
        by_cases hx : x.isScalar = true
        · simp only [hx, ↓reduceIte]
          rcases Steps.find_rel (P := fun d' d => P d' d = true) (st.word x) hr with
            ⟨f₁, f₂⟩ | ⟨e', e, f₁, f₂, he⟩
          · rw [f₁, f₂]
            cases d' <;> cases d <;> simp only [Steps.optRel, Bool.false_eq_true] at hd
            · rfl
            · exact hd
          · rw [f₁, f₂]
            exact he
        · simp only [hx, Bool.false_eq_true, ↓reduceIte]
          rfl
  · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨hs, rfl⟩ := h
    exact TRes.Rel.refl_of (stepTerm_ne_goto I env st hs)

end Fe.Sonatina.H
