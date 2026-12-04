import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.Rename

/-!
# Statements computed from immediates, and the substitution of operands

A statement whose operands are immediates computes a constant: `foldOf` reads it off the statement, with H's own evaluation
(`stepInst_fold`, `hstep_fold`).  A checker that replaces the uses of such a value by the constant (`KbAlias`, for
`known_bits_simplify`) substitutes the operands of a function through a list `L` of aliases `v ↦ t`, `t` a value or an
immediate (`aliasOp`, `mapFunc`): an operand reads the same through the aliases where each aliased value holds its alias's value
(`evalOp_aliasOp`).
-/

namespace Fe.Sonatina.Stage3.Place.ImmFold

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Folding -/

/-- `v = op a b` with `a` and `b` immediates of one width `w`: `(v, w', n)`, the integer `n` of `w'` bits the statement computes.
    It applies H's own evaluation: for a binary operation `w' = w` and `n = BinOp.eval op w a b` (what `H.binVal` computes on two
    integers of one width); for a comparison `w' = 1` and `n` is `1` or `0` as `CmpOp.eval op w a b` holds (the `cmp` arm of
    `H.stepInst`).  `stepInst_fold` is that the statement gives exactly this.

    It does not fold the generic divisions (`udiv`, `sdiv`, `umod`, `smod`: `binVal` is `none` for them, so the statement is
    stuck) nor operands of different widths (stuck too): for them it is `none`, so a checker that needs the fold refuses.  The
    division by zero of the EVM's divisions (`evm_udiv`, `evm_sdiv`, `evm_umod`, `evm_smod`) is defined in H (zero), so it folds
    to what `BinOp.eval` gives. -/
def foldOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op (.imm w a) (.imm w' b)) =>
    if w == w' && !op.generic then some (v, w, op.eval w a b) else none
  | [(v, _)], .base (.cmp op (.imm w a) (.imm w' b)) =>
    if w == w' then some (v, 1, if op.eval w a b then 1 else 0) else none
  | _, _ => none

/-- A fold defines exactly its one value. -/
theorem foldOf_dsts {s : HStmt} {v w n : Nat} (h : foldOf s = some (v, w, n)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold foldOf at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨_, rfl⟩
    · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- Only a binary operation or a comparison is a fold (stated here so that no other module unfolds `foldOf`). -/
theorem foldOf_eq_none {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : ∀ op a b, s.inst ≠ .base (.cmp op a b)) : foldOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold foldOf
  simp only at h1 h2 ⊢
  split
  · exact absurd rfl (h1 _ _ _)
  · exact absurd rfl (h2 _ _ _)
  · rfl

/-- A fold that runs gives its constant, and keeps the state. -/
theorem stepInst_fold {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {v w n : Nat}
    (hf : foldOf s = some (v, w, n)) {vals : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st s.inst = .ok vals st') : vals = [.int w n] ∧ st' = st := by
  rcases s with ⟨ds, i⟩
  simp only at h
  unfold foldOf at hf
  simp only at hf
  split at hf
  · rename_i op w₁ a w₂ b
    split at hf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨rfl, hg⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      -- by the definitions only: a `simp` with `H.binVal` would realize its match equations here and in `Cfg/RangeStep`
      have hb : H.binVal st op (.int w₁ a) (.int w₁ b) = some (.int w₁ (op.eval w₁ a b)) := by
        show (if op.generic || (w₁ != w₁) then (none : Option H.Val)
          else some (H.Val.int w₁ (op.eval w₁ a b))) = _
        simp only [hg, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hs : H.stepInst c I e st (.base (.bin op (.imm w₁ a) (.imm w₁ b))) = .ok [.int w₁ (op.eval w₁ a b)] st := by
        show (match H.binVal st op (.int w₁ a) (.int w₁ b) with
          | some v => IRes.ok [v] st
          | none => .stuck "ill-typed operands") = _
        rw [hb]
      rw [hs] at h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · cases hf
  · rename_i op w₁ a w₂ b
    split at hf
    · rename_i hc
      simp only [beq_iff_eq] at hc
      subst hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      have hs : H.stepInst c I e st (.base (.cmp op (.imm w₁ a) (.imm w₁ b))) =
          .ok [.int 1 (if op.eval w₁ a b then 1 else 0)] st := by
        show (if (w₁ == w₁) = true then IRes.ok [H.Val.int 1 (if op.eval w₁ a b then 1 else 0)] st
          else .stuck "ill-typed operands") = _
        simp only [beq_self_eq_true, ↓reduceIte]
      rw [hs] at h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · cases hf
  · cases hf

/-- A fold that gives values gives its constant, and keeps the state. -/
theorem hstep_fold {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {v w n : Nat} (h : HStep c I e st s (.ok vals st')) (hf : foldOf s = some (v, w, n)) :
    vals = [.int w n] ∧ st' = st := by
  cases h with
  | ok hi => exact stepInst_fold hf hi
  | alloca hs _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | objAlloc hs _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | malloc hs _ _ _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)] at hf
    cases hf

/-! ## The substitution -/

/-- The operand through the aliases `L`: a value `v ↦ t` of `L` is `t`, a value or an immediate. -/
def aliasOp (L : List (Nat × Operand)) : Operand → Operand
  | .var v => (L.lookup v).getD (.var v)
  | .imm w n => .imm w n

def mapBlock (L : List (Nat × Operand)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ t` of `L` replaced by `t`. -/
def mapFunc (L : List (Nat × Operand)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

/-- An operand reads the same through the aliases where each aliased value it names holds its alias's value. -/
theorem evalOp_aliasOp {L : List (Nat × Operand)} {e : HEnv} {o : Operand}
    (h : ∀ v t, o = .var v → L.lookup v = some t → ∃ val, e[v]? = some val ∧ H.evalOp e t = some val) :
    H.evalOp e (aliasOp L o) = H.evalOp e o := by
  cases o with
  | imm w n => rfl
  | var u =>
    show H.evalOp e ((L.lookup u).getD (.var u)) = e[u]?
    cases hl : L.lookup u with
    | none => rfl
    | some t =>
      obtain ⟨val, hv, ht⟩ := h u t rfl hl
      rw [hv]
      exact ht

theorem block_mapFunc {L : List (Nat × Operand)} {f : HFunc} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (mapFunc L f) id = some b') : ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock L b := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

end Fe.Sonatina.Stage3.Place.ImmFold
