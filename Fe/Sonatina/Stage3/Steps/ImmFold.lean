import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.Rename

/-!
# Statements computed from immediates, and the substitution of operands

A statement whose operands are immediates computes a constant: `foldOf` reads it off the statement, with H's own evaluation
(`stepInst_fold`, `hstep_fold`): a binary operation, a comparison, `is_zero`, a `zext`, `sext`, `trunc` or `bitcast` of an immediate, and the hash of immediate words.  A checker that replaces the uses of such a value by the constant (`KbAlias`, for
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
    to what `BinOp.eval` gives.

    `is_zero` of an immediate is the `i1` `1` for zero, else `0` (`H.stepInst`).  A cast of an immediate integer to an integer type
    of H (`Ty.value`) by `zext`, `sext`, `trunc` or `bitcast` is `CastOp.eval` of the word at the target's width (`H.castVal`: the
    arm that is neither a pointer's nor an aggregate's); `intToPtr` or `bitcast` of an immediate to a pointer type is the
    256-bit integer of its value.  The other casts of an immediate (`ptrToInt`, `intToPtr` to an integer type) are not folded.

    `evm_keccak256_words` of immediates is the 256-bit hash of their words (`keccakOfWords`, as `H.stepInst` computes it: each word
    as 32 big-endian bytes; the words of immediates are state independent).  A word that is a variable is no fold. -/
def intCast : CastOp → Bool
  | .zext | .sext | .trunc | .bitcast => true
  | _ => false

def ptrCast : CastOp → Bool
  | .intToPtr | .bitcast => true
  | _ => false

theorem intCast_cases {op : CastOp} (h : intCast op = true) : op = .zext ∨ op = .sext ∨ op = .trunc ∨ op = .bitcast := by
  cases op <;> simp [intCast] at h ⊢

theorem ptrCast_cases {op : CastOp} (h : ptrCast op = true) : op = .intToPtr ∨ op = .bitcast := by
  cases op <;> simp [ptrCast] at h ⊢

/-- The word an immediate operand denotes. -/
def immWord : Operand → Option Nat
  | .imm _ a => some a
  | .var _ => none

def foldOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op (.imm w a) (.imm w' b)) =>
    if w == w' && !op.generic then some (v, w, op.eval w a b) else none
  | [(v, _)], .base (.cmp op (.imm w a) (.imm w' b)) =>
    if w == w' then some (v, 1, if op.eval w a b then 1 else 0) else none
  | [(v, _)], .base (.isZero (.imm _ a)) => some (v, 1, if a == 0 then 1 else 0)
  | [(v, _)], .base (.cast op (.imm w a) (.int tb)) =>
    if Ty.value (.int tb) && intCast op then some (v, tb, op.eval w a tb)
    else none
  | [(v, _)], .base (.cast op (.imm _ a) (.ptr _)) => if ptrCast op then some (v, 256, a) else none
  | [(v, _)], .base (.keccakWords ws) =>
    (ws.mapM immWord).map fun l => (v, 256, (keccakOfWords (l.map UInt256.ofNat)).toNat)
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
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact ⟨_, rfl⟩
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
  · obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hl
    obtain ⟨rfl, -, -⟩ := hl
    exact ⟨_, rfl⟩
  · cases h

/-- Only a binary operation, a comparison, `is_zero`, a cast or a hash of words is a fold (stated here so that no other module unfolds `foldOf`). -/
theorem foldOf_eq_none {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : ∀ op a b, s.inst ≠ .base (.cmp op a b)) (h3 : ∀ a, s.inst ≠ .base (.isZero a))
    (h4 : ∀ op a ty, s.inst ≠ .base (.cast op a ty)) (h5 : ∀ ws, s.inst ≠ .base (.keccakWords ws)) :
    foldOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold foldOf
  simp only at h1 h2 h3 h4 h5 ⊢
  split
  · exact absurd rfl (h1 _ _ _)
  · exact absurd rfl (h2 _ _ _)
  · exact absurd rfl (h3 _)
  · exact absurd rfl (h4 _ _ _)
  · exact absurd rfl (h4 _ _ _)
  · exact absurd rfl (h5 _)
  · rfl

/-- `castVal` of an immediate integer to an integer type of H by `zext`, `sext`, `trunc` or `bitcast`: the word, wrapped to the
    target.  (Proved here with `H.castVal` unfolded, as `AdceHOps.castVal_fits` does.) -/
theorem castVal_intImm {st : H.State} {op : CastOp} {w a tb : Nat} (hv : Ty.value (.int tb) = true)
    (hop : op = .zext ∨ op = .sext ∨ op = .trunc ∨ op = .bitcast) :
    H.castVal st op (.int w a) (.int tb) = some (.int tb (op.eval w a tb)) := by
  rcases hop with rfl | rfl | rfl | rfl <;> simp [H.castVal, hv, State.word, Val.word, Val.bits, Ty.bits]

/-- `castVal` of an immediate integer to a pointer type by `intToPtr` or `bitcast`: the integer of 256 bits of its value. -/
theorem castVal_intPtr {st : H.State} {op : CastOp} {w a : Nat} {T : Ty} (hop : op = .intToPtr ∨ op = .bitcast) :
    H.castVal st op (.int w a) (.ptr T) = some (.int 256 a) := by
  rcases hop with rfl | rfl <;> simp [H.castVal, Ty.value]

/-- Immediate operands evaluate to scalars whose words, at any state, are the immediates'. -/
theorem immWords_eval (e : HEnv) (st : H.State) : ∀ {ws : List Operand} {l : List Nat}, ws.mapM immWord = some l →
    ∃ vs, ws.mapM (H.evalOp e) = some vs ∧ vs.all Val.isScalar = true ∧ vs.map st.uword = l.map UInt256.ofNat
  | [], l, h => by
    obtain rfl : l = [] := (Option.some.inj h).symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .var _ :: ws, l, h => by simp [immWord] at h
  | .imm w a :: ws, l, h => by
    obtain ⟨l', hl', rfl⟩ : ∃ l', ws.mapM immWord = some l' ∧ l = a :: l' := by
      simp only [List.mapM_cons, immWord, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨l', hl', hl⟩ := h
      exact ⟨l', hl', hl.symm⟩
    obtain ⟨vs, hvs, hsc, hw⟩ := immWords_eval e st hl'
    refine ⟨.int w a :: vs, ?_, ?_, ?_⟩
    · simp [List.mapM_cons, H.evalOp, hvs]
    · simp [Val.isScalar, hsc]
    · simp [hw, State.uword, State.word, Val.word]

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
  · rename_i w₁ a
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    have hs : H.stepInst c I e st (.base (.isZero (.imm w₁ a))) = .ok [.int 1 (if a == 0 then 1 else 0)] st := rfl
    rw [hs] at h
    injection h with h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rename_i op w₁ a tb
    split at hf
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hv, hop⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      have hc' := castVal_intImm (st := st) (w := w₁) (a := a) hv (intCast_cases hop)
      have hs : H.stepInst c I e st (.base (.cast op (.imm w₁ a) (.int tb))) = .ok [.int tb (op.eval w₁ a tb)] st := by
        show (match H.castVal st op (.int w₁ a) (.int tb) with
          | some v => IRes.ok [v] st
          | none => .stuck "ill-typed operands") = _
        rw [hc']
      rw [hs] at h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · cases hf
  · rename_i op w₁ a T
    split at hf
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      have hc' := castVal_intPtr (st := st) (w := w₁) (a := a) (T := T) (ptrCast_cases hc)
      have hs : H.stepInst c I e st (.base (.cast op (.imm w₁ a) (.ptr T))) = .ok [.int 256 a] st := by
        show (match H.castVal st op (.int w₁ a) (.ptr T) with
          | some v => IRes.ok [v] st
          | none => .stuck "ill-typed operands") = _
        rw [hc']
      rw [hs] at h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · cases hf
  · rename_i ws
    obtain ⟨l, hl, hf'⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at hf'
    obtain ⟨rfl, rfl, rfl⟩ := hf'
    obtain ⟨vs, hvs, hsc, hw⟩ := immWords_eval e st hl
    have hs : H.stepInst c I e st (.base (.keccakWords ws)) =
        .ok [.int 256 (keccakOfWords (l.map UInt256.ofNat)).toNat] st := by
      simp [H.stepInst, hvs, hsc, hw]
    rw [hs] at h
    injection h with h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · cases hf

/-- A fold that gives values gives its constant, and keeps the state. -/
theorem hstep_fold {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {v w n : Nat} (h : HStep c I e st s (.ok vals st')) (hf : foldOf s = some (v, w, n)) :
    vals = [.int w n] ∧ st' = st := by
  cases h with
  | ok hi => exact stepInst_fold hf hi
  | alloca hs _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | objAlloc hs _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | malloc hs _ _ _ _ _ =>
    rw [foldOf_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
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
