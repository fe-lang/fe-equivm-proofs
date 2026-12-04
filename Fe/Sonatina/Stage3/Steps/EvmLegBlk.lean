import Fe.Sonatina.Stage3.Steps.EvmLegCall

/-!
# EVM legalization, core tier: terminators and phis (`s3/s7a`)

A terminator of the output is the input's with its operands widened, and runs as it does: its
branch, its halting outcome, and the values it returns (the input's widened, the function's
result types).  A block's phis take the input's values widened.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem State.word_norm (st : H.State) (v : H.Val) : st.word (norm v) = st.word v := norm_word _ _

theorem State.range_norm (st : H.State) (a : H.Val) (len : Nat) :
    st.range (norm a) len = st.range a len := by
  cases a <;> simp [norm, H.State.range]

theorem brCases_norm (w : H.Val → Nat) (hw : ∀ v, w (norm v) = w v) {e' e : HEnv}
    (g : Operand → Operand) :
    ∀ cs : List (Operand × Nat), (∀ c ∈ cs, evalOp e' (g c.1) = (evalOp e c.1).map norm) →
      (cs.map fun c => (g c.1, c.2)).mapM (H.caseEval w e') = cs.mapM (H.caseEval w e)
  | [], _ => rfl
  | (o, b) :: cs, h => by
    simp only [List.map_cons, List.mapM_cons]
    have := h (o, b) (List.mem_cons_self ..)
    have hc : H.caseEval w e' (g o, b) = H.caseEval w e (o, b) := by
      simp only [H.caseEval, this]
      cases evalOp e o <;> simp [H.scalarWord, hw, norm_isScalar]
    rw [hc, brCases_norm w hw g cs (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- A terminator that is not a `return`, with widened operands, runs as the original: the branch,
    or the halting outcome (it reads its operands by their words only). -/
theorem stepTerm_norm (I : ExecutionEnv) (st : H.State) {e' e : HEnv} (g : Operand → Operand)
    (t : HTerm) (hnr : ∀ vs, t ≠ .base (.ret vs))
    (h : ∀ o ∈ t.ops, evalOp e' (g o) = (evalOp e o).map norm) :
    H.stepTerm I e' st (t.mapOps g) = H.stepTerm I e st t := by
  cases t with
  | base t =>
    cases t with
    | jump d => rfl
    | br o nz z =>
      have ho := h o (by simp [HTerm.ops, Term.args])
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, ho]
      cases evalOp e o <;> simp [norm_isScalar, State.word_norm]
    | brTable sc d cs =>
      have hs := h sc (by simp [HTerm.ops, Term.args])
      have hc := brCases_norm st.word (State.word_norm st) g cs (fun c hc => h c.1 (by
        simp only [HTerm.ops, Term.args, List.mem_cons]
        exact .inr (List.mem_map_of_mem hc)))
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, hs, hc]
      cases evalOp e sc <;> cases cs.mapM (H.caseEval st.word e) <;>
        simp [norm_isScalar, State.word_norm]
    | ret vs => exact absurd rfl (hnr vs)
    | evmReturn a l =>
      have ha := h a (by simp [HTerm.ops, Term.args])
      have hl := h l (by simp [HTerm.ops, Term.args])
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, ha, hl]
      cases evalOp e a <;> cases evalOp e l <;> simp [norm_isScalar, State.word_norm, State.range_norm]
    | evmRevert a l =>
      have ha := h a (by simp [HTerm.ops, Term.args])
      have hl := h l (by simp [HTerm.ops, Term.args])
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, ha, hl]
      cases evalOp e a <;> cases evalOp e l <;> simp [norm_isScalar, State.word_norm, State.range_norm]
    | evmStop => rfl
    | evmInvalid => rfl
    | unreachable => rfl
    | evmSelfDestruct a =>
      have ha := h a (by simp [HTerm.ops, Term.args])
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, ha]
      cases evalOp e a <;> simp [norm_isScalar, H.State.uword, State.word_norm]
  | returnCode o l =>
    have ho := h o (by simp [HTerm.ops])
    have hl := h l (by simp [HTerm.ops])
    simp only [HTerm.mapOps, H.stepTerm, ho, hl]
    cases evalOp e o <;> cases evalOp e l <;> simp [norm_isScalar, State.word_norm]
  | revertWord sc w =>
    have ho := h sc (by simp [HTerm.ops])
    have hl := h w (by simp [HTerm.ops])
    simp only [HTerm.mapOps, H.stepTerm, ho, hl]
    cases evalOp e sc <;> cases evalOp e w <;> simp [norm_isScalar, State.word_norm]
  | returnWord w =>
    have ho := h w (by simp [HTerm.ops])
    simp only [HTerm.mapOps, H.stepTerm, ho]
    cases evalOp e w <;> simp [norm_isScalar, State.word_norm]
  | revertBareWord w =>
    have ho := h w (by simp [HTerm.ops])
    simp only [HTerm.mapOps, H.stepTerm, ho]
    cases evalOp e w <;> simp [norm_isScalar, State.word_norm]

/-- What an accepted terminator says: it is the input's widened, its operands are scalars, and a
    `return` returns values of the function's result types. -/
theorem termWhy_facts {structs : List (String × List Ty)} {D : List (Nat × Ty)} {f : HFunc}
    {ρ : Nat → Nat} {t t' : HTerm} (h : termWhy structs D f ρ t t' = none) :
    t' = t.mapOps (wop ρ) ∧ (∀ o ∈ t.ops, valOp D o = true) ∧
      ∀ vs, t = .base (.ret vs) → vs.length = f.rets.length ∧
        ∀ p ∈ vs.zip f.rets, ∃ ty, opTy D p.1 = some ty ∧ compat structs ty p.2 = true := by
  unfold termWhy at h
  split_ifs at h with h1 h2 h3
  · have hX : termOpsOk D t = true := by simpa using h1
    simp only [termOpsOk, List.all_eq_true, Bool.and_eq_true] at hX
    refine ⟨not_not.mp h3, fun o ho => (hX o ho).1, fun vs hvs => ?_⟩
    subst hvs
    have hR : retOk structs D f vs = true := by simpa [retBad] using h2
    simp only [retOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hR
    refine ⟨hR.1, fun p hp => ?_⟩
    simpa [Option.any_eq_true] using hR.2 p hp

end Fe.Sonatina.Stage3.Place.EvmLeg
