import Fe.Sonatina.Stage3.Steps.EvmLegBlk
import Fe.Sonatina.Stage3.Steps.EvmLegPhi

/-!
# EVM legalization, core tier: how a block ends (`s3/s7a`)

The output's terminator ends the block as the input's does: the same branch, the same halting
outcome, or a return of the input's values widened and typed by the function's result types.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- How the output's terminator result is the input's. -/
def TermRel (structs : List (String × List Ty)) (rets : List Ty) :
    TRes H.Val H.State H.Outcome → TRes H.Val H.State H.Outcome → Prop
  | .goto d' st', .goto d st => d' = d ∧ st' = st
  | .ret vs' st', .ret vs st => st' = st ∧
      F3 (fun (τ : Ty) v' v => v' = norm v ∧ v.fitsIn structs τ = true) rets vs' vs
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem stepTerm_ret_inv {I : ExecutionEnv} {e : HEnv} {st : H.State} {t : HTerm}
    {vals : List H.Val} (h : H.stepTerm I e st t = .ret vals) : ∃ vs, t = .base (.ret vs) := by
  cases t with
  | base t =>
    cases t with
    | ret vs => exact ⟨vs, rfl⟩
    | _ =>
      exfalso
      simp only [H.stepTerm] at h
      repeat' split at h
      all_goals simp at h
  | returnCode o l =>
    exfalso
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp at h
  | revertWord s w =>
    exfalso
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp at h

theorem ret_F3 {structs : List (String × List Ty)} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} (hE : EnvT structs D ρ e' e) :
    ∀ (vs : List Operand) (rets : List Ty) (vals : List H.Val), vs.mapM (evalOp e) = some vals →
      vs.length = rets.length →
      (∀ p ∈ vs.zip rets, ∃ ty, opTy D p.1 = some ty ∧ compat structs ty p.2 = true) →
      (∀ o ∈ vs, immOk o = true) →
      F3 (fun (τ : Ty) v' v => v' = norm v ∧ v.fitsIn structs τ = true) rets (vals.map norm) vals
  | [], rets, vals, hm, hl, _, _ => by
    simp at hm hl
    subst hm
    have : rets = [] := List.length_eq_zero_iff.mp hl.symm
    subst this
    exact .nil
  | o :: vs, [], vals, hm, hl, _, _ => by simp at hl
  | o :: vs, r :: rets, vals, hm, hl, hty, hi => by
    simp only [List.mapM_cons] at hm
    cases hx : evalOp e o with
    | none => simp [hx] at hm
    | some v =>
      cases hr : vs.mapM (evalOp e) with
      | none => simp [hx, hr] at hm
      | some vs₁ =>
        simp [hx, hr] at hm
        subst hm
        obtain ⟨ty, hty₁, hc⟩ := hty (o, r) (by simp)
        refine .cons ⟨rfl, fits_of_compat_any hc (operand_fits' hE (hi o (by simp)) hty₁ hx)⟩ ?_
        exact ret_F3 hE vs rets vs₁ hr (by simpa using hl)
          (fun p hp => hty p (List.mem_cons_of_mem _ hp)) (fun o' ho' => hi o' (List.mem_cons_of_mem _ ho'))

/-- The output's terminator ends the block as the input's. -/
theorem term_sim {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat} {f : HFunc}
    {e₂' e₂ : HEnv} (hE : EnvT c.structs D ρ e₂' e₂) {t t' : HTerm}
    (hT : termWhy c.structs D f ρ t t' = none) {st : H.State} {r' : TRes H.Val H.State H.Outcome}
    (h : hTRes st (H.stepTerm I e₂' st t') = some r') :
    ∃ r, hTRes st (H.stepTerm I e₂ st t) = some r ∧ TermRel c.structs f.rets r' r := by
  obtain ⟨hteq, hv, hret⟩ := termWhy_facts hT
  subst hteq
  have hops : ∀ o ∈ t.ops, evalOp e₂' (wop ρ o) = (evalOp e₂ o).map norm :=
    fun o ho => evalOp_wide hE (hv o ho)
  by_cases hr : ∃ vs, t = .base (.ret vs)
  · obtain ⟨vs, rfl⟩ := hr
    obtain ⟨hlen, hty⟩ := hret vs rfl
    simp only [HTerm.mapOps, Term.mapOps, H.stepTerm] at h ⊢
    cases hm : (vs.map (wop ρ)).mapM (evalOp e₂') with
    | none => simp [hm, hTRes] at h
    | some vals' =>
      obtain ⟨vals, hvals, rfl⟩ := mapM_wide hE vs
        (fun o ho => hv o (by simp [HTerm.ops, Term.args, ho])) vals' hm
      have hall : (vals.map norm).all H.Val.isScalar = vals.all H.Val.isScalar := by
        simp [List.all_map, Function.comp_def, norm_isScalar]
      rw [hm] at h
      simp only [hall] at h
      rw [hvals]
      by_cases hsc : vals.all H.Val.isScalar = true
      · simp only [hsc, if_true, hTRes, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, rfl, ?_⟩
        exact ret_F3 hE vs f.rets vals hvals hlen hty
          (fun o ho => by
            have := hv o (by simp [HTerm.ops, Term.args, ho])
            simp only [valOp, Bool.and_eq_true] at this
            exact this.1)
      · simp [hsc, hTRes] at h
  · have hnr : ∀ vs, t ≠ .base (.ret vs) := fun vs h => hr ⟨vs, h⟩
    rw [stepTerm_norm I st (wop ρ) t hnr hops] at h
    refine ⟨r', h, ?_⟩
    cases r' with
    | goto d st₁ => exact ⟨rfl, rfl⟩
    | halt x => rfl
    | ret vs st₁ =>
      exfalso
      cases hst : H.stepTerm I e₂ st t <;> simp [hTRes, hst] at h
      next vals =>
        obtain ⟨vs₀, hvs₀⟩ := stepTerm_ret_inv hst
        exact hr ⟨vs₀, hvs₀⟩

end Fe.Sonatina.Stage3.Place.EvmLeg
