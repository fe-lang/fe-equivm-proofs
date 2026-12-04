import Fe.Sonatina.Cfg.AddFresh

/-!
# Adding fresh arithmetic is a refinement (`s3/loops`)

`AddFresh.addOkWithB cls` admits added statements of the class `cls`; `AddFresh.addOkB` is its instance for `agg.make` and
`extract_value` (`AddFresh.freshInst`).  `loop_strength_reduce` adds `ptr_to_int`, `add`, `sub` and `mul`: a binary operation or a cast
never ends in `ub`, an exit, an allocation or a halt: it gives its value or is stuck (`stepInst_arith_cases`), so it is `Pure`
(`pure_of_arithInst`), whatever its operands.  `AddFresh.addOkWithB_sound` takes this lemma for the class `arithInst`.
-/

namespace Fe.Sonatina.Cfg.AddFresh

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place

/-- The instructions `loop_strength_reduce` adds: a binary operation or a cast. -/
def arithInst : HInst → Bool
  | .base (.bin ..) => true
  | .base (.cast ..) => true
  | _ => false

theorem stepInst_arith_cases {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst} (h : arithInst i = true)
    {r : H.IRes} (hr : H.stepInst c I e st i = r) : (∃ vs, r = .ok vs st) ∨ ∃ w, r = .stuck w := by
  cases i <;> simp only [arithInst] at h <;> try (exact absurd h (by decide))
  rename_i i
  cases i <;> simp only at h <;> try (exact absurd h (by decide))
  · simp only [H.stepInst] at hr
    repeat' split at hr
    all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩
  · simp only [H.stepInst] at hr
    repeat' split at hr
    all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩

theorem pure_of_arithInst {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} (h : arithInst s.inst = true) : Pure c I s := by
  refine ⟨fun g as hc => by rw [hc] at h; simp [arithInst] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_arith_cases h hi with ⟨vs, hv⟩ | ⟨w, hw⟩
    · cases hv; exact ⟨_, rfl⟩
    · cases hw
  | exit hi => rcases stepInst_arith_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | ub hi => rcases stepInst_arith_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | alloca hs' => rw [hs'] at h; simp [arithInst] at h
  | objAlloc hs' => rw [hs'] at h; simp [arithInst] at h
  | malloc hs' => rw [hs'] at h; simp [arithInst] at h
  | exhausted hs' => rw [hs'] at h; simp [arithInst] at h

end Fe.Sonatina.Cfg.AddFresh
