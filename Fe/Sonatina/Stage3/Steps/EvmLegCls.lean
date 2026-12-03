import Fe.Sonatina.Stage3.Steps.EvmLegBound

/-!
# EVM legalization, core tier: what `classify` says (`s3/s7a`)

Inversions of `classify`: the statement a `zext`, `trunc` or overflow classification is of.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

set_option hygiene false in
/-- Closes a `classify` equation that names another arm. -/
local macro "cls_close" : tactic =>
  `(tactic| first | (simp at h; done) | (split at h <;> first | (simp at h; done) | (split at h <;> simp at h)))

theorem classify_zext {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} {x : Operand}
    (h : classify D s = .ok (.zext d k x)) :
    ∃ m, s.dsts = [(d, .int m)] ∧ s.inst = .base (.cast .zext x (.int m)) ∧ opBits D x = some k ∧
      (k = 1 ∨ narrow k = true) ∧ k < m ∧ (narrow m = true ∨ m = 256) := by
  unfold classify at h
  split at h
  · next d₀ m x₀ m' h1 h2 =>
    split at h
    · next k₀ hk =>
      split at h
      · next hc =>
        simp only [Except.ok.injEq, RK.zext.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hm, hk1⟩, hkm⟩, hm2⟩ := hc
        subst hm
        exact ⟨m, h1, h2, hk, hk1, hkm, hm2⟩
      · cls_close
    · cls_close
  all_goals cls_close

theorem classify_trunc {D : List (Nat × Ty)} {s : HStmt} {d n k : Nat} {x : Operand}
    (h : classify D s = .ok (.trunc d n k x)) :
    s.dsts = [(d, .int n)] ∧ s.inst = .base (.cast .trunc x (.int n)) ∧ opBits D x = some k ∧
      narrow n = true ∧ (narrow k = true ∨ k = 256) ∧ n < k := by
  unfold classify at h
  split at h
  · next d₀ m x₀ m' h1 h2 =>
    split at h
    · cls_close
    · cls_close
  · next d₀ n₀ x₀ n' h1 h2 =>
    split at h
    · next k₀ hk =>
      split at h
      · next hc =>
        simp only [Except.ok.injEq, RK.trunc.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hn, hn2⟩, hk1⟩, hlt⟩ := hc
        subst hn
        exact ⟨h1, h2, hk, hn2, hk1, hlt⟩
      · cls_close
    · cls_close
  all_goals cls_close

theorem classify_ovf {D : List (Nat × Ty)} {s : HStmt} {add : Bool} {d f : Nat} {a b : Operand}
    (h : classify D s = .ok (.ovf add d f a b)) :
    ∃ op, s.dsts = [(d, .int 256), (f, .int 1)] ∧ s.inst = .base (.ovf op a b) ∧
      ((op = .uaddo ∧ add = true) ∨ (op = .usubo ∧ add = false)) ∧ opBits D a = some 256 ∧
      opBits D b = some 256 ∧ a ≠ .var d ∧ b ≠ .var d := by
  unfold classify at h
  split at h
  · next d₀ m x₀ m' h1 h2 =>
    split at h
    · cls_close
    · cls_close
  · next d₀ n₀ x₀ n' h1 h2 =>
    split at h
    · cls_close
    · cls_close
  · next d₀ f₀ op a₀ b₀ h1 h2 =>
    split at h
    · next hc =>
      simp only [Except.ok.injEq, RK.ovf.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hop, ha⟩, hb⟩, hne⟩ := hc
      refine ⟨op, h1, h2, ?_, ha, hb, hne.1, hne.2⟩
      cases op <;> first | (left; exact ⟨rfl, by decide⟩) | (right; exact ⟨rfl, by decide⟩) |
        (exfalso; revert hop; decide)
    · simp at h
  all_goals cls_close

theorem classify_inplace_cases {D : List (Nat × Ty)} {s : HStmt} (h : classify D s = .ok .inPlace) :
    (∀ x t, s.inst ≠ .base (.cast .zext x t)) ∧ (∀ x t, s.inst ≠ .base (.cast .trunc x t)) ∧
      ∀ op a b, s.inst ≠ .base (.ovf op a b) := by
  obtain ⟨ds, i⟩ := s
  refine ⟨fun x t hi => ?_, fun x t hi => ?_, fun op a b hi => ?_⟩ <;> simp only at hi <;> subst hi <;>
    unfold classify at h <;> split at h <;>
    first | (simp at h; done) | (split at h <;> first | (simp at h; done) | (split at h <;> simp at h)) |
      (rename_i _ _ h1 _ _ _ _ _; exact h1 _ _ rfl) | (rename_i _ _ _ h2 _ _ _ _; exact h2 _ _ rfl) |
      (rename_i _ _ _ _ h3 _ _ _; exact h3 _ _ _ rfl)

end Fe.Sonatina.Stage3.Place.EvmLeg
