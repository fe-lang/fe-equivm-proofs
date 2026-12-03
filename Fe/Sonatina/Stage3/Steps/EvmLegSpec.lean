import Fe.Sonatina.Stage3.Steps.EvmLegAgg

/-!
# EVM legalization, core tier: what an accepted body says (`s3/s7a`)

Inversions of `bodyOk`, one statement at a time: an in-place statement, or a window.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem bodyOk_inplace {structs : List (String × List Ty)} {M : HModule} {D : List (Nat × Ty)}
    {ρ : Nat → Nat} {bnd : List (Nat × Nat)} {s : HStmt} {rest body' : List HStmt} {r : Found}
    (h : bodyOk structs M D ρ bnd (s :: rest) body' = .ok r) (hc : classify structs D s = .ok .inPlace) :
    ∃ rest', body' = legalStmt ρ s :: rest' ∧ inPlaceWhy structs M D s = none ∧
      plainShape structs D s = true ∧ bodyOk structs M D ρ (updBounds D bnd s) rest rest' = .ok r := by
  simp only [bodyOk, hc] at h
  cases body' with
  | nil => simp at h
  | cons s' rest' =>
    simp only at h
    split at h
    · simp at h
    · next hw =>
      by_cases hp : plainShape structs D s = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hs : s' = legalStmt ρ s
        · subst hs
          simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
          exact ⟨rest', rfl, hw, hp, h⟩
        · simp [hs] at h
      · simp [hp] at h

theorem bodyOk_win {structs : List (String × List Ty)} {M : HModule} {D : List (Nat × Ty)}
    {ρ : Nat → Nat} {bnd : List (Nat × Nat)} {s : HStmt} {rest body' : List HStmt} {r : Found}
    {k : RK} (h : bodyOk structs M D ρ bnd (s :: rest) body' = .ok r) (hc : classify structs D s = .ok k)
    (hk : ∀ _ : k = .inPlace, False) :
    ∃ ids, winIds (body'.take k.winLen) = some ids ∧ (body'.take k.winLen).length = k.winLen ∧
      (body'.take k.winLen) ∈ expectWins bnd ρ k ids ∧
      ∃ r', bodyOk structs M D ρ (updBounds D bnd s) rest (body'.drop k.winLen) = .ok r' ∧
        r = ⟨k.renPairs ids ++ r'.ren, k.tmpIds ids ++ r'.tmp⟩ := by
  cases k <;> first | exact (hk rfl).elim | skip
  all_goals
    simp only [bodyOk, hc] at h
    split at h
    · simp at h
    · next ids hid =>
      split at h
      · simp at h
      · next hne =>
        split at h
        · simp at h
        · next r' hr' =>
          simp only [Except.ok.injEq] at h
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, ne_eq, not_not,
            List.any_eq_false, decide_eq_false_iff_not] at hne
          obtain ⟨hl, hm⟩ := hne
          refine ⟨ids, hid, hl, ?_, r', hr', h.symm⟩
          simpa [List.any_eq_true, eq_comm] using hm

end Fe.Sonatina.Stage3.Place.EvmLeg
