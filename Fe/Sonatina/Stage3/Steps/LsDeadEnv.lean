import Fe.Sonatina.Stage3.Steps.LsDead
import Fe.Sonatina.Stage3.Steps.LsAvail
import Fe.Sonatina.Cfg.AdceAllocSim

/-!
# The environments of the dead stores' hop (`s3/loops`, `load_store`, hop D2)

`DRel D w e' e` relates the output's environment `e'` to the input's `e` at the world `w` of `Cfg/InjW.lean`: a value that is no
value of `D` (the values derived from the write-only roots) is bound to related values; a value of `D` the output binds is a
pointer to a block of the output that is below the output's watermark and no block of the input maps to (it is unmapped), and the
input binds it to a pointer; and a value of `D` the input binds is a pointer to a block below the input's watermark that no block
of the output maps to.  So the blocks of the roots are private to each run: the output never reads or writes them, the input only
writes them, and a world extension (`InjW.le`) keeps both facts, as the watermarks are above the blocks.
-/

namespace Fe.Sonatina.Stage3.Place.LsDeadEnv

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The environment without the values of `D`. -/
def eraseD (D : List Nat) (e : HEnv) : HEnv := D.foldl (fun m k => m.erase k) e

theorem eraseD_get (D : List Nat) : ∀ (e : HEnv) (k : Nat), (eraseD D e)[k]? = if k ∈ D then none else e[k]? := by
  induction D with
  | nil => intro e k; simp [eraseD]
  | cons d D ih =>
    intro e k
    simp only [eraseD, List.foldl_cons] at ih ⊢
    rw [ih (e.erase d) k, Std.TreeMap.getElem?_erase]
    by_cases hk : k = d
    · subst hk; simp
    · have : ¬ compare d k = .eq := by rw [compare_eq_iff_eq]; exact fun h => hk h.symm
      simp [this, hk]

structure DRel (D : List Nat) (w : InjW) (e' e : HEnv) : Prop where
  ok : ∀ k v', k ∉ D → e'[k]? = some v' → ∃ v, e[k]? = some v ∧ ValRel w.inj v' v
  left : ∀ k v', k ∈ D → e'[k]? = some v' →
    ∃ b' b o, v' = .ptr b' o ∧ e[k]? = some (.ptr b o) ∧ b' < w.nL ∧ w.inj.map b' = none
  right : ∀ k v, k ∈ D → e[k]? = some v → ∃ b o, v = .ptr b o ∧ b < w.nR ∧ ∀ x', w.inj.map x' ≠ some b

namespace DRel

variable {D : List Nat} {w w' : InjW} {e' e : HEnv}

theorem mono (h : DRel D w e' e) (hle : InjW.le w w') : DRel D w' e' e where
  ok k v' hk hv := by
    obtain ⟨v, hv, hr⟩ := h.ok k v' hk hv
    exact ⟨v, hv, hr.mono hle.inj⟩
  left k v' hk hv := by
    obtain ⟨b', b, o, rfl, hb, hlt, hm⟩ := h.left k v' hk hv
    exact ⟨b', b, o, rfl, hb, Nat.lt_of_lt_of_le hlt hle.nL, hle.unmapped_left hlt hm⟩
  right k v hk hv := by
    obtain ⟨b, o, rfl, hlt, hm⟩ := h.right k v hk hv
    exact ⟨b, o, rfl, Nat.lt_of_lt_of_le hlt hle.nR, hle.unmapped_right hlt hm⟩

theorem envRel (h : DRel D w e' e) : Fe.Sonatina.Cfg.EnvRel w.inj (eraseD D e') e := fun k v' hk => by
  rw [eraseD_get] at hk
  by_cases hD : k ∈ D
  · rw [ite_eq_left hD] at hk; cases hk
  · rw [ite_eq_right hD] at hk
    exact h.ok k v' hD hk

theorem empty (D : List Nat) (w : InjW) : DRel D w {} {} where
  ok k v' _ hv := by simp at hv
  left k v' _ hv := by simp at hv
  right k v _ hv := by simp at hv

/-- Binding a value that is no value of `D` to related values. -/
theorem insert_nonD (h : DRel D w e' e) {k : Nat} (hk : k ∉ D) {v' v : H.Val} (hv : ValRel w.inj v' v) :
    DRel D w (e'.insert k v') (e.insert k v) where
  ok j u' hj hu := by
    rw [insert_get] at hu ⊢
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true, Option.some.injEq] at hu ⊢
      subst hu
      exact ⟨v, rfl, hv⟩
    · simp only [hkj, ite_false] at hu ⊢
      exact h.ok j u' hj hu
  left j u' hj hu := by
    have hkj : k ≠ j := fun hh => hk (hh ▸ hj)
    rw [insert_get, ite_eq_right hkj] at hu
    obtain ⟨b', b, o, rfl, hb, hlt, hm⟩ := h.left j u' hj hu
    exact ⟨b', b, o, rfl, by rw [insert_get, ite_eq_right hkj]; exact hb, hlt, hm⟩
  right j u hj hu := by
    have hkj : k ≠ j := fun hh => hk (hh ▸ hj)
    rw [insert_get, ite_eq_right hkj] at hu
    exact h.right j u hj hu

/-- Binding a value of `D` to a pointer of each side, the output's below its watermark and unmapped, the input's below its
    watermark and out of the range. -/
theorem insert_D (h : DRel D w e' e) {k : Nat} (hk : k ∈ D) {b' b o : Nat} (hlt' : b' < w.nL) (hm' : w.inj.map b' = none)
    (hlt : b < w.nR) (hm : ∀ x', w.inj.map x' ≠ some b) :
    DRel D w (e'.insert k (.ptr b' o)) (e.insert k (.ptr b o)) where
  ok j u' hj hu := by
    have hkj : k ≠ j := fun hh => hj (hh ▸ hk)
    rw [insert_get, ite_eq_right hkj] at hu
    obtain ⟨v, hv, hr⟩ := h.ok j u' hj hu
    exact ⟨v, by rw [insert_get, ite_eq_right hkj]; exact hv, hr⟩
  left j u' hj hu := by
    rw [insert_get] at hu
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true, Option.some.injEq] at hu
      subst hu
      exact ⟨b', b, o, rfl, by rw [insert_get]; simp, hlt', hm'⟩
    · rw [ite_eq_right hkj] at hu
      obtain ⟨c', c, p, rfl, hb, hl, hmm⟩ := h.left j u' hj hu
      exact ⟨c', c, p, rfl, by rw [insert_get, ite_eq_right hkj]; exact hb, hl, hmm⟩
  right j u hj hu := by
    rw [insert_get] at hu
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true, Option.some.injEq] at hu
      subst hu
      exact ⟨b, o, rfl, hlt, hm⟩
    · rw [ite_eq_right hkj] at hu
      exact h.right j u hj hu

/-- Binding results none of which is a value of `D` to related values. -/
theorem bind_nonD (structs : List (String × List Ty)) (h : DRel D w e' e) {ds : List (Nat × Ty)}
    (hd : ∀ d ∈ ds, d.1 ∉ D) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel w.inj) vs' vs) {e₁' : HEnv}
    (hb : H.bindVals structs e' ds vs' = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ DRel D w e₁' e₁ := by
  obtain ⟨hlen, hfit, rfl⟩ := AdceH.bindVals_iff.mp hb
  have key : ∀ {vs' vs : List H.Val}, List.Forall₂ (ValRel w.inj) vs' vs → ∀ (ds : List (Nat × Ty)),
      (∀ d ∈ ds, d.1 ∉ D) → ∀ (e₀' e₀ : HEnv), DRel D w e₀' e₀ →
        DRel D w ((ds.zip vs').foldl (fun m x => m.insert x.1.1 x.2) e₀')
          ((ds.zip vs).foldl (fun m x => m.insert x.1.1 x.2) e₀) := by
    intro vs' vs hv
    induction hv with
    | nil => intro ds _ e₀' e₀ h; cases ds <;> simpa using h
    | cons hv' _ ih =>
      intro ds hd e₀' e₀ h
      cases ds with
      | nil => simpa using h
      | cons d ds =>
        simp only [List.zip_cons_cons, List.foldl_cons]
        exact ih ds (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) _ _
          (h.insert_nonD (hd d (List.mem_cons_self ..)) hv')
  have hfit' : ∀ {vs' vs : List H.Val}, List.Forall₂ (ValRel w.inj) vs' vs → ∀ (ds : List (Nat × Ty)),
      (∀ z ∈ ds.zip vs', z.2.fitsIn structs z.1.2 = true) → ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true := by
    intro vs' vs hv
    induction hv with
    | nil => intro ds _ z hz; cases ds <;> simp at hz
    | cons hv' _ ih =>
      intro ds hf z hz
      cases ds with
      | nil => simp at hz
      | cons d ds =>
        simp only [List.zip_cons_cons, List.mem_cons] at hz hf
        rcases hz with rfl | hz
        · rw [← hv'.fitsIn_eq structs]
          exact hf _ (Or.inl rfl)
        · exact ih ds (fun z' hz' => hf z' (Or.inr hz')) z hz
  refine ⟨_, AdceH.bindVals_iff.mpr ⟨hlen.trans hv.length_eq, hfit' hv ds hfit, rfl⟩, ?_⟩
  exact key hv ds hd _ _ h

end DRel

end Fe.Sonatina.Stage3.Place.LsDeadEnv
