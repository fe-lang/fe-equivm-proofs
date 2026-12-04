import Fe.Sonatina.Stage3.Steps.ObjLowerFits
import Fe.Sonatina.Cfg.ObjPoison

/-!
# Typed loads of the output (`s3/enumtier`, step 2)

`State.loadTy` of an aggregate is the loads of its fields one after the other (`LoadSeq`); a load succeeds at more fuel
(`loadTy_mono`); it spans the size of the type (`loadTy_size`).
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

theorem foldlM_loadTy_mono {structs : List (String × List Ty)} {st : State} {b f g o : Nat}
    (ih : ∀ o ty r, st.loadTy structs b f o ty = some r → st.loadTy structs b g o ty = some r) :
    ∀ (tys : List Ty) (acc res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) acc = some res →
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b g (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) acc = some res
  | [], acc, res, hf => hf
  | t :: tys, acc, res, hf => by
    simp only [List.foldlM_cons] at hf ⊢
    cases hl : st.loadTy structs b f (o + acc.2) t with
    | none => simp [hl] at hf
    | some r =>
      obtain ⟨v, m⟩ := r
      simp only [hl, Option.bind_some, Option.pure_def] at hf
      simp only [ih _ _ _ hl, Option.bind_some, Option.pure_def]
      exact foldlM_loadTy_mono ih tys _ res hf

/-- A typed load that succeeds succeeds at more fuel, with the same result. -/
theorem State.loadTy_mono (structs : List (String × List Ty)) (st : State) (b : Nat) :
    ∀ (f g o : Nat) (ty : Ty) (r : Val × Nat), st.loadTy structs b f o ty = some r → f ≤ g →
      st.loadTy structs b g o ty = some r := by
  intro f
  induction f with
  | zero =>
    intro g o ty r h hg
    cases ty <;> first
      | (simp only [State.loadTy] at h ⊢; exact h)
      | (simp [State.loadTy] at h)
  | succ f ih =>
    intro g o ty r h hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    cases ty <;> first
      | (simp only [State.loadTy] at h ⊢; exact h)
      | (simp only [State.loadTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h ⊢
         obtain ⟨tys, hF, res, hf, rfl⟩ := h
         exact ⟨tys, hF, res, foldlM_loadTy_mono (fun o ty r hl => ih g o ty r hl (by omega)) tys _ res hf, rfl⟩)

/-- The loads of the fields one after the other, from offset `o`: the types, the values, the sizes each spans. -/
inductive LoadSeq (structs : List (String × List Ty)) (st : State) (b f : Nat) :
    Nat → List Ty → List Val → List Nat → Prop
  | nil {o : Nat} : LoadSeq structs st b f o [] [] []
  | cons {o : Nat} {t : Ty} {ts : List Ty} {v : Val} {vs : List Val} {m : Nat} {ms : List Nat} :
      st.loadTy structs b f o t = some (v, m) → LoadSeq structs st b f (o + m) ts vs ms →
      LoadSeq structs st b f o (t :: ts) (v :: vs) (m :: ms)

theorem foldlM_loadSeq {structs : List (String × List Ty)} {st : State} {b f o : Nat} :
    ∀ (tys : List Ty) (vs0 : List Val) (n0 : Nat) (res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (vs0, n0) = some res ↔
      ∃ vs1 ms, res = (vs0 ++ vs1, n0 + ms.sum) ∧ LoadSeq structs st b f (o + n0) tys vs1 ms
  | [], vs0, n0, res => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], [], by simp, .nil⟩
    · rintro ⟨vs1, ms, rfl, h⟩; cases h; simp
  | t :: tys, vs0, n0, res => by
    simp only [List.foldlM_cons]
    cases hl : st.loadTy structs b f (o + n0) t with
    | none =>
      simp only [hl, Option.bind_eq_bind, Option.bind_none]
      constructor
      · intro h; cases h
      · rintro ⟨vs1, ms, -, h⟩
        cases h with
        | cons h1 => rw [hl] at h1; cases h1
    | some r =>
      obtain ⟨v, m⟩ := r
      simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      refine Iff.trans (foldlM_loadSeq tys (vs0 ++ [v]) (n0 + m) res) ?_
      constructor
      · rintro ⟨vs1, ms, rfl, h⟩
        refine ⟨v :: vs1, m :: ms, ?_, .cons hl (by simpa [Nat.add_assoc] using h)⟩
        simp [Nat.add_assoc]
      · rintro ⟨vs1, ms, rfl, h⟩
        cases h with
        | @cons _ _ _ v' vs' m' ms' h1 h2 =>
          rw [hl] at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
          exact ⟨vs', ms', by simp [Nat.add_assoc], by simpa [Nat.add_assoc] using h2⟩

theorem State.loadTy_agg_eq {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) :
    st.loadTy structs b (f + 1) o ty =
      (tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0)).bind fun r => some (.agg r.1, r.2) := by
  cases ty <;> first
    | (exfalso; simp [Ty.fieldTys] at hT; done)
    | (simp only [State.loadTy, hT, Option.bind_eq_bind, Option.bind_some, Option.pure_def])

/-- A typed load of a type with fields is the loads of its fields one after the other. -/
theorem State.loadTy_agg_inv {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) {v : Val} {n : Nat}
    (h : st.loadTy structs b (f + 1) o ty = some (v, n)) :
    ∃ vs ms, v = .agg vs ∧ n = ms.sum ∧ LoadSeq structs st b f o tys vs ms := by
  rw [State.loadTy_agg_eq hT] at h
  cases hf : tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadTy structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) with
  | none => rw [hf, Option.bind_none] at h; cases h
  | some res =>
    rw [hf] at h
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨vs1, ms, hr, hs⟩ := (foldlM_loadSeq tys [] 0 res).mp hf
    subst hr
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨vs1, ms, by simp, by simp, by simpa using hs⟩

theorem State.loadTy_agg_of {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) {vs : List Val} {ms : List Nat}
    (h : LoadSeq structs st b f o tys vs ms) : st.loadTy structs b (f + 1) o ty = some (.agg vs, ms.sum) := by
  rw [State.loadTy_agg_eq hT]
  have := (foldlM_loadSeq (structs := structs) (st := st) (b := b) (f := f) (o := o) tys [] 0 ([] ++ vs, 0 + ms.sum)).mpr
    ⟨vs, ms, rfl, by simpa using h⟩
  rw [this]
  simp

theorem foldlM_sizeOf_sum {structs : List (String × List Ty)} {f : Nat} :
    ∀ (tys : List Ty) (a r : Nat),
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs f t) a = some r →
      ∃ ss, tys.mapM (sizeOf structs f) = some ss ∧ r = a + ss.sum
  | [], a, r, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact ⟨[], rfl, by simp [h]⟩
  | t :: tys, a, r, h => by
    simp only [List.foldlM_cons] at h
    cases hs : sizeOf structs f t with
    | none => simp [hs] at h
    | some s =>
      have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
      simp only [hs, e, Option.bind_some] at h
      obtain ⟨ss, hss, hr⟩ := foldlM_sizeOf_sum tys (a + s) r h
      refine ⟨s :: ss, ?_, by simp [hr]; omega⟩
      simp [List.mapM_cons, hs, hss]

/-- The size of a type with fields is the sum of the sizes of its fields. -/
theorem sizeOf_agg_inv {structs : List (String × List Ty)} {f n : Nat} {ty : Ty} {tys : List Ty}
    (hT : ty.fieldTys structs = some tys) (h : sizeOf structs (f + 1) ty = some n) :
    ∃ ss, tys.mapM (sizeOf structs f) = some ss ∧ n = ss.sum := by
  cases ty with
  | struct name =>
    simp only [Ty.fieldTys] at hT
    simp only [sizeOf, hT, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨ss, hss, hr⟩ := foldlM_sizeOf_sum tys 0 n h
    exact ⟨ss, hss, by simpa using hr⟩
  | array e k =>
    simp only [Ty.fieldTys, Option.some.injEq] at hT
    subst hT
    simp only [sizeOf, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨List.replicate k s, ?_, by simp⟩
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, List.mapM_cons, hs, ih]
  | _ => simp [Ty.fieldTys] at hT

theorem LoadSeq.sizes {structs : List (String × List Ty)} {st : State} {b f : Nat}
    (ih : ∀ (o : Nat) (ty : Ty) (v : Val) (m n : Nat), st.loadTy structs b f o ty = some (v, m) →
      sizeOf structs f ty = some n → m = n) :
    ∀ {o : Nat} {tys : List Ty} {vs : List Val} {ms : List Nat}, LoadSeq structs st b f o tys vs ms →
      ∀ {ss : List Nat}, tys.mapM (sizeOf structs f) = some ss → ms = ss
  | _, _, _, _, .nil, ss, h => by simp [List.mapM_nil] at h; exact h.symm
  | _, _, _, _, .cons h1 h2, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    rw [ih _ _ _ _ s h1 hs, LoadSeq.sizes ih h2 hss]

/-- A typed load spans the size of the type. -/
theorem State.loadTy_size (structs : List (String × List Ty)) (st : State) (b : Nat) :
    ∀ (f o : Nat) (ty : Ty) (v : Val) (m n : Nat), st.loadTy structs b f o ty = some (v, m) →
      sizeOf structs f ty = some n → m = n := by
  intro f
  induction f with
  | zero =>
    intro o ty v m n h hs
    cases ty <;> simp_all [State.loadTy, sizeOf]
  | succ f ih =>
    intro o ty v m n h hs
    cases hF : ty.fieldTys structs with
    | none =>
      cases ty <;> first
        | (simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h
           obtain ⟨_, _, -, rfl⟩ := h
           simp [sizeOf] at hs
           omega)
        | (simp [State.loadTy, hF] at h)
    | some tys =>
      obtain ⟨vs, ms, rfl, rfl, hseq⟩ := State.loadTy_agg_inv hF h
      obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hF hs
      rw [LoadSeq.sizes (fun o ty v m n => ih o ty v m n) hseq hss]

end Fe.Sonatina.H
