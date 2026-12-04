import Fe.Sonatina.Stage3.Steps.ObjLowerLoad

/-!
# The input's load of an aggregate (`s3/enumtier`, step 2)

`State.loadV` of a type with fields that is no enum is the loads of its fields one after the other (`LoadVSeq`), as for
`State.loadTy` (`ObjLowerLoad.lean`).
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

/-- The loads of the fields one after the other, from offset `o`: the types, the values, the sizes each spans. -/
inductive LoadVSeq (structs : List (String × List Ty)) (st : State) (b f : Nat) :
    Nat → List Ty → List Val → List Nat → Prop
  | nil {o : Nat} : LoadVSeq structs st b f o [] [] []
  | cons {o : Nat} {t : Ty} {ts : List Ty} {v : Val} {vs : List Val} {m : Nat} {ms : List Nat} :
      st.loadV structs b f o t = some (v, m) → LoadVSeq structs st b f (o + m) ts vs ms →
      LoadVSeq structs st b f o (t :: ts) (v :: vs) (m :: ms)

theorem foldlM_loadVSeq {structs : List (String × List Ty)} {st : State} {b f o : Nat} :
    ∀ (tys : List Ty) (vs0 : List Val) (n0 : Nat) (res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (vs0, n0) = some res ↔
      ∃ vs1 ms, res = (vs0 ++ vs1, n0 + ms.sum) ∧ LoadVSeq structs st b f (o + n0) tys vs1 ms
  | [], vs0, n0, res => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], [], by simp, .nil⟩
    · rintro ⟨vs1, ms, rfl, h⟩; cases h; simp
  | t :: tys, vs0, n0, res => by
    simp only [List.foldlM_cons]
    cases hl : st.loadV structs b f (o + n0) t with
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
      refine Iff.trans (foldlM_loadVSeq tys (vs0 ++ [v]) (n0 + m) res) ?_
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

theorem State.loadV_agg_eq {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) :
    st.loadV structs b (f + 1) o ty =
      (tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0)).bind fun r => some (.agg r.1, r.2) := by
  cases ty <;> first
    | (exfalso; simp [Ty.fieldTys] at hT; done)
    | (simp only [State.loadV, hT, Option.bind_eq_bind, Option.bind_some, Option.pure_def])

/-- A typed load of a type with fields is the loads of its fields one after the other. -/
theorem State.loadV_agg_inv {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) {v : Val} {n : Nat}
    (h : st.loadV structs b (f + 1) o ty = some (v, n)) :
    ∃ vs ms, v = .agg vs ∧ n = ms.sum ∧ LoadVSeq structs st b f o tys vs ms := by
  rw [State.loadV_agg_eq hT] at h
  cases hf : tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b f (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) with
  | none => rw [hf, Option.bind_none] at h; cases h
  | some res =>
    rw [hf] at h
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨vs1, ms, hr, hs⟩ := (foldlM_loadVSeq tys [] 0 res).mp hf
    subst hr
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨vs1, ms, by simp, by simp, by simpa using hs⟩

theorem State.loadV_agg_of {structs : List (String × List Ty)} {st : State} {b f o : Nat} {ty : Ty}
    {tys : List Ty} (hT : ty.fieldTys structs = some tys) {vs : List Val} {ms : List Nat}
    (h : LoadVSeq structs st b f o tys vs ms) : st.loadV structs b (f + 1) o ty = some (.agg vs, ms.sum) := by
  rw [State.loadV_agg_eq hT]
  have := (foldlM_loadVSeq (structs := structs) (st := st) (b := b) (f := f) (o := o) tys [] 0 ([] ++ vs, 0 + ms.sum)).mpr
    ⟨vs, ms, rfl, by simpa using h⟩
  rw [this]
  simp

end Fe.Sonatina.H
