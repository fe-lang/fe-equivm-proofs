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

end Fe.Sonatina.H
