import Fe.Sonatina.Cfg.AdceHOps

/-!
# The value of an initializer is of its type (`s3/constdata`)

`ginitToVal_fitsIn`: the value `ginitToVal` gives an initializer at a type fits the type.  `ConstData` (`Stage3/Steps/ConstDataTy.lean`)
and the dead code check (`AdceH`, a dead `const.load`) read it.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## The value of an initializer is of its type -/

theorem wrap_lt_pow (bits : Nat) (n : Int) : wrap bits n < 2 ^ bits := Fe.Sonatina.Cfg.AdceH.wrap_lt bits n

theorem fitsEach_mapM {structs : List (String × List Ty)} {α : Type} (g : α → Option H.Val) (tyOf : α → Ty) :
    ∀ (l : List α) (vs : List H.Val), l.mapM g = some vs →
      (∀ a ∈ l, ∀ v, g a = some v → v.fitsIn structs (tyOf a) = true) →
      Val.fitsEach structs vs (l.map tyOf) = true
  | [], vs, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, vs, h, hp => by
    simp only [List.mapM_cons] at h
    cases hga : g a with
    | none => simp [hga] at h
    | some v =>
      cases hl : l.mapM g with
      | none => simp [hga, hl] at h
      | some vs' =>
        simp [hga, hl] at h
        subst h
        simp only [List.map_cons, Val.fitsEach, Bool.and_eq_true]
        exact ⟨hp a (List.mem_cons_self ..) v hga,
          fitsEach_mapM g tyOf l vs' hl (fun b hb => hp b (List.mem_cons_of_mem _ hb))⟩

theorem ginitToVal_fitsIn (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (v : H.Val), ginitToVal structs f ty init = some v →
      v.fitsIn structs ty = true := by
  intro f
  induction f with
  | zero =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [ginitToVal] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [Val.fitsIn, wrap_lt_pow]
        · cases h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h
  | succ f ih =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [ginitToVal] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [Val.fitsIn, wrap_lt_pow]
        · cases h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [ginitToVal] at h
        split at h
        · next hl =>
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨vs, hvs, rfl⟩ := h
          rw [Val.fitsIn_agg_of_ne_enum (by simp)]
          simp only [Ty.fieldTys]
          have := fitsEach_mapM (structs := structs) (ginitToVal structs f e) (fun _ => e) items vs hvs
            (fun a _ w hw => ih e a w hw)
          rw [List.map_const', beq_iff_eq.mp hl] at this
          exact this
        · cases h
      | int _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [ginitToVal] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then _ else none) = some v at h
          split at h
          · next hl =>
            simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨vs, hvs, rfl⟩ := h
            rw [Val.fitsIn_agg_of_ne_enum (by simp)]
            simp only [Ty.fieldTys, hs]
            have := fitsEach_mapM (structs := structs) (fun p : Ty × GInit => ginitToVal structs f p.1 p.2) Prod.fst
              (tys.zip fields) vs hvs (fun a _ w hw => ih a.1 a.2 w hw)
            rw [List.map_fst_zip (by simp [beq_iff_eq.mp hl])] at this
            exact this
          · cases h
      | int _ => simp [ginitToVal] at h
      | array _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h

end Fe.Sonatina.Stage3.Place.ConstData
