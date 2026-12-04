import Fe.Sonatina.Stage3.Steps.ObjLowerVT
import Fe.Sonatina.Cfg.AggFactsV

/-!
# Facts about the value relation `VT` (`s3/enumtier`, step 2)

* `Ty.enumFree`, `Ty.plain`: a type that holds no enum by value, and one that holds no enum and no reference either.
  At such a type the lowered value is the input's: `VT_refl`, `VT_eq_of_plain`, `VT_iff_eq`.
* `VTs`: the list version.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-! ## Types that hold no enum, and no reference -/

/-- The type holds no enum by value (through the struct table; `fuel` bounds the nesting, and a type out of fuel is
    refused). -/
def Ty.enumFree (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int _ | _, .ptr _ | _, .objRef _ | _, .unit | _, .constRef _ => true
  | _, .enum _ => false
  | 0, _ => false
  | fuel + 1, .array e _ => Ty.enumFree structs fuel e
  | fuel + 1, .struct n => ((structs.lookup n).getD []).all (Ty.enumFree structs fuel)

/-- The type holds no enum and no `objref` or `constref` by value: the lowered value is the input's. -/
def Ty.plain (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int _ | _, .ptr _ | _, .unit => true
  | _, .objRef _ | _, .constRef _ | _, .enum _ => false
  | 0, _ => false
  | fuel + 1, .array e _ => Ty.plain structs fuel e
  | fuel + 1, .struct n => ((structs.lookup n).getD []).all (Ty.plain structs fuel)

theorem Ty.enumFree_of_plain (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), Ty.plain structs fuel T = true → Ty.enumFree structs fuel T = true
  | _, .int _, _ | _, .ptr _, _ | _, .unit, _ => by simp [Ty.enumFree]
  | _, .objRef _, h | _, .constRef _, h | _, .enum _, h => by simp [Ty.plain] at h
  | 0, .array _ _, h | 0, .struct _, h => by simp [Ty.plain] at h
  | fuel + 1, .array e _, h => by
    simp only [Ty.plain, Ty.enumFree] at h ⊢
    exact Ty.enumFree_of_plain structs fuel e h
  | fuel + 1, .struct n, h => by
    simp only [Ty.plain, Ty.enumFree, List.all_eq_true] at h ⊢
    exact fun x hx => Ty.enumFree_of_plain structs fuel x (h x hx)

/-- The children of a type that holds no enum hold none. -/
theorem Ty.enumFree_children {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {tys : List Ty}
    (h : Ty.enumFree structs (fuel + 1) T = true) (hT : T.fieldTys structs = some tys) :
    ∀ x ∈ tys, Ty.enumFree structs fuel x = true := by
  cases T with
  | struct n =>
    have e : (structs.lookup n).getD [] = tys := by simp only [Ty.fieldTys] at hT; rw [hT]; rfl
    simpa [Ty.enumFree, e, List.all_eq_true] using h
  | array e n =>
    have e : tys = List.replicate n e := by simp only [Ty.fieldTys, Option.some.injEq] at hT; exact hT.symm
    subst e
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    simpa [Ty.enumFree] using h
  | _ => simp [Ty.fieldTys] at hT

theorem Ty.plain_children {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {tys : List Ty}
    (h : Ty.plain structs (fuel + 1) T = true) (hT : T.fieldTys structs = some tys) :
    ∀ x ∈ tys, Ty.plain structs fuel x = true := by
  cases T with
  | struct n =>
    have e : (structs.lookup n).getD [] = tys := by simp only [Ty.fieldTys] at hT; rw [hT]; rfl
    simpa [Ty.plain, e, List.all_eq_true] using h
  | array e n =>
    have e : tys = List.replicate n e := by simp only [Ty.fieldTys, Option.some.injEq] at hT; exact hT.symm
    subst e
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    simpa [Ty.plain] using h
  | _ => simp [Ty.fieldTys] at hT

/-- A type with fields is a struct or an array. -/
theorem Ty.fieldTys_cases {structs : List (String × List Ty)} {T : Ty} {tys : List Ty}
    (hT : T.fieldTys structs = some tys) : (∃ n, T = .struct n) ∨ ∃ e n, T = .array e n := by
  cases T <;> simp [Ty.fieldTys] at hT
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-! ## `VT` at a type with no enum -/

variable {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum}

/-- A value of a type with fields, as the fields' values related to themselves. -/
theorem VT_refl_agg {T : Ty} {tys : List Ty} (hT : T.fieldTys c.structs = some tys) {fs : List H.Val}
    (hv : Val.fitsEach c.structs fs tys = true)
    (ih : ∀ ty ∈ tys, ∀ x : H.Val, x.fitsIn c.structs ty = true → VT c' c em les ty x x) :
    VT c' c em les T (.agg fs) (.agg fs) := by
  obtain ⟨hl, hz⟩ := fitsEach_spec hv
  refine .agg T hT hl.symm hl.symm fun i ty x' x hty hx' hx => ?_
  rw [hx'] at hx
  obtain rfl := Option.some.inj hx
  have hmem : (ty, x') ∈ tys.zip fs := by
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp [List.getElem?_zip_eq_some, hty, hx']⟩
  exact ih ty (List.mem_of_getElem? hty) x' (hz _ hmem)

/-- A value of a type that holds no enum is related to itself. -/
theorem VT_refl : ∀ (fuel : Nat) (T : Ty) (v : H.Val), Ty.enumFree c.structs fuel T = true →
    v.fitsIn c.structs T = true → VT c' c em les T v v
  | _, .int n, v, _, _ => .int n v
  | _, .ptr U, v, _, _ => .ptr U v
  | _, .unit, v, _, _ => .unit v
  | _, .constRef U, v, _, _ => .constRef U v
  | _, .objRef U, v, _, _ => .objRef U (Or.inl rfl)
  | _, .enum _, _, h, _ => by simp [Ty.enumFree] at h
  | 0, .array _ _, _, h, _ | 0, .struct _, _, h, _ => by simp [Ty.enumFree] at h
  | fuel + 1, .array e n, v, h, hv => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hv
    | agg fs =>
      have hT : (Ty.array e n).fieldTys c.structs = some (List.replicate n e) := rfl
      rw [Val.fitsIn_agg_of_fieldTys hT] at hv
      exact VT_refl_agg hT hv fun ty hty x hx =>
        VT_refl fuel ty x (Ty.enumFree_children h hT ty hty) hx
  | fuel + 1, .struct n, v, h, hv => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hv
    | agg fs =>
      cases hs : c.structs.lookup n with
      | none => simp [Val.fitsIn, Ty.fieldTys, hs] at hv
      | some tys =>
        have hT : (Ty.struct n).fieldTys c.structs = some tys := hs
        rw [Val.fitsIn_agg_of_fieldTys hT] at hv
        exact VT_refl_agg hT hv fun ty hty x hx =>
          VT_refl fuel ty x (Ty.enumFree_children h hT ty hty) hx

/-- At a type that holds no enum and no reference, the lowered value is the input's. -/
theorem VT_eq_of_plain (fuel : Nat) : ∀ (T : Ty) (v' v : H.Val), Ty.plain c.structs fuel T = true →
    VT c' c em les T v' v → v' = v := by
  induction fuel with
  | zero =>
    intro T v' v hp h
    cases h with
    | int | ptr | unit => rfl
    | constRef | objRef | enum => simp [Ty.plain] at hp
    | agg _ hT => rcases Ty.fieldTys_cases hT with ⟨n, rfl⟩ | ⟨e, n, rfl⟩ <;> simp [Ty.plain] at hp
  | succ f ih =>
    intro T v' v hp h
    cases h with
    | int | ptr | unit => rfl
    | constRef | objRef | enum => simp [Ty.plain] at hp
    | @agg _ tys fs' fs hT hl' hl hh =>
      have hc := Ty.plain_children hp hT
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi : i < tys.length
      · have h1 : fs'[i]? = some fs'[i] := List.getElem?_eq_getElem (by omega)
        have h2 : fs[i]? = some fs[i] := List.getElem?_eq_getElem (by omega)
        have h3 : tys[i]? = some tys[i] := List.getElem?_eq_getElem hi
        rw [h1, h2, ih tys[i] fs'[i] fs[i] (hc _ (List.getElem_mem hi)) (hh i _ _ _ h3 h1 h2)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem VT_iff_eq {fuel : Nat} {T : Ty} {v' v : H.Val} (hp : Ty.plain c.structs fuel T = true)
    (hv : v.fitsIn c.structs T = true) : VT c' c em les T v' v ↔ v' = v :=
  ⟨VT_eq_of_plain fuel T v' v hp, fun h => by
    subst h
    exact VT_refl fuel T v' (Ty.enumFree_of_plain _ fuel T hp) hv⟩

/-! ## Lists -/

theorem VTs.length_eq {ds : List (Nat × Ty)} {vs' vs : List H.Val} (h : VTs c' c em les ds vs' vs) :
    ds.length = vs.length ∧ vs'.length = vs.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

/-- Values that fit the declared types of types that hold no enum are related to themselves. -/
theorem VTs_refl : ∀ (ds : List (Nat × Ty)) (vs : List H.Val), ds.length = vs.length →
    (∀ d ∈ ds, Ty.enumFree c.structs sizeFuel d.2 = true) → (∀ z ∈ ds.zip vs, z.2.fitsIn c.structs z.1.2 = true) →
    VTs c' c em les ds vs vs
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | d :: ds, v :: vs, h, hd, hf =>
    .cons (VT_refl sizeFuel d.2 v (hd d (List.mem_cons_self ..)) (hf (d, v) (by simp)))
      (VTs_refl ds vs (by simpa using h) (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))
        (fun z hz => hf z (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hz)))

/-- Related values are scalars together. -/
theorem VT_isScalar {T : Ty} {v' v : H.Val} (h : VT c' c em les T v' v) : v'.isScalar = v.isScalar := by
  cases h with
  | int | ptr | unit | constRef => rfl
  | objRef _ hr => rcases hr with rfl | ⟨b, o, w, rfl, rfl, -⟩ <;> rfl
  | agg | enum => rfl

end Fe.Sonatina.Stage3.Place.ObjLower
