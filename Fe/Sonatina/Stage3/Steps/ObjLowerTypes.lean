import Fe.Sonatina.Stage3.Steps.ObjLowerSpec

/-!
# The value relation of the object lowering (`s3/s4d`)

An `objref<T>` that H's lazy `obj.index` has made out of bounds is an integer in the input and the
pointer `gep` gives in the output.  `RefRel` allows that at an `objref` type, and `VT T` is the relation
at the type `T` a value is declared at: equality at every other type.  The checker (`Cx`) makes every
instruction that could tell the two apart refuse a value declared at a type that holds a reference.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The output's `v'` is the input's `v` at an `objref` type: equal, or a pointer where the input has the
    word of an out-of-bounds index. -/
def RefRel (v' v : H.Val) : Prop :=
  v' = v ∨ ∃ b o w, v' = .ptr b o ∧ v = .int 256 w ∧ w < 2 ^ 256

/-- The output's value `v'` is the input's `v`, as values declared at type `T`. -/
def VT : Ty → H.Val → H.Val → Prop
  | .objRef _, v', v => RefRel v' v
  | _, v', v => v' = v

theorem VT_refl {T : Ty} (v : H.Val) : VT T v v := by
  cases T with
  | objRef _ => exact Or.inl rfl
  | _ => rfl

theorem VT_eq {T : Ty} (h : ∀ U, T ≠ .objRef U) {v' v : H.Val} : VT T v' v ↔ v' = v := by
  cases T with
  | objRef U => exact absurd rfl (h U)
  | _ => exact Iff.rfl

theorem VT_eq_of_refTy {structs : List (String × List Ty)} {T : Ty} (h : hasRef structs sizeFuel T = false)
    {v' v : H.Val} : VT T v' v ↔ v' = v := by
  refine VT_eq (fun U hU => ?_)
  subst hU
  simp [hasRef] at h

/-- Lists of values related, each at the type its place is declared at. -/
inductive VTs : List (Nat × Ty) → List H.Val → List H.Val → Prop
  | nil : VTs [] [] []
  | cons {d : Nat × Ty} {ds : List (Nat × Ty)} {v' v : H.Val} {vs' vs : List H.Val} :
      VT d.2 v' v → VTs ds vs' vs → VTs (d :: ds) (v' :: vs') (v :: vs)

/-! ## Types -/

theorem mentionsRef_of_hasRef (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), hasRef structs fuel T = false → mentionsRef T = false
  | _, .int _, _ => rfl
  | _, .unit, _ => rfl
  | _, .objRef _, h => by simp [hasRef] at h
  | _, .constRef _, h => by simp [hasRef] at h
  | _, .enum _, h => by simp [hasRef] at h
  | _, .ptr U, h => by simpa [hasRef, mentionsRef] using h
  | 0, .array _ _, h => by simp [hasRef] at h
  | 0, .struct _, h => by simp [hasRef] at h
  | fuel + 1, .array e _, h => by
    simp only [hasRef] at h
    simpa [mentionsRef] using mentionsRef_of_hasRef structs fuel e h
  | fuel + 1, .struct _, _ => rfl

theorem lowerTy_of_mentionsRef {T : Ty} (h : mentionsRef T = false) : lowerTy T = T := by
  induction T with
  | int _ => rfl
  | unit => rfl
  | objRef _ => simp [mentionsRef] at h
  | constRef _ => simp [mentionsRef] at h
  | enum _ => simp [mentionsRef] at h
  | ptr U ih => simp only [mentionsRef] at h; simp [lowerTy, ih h]
  | array e n ih => simp only [mentionsRef] at h; simp [lowerTy, ih h]
  | struct _ => rfl

theorem lowerTy_of_hasRef {structs : List (String × List Ty)} {T : Ty}
    (h : hasRef structs sizeFuel T = false) : lowerTy T = T :=
  lowerTy_of_mentionsRef (mentionsRef_of_hasRef structs _ T h)

theorem fitsIn_ptr_objRef (structs : List (String × List Ty)) (U V : Ty) (v : H.Val) :
    v.fitsIn structs (.ptr U) = v.fitsIn structs (.objRef V) := by
  cases v <;> simp [Val.fitsIn, Ty.fieldTys]

theorem fitsIn_ptr (structs : List (String × List Ty)) (U V : Ty) (v : H.Val) :
    v.fitsIn structs (.ptr U) = v.fitsIn structs (.ptr V) := by
  cases v <;> simp [Val.fitsIn, Ty.fieldTys]

theorem fitsIn_lowerTy {structs : List (String × List Ty)} {T : Ty} (hT : tierTy structs T = true)
    (v : H.Val) : v.fitsIn structs (lowerTy T) = v.fitsIn structs T := by
  cases T with
  | objRef U => exact fitsIn_ptr_objRef structs _ _ v
  | ptr U => exact fitsIn_ptr structs _ _ v
  | _ =>
    simp only [tierTy, Bool.not_eq_true'] at hT
    rw [lowerTy_of_hasRef hT]

theorem fitsIn_of_VT {structs : List (String × List Ty)} {T : Ty} {v' v : H.Val} (hv : VT T v' v)
    (hT : tierTy structs T = true) (h : v'.fitsIn structs (lowerTy T) = true) :
    v.fitsIn structs T = true := by
  rw [fitsIn_lowerTy hT] at h
  cases T with
  | objRef U =>
    rcases hv with rfl | ⟨b, o, w, rfl, rfl, hw⟩
    · exact h
    · simpa [Val.fitsIn] using hw
  | _ => rw [(VT_eq (by intro U hU; cases hU)).mp hv] at h; exact h

end Fe.Sonatina.Stage3.Place.ObjLower
