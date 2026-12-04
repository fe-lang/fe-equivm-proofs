import Fe.Sonatina.Stage3.Steps.ObjLowerSpec
import Fe.Sonatina.Stage3.Steps.ObjLowerVTFacts

/-!
# Facts about the types of the object lowering (`s3/s4d`)

The value relation `VT` is in `ObjLowerVT.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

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

end Fe.Sonatina.Stage3.Place.ObjLower
