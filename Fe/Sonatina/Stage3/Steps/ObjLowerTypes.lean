import Fe.Sonatina.Stage3.Steps.ObjLowerSpec
import Fe.Sonatina.Stage3.Steps.ObjLowerFits

/-!
# Facts about the types of the object lowering (`s3/s4d`, `s3/enumtier`)

The value relation `VT` is in `ObjLowerVT.lean`, its facts in `ObjLowerVTFacts.lean` and `ObjLowerFits.lean`; here the
predicates of the checker (`hasRef`, `hasEnum`, `mentionsEnum`) against those facts.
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
  | _, .enum _, _ => rfl
  | _, .ptr U, h => by simpa [hasRef, mentionsRef] using h
  | 0, .array _ _, h => by simp [hasRef] at h
  | 0, .struct _, h => by simp [hasRef] at h
  | fuel + 1, .array e _, h => by
    simp only [hasRef] at h
    simpa [mentionsRef] using mentionsRef_of_hasRef structs fuel e h
  | fuel + 1, .struct _, _ => rfl

/-- A type that names no enum and no reference is not changed by the lowering. -/
theorem lowerTyE_of_mentions {structs : List (String × List Ty)} {em : EnumMap} :
    ∀ (fuel : Nat) (T : Ty), mentionsRef T = false → mentionsEnum structs fuel T = false → lowerTyE em T = T
  | _, .int _, _, _ => rfl
  | _, .unit, _, _ => rfl
  | _, .struct _, _, _ => rfl
  | _, .objRef _, h, _ => by simp [mentionsRef] at h
  | _, .constRef _, h, _ => by simp [mentionsRef] at h
  | _, .enum _, _, h => by simp [mentionsEnum] at h
  | 0, .ptr _, _, h | 0, .array _ _, _, h => by simp [mentionsEnum] at h
  | fuel + 1, .ptr U, h1, h2 => by
    simp only [mentionsRef] at h1
    simp only [mentionsEnum] at h2
    simp [lowerTyE, lowerTyE_of_mentions fuel U h1 h2]
  | fuel + 1, .array e n, h1, h2 => by
    simp only [mentionsRef] at h1
    simp only [mentionsEnum] at h2
    simp [lowerTyE, lowerTyE_of_mentions fuel e h1 h2]

theorem fitsIn_ptr_objRef (structs : List (String × List Ty)) (U V : Ty) (v : H.Val) :
    v.fitsIn structs (.ptr U) = v.fitsIn structs (.objRef V) := by
  cases v <;> simp [Val.fitsIn, Ty.fieldTys]

theorem fitsIn_ptr (structs : List (String × List Ty)) (U V : Ty) (v : H.Val) :
    v.fitsIn structs (.ptr U) = v.fitsIn structs (.ptr V) := by
  cases v <;> simp [Val.fitsIn, Ty.fieldTys]

/-- A type with no enum by value holds none in `Ty.enumFree`'s sense. -/
theorem Ty.enumFree_of_hasEnum (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), hasEnum structs fuel T = false → Ty.enumFree structs fuel T = true
  | _, .int _, _ | _, .ptr _, _ | _, .objRef _, _ | _, .unit, _ | _, .constRef _, _ => by simp [Ty.enumFree]
  | _, .enum _, h => by simp [hasEnum] at h
  | 0, .array _ _, h | 0, .struct _, h => by simp [hasEnum] at h
  | fuel + 1, .array e _, h => by
    simp only [hasEnum, Ty.enumFree] at h ⊢
    exact Ty.enumFree_of_hasEnum structs fuel e h
  | fuel + 1, .struct n, h => by
    simp only [hasEnum, Ty.enumFree] at h ⊢
    cases hs : structs.lookup n with
    | none => simp
    | some fs =>
      rw [hs] at h
      simp only [Option.getD_some, List.all_eq_true]
      intro x hx
      exact Ty.enumFree_of_hasEnum structs fuel x (by simpa using List.any_eq_false.mp h x hx)

/-- A type that holds no reference and no enum by value is `Ty.plain`. -/
theorem Ty.plain_of_hasRef (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), hasRef structs fuel T = false → hasEnum structs fuel T = false →
      Ty.plain structs fuel T = true
  | _, .int _, _, _ | _, .ptr _, _, _ | _, .unit, _, _ => by simp [Ty.plain]
  | _, .objRef _, h, _ | _, .constRef _, h, _ => by simp [hasRef] at h
  | _, .enum _, _, h => by simp [hasEnum] at h
  | 0, .array _ _, h, _ | 0, .struct _, h, _ => by simp [hasRef] at h
  | fuel + 1, .array e _, h1, h2 => by
    simp only [hasRef, hasEnum, Ty.plain] at h1 h2 ⊢
    exact Ty.plain_of_hasRef structs fuel e h1 h2
  | fuel + 1, .struct n, h1, h2 => by
    simp only [hasRef, hasEnum, Ty.plain] at h1 h2 ⊢
    cases hs : structs.lookup n with
    | none => simp
    | some fs =>
      rw [hs] at h1 h2
      simp only [Option.getD_some, List.all_eq_true]
      intro x hx
      exact Ty.plain_of_hasRef structs fuel x (by simpa using List.any_eq_false.mp h1 x hx)
        (by simpa using List.any_eq_false.mp h2 x hx)

end Fe.Sonatina.Stage3.Place.ObjLower
