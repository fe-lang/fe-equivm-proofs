import Fe.Sonatina.Stage3.Steps.ConstDataSpec

/-!
# Constant-data types (`s3/constdata`, stage 3)

`Ty.constData` is what `const.ref` and `const.load` need of a type.  Its fuel does not matter below `sizeFuel`: a field or an
element of constant data is constant data (`constData_field`, `constData_elem`, `ProjSpec.constData`), and constant data is a type of
H values (`constData_hType`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

theorem constData_le (structs : List (String × List Ty)) :
    ∀ (f g : Nat) (t : Ty), f ≤ g → Ty.constData structs f t = true → Ty.constData structs g t = true
  | 0, g, t, _, h => by cases t <;> simp_all [Ty.constData]
  | f + 1, g, t, hfg, h => by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    cases t with
    | int n => simpa [Ty.constData] using h
    | struct name =>
      cases hl : structs.lookup name with
      | none => simp [Ty.constData, hl] at h
      | some tys =>
        simp only [Ty.constData, hl, List.all_eq_true] at h ⊢
        exact fun t ht => constData_le structs f g' t (by omega) (h t ht)
    | array el len =>
      simp only [Ty.constData] at h ⊢
      exact constData_le structs f g' el (by omega) h
    | _ => simp [Ty.constData] at h

theorem constData_hType (structs : List (String × List Ty)) :
    ∀ (f : Nat) (t : Ty), Ty.constData structs f t = true → Ty.hType structs f t = true
  | 0, t, h => by cases t <;> simp_all [Ty.constData, Ty.hType]
  | f + 1, t, h => by
    cases t with
    | int n => simpa [Ty.constData, Ty.hType] using h
    | struct name =>
      cases hl : structs.lookup name with
      | none => simp [Ty.constData, hl] at h
      | some tys =>
        simp only [Ty.constData, Ty.hType, hl, List.all_eq_true] at h ⊢
        exact fun t ht => constData_hType structs f t (h t ht)
    | array el len =>
      simp only [Ty.constData, Ty.hType] at h ⊢
      exact constData_hType structs f el h
    | _ => simp [Ty.constData] at h

/-- A field of a constant-data struct is constant data. -/
theorem constData_field {structs : List (String × List Ty)} {name : String} {k : Nat} {fty : Ty} {w : Nat}
    (hf : fieldOff structs name k = some (fty, w)) (h : Ty.constData structs sizeFuel (.struct name) = true) :
    Ty.constData structs sizeFuel fty = true := by
  obtain ⟨tys, hl, hk⟩ : ∃ tys, structs.lookup name = some tys ∧ tys[k]? = some fty := by
    simp [fieldOff, Option.bind_eq_some_iff] at hf
    obtain ⟨tys, hl, hk, -⟩ := hf
    exact ⟨tys, hl, hk⟩
  have h' : Ty.constData structs (63 + 1) (.struct name) = true := h
  simp only [Ty.constData, hl, List.all_eq_true] at h'
  exact constData_le structs 63 sizeFuel fty (by decide) (h' fty (List.mem_of_getElem? hk))

/-- The element of a constant-data array is constant data. -/
theorem constData_elem {structs : List (String × List Ty)} {e : Ty} {len : Nat}
    (h : Ty.constData structs sizeFuel (.array e len) = true) : Ty.constData structs sizeFuel e = true := by
  have h' : Ty.constData structs (63 + 1) (.array e len) = true := h
  simp only [Ty.constData] at h'
  exact constData_le structs 63 sizeFuel e (by decide) h'

/-- The type a path of struct fields reaches is constant data when the type it starts from is. -/
theorem ProjSpec.constData {structs : List (String × List Ty)} :
    ∀ {ty : Ty} {off : Nat} {path : List Nat} {idxs : List Operand} {ty' : Ty} {off' : Nat} {path' : List Nat},
      ProjSpec structs ty off path idxs ty' off' path' →
      Ty.constData structs sizeFuel ty = true → Ty.constData structs sizeFuel ty' = true
  | _, _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, _, _, .cons _ hf hrest, h => ProjSpec.constData hrest (constData_field hf h)

end Fe.Sonatina.Stage3.Place.ConstData
