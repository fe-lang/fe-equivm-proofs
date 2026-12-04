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


/-! ## What the words of an initializer say of its value -/

theorem mapM_isSome_of {α β γ : Type} (p : α → Option β) (q : α → Option γ) :
    ∀ (l : List α), (∀ a ∈ l, (q a).isSome = true → (p a).isSome = true) → (l.mapM q).isSome = true →
      (l.mapM p).isSome = true
  | [], _, _ => by simp
  | a :: l, h, hq => by
    simp only [List.mapM_cons] at hq ⊢
    cases hqa : q a with
    | none => simp [hqa] at hq
    | some y =>
      cases hql : l.mapM q with
      | none => simp [hqa, hql] at hq
      | some ys =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self ..) (by simp [hqa]))
        obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
          (mapM_isSome_of p q l (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simp [hql]))
        simp [hx, hxs]

/-- An initializer that has words converts to a value (the two read the same shapes). -/
theorem ginitToVal_of_encode (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (bs : List UInt8),
      encodeConstWords structs f ty init = some bs → (ginitToVal structs f ty init).isSome = true := by
  intro f
  induction f with
  | zero =>
    intro ty init bs h
    cases ty with
    | int bits =>
      cases init with
      | int n => simp only [encodeConstWords] at h; simp only [ginitToVal]; split at h <;> simp_all
      | array _ => simp [encodeConstWords] at h
      | struct _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h
  | succ f ih =>
    intro ty init bs h
    cases ty with
    | int bits =>
      cases init with
      | int n => simp only [encodeConstWords] at h; simp only [ginitToVal]; split at h <;> simp_all
      | array _ => simp [encodeConstWords] at h
      | struct _ => simp [encodeConstWords] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [encodeConstWords] at h
        split at h
        · next hl =>
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨bss, hq, -⟩ := h
          have := mapM_isSome_of (ginitToVal structs f e) (encodeConstWords structs f e) items
            (fun a _ ha => by
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha
              exact ih e a b hb) (by simp [hq])
          simp only [ginitToVal, hl, if_true, Functor.map]
          obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp this
          simp [hvs]
        · cases h
      | int _ => simp [encodeConstWords] at h
      | struct _ => simp [encodeConstWords] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [encodeConstWords] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then _ else none) = some bs at h
          split at h
          · next hl =>
            simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨bss, hq, -⟩ := h
            have := mapM_isSome_of (fun p : Ty × GInit => ginitToVal structs f p.1 p.2)
              (fun p : Ty × GInit => encodeConstWords structs f p.1 p.2) (tys.zip fields)
              (fun a _ ha => by
                obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha
                exact ih a.1 a.2 b hb) (by simp [hq])
            obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp this
            simp only [ginitToVal, hs]
            simp [beq_iff_eq.mp hl, hvs, Functor.map]
          · cases h
      | int _ => simp [encodeConstWords] at h
      | array _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h

/-- What a static leaf is: the initializer of a global of the input at the origin's path, of the origin's type, which converts. -/
theorem staticLeaf_spec {fx : Fx} {ty : Ty} {o : COrigin} {linit : GInit} (h : staticLeaf fx ty o = some linit) :
    ∃ g gl, o.root = .global g ∧ o.dyn = [] ∧ fx.cx.globals.find? (·.name == g) = some gl ∧
      evalConstPath fx.cx.structs gl.ty gl.init o.path = .ok ty linit ∧
      (ginitToVal fx.cx.structs sizeFuel ty linit).isSome = true := by
  unfold staticLeaf at h
  cases hr : o.root with
  | param q => simp [hr] at h
  | global g =>
    simp only [hr] at h
    by_cases hd : o.dyn.isEmpty = true
    · rw [if_pos hd] at h
      cases hg : fx.cx.globals.find? (·.name == g) with
      | none => simp [hg] at h
      | some gl =>
        simp only [hg] at h
        cases hp : evalConstPath fx.cx.structs gl.ty gl.init o.path with
        | oob => simp [hp] at h
        | invalid => simp [hp] at h
        | ok lty li =>
          simp only [hp] at h
          split at h
          · next hc =>
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hc2⟩ := hc
            exact ⟨g, gl, rfl, List.isEmpty_iff.mp hd, hg, hp, hc2⟩
          · cases h
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hd)] at h
      cases h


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
