import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Steps.SchemasPair

/-!
# The cells and loads of values that hold an enum

`Cfg/AggFacts.lean` has, for the types of H's raw values (`Ty.hType`), that a value of the type has as many
cells as the type has bytes (`Val.fitsIn_cells_length`) and that a typed load from a block that holds them
gives the value back (`State.loadTy_of_cells`).  The same for the types of H's values (`Ty.vType`), which may
hold an enum: the cells of a value are `Val.cellsOf`, as many as the type has bytes (`Val.cellsOf_length`),
and `State.loadV` from a block that holds them gives the value back (`State.loadV_of_cellsOf`), whatever the
cells of the inactive payload are (they are poison after a store, and `loadV` asks only the tag and the
active variant's cells).  At a type of raw values the two agree (`Val.cellsOf_hType`, `State.loadV_hType`).

- `enumEntry_spec`: what an enum's entry of the struct table says.
- `Ty.vType_mono`, `sizeOf_mono`: more fuel keeps a type of H's values and its size.
- `Val.cellsOf_length`, `State.loadV_of_cellsOf`, `State.loadV_write`: the twins of `Val.fitsIn_cells_length`,
  `State.loadTy_of_cells`, `State.loadTy_write`; `State.loadV_fitsIn`, `State.loadV_size`: of
  `State.loadTy_fitsIn` and the size of a load.
- `Val.cells_written`: the cells of a value are written.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.Sonatina

/-! ## The entry of an enum -/

/-- The integer widths include the tag widths. -/
theorem tagBits_mem (n : Nat) : widths.contains (tagBits n) = true := by
  unfold tagBits widths
  split_ifs <;> decide

/-- What the entry of an enum says: the struct table lists the tag and the variants, each variant is
    `name#i` and has an entry. -/
theorem enumEntry_spec {structs : List (String × List Ty)} {name : String} {tb : Nat} {vs : List Ty}
    (h : enumEntry structs name = some (tb, vs)) :
    structs.lookup name = some (.int tb :: vs) ∧ vs ≠ [] ∧ tb = tagBits vs.length ∧
      vs = (List.range vs.length).map (fun i => Ty.struct (variantName name i)) ∧
      ∀ i < vs.length, (structs.lookup (variantName name i)).isSome = true := by
  unfold enumEntry at h
  split at h
  · rename_i tb' vs' hl
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.mem_range] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hc
      exact ⟨hl, by simpa using h1, h2, by simpa using h3, h4⟩
    · cases h
  · cases h

/-- The variant `i` of an enum is the struct `name#i`. -/
theorem enumEntry_getElem {structs : List (String × List Ty)} {name : String} {tb : Nat} {vs : List Ty}
    (h : enumEntry structs name = some (tb, vs)) {i : Nat} (hi : i < vs.length) :
    vs[i] = Ty.struct (variantName name i) := by
  rw [List.getElem_of_eq (enumEntry_spec h).2.2.2.1 hi]
  simp

/-! ## More fuel -/

theorem Ty.vType_mono (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (g : Nat), f ≤ g → Ty.vType structs f ty = true → Ty.vType structs g ty = true
  | 0, ty, g, _, h => by
    cases ty with
    | int n => simpa [Ty.vType] using h
    | ptr _ | objRef _ => simp [Ty.vType]
    | _ => simp [Ty.vType] at h
  | f + 1, ty, g, hfg, h => by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have ih := fun ty h => Ty.vType_mono structs f ty g (by omega) h
    cases ty with
    | int n => simpa [Ty.vType] using h
    | ptr _ | objRef _ => simp [Ty.vType]
    | unit | constRef _ => simp [Ty.vType] at h
    | struct name =>
      simp only [Ty.vType] at h ⊢
      cases hl : structs.lookup name with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, List.all_eq_true] at h ⊢
        exact fun t ht => ih t (h t ht)
    | array e n =>
      simp only [Ty.vType] at h ⊢
      exact ih e h
    | enum name =>
      simp only [Ty.vType] at h ⊢
      cases hl : enumEntry structs name with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨tb, vs⟩ := p
        simp only [hl, List.all_eq_true] at h ⊢
        exact fun t ht => ih t (h t ht)

theorem foldlM_sizeOf_mono (structs : List (String × List Ty)) (f g : Nat)
    (ih : ∀ (t : Ty) (n : Nat), sizeOf structs f t = some n → sizeOf structs g t = some n) :
    ∀ (tys : List Ty) (a m : Nat), tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs f t) a = some m →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs g t) a = some m
  | [], a, m, h => h
  | t :: tys, a, m, h => by
    simp only [List.foldlM_cons] at h ⊢
    cases hs : sizeOf structs f t with
    | none => simp [hs] at h
    | some s =>
      rw [hs] at h
      rw [ih t s hs]
      exact foldlM_sizeOf_mono structs f g ih tys (a + s) m h

theorem mapM_sizeOf_mono (structs : List (String × List Ty)) (f g : Nat)
    (ih : ∀ (t : Ty) (n : Nat), sizeOf structs f t = some n → sizeOf structs g t = some n) :
    ∀ (tys : List Ty) (r : List Nat), tys.mapM (sizeOf structs f) = some r →
      tys.mapM (sizeOf structs g) = some r
  | [], r, h => h
  | t :: tys, r, h => by
    simp only [List.mapM_cons] at h ⊢
    cases hs : sizeOf structs f t with
    | none => simp [hs] at h
    | some s =>
      rw [hs] at h
      rw [ih t s hs]
      cases hr : tys.mapM (sizeOf structs f) with
      | none => simp [hr] at h
      | some r' =>
        rw [hr] at h
        rw [mapM_sizeOf_mono structs f g ih tys r' hr]
        exact h

theorem sizeOf_mono (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (n g : Nat), f ≤ g → sizeOf structs f ty = some n → sizeOf structs g ty = some n
  | 0, ty, n, g, _, h => by
    cases ty with
    | int _ | ptr _ | objRef _ => simpa [sizeOf] using h
    | unit => simpa [sizeOf] using h
    | _ => simp [sizeOf] at h
  | f + 1, ty, n, g, hfg, h => by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have ih := fun ty n h => sizeOf_mono structs f ty n g (by omega) h
    cases ty with
    | int _ | ptr _ | objRef _ => simpa [sizeOf] using h
    | unit => simpa [sizeOf] using h
    | constRef _ => simp [sizeOf] at h
    | struct name =>
      simp only [sizeOf] at h ⊢
      cases hl : structs.lookup name with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, some_bind'] at h ⊢
        exact foldlM_sizeOf_mono structs f g ih tys 0 n h
    | array e len =>
      simp only [sizeOf] at h ⊢
      cases hs : sizeOf structs f e with
      | none => simp [hs] at h
      | some s =>
        rw [hs] at h
        rw [ih e s hs]
        exact h
    | enum name =>
      simp only [sizeOf] at h ⊢
      cases hl : enumEntry structs name with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨tb, vs⟩ := p
        simp only [hl, some_bind'] at h ⊢
        cases hm : vs.mapM (sizeOf structs f) with
        | none => simp [hm] at h
        | some sizes =>
          rw [hm] at h
          rw [mapM_sizeOf_mono structs f g ih vs sizes hm]
          exact h


/-! ## Facts about the shapes: types, sizes, values -/

/-- The results of a `mapM` that succeeds, by index. -/
theorem getElem_of_mapM_some {α β : Type} (g : α → Option β) :
    ∀ {l : List α} {r : List β}, l.mapM g = some r →
      ∃ h : r.length = l.length, ∀ i (hi : i < l.length), g l[i] = some (r[i]'(h ▸ hi))
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨hl, hi⟩ := getElem_of_mapM_some g hys
    refine ⟨by simp [hl], fun i hi' => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hi i (by simpa using hi')

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ≤ a ∨ x ∈ l) → x ≤ l.foldl max a
  | [], a, x, h => by simpa using h
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    refine le_foldl_max l (max a y) x ?_
    rcases h with h | h
    · exact Or.inl (le_trans h (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h

/-- A list of values that fit a list of types has as many values as types, each fitting its place. -/
theorem fitsEach_spec {structs : List (String × List Ty)} :
    ∀ {fs : List Val} {tys : List Ty}, Val.fitsEach structs fs tys = true →
      tys.length = fs.length ∧ ∀ p ∈ tys.zip fs, p.2.fitsIn structs p.1 = true
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp [Val.fitsEach] at h
  | _ :: _, [], h => by simp [Val.fitsEach] at h
  | v :: fs, t :: tys, h => by
    simp only [Val.fitsEach, Bool.and_eq_true] at h
    obtain ⟨hl, hz⟩ := fitsEach_spec h.2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact hz p hp

/-- An enum's size: the tag's word and the largest variant. -/
theorem sizeOf_enum_spec {structs : List (String × List Ty)} {fuel : Nat} {name : String} {n : Nat}
    (h : sizeOf structs (fuel + 1) (.enum name) = some n) :
    ∃ tb vs sizes, enumEntry structs name = some (tb, vs) ∧ vs.mapM (sizeOf structs fuel) = some sizes ∧
      n = 32 + sizes.foldl max 0 := by
  simp only [sizeOf] at h
  cases he : enumEntry structs name with
  | none => simp [he] at h
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only [he, some_bind'] at h
    cases hm : vs.mapM (sizeOf structs fuel) with
    | none => simp [hm] at h
    | some sizes =>
      simp only [hm, some_bind', Option.pure_def, Option.some.injEq] at h
      exact ⟨tb, vs, sizes, rfl, hm, h.symm⟩

/-- The variant `t` of an enum whose fields are `tys`, at `fuel`: its types are values at `fuel - 1`
    and its size is among the sizes of the variants. -/
theorem enum_variant {structs : List (String × List Ty)} {fuel : Nat} {name : String} {tb : Nat}
    {vs : List Ty} {sizes : List Nat} {t : Nat} {tys : List Ty}
    (he : enumEntry structs name = some (tb, vs)) (ht : t < vs.length)
    (hl : structs.lookup (variantName name t) = some tys)
    (hv : ∀ x ∈ vs, Ty.vType structs fuel x = true) (hm : vs.mapM (sizeOf structs fuel) = some sizes) :
    ∃ f s, fuel = f + 1 ∧ (∀ x ∈ tys, Ty.vType structs f x = true) ∧
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs f t) 0 = some s ∧ s ≤ sizes.foldl max 0 := by
  have hvt := hv vs[t] (List.getElem_mem ht)
  rw [enumEntry_getElem he ht] at hvt
  obtain ⟨hlen, hget⟩ := getElem_of_mapM_some _ hm
  have hs := hget t ht
  rw [enumEntry_getElem he ht] at hs
  cases fuel with
  | zero => simp [Ty.vType] at hvt
  | succ f =>
    simp only [Ty.vType, hl, List.all_eq_true] at hvt
    simp only [sizeOf, hl, some_bind'] at hs
    refine ⟨f, _, rfl, hvt, hs, le_foldl_max _ _ _ (Or.inr (List.getElem_mem _))⟩

/-- A value that fits an enum: its tag, a variant and the fields of the variant. -/
theorem Val.fitsIn_enum_inv {structs : List (String × List Ty)} {name : String} {v : Val}
    (hf : v.fitsIn structs (.enum name) = true) :
    ∃ tb vs t fs tys, enumEntry structs name = some (tb, vs) ∧ t < vs.length ∧ t < 2 ^ tb ∧
      v = .agg [.int tb t, .agg fs] ∧ structs.lookup (variantName name t) = some tys ∧
      Val.fitsEach structs fs tys = true := by
  cases v with
  | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
  | agg fs =>
    simp only [Val.fitsIn] at hf
    cases fs with
    | nil => simp [enumShape] at hf
    | cons x rest =>
      cases x with
      | ptr _ _ | agg _ | cref _ _ _ => simp [enumShape] at hf
      | int b0 t =>
        simp only [enumShape] at hf
        cases he : enumEntry structs name with
        | none => simp [he] at hf
        | some p =>
          obtain ⟨tb, vs⟩ := p
          simp only [he] at hf
          by_cases ht : t < vs.length
          · simp only [ht, ite_true] at hf
            have hvt : vs[t]! = Ty.struct (variantName name t) := by
              rw [getElem!_pos vs t ht]; exact enumEntry_getElem he ht
            rw [hvt] at hf
            cases rest with
            | nil => simp [Val.fitsEach] at hf
            | cons w rest' =>
              cases rest' with
              | cons _ _ => simp [Val.fitsEach] at hf
              | nil =>
                cases w with
                | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsEach, Val.fitsIn] at hf
                | agg fs' =>
                  have h2 := (enumEntry_spec he).2.2.2.2 t ht
                  cases hl : structs.lookup (variantName name t) with
                  | none => simp [hl] at h2
                  | some tys =>
                    simp only [Val.fitsEach, Val.fitsIn, Ty.fieldTys, hl, Bool.and_eq_true, Bool.and_true,
                      beq_iff_eq, decide_eq_true_eq] at hf
                    exact ⟨tb, vs, t, fs', tys, rfl, ht, hf.1.2, by rw [hf.1.1], hl, hf.2⟩
          · simp [ht] at hf

/-- A value of the shape of an enum's variant fits the enum. -/
theorem Val.fitsIn_enum_of {structs : List (String × List Ty)} {name : String} {tb : Nat} {vs : List Ty}
    {t : Nat} {fs : List Val} {tys : List Ty} (he : enumEntry structs name = some (tb, vs))
    (ht : t < vs.length) (htb : t < 2 ^ tb) (hl : structs.lookup (variantName name t) = some tys)
    (hf : Val.fitsEach structs fs tys = true) :
    (Val.agg [.int tb t, .agg fs]).fitsIn structs (.enum name) = true := by
  have hvt : vs[t]! = Ty.struct (variantName name t) := by
    rw [getElem!_pos vs t ht]; exact enumEntry_getElem he ht
  simp only [Val.fitsIn, enumShape, he, ht, ite_true, hvt, Val.fitsEach, Ty.fieldTys, hl, hf, Bool.and_true,
    beq_self_eq_true, decide_eq_true_eq, Bool.true_and, htb]

/-- A type of values that is an enum: its entry, and its variants are values. -/
theorem Ty.vType_enum_inv {structs : List (String × List Ty)} {fuel : Nat} {name : String}
    (h : Ty.vType structs (fuel + 1) (.enum name) = true) :
    ∃ tb vs, enumEntry structs name = some (tb, vs) ∧ ∀ x ∈ vs, Ty.vType structs fuel x = true := by
  simp only [Ty.vType] at h
  cases he : enumEntry structs name with
  | none => simp [he] at h
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only [he, List.all_eq_true] at h
    exact ⟨tb, vs, rfl, h⟩

/-! ## The cells of a value -/

/-- The cells of the fields of a list, as `cellsFold` collects them, are those the fields give, one
    after the other. -/
theorem foldlM_cellsFold_flatten (f : Ty → Val → Option (List MByte)) :
    ∀ (l : List (Ty × Val)) (acc cs : List MByte),
      l.foldlM (fun (acc : List MByte) (p : Ty × Val) => do
        let c ← f p.1 p.2
        return acc ++ c) acc = some cs →
      ∃ css, l.mapM (fun p => f p.1 p.2) = some css ∧ cs = acc ++ css.flatten
  | [], acc, cs, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, by simp⟩
  | p :: l, acc, cs, h => by
    simp only [List.foldlM_cons] at h
    cases hp : f p.1 p.2 with
    | none => simp [hp] at h
    | some c =>
      simp only [hp, some_bind', Option.pure_def] at h
      obtain ⟨css, hcss, rfl⟩ := foldlM_cellsFold_flatten f l (acc ++ c) cs h
      refine ⟨c :: css, ?_, by simp⟩
      simp [List.mapM_cons, hp, hcss]

theorem cellsFold_flatten {f : Ty → Val → Option (List MByte)} {tys : List Ty} {fs : List Val}
    {cs : List MByte} (h : cellsFold f tys fs = some cs) :
    tys.length = fs.length ∧ ∃ css, (tys.zip fs).mapM (fun p => f p.1 p.2) = some css ∧ cs = css.flatten := by
  unfold cellsFold at h
  split at h
  · rename_i hl
    obtain ⟨css, hc, e⟩ := foldlM_cellsFold_flatten f _ [] cs h
    exact ⟨hl, css, hc, by simpa using e⟩
  · cases h

/-- The cells of values, fold: if each field's cells are as many as its size says, so are all. -/
theorem foldlM_cellsFold_cells (f : Ty → Val → Option (List MByte)) :
    ∀ (l : List (Ty × Val)) (acc : List MByte), (∀ p ∈ l, f p.1 p.2 = some p.2.cells) →
      l.foldlM (fun (acc : List MByte) (p : Ty × Val) => do
        let c ← f p.1 p.2
        return acc ++ c) acc = some (acc ++ Val.cellsAll (l.map (·.2)))
  | [], acc, _ => by simp [Val.cellsAll]
  | p :: l, acc, h => by
    have ih := foldlM_cellsFold_cells f l (acc ++ p.2.cells) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [Option.pure_def] at ih
    simp only [List.foldlM_cons, h p (List.mem_cons_self ..), some_bind', Option.pure_def, List.map_cons,
      Val.cellsAll, ih, List.append_assoc]

theorem cellsFold_cells (f : Ty → Val → Option (List MByte)) {tys : List Ty} {fs : List Val}
    (hl : tys.length = fs.length) (h : ∀ p ∈ tys.zip fs, f p.1 p.2 = some p.2.cells) :
    cellsFold f tys fs = some (Val.cellsAll fs) := by
  unfold cellsFold
  simp only [hl, ↓reduceIte]
  rw [foldlM_cellsFold_cells f _ [] h]
  simp [List.map_snd_zip (by omega : fs.length ≤ tys.length)]

/-- The cells of the tag's word and the fields, and the rest of the enum's size poison: how the cells of a
    value of an enum are made. -/
theorem Val.cellsOf_enum {structs : List (String × List Ty)} {name : String} {fuel : Nat} {t : Nat}
    {b0 : Nat} {fs : List Val} {tb : Nat} {vs : List Ty} {tys : List Ty} {cf : List MByte} {n : Nat}
    (he : enumEntry structs name = some (tb, vs)) (ht : t < vs.length)
    (hl : structs.lookup (variantName name t) = some tys)
    (hcf : cellsFold (Val.cellsOf structs fuel) tys fs = some cf)
    (hs : sizeOf structs (fuel + 1) (.enum name) = some n) :
    Val.cellsOf structs (fuel + 1) (.enum name) (.agg [.int b0 t, .agg fs]) =
      some ((Val.int b0 t).cells ++ cf ++ enumPad (n - 32 - cf.length)) := by
  simp [Val.cellsOf, Val.enumParts, he, ht, hl, hcf, hs]

/-- What the cells of a value of an enum are made of. -/
theorem Val.cellsOf_enum_inv {structs : List (String × List Ty)} {name : String} {fuel : Nat} {t : Nat}
    {b0 : Nat} {fs : List Val} {cs : List MByte}
    (h : Val.cellsOf structs (fuel + 1) (.enum name) (.agg [.int b0 t, .agg fs]) = some cs) :
    ∃ tb vs tys cf n, enumEntry structs name = some (tb, vs) ∧ t < vs.length ∧
      structs.lookup (variantName name t) = some tys ∧
      cellsFold (Val.cellsOf structs fuel) tys fs = some cf ∧
      sizeOf structs (fuel + 1) (.enum name) = some n ∧
      cs = (Val.int b0 t).cells ++ cf ++ enumPad (n - 32 - cf.length) := by
  simp only [Val.cellsOf, Val.enumParts] at h
  cases he : enumEntry structs name with
  | none => simp [he] at h
  | some p =>
    obtain ⟨tb, vs⟩ := p
    simp only [he, some_bind'] at h
    by_cases ht : t < vs.length
    · simp only [ht, ite_true] at h
      cases hl : structs.lookup (variantName name t) with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, some_bind'] at h
        cases hcf : cellsFold (Val.cellsOf structs fuel) tys fs with
        | none => simp [hcf] at h
        | some cf =>
          simp only [hcf, some_bind'] at h
          cases hs : sizeOf structs (fuel + 1) (.enum name) with
          | none => simp [hs] at h
          | some n =>
            simp only [hs, some_bind', Option.pure_def, Option.some.injEq] at h
            exact ⟨tb, vs, tys, cf, n, rfl, ht, rfl, hcf, rfl, h.symm⟩
    · simp [ht] at h

/-- At a type of raw values, the cells of a value that fits it are its `Val.cells`. -/
theorem Val.cellsOf_hType (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val), Ty.hType structs fuel ty = true → v.fitsIn structs ty = true →
      Val.cellsOf structs fuel ty v = some v.cells
  | fuel, .int _, v, _, _ => by cases fuel <;> rfl
  | fuel, .ptr _, v, _, _ => by cases fuel <;> rfl
  | fuel, .objRef _, v, _, _ => by cases fuel <;> rfl
  | 0, .struct _, _, h, _ | 0, .array _ _, _, h, _ | 0, .unit, _, h, _ | 0, .constRef _, _, h, _
  | 0, .enum _, _, h, _ => by simp [Ty.hType] at h
  | _ + 1, .unit, _, h, _ | _ + 1, .constRef _, _, h, _ | _ + 1, .enum _, _, h, _ => by simp [Ty.hType] at h
  | fuel + 1, .struct name, v, hh, hf => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.hType] at hh
      cases hl : structs.lookup name with
      | none => simp [hl] at hh
      | some tys =>
        simp only [hl, List.all_eq_true] at hh
        have hf' : Val.fitsEach structs fs tys = true := by
          rw [Val.fitsIn_agg_of_fieldTys (tys := tys) (by simpa [Ty.fieldTys] using hl)] at hf; exact hf
        obtain ⟨hlen, hz⟩ := fitsEach_spec hf'
        have := cellsFold_cells (Val.cellsOf structs fuel) hlen (fun p hp => by
          exact Val.cellsOf_hType structs fuel p.1 p.2 (hh p.1 (List.of_mem_zip hp).1) (hz p hp))
        simp only [Val.cellsOf, Ty.fieldTys, hl]
        simpa [Val.cells] using this
  | fuel + 1, .array elem len, v, hh, hf => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.hType] at hh
      have hf' : Val.fitsEach structs fs (List.replicate len elem) = true := by
        rw [Val.fitsIn_agg_of_fieldTys (tys := List.replicate len elem) rfl] at hf; exact hf
      obtain ⟨hlen, hz⟩ := fitsEach_spec hf'
      have := cellsFold_cells (Val.cellsOf structs fuel) hlen (fun p hp => by
        have hp1 : p.1 = elem := List.eq_of_mem_replicate (List.of_mem_zip hp).1
        exact Val.cellsOf_hType structs fuel p.1 p.2 (by rw [hp1]; exact hh) (hz p hp))
      simp only [Val.cellsOf, Ty.fieldTys]
      simpa [Val.cells] using this

/-- The lengths of the cells of fields that fit their types add up to the sum of the types' sizes. -/
theorem foldlM_cellsFold_length (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (ty : Ty) (v : Val) (n : Nat), Ty.vType structs fuel ty = true → sizeOf structs fuel ty = some n →
      v.fitsIn structs ty = true → ∃ cs, Val.cellsOf structs fuel ty v = some cs ∧ cs.length = n) :
    ∀ (l : List (Ty × Val)) (acc : List MByte) (a m : Nat),
      (l.map (·.1)).all (Ty.vType structs fuel) = true →
      (l.map (·.1)).foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      (∀ p ∈ l, p.2.fitsIn structs p.1 = true) →
      ∃ cs, l.foldlM (fun (acc : List MByte) (p : Ty × Val) => do
          let c ← Val.cellsOf structs fuel p.1 p.2
          return acc ++ c) acc = some cs ∧ cs.length + a = m + acc.length
  | [], acc, a, m, _, hs, _ => by
    simp only [List.map_nil, List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs
    exact ⟨acc, by simp, by omega⟩
  | p :: l, acc, a, m, hh, hs, hf => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hh
    simp only [List.map_cons, List.foldlM_cons] at hs
    cases hso : sizeOf structs fuel p.1 with
    | none => simp [hso] at hs
    | some s =>
      simp only [hso] at hs
      obtain ⟨cs, hcs, hlen⟩ := ih p.1 p.2 s hh.1 hso (hf p (List.mem_cons_self ..))
      obtain ⟨cs', h', hl'⟩ := foldlM_cellsFold_length structs fuel ih l (acc ++ cs) (a + s) m hh.2 hs
        (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      refine ⟨cs', ?_, by simp at hl'; omega⟩
      simp only [List.foldlM_cons, hcs, some_bind', Option.pure_def]
      exact h'

/-- A scalar value has the cells of the 32 bytes of its word. -/
theorem Val.cellsOf_scalar (structs : List (String × List Ty)) {fuel : Nat} {ty : Ty} {v : Val} {n : Nat}
    (hty : (∃ k, ty = .int k) ∨ (∃ t, ty = .ptr t) ∨ ∃ t, ty = .objRef t)
    (hs : sizeOf structs fuel ty = some n)
    (hf : v.fitsIn structs ty = true) : ∃ cs, Val.cellsOf structs fuel ty v = some cs ∧ cs.length = n := by
  have hn : n = 32 := by rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [sizeOf] at hs <;> omega
  have hsc : v.isScalar = true := by
    rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> cases v <;> simp_all [Val.fitsIn, Val.isScalar, Ty.fieldTys]
  refine ⟨v.cells, ?_, by rw [hn]; exact cells_length v hsc⟩
  rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> cases fuel <;> rfl

/-- A value that fits a type of H's values has as many cells as the type has bytes: its `Val.cellsOf`. -/
theorem Val.cellsOf_length (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n : Nat), Ty.vType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      ∃ cs, Val.cellsOf structs fuel ty v = some cs ∧ cs.length = n
  | fuel, .int k, v, n, hv, hs, hf => Val.cellsOf_scalar structs (Or.inl ⟨k, rfl⟩) hs hf
  | fuel, .ptr t, v, n, hv, hs, hf => Val.cellsOf_scalar structs (Or.inr (Or.inl ⟨t, rfl⟩)) hs hf
  | fuel, .objRef t, v, n, hv, hs, hf => Val.cellsOf_scalar structs (Or.inr (Or.inr ⟨t, rfl⟩)) hs hf
  | 0, .struct _, _, _, hv, _, _ | 0, .array _ _, _, _, hv, _, _ | 0, .unit, _, _, hv, _, _
  | 0, .constRef _, _, _, hv, _, _ | 0, .enum _, _, _, hv, _, _ => by simp [Ty.vType] at hv
  | _ + 1, .unit, _, _, hv, _, _ | _ + 1, .constRef _, _, _, hv, _, _ => by simp [Ty.vType] at hv
  | fuel + 1, .struct name, v, n, hv, hs, hf => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.vType] at hv
      cases hl : structs.lookup name with
      | none => simp [hl] at hv
      | some tys =>
        simp only [hl, List.all_eq_true] at hv
        simp only [sizeOf, hl] at hs
        have hf' : Val.fitsEach structs fs tys = true := by
          rw [Val.fitsIn_agg_of_fieldTys (tys := tys) (by simpa [Ty.fieldTys] using hl)] at hf; exact hf
        obtain ⟨hlen, hz⟩ := fitsEach_spec hf'
        have hm1 : (tys.zip fs).map (·.1) = tys := List.map_fst_zip (by omega)
        obtain ⟨cs, hcs, hcl⟩ := foldlM_cellsFold_length structs fuel
          (fun ty v n h1 h2 h3 => Val.cellsOf_length structs fuel ty v n h1 h2 h3)
          (tys.zip fs) [] 0 n (by rw [hm1]; simpa using hv) (by rw [hm1]; exact hs) hz
        refine ⟨cs, ?_, by simpa using hcl⟩
        simpa [Val.cellsOf, Ty.fieldTys, hl, cellsFold, hlen] using hcs
  | fuel + 1, .array elem len, v, n, hv, hs, hf => by
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.vType] at hv
      simp only [sizeOf] at hs
      cases hso : sizeOf structs fuel elem with
      | none => simp [hso] at hs
      | some s =>
        simp only [hso, Option.map_some, Option.some.injEq] at hs
        have hf' : Val.fitsEach structs fs (List.replicate len elem) = true := by
          rw [Val.fitsIn_agg_of_fieldTys (tys := List.replicate len elem) rfl] at hf; exact hf
        obtain ⟨hlen, hz⟩ := fitsEach_spec hf'
        have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
        rw [Nat.zero_add] at hsz
        have hall : (List.replicate len elem).all (Ty.vType structs fuel) = true := by
          simp [List.all_replicate, hv]
        have hm1 : ((List.replicate len elem).zip fs).map (·.1) = List.replicate len elem :=
          List.map_fst_zip (by omega)
        obtain ⟨cs, hcs, hcl⟩ := foldlM_cellsFold_length structs fuel
          (fun ty v n h1 h2 h3 => Val.cellsOf_length structs fuel ty v n h1 h2 h3)
          ((List.replicate len elem).zip fs) [] 0 (len * s)
          (by rw [hm1]; exact hall) (by rw [hm1]; exact hsz) hz
        refine ⟨cs, ?_, by simpa [← hs] using hcl⟩
        simpa [Val.cellsOf, Ty.fieldTys, cellsFold, hlen] using hcs
  | fuel + 1, .enum name, v, n, hv, hs, hf => by
    have ih := fun ty v n h1 h2 h3 => Val.cellsOf_length structs fuel ty v n h1 h2 h3
    obtain ⟨tb, vs, t, fs, tys, he, ht, htb, rfl, hl, hfe⟩ := Val.fitsIn_enum_inv hf
    obtain ⟨tb', vs', he', hv'⟩ := Ty.vType_enum_inv hv
    have e1 := he.symm.trans he'
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨tb2, vs2, sizes, he2, hm, hn⟩ := sizeOf_enum_spec hs
    have e2 := he.symm.trans he2
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨f, s, rfl, hvf, hsf, hsm⟩ := enum_variant he ht hl hv' hm
    obtain ⟨hlen, hz⟩ := fitsEach_spec hfe
    have hm1 : (tys.zip fs).map (·.1) = tys := List.map_fst_zip (by omega)
    obtain ⟨cf, hcf, hcl⟩ := foldlM_cellsFold_length structs (f + 1) ih (tys.zip fs) [] 0 s
      (by
        rw [hm1]
        exact List.all_eq_true.mpr fun x hx => Ty.vType_mono structs f x (f + 1) (by omega) (hvf x hx))
      (by
        rw [hm1]
        exact foldlM_sizeOf_mono structs f (f + 1)
          (fun t n h => sizeOf_mono structs f t n (f + 1) (by omega) h) tys 0 s hsf)
      hz
    have hcf' : cellsFold (Val.cellsOf structs (f + 1)) tys fs = some cf := by
      simpa [cellsFold, hlen] using hcf
    refine ⟨_, Val.cellsOf_enum he ht hl hcf' hs, ?_⟩
    have h32 : (Val.int tb t).cells.length = 32 := cells_length _ rfl
    simp only [List.length_append, enumPad, List.length_replicate, h32]
    simp only [List.length_nil, Nat.add_zero] at hcl
    omega


mutual
/-- The cells of a value are written. -/
theorem Val.cells_written : ∀ v : Val, ∀ c ∈ v.cells, c.written = true
  | .int _ x, c, hc => by
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨b, -, rfl⟩ := hc
    rfl
  | .ptr b o, c, hc => by
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    rfl
  | .agg fs, c, hc => by
    simp only [Val.cells] at hc
    exact Val.cellsAll_written fs c hc
  | .cref .., c, hc => by simp [Val.cells] at hc

theorem Val.cellsAll_written : ∀ fs : List Val, ∀ c ∈ Val.cellsAll fs, c.written = true
  | [], c, hc => by simp [Val.cellsAll] at hc
  | v :: vs, c, hc => by
    simp only [Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_written v c hc
    · exact Val.cellsAll_written vs c hc
end

/-! ## The load of the cells of a value -/

/-- A leaf, loaded from the cells of a value that fits it. -/
theorem State.loadV_leaf {structs : List (String × List Ty)} {st : H.State} {b o fuel : Nat} {ty : Ty}
    {v : Val} (hty : (∃ k, ty = .int k) ∨ (∃ t, ty = .ptr t) ∨ ∃ t, ty = .objRef t)
    (hv : Ty.vType structs fuel ty = true) (hf : v.fitsIn structs ty = true)
    (hc : st.cellsAt b o 32 = v.cells) : st.loadV structs b fuel o ty = some (v, 32) := by
  have hsc : v.isScalar = true := by
    rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> cases v <;> simp_all [Val.fitsIn, Val.isScalar, Ty.fieldTys]
  have hfit : v.fits ty = true := by
    rw [← Val.fitsIn_eq_fits_of_scalar hsc (structs := structs)]; exact hf
  have hw : (st.cellsAt b o 32).all MByte.written = true := by
    rw [hc]; exact List.all_eq_true.mpr fun c hc => Val.cells_written v c hc
  have hl : st.load b o ty = some v := by
    rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact load_of_cells hc hfit (by simpa [Ty.value, Ty.vType] using hv)
    · exact load_of_cells hc hfit rfl
    · exact load_of_cells_leaf hc hfit (Or.inr ⟨t, rfl⟩)
  rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [State.loadV, hw, hl]

/-- The sizes of types, summed from `a`, are at least `a`. -/
theorem foldlM_sizeOf_le (structs : List (String × List Ty)) (fuel : Nat) :
    ∀ (tys : List Ty) (a m : Nat), tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      a ≤ m
  | [], a, m, h => by simp at h; omega
  | t :: tys, a, m, h => by
    simp only [List.foldlM_cons] at h
    cases hs : sizeOf structs fuel t with
    | none => simp [hs] at h
    | some s =>
      rw [hs] at h
      have := foldlM_sizeOf_le structs fuel tys (a + s) m h
      omega

/-- The cells of fields that fit their types, as `Val.cellsOf` gives them, are as many as the sum of the
    types' sizes. -/
theorem foldlM_flatten_length (structs : List (String × List Ty)) (fuel : Nat) :
    ∀ (tys : List Ty) (fs : List Val) (css : List (List MByte)) (a m : Nat),
      tys.all (Ty.vType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      Val.fitsEach structs fs tys = true →
      (tys.zip fs).mapM (fun p => Val.cellsOf structs fuel p.1 p.2) = some css →
      css.flatten.length + a = m
  | [], fs, css, a, m, _, hs, hf, hm => by
    cases fs with
    | nil =>
      simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      subst hm
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs
      simp [hs]
    | cons _ _ => simp [Val.fitsEach] at hf
  | t :: tys, fs, css, a, m, hh, hs, hf, hm => by
    cases fs with
    | nil => simp [Val.fitsEach] at hf
    | cons v fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hh
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      simp only [List.foldlM_cons] at hs
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        rw [hso] at hs
        simp only [List.zip_cons_cons, List.mapM_cons] at hm
        cases hcv : Val.cellsOf structs fuel t v with
        | none => simp [hcv] at hm
        | some c =>
          cases hrest : (tys.zip fs).mapM (fun p => Val.cellsOf structs fuel p.1 p.2) with
          | none => simp [hcv, hrest] at hm
          | some css' =>
            have hcss : css = c :: css' := by simpa [hcv, hrest] using hm.symm
            subst hcss
            obtain ⟨c', hc', hl'⟩ := Val.cellsOf_length structs fuel t v s hh.1 hso hf.1
            rw [hcv] at hc'
            obtain rfl := Option.some.inj hc'
            have := foldlM_flatten_length structs fuel tys fs css' (a + s) m hh.2 hs hf.2 hrest
            simp only [List.flatten_cons, List.length_append]
            omega

/-- Loading the fields of an aggregate one after the other, from memory that holds their cells. -/
theorem foldl_loadV_of_cellsOf (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    (b o : Nat)
    (ih : ∀ (ty : Ty) (v : Val) (n o' : Nat) (cs : List MByte), Ty.vType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      Val.cellsOf structs fuel ty v = some cs → st.cellsAt b o' n = cs →
      st.loadV structs b fuel o' ty = some (v, n)) :
    ∀ (tys : List Ty) (fs : List Val) (css : List (List MByte)) (done : List Val) (a m : Nat),
      tys.all (Ty.vType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      Val.fitsEach structs fs tys = true →
      (tys.zip fs).mapM (fun p => Val.cellsOf structs fuel p.1 p.2) = some css →
      st.cellsAt b (o + a) css.flatten.length = css.flatten →
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (done, a) = some (done ++ fs, m)
  | [], fs, css, done, a, m, _, hs, hf, hm, hc => by
    cases fs with
    | nil =>
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs ⊢
      simp [hs]
    | cons _ _ => simp [Val.fitsEach] at hf
  | t :: tys, fs, css, done, a, m, hh, hs, hf, hm, hc => by
    cases fs with
    | nil => simp [Val.fitsEach] at hf
    | cons v fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hh
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      simp only [List.foldlM_cons] at hs ⊢
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        rw [hso] at hs
        simp only [List.zip_cons_cons, List.mapM_cons] at hm
        cases hcv : Val.cellsOf structs fuel t v with
        | none => simp [hcv] at hm
        | some c =>
          cases hrest : (tys.zip fs).mapM (fun p => Val.cellsOf structs fuel p.1 p.2) with
          | none => simp [hcv, hrest] at hm
          | some css' =>
            have hcss : css = c :: css' := by simpa [hcv, hrest] using hm.symm
            subst hcss
            obtain ⟨c', hc', hl'⟩ := Val.cellsOf_length structs fuel t v s hh.1 hso hf.1
            rw [hcv] at hc'
            obtain rfl := Option.some.inj hc'
            simp only [List.flatten_cons, List.length_append] at hc
            have hc1 : st.cellsAt b (o + a) s = c := by
              have := cellsAt_slice st b (o + a) (c.length + css'.flatten.length) 0 c.length (by omega)
              simp only [Nat.add_zero, List.drop_zero] at this
              rw [hc] at this
              rw [← hl', this]
              simp
            have hc2 : st.cellsAt b (o + (a + s)) css'.flatten.length = css'.flatten := by
              have := cellsAt_slice st b (o + a) (c.length + css'.flatten.length) c.length
                css'.flatten.length (by omega)
              rw [hc] at this
              have e : o + (a + s) = o + a + c.length := by omega
              rw [e, this]
              simp
            have h1 := ih t v s (o + a) c hh.1 hso hf.1 hcv hc1
            simp only [h1, some_bind', Option.pure_def]
            have h2 := foldl_loadV_of_cellsOf structs fuel st b o ih tys fs css' (done ++ [v]) (a + s) m
              hh.2 hs hf.2 hrest hc2
            simpa [List.append_assoc] using h2


theorem enumEntry_unique {structs : List (String × List Ty)} {name : String} {tb tb' : Nat}
    {vs vs' : List Ty} (h : enumEntry structs name = some (tb, vs)) (h' : enumEntry structs name = some (tb', vs')) :
    tb = tb' ∧ vs = vs' := by
  rw [h] at h'
  simpa using h'

/-- The cells of a scalar are its `Val.cells`. -/
theorem Val.cellsOf_leaf (structs : List (String × List Ty)) {fuel : Nat} {ty : Ty} (v : Val)
    (hty : (∃ k, ty = .int k) ∨ (∃ t, ty = .ptr t) ∨ ∃ t, ty = .objRef t) :
    Val.cellsOf structs fuel ty v = some v.cells := by
  rcases hty with ⟨k, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> cases fuel <;> rfl

/-- The load of an enum, unfolded. -/
theorem State.loadV_enum (structs : List (String × List Ty)) (st : H.State) (b o fuel : Nat) (name : String) :
    st.loadV structs b (fuel + 1) o (.enum name) = (do
      let (tb, vs) ← enumEntry structs name
      let (tag, _) ← st.loadV structs b fuel o (.int tb)
      match tag with
      | .int _ t =>
        if t < vs.length then
          let tys ← structs.lookup (variantName name t)
          let (fs, _) ← tys.foldlM (fun (acc : List Val × Nat) ty => do
            let (v, m) ← st.loadV structs b fuel (o + 32 + acc.2) ty
            return (acc.1 ++ [v], acc.2 + m)) ([], 0)
          let n ← sizeOf structs (fuel + 1) (.enum name)
          return (.agg [tag, .agg fs], n)
        else none
      | _ => none) := rfl

/-- A typed load from the cells of a value of H's values, whichever the cells the value's type leaves
    unsaid are (the payload words of an inactive variant: poison after a store), gives the value and the
    type's size.  `cs` are the cells `Val.cellsOf` gives. -/
theorem State.loadV_of_cellsOf (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n o : Nat) (cs : List MByte), Ty.vType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true →
      Val.cellsOf structs fuel ty v = some cs → st.cellsAt b o n = cs →
      st.loadV structs b fuel o ty = some (v, n)
  | fuel, .int k, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have hty : (∃ k', Ty.int k = .int k') ∨ (∃ t, Ty.int k = .ptr t) ∨ ∃ t, Ty.int k = .objRef t :=
      Or.inl ⟨k, rfl⟩
    rw [Val.cellsOf_leaf structs v hty] at hcs
    obtain rfl := Option.some.inj hcs
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    exact State.loadV_leaf hty hv hf hc
  | fuel, .ptr t, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have hty : (∃ k', Ty.ptr t = .int k') ∨ (∃ t', Ty.ptr t = .ptr t') ∨ ∃ t', Ty.ptr t = .objRef t' :=
      Or.inr (Or.inl ⟨t, rfl⟩)
    rw [Val.cellsOf_leaf structs v hty] at hcs
    obtain rfl := Option.some.inj hcs
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    exact State.loadV_leaf hty hv hf hc
  | fuel, .objRef t, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have hty : (∃ k', Ty.objRef t = .int k') ∨ (∃ t', Ty.objRef t = .ptr t') ∨ ∃ t', Ty.objRef t = .objRef t' :=
      Or.inr (Or.inr ⟨t, rfl⟩)
    rw [Val.cellsOf_leaf structs v hty] at hcs
    obtain rfl := Option.some.inj hcs
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    exact State.loadV_leaf hty hv hf hc
  | 0, .struct _, _, _, _, _, hv, _, _, _, _ | 0, .array _ _, _, _, _, _, hv, _, _, _, _
  | 0, .unit, _, _, _, _, hv, _, _, _, _ | 0, .constRef _, _, _, _, _, hv, _, _, _, _
  | 0, .enum _, _, _, _, _, hv, _, _, _, _ => by simp [Ty.vType] at hv
  | _ + 1, .unit, _, _, _, _, hv, _, _, _, _ | _ + 1, .constRef _, _, _, _, _, hv, _, _, _, _ => by
    simp [Ty.vType] at hv
  | fuel + 1, .struct name, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have ih := fun ty v n o cs h1 h2 h3 h4 h5 => State.loadV_of_cellsOf structs st b fuel ty v n o cs h1 h2 h3 h4 h5
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.vType] at hv
      cases hl : structs.lookup name with
      | none => simp [hl] at hv
      | some tys =>
        simp only [hl, List.all_eq_true] at hv
        simp only [sizeOf, hl, some_bind'] at hs
        have hf' : Val.fitsEach structs fs tys = true := by
          rw [Val.fitsIn_agg_of_fieldTys (tys := tys) (by simpa [Ty.fieldTys] using hl)] at hf; exact hf
        simp only [Val.cellsOf, Ty.fieldTys, hl, some_bind'] at hcs
        obtain ⟨hl2, css, hm, rfl⟩ := cellsFold_flatten hcs
        have hall : tys.all (Ty.vType structs fuel) = true := List.all_eq_true.mpr hv
        have hlen := foldlM_flatten_length structs fuel tys fs css 0 n hall hs hf' hm
        simp only [Nat.add_zero] at hlen
        have hfold := foldl_loadV_of_cellsOf structs fuel st b o ih tys fs css [] 0 n hall hs hf' hm
          (by rw [hlen]; simpa using hc)
        simp only [State.loadV, Ty.fieldTys, hl, some_bind']
        rw [hfold]
        rfl
  | fuel + 1, .array elem len, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have ih := fun ty v n o cs h1 h2 h3 h4 h5 => State.loadV_of_cellsOf structs st b fuel ty v n o cs h1 h2 h3 h4 h5
    cases v with
    | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
    | agg fs =>
      simp only [Ty.vType] at hv
      simp only [sizeOf] at hs
      cases hso : sizeOf structs fuel elem with
      | none => simp [hso] at hs
      | some s =>
        simp only [hso, Option.map_some, Option.some.injEq] at hs
        have hf' : Val.fitsEach structs fs (List.replicate len elem) = true := by
          rw [Val.fitsIn_agg_of_fieldTys (tys := List.replicate len elem) rfl] at hf; exact hf
        simp only [Val.cellsOf, Ty.fieldTys, some_bind'] at hcs
        obtain ⟨hl2, css, hm, rfl⟩ := cellsFold_flatten hcs
        have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
        rw [Nat.zero_add] at hsz
        have hall : (List.replicate len elem).all (Ty.vType structs fuel) = true := by
          simp [List.all_replicate, hv]
        have hsz' : (List.replicate len elem).foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) 0 =
            some n := by rw [hsz, hs]
        have hlen := foldlM_flatten_length structs fuel (List.replicate len elem) fs css 0 n hall hsz' hf' hm
        simp only [Nat.add_zero] at hlen
        have hfold := foldl_loadV_of_cellsOf structs fuel st b o ih (List.replicate len elem) fs css [] 0 n
          hall hsz' hf' hm (by rw [hlen]; simpa using hc)
        simp only [State.loadV, Ty.fieldTys, some_bind']
        rw [hfold]
        rfl
  | fuel + 1, .enum name, v, n, o, cs, hv, hs, hf, hcs, hc => by
    have ih := fun ty v n o cs h1 h2 h3 h4 h5 => State.loadV_of_cellsOf structs st b fuel ty v n o cs h1 h2 h3 h4 h5
    obtain ⟨tb, vs, t, fs, tys, he, ht, htb, rfl, hl, hfe⟩ := Val.fitsIn_enum_inv hf
    obtain ⟨tb', vs', he', hv'⟩ := Ty.vType_enum_inv hv
    obtain ⟨rfl, rfl⟩ := enumEntry_unique he he'
    obtain ⟨tb2, vs2, sizes, he2, hm, hn⟩ := sizeOf_enum_spec hs
    obtain ⟨rfl, rfl⟩ := enumEntry_unique he he2
    obtain ⟨tb3, vs3, tys3, cf, n3, he3, ht3, hl3, hcf, hs3, hcs'⟩ := Val.cellsOf_enum_inv hcs
    obtain ⟨rfl, rfl⟩ := enumEntry_unique he he3
    rw [hl] at hl3
    obtain rfl := Option.some.inj hl3
    rw [hs] at hs3
    obtain rfl := Option.some.inj hs3
    subst hcs'
    obtain ⟨f, s, rfl, hvf, hsf, hsm⟩ := enum_variant he ht hl hv' hm
    obtain ⟨hlen, hz⟩ := fitsEach_spec hfe
    obtain ⟨hl2, css, hmap, rfl⟩ := cellsFold_flatten hcf
    have hall : tys.all (Ty.vType structs (f + 1)) = true :=
      List.all_eq_true.mpr fun x hx => Ty.vType_mono structs f x (f + 1) (by omega) (hvf x hx)
    have hsf' : tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs (f + 1) t) 0 = some s :=
      foldlM_sizeOf_mono structs f (f + 1) (fun t n h => sizeOf_mono structs f t n (f + 1) (by omega) h)
        tys 0 s hsf
    have hflen := foldlM_flatten_length structs (f + 1) tys fs css 0 s hall hsf' hfe hmap
    simp only [Nat.add_zero] at hflen
    have h32 : (Val.int tb t).cells.length = 32 := cells_length _ rfl
    have hnn : 32 + css.flatten.length ≤ n := by omega
    -- the tag's cells and the fields' cells
    have hc32 : st.cellsAt b o 32 = (Val.int tb t).cells := by
      have := cellsAt_slice st b o n 0 32 (by omega)
      simp only [Nat.add_zero, List.drop_zero] at this
      rw [this, hc, List.append_assoc, ← h32, List.take_left]
    have hcf' : st.cellsAt b (o + 32 + 0) css.flatten.length = css.flatten := by
      have := cellsAt_slice st b o n 32 css.flatten.length hnn
      rw [Nat.add_zero, this, hc, List.append_assoc, ← h32, List.drop_left, List.take_left]
    have htag := State.loadV_leaf (structs := structs) (st := st) (b := b) (o := o) (fuel := f + 1)
      (ty := .int tb) (v := .int tb t) (Or.inl ⟨tb, rfl⟩)
      (by simpa [Ty.vType, (enumEntry_spec he).2.2.1] using tagBits_mem vs.length)
      (by simp [Val.fitsIn, htb]) hc32
    have hfold := foldl_loadV_of_cellsOf structs (f + 1) st b (o + 32) ih tys fs css [] 0 s hall hsf' hfe hmap hcf'
    rw [State.loadV_enum, he]
    simp only [some_bind', htag, ht, ↓reduceIte, hl, hfold, hs]
    rfl

/-- A typed load of the type of a value, from what a store of the value's `Val.cellsOf` wrote, gives the
    value and the size of the type; `pre` and `post` are the cells around it in the written window. -/
theorem State.loadV_write (structs : List (String × List Ty)) (st : H.State) {b o₀ : Nat}
    (hb : b < st.blocks.size) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (n : Nat) (cs : List MByte), Ty.vType structs fuel ty = true →
      sizeOf structs fuel ty = some n → v.fitsIn structs ty = true → Val.cellsOf structs fuel ty v = some cs →
      ∀ pre post : List MByte, o₀ + (pre ++ cs ++ post).length ≤ st.blocks[b].bytes.size →
      (st.write (.at b o₀) (pre ++ cs ++ post)).loadV structs b fuel (o₀ + pre.length) ty = some (v, n)
  | fuel, ty, v, n, cs, hv, hs, hf, hcs, pre, post, hbd => by
    obtain ⟨cs', hcs', hlen⟩ := Val.cellsOf_length structs fuel ty v n hv hs hf
    rw [hcs] at hcs'
    obtain rfl := Option.some.inj hcs'
    refine State.loadV_of_cellsOf structs _ b fuel ty v n _ cs hv hs hf hcs ?_
    rw [cellsAt_write_slice st hb _ hbd (by simp [hlen])]
    simp [hlen]

/-! ## What a load gives -/

/-- The fields loaded one after the other fit their types. -/
theorem foldl_loadV_fitsEach (structs : List (String × List Ty)) (fuel : Nat) (st : H.State)
    (b o : Nat)
    (ih : ∀ (ty : Ty) (o' : Nat) (v : Val) (n : Nat), st.loadV structs b fuel o' ty = some (v, n) →
      v.fitsIn structs ty = true) :
    ∀ (tys : List Ty) (done : List Val) (a : Nat) (res : List Val × Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (done, a) = some res →
      ∃ rest, res.1 = done ++ rest ∧ Val.fitsEach structs rest tys = true
  | [], done, a, res, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl⟩
  | t :: tys, done, a, res, h => by
    simp only [List.foldlM_cons] at h
    cases hl : st.loadV structs b fuel (o + a) t with
    | none => simp [hl] at h
    | some r =>
      obtain ⟨v, m⟩ := r
      simp only [hl, some_bind', Option.pure_def] at h
      obtain ⟨rest, hr, hf⟩ := foldl_loadV_fitsEach structs fuel st b o ih tys (done ++ [v]) (a + m) res h
      refine ⟨v :: rest, by simpa using hr, ?_⟩
      simp only [Val.fitsEach, ih t _ v m hl, hf, Bool.and_self]

/-- A successful typed load gives a value that fits the type. -/
theorem State.loadV_fitsIn (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (o : Nat) (v : Val) (n : Nat),
      st.loadV structs b fuel o ty = some (v, n) → v.fitsIn structs ty = true
  | fuel, .int k, o, v, n, h => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits st (Or.inl ⟨k, rfl⟩) hv')
    · cases h
  | fuel, .ptr p, o, v, n, h => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits st (Or.inr ⟨p, rfl⟩) hv')
    · cases h
  | fuel, .objRef p, o, v, n, h => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', rfl, -⟩ := h
      exact Val.fitsIn_of_fits (State.load_fits_leaf st (Or.inr (Or.inr ⟨p, rfl⟩)) hv')
    · cases h
  | 0, .struct _, _, _, _, h | 0, .array _ _, _, _, _, h | 0, .unit, _, _, _, h
  | 0, .constRef _, _, _, _, h | 0, .enum _, _, _, _, h => by simp [State.loadV] at h
  | _ + 1, .unit, _, _, _, h | _ + 1, .constRef _, _, _, _, h => by simp [State.loadV, Ty.fieldTys] at h
  | fuel + 1, .struct name, o, v, n, h => by
    have ih := fun ty o v n h => State.loadV_fitsIn structs st b fuel ty o v n h
    simp only [State.loadV, Ty.fieldTys] at h
    cases hl : structs.lookup name with
    | none => simp [hl] at h
    | some tys =>
      simp only [hl, some_bind'] at h
      obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
      have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
      obtain ⟨rfl, -⟩ := hv'
      obtain ⟨rest, hr, hfe⟩ := foldl_loadV_fitsEach structs fuel st b o ih tys [] 0 res hres
      simp only [Val.fitsIn, Ty.fieldTys, hl]
      simpa [hr] using hfe
  | fuel + 1, .array elem len, o, v, n, h => by
    have ih := fun ty o v n h => State.loadV_fitsIn structs st b fuel ty o v n h
    simp only [State.loadV, Ty.fieldTys, some_bind'] at h
    obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
    have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
    obtain ⟨rfl, -⟩ := hv'
    obtain ⟨rest, hr, hfe⟩ := foldl_loadV_fitsEach structs fuel st b o ih (List.replicate len elem) [] 0 res hres
    simp only [Val.fitsIn, Ty.fieldTys]
    simpa [hr] using hfe
  | fuel + 1, .enum name, o, v, n, h => by
    have ih := fun ty o v n h => State.loadV_fitsIn structs st b fuel ty o v n h
    rw [State.loadV_enum] at h
    cases he : enumEntry structs name with
    | none => simp [he] at h
    | some p =>
      obtain ⟨tb, vs⟩ := p
      simp only [he, some_bind'] at h
      cases htag : st.loadV structs b fuel o (.int tb) with
      | none => simp [htag] at h
      | some r =>
        obtain ⟨tag, m0⟩ := r
        simp only [htag, some_bind'] at h
        have hfit := ih (.int tb) o tag m0 htag
        cases tag with
        | ptr _ _ | agg _ | cref _ _ _ => simp at h
        | int bits t =>
          simp only [Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
          obtain ⟨rfl, htb⟩ := hfit
          by_cases ht : t < vs.length
          · simp only [ht, ↓reduceIte] at h
            cases hl : structs.lookup (variantName name t) with
            | none => simp [hl] at h
            | some tys =>
              simp only [hl, some_bind'] at h
              obtain ⟨res, hres, h2⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨n', hn', h3⟩ := Option.bind_eq_some_iff.mp h2
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h3
              obtain ⟨rfl, -⟩ := h3
              obtain ⟨rest, hr, hfe⟩ := foldl_loadV_fitsEach structs fuel st b (o + 32) ih tys [] 0 res hres
              simp only [List.nil_append] at hr
              exact Val.fitsIn_enum_of he ht htb hl (by rw [hr]; exact hfe)
          · simp only [ht, ↓reduceIte, reduceCtorEq] at h

/-- The fields loaded one after the other span the sum of their sizes. -/
theorem foldl_loadV_size (structs : List (String × List Ty)) (fuel : Nat) (st : H.State) (b o : Nat)
    (ih : ∀ (ty : Ty) (o' : Nat) (v : Val) (n n₀ : Nat), st.loadV structs b fuel o' ty = some (v, n) →
      sizeOf structs fuel ty = some n₀ → n = n₀) :
    ∀ (tys : List Ty) (done : List Val) (a : Nat) (res : List Val × Nat) (n₀ : Nat),
      tys.foldlM (fun (acc : List Val × Nat) t => do
        let (v, m) ← st.loadV structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (done, a) = some res →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some n₀ → res.2 = n₀
  | [], done, a, res, n₀, h, hs => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h hs
    subst h
    exact hs
  | t :: tys, done, a, res, n₀, h, hs => by
    simp only [List.foldlM_cons] at h hs
    cases hl : st.loadV structs b fuel (o + a) t with
    | none => simp [hl] at h
    | some r =>
      obtain ⟨v, m⟩ := r
      cases hso : sizeOf structs fuel t with
      | none => simp [hso] at hs
      | some s =>
        simp only [hl, some_bind', Option.pure_def] at h
        have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
        simp only [hso, e, some_bind'] at hs
        have hrs : m = s := ih t (o + a) v m s hl hso
        exact foldl_loadV_size structs fuel st b o ih tys (done ++ [v]) (a + m) res n₀ h
          (by rw [hrs]; exact hs)

/-- A typed load spans the size of the type. -/
theorem State.loadV_size (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (o : Nat) (v : Val) (n n₀ : Nat),
      st.loadV structs b fuel o ty = some (v, n) → sizeOf structs fuel ty = some n₀ → n = n₀
  | fuel, .int k, o, v, n, n₀, h, hs => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    · cases h
  | fuel, .ptr p, o, v, n, n₀, h, hs => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    · cases h
  | fuel, .objRef p, o, v, n, n₀, h, hs => by
    simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v', hv', -, rfl⟩ := h
      simp only [sizeOf, Option.some.injEq] at hs
      omega
    · cases h
  | 0, .struct _, _, _, _, _, h, _ | 0, .array _ _, _, _, _, _, h, _ | 0, .unit, _, _, _, _, h, _
  | 0, .constRef _, _, _, _, _, h, _ | 0, .enum _, _, _, _, _, h, _ => by simp [State.loadV] at h
  | _ + 1, .unit, _, _, _, _, h, _ | _ + 1, .constRef _, _, _, _, _, h, _ => by
    simp [State.loadV, Ty.fieldTys] at h
  | fuel + 1, .struct name, o, v, n, n₀, h, hs => by
    have ih := fun ty o v n n₀ h hs => State.loadV_size structs st b fuel ty o v n n₀ h hs
    simp only [State.loadV, Ty.fieldTys] at h
    cases hl : structs.lookup name with
    | none => simp [hl] at h
    | some tys =>
      simp only [hl, some_bind'] at h
      obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
      have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
      obtain ⟨-, rfl⟩ := hv'
      simp only [sizeOf, hl, some_bind'] at hs
      exact foldl_loadV_size structs fuel st b o ih tys [] 0 res n₀ hres hs
  | fuel + 1, .array elem len, o, v, n, n₀, h, hs => by
    have ih := fun ty o v n n₀ h hs => State.loadV_size structs st b fuel ty o v n n₀ h hs
    simp only [State.loadV, Ty.fieldTys, some_bind'] at h
    obtain ⟨res, hres, hv⟩ := Option.bind_eq_some_iff.mp h
    have hv' : Val.agg res.1 = v ∧ res.2 = n := by simpa using hv
    obtain ⟨-, rfl⟩ := hv'
    simp only [sizeOf] at hs
    cases hso : sizeOf structs fuel elem with
    | none => simp [hso] at hs
    | some s =>
      simp only [hso, Option.map_some, Option.some.injEq] at hs
      have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
      rw [Nat.zero_add] at hsz
      have := foldl_loadV_size structs fuel st b o ih (List.replicate len elem) [] 0 res (len * s) hres hsz
      omega
  | fuel + 1, .enum name, o, v, n, n₀, h, hs => by
    rw [State.loadV_enum] at h
    cases he : enumEntry structs name with
    | none => simp [he] at h
    | some p =>
      obtain ⟨tb, vs⟩ := p
      simp only [he, some_bind'] at h
      cases htag : st.loadV structs b fuel o (.int tb) with
      | none => simp [htag] at h
      | some r =>
        obtain ⟨tag, m0⟩ := r
        simp only [htag, some_bind'] at h
        cases tag with
        | ptr _ _ | agg _ | cref _ _ _ => simp at h
        | int bits t =>
          by_cases ht : t < vs.length
          · simp only [ht, ↓reduceIte] at h
            cases hl : structs.lookup (variantName name t) with
            | none => simp [hl] at h
            | some tys =>
              simp only [hl, some_bind'] at h
              obtain ⟨res, hres, h2⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨n', hn', h3⟩ := Option.bind_eq_some_iff.mp h2
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h3
              obtain ⟨-, rfl⟩ := h3
              rw [hn'] at hs
              exact Option.some.inj hs
          · simp only [ht, ↓reduceIte, reduceCtorEq] at h


/-! ## At a type of raw values, `loadV` is `loadTy` on written cells -/

theorem cellsAt_zero (st : H.State) (b o : Nat) : st.cellsAt b o 0 = [] := by
  unfold State.cellsAt
  cases st.blocks[b]? <;> simp

/-- The cells of a window are those of its first part and of the rest. -/
theorem cellsAt_append (st : H.State) (b o s k : Nat) :
    st.cellsAt b o (s + k) = st.cellsAt b o s ++ st.cellsAt b (o + s) k := by
  unfold State.cellsAt
  cases hb : st.blocks[b]? with
  | none => simp
  | some blk =>
    simp only
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Nat.add_assoc]

/-- The fields loaded by `loadV` and by `loadTy`, one after the other: the first succeeds exactly when the
    second does and the cells are all written. -/
theorem foldl_loadV_loadTy (structs : List (String × List Ty)) (fuel : Nat) (st : H.State) (b o : Nat)
    (ih : ∀ (ty : Ty) (o' n : Nat) (r : Val × Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n →
      (st.loadV structs b fuel o' ty = some r ↔
        (st.cellsAt b o' n).all MByte.written = true ∧ st.loadTy structs b fuel o' ty = some r)) :
    ∀ (tys : List Ty) (done : List Val) (a m : Nat) (res : List Val × Nat),
      tys.all (Ty.hType structs fuel) = true →
      tys.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) a = some m →
      (tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← st.loadV structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) = some res ↔
        (st.cellsAt b (o + a) (m - a)).all MByte.written = true ∧
        tys.foldlM (fun (acc : List Val × Nat) t => do
          let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (done, a) = some res)
  | [], done, a, m, res, _, hs => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hs ⊢
    subst hs
    simp [cellsAt_zero]
  | t :: tys, done, a, m, res, hh, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hh
    simp only [List.foldlM_cons] at hs ⊢
    cases hso : sizeOf structs fuel t with
    | none => simp [hso] at hs
    | some s =>
      have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
      simp only [hso, e, some_bind'] at hs
      have hle := foldlM_sizeOf_le structs fuel tys (a + s) m hs
      have hsplit : (st.cellsAt b (o + a) (m - a)).all MByte.written = true ↔
          (st.cellsAt b (o + a) s).all MByte.written = true ∧
            (st.cellsAt b (o + (a + s)) (m - (a + s))).all MByte.written = true := by
        have := cellsAt_append st b (o + a) s (m - (a + s))
        rw [show s + (m - (a + s)) = m - a by omega, Nat.add_assoc o a s] at this
        rw [this, List.all_append, Bool.and_eq_true]
      rw [hsplit]
      have ht := ih t (o + a) s
      constructor
      · intro hF
        cases hV : st.loadV structs b fuel (o + a) t with
        | none => simp [hV] at hF
        | some r =>
          obtain ⟨v, m1⟩ := r
          have hm1 : m1 = s := State.loadV_size structs st b fuel t (o + a) v m1 s hV hso
          subst hm1
          simp only [hV, some_bind', Option.pure_def] at hF
          obtain ⟨hw1, hT1⟩ := (ht (v, m1) hh.1 hso).mp hV
          obtain ⟨hw2, hF2⟩ := (foldl_loadV_loadTy structs fuel st b o ih tys (done ++ [v]) (a + m1) m res
            hh.2 hs).mp hF
          refine ⟨⟨hw1, hw2⟩, ?_⟩
          simp only [hT1, some_bind', Option.pure_def]
          exact hF2
      · rintro ⟨⟨hw1, hw2⟩, hT⟩
        cases hT1 : st.loadTy structs b fuel (o + a) t with
        | none => simp [hT1] at hT
        | some r =>
          obtain ⟨v, m1⟩ := r
          have hV : st.loadV structs b fuel (o + a) t = some (v, m1) :=
            (ht (v, m1) hh.1 hso).mpr ⟨hw1, hT1⟩
          have hm1 : m1 = s := State.loadV_size structs st b fuel t (o + a) v m1 s hV hso
          subst hm1
          simp only [hT1, some_bind', Option.pure_def] at hT
          have := (foldl_loadV_loadTy structs fuel st b o ih tys (done ++ [v]) (a + m1) m res hh.2 hs).mpr
            ⟨hw2, hT⟩
          simp only [hV, some_bind', Option.pure_def]
          exact this

/-- At a type of raw values, a load that demands written cells is the typed load of the cells, if they are
    all written. -/
theorem State.loadV_hType (structs : List (String × List Ty)) (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (ty : Ty) (o n : Nat) (r : Val × Nat), Ty.hType structs fuel ty = true →
      sizeOf structs fuel ty = some n →
      (st.loadV structs b fuel o ty = some r ↔
        (st.cellsAt b o n).all MByte.written = true ∧ st.loadTy structs b fuel o ty = some r)
  | fuel, .int k, o, n, r, hh, hs => by
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    simp only [State.loadV, State.loadTy]
    split <;> simp_all
  | fuel, .ptr p, o, n, r, hh, hs => by
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    simp only [State.loadV, State.loadTy]
    split <;> simp_all
  | fuel, .objRef p, o, n, r, hh, hs => by
    have hn : n = 32 := by simpa [sizeOf] using hs.symm
    subst hn
    simp only [State.loadV, State.loadTy]
    split <;> simp_all
  | 0, .struct _, _, _, _, hh, _ | 0, .array _ _, _, _, _, hh, _ | 0, .unit, _, _, _, hh, _
  | 0, .constRef _, _, _, _, hh, _ | 0, .enum _, _, _, _, hh, _ => by simp [Ty.hType] at hh
  | _ + 1, .unit, _, _, _, hh, _ | _ + 1, .constRef _, _, _, _, hh, _
  | _ + 1, .enum _, _, _, _, hh, _ => by simp [Ty.hType] at hh
  | fuel + 1, .struct name, o, n, r, hh, hs => by
    have ih := fun ty o n r h1 h2 => State.loadV_hType structs st b fuel ty o n r h1 h2
    simp only [Ty.hType] at hh
    cases hl : structs.lookup name with
    | none => simp [hl] at hh
    | some tys =>
      simp only [hl, List.all_eq_true] at hh
      simp only [sizeOf, hl, some_bind'] at hs
      have hall : tys.all (Ty.hType structs fuel) = true := List.all_eq_true.mpr hh
      have hfold := foldl_loadV_loadTy structs fuel st b o ih tys [] 0 n
      simp only [State.loadV, State.loadTy, Ty.fieldTys, hl, some_bind']
      constructor
      · intro h
        obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hw, hT⟩ := (hfold res hall hs).mp hres
        refine ⟨by simpa using hw, ?_⟩
        rw [hT]
        exact hr
      · rintro ⟨hw, h⟩
        obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp h
        have := (hfold res hall hs).mpr ⟨by simpa using hw, hres⟩
        rw [this]
        exact hr
  | fuel + 1, .array elem len, o, n, r, hh, hs => by
    have ih := fun ty o n r h1 h2 => State.loadV_hType structs st b fuel ty o n r h1 h2
    simp only [Ty.hType] at hh
    simp only [sizeOf] at hs
    cases hso : sizeOf structs fuel elem with
    | none => simp [hso] at hs
    | some s =>
      simp only [hso, Option.map_some, Option.some.injEq] at hs
      have hsz := foldlM_sizeOf_replicate structs fuel hso len 0
      rw [Nat.zero_add] at hsz
      have hsz' : (List.replicate len elem).foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) 0 =
          some n := by rw [hsz, hs]
      have hall : (List.replicate len elem).all (Ty.hType structs fuel) = true := by
        simp [List.all_replicate, hh]
      have hfold := foldl_loadV_loadTy structs fuel st b o ih (List.replicate len elem) [] 0 n
      simp only [State.loadV, State.loadTy, Ty.fieldTys, some_bind']
      constructor
      · intro h
        obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hw, hT⟩ := (hfold res hall hsz').mp hres
        refine ⟨by simpa using hw, ?_⟩
        rw [hT]
        exact hr
      · rintro ⟨hw, h⟩
        obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp h
        have := (hfold res hall hsz').mpr ⟨by simpa using hw, hres⟩
        rw [this]
        exact hr


/-! ## Examples (the kernel evaluates `cellsOf` and `loadV`) -/

namespace Examples

/-- An enum with the variants `#A(i256)` and `#B(i256, i256)`: its table. -/
def exEnum : List (String × List Ty) := enumDecl "E" [("A", [.int 256]), ("B", [.int 256, .int 256])]

-- 96 bytes: the tag's word and the larger variant's two words.
example : sizeOf exEnum sizeFuel (.enum "E") = some 96 := by decide +kernel

-- The cells of `#A 5`: the tag's word, the field's, and the second payload word as poison.
example : (Val.cellsOf exEnum sizeFuel (.enum "E") (.agg [.int 1 0, .agg [.int 256 5]])) =
    some ((Val.int 1 0).cells ++ (Val.int 256 5).cells ++ enumPad 32) := by decide +kernel

-- A block that holds them loads as the value, though the second payload word is poison.
example : State.loadV exEnum ({ State.init (Fe.EVM.World.init (∅ : AccountMap) default) with blocks :=
    #[⟨96, ((Val.int 1 0).cells ++ (Val.int 256 5).cells ++ enumPad 32).toArray, 0, .obj⟩] } : State)
      0 sizeFuel 0 (.enum "E") = some (.agg [.int 1 0, .agg [.int 256 5]], 96) := by decide +kernel

-- With a tag that names the other variant, the same block does not load: the poison is a field's cell.
example : State.loadV exEnum ({ State.init (Fe.EVM.World.init (∅ : AccountMap) default) with blocks :=
    #[⟨96, ((Val.int 1 1).cells ++ (Val.int 256 5).cells ++ enumPad 32).toArray, 0, .obj⟩] } : State)
      0 sizeFuel 0 (.enum "E") = none := by decide +kernel

end Examples

end Fe.Sonatina.H
