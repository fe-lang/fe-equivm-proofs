import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Cfg.LeafFacts

/-!
# Leaves and layouts (`s3/memleg2a`)

What the layout of an aggregate type (`aggLeaves`, `aggLayout`, `fieldOffset`) says about the values
that fit the type: a value of the type has as many runtime leaves as the layout, each of the
leaf's type (`fitsIn_leaves`); the leaves of a field are the run of the aggregate's after those of the
fields before it, which are as many as the layout of the fields before says (`fieldOffset_eq`).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A `mapM` in `Option` of a nonempty list. -/
theorem mapM_cons_some {α β : Type} (f : α → Option β) (a : α) (as : List α) (bs : List β) :
    (a :: as).mapM f = some bs ↔ ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  rw [List.mapM_cons]
  cases hf : f a with
  | none => simp
  | some b =>
    cases hr : as.mapM f with
    | none => simp
    | some bs' =>
      change some (b :: bs') = some bs ↔ _
      simp only [Option.some.injEq]
      constructor
      · intro h; exact ⟨b, bs', rfl, rfl, h.symm⟩
      · rintro ⟨b₂, bs₂, h1, h2, h3⟩
        cases h1; cases h2; exact h3.symm

/-- Related lists of values and leaves have related elements at the same position. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {us : List α} {ls : List β}
    (h : List.Forall₂ R us ls) {k : Nat} {u : α} {l : β} (hu : us[k]? = some u)
    (hl : ls[k]? = some l) : R u l := by
  induction h generalizing k with
  | nil => simp at hu
  | cons hh _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hl
      subst hu; subst hl; exact hh
    | succ k => exact ih hu hl

theorem aggLeaves_value {structs : List (String × List Ty)} {fuel : Nat} {T : Ty}
    (h : Ty.value T = true) : aggLeaves structs fuel T = some [⟨[], T⟩] := by
  unfold aggLeaves
  simp [h]

/-- A type with leaves that is not a value type is an aggregate with fields. -/
theorem aggLeaves_agg {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {ls : List Leaf}
    (h : aggLeaves structs fuel T = some ls) (hv : Ty.value T = false) :
    ∃ fuel' fs lss, fuel = fuel' + 1 ∧ T.fieldTys structs = some fs ∧
      ((fs.zipIdx).mapM fun (F, i) =>
        (aggLeaves structs fuel' F).map fun (ls : List Leaf) =>
          ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)) = some lss ∧ ls = lss.flatten := by
  cases fuel with
  | zero =>
    unfold aggLeaves at h
    simp [hv] at h
  | succ fuel =>
    unfold aggLeaves at h
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    rcases hft : T.fieldTys structs with _ | fs
    · rw [hft] at h
      simp at h
    · rw [hft] at h
      simp only at h
      rcases hm : ((fs.zipIdx).mapM fun (F, i) =>
          (aggLeaves structs fuel F).map fun (ls : List Leaf) =>
            ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)) with _ | lss
      · rw [hm] at h
        simp at h
      · rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨fuel, fs, lss, rfl, rfl, hm, h.symm⟩

/-- The types of the leaves, with the field prefix added, are the fields' leaves' types. -/
theorem fitsEach_leaves (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (T : Ty) (v : H.Val) (ls : List Leaf), v.fitsIn structs T = true →
      aggLeaves structs fuel T = some ls →
      List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) v.leaves ls) :
    ∀ (fs : List Ty) (vs : List H.Val) (n : Nat) (lss : List (List Leaf)),
      H.Val.fitsEach structs vs fs = true →
      ((fs.zipIdx n).mapM fun (F, i) =>
        (aggLeaves structs fuel F).map fun (ls : List Leaf) =>
          ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)) = some lss →
      List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) (H.Val.leavesAll vs)
        lss.flatten
  | [], vs, n, lss, hf, hm => by
    cases vs with
    | nil =>
      simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      subst hm
      simp [H.Val.leavesAll]
    | cons v vs => simp [H.Val.fitsEach] at hf
  | F :: fs, vs, n, lss, hf, hm => by
    cases vs with
    | nil => simp [H.Val.fitsEach] at hf
    | cons v vs =>
      simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
      rw [List.zipIdx_cons] at hm
      obtain ⟨l₁, lss₂, hl, hr, rfl⟩ := (mapM_cons_some _ _ _ _).mp hm
      obtain ⟨ls₁, hls₁, rfl⟩ := Option.map_eq_some_iff.mp hl
      have h1 := ih F v ls₁ hf.1 hls₁
      have h2 := fitsEach_leaves structs fuel ih fs vs (n + 1) lss₂ hf.2 hr
      simp only [H.Val.leavesAll, List.flatten_cons]
      have hmap : ∀ {us : List H.Val} {ls : List Leaf},
          List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) us ls →
          List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) us
            (ls.map (fun (l : Leaf) => Leaf.mk (n :: l.path) l.ty)) := by
        intro us ls h
        induction h with
        | nil => exact .nil
        | cons hh _ ih => exact .cons hh ih
      exact forall₂_append' (hmap h1) h2

/-- A value of an aggregate type has the layout's runtime leaves, each of its type. -/
theorem fitsIn_leaves (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty) (v : H.Val) (ls : List Leaf), v.fitsIn structs T = true →
      aggLeaves structs fuel T = some ls →
      List.Forall₂ (fun (u : H.Val) (l : Leaf) => u.fits l.ty = true) v.leaves ls := by
  intro fuel
  induction fuel with
  | zero =>
    intro T v ls hf hl
    by_cases hv : Ty.value T = true
    · rw [aggLeaves_value hv] at hl
      cases hl
      have hfit : v.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v]; exact hf
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits hfit)]
      exact .cons hfit .nil
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hfuel, -⟩ := aggLeaves_agg hl hv'
      omega
  | succ n ih =>
    intro T v ls hf hl
    by_cases hv : Ty.value T = true
    · rw [aggLeaves_value hv] at hl
      cases hl
      have hfit : v.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v]; exact hf
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits hfit)]
      exact .cons hfit .nil
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hfuel, hft, hm, rfl⟩ := aggLeaves_agg hl hv'
      have hn : fuel' = n := by omega
      subst hn
      cases v with
      | int b x =>
        exfalso
        cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]
      | ptr b o =>
        exfalso
        cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]
      | cref _ g p =>
        exfalso
        cases T <;> simp_all [Ty.fieldTys, H.Val.fitsIn]
      | agg vs =>
        have hfe : H.Val.fitsEach structs vs fs = true := by
          have hf' := hf
          rw [H.Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hft)] at hf'
          simpa only [hft] using hf'
        rw [H.Val.leaves_agg]
        exact fitsEach_leaves structs fuel' (fun T v ls hf hl => ih T v ls hf hl) fs vs 0 lss hfe hm

/-- The runtime leaves of a value that fits an aggregate type are as many as the layout's. -/
theorem fitsIn_leaves_length {structs : List (String × List Ty)} {fuel : Nat} {T : Ty}
    {v : H.Val} {ls : List Leaf} (hf : v.fitsIn structs T = true)
    (hl : aggLeaves structs fuel T = some ls) : v.leaves.length = ls.length :=
  (fitsIn_leaves structs fuel T v ls hf hl).length_eq

/-- Each runtime leaf of a value that fits an aggregate type fits the type of the layout's leaf. -/
theorem fitsIn_leaves_fits {structs : List (String × List Ty)} {fuel : Nat} {T : Ty}
    {v : H.Val} {ls : List Leaf} (hf : v.fitsIn structs T = true)
    (hl : aggLeaves structs fuel T = some ls) {k : Nat} {u : H.Val} {l : Leaf}
    (hu : v.leaves[k]? = some u) (hk : ls[k]? = some l) : u.fits l.ty = true := by
  exact forall₂_getElem? (fitsIn_leaves structs fuel T v ls hf hl) hu hk

/-- What `aggLayout` checks. -/
theorem aggLayout_spec {structs : List (String × List Ty)} {T : Ty} {ls : List Leaf}
    (h : aggLayout structs T = some ls) :
    Ty.value T = false ∧ Ty.hType structs sizeFuel T = true ∧
      aggLeaves structs sizeFuel T = some ls ∧ ls ≠ [] ∧
      sizeOf structs sizeFuel T = some (32 * ls.length) ∧
      ∀ k l, ls[k]? = some l → Ty.value l.ty = true ∧
        gepOffset structs (H.Val.word fun _ => 0) (.ptr T) l.vals = some (32 * k) := by
  unfold aggLayout at h
  rcases hl : aggLeaves structs sizeFuel T with _ | ls₀
  · rw [hl] at h
    simp at h
  · rw [hl] at h
    simp only at h
    by_cases hc : (!Ty.value T && Ty.hType structs sizeFuel T && !ls₀.isEmpty &&
        sizeOf structs sizeFuel T == some (32 * ls₀.length) &&
        (ls₀.zipIdx).all (fun (l, k) => Ty.value l.ty &&
          gepOffset structs (H.Val.word fun _ => 0) (.ptr T) l.vals == some (32 * k))) = true
    · rw [ite_eq_left hc] at h
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      refine ⟨h1, h2, rfl, fun hnil => by simp [hnil] at h3, h4, fun k l hk => ?_⟩
      have := h5 (l, k) (List.mk_mem_zipIdx_iff_getElem?.mpr hk)
      simpa using this
    · rw [ite_eq_right hc] at h
      cases h

/-- The first leaf of field `j` is leaf `off` of the aggregate, the number of leaves of the fields
    before it. -/
theorem fieldOffset_eq {structs : List (String × List Ty)} {T : Ty} {j off : Nat}
    {vs : List H.Val} {fs : List Ty} (hft : T.fieldTys structs = some fs)
    (hf : H.Val.fitsEach structs vs fs = true) (h : fieldOffset structs T j = some off) :
    off = (H.Val.leavesAll (vs.take j)).length := by
  unfold fieldOffset at h
  rw [hft] at h
  simp only at h
  rcases hm : ((fs.take j).mapM fun F => (aggLeaves structs (sizeFuel - 1) F).map List.length) with
    _ | cs
  · rw [hm] at h
    simp at h
  · rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have key : ∀ (j : Nat) (fs : List Ty) (vs : List H.Val) (cs : List Nat),
        H.Val.fitsEach structs vs fs = true →
        ((fs.take j).mapM fun F => (aggLeaves structs (sizeFuel - 1) F).map List.length) =
          some cs → cs.sum = (H.Val.leavesAll (vs.take j)).length := by
      intro j
      induction j with
      | zero =>
        intro fs vs cs _ hm
        simp only [List.take_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
        subst hm
        simp [H.Val.leavesAll]
      | succ j ih =>
        intro fs vs cs hf hm
        cases fs with
        | nil =>
          cases vs with
          | nil =>
            simp only [List.take_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
            subst hm
            simp [H.Val.leavesAll]
          | cons v vs => simp [H.Val.fitsEach] at hf
        | cons F fs =>
          cases vs with
          | nil => simp [H.Val.fitsEach] at hf
          | cons v vs =>
            simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
            rw [List.take_succ_cons] at hm
            obtain ⟨c, cs₂, hl, hr, rfl⟩ := (mapM_cons_some _ _ _ _).mp hm
            obtain ⟨ls₁, hls₁, rfl⟩ := Option.map_eq_some_iff.mp hl
            simp only [List.sum_cons, List.take_succ_cons, H.Val.leavesAll, List.length_append]
            rw [ih fs vs cs₂ hf.2 hr, fitsIn_leaves_length hf.1 hls₁]
    exact key j fs vs cs hf hm

/-- `zero.T` of a type with no runtime leaf has none. -/
theorem zeroOf_leaves {structs : List (String × List Ty)} {zT : Ty} {z : H.Val}
    (hz : H.Val.zeroOf structs sizeFuel zT = some z)
    (hl : aggLeaves structs sizeFuel zT = some []) : z.leaves = [] := by
  have hf := H.Val.zeroOf_fitsIn structs sizeFuel zT z hz
  have := fitsIn_leaves_length hf hl
  simpa using this

/-! ## A typed load, leaf by leaf -/

section loadTy

variable {structs : List (String × List Ty)} (st : H.State) (b : Nat)

/-- The load of a value type, at any fuel: the value, 32 bytes. -/
theorem loadTy_leaf_value {fuel o : Nat} {T : Ty} {ls : List Leaf} {v : H.Val} {n : Nat}
    (hv : Ty.value T = true) (hl : aggLeaves structs fuel T = some ls)
    (hld : st.loadTy structs b fuel o T = some (v, n)) :
    n = 32 * ls.length ∧ v.leaves.length = ls.length ∧
      ∀ (i : Nat) (l : Leaf) (u : H.Val), ls[i]? = some l → v.leaves[i]? = some u →
        st.load b (o + 32 * i) l.ty = some u := by
  rw [aggLeaves_value hv] at hl
  cases hl
  have hty : (∃ k, T = .int k) ∨ ∃ p, T = .ptr p := by
    cases T <;> simp_all [Ty.value]
  have hld' : st.load b o T = some v ∧ n = 32 := by
    rcases hty with ⟨k, rfl⟩ | ⟨p, rfl⟩
    · have := hld
      simp only [H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at this
      obtain ⟨v₀, h₀, rfl, rfl⟩ := this
      exact ⟨h₀, rfl⟩
    · have := hld
      simp only [H.State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at this
      obtain ⟨v₀, h₀, rfl, rfl⟩ := this
      exact ⟨h₀, rfl⟩
  obtain ⟨hld₁, rfl⟩ := hld'
  have hsc : v.isScalar = true := H.Val.isScalar_of_fits (H.State.load_fits st hty hld₁)
  have hl1 : v.leaves = [v] := H.Val.leaves_scalar hsc
  refine ⟨by simp, by simp [hl1], fun i l u hi hu => ?_⟩
  rw [hl1] at hu
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hu
    subst hi; subst hu
    simpa using hld₁
  | succ i => simp at hi

/-- The loads of the fields one after the other, from the offset where the previous ended: leaf `i`
    of the aggregate is a load of the leaf's type at `o + 32 i`. -/
theorem loadTy_foldl {fuel : Nat}
    (ih : ∀ (o : Nat) (T : Ty) (ls : List Leaf) (v : H.Val) (n : Nat),
      aggLeaves structs fuel T = some ls → st.loadTy structs b fuel o T = some (v, n) →
      n = 32 * ls.length ∧ v.leaves.length = ls.length ∧
        ∀ (i : Nat) (l : Leaf) (u : H.Val), ls[i]? = some l → v.leaves[i]? = some u →
          st.load b (o + 32 * i) l.ty = some u) (o : Nat) :
    ∀ (fs : List Ty) (n0 : Nat) (lss : List (List Leaf)) (accVs : List H.Val) (accN : Nat)
      (lsAcc : List Leaf) (vs : List H.Val) (n : Nat),
      ((fs.zipIdx n0).mapM fun (F, i) =>
        (aggLeaves structs fuel F).map fun (ls : List Leaf) =>
          ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)) = some lss →
      accN = 32 * lsAcc.length → (H.Val.leavesAll accVs).length = lsAcc.length →
      (∀ (i : Nat) (l : Leaf) (u : H.Val), lsAcc[i]? = some l →
        (H.Val.leavesAll accVs)[i]? = some u → st.load b (o + 32 * i) l.ty = some u) →
      fs.foldlM (fun (acc : List H.Val × Nat) t => do
          let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (accVs, accN) = some (vs, n) →
      n = 32 * (lsAcc ++ lss.flatten).length ∧
        (H.Val.leavesAll vs).length = (lsAcc ++ lss.flatten).length ∧
        ∀ (i : Nat) (l : Leaf) (u : H.Val), (lsAcc ++ lss.flatten)[i]? = some l →
          (H.Val.leavesAll vs)[i]? = some u → st.load b (o + 32 * i) l.ty = some u
  | [], n0, lss, accVs, accN, lsAcc, vs, n, hm, h1, h2, h3, hf => by
    simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  | F :: fs, n0, lss, accVs, accN, lsAcc, vs, n, hm, h1, h2, h3, hf => by
    rw [List.zipIdx_cons] at hm
    obtain ⟨l₁, lss', hl, hr, rfl⟩ := (mapM_cons_some _ _ _ _).mp hm
    obtain ⟨lsF, hlsF, rfl⟩ := Option.map_eq_some_iff.mp hl
    simp only [List.foldlM_cons] at hf
    obtain ⟨⟨v₁, m₁⟩, hv₁, hrest⟩ : ∃ r : H.Val × Nat,
        st.loadTy structs b fuel (o + accN) F = some r ∧
        fs.foldlM (fun (acc : List H.Val × Nat) t => do
          let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
          return (acc.1 ++ [v], acc.2 + m)) (accVs ++ [r.1], accN + r.2) = some (vs, n) := by
      cases hlt : st.loadTy structs b fuel (o + accN) F with
      | none => simp [hlt] at hf
      | some r => exact ⟨r, rfl, by simpa [hlt] using hf⟩
    obtain ⟨hm₁, hlen₁, hleaf₁⟩ := ih (o + accN) F lsF v₁ m₁ hlsF hv₁
    have hlen : (lsF.map fun (l : Leaf) => Leaf.mk (n0 :: l.path) l.ty).length = lsF.length := by
      simp
    have := loadTy_foldl ih o fs (n0 + 1) lss' (accVs ++ [v₁]) (accN + m₁)
      (lsAcc ++ lsF.map fun (l : Leaf) => Leaf.mk (n0 :: l.path) l.ty) vs n hr
      (by rw [List.length_append, hlen, hm₁, h1]; omega)
      (by
        simp only [H.Val.leavesAll_append, H.Val.leavesAll, List.append_nil, List.length_append,
          hlen, h2, hlen₁])
      (by
        intro i l u hi hu
        simp only [H.Val.leavesAll_append, H.Val.leavesAll, List.append_nil] at hu
        by_cases hlt : i < lsAcc.length
        · rw [List.getElem?_append_left hlt] at hi
          rw [List.getElem?_append_left (by omega)] at hu
          exact h3 i l u hi hu
        · rw [List.getElem?_append_right (by omega)] at hi
          rw [List.getElem?_append_right (by omega)] at hu
          obtain ⟨lF, hlF, hty⟩ : ∃ lF, lsF[i - lsAcc.length]? = some lF ∧ l.ty = lF.ty := by
            simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
            obtain ⟨lF, hlF, rfl⟩ := hi
            exact ⟨lF, hlF, rfl⟩
          have := hleaf₁ (i - lsAcc.length) lF u hlF (by rw [← h2]; exact hu)
          rw [hty]
          have hi' : o + accN + 32 * (i - lsAcc.length) = o + 32 * i := by
            rw [h1]; omega
          rw [← hi']
          exact this)
      (by simpa using hrest)
    obtain ⟨hn, hvl, hld⟩ := this
    refine ⟨by simpa [List.append_assoc] using hn, by simpa [List.append_assoc] using hvl, ?_⟩
    intro i l u hi hu
    exact hld i l u (by simpa [List.append_assoc] using hi) hu

/-- A typed load of a struct or array is the loads of its fields one after the other. -/
theorem loadTy_fields {fuel o : Nat} {T : Ty} {fs : List Ty} {v : H.Val} {n : Nat}
    (hft : T.fieldTys structs = some fs) (hi : ∀ k, T ≠ .int k) (hp : ∀ p, T ≠ .ptr p)
    (hld : st.loadTy structs b (fuel + 1) o T = some (v, n)) :
    ∃ vs, fs.foldlM (fun (acc : List H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) = some (vs, n) ∧ v = .agg vs := by
  have key : ∀ (hh : ∃ r : List H.Val × Nat, fs.foldlM (fun (acc : List H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) = some r) , True := fun _ => trivial
  have hgen : ∀ (r : Option (List H.Val × Nat)),
      (fs.foldlM (fun (acc : List H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) = r) →
      ((r.bind fun x => some (H.Val.agg x.1, x.2)) = some (v, n)) →
      ∃ vs, fs.foldlM (fun (acc : List H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) ([], 0) = some (vs, n) ∧ v = .agg vs := by
    intro r hr hb
    cases r with
    | none => simp at hb
    | some x =>
      obtain ⟨vs, n'⟩ := x
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨hv, hn⟩ := hb
      subst hv; subst hn
      exact ⟨vs, hr, rfl⟩
  cases T with
  | int k => exact absurd rfl (hi k)
  | ptr p => exact absurd rfl (hp p)
  | unit => simp [Ty.fieldTys] at hft
  | objRef x => simp [Ty.fieldTys] at hft
  | constRef x => simp [Ty.fieldTys] at hft
  | enum x => simp [Ty.fieldTys] at hft
  | struct nm =>
    simp only [H.State.loadTy, hft] at hld
    exact hgen _ rfl hld
  | array e k =>
    simp only [H.State.loadTy, hft] at hld
    exact hgen _ rfl hld

/-- The leaves of a typed load: each is the load of the leaf's type at `o + 32 i`. -/
theorem loadTy_leaf : ∀ (fuel o : Nat) (T : Ty) (ls : List Leaf) (v : H.Val) (n : Nat),
    aggLeaves structs fuel T = some ls → st.loadTy structs b fuel o T = some (v, n) →
    n = 32 * ls.length ∧ v.leaves.length = ls.length ∧
      ∀ (i : Nat) (l : Leaf) (u : H.Val), ls[i]? = some l → v.leaves[i]? = some u →
        st.load b (o + 32 * i) l.ty = some u := by
  intro fuel
  induction fuel with
  | zero =>
    intro o T ls v n hl hld
    by_cases hv : Ty.value T = true
    · exact loadTy_leaf_value st b hv hl hld
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hf, -⟩ := aggLeaves_agg hl hv'
      omega
  | succ fuel ih =>
    intro o T ls v n hl hld
    by_cases hv : Ty.value T = true
    · exact loadTy_leaf_value st b hv hl hld
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hf, hft, hm, rfl⟩ := aggLeaves_agg hl hv'
      have hfu : fuel' = fuel := by omega
      subst hfu
      have hnot : (∀ k, T ≠ .int k) ∧ (∀ p, T ≠ .ptr p) := by
        refine ⟨fun k hk => ?_, fun p hp => ?_⟩
        · rw [hk] at hft; simp [Ty.fieldTys] at hft
        · rw [hp] at hft; simp [Ty.fieldTys] at hft
      obtain ⟨vs, hfold, rfl⟩ := loadTy_fields st b hft hnot.1 hnot.2 hld
      obtain ⟨hn, hvl, hld'⟩ := loadTy_foldl st b ih o fs 0 lss [] 0 [] vs n hm rfl (by simp [H.Val.leavesAll])
        (fun i l u hi => by simp at hi) hfold
      refine ⟨by simpa using hn, by simpa [H.Val.leaves_agg] using hvl, fun i l u hi hu => ?_⟩
      exact hld' i l u (by simpa using hi) (by simpa [H.Val.leaves_agg] using hu)

end loadTy

end Fe.Sonatina.Stage3.Place.MemLeg
