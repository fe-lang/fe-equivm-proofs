import Fe.Sonatina.Stage3.Steps.ExpandAbi
import Fe.Sonatina.Stage3.Steps.MemLegLeaves

/-!
# The leaves of an aggregate, by path (`s3/s5`)

What the aggregate ABI expansion needs of the runtime leaves of values (`Val.leaves`, `aggLeaves`):

* `valAtPath v path` follows the field indices of a leaf's path; `leaves_valAtPath`: for a value that
  fits an aggregate type, following the path of each leaf of the type gives the value's leaves in order.
* `leaves_inj`: two values that fit a type of H's values and have the same leaves are equal (stated
  with a rest, so that fields are peeled off one at a time).
* `zeroOf` of an aggregate has the zero of each field at its place.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.MemLeg (Leaf aggLeaves aggLeaves_value aggLeaves_agg)

/-- The value at the end of a path of field indices. -/
def valAtPath : H.Val → List Nat → Option H.Val
  | v, [] => some v
  | .agg fs, i :: p => (fs[i]?).bind fun w => valAtPath w p
  | _, _ :: _ => none

@[simp] theorem valAtPath_nil (v : H.Val) : valAtPath v [] = some v := by
  cases v <;> rfl

theorem valAtPath_agg_cons (fs : List H.Val) (i : Nat) (p : List Nat) :
    valAtPath (.agg fs) (i :: p) = (fs[i]?).bind fun w => valAtPath w p := rfl

theorem mapM_congr_some {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

theorem mapM_append_some {α β : Type} (f : α → Option β) (l₁ l₂ : List α) {r₁ r₂ : List β}
    (h₁ : l₁.mapM f = some r₁) (h₂ : l₂.mapM f = some r₂) : (l₁ ++ l₂).mapM f = some (r₁ ++ r₂) := by
  induction l₁ generalizing r₁ with
  | nil => simp only [List.mapM_nil, pure, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | cons a l ih =>
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r₁).mp h₁
    exact (MemLeg.mapM_cons_some f a (l ++ l₂) _).mpr ⟨b, bs ++ r₂, hb, ih hl, rfl⟩

theorem mapM_some_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      r.length = l.length ∧ ∀ {i : Nat} {a : α}, l[i]? = some a → ∃ b, r[i]? = some b ∧ f a = some b
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun {i a} ha => by simp at ha⟩
  | a :: l, r, h => by
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r).mp h
    obtain ⟨hlen, hget⟩ := mapM_some_getElem hl
    refine ⟨by simp [hlen], fun {i a'} ha' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha'
      subst ha'
      exact ⟨b, by simp, hb⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha'
      obtain ⟨b', hb', hf⟩ := hget ha'
      exact ⟨b', by simpa using hb', hf⟩

theorem mapM_append_inv {α β : Type} {f : α → Option β} {l₁ l₂ : List α} {r : List β}
    (h : (l₁ ++ l₂).mapM f = some r) :
    ∃ r₁ r₂, l₁.mapM f = some r₁ ∧ l₂.mapM f = some r₂ ∧ r = r₁ ++ r₂ := by
  induction l₁ generalizing r with
  | nil => exact ⟨[], r, rfl, by simpa using h, rfl⟩
  | cons a l ih =>
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a (l ++ l₂) r).mp h
    obtain ⟨r₁, r₂, h₁, h₂, rfl⟩ := ih hl
    exact ⟨b :: r₁, r₂, (MemLeg.mapM_cons_some f a l _).mpr ⟨b, r₁, hb, h₁, rfl⟩, h₂, rfl⟩

theorem mapM_drop {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} (n : Nat), l.mapM f = some r → (l.drop n).mapM f = some (r.drop n)
  | [], r, n, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | a :: l, r, 0, h => by simpa using h
  | a :: l, r, n + 1, h => by
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r).mp h
    simpa using mapM_drop n hl

theorem mapM_take {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} (n : Nat), l.mapM f = some r → (l.take n).mapM f = some (r.take n)
  | [], r, n, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | a :: l, r, 0, h => by simp
  | a :: l, r, n + 1, h => by
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r).mp h
    simp only [List.take_succ_cons]
    exact (MemLeg.mapM_cons_some f a (l.take n) _).mpr ⟨b, bs.take n, hb, mapM_take n hl, rfl⟩

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ a ∈ l, f a = some y
  | [], r, h, y, hy => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp at hy
  | a :: l, r, h, y, hy => by
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r).mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨a', ha', hf⟩ := mapM_mem hl y hy
      exact ⟨a', List.mem_cons_of_mem _ ha', hf⟩

/-- An aggregate type's leaves are at nonempty paths. -/
theorem aggLeaves_path_ne {structs : List (String × List Ty)} {fuel : Nat} {T : Ty}
    {ls : List MemLeg.Leaf} (hv : Ty.value T = false) (h : aggLeaves structs fuel T = some ls) :
    ∀ l ∈ ls, l.path ≠ [] := by
  intro l hl
  unfold aggLeaves at h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  cases fuel with
  | zero => simp at h
  | succ fuel =>
    simp only at h
    cases hf : T.fieldTys structs with
    | none => simp [hf] at h
    | some fs =>
      simp only [hf] at h
      obtain ⟨lss, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨L, hL, hlL⟩ := List.mem_flatten.mp hl
      obtain ⟨⟨F, i⟩, -, hFi⟩ := mapM_mem hm L hL
      obtain ⟨ls', -, rfl⟩ := Option.map_eq_some_iff.mp hFi
      obtain ⟨l', -, rfl⟩ := List.mem_map.mp hlL
      simp

theorem expandTy_agg {structs : List (String × List Ty)} {T : Ty} {ls : List MemLeg.Leaf}
    (h : ExpandAbi.expandTy structs T = some ls) (hv : Ty.value T = false) :
    aggLeaves structs sizeFuel T = some ls := by
  unfold ExpandAbi.expandTy at h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases hl : aggLeaves structs sizeFuel T with
    | none => simp [hl] at h
    | some ls' =>
      simp only [hl] at h
      split at h <;> simp_all
  · cases h

theorem expandTy_hType {structs : List (String × List Ty)} {T : Ty} {ls : List MemLeg.Leaf}
    (h : ExpandAbi.expandTy structs T = some ls) (hv : Ty.value T = false) :
    Ty.hType structs sizeFuel T = true := by
  unfold ExpandAbi.expandTy at h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hh : Ty.hType structs sizeFuel T = true
  · exact hh
  · simp [hh] at h

mutual
theorem Val.leaves_scalar_all : ∀ (v : H.Val), ∀ w ∈ v.leaves, w.isScalar = true
  | .int b x, w, hw => by simp [H.Val.leaves] at hw; subst hw; rfl
  | .ptr b o, w, hw => by simp [H.Val.leaves] at hw; subst hw; rfl
  | .cref _ g p, w, hw => by simp [H.Val.leaves] at hw
  | .agg fs, w, hw => by
    simp only [H.Val.leaves] at hw
    exact Val.leavesAll_scalar_all fs w hw

theorem Val.leavesAll_scalar_all : ∀ (vs : List H.Val), ∀ w ∈ H.Val.leavesAll vs, w.isScalar = true
  | [], w, hw => by simp [H.Val.leavesAll] at hw
  | v :: vs, w, hw => by
    simp only [H.Val.leavesAll, List.mem_append] at hw
    rcases hw with h | h
    · exact Val.leaves_scalar_all v w h
    · exact Val.leavesAll_scalar_all vs w h
end

/-! ## Leaves by path -/

theorem fitsEach_getElem {structs : List (String × List Ty)} :
    ∀ {fs : List H.Val} {tys : List Ty}, H.Val.fitsEach structs fs tys = true →
      ∀ {i : Nat} {w : H.Val} {F : Ty}, fs[i]? = some w → tys[i]? = some F →
        w.fitsIn structs F = true
  | [], [], _, _, _, _, hw, _ => by simp at hw
  | v :: fs, t :: ts, h, i, w, F, hw, hF => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw hF
      subst hw; subst hF; exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hw hF
      exact fitsEach_getElem h.2 hw hF
  | [], _ :: _, h, _, _, _, _, _ => by simp [H.Val.fitsEach] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [H.Val.fitsEach] at h

theorem mapM_prefix (fsAll : List H.Val) (n : Nat) (a : H.Val) (hn : fsAll[n]? = some a) :
    ∀ (ls : List Leaf), (ls.map fun (l : Leaf) => Leaf.mk (n :: l.path) l.ty).mapM
      (fun l => valAtPath (.agg fsAll) l.path) = ls.mapM (fun l => valAtPath a l.path)
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, List.mapM_cons]
    rw [show valAtPath (.agg fsAll) (n :: l.path) = valAtPath a l.path by
      rw [valAtPath_agg_cons, hn]; rfl, mapM_prefix fsAll n a hn ls]

theorem fields_valAtPath (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (T : Ty) (v : H.Val) (ls : List Leaf), v.fitsIn structs T = true →
      aggLeaves structs fuel T = some ls → ls.mapM (fun l => valAtPath v l.path) = some v.leaves) :
    ∀ (tys : List Ty) (fsAll fs : List H.Val) (n : Nat) (lss : List (List Leaf)),
      fsAll.drop n = fs → H.Val.fitsEach structs fs tys = true →
      ((tys.zipIdx n).mapM fun (F, i) => (aggLeaves structs fuel F).map fun (ls : List Leaf) =>
        ls.map fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty) = some lss →
      (lss.flatten).mapM (fun l => valAtPath (.agg fsAll) l.path) = some (H.Val.leavesAll fs)
  | [], fsAll, fs, n, lss, hd, hf, hm => by
    cases fs with
    | cons v fs => simp [H.Val.fitsEach] at hf
    | nil =>
      simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      subst hm
      simp [H.Val.leavesAll]
  | F :: tys, fsAll, fs, n, lss, hd, hf, hm => by
    cases fs with
    | nil => simp [H.Val.fitsEach] at hf
    | cons a fs' =>
      simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
      rw [List.zipIdx_cons] at hm
      obtain ⟨ls₁, lss₂, hl, hr, rfl⟩ := (MemLeg.mapM_cons_some _ _ _ _).mp hm
      obtain ⟨ls₀, hls₀, rfl⟩ := Option.map_eq_some_iff.mp hl
      have hn : fsAll[n]? = some a := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      have hd' : fsAll.drop (n + 1) = fs' := by
        rw [← List.drop_drop, hd]; rfl
      have h1 := ih F a ls₀ hf.1 hls₀
      have h2 := fields_valAtPath structs fuel ih tys fsAll fs' (n + 1) lss₂ hd' hf.2 hr
      have h1' : (ls₀.map fun (l : Leaf) => Leaf.mk (n :: l.path) l.ty).mapM
          (fun l => valAtPath (.agg fsAll) l.path) = some a.leaves := by
        rw [mapM_prefix fsAll n a hn ls₀]; exact h1
      simp only [List.flatten_cons, H.Val.leavesAll]
      exact mapM_append_some _ _ _ h1' h2

theorem fitsIn_scalar_fieldTys {structs : List (String × List Ty)} {v : H.Val} {T : Ty}
    {tys : List Ty} (hs : v.isScalar = true) (hft : T.fieldTys structs = some tys) :
    v.fitsIn structs T = false := by
  cases v <;> cases T <;> simp_all [H.Val.fitsIn, Ty.fieldTys, H.Val.isScalar]

theorem fitsIn_cref_fieldTys {structs : List (String × List Ty)} {t : Ty} {g : String} {p : List Nat}
    {T : Ty} {tys : List Ty} (hft : T.fieldTys structs = some tys) :
    (H.Val.cref t g p).fitsIn structs T = false := by
  cases T <;> simp_all [H.Val.fitsIn, Ty.fieldTys]

/-- A value that fits an aggregate type: following the path of each leaf of the type gives the
    value's leaves, in order. -/
theorem leaves_valAtPath (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty) (v : H.Val) (ls : List Leaf), v.fitsIn structs T = true →
      aggLeaves structs fuel T = some ls → ls.mapM (fun l => valAtPath v l.path) = some v.leaves := by
  intro fuel
  induction fuel with
  | zero =>
    intro T v ls hf hl
    by_cases hv : Ty.value T = true
    · rw [MemLeg.aggLeaves_value hv] at hl
      cases hl
      have hfit : v.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v]; exact hf
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits hfit)]
      simp [valAtPath]
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hfuel, -⟩ := aggLeaves_agg hl hv'
      omega
  | succ n ih =>
    intro T v ls hf hl
    by_cases hv : Ty.value T = true
    · rw [MemLeg.aggLeaves_value hv] at hl
      cases hl
      have hfit : v.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v]; exact hf
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits hfit)]
      simp [valAtPath]
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', tys, lss, hfuel, hft, hm, rfl⟩ := aggLeaves_agg hl hv'
      obtain rfl : fuel' = n := by omega
      cases v with
      | int b x => rw [fitsIn_scalar_fieldTys (by rfl) hft] at hf; cases hf
      | ptr b o => rw [fitsIn_scalar_fieldTys (by rfl) hft] at hf; cases hf
      | cref _ g p => rw [fitsIn_cref_fieldTys hft] at hf; cases hf
      | agg fs =>
        rw [H.Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hft)] at hf
        simp only [hft] at hf
        have := fields_valAtPath structs fuel' ih tys fs fs 0 lss (by simp) hf hm
        simpa [H.Val.leaves_agg] using this

/-! ## Values with the same leaves -/

theorem hType_fields {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {tys : List Ty}
    (h : Ty.hType structs (fuel + 1) T = true) (hft : T.fieldTys structs = some tys) :
    ∀ t ∈ tys, Ty.hType structs fuel t = true := by
  cases T with
  | struct name =>
    simp only [Ty.fieldTys] at hft
    simp only [Ty.hType, hft, List.all_eq_true] at h
    exact h
  | array elem len =>
    simp only [Ty.fieldTys, Option.some.injEq] at hft
    subst hft
    simp only [Ty.hType] at h
    intro t ht
    rw [(List.eq_of_mem_replicate ht)]
    exact h
  | int n => simp [Ty.fieldTys] at hft
  | ptr p => simp [Ty.fieldTys] at hft
  | unit => simp [Ty.fieldTys] at hft
  | objRef p => simp [Ty.fieldTys] at hft
  | constRef p => simp [Ty.fieldTys] at hft
  | enum p => simp [Ty.fieldTys] at hft

theorem fields_inj (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (T : Ty) (v₁ v₂ : H.Val) (r₁ r₂ : List H.Val), Ty.hType structs fuel T = true →
      v₁.fitsIn structs T = true → v₂.fitsIn structs T = true →
      v₁.leaves ++ r₁ = v₂.leaves ++ r₂ → v₁ = v₂ ∧ r₁ = r₂) :
    ∀ (tys : List Ty) (fs₁ fs₂ : List H.Val) (r₁ r₂ : List H.Val),
      (∀ t ∈ tys, Ty.hType structs fuel t = true) →
      H.Val.fitsEach structs fs₁ tys = true → H.Val.fitsEach structs fs₂ tys = true →
      H.Val.leavesAll fs₁ ++ r₁ = H.Val.leavesAll fs₂ ++ r₂ → fs₁ = fs₂ ∧ r₁ = r₂
  | [], fs₁, fs₂, r₁, r₂, _, h₁, h₂, h => by
    cases fs₁ with
    | cons _ _ => simp [H.Val.fitsEach] at h₁
    | nil =>
      cases fs₂ with
      | cons _ _ => simp [H.Val.fitsEach] at h₂
      | nil => simpa [H.Val.leavesAll] using h
  | t :: tys, fs₁, fs₂, r₁, r₂, hT, h₁, h₂, h => by
    cases fs₁ with
    | nil => simp [H.Val.fitsEach] at h₁
    | cons a₁ g₁ =>
      cases fs₂ with
      | nil => simp [H.Val.fitsEach] at h₂
      | cons a₂ g₂ =>
        simp only [H.Val.fitsEach, Bool.and_eq_true] at h₁ h₂
        simp only [H.Val.leavesAll, List.append_assoc] at h
        obtain ⟨ha, hr⟩ := ih t a₁ a₂ _ _ (hT t (List.mem_cons_self ..)) h₁.1 h₂.1 h
        obtain ⟨hg, hr'⟩ := fields_inj structs fuel ih tys g₁ g₂ r₁ r₂
          (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht')) h₁.2 h₂.2 hr
        exact ⟨by rw [ha, hg], hr'⟩

theorem fitsIn_objRef_isScalar {structs : List (String × List Ty)} {v : H.Val} {p : Ty}
    (h : v.fitsIn structs (.objRef p) = true) : v.isScalar = true := by
  cases v with
  | int b x => rfl
  | ptr b o => rfl
  | cref _ g p => simp [H.Val.fitsIn] at h
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at h

/-- Two values that fit a type of H's values and have the same leaves, followed by any rest, are
    equal, and so are the rests. -/
theorem leaves_inj (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty) (v₁ v₂ : H.Val) (r₁ r₂ : List H.Val), Ty.hType structs fuel T = true →
      v₁.fitsIn structs T = true → v₂.fitsIn structs T = true →
      v₁.leaves ++ r₁ = v₂.leaves ++ r₂ → v₁ = v₂ ∧ r₁ = r₂ := by
  intro fuel
  induction fuel with
  | zero =>
    intro T v₁ v₂ r₁ r₂ hT h₁ h₂ h
    cases T with
    | int n =>
      have hv : Ty.value (.int n) = true := by simpa [Ty.value, Ty.hType] using hT
      have f₁ : v₁.fits (.int n) = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₁]; exact h₁
      have f₂ : v₂.fits (.int n) = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₂]; exact h₂
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits f₁), H.Val.leaves_scalar (H.Val.isScalar_of_fits f₂)] at h
      simpa using h
    | ptr p =>
      have hv : Ty.value (.ptr p) = true := rfl
      have f₁ : v₁.fits (.ptr p) = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₁]; exact h₁
      have f₂ : v₂.fits (.ptr p) = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₂]; exact h₂
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits f₁), H.Val.leaves_scalar (H.Val.isScalar_of_fits f₂)] at h
      simpa using h
    | struct _ => simp [Ty.hType] at hT
    | array _ _ => simp [Ty.hType] at hT
    | unit => simp [Ty.hType] at hT
    | objRef _ =>
      rw [H.Val.leaves_scalar (fitsIn_objRef_isScalar h₁),
        H.Val.leaves_scalar (fitsIn_objRef_isScalar h₂)] at h
      simpa using h
    | constRef _ => simp [Ty.hType] at hT
    | enum _ => simp [Ty.hType] at hT
  | succ n ih =>
    intro T v₁ v₂ r₁ r₂ hT h₁ h₂ h
    by_cases hobj : ∃ p, T = .objRef p
    · obtain ⟨p, rfl⟩ := hobj
      rw [H.Val.leaves_scalar (fitsIn_objRef_isScalar h₁),
        H.Val.leaves_scalar (fitsIn_objRef_isScalar h₂)] at h
      simpa using h
    by_cases hv : Ty.value T = true
    · have f₁ : v₁.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₁]; exact h₁
      have f₂ : v₂.fits T = true := by rw [← H.Val.fitsIn_eq_fits_of_value hv v₂]; exact h₂
      rw [H.Val.leaves_scalar (H.Val.isScalar_of_fits f₁), H.Val.leaves_scalar (H.Val.isScalar_of_fits f₂)] at h
      simpa using h
    · obtain ⟨tys, hft⟩ : ∃ tys, T.fieldTys structs = some tys := by
        cases T with
        | struct name =>
          simp only [Ty.hType] at hT
          cases hl : structs.lookup name with
          | none => simp [hl] at hT
          | some tys => exact ⟨tys, by simp [Ty.fieldTys, hl]⟩
        | array elem len => exact ⟨_, rfl⟩
        | int _ => simp_all [Ty.value, Ty.hType]
        | ptr _ => simp_all [Ty.value]
        | unit => simp [Ty.hType] at hT
        | objRef p => exact (hobj ⟨p, rfl⟩).elim
        | constRef _ => simp [Ty.hType] at hT
        | enum _ => simp [Ty.hType] at hT
      cases v₁ with
      | int b x => rw [fitsIn_scalar_fieldTys (by rfl) hft] at h₁; cases h₁
      | ptr b o => rw [fitsIn_scalar_fieldTys (by rfl) hft] at h₁; cases h₁
      | cref _ g p => rw [fitsIn_cref_fieldTys hft] at h₁; cases h₁
      | agg fs₁ =>
        cases v₂ with
        | int b x => rw [fitsIn_scalar_fieldTys (by rfl) hft] at h₂; cases h₂
        | ptr b o => rw [fitsIn_scalar_fieldTys (by rfl) hft] at h₂; cases h₂
        | cref _ g p => rw [fitsIn_cref_fieldTys hft] at h₂; cases h₂
        | agg fs₂ =>
          rw [H.Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hft)] at h₁ h₂
          simp only [hft] at h₁ h₂
          simp only [H.Val.leaves_agg] at h
          obtain ⟨hfs, hr⟩ := fields_inj structs n (fun T v₁ v₂ r₁ r₂ => ih T v₁ v₂ r₁ r₂) tys fs₁ fs₂ r₁ r₂
            (hType_fields hT hft) h₁ h₂ h
          exact ⟨by rw [hfs], hr⟩

theorem leaves_inj' (structs : List (String × List Ty)) {fuel : Nat} {T : Ty} {v₁ v₂ : H.Val}
    (hT : Ty.hType structs fuel T = true) (h₁ : v₁.fitsIn structs T = true)
    (h₂ : v₂.fitsIn structs T = true) (h : v₁.leaves = v₂.leaves) : v₁ = v₂ :=
  (leaves_inj structs fuel T v₁ v₂ [] [] hT h₁ h₂ (by simpa using h)).1

/-! ## The zero of an aggregate -/

/-- A zero of an aggregate type has the zero of each field at its place. -/
theorem zeroOf_field {structs : List (String × List Ty)} {fuel : Nat} {F : Ty} {z : H.Val}
    {tys : List Ty} (hz : H.Val.zeroOf structs fuel F = some z) (hft : F.fieldTys structs = some tys)
    {i : Nat} {t : Ty} (ht : tys[i]? = some t) :
    ∃ fuel' fs w, fuel = fuel' + 1 ∧ z = .agg fs ∧ fs[i]? = some w ∧
      H.Val.zeroOf structs fuel' t = some w := by
  cases F with
  | struct name =>
    cases fuel with
    | zero => simp [H.Val.zeroOf] at hz
    | succ fuel' =>
      simp only [Ty.fieldTys] at hft
      have hz' : (do let zs ← tys.mapM (fun t => H.Val.zeroOf structs fuel' t); pure (H.Val.agg zs)) =
          some z := by
        simpa [H.Val.zeroOf, hft] using hz
      cases hm : tys.mapM (fun t => H.Val.zeroOf structs fuel' t) with
      | none => rw [hm] at hz'; simp at hz'
      | some zs =>
        rw [hm] at hz'
        have hz'' : H.Val.agg zs = z := by simpa using hz'
        subst hz''
        obtain ⟨-, hget⟩ := mapM_some_getElem hm
        obtain ⟨w, hw, hzw⟩ := hget ht
        exact ⟨fuel', zs, w, rfl, rfl, hw, hzw⟩
  | array elem len =>
    cases fuel with
    | zero => simp [H.Val.zeroOf] at hz
    | succ fuel' =>
      simp only [Ty.fieldTys, Option.some.injEq] at hft
      subst hft
      have ht' : (if i < len then some elem else none) = some t := by
        rw [← List.getElem?_replicate (n := len) (a := elem) (i := i)]; exact ht
      have hi : i < len := by
        by_contra hh; simp [hh] at ht'
      simp only [hi, ↓reduceIte] at ht'
      obtain rfl : elem = t := Option.some.inj ht'

      cases he : H.Val.zeroOf structs fuel' elem with
      | none => simp [H.Val.zeroOf, he] at hz
      | some ze =>
        have hz' : H.Val.agg (List.replicate len ze) = z := by simpa [H.Val.zeroOf, he] using hz
        subst hz'
        exact ⟨fuel', List.replicate len ze, ze, rfl, rfl, by simp [hi], he⟩
  | _ => simp [Ty.fieldTys] at hft

end Fe.Sonatina.Stage3.Place.ExpandAbi
