import Fe.Sonatina.Stage3.Steps.Inline

/-!
# Facts about the inliner's checker: the id maps, `Except` lists, freshness (`s4/inline`)

- `mapE_ok`: what `mapE` gives, element by element.
- The runs of a witness, checked by `runsFresh`: `runMap` is injective and its targets are fresh and distinct
  (`runMap_inj`, `runMap_lo`); `runPairs` holds each pair `runMap` gives, and its targets are distinct
  (`runPairs_of_runMap`, `runPairs_nodup`).
- `nextVal`, `nextBlock`: above every id the function mentions.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open OptFacts (IdRun InlineSite InlineShape)

/-! ## `Except` lists -/

theorem mapE_ok {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {bs : List β}, mapE l f = .ok bs → List.Forall₂ (fun a b => f a = .ok b) l bs
  | [], bs, h => by
    simp only [mapE, pure, Except.pure] at h
    cases h; exact .nil
  | a :: l, bs, h => by
    rcases ha : f a with e | b
    · have h' : (Except.error e : Except String (List β)) = Except.ok bs := by
        simp only [mapE, ha] at h; exact h
      cases h'
    rcases hl : mapE l f with e | bs'
    · have h' : (Except.error e : Except String (List β)) = Except.ok bs := by
        simp only [mapE, ha, hl] at h; exact h
      cases h'
    have h' : (Except.ok (b :: bs') : Except String (List β)) = Except.ok bs := by
      simp only [mapE, ha, hl] at h; exact h
    cases h'
    exact .cons ha (mapE_ok hl)

/-! ## Runs -/

/-- The interval of targets of a run. -/
def _root_.Fe.Sonatina.Stage3.Place.OptFacts.IdRun.Dst (r : IdRun) (y : Nat) : Prop := r.dst ≤ y ∧ y < r.dst + r.len

theorem runMap_some {rs : List IdRun} {x y : Nat} (h : runMap rs x = some y) :
    ∃ r ∈ rs, r.src ≤ x ∧ x < r.src + r.len ∧ y = r.dst + (x - r.src) := by
  unfold runMap at h
  obtain ⟨r, hr, hy⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨r, hr, ?_⟩
  by_cases hc : (r.src ≤ x && x < r.src + r.len) = true
  · simp only [hc, ite_true, Option.some.injEq] at hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, hy.symm⟩
  · simp only [hc] at hy; cases hy

/-- Each run's targets are at least `lo`, and lie before the later runs' targets. -/
theorem runsFresh_spec : ∀ {lo : Nat} {rs : List IdRun}, runsFresh lo rs = true →
    (∀ r ∈ rs, lo ≤ r.dst) ∧ rs.Pairwise (fun r₁ r₂ => r₁.dst + r₁.len ≤ r₂.dst)
  | _, [], _ => ⟨(fun _ h => nomatch h), .nil⟩
  | lo, r :: rs, h => by
    simp only [runsFresh, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, h₂⟩ := runsFresh_spec h.2
    refine ⟨fun r' hr' => ?_, .cons (fun r' hr' => h₁ r' hr') h₂⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h.1
    · have := h₁ r' hr'; omega

/-- Two runs whose target intervals meet are one. -/
theorem runsFresh_dst_eq : ∀ {lo : Nat} {rs : List IdRun}, runsFresh lo rs = true → ∀ {r₁ r₂ : IdRun}, r₁ ∈ rs →
    r₂ ∈ rs → ∀ {y : Nat}, r₁.Dst y → r₂.Dst y → r₁ = r₂
  | _, [], _, _, _, h₁, _, _, _, _ => nomatch h₁
  | _, r :: rs, h, r₁, r₂, h₁, h₂, _, hy₁, hy₂ => by
    have hr : runsFresh (r.dst + r.len) rs = true := by
      simp only [runsFresh, Bool.and_eq_true] at h; exact h.2
    have hlo := (runsFresh_spec hr).1
    rcases List.mem_cons.mp h₁ with e₁ | m₁ <;> rcases List.mem_cons.mp h₂ with e₂ | m₂
    · rw [e₁, e₂]
    · subst e₁; have := hlo r₂ m₂; unfold IdRun.Dst at hy₁ hy₂; omega
    · subst e₂; have := hlo r₁ m₁; unfold IdRun.Dst at hy₁ hy₂; omega
    · exact runsFresh_dst_eq hr m₁ m₂ hy₁ hy₂

theorem runMap_dst {rs : List IdRun} {x y : Nat} (h : runMap rs x = some y) : ∃ r ∈ rs, r.Dst y := by
  obtain ⟨r, hr, h₁, h₂, rfl⟩ := runMap_some h
  exact ⟨r, hr, by unfold IdRun.Dst; omega⟩

/-- A target is at least the bound `runsFresh` was given. -/
theorem runMap_lo {lo : Nat} {rs : List IdRun} (hf : runsFresh lo rs = true) {x y : Nat}
    (h : runMap rs x = some y) : lo ≤ y := by
  obtain ⟨r, hr, h₁, -⟩ := runMap_dst h
  have := (runsFresh_spec hf).1 r hr
  omega

/-- The runs map distinct ids to distinct targets. -/
theorem runMap_inj {lo : Nat} {rs : List IdRun} (hf : runsFresh lo rs = true) {x x' y : Nat}
    (h : runMap rs x = some y) (h' : runMap rs x' = some y) : x = x' := by
  obtain ⟨r, hr, h₁, h₂, rfl⟩ := runMap_some h
  obtain ⟨r', hr', h₁', h₂', he⟩ := runMap_some h'
  obtain rfl : r = r' := runsFresh_dst_eq hf hr hr' (y := r.dst + (x - r.src)) (by unfold IdRun.Dst; omega)
    (by unfold IdRun.Dst; omega)
  omega

theorem inDst_of_dst {rs : List IdRun} {r : IdRun} (hr : r ∈ rs) {y : Nat} (hy : r.Dst y) : inDst rs y = true :=
  List.any_eq_true.mpr ⟨r, hr, by unfold IdRun.Dst at hy; simp [hy.1, hy.2]⟩

/-- A target of the runs is not an id `inDst` says is no target. -/
theorem runMap_ne_of_inDst {rs : List IdRun} {x y z : Nat} (h : runMap rs x = some y) (hz : inDst rs z = false) :
    y ≠ z := by
  rintro rfl
  obtain ⟨r, hr, hy⟩ := runMap_dst h
  rw [inDst_of_dst hr hy] at hz
  cases hz

theorem mem_runPairs {rs : List IdRun} {x y : Nat} :
    (x, y) ∈ runPairs rs ↔ ∃ r ∈ rs, ∃ i < r.len, x = r.src + i ∧ y = r.dst + i := by
  simp only [runPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, i, hi, rfl, rfl⟩; exact ⟨r, hr, i, hi, rfl, rfl⟩
  · rintro ⟨r, hr, i, hi, rfl, rfl⟩; exact ⟨r, hr, i, hi, rfl, rfl⟩

theorem runPairs_of_runMap {rs : List IdRun} {x y : Nat} (h : runMap rs x = some y) : (x, y) ∈ runPairs rs := by
  obtain ⟨r, hr, h₁, h₂, rfl⟩ := runMap_some h
  exact mem_runPairs.mpr ⟨r, hr, x - r.src, by omega, by omega, rfl⟩

theorem runPairs_dst {rs : List IdRun} {x y : Nat} (h : (x, y) ∈ runPairs rs) : ∃ r ∈ rs, r.Dst y := by
  obtain ⟨r, hr, i, hi, -, rfl⟩ := mem_runPairs.mp h
  exact ⟨r, hr, by unfold IdRun.Dst; omega⟩

theorem runPairs_lo {lo : Nat} {rs : List IdRun} (hf : runsFresh lo rs = true) {x y : Nat}
    (h : (x, y) ∈ runPairs rs) : lo ≤ y := by
  obtain ⟨r, hr, h₁, -⟩ := runPairs_dst h
  have := (runsFresh_spec hf).1 r hr
  omega

theorem range_map_add_nodup (a n : Nat) : ((List.range n).map (a + ·)).Nodup :=
  (List.nodup_range).map (fun _ _ h => Nat.add_left_cancel h)

theorem runPairs_cons (r : IdRun) (rs : List IdRun) :
    runPairs (r :: rs) = (List.range r.len).map (fun i => (r.src + i, r.dst + i)) ++ runPairs rs := by
  simp [runPairs, List.flatMap_cons]

/-- The targets of the pairs are distinct. -/
theorem runPairs_nodup : ∀ {lo : Nat} {rs : List IdRun}, runsFresh lo rs = true → ((runPairs rs).map (·.2)).Nodup
  | _, [], _ => List.nodup_nil
  | lo, r :: rs, h => by
    have hr : runsFresh (r.dst + r.len) rs = true := by
      simp only [runsFresh, Bool.and_eq_true] at h; exact h.2
    rw [runPairs_cons, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨?_, runPairs_nodup hr, fun y hy z hz => ?_⟩
    · have : (List.range r.len).map ((fun p : Nat × Nat => p.2) ∘ fun i => (r.src + i, r.dst + i)) =
          (List.range r.len).map (r.dst + ·) := by simp [Function.comp_def]
      rw [this]; exact range_map_add_nodup _ _
    · rintro rfl
      simp only [List.mem_map, List.mem_range, Function.comp_apply] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      obtain ⟨⟨x, y⟩, hxy, hy⟩ := List.mem_map.mp hz
      simp only at hy
      subst hy
      have := runPairs_lo hr hxy
      omega

/-! ## Freshness -/

theorem foldl_max_succ : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl (fun m x => max m (x + 1)) m ∧
    ∀ x ∈ l, x < l.foldl (fun m x => max m (x + 1)) m
  | [], m => ⟨le_refl m, fun _ h => nomatch h⟩
  | y :: l, m => by
    obtain ⟨h₁, h₂⟩ := foldl_max_succ l (max m (y + 1))
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h₂ x hx

theorem lt_nextVal {f : HFunc} {x : Nat} (h : x ∈ f.ids) : x < nextVal f :=
  (foldl_max_succ f.ids 0).2 x h

theorem lt_nextBlock {f : HFunc} {x : Nat} (h : x ∈ blockLabels f) : x < nextBlock f :=
  (foldl_max_succ (blockLabels f) 0).2 x h

theorem id_mem_blockLabels {f : HFunc} {B : HBlock} (h : B ∈ f.blocks) : B.id ∈ blockLabels f :=
  List.mem_flatMap.mpr ⟨B, h, List.mem_cons_self ..⟩

theorem succ_mem_blockLabels {f : HFunc} {B : HBlock} (h : B ∈ f.blocks) {d : Nat} (hd : d ∈ B.term.succs) :
    d ∈ blockLabels f :=
  List.mem_flatMap.mpr ⟨B, h, List.mem_cons_of_mem _ (List.mem_append_left _ hd)⟩

theorem inc_mem_blockLabels {f : HFunc} {B : HBlock} (h : B ∈ f.blocks) {φ : Phi} (hφ : φ ∈ B.phis)
    {q : Operand × Nat} (hq : q ∈ φ.incoming) : q.2 ∈ blockLabels f :=
  List.mem_flatMap.mpr ⟨B, h, List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨φ, hφ, List.mem_map_of_mem hq⟩))⟩

end Fe.Sonatina.Stage3.Place.Inline
