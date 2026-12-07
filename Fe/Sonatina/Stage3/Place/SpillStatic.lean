import Fe.Sonatina.Stage3.Place.Facts

/-!
# What the checks give about the reserves and footprints (S-3)

Rule S9, and the tables `resTable`, `slotTable` and `fpTable` read at a function's name: the
reserves and fixed slots of the function are those of its record, its footprint the one the analysis
computes.  Every range of the function's own frame, fixed blocks, heap region and terminal buffers
misses the reserve, and the fixed slots; a section with `evm_return_code` has neither.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem foldl_inv {α β : Type} (step : β → α → β) (P : β → Prop) :
    ∀ (l : List α) (b : β), P b → (∀ a ∈ l, ∀ b', P b' → P (step b' a)) → P (l.foldl step b)
  | [], b, h, _ => h
  | a :: l, b, h, hs =>
    foldl_inv step P l _ (hs a (List.mem_cons_self ..) b h) fun a' ha' => hs a' (List.mem_cons_of_mem _ ha')

/-- A range of `rangesOf` is of an `alloca` or heap site. -/
theorem rangesOf_sites {prec : Record} {fr : FuncRec} {structs : List (String × List Ty)}
    {f : HFunc} {s : Nat} {rr : Range} (h : (rangesOf prec fr structs f).find? s = some rr) :
    s ∈ allocaSites f ∨ s ∈ mallocSites f := by
  unfold rangesOf at h
  refine foldl_inv (fun R b => b.body.foldl (rangeStep prec fr structs) R)
    (fun R => ∀ s rr, R.find? s = some rr → s ∈ allocaSites f ∨ s ∈ mallocSites f) f.blocks .empty
    (by simp) ?_ s rr h
  intro b hb R hR
  refine foldl_inv (rangeStep prec fr structs)
    (fun R => ∀ s rr, R.find? s = some rr → s ∈ allocaSites f ∨ s ∈ mallocSites f) b.body R hR ?_
  intro st hst R' hR' s' rr' h'
  unfold rangeStep at h'
  split at h'
  · next t x tx hi hd =>
    split at h'
    · next loc n hl hn =>
      simp only [NatMap.find?_insert] at h'
      split at h'
      · next hs => subst hs
                   exact Or.inl (List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨st, hst, by simp [hi, hd]⟩⟩)
      · exact hR' s' rr' h'
    · exact hR' s' rr' h'
  · next a x tx hi hd =>
    split at h' <;> first
      | exact hR' s' rr' h'
      | (simp only [NatMap.find?_insert] at h'
         split at h'
         · next hs => subst hs
                      exact Or.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨st, hst, by simp [hi, hd]⟩⟩)
         · exact hR' s' rr' h')
  · exact hR' s' rr' h'

/-- A site's range is the range of an `alloca`, a fixed block or the heap region. -/
theorem mem_ranges {R : NatMap Range} {f : HFunc} {fr : FuncRec} {s : Nat} {rr : Range}
    (hs : s ∈ allocaSites f ∨ s ∈ mallocSites f) (hf : R.find? s = some rr) :
    rr ∈ ownRanges R f ∨ rr ∈ fixedRanges fr R f ∨ rr ∈ heapRanges fr R f := by
  rcases hs with hs | hs
  · exact Or.inl (List.mem_filterMap.mpr ⟨s, hs, hf⟩)
  · cases h : fr.isFixedBlock s
    · exact Or.inr (Or.inr (List.mem_filterMap.mpr ⟨s, hs, by simp [h, hf]⟩))
    · exact Or.inr (Or.inl (List.mem_filterMap.mpr ⟨s, hs, by simp [h, hf]⟩))

/-- A table built over the module's functions by place, read at the name of the `k`-th, the first
    of its name. -/
theorem lookup_zipIdx {β : Type} (G : HFunc → Nat → β) :
    ∀ (l : List HFunc) (n k : Nat) (f : HFunc), l[k]? = some f →
      (l.take k).all (fun y => y.name != f.name) = true →
      ((l.zipIdx n).map fun (y, j) => (y.name, G y j)).lookup f.name = some (G f (n + k))
  | [], _, k, f, h, _ => by simp at h
  | y :: l, n, 0, f, h, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.zipIdx_cons, List.lookup]
  | y :: l, n, k + 1, f, h, ht => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    have := lookup_zipIdx G l (n + 1) k f h ht.2
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    have hne : (f.name == y.name) = false := beq_eq_false_iff_ne.mpr fun e => ht.1 e.symm
    rw [hne]
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

section tables

variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

theorem resTable_eq (src : HSection) (r : Record) :
    resTable src r = src.module.funcs.zipIdx.map fun (y, j) =>
      (y.name, reserveRanges r ((r.funcs[j]?).getD { name := y.name })) := by
  unfold resTable placed
  rw [List.map_map]
  rfl

theorem fpTable_eq (src : HSection) (r : Record) :
    fpTable src r = src.module.funcs.zipIdx.map fun (y, j) =>
      (y.name, fpOf (secX src r).fp j) := by
  unfold fpTable placed
  rw [List.map_map]
  rfl

theorem first_all (U : FnUnp src low r fn fr fl e me be rs) :
    (src.module.funcs.take fn.k).all (fun y => y.name != fn.f.name) = true := by
  have h1 := U.first
  unfold firstOf at h1
  rw [U.hf] at h1
  simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at h1
  exact h1

theorem resTable_get (U : FnUnp src low r fn fr fl e me be rs) :
    (resTable src r).get fn.f.name = reserveRanges r fr := by
  have := lookup_zipIdx (fun y j => reserveRanges r ((r.funcs[j]?).getD { name := y.name }))
    src.module.funcs 0 fn.k fn.f U.hf (first_all U)
  rw [resTable_eq]
  unfold RangeTable.get
  rw [this]
  simp [U.hfr]

theorem fpTable_get (U : FnUnp src low r fn fr fl e me be rs) :
    (fpTable src r).get fn.f.name = fn.F.fpf := by
  have := lookup_zipIdx (fun y j => fpOf (secX src r).fp j)
    src.module.funcs 0 fn.k fn.f U.hf (first_all U)
  rw [fpTable_eq]
  unfold RangeTable.get
  rw [this]
  simp [U.hfpf]

theorem slotTable_eq (src : HSection) (r : Record) :
    slotTable src r = src.module.funcs.zipIdx.map fun (y, j) =>
      (y.name, ((r.funcs[j]?).getD { name := y.name }).slots) := by
  unfold slotTable placed
  rw [List.map_map]
  rfl

theorem slotTable_get (U : FnUnp src low r fn fr fl e me be rs) :
    (slotTable src r).get fn.f.name = fr.slots := by
  have := lookup_zipIdx (fun y j => ((r.funcs[j]?).getD { name := y.name }).slots)
    src.module.funcs 0 fn.k fn.f U.hf (first_all U)
  rw [slotTable_eq]
  unfold SlotTable.get
  rw [this]
  simp [U.hfr]

/-- Rule S9: the fixed slots are the words at 0 and 32, and only in a section whose record says it
    has fixed slots; a section with `evm_return_code` has no reserve and no fixed slot; with fixed
    slots no range of a site starts below `64`; each reserve starts at or above `0x60` (or `0x40`
    without a heap), ends at or below the heap floor with a heap, and misses its function's own
    ranges. -/
theorem s9_facts {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none) :
    (∀ kf ∈ secP src r, ∀ x ∈ kf.2.2.slots, x = 0 ∨ x = 32) ∧
    (∀ kf ∈ secP src r, kf.2.2.slots ≠ [] → r.fixedSlots = true) ∧
    (∀ kf ∈ secP src r, ∀ b ∈ kf.2.1.blocks, ∀ o l, b.term = .returnCode o l →
      ∀ kf' ∈ secP src r, kf'.2.2.reserves = [] ∧ kf'.2.2.slots = []) ∧
    (r.fixedSlots = true → ∀ kf ∈ secP src r, ∀ x ∈ ownRanges ((secX src r).rangesAt kf.1) kf.2.1 ++
        fixedRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++
        heapRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++ termRanges kf.2.2 kf.2.1,
        x.1 = x.2 ∨ 64 ≤ x.1) ∧
    (∀ kf ∈ secP src r, ∀ rg ∈ reserveRanges r kf.2.2,
      (0x60 ≤ rg.1 ∨ (hasHeap (secP src r) = false ∧ 0x40 ≤ rg.1)) ∧
      (hasHeap (secP src r) = true → rg.2 ≤ efp.getD 0) ∧
      (ownRanges ((secX src r).rangesAt kf.1) kf.2.1 ++
        fixedRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++
        heapRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++ termRanges kf.2.2 kf.2.1).all
          (disjoint rg) = true) := by
  unfold ruleS9 at hs9
  split at hs9
  · next hall =>
    -- No reserve, no fixed slot, and the flag off.
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hall
    have hnil : ∀ kf ∈ secP src r, kf.2.2.reserves = [] ∧ kf.2.2.slots = [] := by
      rintro ⟨k, f, fr⟩ hkf
      exact hall.1 _ hkf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro kf hkf x hx
      rw [(hnil kf hkf).2] at hx
      cases hx
    · intro kf hkf hne
      exact absurd (hnil kf hkf).2 hne
    · intro _ _ _ _ _ _ _ kf' hkf'
      exact hnil kf' hkf'
    · intro h
      rw [hall.2] at h
      cases h
    · intro kf hkf rg hrg
      simp [reserveRanges, (hnil kf hkf).1] at hrg
  split at hs9
  · cases hs9
  next h1 =>
  split at hs9
  · cases hs9
  next h3 =>
  split at hs9
  · cases hs9
  next h4 =>
  split at hs9
  · cases hs9
  next hfind =>
  have hfl : r.fixedSlots = (secP src r).any fun (_, _, fr) => !fr.slots.isEmpty := by
    by_contra hc
    exact h1 (by simp [bne_iff_ne, hc])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, f, fr⟩ hkf x hx
    by_contra hc
    apply h1
    have h2 : (fr.slots.all fun x => x == 0 || x == 32) = false :=
      List.all_eq_false.mpr ⟨x, hx, by simpa using hc⟩
    have h3 : ((secP src r).all fun (_, _, fr) => fr.slots.all fun x => x == 0 || x == 32) =
        false := List.all_eq_false.mpr ⟨(k, f, fr), hkf, by simp [h2]⟩
    simp [h3]
  · rintro ⟨k, f, fr⟩ hkf hne
    rw [hfl]
    exact List.any_eq_true.mpr ⟨(k, f, fr), hkf, by simpa [List.isEmpty_iff] using hne⟩
  · intro kf hkf b hb o l ht
    exact absurd (List.any_eq_true.mpr ⟨kf, hkf, List.any_eq_true.mpr ⟨b, hb, by rw [ht]⟩⟩) h3
  · intro hfs kf hkf x hx
    simp only [hfs, Bool.true_and, Bool.not_eq_true', List.all_eq_false, not_exists, not_and] at h4
    have := List.all_eq_true.mp (not_not.mp (h4 kf hkf)) x hx
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this
  · intro kf hkf rg hrg
    have := List.find?_eq_none.mp hfind kf hkf
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true] at this
    obtain ⟨⟨⟨h60, -⟩, hh⟩, hdis⟩ := this rg hrg
    refine ⟨h60, fun hH => ?_, List.all_eq_true.mpr hdis⟩
    rcases hh with hh | hh
    · rw [hh] at hH; cases hH
    · exact hh

/-- A terminal fixed buffer's site gives its function a terminal range. -/
theorem mem_termRanges {fr : FuncRec} {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt}
    (hs : s ∈ b.body) {a : Operand} {x : Nat} {tx : Ty} (hi : s.inst = .base (.malloc a))
    (hd : s.dsts = [(x, tx)]) {base : Nat} (hl : fr.mallocs.lookup x = some (.fixed base .terminal)) :
    (base, fixedEnd base a) ∈ termRanges fr f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨s, hs, by simp [hi, hd, hl]⟩⟩

/-- A range of the reserve table is one of a function's reserve. -/
theorem resTable_mem {src : HSection} {r : Record} {n : String} {rg : Range}
    (h : rg ∈ (resTable src r).get n) : ∃ kf ∈ secP src r, rg ∈ reserveRanges r kf.2.2 := by
  unfold resTable RangeTable.get at h
  change ∃ kf ∈ placed src r, _
  generalize placed src r = P at h ⊢
  induction P with
  | nil => simp at h
  | cons kf P ih =>
    obtain ⟨k, f, fr⟩ := kf
    simp only [List.map_cons, List.lookup] at h
    split at h
    · exact ⟨_, List.mem_cons_self, by simpa using h⟩
    · obtain ⟨kf, hkf, hx⟩ := ih h
      exact ⟨kf, List.mem_cons_of_mem _ hkf, hx⟩

/-- A word of the slot table is one of a function's fixed slots. -/
theorem slotTable_mem {src : HSection} {r : Record} {n : String} {x : Nat}
    (h : x ∈ (slotTable src r).get n) : ∃ kf ∈ secP src r, x ∈ kf.2.2.slots := by
  unfold slotTable SlotTable.get at h
  change ∃ kf ∈ placed src r, _
  generalize placed src r = P at h ⊢
  induction P with
  | nil => simp at h
  | cons kf P ih =>
    obtain ⟨k, f, fr⟩ := kf
    simp only [List.map_cons, List.lookup] at h
    split at h
    · exact ⟨_, List.mem_cons_self, by simpa using h⟩
    · obtain ⟨kf, hkf, hx⟩ := ih h
      exact ⟨kf, List.mem_cons_of_mem _ hkf, hx⟩

/-- A section with `evm_return_code` has no reserve and no fixed slot (rule S9). -/
theorem nil_of_returnCode {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none) {kf : Nat × HFunc × FuncRec}
    (hkf : kf ∈ secP src r) {b : HBlock} (hb : b ∈ kf.2.1.blocks) {o l : Operand}
    (ht : b.term = .returnCode o l) :
    ∀ n, (resTable src r).get n = [] ∧ (slotTable src r).get n = [] := by
  have h := (s9_facts hs9).2.2.1 kf hkf b hb o l ht
  intro n
  unfold resTable slotTable RangeTable.get SlotTable.get
  change ∀ kf' ∈ placed src r, _ at h
  generalize placed src r = P at h ⊢
  induction P with
  | nil => exact ⟨rfl, rfl⟩
  | cons kf' P ih =>
    obtain ⟨k, f, fr⟩ := kf'
    have hk := h _ List.mem_cons_self
    have ih := ih fun kf hkf => h kf (List.mem_cons_of_mem _ hkf)
    simp only [List.map_cons, List.lookup]
    split
    · simp_all [reserveRanges]
    · exact ih

end tables

end Fe.Sonatina.Stage3.Place
