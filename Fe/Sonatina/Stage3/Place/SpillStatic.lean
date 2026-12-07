import Fe.Sonatina.Stage3.Place.Facts

/-!
# What the checks give about the reserves and footprints (S-3)

Rule S9 on a section with a reserve (`SecFacts.spills`), and the tables `resTable` and `fpTable`
read at a function's name: the reserves of the function are those of its record, its footprint the
one the analysis computes.  Every range of the function's own frame, fixed blocks, heap region and
terminal buffers misses the reserve; a section with `evm_return_code` has no reserve.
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

/-- A function with a nonempty reserve: the section has a spill reserve. -/
theorem spills_of_mem {src : HSection} {r : Record} {efp : Option Nat} {kf : Nat × HFunc × FuncRec}
    (hkf : kf ∈ secP src r) (h : kf.2.2.reserves ≠ []) : (secS src r efp).spills = true := by
  show (!(secP src r).all fun (_, _, fr) => fr.reserves.isEmpty) = true
  rw [Bool.not_eq_true', List.all_eq_false]
  exact ⟨kf, hkf, by simpa [List.isEmpty_iff] using h⟩

/-- Rule S9 on a section with a spill reserve. -/
theorem s9_facts {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none)
    (hsp : (secS src r efp).spills = true) :
    (∀ kf ∈ secP src r, ∀ b ∈ kf.2.1.blocks, ∀ o l, b.term ≠ .returnCode o l) ∧
    (∀ kf ∈ secP src r, ∀ rg ∈ reserveRanges r kf.2.2, 0x60 ≤ rg.1 ∧
      (hasHeap (secP src r) = true → rg.2 ≤ efp.getD 0) ∧
      (ownRanges ((secX src r).rangesAt kf.1) kf.2.1 ++
        fixedRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++
        heapRanges kf.2.2 ((secX src r).rangesAt kf.1) kf.2.1 ++ termRanges kf.2.2 kf.2.1).all
          (disjoint rg) = true) := by
  unfold ruleS9 at hs9
  split at hs9
  · cases hs9
  have hne : ¬ ((secP src r).all fun (_, _, fr) => fr.reserves.isEmpty) = true := fun h => by
    simp [secS, h] at hsp
  split at hs9
  · next hall => exact absurd hall hne
  split at hs9
  · cases hs9
  next h1 =>
  split at hs9
  · cases hs9
  next h3 =>
  split at hs9
  · cases hs9
  · next hfind =>
    refine ⟨?_, ?_⟩
    · intro kf hkf b hb o l ht
      apply h3
      refine List.any_eq_true.mpr ⟨kf, hkf, List.any_eq_true.mpr ⟨b, hb, ?_⟩⟩
      rw [ht]
    · intro kf hkf rg hrg
      have := List.find?_eq_none.mp hfind kf hkf
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true] at this
      obtain ⟨⟨⟨h60, -⟩, hh⟩, hdis⟩ := this rg hrg
      refine ⟨h60, fun hH => ?_, List.all_eq_true.mpr hdis⟩
      rcases hh with hh | hh
      · rw [hh] at hH; cases hH
      · exact hh

/-- No function of a section rule S9 accepts has fixed slots in the record. -/
theorem slots_nil_of_s9 {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none) :
    ∀ kf ∈ secP src r, kf.2.2.slots = [] := by
  unfold ruleS9 at hs9
  split at hs9
  · cases hs9
  next h =>
    rintro ⟨k, f, fr⟩ hkf
    by_contra hne
    exact h (List.any_eq_true.mpr ⟨(k, f, fr), hkf, by simpa [List.isEmpty_iff] using hne⟩)

/-- The slot table of a section rule S9 accepts is empty. -/
theorem slotTable_nil {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none) (n : String) :
    (slotTable src r).get n = [] := by
  have h : ∀ kf ∈ placed src r, kf.2.2.slots = [] := slots_nil_of_s9 hs9
  unfold slotTable SlotTable.get
  generalize placed src r = P at h ⊢
  induction P with
  | nil => rfl
  | cons kf P ih =>
    obtain ⟨k, f, fr⟩ := kf
    simp only [List.map_cons, List.lookup]
    split
    · simpa using h _ List.mem_cons_self
    · exact ih fun kf hkf => h kf (List.mem_cons_of_mem _ hkf)

/-- A terminal fixed buffer's site gives its function a terminal range. -/
theorem mem_termRanges {fr : FuncRec} {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt}
    (hs : s ∈ b.body) {a : Operand} {x : Nat} {tx : Ty} (hi : s.inst = .base (.malloc a))
    (hd : s.dsts = [(x, tx)]) {base : Nat} (hl : fr.mallocs.lookup x = some (.fixed base .terminal)) :
    (base, fixedEnd base a) ∈ termRanges fr f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨s, hs, by simp [hi, hd, hl]⟩⟩

/-- A section with `evm_return_code` has no spill reserve (rule S9). -/
theorem spills_false_of_returnCode {src : HSection} {r : Record} {efp : Option Nat}
    (hs9 : ruleS9 r (secP src r) (secX src r).ranges efp = none) {kf : Nat × HFunc × FuncRec}
    (hkf : kf ∈ secP src r) {b : HBlock} (hb : b ∈ kf.2.1.blocks) {o l : Operand}
    (ht : b.term = .returnCode o l) : (secS src r efp).spills = false := by
  cases h : (secS src r efp).spills
  · rfl
  · exact absurd ht ((s9_facts hs9 h).1 kf hkf b hb o l)

end tables

end Fe.Sonatina.Stage3.Place
