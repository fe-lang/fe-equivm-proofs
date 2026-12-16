import Fe.Sonatina.Link2.ProgramOk.Resolve

/-!
# A value stored in contract state reads back

`round_trip`: for a program whose `stateTypesOk` holds, a value of a `storable` type, stored whole at a place, is what a
load there gives.  Storing a product writes its parts one after the other, and the lanes of one slot as one word, which
replaces the slot; so this needs the parts to lie apart (`PartAt.apart`) and the lanes of a slot to be written together
(`laneRuns`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type} {prog : Program} {host : Host ρ σ} {valid : ρ → σ → Prop} {r : ρ} {st : InterpState}

/-! ## Runs over lists -/

/-- What every element's run keeps, the run of all of them does. -/
theorem forM_keep {α : Type} {f : α → InterpM ρ σ PUnit} {P : σ → Prop} {l : List α}
    (h : ∀ a ∈ l, ∀ s s' st', P s → Runs (f a) st r s ⟨⟩ st' s' → st' = st ∧ P s') :
    ∀ {s s' : σ} {st' : InterpState}, P s → Runs (l.forM f) st r s ⟨⟩ st' s' → st' = st ∧ P s' := by
  induction l with
  | nil =>
    intro s s' st' hs hr
    obtain ⟨-, rfl, rfl⟩ := Runs.pure_inv (a := PUnit.unit) hr
    exact ⟨rfl, hs⟩
  | cons a l ih =>
    intro s s' st' hs hr
    obtain ⟨_, _, _, h₁, h₂⟩ := Runs.bind_inv (x := f a) (f := fun _ => l.forM f) hr
    obtain ⟨rfl, hs₁⟩ := h a (by simp) _ _ _ hs h₁
    exact ih (fun b hb => h b (by simp [hb])) hs₁ h₂

/-- Runs that each establish something which the later ones keep establish it all. -/
theorem forM_loads {α : Type} {f : α → InterpM ρ σ PUnit} {good : α → σ → Prop} {l : List α}
    (est : ∀ a ∈ l, ∀ s s' st', valid r s → Runs (f a) st r s ⟨⟩ st' s' → st' = st ∧ valid r s' ∧ good a s')
    (keep : l.Pairwise fun a b => ∀ s s' st', valid r s → good a s → Runs (f b) st r s ⟨⟩ st' s' → good a s') :
    ∀ {s s' : σ} {st' : InterpState}, valid r s → Runs (l.forM f) st r s ⟨⟩ st' s' →
      st' = st ∧ valid r s' ∧ ∀ a ∈ l, good a s' := by
  induction l with
  | nil =>
    intro s s' st' hs hr
    obtain ⟨-, rfl, rfl⟩ := Runs.pure_inv (a := PUnit.unit) hr
    exact ⟨rfl, hs, by simp⟩
  | cons a l ih =>
    intro s s' st' hs hr
    obtain ⟨_, _, _, h₁, h₂⟩ := Runs.bind_inv (x := f a) (f := fun _ => l.forM f) hr
    obtain ⟨rfl, hs₁, ha⟩ := est a (by simp) _ _ _ hs h₁
    rw [List.pairwise_cons] at keep
    obtain ⟨rfl, hs₂, hl⟩ := ih (fun b hb => est b (by simp [hb])) keep.2 hs₁ h₂
    obtain ⟨-, -, ha'⟩ := forM_keep (P := fun s => valid r s ∧ good a s) (l := l) (f := f)
      (fun b hb s s' st' hP hr => by
        obtain ⟨h₁, h₂, -⟩ := est b (by simp [hb]) _ _ _ hP.1 hr
        exact ⟨h₁, h₂, keep.1 b hb _ _ _ hP.1 hP.2 hr⟩) ⟨hs₁, ha⟩ h₂
    exact ⟨rfl, hs₂, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha'
      · exact hl b hb⟩

theorem mapM_runs {α β : Type} {L : α → InterpM ρ σ β} {s : σ} : ∀ {l : List α} {vs : List β},
    l.length = vs.length → (∀ (i : Nat) a v, l[i]? = some a → vs[i]? = some v → Runs (L a) st r s v st s) →
    Runs (l.mapM L) st r s vs st s
  | [], [], _, _ => by rw [List.mapM_nil]; exact Runs.pure _
  | a :: l, v :: vs, hlen, h => by
    rw [List.mapM_cons]
    refine (h 0 a v rfl rfl).bind ((mapM_runs (by simpa using hlen) fun i a v hi hv => ?_).bind (Runs.pure _))
    exact h (i + 1) a v (by simpa using hi) (by simpa using hv)
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-! ## The fields of a variant -/

/-- The fields of a variant with the slot offset of each, the first at `at_`. -/
def offsets (prog : Program) : Nat → List (TypeId × Value) → List (Nat × TypeId × Value)
  | _, [] => []
  | at_, (ty, x) :: rest => (at_, ty, x) :: offsets prog (at_ + slotsOf prog ty) rest

theorem offsets_get : ∀ {l : List (TypeId × Value)} {at_ i o : Nat} {ty : TypeId} {x : Value},
    (offsets prog at_ l)[i]? = some (o, ty, x) →
      l[i]? = some (ty, x) ∧ o = at_ + (((l.map (·.1)).take i).map (slotsOf prog)).sum
  | [], _, _, _, _, _, h => by simp [offsets] at h
  | (t, y) :: l, at_, 0, o, ty, x, h => by
    simp only [offsets, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | (t, y) :: l, at_, i + 1, o, ty, x, h => by
    rw [offsets, List.getElem?_cons_succ] at h
    obtain ⟨h₁, h₂⟩ := offsets_get h
    exact ⟨by simpa using h₁, by simp [h₂, Nat.add_assoc]⟩

theorem storeVariant_inv {what : String} {store : Nat → TypeId → Value → InterpM ρ σ Unit} :
    ∀ {l : List (TypeId × Value)} {at_ : Nat} {st st' : InterpState} {s s' : σ},
      Runs (storeVariantFields prog what store at_ l) st r s () st' s' →
      Runs ((offsets prog at_ l).forM fun a => store a.1 a.2.1 a.2.2) st r s ⟨⟩ st' s'
  | [], _, _, _, _, _, h => h
  | (ty, x) :: l, at_, st, st', s, s', h => by
    unfold storeVariantFields at h
    obtain ⟨_, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨n, _, _, h₃, h₄⟩ := h₂.bind_inv
    obtain ⟨rfl, rfl, rfl⟩ := slotSpan_inv h₃
    show Runs (store at_ ty x >>= fun _ => _) st r s _ st' s'
    exact h₁.bind (storeVariant_inv h₄)

theorem slotSpan_runs {what : String} {ty : TypeId} {s : σ} (h : hasStorage prog ty = true) :
    Runs (slotSpan prog what ty : InterpM ρ σ Nat) st r s (slotsOf prog ty) st s := by
  obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 h
  unfold slotSpan typeInfo
  rw [hty, slotsOf_eq hty hl]
  simp only [expectSome, pure_bind, hl]
  exact Runs.pure _

theorem loadVariant_runs {what : String} {load : Nat → TypeId → InterpM ρ σ Value} {s : σ} :
    ∀ {l : List (TypeId × Value)} {at_ : Nat},
      (∀ a ∈ offsets prog at_ l, hasStorage prog a.2.1 = true ∧ Runs (load a.1 a.2.1) st r s a.2.2 st s) →
      Runs (loadVariantFields prog what load at_ (l.map (·.1))) st r s (l.map (·.2)) st s
  | [], _, _ => Runs.pure _
  | (ty, x) :: l, at_, h => by
    obtain ⟨h₁, h₂⟩ := h (at_, ty, x) (by simp [offsets])
    simp only [List.map_cons, loadVariantFields]
    exact h₂.bind ((slotSpan_runs h₁).bind ((loadVariant_runs fun a ha => h a (by simp [offsets, ha])).bind
      (Runs.pure _)))

/-! ## The fields of a product -/

theorem placementLane_isSome {p : Placement} : (placementLane p).isSome = p.lane.isSome := by
  unfold placementLane; cases p.lane <;> rfl

theorem put_of_zero {l : Lane} {w bits : Nat} (h : l.get w = 0) : w + bits * 2 ^ (8 * l.offset) = l.put w bits := by
  unfold Lane.put; rw [h]; simp

abbrev Part := (TypeId × Placement) × Value

/-- Storing the fields of a product makes `good` of each, given what its steps do: a write of a slot makes it so of the
    lanes whose bits the word holds and keeps it of what does not lie there; a store of a part makes it so of the part
    and keeps it of the others. -/
theorem product_loads {what : String} {write : Nat → Nat → InterpM ρ σ Unit}
    {store : TypeId → Placement → Value → InterpM ρ σ Unit} {pack : TypeId → Lane → Value → InterpM ρ σ Nat}
    {all : List Part} {good : Part → σ → Prop} {Packs : Part → Lane → Nat → Prop} {Real : Part → Prop}
    {R : Part → Part → Prop}
    (hwrite : ∀ c w s s' st', valid r s → Runs (write c w) st r s () st' s' → st' = st ∧ valid r s')
    (hpack : ∀ d ∈ all, ∀ l bits s s' st', placementLane d.1.2 = some l →
      Runs (pack d.1.1 l d.2) st r s bits st' s' →
        st' = st ∧ s' = s ∧ bits < 2 ^ (8 * l.width) ∧ Packs d l bits ∧ Real d)
    (hflush : ∀ d ∈ all, ∀ l bits w s s' st', placementLane d.1.2 = some l → Packs d l bits → l.get w = bits →
      valid r s → Runs (write d.1.2.slot w) st r s () st' s' → good d s')
    (hkeepW : ∀ d ∈ all, ∀ e ∈ all, ∀ w s s' st', (placementLane e.1.2).isSome → Real e →
      (placementLane d.1.2 = none ∨ d.1.2.slot ≠ e.1.2.slot ∧ Real d) →
      valid r s → good d s → Runs (write e.1.2.slot w) st r s () st' s' → good d s')
    (hstore : ∀ d ∈ all, ∀ s s' st', placementLane d.1.2 = none → valid r s →
      Runs (store d.1.1 d.1.2 d.2) st r s () st' s' → st' = st ∧ valid r s' ∧ good d s')
    (hkeepS : ∀ d e, R d e → ∀ s s' st', placementLane e.1.2 = none → valid r s → good d s →
      Runs (store e.1.1 e.1.2 e.2) st r s () st' s' → good d s')
    (hzero : ∀ d ∈ all, ∀ s, placementLane d.1.2 = none → slotsOf prog d.1.1 = 0 → good d s)
    (hdisj : ∀ d e, R d e → Real d → Real e → ∀ l m, placementLane d.1.2 = some l → placementLane e.1.2 = some m →
      d.1.2.slot = e.1.2.slot → l.offset + l.width ≤ m.offset ∨ m.offset + m.width ≤ l.offset) :
    ∀ (rest done : List Part) (closed : List Nat) (c : Nat) (pending : Option Nat) (s s' : σ) (st' : InterpState),
      (∀ d ∈ done ++ rest, d ∈ all) → (done ++ rest).Pairwise R →
      laneRuns prog closed (pending.map fun _ => c) (rest.map (·.1)) = true →
      (∀ d ∈ done, (good d s ∧ ((placementLane d.1.2).isSome → d.1.2.slot ∈ closed ∧ Real d)) ∨
        ∃ l bits w, placementLane d.1.2 = some l ∧ pending = some w ∧ d.1.2.slot = c ∧ Packs d l bits ∧
          l.get w = bits ∧ Real d) →
      (∀ w, pending = some w → c ∉ closed ∧ (∃ e ∈ done, (placementLane e.1.2).isSome ∧ e.1.2.slot = c ∧ Real e) ∧
        ∀ f ∈ rest, f.1.2.slot = c → Real f → ∀ l, placementLane f.1.2 = some l → l.get w = 0) →
      valid r s → Runs (storeProductFields prog what write store pack c pending rest) st r s () st' s' →
      st' = st ∧ valid r s' ∧ ∀ d ∈ done ++ rest, good d s' := by
  intro rest
  -- What writing the pending word does.
  have flush : ∀ (rest done : List Part) (closed : List Nat) (c : Nat) (pending : Option Nat) (s s' : σ)
      (st' : InterpState), (∀ d ∈ done, d ∈ all) →
      (∀ d ∈ done, (good d s ∧ ((placementLane d.1.2).isSome → d.1.2.slot ∈ closed ∧ Real d)) ∨
        ∃ l bits w, placementLane d.1.2 = some l ∧ pending = some w ∧ d.1.2.slot = c ∧ Packs d l bits ∧
          l.get w = bits ∧ Real d) →
      (∀ w, pending = some w → c ∉ closed ∧ (∃ e ∈ done, (placementLane e.1.2).isSome ∧ e.1.2.slot = c ∧ Real e) ∧
        ∀ f ∈ rest, f.1.2.slot = c → Real f → ∀ l, placementLane f.1.2 = some l → l.get w = 0) →
      valid r s → Runs (flushLanes write c pending) st r s () st' s' →
      st' = st ∧ valid r s' ∧ ∀ d ∈ done, good d s' ∧ ((placementLane d.1.2).isSome →
        d.1.2.slot ∈ (pending.map fun _ => c).toList ++ closed ∧ Real d) := by
    intro rest done closed c pending s s' st' hall hdone hpend hv h
    unfold flushLanes at h
    cases pending with
    | none =>
      obtain ⟨-, rfl, rfl⟩ := h.pure_inv
      refine ⟨rfl, hv, fun d hd => ?_⟩
      rcases hdone d hd with h | ⟨_, _, _, _, h, _⟩
      · simpa using h
      · cases h
    | some w =>
      obtain ⟨hc, ⟨e, he, hel, rfl, hreal⟩, -⟩ := hpend w rfl
      obtain ⟨rfl, hv'⟩ := hwrite _ _ _ _ _ hv h
      refine ⟨rfl, hv', fun d hd => ?_⟩
      rcases hdone d hd with ⟨hg, hcl⟩ | ⟨l, bits, w', hl, hw, hslot, hp, hb, hr⟩
      · refine ⟨hkeepW d (hall d hd) e (hall e he) w s s' _ hel hreal ?_ hv hg h, fun hs => ?_⟩
        · cases hl : placementLane d.1.2 with
          | none => exact .inl rfl
          | some l =>
            obtain ⟨h₁, h₂⟩ := hcl (by rw [hl]; rfl)
            exact .inr ⟨fun e => hc (e ▸ h₁), h₂⟩
        · exact ⟨by simp [(hcl hs).1], (hcl hs).2⟩
      · cases hw
        rw [← hslot] at h
        exact ⟨hflush d (hall d hd) l bits w s s' _ hl hp hb hv h, fun _ => ⟨by simp [hslot], hr⟩⟩
  induction rest with
  | nil =>
    intro done closed c pending s s' st' hall _ _ hdone hpend hv h
    unfold storeProductFields at h
    obtain ⟨h₁, h₂, h₃⟩ := flush [] done closed c pending s s' st' (by simpa using hall) hdone hpend hv h
    exact ⟨h₁, h₂, fun d hd => (h₃ d (by simpa using hd)).1⟩
  | cons x rest ih =>
    intro done closed c pending s s' st' hall hpw hruns hdone hpend hv h
    obtain ⟨⟨ty, p⟩, v⟩ := x
    have hdall : ∀ d ∈ done, d ∈ all := fun d hd => hall d (by simp [hd])
    have hxall := hall ((ty, p), v) (by simp)
    have hall' : ∀ d ∈ (done ++ [((ty, p), v)]) ++ rest, d ∈ all := by simpa using hall
    have hpw' : ((done ++ [((ty, p), v)]) ++ rest).Pairwise R := by simpa using hpw
    have hRd : ∀ d ∈ done, R d ((ty, p), v) := fun d hd =>
      (List.pairwise_append.1 hpw).2.2 d hd _ (by simp)
    have hRf : ∀ f ∈ rest, R ((ty, p), v) f :=
      (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1
    have fin : ∀ {s'' : σ}, (∀ d ∈ (done ++ [((ty, p), v)]) ++ rest, good d s'') →
        ∀ d ∈ done ++ ((ty, p), v) :: rest, good d s'' := by
      intro s'' h d hd; exact h d (by simpa using hd)
    unfold storeProductFields at h
    rw [List.map_cons, laneRuns] at hruns
    cases hl : placementLane p with
    | none =>
      have hln : p.lane.isSome = false := by rw [← placementLane_isSome, hl]; rfl
      simp only [hl] at h
      simp only [hln, Bool.false_eq_true, ite_false] at hruns
      obtain ⟨span, _, _, h₁, h₂⟩ := h.bind_inv
      obtain ⟨rfl, rfl, rfl⟩ := slotSpan_inv h₁
      by_cases hz : slotsOf prog ty = 0
      · simp only [hz, Nat.lt_irrefl, gt_iff_lt, ite_false] at h₂
        simp only [hz, BEq.rfl, ite_true] at hruns
        obtain ⟨h₃, h₄, h₅⟩ := ih (done ++ [((ty, p), v)]) closed c pending _ s' st' hall' hpw' hruns
          (fun d hd => by
            rcases List.mem_append.1 hd with hd | hd
            · exact hdone d hd
            · simp only [List.mem_singleton] at hd
              subst hd
              exact .inl ⟨hzero _ hxall _ hl hz, by simp [hl]⟩)
          (fun w hw => by
            obtain ⟨a, ⟨e, he, b⟩, f⟩ := hpend w hw
            exact ⟨a, ⟨e, by simp [he], b⟩, fun f' hf => f f' (by simp [hf])⟩) hv h₂
        exact ⟨h₃, h₄, fin h₅⟩
      · have hpos : slotsOf prog ty > 0 := Nat.pos_of_ne_zero hz
        simp only [hpos, ite_true] at h₂
        simp only [beq_iff_eq, hz, ite_false] at hruns
        obtain ⟨_, _, _, h₃, h₄⟩ := h₂.bind_inv
        obtain ⟨rfl, hv₁, hd₁⟩ := flush _ done closed c pending _ _ _ hdall hdone hpend hv h₃
        obtain ⟨_, _, _, h₅, h₆⟩ := h₄.bind_inv
        obtain ⟨rfl, hv₂, hx⟩ := hstore _ hxall _ _ _ hl hv₁ h₅
        obtain ⟨h₃, h₄, h₅⟩ := ih (done ++ [((ty, p), v)]) _ c none _ s' st' hall' hpw' hruns
          (fun d hd => by
            rcases List.mem_append.1 hd with hd | hd
            · exact .inl ⟨hkeepS d _ (hRd d hd) _ _ _ hl hv₁ (hd₁ d hd).1 h₅, (hd₁ d hd).2⟩
            · simp only [List.mem_singleton] at hd
              subst hd
              exact .inl ⟨hx, by simp [hl]⟩)
          (fun w hw => by cases hw) hv₂ h₆
        exact ⟨h₃, h₄, fin h₅⟩
    | some l =>
      have hln : p.lane.isSome = true := by rw [← placementLane_isSome, hl]; rfl
      simp only [hl] at h
      simp only [hln, ite_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hruns
      obtain ⟨hnc, hruns⟩ := hruns
      -- The word starts anew with this lane, all before it written.
      have fresh : ∀ (closed' : List Nat) (s₁ : σ), valid r s₁ → p.slot ∉ closed' →
          (∀ d ∈ done, good d s₁ ∧ ((placementLane d.1.2).isSome → d.1.2.slot ∈ closed' ∧ Real d)) →
          laneRuns prog closed' (some p.slot) (rest.map (·.1)) = true →
          Runs (do
            let bits ← pack ty l v
            storeProductFields prog what write store pack p.slot
              (some ((none : Option Nat).getD 0 + bits * 2 ^ (8 * l.offset))) rest) st r s₁ () st' s' →
          st' = st ∧ valid r s' ∧ ∀ d ∈ done ++ ((ty, p), v) :: rest, good d s' := by
        intro closed' s₁ hv₁ hnc' hd₁ hr h
        obtain ⟨bits, _, _, h₁, h₂⟩ := h.bind_inv
        obtain ⟨rfl, rfl, hlt, hpk, hreal⟩ := hpack _ hxall l bits _ _ _ hl h₁
        have e0 : l.get 0 = 0 := by simp [Lane.get]
        have e : (none : Option Nat).getD 0 + bits * 2 ^ (8 * l.offset) = l.put 0 bits := put_of_zero e0
        rw [e] at h₂
        obtain ⟨h₃, h₄, h₅⟩ := ih (done ++ [((ty, p), v)]) closed' p.slot (some (l.put 0 bits)) _ s' st' hall' hpw'
          hr
          (fun d hd => by
            rcases List.mem_append.1 hd with hd | hd
            · exact .inl (hd₁ d hd)
            · simp only [List.mem_singleton] at hd
              subst hd
              exact .inr ⟨l, bits, _, hl, rfl, rfl, hpk, Lane.get_put l 0 bits hlt, hreal⟩)
          (fun w hw => by
            cases hw
            refine ⟨hnc', ⟨((ty, p), v), by simp, by simp [hl], rfl, hreal⟩, fun f hf hs hrf m hm => ?_⟩
            rw [Lane.get_put_apart l m 0 bits hlt ((hdisj _ _ (hRf f hf) hreal hrf l m hl hm hs.symm).symm)]
            simp [Lane.get]) hv₁ h₂
        exact ⟨h₃, h₄, fin h₅⟩
      by_cases hne : p.slot = c
      · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind] at h
        cases pending with
        | none =>
          obtain ⟨-, -, hd₁⟩ := flush [] done closed c none s s st hdall hdone (fun w hw => by cases hw) hv
            (Runs.pure _)
          subst hne
          have e : ((none : Option Nat) == some p.slot) = false := rfl
          simp only [Option.map_none, e, Bool.false_eq_true, ite_false, Option.toList_none, List.nil_append] at hruns
          exact fresh closed s hv hnc (by simpa using hd₁) hruns h
        | some w =>
          simp only [Option.map_some, hne, BEq.rfl, ite_true, Option.getD_some] at hruns h
          obtain ⟨hcc, ⟨e, he, hee⟩, hfut⟩ := hpend w rfl
          obtain ⟨bits, _, _, h₁, h₂⟩ := h.bind_inv
          obtain ⟨rfl, rfl, hlt, hpk, hreal⟩ := hpack _ hxall l bits _ _ _ hl h₁
          rw [put_of_zero (hfut ((ty, p), v) (by simp) hne hreal l hl)] at h₂
          obtain ⟨h₃, h₄, h₅⟩ := ih (done ++ [((ty, p), v)]) closed c (some (l.put w bits)) _ s' st' hall' hpw' hruns
            (fun d hd => by
              rcases List.mem_append.1 hd with hd | hd
              · rcases hdone d hd with h | ⟨m, bits', w', hm, hw, hslot, hp', hb, hr⟩
                · exact .inl h
                · cases hw
                  refine .inr ⟨m, bits', _, hm, rfl, hslot, hp', ?_, hr⟩
                  rw [Lane.get_put_apart l m w bits hlt (hdisj _ _ (hRd d hd) hr hreal m l hm hl (hslot.trans hne.symm)), hb]
              · simp only [List.mem_singleton] at hd
                subst hd
                exact .inr ⟨l, bits, _, hl, rfl, hne, hpk, Lane.get_put l w bits hlt, hreal⟩)
            (fun w' hw => by
              cases hw
              refine ⟨hcc, ⟨e, by simp [he], hee⟩, fun f hf hs hrf m hm => ?_⟩
              rw [Lane.get_put_apart l m w bits hlt ((hdisj _ _ (hRf f hf) hreal hrf l m hl hm (hne.trans hs.symm)).symm)]
              exact hfut f (by simp [hf]) hs hrf m hm) hv h₂
          exact ⟨h₃, h₄, fin h₅⟩
      · have hb : (p.slot != c) = true := by simpa using hne
        simp only [hb, ite_true, bind_assoc, pure_bind] at h
        obtain ⟨_, _, _, h₁, h₂⟩ := h.bind_inv
        obtain ⟨rfl, hv₁, hd₁⟩ := flush _ done closed c pending _ _ _ hdall hdone hpend hv h₁
        have e : ((pending.map fun _ => c) == some p.slot) = false := by
          cases pending with
          | none => rfl
          | some w => simpa using fun e => hne e.symm
        simp only [e, Bool.false_eq_true, ite_false] at hruns
        refine fresh _ _ hv₁ ?_ hd₁ hruns h₂
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · cases pending <;> simp at hm
          exact hne hm
        · exact hnc hm

/-! ## Types that lie in lanes -/

theorem laneNeed_kind {fuel need : Nat} {ty : TypeId} {info : TypeInfo} (hty : prog.types[ty]? = some info)
    (h : laneNeed prog fuel ty = some need) : (∃ b s, info.kind = .int b s) ∨ info.kind = .bool ∨
      ∃ fuel' width field need', fuel = fuel' + 1 ∧ newtype? info = some (width, field) ∧
        laneNeed prog fuel' field = some need' := by
  unfold laneNeed at h
  simp only [hty] at h
  cases hk : info.kind <;> simp only [hk] at h
  case int b s => exact .inl ⟨b, s, rfl⟩
  case bool => exact .inr (.inl rfl)
  all_goals
    cases fuel with
    | zero => cases h
    | succ fuel =>
      simp only at h
      split at h
      · rename_i width field hnt
        split at h
        · rename_i need' hn
          exact .inr (.inr ⟨fuel, width, field, need', rfl, hnt, hn⟩)
        · cases h
      · cases h

/-- A value that lies in a lane is at its one slot. -/
theorem touch_lane : ∀ (fuel : Nat) {fuel' need : Nat} {space : AddressSpace} {slot : Nat} {lane : Option Lane}
    {ty : TypeId} {sp : AddressSpace} {n k : Nat}, laneNeed prog fuel ty = some need →
    Touch prog fuel' space slot lane ty sp n k → n = slot := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' need space slot lane ty sp n k h ht
    unfold Touch at ht
    obtain ⟨info, hty, ht⟩ := ht
    rcases laneNeed_kind hty h with ⟨b, s, hk⟩ | hk | ⟨_, _, _, _, h, _⟩
    · simp only [hk] at ht; exact ht.2.1
    · simp only [hk] at ht; exact ht.2.1
    · cases h
  | succ fuel ih =>
    intro fuel' need space slot lane ty sp n k h ht
    unfold Touch at ht
    obtain ⟨info, hty, ht⟩ := ht
    rcases laneNeed_kind hty h with ⟨b, s, hk⟩ | hk | ⟨_, width, field, _, h, hnt, hn⟩
    · simp only [hk] at ht; exact ht.2.1
    · simp only [hk] at ht; exact ht.2.1
    · cases h
      rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
      · simp only [hk] at ht
        cases fuel' with
        | zero => exact ht.elim
        | succ fuel' => simp only [hnt] at ht; exact ih hn ht

theorem lane_claims : ∀ (fuel : Nat) {fuel' need : Nat} {space : AddressSpace} {ty : TypeId},
    laneNeed prog fuel ty = some need → claims prog fuel' space ty space = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' need space ty h
    obtain ⟨info, hty⟩ : ∃ info, prog.types[ty]? = some info := by
      cases hty : prog.types[ty]? with
      | none => unfold laneNeed at h; simp [hty] at h
      | some info => exact ⟨info, rfl⟩
    unfold claims
    rcases laneNeed_kind hty h with ⟨b, s, hk⟩ | hk | ⟨_, _, _, _, h, _⟩
    · simp [hty, hk]
    · simp [hty, hk]
    · cases h
  | succ fuel ih =>
    intro fuel' need space ty h
    obtain ⟨info, hty⟩ : ∃ info, prog.types[ty]? = some info := by
      cases hty : prog.types[ty]? with
      | none => unfold laneNeed at h; simp [hty] at h
      | some info => exact ⟨info, rfl⟩
    unfold claims
    rcases laneNeed_kind hty h with ⟨b, s, hk⟩ | hk | ⟨_, width, field, _, h, hnt, hn⟩
    · simp [hty, hk]
    · simp [hty, hk]
    · cases h
      rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
      · simp only [hty, hk]
        cases fuel' with
        | zero => rfl
        | succ fuel' => simp only [hnt]; exact ih hn

/-- What a lane must be for a value to read back from it. -/
def LaneIn (prog : Program) (lane : Option Lane) (ty : TypeId) : Prop :=
  ∀ l, lane = some l → l.offset + l.width ≤ 32 ∧ (isAccess prog ty = true ∨ 0 < l.width)

theorem laneOk_in {ty : TypeId} {p : Placement} (h : (placementLane p).all (laneOk prog ty) = true) :
    LaneIn prog (placementLane p) ty := by
  intro l hl
  rw [hl, Option.all_some] at h
  unfold laneOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, -⟩, -⟩, -⟩ := h
  refine ⟨h₁, h₂.imp id fun h => ?_⟩
  rw [Option.any_eq_true] at h
  obtain ⟨need, hn, h⟩ := h
  exact Nat.lt_of_lt_of_le (laneNeed_pos hn) (by simpa using h)

theorem not_access {ty : TypeId} {info : TypeInfo} (hty : prog.types[ty]? = some info)
    (h : ∀ k t, info.kind ≠ .capability k t) : isAccess prog ty ≠ true := by
  intro ha
  unfold isAccess kind? at ha
  rw [hty] at ha
  simp only [Option.map_some] at ha
  split at ha
  · rename_i heq; exact h _ _ (Option.some.inj heq)
  · cases ha

theorem newtype_in {lane : Option Lane} {ty : TypeId} {info : TypeInfo} {width : Nat} {field : TypeId}
    (wf : stateTypesOk prog = true) (hty : prog.types[ty]? = some info) (hnt : newtype? info = some (width, field))
    (h : LaneIn prog lane ty) : LaneIn prog (some (lane.getD ⟨0, width, false, false⟩)) field := by
  obtain ⟨-, -, -, hw, hn, -⟩ := newtype_ok wf hty hnt
  intro l hl
  cases lane with
  | none =>
    cases hl
    exact ⟨by simpa using hw, .inr (laneNeed_pos hn)⟩
  | some l' =>
    cases hl
    obtain ⟨h₁, h₂⟩ := h _ rfl
    refine ⟨h₁, .inr (h₂.resolve_left (not_access hty ?_))⟩
    intro k t hk
    rcases newtype_kind hnt with ⟨fs, hk'⟩ | ⟨fs, hk'⟩ | ⟨fs, hk'⟩ <;> rw [hk'] at hk <;> cases hk

theorem stateRead_host {space : AddressSpace} (hsp : StateSpace space) {slot w : Nat} {s s' : σ}
    (laws : StorageLaws host valid) (hv : valid r s) {st' : InterpState}
    (h : Runs (stateWrite host space slot w) st r s () st' s') :
    st' = st ∧ valid r s' ∧ Runs (stateRead host space slot) st r s' (w % 2 ^ 256) st s' := by
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  exact ⟨rfl, laws.write_valid hsp hv hw, stateRead_stateWrite host laws hsp hv hw⟩

theorem single_inv {v y : Value} (h : v.single? = some y) : v = .agg #[y] := by
  cases v <;> simp only [Value.single?, reduceCtorEq] at h
  rename_i xs
  obtain ⟨l⟩ := xs
  match l with
  | [] => cases h
  | [x] => cases h; rfl
  | _ :: _ :: _ => cases h

/-- A scalar packed into a lane's bits is what a load gives of a word that has those bits. -/
theorem packed_load (wf : stateTypesOk prog = true) {tys : Array TypeId} : ∀ (fuel : Nat) {fuel' : Nat}
    {space : AddressSpace} {slot : Nat} {l : Lane} {ty : TypeId} {x : Value} {t : IntTy} {n : Int} {bits : Nat}
    {s s₁ s₂ : σ} {st₁ st₂ : InterpState}, hasStorage prog ty = true → hasType prog tys fuel ty x = true →
    Runs (packedScalar prog fuel' ty x : InterpM ρ σ _) st₁ r s₁ (t, n) st₂ s₂ → l.pack t n = .ok bits →
    0 < l.width → bits < 2 ^ (8 * l.width) ∧ st₂ = st₁ ∧ s₂ = s₁ ∧
      ∀ W, Runs (stateRead host space slot) st r s W st s → l.get W = bits →
        Runs (loadState prog host fuel space slot (some l) ty) st r s x st s := by
  intro fuel
  induction fuel with
  | zero => intro fuel' space slot l ty x t n bits s s₁ s₂ st₁ st₂ _ h; cases h
  | succ fuel ih =>
    intro fuel' space slot l ty x t n bits s s₁ s₂ st₁ st₂ hst hT hr hp hw
    obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 hst
    have hok := stateTypeOk_of wf hty hl
    unfold stateTypeOk at hok
    unfold packedScalar at hr
    obtain ⟨info', _, _, h₁, h₂⟩ := hr.bind_inv
    obtain ⟨hty', rfl, rfl⟩ := Runs.expectSome_inv h₁
    obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
    split at h₂
    · rename_i b sg m hk
      obtain ⟨h, rfl, rfl⟩ := h₂.pure_inv
      cases h
      have hn : (⟨b, sg⟩ : IntTy).fits n = true := by
        obtain ⟨name, kind, _, _, _, _, _, _, _⟩ := info
        cases hk
        simpa only [hasType, hty] using hT
      simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hpat, hlt⟩ := Lane.ofPattern_pack l ⟨b, sg⟩ hw hok.2.1.2 n hn bits hp
      refine ⟨hlt, rfl, rfl, fun W hW hg => ?_⟩
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind, hk]
      refine hW.bind ?_
      rw [hg, hpat]
      exact Runs.pure _
    · rename_i b hk
      obtain ⟨h, rfl, rfl⟩ := h₂.pure_inv
      cases h
      have hfit : (⟨8, false⟩ : IntTy).fits (if b then 1 else 0) = true := by cases b <;> decide
      obtain ⟨hpat, hlt⟩ := Lane.ofPattern_pack l ⟨8, false⟩ hw (by decide) _ hfit bits hp
      refine ⟨hlt, rfl, rfl, fun W hW hg => ?_⟩
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind, hk]
      refine hW.bind ?_
      have : (l.get W != 0) = b := by
        rw [hg]
        have hz : (l.intTy ⟨8, false⟩).ofPattern 0 = 0 := by simp [IntTy.ofPattern, Lane.intTy]
        cases b with
        | true =>
          have : bits ≠ 0 := by rintro rfl; rw [hz] at hpat; cases hpat
          simpa using this
        | false =>
          have : bits = 0 := by
            simp only [IntTy.ofPattern, Lane.intTy, Bool.false_and, Bool.false_eq_true, ite_false] at hpat
            rw [Nat.mod_eq_of_lt hlt] at hpat
            exact_mod_cast hpat
          simp [this]
      rw [this]
      exact Runs.pure _
    · split at h₂
      · exact h₂.malformed_inv.elim
      · split at h₂
        · rename_i y width field hs hnt
          obtain ⟨-, -, hfs, -⟩ := newtype_ok wf hty hnt
          obtain rfl := single_inv hs
          obtain ⟨-, hpart⟩ := hasType_product hty (newtype_fields hnt) hT
          obtain ⟨h₃, h₄, h₅, h₆⟩ := ih (space := space) (slot := slot) (s := s) hfs (hpart field y (by simp)) h₂ hp hw
          refine ⟨h₃, h₄, h₅, fun W hW hg => ?_⟩
          rw [loadState_newtype prog host fuel space slot (some l) ty info hty width field hnt]
          exact (h₆ W hW hg).bind (Runs.pure _)
        · exact h₂.unsupported_inv.elim

/-! ## A value of no slots -/

theorem storable_fields {cap : Nat} {ty : TypeId} {info : TypeInfo} {tys : Array TypeId}
    (hty : prog.types[ty]? = some info) (hf : fieldTys info = some tys) (h : storable prog cap ty = true) :
    (∀ c, info.kind ≠ .closure c) ∧ ∃ cap', ∀ t ∈ tys.toList, storable prog cap' t = true := by
  unfold storable kind? at h
  rw [hty] at h
  cases hk : info.kind <;> simp only [fieldTys, hk, Option.some.injEq, reduceCtorEq] at hf <;>
    simp only [Option.map_some, hk] at h <;> cases cap <;> simp only [Bool.false_eq_true, List.all_eq_true] at h
  · subst hf; exact ⟨by simp, _, h⟩
  · subst hf
    rename_i cap
    refine ⟨by simp, cap, fun t ht => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    exact h f hf

theorem zero_load (wf : stateTypesOk prog = true) {tys : Array TypeId} : ∀ (fuel : Nat) {cap : Nat}
    {space : AddressSpace} {slot : Nat} {ty : TypeId} {v : Value} {s : σ}, hasStorage prog ty = true →
    storable prog cap ty = true → hasType prog tys fuel ty v = true → slotsOf prog ty = 0 →
    Runs (loadState prog host fuel space slot none ty) st r s v st s := by
  intro fuel
  induction fuel with
  | zero => intro cap space slot ty v s _ _ h; cases h
  | succ fuel ih =>
    intro cap space slot ty v s hst hcap hT hz
    obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 hst
    have hok := stateTypeOk_of wf hty hl
    unfold stateTypeOk at hok
    rw [slotsOf_eq hty hl] at hz
    have product (fs : Array TypeId) (hf : fieldTys info = some fs) (xs : Array Value) (hv : v = .agg xs) :
        Runs (loadState prog host (fuel + 1) space slot none ty) st r s v st s := by
      subst hv
      obtain ⟨hnc, cap', hcap'⟩ := storable_fields hty hf hcap
      obtain ⟨hsz, hpart⟩ := hasType_product hty hf hT
      have hnt : newtype? info = none := by
        cases hnt : newtype? info with
        | none => rfl
        | some wf' =>
          have := (newtype_ok wf hty hnt).1
          rw [slotsOf_eq hty hl] at this
          omega
      obtain ⟨places, hp⟩ : ∃ places, layout.fields = some places := by
        cases hp : layout.fields with
        | some places => exact ⟨places, rfl⟩
        | none =>
          cases hk : info.kind <;> simp [hk, hnt, hp, hf] at hok <;> simp [fieldTys, hk] at hf
          exact absurd hk (hnc _)
      have hp' : info.storage.bind (·.fields) = some places := by rw [hl]; exact hp
      obtain ⟨hparts, -, -, hsz', -⟩ := product_ok wf hty hnt hf hp'
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind]
      have run : Runs (do
          let fields ← (← zipExact info.name fs places).toList.mapM fun (fieldTy, p) =>
            loadState prog host fuel (pinnedSpace prog fieldTy space) ((slot + p.slot) % wordMod)
              (placementLane p) fieldTy
          pure (Value.agg fields.toArray)) st r s (.agg xs) st s := by
        unfold zipExact
        simp only [hsz', BEq.rfl, ite_true, pure_bind]
        refine (mapM_runs (vs := xs.toList) (by simp; omega) ?_).bind (by exact Runs.pure _)
        rintro i ⟨t, p⟩ x hi hx
        rw [Array.getElem?_toList, Array.getElem?_zip_eq_some] at hi
        rw [Array.getElem?_toList] at hx
        obtain ⟨h₁, h₂, h₃, -⟩ := hparts i t p hi.1 hi.2
        rw [slotsOf_eq hty hl, hz] at h₂ h₃
        have hln : placementLane p = none := by
          cases hln : placementLane p with
          | none => rfl
          | some l => exact absurd (h₃ (by rw [← placementLane_isSome, hln]; rfl)) (by omega)
        simp only [hln]
        exact ih h₁ (hcap' t (List.mem_of_getElem? (i := i) (by simpa using hi.1)))
          (hpart t x (Array.mem_toList_iff.2 (Array.mem_of_getElem? (i := i)
            (by rw [Array.getElem?_zip_eq_some]; exact ⟨hi.1, hx⟩)))) (by omega)
      cases hk : info.kind <;> simp only [fieldTys, hk, Option.some.injEq, reduceCtorEq] at hf <;>
        subst hf <;> simpa only [hnt, hp', fieldTys, hk, expectSome, pure_bind] using run
    obtain ⟨name, kind, mem, sto, pin, a₁, a₂, a₃, a₄⟩ := info
    cases kind
    case tuple fs =>
      cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT
      exact product fs rfl _ rfl
    case closure fs =>
      exact absurd rfl ((storable_fields (tys := fs) hty rfl hcap).1 fs)
    case struct fs =>
      cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT
      exact product _ rfl _ rfl
    case array elem len =>
      cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT
      rename_i xs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok hT
      obtain ⟨hlen, hall⟩ := hT
      obtain ⟨info', layout', hty', hl'⟩ := hasStorage_iff.1 hok.2.1
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind, hty', hl', map_pure]
      refine (mapM_runs (vs := xs.toList) (by simp [hlen]) ?_).bind (by exact Runs.pure _)
      intro i j x hi hx
      have hmem : x ∈ xs := Array.mem_of_getElem? (i := i) (by simpa using hx)
      have hlt : 0 < len := by have := (Array.getElem?_eq_some_iff.1 (by simpa using hx : xs[i]? = some x)).1; omega
      obtain ⟨cap', hc⟩ : ∃ cap', storable prog cap' elem = true := by
        unfold storable kind? at hcap
        simp only [hty, Option.map_some] at hcap
        cases cap with
        | zero => cases hcap
        | succ cap => exact ⟨cap, hcap⟩
      refine ih hok.2.1 hc (Array.all_eq_true'.1 hall x hmem) ?_
      have : len * slotsOf prog elem = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    case item =>
      cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind]
      exact Runs.pure _
    case int | bool | ptr | string | «enum» =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      omega
    all_goals
      unfold storable kind? at hcap
      simp [hty] at hcap

/-! ## The round trip -/

/-- A load of a place keeps its result over a store at a place whose region it shares no byte with. -/
theorem holds_keep (wf : stateTypesOk prog = true) (laws : StorageLaws host valid) {tys : Array TypeId} {p q : Placed}
    (okp : PlacedOk prog p) (okq : PlacedOk prog q)
    (hapart : ∀ sp n k, StateSpace sp → Claim prog p sp n k → Claim prog q sp n k → False)
    {fuel fuel' typing : Nat} {v x : Value} {s s' : σ} {st' : InterpState}
    (hv : hasType prog tys typing p.ty v = true) (hval : valid r s)
    (hload : Runs (loadState prog host fuel' q.space q.slot q.lane q.ty) st r s x st s)
    (hstore : Runs (storeState prog host fuel p.space p.slot p.lane p.ty v) st r s () st' s') :
    Runs (loadState prog host fuel' q.space q.slot q.lane q.ty) st r s' x st s' :=
  (store_load_apart laws tys okp.space okq.space okp.slot okq.slot hv
    (fun sp n k h h' => hapart sp n k (touch_state _ okp.space h)
      (touch_claim wf _ _ _ _ _ _ okp.storage okp.lane okp.slot sp n k h)
      (touch_claim wf _ _ _ _ _ _ okq.storage okq.lane okq.slot sp n k h')) hval hload hstore).2.2

/-- A read of a slot that a store's region does not meet keeps its result. -/
theorem read_keep (wf : stateTypesOk prog = true) (laws : StorageLaws host valid) {tys : Array TypeId} {p : Placed}
    (okp : PlacedOk prog p) {space : AddressSpace} {slot : Nat} (hsp : StateSpace space) (hn : slot < wordMod)
    (hne : ∀ sp n k, Claim prog p sp n k → n ≠ slot)
    {fuel typing : Nat} {v : Value} {w : Nat} {s s' : σ} {st' : InterpState}
    (hv : hasType prog tys typing p.ty v = true) (hval : valid r s)
    (hread : Runs (stateRead host space slot) st r s w st s)
    (hstore : Runs (storeState prog host fuel p.space p.slot p.lane p.ty v) st r s () st' s') :
    Runs (stateRead host space slot) st r s' w st s' := by
  obtain ⟨rfl, hval', ha⟩ := store_keeps laws tys _ p.space p.slot p.lane p.ty v typing okp.space okp.slot hv
    (fun _ _ _ h => h) _ _ _ _ _ hval hstore
  have hkeep := ha.mono (R' := fun _ n _ => n = slot) fun sp n k h h' =>
    hne sp n k (touch_claim wf _ _ _ _ _ _ okp.storage okp.lane okp.slot sp n k h') h
  obtain ⟨-, -, hlt, w', h₃, hlt', e⟩ := read_local laws hval hval' hkeep hsp hn hread
  obtain rfl : w' = w := word_ext hlt hlt' fun b hb => e b hb rfl
  exact h₃

/-- The payload of an enum does not meet its tag's slot. -/
theorem payload_ne_tag (wf : stateTypesOk prog = true) {p q : Placed} {w i : Nat} (okp : PlacedOk prog p)
    (hq : PartAt prog p (.variant w i) q) {sp : AddressSpace} {m k : Nat} (h : Claim prog q sp m k) : m ≠ p.slot := by
  intro e
  obtain ⟨info, hty, -, variants, variant, hk, hv, hi, -, hslot⟩ := hq
  obtain ⟨-, ⟨d, hd, hm⟩, -⟩ := h
  obtain ⟨info', layout, hty', hl⟩ := hasStorage_iff.1 okp.storage
  obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
  have hok := stateTypeOk_of wf hty hl
  unfold stateTypeOk at hok
  simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hvo := List.all_eq_true.1 hok.2.2 _ (List.mem_of_getElem? (i := w) (by simpa using hv))
  rw [Bool.and_eq_true, decide_eq_true_eq] at hvo
  have b := variantSlot_lt (prog := prog) (tys := variant.fields.toList) (i := i) (by simpa using hi) hd
  have hle : layout.slots ≤ wordMod := hok.1
  rw [hm, hslot, add_mod_add] at e
  have := offset_inj (base := p.slot) (y := 0) (by omega) wordMod_pos (e.trans (Nat.mod_eq_of_lt okp.slot).symm)
  unfold variantSlot at this
  omega

theorem real_slots (wf : stateTypesOk prog = true) {fuel need : Nat} {ty : TypeId} (hst : hasStorage prog ty = true)
    (h : laneNeed prog fuel ty = some need) : 1 ≤ slotsOf prog ty := by
  obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 hst
  have hok := stateTypeOk_of wf hty hl
  unfold stateTypeOk at hok
  rcases laneNeed_kind hty h with ⟨b, s, hk⟩ | hk | ⟨_, width, field, _, -, hnt, -⟩
  · simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok; rw [slotsOf_eq hty hl]; exact hok.2.1.1
  · simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok; rw [slotsOf_eq hty hl]; exact hok.2
  · rw [(newtype_ok wf hty hnt).1]; decide

theorem packed_real {fuel : Nat} {ty : TypeId} {x : Value} {out : IntTy × Int} {s s' : σ} {st' : InterpState} {l : Lane}
    (hlane : laneOk prog ty l = true) (h : Runs (packedScalar prog fuel ty x : InterpM ρ σ _) st r s out st' s') :
    isAccess prog ty ≠ true ∧ ∃ fuel need, laneNeed prog fuel ty = some need := by
  have ha : isAccess prog ty ≠ true := by
    intro ha
    unfold packedScalar at h
    obtain ⟨info, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨hty, rfl, rfl⟩ := Runs.expectSome_inv h₁
    obtain ⟨k, t, hk⟩ : ∃ k t, info.kind = .capability k t := by
      unfold isAccess kind? at ha
      rw [hty] at ha
      simp only [Option.map_some] at ha
      split at ha
      · rename_i k t heq; exact ⟨k, t, Option.some.inj heq⟩
      · cases ha
    simp only [hk] at h₂
    cases fuel with
    | zero => exact h₂.malformed_inv
    | succ fuel =>
      simp only [newtype_none (info := info) (by simp [fieldTys, hk])] at h₂
      split at h₂
      · rename_i h; cases h
      · exact h₂.unsupported_inv
  refine ⟨ha, ?_⟩
  unfold laneOk at hlane
  simp only [Bool.and_eq_true, Bool.or_eq_true, ha, false_or] at hlane
  have hn := hlane.1.1.1.2.resolve_left (by simp)
  rw [Option.any_eq_true] at hn
  obtain ⟨need, hn, -⟩ := hn
  exact ⟨_, need, hn⟩

/-- A value of a `storable` type stored at a place is what a load there gives. -/
theorem round_trip (wf : stateTypesOk prog = true) (laws : StorageLaws host valid) {tys : Array TypeId} :
    ∀ (fuel : Nat) {cap : Nat} (p : Placed) {v : Value} {s s' : σ} {st' : InterpState}, PlacedOk prog p →
      LaneIn prog p.lane p.ty → storable prog cap p.ty = true → hasType prog tys fuel p.ty v = true → valid r s →
      Runs (storeState prog host fuel p.space p.slot p.lane p.ty v) st r s () st' s' →
      st' = st ∧ valid r s' ∧ Runs (loadState prog host fuel p.space p.slot p.lane p.ty) st r s' v st s' := by
  intro fuel
  induction fuel with
  | zero => intro cap p v s s' st' _ _ _ h; cases h
  | succ fuel ih =>
    intro cap p v s s' st' ok hin hcap hT hval h
    obtain ⟨rfl, hval', -⟩ := store_keeps laws tys _ p.space p.slot p.lane p.ty v _ ok.space ok.slot hT
      (fun _ _ _ h => h) _ _ _ _ _ hval h
    refine ⟨rfl, hval', ?_⟩
    obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 ok.storage
    have hok := stateTypeOk_of wf hty hl
    unfold stateTypeOk at hok
    -- A product that is no newtype.
    have product (fs : Array TypeId) (hf : fieldTys info = some fs) (hnt : newtype? info = none) (xs : Array Value)
        (hv : v = .agg xs) :
        Runs (loadState prog host (fuel + 1) p.space p.slot p.lane p.ty) st' r s' v st' s' := by
      subst hv
      obtain ⟨hnc, cap', hcap'⟩ := storable_fields hty hf hcap
      obtain ⟨hsz, hpart⟩ := hasType_product hty hf hT
      obtain ⟨places, hp⟩ : ∃ places, layout.fields = some places := by
        cases hp : layout.fields with
        | some places => exact ⟨places, rfl⟩
        | none =>
          cases hk : info.kind <;> simp [hk, hnt, hp, hf] at hok <;> simp [fieldTys, hk] at hf
          exact absurd hk (hnc _)
      have hp' : info.storage.bind (·.fields) = some places := by rw [hl]; exact hp
      obtain ⟨hparts, hap, hap', hsz', hlr⟩ := product_ok wf hty hnt hf hp'
      have hle := slots_le wf p.ty
      let q : Part → Placed := fun d =>
        ⟨pinnedSpace prog d.1.1 p.space, (p.slot + d.1.2.slot) % wordMod, placementLane d.1.2, d.1.1⟩
      let At : Nat → Part → Prop := fun i d => fs[i]? = some d.1.1 ∧ places[i]? = some d.1.2
      have hq : ∀ {i d}, At i d → PartAt prog p (.field i) (q d) := fun {i d} h =>
        ⟨info, hty, rfl, fs, hf, h.1, by simp only [hnt]; exact ⟨places, d.1.2, hp', h.2, rfl, rfl⟩⟩
      have okq : ∀ {i d}, At i d → PlacedOk prog (q d) := fun h => ((hq h).within wf ok).1
      let all : List Part := ((fs.zip places).zip xs).toList
      have hget : ∀ (i : Nat) (d : Part), all[i]? = some d → At i d ∧ xs[i]? = some d.2 := by
        rintro i ⟨⟨t, pl⟩, x⟩ hi
        rw [Array.getElem?_toList, Array.getElem?_zip_eq_some, Array.getElem?_zip_eq_some] at hi
        exact ⟨⟨hi.1.1, hi.1.2⟩, hi.2⟩
      have hmem : ∀ d ∈ all, ∃ i, At i d ∧ hasType prog tys fuel d.1.1 d.2 = true := fun d hd => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
        obtain ⟨h₁, h₂⟩ := hget i d hi
        exact ⟨i, h₁, hpart _ _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? (i := i)
          (by rw [Array.getElem?_zip_eq_some]; exact ⟨h₁.1, h₂⟩)))⟩
      -- The state space of a part in a lane is the whole's.
      have hlane : ∀ {i d l}, At i d → placementLane d.1.2 = some l → laneOk prog d.1.1 l = true ∧
          pinnedSpace prog d.1.1 p.space = p.space ∧ d.1.2.slot < slotsOf prog p.ty := fun {i d l} h hl => by
        obtain ⟨-, -, h₁, h₂⟩ := hparts i _ _ h.1 h.2
        rw [hl, Option.all_some] at h₂
        have h₃ := h₂
        unfold laneOk at h₃
        simp only [Bool.and_eq_true] at h₃
        exact ⟨h₂, pinnedSpace_none h₃.2 _, h₁ (by rw [← placementLane_isSome, hl]; rfl)⟩
      have lanes_apart : ∀ (i j : Nat) (d e : Part) (l m : Lane), i < j → At i d → At j e →
          (∃ fuel need, laneNeed prog fuel d.1.1 = some need) → (∃ fuel need, laneNeed prog fuel e.1.1 = some need) →
          placementLane d.1.2 = some l → placementLane e.1.2 = some m → d.1.2.slot = e.1.2.slot →
          l.offset + l.width ≤ m.offset ∨ m.offset + m.width ≤ l.offset := by
        intro i j d e l m hij hi hj ⟨_, _, hd⟩ ⟨_, _, he⟩ hl hm hs
        have hall : allApart prog (placedParts prog p.space fs.toList places.toList) = true := by
          rcases ok.space with h | h <;> rw [h] <;> assumption
        have get (i : Nat) (d : Part) (h : At i d) : (placedParts prog p.space fs.toList places.toList)[i]? =
            some ⟨pinnedSpace prog d.1.1 p.space, d.1.2.slot, placementLane d.1.2, d.1.1⟩ := by
          have hz : (fs.toList.zip places.toList)[i]? = some (d.1.1, d.1.2) :=
            List.getElem?_zip_eq_some.2 ⟨by simpa using h.1, by simpa using h.2⟩
          unfold placedParts
          rw [List.getElem?_map, hz]; rfl
        have ha := allApart_get hall hij (get i d hi) (get j e hj)
        have s₁ := real_slots wf (okq hi).storage hd
        have s₂ := real_slots wf (okq hj).storage he
        unfold apart at ha
        simp only [(hlane hi hl).2.1, (hlane hj hm).2.1, hl, hm, lanesApart, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at ha
        have c₁ := lane_claims (fuel' := typeFuel prog) (space := p.space) _ hd
        have c₂ := lane_claims (fuel' := typeFuel prog) (space := p.space) _ he
        change 1 ≤ slotsOf prog d.1.1 at s₁
        change 1 ≤ slotsOf prog e.1.1 at s₂
        rcases ha with ((h | h) | h) | h
        · omega
        · omega
        · exact h.2
        · rcases ok.space with hsp | hsp <;> rw [hsp] at c₁ c₂ h
          · simp [c₁, c₂] at h
          · simp [c₁, c₂] at h
      let good : Part → σ → Prop := fun d s =>
        Runs (loadState prog host fuel (q d).space (q d).slot (q d).lane (q d).ty) st' r s d.2 st' s
      have main := product_loads (valid := valid) (r := r) (st := st') (all := all)
        (what := s!"storage layout of a field of {info.name}")
        (write := fun n w => stateWrite host p.space ((p.slot + n) % wordMod) w)
        (store := fun fieldTy pl x => storeState prog host fuel (pinnedSpace prog fieldTy p.space)
          ((p.slot + pl.slot) % wordMod) none fieldTy x)
        (pack := fun fieldTy l x => do
          let (t, n) ← packedScalar prog fuel fieldTy x
          liftOp (l.pack t n))
        (good := good)
        (Packs := fun d l bits => ∀ s W, Runs (stateRead host p.space (q d).slot) st' r s W st' s → l.get W = bits →
          Runs (loadState prog host fuel p.space (q d).slot (some l) d.1.1) st' r s d.2 st' s)
        (Real := fun d => ∃ fuel need, laneNeed prog fuel d.1.1 = some need)
        (R := fun d e => ∃ i j, i ≠ j ∧ At i d ∧ At j e ∧ hasType prog tys fuel e.1.1 e.2 = true)
        (fun c w s s' st'' hv hr => by
          obtain ⟨h₁, h₂, -⟩ := stateRead_host ok.space laws hv hr
          exact ⟨h₁, h₂⟩)
        (fun d hd l bits s s' st'' hl hr => by
          obtain ⟨i, hi, hx⟩ := hmem d hd
          obtain ⟨⟨t, n⟩, _, _, h₁, h₂⟩ := hr.bind_inv
          obtain ⟨hpk, rfl, rfl⟩ := h₂.liftOp_inv
          obtain ⟨hlo, hpin, -⟩ := hlane hi hl
          obtain ⟨hna, hreal⟩ := packed_real hlo h₁
          have hw := ((laneOk_in (p := d.1.2) (by rw [hl]; exact hlo)) l hl).2.resolve_left hna
          obtain ⟨h₃, -, -, -⟩ := packed_load (host := host) (r := r) (st := st') (s := s) (space := p.space) (slot := 0) wf fuel
            (okq hi).storage hx h₁ hpk hw
          obtain ⟨-, rfl, rfl, -⟩ := packed_load (host := host) (r := r) (st := st') (s := s) (space := p.space) (slot := 0) wf fuel
            (okq hi).storage hx h₁ hpk hw
          refine ⟨rfl, rfl, h₃, fun s W hW hg => ?_, hreal⟩
          exact (packed_load wf fuel (okq hi).storage hx h₁ hpk hw).2.2.2 W hW hg)
        (fun d hd l bits w s s' st'' hl hP hg hv hr => by
          obtain ⟨i, hi, hx⟩ := hmem d hd
          obtain ⟨hlo, hpin, -⟩ := hlane hi hl
          obtain ⟨-, -, hread⟩ := stateRead_host ok.space laws hv hr
          have := hP _ _ hread (by
            rw [Lane.get_mod l ((laneOk_in (p := d.1.2) (by rw [hl]; exact hlo)) l hl).1, hg])
          show Runs (loadState prog host fuel (pinnedSpace prog d.1.1 p.space) _ (placementLane d.1.2) d.1.1) _ _ _ _ _ _
          rw [hpin, hl]; exact this)
        (fun d hd e he w s s' st'' hel hre hor hv hg hr => by
          obtain ⟨i, hi, -⟩ := hmem d hd
          obtain ⟨j, hj, -⟩ := hmem e he
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hel
          obtain ⟨hlo, hpin, hlt⟩ := hlane hj hl
          obtain ⟨fe, need, hneed⟩ := hre
          have hwr : Writes host valid r (fun sp n _ => sp = p.space ∧ n = (q e).slot)
              (stateWrite host p.space (q e).slot w) :=
            Writes.write laws ok.space _ (okq hj).slot fun k => ⟨rfl, rfl⟩
          obtain ⟨rfl, hv', ha⟩ := hwr _ _ _ _ _ hv hr
          refine (load_local laws hv hv' (ha.mono (R' := Touch prog fuel (q d).space (q d).slot (q d).lane (q d).ty)
            fun sp n k ht => ?_) fuel (q d).space (q d).slot (q d).lane (q d).ty (okq hi).space (okq hi).slot
            (fun _ _ _ h => h) _ _ _ _ hg).2.2
          rintro ⟨rfl, hn⟩
          by_cases hnl : placementLane d.1.2 = none
          · -- A part in no lane takes all bytes of its slots, so the lane's too.
            obtain ⟨c₁, c₂, -⟩ := touch_claim wf _ _ _ _ _ (typeFuel prog) (okq hi).storage (okq hi).lane (okq hi).slot
              _ n k ht
            have cd : Claim prog (q d) p.space n l.offset := ⟨c₁, c₂, by
              show laneSet (placementLane d.1.2) _; rw [hnl]; trivial⟩
            have ce : Claim prog (q e) p.space n l.offset := by
              refine ⟨?_, ⟨0, real_slots wf (okq hj).storage hneed, ?_⟩, ?_⟩
              · show claims prog _ (pinnedSpace prog e.1.1 p.space) e.1.1 p.space = true
                rw [hpin]; exact lane_claims _ hneed
              · rw [hn, Nat.add_zero, Nat.mod_eq_of_lt (okq hj).slot]
              · show laneSet (placementLane e.1.2) _
                rw [hl]
                intro hs
                have hw := ((laneOk_in (p := e.1.2) (by rw [hl]; exact hlo)) l hl).2
                rcases (okq hj).lane l hl hs with ⟨-, h | ⟨_, _, -, h⟩⟩
                · exfalso
                  unfold isAccess at h
                  obtain ⟨einfo, _, hety, -⟩ := hasStorage_iff.1 (okq hj).storage
                  refine not_access hety (fun k t hk => ?_) h
                  rcases laneNeed_kind hety hneed with ⟨_, _, hk'⟩ | hk' | ⟨_, _, _, _, -, hnt', -⟩
                  · rw [hk'] at hk; cases hk
                  · rw [hk'] at hk; cases hk
                  · rcases newtype_kind hnt' with ⟨_, hk'⟩ | ⟨_, hk'⟩ | ⟨_, hk'⟩ <;> rw [hk'] at hk <;> cases hk
                · exact ⟨Nat.le_refl _, by omega⟩
            refine (hq hi).apart wf ok ?_ (hq hj) ok.space cd ce
            rintro rfl
            have := hi.2.symm.trans hj.2
            rw [Option.some.inj this, hl] at hnl
            cases hnl
          · obtain ⟨hne, fd, need', hneed'⟩ := hor.resolve_left hnl
            have hn' := touch_lane _ hneed' ht
            rw [hn] at hn'
            obtain ⟨m, hld⟩ := Option.ne_none_iff_exists'.1 hnl
            have hlt' := (hlane hi hld).2.2
            exact hne (offset_inj (base := p.slot) (by omega) (by omega) hn').symm)
        (fun d hd s s' st'' hl hv hr => by
          obtain ⟨i, hi, hx⟩ := hmem d hd
          have := ih (cap := cap') (q d) (v := d.2) (s := s) (s' := s') (st' := st'') (okq hi)
            (by intro l hl'; change placementLane d.1.2 = some l at hl'; rw [hl] at hl'; cases hl')
            (hcap' _ (List.mem_of_getElem? (i := i) (by simpa using hi.1))) hx hv (by
              show Runs (storeState prog host fuel _ _ (placementLane d.1.2) _ _) _ _ _ _ _ _; rw [hl]; exact hr)
          exact this)
        (fun d e hR s s' st'' hl hv hg hr => by
          obtain ⟨i, j, hij, hi, hj, hx⟩ := hR
          refine holds_keep (fuel := fuel) (v := e.2) (st' := st'') wf laws (okq hj) (okq hi)
            (fun sp n k hsp c c' => (hq hj).apart wf ok (show Key.Apart (.field j) (.field i) from Ne.symm hij) (hq hi) hsp c c') hx hv hg ?_
          show Runs (storeState prog host fuel _ _ (placementLane e.1.2) _ _) _ _ _ _ _ _
          rw [hl]; exact hr)
        (fun d hd s hl hz => by
          obtain ⟨i, hi, hx⟩ := hmem d hd
          show Runs (loadState prog host fuel _ _ (placementLane d.1.2) _) _ _ _ _ _ _
          rw [hl]
          exact zero_load wf fuel (okq hi).storage (hcap' _ (List.mem_of_getElem? (i := i) (by simpa using hi.1))) hx hz)
        (fun d e hR hd he l m hl hm hs => by
          obtain ⟨i, j, hij, hi, hj, -⟩ := hR
          rcases Nat.lt_or_gt_of_ne hij with h | h
          · exact lanes_apart i j d e l m h hi hj hd he hl hm hs
          · exact (lanes_apart j i e d m l h hj hi he hd hm hl hs.symm).symm)
      unfold storeState typeInfo at h
      unfold loadState typeInfo
      simp only [expectSome, hty, pure_bind] at h ⊢
      have h' : Runs (do
          let pairs ← zipExact info.name (← zipExact info.name fs places) xs
          storeProductFields prog s!"storage layout of a field of {info.name}"
            (fun n w => stateWrite host p.space ((p.slot + n) % wordMod) w)
            (fun fieldTy pl x => storeState prog host fuel (pinnedSpace prog fieldTy p.space)
              ((p.slot + pl.slot) % wordMod) none fieldTy x)
            (fun fieldTy l x => do
              let (t, n) ← packedScalar prog fuel fieldTy x
              liftOp (l.pack t n)) 0 none pairs.toList) st' r s () st' s' := by
        cases hk : info.kind <;> simp only [fieldTys, hk, Option.some.injEq, reduceCtorEq] at hf <;>
          subst hf <;> simpa only [hk, hnt, hp', fieldTys, expectSome, pure_bind] using h
      obtain ⟨z, _, _, h₁, h₂⟩ := h'.bind_inv
      obtain ⟨-, rfl, e₁, e₂⟩ := h₁.zipExact_inv
      obtain rfl := e₁.symm
      obtain rfl := e₂.symm
      obtain ⟨z, _, _, h₃, h₄⟩ := h₂.bind_inv
      obtain ⟨-, rfl, e₁, e₂⟩ := h₃.zipExact_inv
      obtain rfl := e₁.symm
      obtain rfl := e₂.symm
      obtain ⟨-, -, hgood⟩ := main all [] [] 0 none _ _ _ (by simp) (by
          rw [List.nil_append, List.pairwise_iff_getElem]
          intro i j hi hj hij
          have h₁ := List.getElem?_eq_getElem hi
          have h₂ := List.getElem?_eq_getElem hj
          obtain ⟨j', h₃, h₄⟩ := hmem _ (List.getElem_mem hj)
          exact ⟨i, j, by omega, (hget i _ h₁).1, (hget j _ h₂).1, h₄⟩) (by
          have : all.map (·.1) = fs.toList.zip places.toList := by
            show ((fs.zip places).zip xs).toList.map (·.1) = _
            rw [Array.toList_zip, List.map_fst_zip (by simp; omega), Array.toList_zip]
          rw [this]; exact hlr) (by simp) (by intro w hw; cases hw) hval h₄
      have run : Runs (do
          let fields ← (← zipExact info.name fs places).toList.mapM fun (fieldTy, pl) =>
            loadState prog host fuel (pinnedSpace prog fieldTy p.space) ((p.slot + pl.slot) % wordMod)
              (placementLane pl) fieldTy
          pure (Value.agg fields.toArray)) st' r s' (.agg xs) st' s' := by
        unfold zipExact
        simp only [hsz', BEq.rfl, ite_true, pure_bind]
        refine (mapM_runs (vs := xs.toList) (by simp; omega) ?_).bind (by exact Runs.pure _)
        rintro i ⟨t, pl⟩ x hi hx
        have : all[i]? = some ((t, pl), x) := by
          rw [Array.getElem?_toList, Array.getElem?_zip_eq_some]
          exact ⟨by rw [← Array.getElem?_toList]; exact hi, by simpa using hx⟩
        exact hgood ((t, pl), x) (by simpa using List.mem_of_getElem? this)
      cases hk : info.kind <;> simp only [fieldTys, hk, Option.some.injEq, reduceCtorEq] at hf <;>
        subst hf <;> simpa only [hk, hnt, hp', fieldTys, expectSome, pure_bind] using run
    cases hnt : newtype? info with
    | some wf' =>
      obtain ⟨width, field⟩ := wf'
      obtain ⟨-, -, hfs, -, -, hpin⟩ := newtype_ok wf hty hnt
      obtain ⟨x, rfl⟩ : ∃ x, v = .agg #[x] := by
        obtain ⟨name, kind, _, _, _, _, _, _, _⟩ := info
        obtain ⟨xs, rfl⟩ : ∃ xs, v = .agg xs := by
          rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> cases hk <;> cases v <;>
            simp only [hasType, hty, Bool.false_eq_true] at hT <;> exact ⟨_, rfl⟩
        obtain ⟨hsz, -⟩ := hasType_product hty (newtype_fields hnt) hT
        obtain ⟨x, rfl⟩ : ∃ x, xs = #[x] := Array.size_eq_one_iff.1 (by simpa using hsz.symm)
        exact ⟨x, rfl⟩
      obtain ⟨-, hpart⟩ := hasType_product hty (newtype_fields hnt) hT
      obtain ⟨-, cap', hcap'⟩ := storable_fields hty (newtype_fields hnt) hcap
      rw [storeState_newtype prog host fuel p.space p.slot p.lane p.ty info hty width field hnt x] at h
      rw [loadState_newtype prog host fuel p.space p.slot p.lane p.ty info hty width field hnt]
      obtain ⟨-, -, h'⟩ := ih (cap := cap') ⟨p.space, p.slot, some (p.lane.getD ⟨0, width, false, false⟩), field⟩
        ⟨ok.space, ok.slot, hfs, newtype_fits hty hnt ok.lane⟩ (newtype_in wf hty hnt hin) (hcap' field (by simp))
        (hpart field x (by simp)) hval h
      exact h'.bind (Runs.pure _)
    | none =>
      have hT' := hT
      obtain ⟨name, kind, mem, sto, pin, a₁, a₂, a₃, a₄⟩ := info
      cases kind
      case int bits signed =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        rename_i n
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        cases hlane : p.lane with
        | none =>
          rw [hlane] at h
          exact (storeState_loadState_int prog host laws fuel ok.space p.slot p.ty _ bits signed hty rfl hok.2.1.2
            hok.2.2 n hT' _ _ _ _ _ hval h).2
        | some l =>
          rw [hlane] at h
          obtain ⟨h₁, h₂⟩ := hin l hlane
          exact (storeState_loadState_lane prog host laws fuel ok.space p.slot l
            (h₂.resolve_left (not_access hty (by simp))) h₁ p.ty _ bits signed hty rfl hok.2.1.2 n hT' _ _ _ _ _ hval h).2
      case bool =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        rename_i b
        cases hlane : p.lane with
        | none =>
          rw [hlane] at h
          exact (storeState_loadState_bool prog host laws fuel ok.space p.slot p.ty _ hty rfl b _ _ _ _ _ hval h).2
        | some l =>
          rw [hlane] at h
          obtain ⟨h₁, h₂⟩ := hin l hlane
          exact (storeState_loadState_lane_bool prog host laws fuel ok.space p.slot l
            (h₂.resolve_left (not_access hty (by simp))) h₁ p.ty _ hty rfl b _ _ _ _ _ hval h).2
      case ptr t space =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true, decide_eq_true_eq] at hT'
        rename_i a
        unfold storeState typeInfo at h
        unfold loadState typeInfo
        simp only [expectSome, hty, pure_bind] at h ⊢
        obtain ⟨-, -, hr⟩ := stateRead_host ok.space laws hval h
        rw [Nat.mod_eq_of_lt hT'] at hr
        exact hr.bind (Runs.pure _)
      case string capacity =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true, decide_eq_true_eq] at hT'
        unfold storeState typeInfo at h
        unfold loadState typeInfo
        simp only [expectSome, hty, pure_bind] at h ⊢
        obtain ⟨-, -, hr⟩ := stateRead_host ok.space laws hval h
        rw [Nat.mod_eq_of_lt hT'] at hr
        exact hr.bind (Runs.pure _)
      case item =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        unfold loadState typeInfo
        simp only [expectSome, hty, pure_bind]
        exact Runs.pure _
      case array elem len =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        rename_i xs
        obtain ⟨hlen, hall⟩ := hasType_array hty rfl hT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨einfo, elayout, hety, hel⟩ := hasStorage_iff.1 hok.2.1
        obtain ⟨cap', hc⟩ : ∃ cap', storable prog cap' elem = true := by
          unfold storable kind? at hcap
          simp only [hty, Option.map_some] at hcap
          cases cap with
          | zero => cases hcap
          | succ cap => exact ⟨cap, hcap⟩
        let q : Nat → Placed := fun i =>
          ⟨pinnedSpace prog elem p.space, (p.slot + i * elayout.slots) % wordMod, none, elem⟩
        have hq : ∀ i, i < len → PartAt prog p (.index i) (q i) := fun i hi =>
          ⟨_, hty, rfl, elem, len, rfl, hi, rfl, rfl, by rw [slotsOf_eq hety hel]⟩
        unfold storeState typeInfo at h
        unfold loadState typeInfo
        simp only [expectSome, hty, pure_bind, hety, hel, map_pure] at h ⊢
        have hidx : ∀ a ∈ xs.toList.zipIdx, xs.toList[a.2]? = some a.1 ∧ a.2 < len := by
          rintro ⟨x, i⟩ ha
          have hi := List.mk_mem_zipIdx_iff_getElem?.1 ha
          exact ⟨hi, by have := (List.getElem?_eq_some_iff.1 hi).1; simpa [hlen] using this⟩
        obtain ⟨-, -, hgood⟩ := forM_loads (valid := valid) (r := r) (st := st')
          (good := fun a s => Runs (loadState prog host fuel (q a.2).space (q a.2).slot (q a.2).lane (q a.2).ty) st' r s
            a.1 st' s)
          (fun a ha s s' st'' hv hr => by
            obtain ⟨hi, hlt⟩ := hidx a ha
            exact ih (cap := cap') (q a.2) ((hq a.2 hlt).within wf ok).1 (by intro l hl; cases hl) hc
              (hall a.1 (List.mem_of_getElem? hi)) hv hr)
          (by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij s s' st'' hv hg hr
            obtain ⟨h₁, h₂⟩ := hidx _ (List.getElem_mem hi)
            obtain ⟨h₃, h₄⟩ := hidx _ (List.getElem_mem hj)
            refine holds_keep wf laws ((hq _ h₄).within wf ok).1 ((hq _ h₂).within wf ok).1 (fun sp n k hsp c c' => ?_)
              (hall _ (List.mem_of_getElem? h₃)) hv hg hr
            refine (hq _ h₄).apart wf ok ?_ (hq _ h₂) hsp c c'
            simp only [List.getElem_zipIdx, Key.Apart, Nat.zero_add]
            omega) hval h
        refine (mapM_runs (vs := xs.toList) (by simp [hlen]) ?_).bind (by exact Runs.pure _)
        intro i j x hi hx
        have hj : j = i := by
          have := List.getElem?_eq_some_iff.1 hi
          obtain ⟨_, h⟩ := this
          simpa using h.symm
        subst hj
        exact hgood (x, j) (List.mk_mem_zipIdx_iff_getElem?.2 hx)
      case «enum» variants =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        rename_i tag xs
        obtain ⟨variant, hvar, hsz, hfield⟩ := hasType_enum hty rfl hT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have htag : tag < variants.size := (Array.getElem?_eq_some_iff.1 hvar).1
        have hvm : variant ∈ variants.toList := List.mem_of_getElem? (i := tag) (by simpa using hvar)
        have hvo := List.all_eq_true.1 hok.2.2 _ hvm
        rw [Bool.and_eq_true] at hvo
        obtain ⟨cap', hc⟩ : ∃ cap', ∀ t ∈ variant.fields.toList, storable prog cap' t = true := by
          unfold storable kind? at hcap
          simp only [hty, Option.map_some] at hcap
          cases cap with
          | zero => cases hcap
          | succ cap => exact ⟨cap, List.all_eq_true.1 (List.all_eq_true.1 hcap _ hvm)⟩
        unfold storeState typeInfo at h
        unfold loadState typeInfo
        simp only [expectSome, hty, pure_bind, hvar] at h ⊢
        obtain ⟨_, _, _, h₁, h₂⟩ := h.bind_inv
        obtain ⟨hst', hv₁, hr₁⟩ := stateRead_host ok.space laws hval h₁
        obtain rfl := hst'.symm
        obtain ⟨pairs, _, _, h₃, h₄⟩ := h₂.bind_inv
        obtain ⟨-, rfl, e₁, e₂⟩ := h₃.zipExact_inv
        obtain rfl := e₁.symm
        obtain rfl := e₂.symm
        have h₅ := storeVariant_inv h₄
        let q : Nat × TypeId × Value → Placed := fun a =>
          ⟨pinnedSpace prog a.2.1 p.space, (p.slot + a.1) % wordMod, none, a.2.1⟩
        have hmap : (variant.fields.zip xs).toList.map (·.1) = variant.fields.toList := by
          rw [Array.toList_zip, List.map_fst_zip (by simp [hsz])]
        have hmap' : (variant.fields.zip xs).toList.map (·.2) = xs.toList := by
          rw [Array.toList_zip, List.map_snd_zip (by simp [hsz])]
        have hat : ∀ (i : Nat) (a : Nat × TypeId × Value),
            (offsets prog 1 (variant.fields.zip xs).toList)[i]? = some a →
            PartAt prog p (.variant tag i) (q a) ∧ hasType prog tys fuel a.2.1 a.2.2 = true ∧
              a.2.1 ∈ variant.fields.toList := by
          rintro i ⟨o, t, x⟩ hi
          obtain ⟨h₁, h₂⟩ := offsets_get hi
          rw [hmap] at h₂
          have hmem := List.mem_of_getElem? h₁
          rw [Array.getElem?_toList, Array.getElem?_zip_eq_some] at h₁
          refine ⟨⟨_, hty, rfl, variants, variant, rfl, hvar, h₁.1, rfl, ?_⟩, hfield t x hmem,
            List.mem_of_getElem? (i := i) (by simpa using h₁.1)⟩
          show _ = (p.slot + variantSlot prog variant.fields.toList i) % wordMod
          rw [h₂]; rfl
        have hmemat : ∀ a ∈ offsets prog 1 (variant.fields.zip xs).toList, ∃ i : Nat,
            PartAt prog p (.variant tag i) (q a) ∧ hasType prog tys fuel a.2.1 a.2.2 = true ∧
              a.2.1 ∈ variant.fields.toList := fun a ha => by
          obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
          exact ⟨i, hat i a hi⟩
        obtain ⟨-, -, hgood⟩ := forM_loads (valid := valid) (r := r) (st := st')
          (good := fun a s => Runs (loadState prog host fuel (q a).space (q a).slot (q a).lane (q a).ty) st' r s
            a.2.2 st' s)
          (fun a ha s s' st'' hv hr => by
            obtain ⟨i, hq, hx, hm⟩ := hmemat a ha
            exact ih (cap := cap') (q a) (hq.within wf ok).1 (by intro l hl; cases hl) (hc _ hm) hx hv hr)
          (by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij s s' st'' hv hg hr
            obtain ⟨hqi, -, -⟩ := hat i _ (List.getElem?_eq_getElem hi)
            obtain ⟨hqj, hx, -⟩ := hat j _ (List.getElem?_eq_getElem hj)
            refine holds_keep wf laws (hqj.within wf ok).1 (hqi.within wf ok).1 (fun sp n k hsp c c' => ?_)
              hx hv hg hr
            exact hqj.apart wf ok (show Key.Apart (.variant tag j) (.variant tag i) from ⟨rfl, by omega⟩) hqi hsp c c') hv₁ h₅
        obtain ⟨-, -, hrtag⟩ := forM_keep (st := st') (r := r)
          (P := fun s => valid r s ∧ Runs (stateRead host p.space p.slot) st' r s (tag % 2 ^ 256) st' s)
          (fun a ha s s' st'' hP hr => by
            obtain ⟨i, hq, hx, hm⟩ := hmemat a ha
            obtain ⟨rfl, hv', -⟩ := ih (cap := cap') (q a) (hq.within wf ok).1 (by intro l hl; cases hl) (hc _ hm) hx
              hP.1 hr
            exact ⟨rfl, hv', read_keep wf laws (hq.within wf ok).1 ok.space ok.slot
              (fun sp n k h => payload_ne_tag wf ok hq h) hx hP.1 hP.2 hr⟩) ⟨hv₁, hr₁⟩ h₅
        refine hrtag.bind ?_
        have e : tag % 2 ^ 256 % 2 ^ enumTagBits variants.size = tag := by
          rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 256), Nat.mod_eq_of_lt (by omega)]
        simp only [e, htag, ↓reduceDIte]
        have hv : variants[tag] = variant := (Array.getElem?_eq_some_iff.1 hvar).2
        rw [hv]
        have hload := loadVariant_runs (what := s!"storage layout of field of {name}") (st := st') (r := r)
          (load := fun at_ fieldTy => loadState prog host fuel (pinnedSpace prog fieldTy p.space)
            ((p.slot + at_) % wordMod) none fieldTy) (l := (variant.fields.zip xs).toList) (at_ := 1) (s := s')
          fun a ha => by
            obtain ⟨i, hq, -, hm⟩ := hmemat a ha
            exact ⟨(hq.within wf ok).1.storage, hgood a ha⟩
        rw [hmap, hmap'] at hload
        exact hload.bind (by exact Runs.pure _)
      case tuple fs =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        exact product fs rfl hnt _ rfl
      case closure fs => exact absurd rfl ((storable_fields (tys := fs) hty rfl hcap).1 fs)
      case struct fs =>
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hT'
        exact product _ rfl hnt _ rfl
      all_goals
        unfold storable kind? at hcap
        simp [hty] at hcap

/-! ## Parts -/

/-- A place whose values read back: what the round trip asks of it. -/
def ReadBack (prog : Program) (p : Placed) : Prop :=
  PlacedOk prog p ∧ LaneIn prog p.lane p.ty ∧ ∃ cap, storable prog cap p.ty = true

theorem PartAt.readBack (wf : stateTypesOk prog = true) {p q : Placed} {key : Key} (h : ReadBack prog p)
    (hq : PartAt prog p key q) : ReadBack prog q := by
  obtain ⟨ok, hin, cap, hcap⟩ := h
  refine ⟨(hq.within wf ok).1, ?_⟩
  obtain ⟨info, hty, -, hq⟩ := hq
  cases key with
  | field i =>
    obtain ⟨tys, hf, hi, hq⟩ := hq
    obtain ⟨-, cap', hc⟩ := storable_fields hty hf hcap
    refine ⟨?_, cap', hc _ (List.mem_of_getElem? (i := i) (by simpa using hi))⟩
    cases hnt : newtype? info with
    | some wf' =>
      obtain ⟨width, field⟩ := wf'
      simp only [hnt] at hq
      obtain ⟨-, -, -, hw, hn, -⟩ := newtype_ok wf hty hnt
      intro l hl
      rcases hq.2 with h | ⟨l', h, -, -, ho, hlw⟩
      · obtain ⟨h₁, h₂⟩ := hin l (h ▸ hl)
        refine ⟨h₁, .inr (h₂.resolve_left (not_access hty ?_))⟩
        intro k t hk
        rcases newtype_kind hnt with ⟨fs, hk'⟩ | ⟨fs, hk'⟩ | ⟨fs, hk'⟩ <;> rw [hk'] at hk <;> cases hk
      · rw [h] at hl
        cases hl
        exact ⟨by omega, .inr (hlw ▸ laneNeed_pos hn)⟩
    | none =>
      simp only [hnt] at hq
      obtain ⟨places, pl, hp, hpi, -, hl⟩ := hq
      rw [hl]
      exact laneOk_in ((product_ok wf hty hnt hf hp).1 i _ pl hi hpi).2.2.2
  | variant v i =>
    obtain ⟨variants, variant, hk, hv, hi, hl, -⟩ := hq
    refine ⟨(by rw [hl]; intro l h; cases h), ?_⟩
    unfold storable kind? at hcap
    simp only [hty, Option.map_some, hk] at hcap
    cases cap with
    | zero => cases hcap
    | succ cap =>
      exact ⟨cap, List.all_eq_true.1 (List.all_eq_true.1 hcap _ (List.mem_of_getElem? (i := v) (by simpa using hv))) _
        (List.mem_of_getElem? (i := i) (by simpa using hi))⟩
  | index n =>
    obtain ⟨elem, len, hk, -, he, hl, -⟩ := hq
    refine ⟨(by rw [hl]; intro l h; cases h), ?_⟩
    unfold storable kind? at hcap
    simp only [hty, Option.map_some, hk] at hcap
    cases cap with
    | zero => cases hcap
    | succ cap => exact ⟨cap, he ▸ hcap⟩

theorem Reach.readBack (wf : stateTypesOk prog = true) {fr : Frame} {p : Placed} {r' : Ref} {ty' : TypeId}
    (h₀ : ReadBack prog p) (h : Reach ρ σ prog fr (.host p.space p.slot p.lane) p.ty r' ty') :
    ∃ q, r' = .host q.space q.slot q.lane ∧ q.ty = ty' ∧ ReadBack prog q := by
  generalize hr : Ref.host p.space p.slot p.lane = r at h
  generalize ht : p.ty = ty at h
  induction h generalizing p with
  | here r ty => exact ⟨p, hr.symm, ht, h₀⟩
  | step bound part _ ih =>
    subst hr ht
    obtain ⟨q, key, hout, -, hq⟩ := refStep_part h₀.1.space bound part
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
    exact ih (hq.readBack wf h₀) rfl rfl

theorem placedField_readBack {f : ContractField} (hsp : StateSpace f.space) (h : fieldOk prog f = true) :
    ReadBack prog (placedField prog f) := by
  refine ⟨(placedField_ok hsp h).1, ?_, ?_⟩
  all_goals
    unfold fieldOk at h
    rw [ite_eq_left (isState_iff.2 hsp)] at h
    unfold stateFieldOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · intro l hl
    have hl : fieldLane f = some l := hl
    unfold fieldLane at hl
    cases hf : f.lane with
    | none => simp [hf] at hl
    | some l' =>
      rw [hf] at hl h
      simp only [Option.bind_some, Option.all_some] at hl h
      split at hl
      · cases hl
        exact laneOk_in (p := ⟨0, some ⟨l'.offset, l'.width⟩, l'.shared, false, l'.partial⟩) h.2 _ (by
          simp [placementLane, *])
      · cases hl
  · exact ⟨_, h.1.1.1.2⟩

end Fe.Link2.ProgramOk
