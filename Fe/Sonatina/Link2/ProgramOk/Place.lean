import Fe.Sonatina.Link2.ProgramOk.Region

/-!
# Parts of a value in contract state, as fe-spec resolves them

`refStep_part` reads off fe-spec's `refStep` where the part a step selects lies (`PartAt`); for a
program whose `stateTypesOk` holds, a part's region lies within the whole's (`PartAt.within`) and
those of two different parts share no byte (`PartAt.apart`).  `Reach` is any number of steps.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type} {prog : Program}

/-- Which part of a value a step selects. -/
inductive Key where
  | field (i : Nat)
  | variant (v i : Nat)
  | index (n : Nat)

/-- Two keys of different parts of one value: two fields, two fields of one variant, two elements. -/
def Key.Apart : Key → Key → Prop
  | .field i, .field j => i ≠ j
  | .variant v i, .variant w j => v = w ∧ i ≠ j
  | .index a, .index b => a ≠ b
  | _, _ => False

/-- `q` is where part `key` of the value at `p` lies. -/
def PartAt (prog : Program) (p : Placed) (key : Key) (q : Placed) : Prop :=
  ∃ info, prog.types[p.ty]? = some info ∧ q.space = pinnedSpace prog q.ty p.space ∧
    match key with
    | .field i => ∃ tys, fieldTys info = some tys ∧ tys[i]? = some q.ty ∧
        match newtype? info with
        | some (width, _) => q.slot = p.slot ∧ (q.lane = p.lane ∨
            ∃ l, q.lane = some l ∧ l.shared = false ∧ (∀ l', p.lane = some l' → l'.partial = false) ∧
              l.offset = 0 ∧ l.width = width)
        | none => ∃ places pl, info.storage.bind (·.fields) = some places ∧ places[i]? = some pl ∧
            q.slot = (p.slot + pl.slot) % wordMod ∧ q.lane = placementLane pl
    | .variant v i => ∃ variants variant, info.kind = .enum variants ∧ variants[v]? = some variant ∧
        variant.fields[i]? = some q.ty ∧ q.lane = none ∧
        q.slot = (p.slot + variantSlot prog variant.fields.toList i) % wordMod
    | .index n => ∃ elem len, info.kind = .array elem len ∧ n < len ∧ q.ty = elem ∧ q.lane = none ∧
        q.slot = (p.slot + n * slotsOf prog elem) % wordMod

/-! ## The region of a part -/

theorem Placed.lane_unshared {lane : Option Lane} (h : ∀ l, lane = some l → l.shared = false) (k : Nat) :
    laneSet lane k := by
  cases lane with
  | none => trivial
  | some l => intro hs; rw [h l rfl] at hs; cases hs

theorem PlacedOk.laneAll {p : Placed} {info : TypeInfo} (ok : PlacedOk prog p)
    (hty : prog.types[p.ty]? = some info) (hnt : newtype? info = none) (hi : ∀ b s, info.kind ≠ .int b s)
    (hb : info.kind ≠ .bool) (ha : ∀ k t, info.kind ≠ .capability k t) (k : Nat) : laneSet p.lane k :=
  laneSet_of_fits hty ok.lane ha (laneNeed_none hty hnt hi hb) k

theorem claims_of_part {info : TypeInfo} {fuel : Nat} {space sp : AddressSpace} {ty part : TypeId}
    {tys : Array TypeId} (hty : prog.types[ty]? = some info) (hf : fieldTys info = some tys)
    (hnt : newtype? info = none) (hm : part ∈ tys.toList)
    (h : claims prog fuel (pinnedSpace prog part space) part sp = true) :
    claims prog fuel space ty sp = true := by
  cases fuel with
  | zero =>
    unfold claims
    cases hk : info.kind <;> simp [hty, hk] <;> simp [fieldTys, hk] at hf
  | succ fuel =>
    have h := claims_succ _ _ _ _ h
    unfold claims
    have : (tys.toList.any fun part => claims prog fuel (pinnedSpace prog part space) part sp) = true :=
      List.any_eq_true.2 ⟨part, hm, h⟩
    cases hk : info.kind <;> simp only [hty, hk, hnt, hf, Option.map_some, Option.getD_some, this, Bool.or_true] <;>
      simp [fieldTys, hk] at hf

/-- A part of a value the check covers is one it covers, and lies within the value's region. -/
theorem PartAt.within (wf : stateTypesOk prog = true) {p q : Placed} {key : Key} (ok : PlacedOk prog p)
    (h : PartAt prog p key q) : PlacedOk prog q ∧ ∀ sp n k, Claim prog q sp n k → Claim prog p sp n k := by
  obtain ⟨info, hty, hspace, h⟩ := h
  have hsp : StateSpace q.space := hspace ▸ pinnedSpace_state ok.space
  obtain ⟨info', layout, hty', hl⟩ := hasStorage_iff.1 ok.storage
  obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
  have hok := stateTypeOk_of wf hty hl
  have hsl := slotsOf_eq hty hl
  cases key with
  | field i =>
    obtain ⟨tys, hf, hi, h⟩ := h
    cases hnt : newtype? info with
    | some wf' =>
      obtain ⟨width, field⟩ := wf'
      obtain ⟨h₁, h₂, h₃, -, -, h₅⟩ := newtype_ok wf hty hnt
      simp only [hnt] at h
      obtain ⟨hslot, hlane⟩ := h
      have hq : q.ty = field := by
        rw [newtype_fields hnt] at hf
        cases hf
        cases i <;> simp at hi
        exact hi.symm
      rw [hq, pinnedSpace_none h₅] at hspace
      refine ⟨⟨hsp, hslot ▸ ok.slot, hq ▸ h₃, ?_⟩, ?_⟩
      · rcases hlane with h | ⟨l, h, hs, -, -⟩
        · rw [h, hq]
          intro l hl hs
          refine newtype_fits hty hnt ok.lane l ?_ hs
          rw [hl]; rfl
        · rw [h]; intro l' hl' hs'; cases hl'; rw [hs] at hs'; cases hs'
      · rintro sp n k ⟨hc, ⟨d, hd, hn⟩, hk⟩
        refine ⟨?_, ⟨d, by rw [h₁]; rw [hq, h₂] at hd; exact hd, by rw [hn, hslot]⟩, ?_⟩
        · rw [hq, hspace] at hc
          have hc' : claims prog (typeFuel prog) p.space p.ty sp =
              claims prog (typeFuel prog - 1) p.space field sp := by
            unfold typeFuel
            conv => lhs; unfold claims
            rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> simp [hty, hk, hnt]
          rw [hc']
          exact claims_le (Nat.sub_le _ _) hc
        · rcases hlane with h | ⟨l, h, hs, hp, -⟩
          · rwa [h] at hk
          · refine Placed.lane_unshared (fun l' hl' => ?_) k
            cases hs' : l'.shared with
            | false => rfl
            | true => have := (ok.lane l' hl' hs').1; rw [hp l' hl'] at this; cases this
    | none =>
      simp only [hnt] at h
      obtain ⟨places, pl, hp, hpi, hslot, hlane⟩ := h
      obtain ⟨hparts, -⟩ := product_ok wf hty hnt hf hp
      obtain ⟨hps, hpl, -, hpf⟩ := hparts i q.ty pl hi hpi
      refine ⟨⟨hsp, hslot ▸ Nat.mod_lt _ wordMod_pos, hps, hlane ▸ placementLane_fits hpf⟩, ?_⟩
      rintro sp n k ⟨hc, ⟨d, hd, hn⟩, -⟩
      refine ⟨claims_of_part hty hf hnt (List.mem_of_getElem? (i := i) (by simpa using hi)) (hspace ▸ hc),
        ⟨pl.slot + d, by omega, by rw [hn, hslot, add_mod_add]⟩, ?_⟩
      apply ok.laneAll hty hnt <;> intros <;> intro hk <;> simp [fieldTys, hk] at hf
  | variant v i =>
    obtain ⟨variants, variant, hk, hv, hi, hlane, hslot⟩ := h
    unfold stateTypeOk at hok
    simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hvm : variant ∈ variants.toList := List.mem_of_getElem? (i := v) (by simpa using hv)
    have hi' : variant.fields.toList[i]? = some q.ty := by simpa using hi
    have hvo := List.all_eq_true.1 hok.2.2 _ hvm
    rw [Bool.and_eq_true, decide_eq_true_eq] at hvo
    refine ⟨⟨hsp, hslot ▸ Nat.mod_lt _ wordMod_pos, List.all_eq_true.1 hvo.1 _ (List.mem_of_getElem? hi'),
      by rw [hlane]; intro l hl; cases hl⟩, ?_⟩
    rintro sp n k ⟨hc, ⟨d, hd, hn⟩, -⟩
    refine ⟨?_, ⟨variantSlot prog variant.fields.toList i + d, by
      rw [hsl]; exact Nat.lt_of_lt_of_le (variantSlot_lt hi' hd) hvo.2, by rw [hn, hslot, add_mod_add]⟩, ?_⟩
    · have := claims_succ _ _ _ _ (show claims prog (prog.types.size + 1) q.space q.ty sp = true from hc)
      unfold typeFuel claims
      simp only [hty, hk, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨variant, hvm, q.ty, List.mem_of_getElem? hi', hspace ▸ this⟩
    · exact ok.laneAll hty (newtype_none (by simp [fieldTys, hk])) (by simp [hk]) (by simp [hk]) (by simp [hk]) k
  | index m =>
    obtain ⟨elem, len, hk, hm, hq, hlane, hslot⟩ := h
    unfold stateTypeOk at hok
    simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨⟨hsp, hslot ▸ Nat.mod_lt _ wordMod_pos, hq ▸ hok.2.1, by rw [hlane]; intro l hl; cases hl⟩, ?_⟩
    rintro sp n k ⟨hc, ⟨d, hd, hn⟩, -⟩
    refine ⟨?_, ⟨m * slotsOf prog elem + d, ?_, by rw [hn, hslot, add_mod_add]⟩, ?_⟩
    · have := claims_succ _ _ _ _ (show claims prog (prog.types.size + 1) q.space q.ty sp = true from hc)
      unfold typeFuel claims
      simp only [hty, hk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hq ▸ hspace ▸ this⟩
    · rw [hsl]
      rw [hq] at hd
      refine Nat.lt_of_lt_of_le ?_ hok.2.2
      calc m * slotsOf prog elem + d < (m + 1) * slotsOf prog elem := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    · exact ok.laneAll hty (newtype_none (by simp [fieldTys, hk])) (by simp [hk]) (by simp [hk]) (by simp [hk]) k

/-! ## Two different parts -/

theorem allApart_get {l : List Placed} {i j : Nat} {a b : Placed} (h : allApart prog l = true) (hij : i < j)
    (hi : l[i]? = some a) (hj : l[j]? = some b) : apart prog a b = true := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [allApart, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hi
      cases hi
      exact h.1 _ (List.mem_of_getElem? hj)
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      exact ih h.2 (by omega) hi hj

/-- The regions of two values that are `apart` and end below `2 ^ 256` share no byte, wherever
    the value they are both part of starts. -/
theorem apart_claim {a b : Placed} (h : apart prog a b = true)
    (ha : a.slot + slotsOf prog a.ty ≤ wordMod) (hb : b.slot + slotsOf prog b.ty ≤ wordMod) (base : Nat)
    {sp : AddressSpace} {n k : Nat} (hsp : StateSpace sp)
    (h₁ : Claim prog { a with slot := (base + a.slot) % wordMod } sp n k)
    (h₂ : Claim prog { b with slot := (base + b.slot) % wordMod } sp n k) : False := by
  obtain ⟨hc₁, ⟨d, hd, hn⟩, hk₁⟩ := h₁
  obtain ⟨hc₂, ⟨e, he, hn'⟩, hk₂⟩ := h₂
  dsimp only at hc₁ hc₂ hd he hn hn' hk₁ hk₂
  rw [hn, add_mod_add, add_mod_add] at hn'
  have := offset_inj (by omega) (by omega) hn'
  unfold apart at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  rcases h with ((h | h) | h) | ⟨h, h'⟩
  · omega
  · omega
  · unfold lanesApart at h
    split at h
    · rename_i l m hl hm
      rw [hl] at hk₁; rw [hm] at hk₂
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have h₁ := hk₁ h.1.1; have h₂ := hk₂ h.1.2
      omega
    · cases h
  · rcases hsp with rfl | rfl
    · simp [hc₁, hc₂] at h
    · simp [hc₁, hc₂] at h'

theorem variantSlot_add {tys : List TypeId} {i j : Nat} {part : TypeId} (hi : tys[i]? = some part) (hij : i < j) :
    variantSlot prog tys i + slotsOf prog part ≤ variantSlot prog tys j := by
  unfold variantSlot
  induction tys generalizing i j with
  | nil => simp at hi
  | cons t ts ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero => simp at hi; subst hi; simp
    | succ i =>
      have := ih (i := i) (j := j) (by simpa using hi) (by omega)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The regions of two different parts of one value share no byte. -/
theorem PartAt.apart (wf : stateTypesOk prog = true) {p q q' : Placed} {key key' : Key}
    (ok : PlacedOk prog p) (hkey : key.Apart key') (h : PartAt prog p key q) (h' : PartAt prog p key' q')
    {sp : AddressSpace} {n k : Nat} (hsp : StateSpace sp) (h₁ : Claim prog q sp n k)
    (h₂ : Claim prog q' sp n k) : False := by
  obtain ⟨info, hty, hspace, h⟩ := h
  obtain ⟨info', hty', hspace', h'⟩ := h'
  obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
  obtain ⟨info', layout, hty', hl⟩ := hasStorage_iff.1 ok.storage
  obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
  have hok := stateTypeOk_of wf hty hl
  have hsl := slotsOf_eq hty hl
  have hle := slots_le wf p.ty
  cases key <;> cases key' <;> simp only [Key.Apart] at hkey
  case field.field i j =>
    obtain ⟨tys, hf, hi, h⟩ := h
    obtain ⟨tys', hf', hj, h'⟩ := h'
    obtain rfl : tys = tys' := by rw [hf] at hf'; exact Option.some.inj hf'
    cases hnt : newtype? info with
    | some wf' =>
      rw [newtype_fields hnt] at hf
      cases hf
      cases i <;> simp at hi
      cases j <;> simp at hj
      exact hkey rfl
    | none =>
      simp only [hnt] at h h'
      obtain ⟨places, pl, hp, hpi, hslot, hlane⟩ := h
      obtain ⟨places', pl', hp', hpj, hslot', hlane'⟩ := h'
      obtain rfl : places = places' := by rw [hp] at hp'; exact Option.some.inj hp'
      obtain ⟨hparts, hs, ht, -, -⟩ := product_ok wf hty hnt hf hp
      obtain ⟨-, hle₁, -, -⟩ := hparts i q.ty pl hi hpi
      obtain ⟨-, hle₂, -, -⟩ := hparts j q'.ty pl' hj hpj
      have hall : allApart prog (placedParts prog p.space tys.toList places.toList) = true := by
        rcases ok.space with h | h <;> rw [h] <;> assumption
      have get (i : Nat) (q : Placed) (pl : Placement) (hi : tys[i]? = some q.ty) (hpi : places[i]? = some pl)
          (hspace : q.space = pinnedSpace prog q.ty p.space) (hlane : q.lane = placementLane pl) :
          (placedParts prog p.space tys.toList places.toList)[i]? = some { q with slot := pl.slot } := by
        unfold placedParts
        have hz : (tys.toList.zip places.toList)[i]? = some (q.ty, pl) :=
          List.getElem?_zip_eq_some.2 ⟨by simpa using hi, by simpa using hpi⟩
        rw [List.getElem?_map, hz]
        simp [hspace, hlane]
      have gi := get i q pl hi hpi hspace hlane
      have gj := get j q' pl' hj hpj hspace' hlane'
      have e : q = { ({ q with slot := pl.slot } : Placed) with slot := (p.slot + pl.slot) % wordMod } := by
        cases q; simp at hslot ⊢; exact hslot
      have e' : q' = { ({ q' with slot := pl'.slot } : Placed) with slot := (p.slot + pl'.slot) % wordMod } := by
        cases q'; simp at hslot' ⊢; exact hslot'
      rw [e] at h₁; rw [e'] at h₂
      rcases Nat.lt_or_gt_of_ne hkey with hij | hij
      · exact apart_claim (allApart_get hall hij gi gj) (Nat.le_trans hle₁ hle) (Nat.le_trans hle₂ hle) p.slot hsp h₁ h₂
      · exact apart_claim (allApart_get hall hij gj gi) (Nat.le_trans hle₂ hle) (Nat.le_trans hle₁ hle) p.slot hsp h₂ h₁
  case variant.variant v i w j =>
    obtain ⟨rfl, hkey⟩ := hkey
    obtain ⟨variants, variant, hk, hv, hi, -, hslot⟩ := h
    obtain ⟨variants', variant', hk', hv', hj, -, hslot'⟩ := h'
    rw [hk] at hk'; cases hk'
    rw [hv] at hv'; cases hv'
    unfold stateTypeOk at hok
    simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hvo := List.all_eq_true.1 hok.2.2 _ (List.mem_of_getElem? (i := v) (by simpa using hv))
    rw [Bool.and_eq_true, decide_eq_true_eq, ← hsl] at hvo
    have hi' : variant.fields.toList[i]? = some q.ty := by simpa using hi
    have hj' : variant.fields.toList[j]? = some q'.ty := by simpa using hj
    obtain ⟨-, ⟨d, hd, hn⟩, -⟩ := h₁
    obtain ⟨-, ⟨e, he, hn'⟩, -⟩ := h₂
    have b₁ := variantSlot_lt hi' hd
    have b₂ := variantSlot_lt hj' he
    rw [hn, hslot, hslot', add_mod_add, add_mod_add] at hn'
    have := offset_inj (by omega) (by omega) hn'
    rcases Nat.lt_or_gt_of_ne hkey with hij | hij
    · have := variantSlot_add (prog := prog) hi' hij; omega
    · have := variantSlot_add (prog := prog) hj' hij; omega
  case index.index a b =>
    obtain ⟨elem, len, hk, ha, hq, -, hslot⟩ := h
    obtain ⟨elem', len', hk', hb, hq', -, hslot'⟩ := h'
    rw [hk] at hk'; cases hk'
    unfold stateTypeOk at hok
    simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨-, ⟨d, hd, hn⟩, -⟩ := h₁
    obtain ⟨-, ⟨e, he, hn'⟩, -⟩ := h₂
    rw [hq] at hd; rw [hq'] at he
    have bound (a d : Nat) (ha : a < len) (hd : d < slotsOf prog elem) :
        a * slotsOf prog elem + d < wordMod := by
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_trans hok.2.2 (hsl ▸ hle))
      calc a * slotsOf prog elem + d < (a + 1) * slotsOf prog elem := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ ha
    rw [hn, hslot, hslot', add_mod_add, add_mod_add] at hn'
    have hf := offset_inj (bound a d ha hd) (bound b e hb he) hn'
    have pos : 0 < slotsOf prog elem := by omega
    have := congrArg (· / slotsOf prog elem) hf
    simp only [Nat.mul_comm _ (slotsOf prog elem), Nat.mul_add_div pos, Nat.div_eq_of_lt hd,
      Nat.div_eq_of_lt he, Nat.add_zero] at this
    exact hkey this

end Fe.Link2.ProgramOk
