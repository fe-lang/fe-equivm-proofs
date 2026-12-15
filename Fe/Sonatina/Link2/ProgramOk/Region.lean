import Fe.Sonatina.Link2.ProgramOk.Frame

/-!
# The region a place is given, and what it holds

`Claim prog p` is the region of contract state the check gives a value placed at `p`: the slots its
type spans, in the state spaces it uses, and its lane's bytes if it shares its slot.  For a program
whose `stateTypesOk` holds:

* `touch_claim`: a load or a store of the value touches nothing outside its region;
* `stepPlaced_claim`: the region of a part lies within the region of the whole;
* `stepPlaced_apart`, `apart_claim`: the regions of two different parts of one value (fields of a
  product or of one variant, elements of an array), and of two values that are `apart`, share no byte.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

/-- The region of contract state of a value at `p`. -/
def Claim (prog : Program) (p : Placed) : Bytes := fun sp n k =>
  claims prog (typeFuel prog) p.space p.ty sp = true ∧
    (∃ d, d < slotsOf prog p.ty ∧ n = (p.slot + d) % wordMod) ∧ laneSet p.lane k

/-- A shared lane holds a type that lies in a lane (or an access, which touches nothing). -/
def LaneFits (prog : Program) (lane : Option Lane) (ty : TypeId) : Prop :=
  ∀ l, lane = some l → l.shared = true →
    l.partial = true ∧ (isAccess prog ty = true ∨
      ∃ fuel need, laneNeed prog fuel ty = some need ∧ 0 < l.width)

/-- What the check establishes of a place it resolves. -/
structure PlacedOk (prog : Program) (p : Placed) : Prop where
  space : StateSpace p.space
  slot : p.slot < wordMod
  storage : hasStorage prog p.ty = true
  lane : LaneFits prog p.lane p.ty

variable {prog : Program} {info : TypeInfo}

/-! ## The state spaces of a type -/

theorem claims_succ : ∀ (fuel : Nat) (space : AddressSpace) (ty : TypeId) (sp : AddressSpace),
    claims prog (fuel + 1) space ty sp = true → claims prog fuel space ty sp = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro space ty sp h
    unfold claims at h ⊢
    split at h
    · cases h
    · rename_i info hty
      simp only [hty]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> first | exact h | rfl | cases h
  | succ fuel ih =>
    intro space ty sp h
    unfold claims at h ⊢
    split at h
    · cases h
    · rename_i info hty
      simp only [hty]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> try exact h
      case array =>
        rw [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ _ _ h.2⟩
      case «enum» =>
        simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
        rcases h with h | ⟨v, hv, part, hp, h⟩
        · exact .inl h
        · exact .inr ⟨v, hv, part, hp, ih _ _ _ h⟩
      case tuple | closure | struct =>
        split at h
        · exact ih _ _ _ h
        · simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
          rcases h with h | ⟨part, hp, h⟩
          · exact .inl h
          · exact .inr ⟨part, hp, ih _ _ _ h⟩

theorem claims_le {fuel fuel' : Nat} (hle : fuel ≤ fuel') {space : AddressSpace} {ty : TypeId}
    {sp : AddressSpace} (h : claims prog fuel' space ty sp = true) :
    claims prog fuel space ty sp = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih (claims_succ _ _ _ _ h)

/-! ## What `stateTypeOk` says -/

theorem stateTypeOk_of (wf : stateTypesOk prog = true) {ty : TypeId} {info : TypeInfo}
    {layout : StorageLayout} (hty : prog.types[ty]? = some info) (hl : info.storage = some layout) :
    stateTypeOk prog ty info layout = true := by
  unfold stateTypesOk at wf
  have := (List.all_eq_true.1 wf) ty (List.mem_range.2 (Array.getElem?_eq_some_iff.1 hty).1)
  simpa only [hty, hl, Option.all_some] using this

theorem hasStorage_iff {ty : TypeId} : hasStorage prog ty = true ↔
    ∃ info layout, prog.types[ty]? = some info ∧ info.storage = some layout := by
  unfold hasStorage
  cases h : prog.types[ty]? with
  | none => simp
  | some info => cases h' : info.storage <;> simp [h']

theorem slots_le (wf : stateTypesOk prog = true) (ty : TypeId) : slotsOf prog ty ≤ wordMod := by
  by_cases h : hasStorage prog ty = true
  · obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 h
    have := stateTypeOk_of wf hty hl
    unfold stateTypeOk at this
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [slotsOf_eq hty hl]; exact this.1
  · unfold hasStorage at h
    unfold slotsOf
    cases h' : (prog.types[ty]?).bind (·.storage) <;> simp [h'] at h ⊢

/-- Adding within the state space's slots, twice. -/
theorem add_mod_add (a b c : Nat) : ((a + b) % wordMod + c) % wordMod = (a + (b + c)) % wordMod := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Two offsets below `2 ^ 256` from one slot reach different slots. -/
theorem offset_inj {base x y : Nat} (hx : x < wordMod) (hy : y < wordMod)
    (h : (base + x) % wordMod = (base + y) % wordMod) : x = y := by
  have hM := wordMod_pos
  generalize wordMod = M at *
  have hb := Nat.mod_lt base hM
  rw [← Nat.mod_add_mod, ← Nat.mod_add_mod (m := base) (k := y)] at h
  generalize base % M = b at h hb
  by_cases h1 : b + x < M <;> by_cases h2 : b + y < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : b + x - M < M),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : b + y - M < M)] at h; omega

theorem variantSlot_lt {tys : List TypeId} {i : Nat} {part : TypeId} {d : Nat}
    (hi : tys[i]? = some part) (hd : d < slotsOf prog part) :
    variantSlot prog tys i + d < 1 + (tys.map (slotsOf prog)).sum := by
  unfold variantSlot
  induction tys generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => simp at hi; subst hi; simp; omega
    | succ i =>
      have := ih (i := i) (by simpa using hi)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- What the layout says of a product that is no newtype. -/
theorem product_ok (wf : stateTypesOk prog = true) {ty : TypeId} {info : TypeInfo}
    (hty : prog.types[ty]? = some info) (hnt : newtype? info = none) {parts : Array TypeId}
    {places : Array Placement} (hf : fieldTys info = some parts)
    (hp : info.storage.bind (·.fields) = some places) :
    (∀ (i : Nat) part p, parts[i]? = some part → places[i]? = some p →
      hasStorage prog part = true ∧ p.slot + slotsOf prog part ≤ slotsOf prog ty ∧
        (p.lane.isSome → p.slot < slotsOf prog ty) ∧ (placementLane p).all (laneOk prog part) = true) ∧
    allApart prog (placedParts prog .storage parts.toList places.toList) = true ∧
    allApart prog (placedParts prog .transient parts.toList places.toList) = true ∧
    parts.size = places.size ∧ laneRuns prog [] none (parts.toList.zip places.toList) = true := by
  obtain ⟨layout, hl, hp⟩ := Option.bind_eq_some_iff.1 hp
  have h := stateTypeOk_of wf hty hl
  unfold stateTypeOk at h
  have h' : (parts.size == places.size &&
        ((parts.toList.zip places.toList).all fun (part, p) =>
          hasStorage prog part && decide (p.slot + slotsOf prog part ≤ layout.slots) &&
            (p.lane.isNone || decide (p.slot < layout.slots)) &&
            (placementLane p).all (laneOk prog part)) &&
        allApart prog (placedParts prog .storage parts.toList places.toList) &&
        allApart prog (placedParts prog .transient parts.toList places.toList) &&
        laneRuns prog [] none (parts.toList.zip places.toList)) = true := by
    cases hk : info.kind <;> simp only [hk, hnt, hf, hp, Bool.and_eq_true] at h <;>
      first | (simpa only [Bool.and_eq_true] using h.2) | (simp [fieldTys, hk] at hf)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨hsz, hall⟩, h₁⟩, h₂⟩, h₃⟩ := h'
  refine ⟨fun i part p hi hpi => ?_, h₁, h₂, hsz, h₃⟩
  have := hall (part, p) (List.mem_of_getElem? (i := i) (by
    rw [List.getElem?_zip_eq_some]; simp [hi, hpi]))
  rw [slotsOf_eq hty hl]
  refine ⟨this.1.1.1, this.1.1.2, fun hs => ?_, this.2⟩
  simpa [Option.isNone_eq_false_iff.2 hs] using this.1.2

theorem newtype_ok (wf : stateTypesOk prog = true) {ty : TypeId} {info : TypeInfo} {width : Nat}
    {field : TypeId} (hty : prog.types[ty]? = some info) (hnt : newtype? info = some (width, field)) :
    slotsOf prog ty = 1 ∧ slotsOf prog field = 1 ∧ hasStorage prog field = true ∧ width ≤ 32 ∧
      laneNeed prog (typeFuel prog) ty = some width ∧
      ((prog.types[field]?).bind (·.pinned)).isNone = true := by
  obtain ⟨layout, hl⟩ : ∃ layout, info.storage = some layout := by
    unfold newtype? at hnt
    cases hl : info.storage with
    | none => simp [hl, bind, Option.bind] at hnt
    | some l => exact ⟨l, rfl⟩
  have h := stateTypeOk_of wf hty hl
  unfold stateTypeOk at h
  rw [slotsOf_eq hty hl]
  rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
  · simp only [hk, hnt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem pinnedSpace_none {ty : TypeId} (h : ((prog.types[ty]?).bind (·.pinned)).isNone = true)
    (space : AddressSpace) : pinnedSpace prog ty space = space := by
  unfold pinnedSpace
  split
  · rename_i heq; simp [heq] at h
  · rename_i heq; simp [heq] at h
  · rfl

theorem laneNeed_field {fuel need : Nat} {ty : TypeId} {info : TypeInfo} {width : Nat} {field : TypeId}
    (hty : prog.types[ty]? = some info) (hnt : newtype? info = some (width, field))
    (h : laneNeed prog fuel ty = some need) : ∃ fuel' need', laneNeed prog fuel' field = some need' := by
  unfold laneNeed at h
  simp only [hty] at h
  rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
  · simp only [hk] at h
    cases fuel with
    | zero => cases h
    | succ fuel =>
      simp only [hnt] at h
      cases h' : laneNeed prog fuel field with
      | none => simp [h'] at h
      | some need' => exact ⟨fuel, need', h'⟩

/-- A type that lies in no lane is in none that shares its slot. -/
theorem laneSet_of_fits {lane : Option Lane} {ty : TypeId} {info : TypeInfo}
    (hty : prog.types[ty]? = some info) (hfit : LaneFits prog lane ty)
    (ha : ∀ k t, info.kind ≠ .capability k t) (hnone : ∀ fuel, laneNeed prog fuel ty = none) (k : Nat) :
    laneSet lane k := by
  cases lane with
  | none => trivial
  | some l =>
    intro hs
    rcases (hfit l rfl hs).2 with h | ⟨fuel, need, h⟩
    · unfold isAccess kind? at h
      rw [hty] at h
      simp only [Option.map_some] at h
      split at h
      · rename_i heq; exact (ha _ _ (Option.some.inj heq)).elim
      · cases h
    · rw [hnone] at h; cases h.1

theorem laneNeed_pos {fuel need : Nat} {ty : TypeId} (h : laneNeed prog fuel ty = some need) : 0 < need := by
  unfold laneNeed at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
        cases h; omega
      · cases h
    · cases h; decide
    · split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · rename_i hb
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
              cases h; exact hb.1
            · cases h
          · cases h
        · cases h

theorem laneSet_getD {lane : Option Lane} {width k : Nat} :
    laneSet (some (lane.getD ⟨0, width, false, false⟩)) k ↔ laneSet lane k := by
  cases lane <;> simp [laneSet]

theorem newtype_none (hf : fieldTys info = none) : newtype? info = none := by
  unfold newtype? oneField
  rw [hf]
  cases info.storage with
  | none => rfl
  | some l => cases h : l.laneBytes <;> simp [h, bind, Option.bind]

theorem laneNeed_none {ty : TypeId} {info : TypeInfo} (hty : prog.types[ty]? = some info)
    (hnt : newtype? info = none) (hi : ∀ b s, info.kind ≠ .int b s) (hb : info.kind ≠ .bool) (fuel : Nat) :
    laneNeed prog fuel ty = none := by
  unfold laneNeed
  simp only [hty]
  cases hk : info.kind <;>
    first
    | exact (hi _ _ hk).elim
    | exact (hb hk).elim
    | (cases fuel <;> simp [hnt])

theorem laneOk_fits {ty : TypeId} {lane : Lane} (h : laneOk prog ty lane = true) :
    LaneFits prog (some lane) ty := by
  intro l hl hs
  cases hl
  unfold laneOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, hs, Bool.not_true, Bool.false_eq_true, false_or] at h
  obtain ⟨⟨⟨⟨-, h₁⟩, h₂⟩, -⟩, -⟩ := h
  refine ⟨h₂, h₁.imp id fun h => ?_⟩
  cases hn : laneNeed prog (typeFuel prog) ty with
  | none => simp [hn] at h
  | some need =>
    rw [hn, Option.any_some, decide_eq_true_eq] at h
    exact ⟨_, need, hn, Nat.lt_of_lt_of_le (laneNeed_pos hn) h⟩

theorem placementLane_fits {ty : TypeId} {p : Placement}
    (h : (placementLane p).all (laneOk prog ty) = true) : LaneFits prog (placementLane p) ty := by
  cases hl : placementLane p with
  | none => intro l hl; cases hl
  | some l => rw [hl] at h; exact laneOk_fits (by simpa using h)

theorem newtype_fits {lane : Option Lane} {ty : TypeId} {info : TypeInfo} {width : Nat} {field : TypeId}
    (hty : prog.types[ty]? = some info) (hnt : newtype? info = some (width, field))
    (h : LaneFits prog lane ty) :
    LaneFits prog (some (lane.getD ⟨0, width, false, false⟩)) field := by
  intro l hl hs
  cases lane with
  | none => cases hl; cases hs
  | some l' =>
    cases hl
    obtain ⟨hp, h⟩ := h _ rfl hs
    refine ⟨hp, .inr ?_⟩
    rcases h with h | ⟨fuel, need, h, hw⟩
    · unfold isAccess kind? at h
      rw [hty] at h
      rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> simp [hk] at h
    · obtain ⟨fuel', need', h⟩ := laneNeed_field hty hnt h
      exact ⟨fuel', need', h, hw⟩

/-- A load or a store of a value touches nothing outside its region. -/
theorem touch_claim (wf : stateTypesOk prog = true) : ∀ (fuel : Nat) (space : AddressSpace)
    (slot : Nat) (lane : Option Lane) (ty : TypeId) (fuel' : Nat), hasStorage prog ty = true →
    LaneFits prog lane ty → slot < wordMod → ∀ sp n k, Touch prog fuel space slot lane ty sp n k →
      claims prog fuel' space ty sp = true ∧
        (∃ d, d < slotsOf prog ty ∧ n = (slot + d) % wordMod) ∧ laneSet lane k := by
  intro fuel
  induction fuel with
  | zero =>
    intro space slot lane ty fuel' hst hfit hslot sp n k h
    obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 hst
    have hok := stateTypeOk_of wf hty hl
    unfold stateTypeOk at hok
    unfold Touch at h
    obtain ⟨info', hty', h⟩ := h
    obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
    rw [slotsOf_eq hty hl]
    unfold claims
    simp only [hty]
    cases hk : info.kind <;> simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at h hok ⊢
    case int =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, h⟩
    case bool =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, h⟩
    case ptr =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, laneSet_of_fits hty hfit (by simp [hk])
        (laneNeed_none hty (newtype_none (by simp [fieldTys, hk])) (by simp [hk]) (by simp [hk])) k⟩
    case string =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, laneSet_of_fits hty hfit (by simp [hk])
        (laneNeed_none hty (newtype_none (by simp [fieldTys, hk])) (by simp [hk]) (by simp [hk])) k⟩
  | succ fuel ih =>
    intro space slot lane ty fuel' hst hfit hslot sp n k h
    obtain ⟨info, layout, hty, hl⟩ := hasStorage_iff.1 hst
    have hok := stateTypeOk_of wf hty hl
    unfold stateTypeOk at hok
    unfold Touch at h
    obtain ⟨info', hty', h⟩ := h
    obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
    have hsl := slotsOf_eq hty hl
    cases hnt : newtype? info with
    | some wf' =>
      obtain ⟨width, field⟩ := wf'
      obtain ⟨h₁, h₂, h₃, -, -, -⟩ := newtype_ok wf hty hnt
      have h' : Touch prog fuel space slot (some (lane.getD ⟨0, width, false, false⟩)) field sp n k := by
        rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> simpa only [hk, hnt] using h
      obtain ⟨h₄, h₅, h₆⟩ := ih space slot _ field (fuel' - 1) h₃ (newtype_fits hty hnt hfit) hslot sp n k h'
      refine ⟨?_, by rw [h₁, ← h₂]; exact h₅, laneSet_getD.1 h₆⟩
      unfold claims
      rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
        (simp only [hty, hk]; cases fuel' <;> simp_all)
    | none =>
      have hall (hi : ∀ b s, info.kind ≠ .int b s) (hb : info.kind ≠ .bool)
          (ha : ∀ k t, info.kind ≠ .capability k t) : laneSet lane k :=
        laneSet_of_fits hty hfit ha (laneNeed_none hty hnt hi hb) k
      have product (tys : Array TypeId) (places : Array Placement) (i : Nat) (part : TypeId) (p : Placement)
          (hf : fieldTys info = some tys) (hp : info.storage.bind (·.fields) = some places)
          (hi : tys[i]? = some part) (hpi : places[i]? = some p)
          (h : Touch prog fuel (pinnedSpace prog part space) ((slot + p.slot) % wordMod)
              (placementLane p) part sp n k ∨ (p.lane.isSome ∧ sp = space ∧ n = (slot + p.slot) % wordMod)) :
          (∀ f, fuel' = f + 1 → (sp == space && (tys.toList.isEmpty || info.pinned.isSome ||
              places.toList.any (·.lane.isSome)) || tys.toList.any fun part =>
                claims prog f (pinnedSpace prog part space) part sp) = true) ∧
            ∃ d, d < slotsOf prog ty ∧ n = (slot + d) % wordMod := by
        obtain ⟨hparts, -, -, -, -⟩ := product_ok wf hty hnt hf hp
        obtain ⟨hps, hpl, hpn, hpf⟩ := hparts i part p hi hpi
        rcases h with h | ⟨hls, rfl, rfl⟩
        · have := fun f => ih _ _ _ part f hps (placementLane_fits hpf) (Nat.mod_lt _ wordMod_pos) sp n k h
          refine ⟨fun f _ => ?_, ?_⟩
          · rw [Bool.or_eq_true]
            exact .inr (List.any_eq_true.2 ⟨part, List.mem_of_getElem? (by simpa using hi), (this f).1⟩)
          · obtain ⟨-, ⟨d, hd, rfl⟩, -⟩ := this 0
            exact ⟨p.slot + d, by omega, add_mod_add _ _ _⟩
        · refine ⟨fun f _ => ?_, ?_⟩
          · have : places.toList.any (·.lane.isSome) = true :=
              List.any_eq_true.2 ⟨p, List.mem_of_getElem? (by simpa using hpi), hls⟩
            simp [this]
          · exact ⟨p.slot, hpn hls, rfl⟩
      unfold claims
      simp only [hty]
      cases hk : info.kind <;> simp only [hk, hnt, Bool.and_eq_true, decide_eq_true_eq] at h hok ⊢
      case int =>
        obtain ⟨rfl, rfl, h⟩ := h
        exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, h⟩
      case bool =>
        obtain ⟨rfl, rfl, h⟩ := h
        exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩, h⟩
      case ptr | string =>
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, ⟨0, by omega, (Nat.mod_eq_of_lt hslot).symm⟩,
          hall (by simp [hk]) (by simp [hk]) (by simp [hk])⟩
      case array elem len =>
        obtain ⟨i, hi, h⟩ := h
        have := fun f => ih _ _ _ elem f hok.2.1 (by intro l hl; cases hl) (Nat.mod_lt _ wordMod_pos) sp n k h
        refine ⟨?_, ?_, hall (by simp [hk]) (by simp [hk]) (by simp [hk])⟩
        · cases fuel' with
          | zero => rfl
          | succ f => simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, (this f).1⟩
        · obtain ⟨-, ⟨d, hd, rfl⟩, -⟩ := this 0
          refine ⟨i * slotsOf prog elem + d, ?_, add_mod_add _ _ _⟩
          rw [hsl]
          refine Nat.lt_of_lt_of_le ?_ hok.2.2
          calc i * slotsOf prog elem + d < (i + 1) * slotsOf prog elem := by rw [Nat.succ_mul]; omega
            _ ≤ _ := Nat.mul_le_mul_right _ hi
      case «enum» variants =>
        refine ⟨?_, ?_, hall (by simp [hk]) (by simp [hk]) (by simp [hk])⟩
        · cases fuel' with
          | zero => rfl
          | succ f =>
            rcases h with ⟨rfl, -⟩ | ⟨v, variant, i, part, hv, hi, h⟩
            · simp
            · have hvm : variant ∈ variants.toList := List.mem_of_getElem? (i := v) (by simpa using hv)
              have hpm : part ∈ variant.fields.toList := List.mem_of_getElem? (i := i) (by simpa using hi)
              have hvo := List.all_eq_true.1 hok.2.2 _ hvm
              rw [Bool.and_eq_true] at hvo
              have := ih _ _ _ part f (List.all_eq_true.1 hvo.1 _ hpm) (by intro l hl; cases hl)
                (Nat.mod_lt _ wordMod_pos) sp n k h
              simp only [Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨variant, hvm, part, hpm, this.1⟩
        · rcases h with ⟨-, rfl⟩ | ⟨v, variant, i, part, hv, hi, h⟩
          · exact ⟨0, by rw [hsl]; omega, (Nat.mod_eq_of_lt hslot).symm⟩
          · have hvm : variant ∈ variants.toList := List.mem_of_getElem? (i := v) (by simpa using hv)
            have hi' : variant.fields.toList[i]? = some part := by simpa using hi
            have hvo := List.all_eq_true.1 hok.2.2 _ hvm
            rw [Bool.and_eq_true, decide_eq_true_eq] at hvo
            obtain ⟨-, ⟨d, hd, rfl⟩, -⟩ := ih _ _ _ part 0
              (List.all_eq_true.1 hvo.1 _ (List.mem_of_getElem? hi')) (by intro l hl; cases hl)
              (Nat.mod_lt _ wordMod_pos) sp n k h
            exact ⟨variantSlot prog variant.fields.toList i + d, by
              rw [hsl]; exact Nat.lt_of_lt_of_le (variantSlot_lt hi' hd) hvo.2, add_mod_add _ _ _⟩
      case tuple | closure | struct =>
        obtain ⟨tys, places, i, part, p, hf, hp, hi, hpi, h⟩ := h
        obtain ⟨h₁, h₂⟩ := product tys places i part p hf hp hi hpi h
        refine ⟨?_, h₂, hall (by simp [hk]) (by simp [hk]) (by simp [hk])⟩
        cases fuel' with
        | zero => rfl
        | succ f => simpa only [hf, hp, Option.map_some, Option.getD_some] using h₁ f rfl

end Fe.Link2.ProgramOk
