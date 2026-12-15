import Fe.Sonatina.Link2.ProgramOk.RoundTrip

/-!
# What `programOk` guarantees

The end-to-end theorems take the compiler's normalized program `P` as the meaning of the contract.  Two kinds of
compiler bug would so be proved correct: a layout recorded in `P` under which two fields overlap, and a malformed
entry plan.  `programOk P = true`, which the kernel evaluates for an instance, rules them out; the theorems here say
how, in terms of fe-spec's own functions, so that the checker's code (`ProgramOk/Check.lean`) need not be read.

**Layout of contract state** (storage and transient storage), for every type that has one, on any host whose storage
behaves as one (`StorageLaws`, which `ProgramOk/EvmHost.lean` proves of `specHost`, the host of the end-to-end
theorems, wherever the running contract has an account):

* `field_write_keeps_field`: a value written in one contract field, or anywhere within it, leaves what is read in a
  different field, or anywhere within it;
* `part_write_keeps_part`: so do two different parts of one value, wherever it lies: two fields of a struct, tuple,
  closure or enum variant, two elements of an array, and whatever is nested within them;
* `payload_write_keeps_tag`: a value written in a variant's fields leaves the enum's tag;
* `field_reads_back`, `entry_reads_back`: a value stored reads back, the whole of a field or any part of it;
* `lane_holds`: the lane of a packed part lies within its slot and has the bytes its type needs.

(Fields of two *different* variants of an enum do share slots: a value is of one variant at a time.)

**Hash-derived places.**  An entry of a mapping or a dynamic array lies at a slot that library code computes by hashing
the collection's own slot with the key; no check of `P` can say that two hashes differ.  What is proved is all the rest:

* `collection_ne_fields`, `collection_ne_parts`: a collection's slot is that of no other collection and no scalar in a
  different field, or in a different part of one value, so the hashes of two collections have different inputs;
* `root_write_keeps_root`: a value written in an entry leaves what is read in another entry, or in a contract field,
  *provided* the slots the two values span do not meet.  For two hashes, or a hash and a plain field's slot, that
  proviso is the usual assumption that Keccak-256 does not collide; it is not proved here, or anywhere.

Entries that a collection packs into a word itself (`LaneCodec`) are library code of `P`, not a recorded layout: the
check does not cover their offsets.

**Immutable fields** (`immutables_apart`) and **memory** (`memory_round_trip`, `memory_frame`, from fe-spec, on a host with its
`MemoryLaws`; those are not proved of `specHost`).

**Entry plan** (`arms_ok`, `selectors_distinct`, `fallback_unique`, `dispatch`, `init_ok`); `selector_is_hash` says
what the separate check `selectorsOk` gives.
-/

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type} {prog : Program} {host : Host ρ σ} {valid : ρ → σ → Prop}

theorem programOk_inv (h : programOk prog = true) : LayoutOk prog ∧ planOk prog = true := by
  unfold programOk at h
  rw [Bool.and_eq_true] at h
  exact ⟨layoutOk_inv h.1, h.2⟩

/-! ## Layout of contract state -/

/-- `Root … r ty slot n`: a whole value of type `ty` lies at `r`, in the `n` slots from `slot` on.  It is a contract
    field, where fe-spec's `fieldRef` puts it, or a value at any slot, as an entry of a mapping or a dynamic array is. -/
inductive Root (prog : Program) (host : Host ρ σ) : Ref → TypeId → Nat → Nat → Prop
  | field {i : Nat} {f : ContractField} {r : Ref} {ctx : ρ} {st st' : InterpState} {s s' : σ}
      (get : prog.contract.fields[i]? = some f) (state : StateSpace f.space)
      (run : Runs (fieldRef prog host i) st ctx s r st' s') :
      Root prog host (pinRef prog f.ty r) f.ty f.slot.val.toNat f.slotCount
  | entry {space : AddressSpace} {slot : Nat} {ty : TypeId} (state : StateSpace space) (lt : slot < wordMod)
      (storage : hasStorage prog ty = true) :
      Root prog host (pinRef prog ty (.host space slot none)) ty slot (slotsOf prog ty)

theorem Root.placed (ok : LayoutOk prog) {r : Ref} {ty : TypeId} {slot n : Nat}
    (h : Root prog host r ty slot n) : ∃ p, r = .host p.space p.slot p.lane ∧ p.ty = ty ∧ p.slot = slot ∧
      n = slotsOf prog ty ∧ PlacedOk prog p ∧ Pinned prog p := by
  cases h with
  | @field i f r ctx st st' s s' get state run =>
    obtain ⟨h₁, h₂, -⟩ := placedField_ok state (ok.fields _ _ get)
    refine ⟨_, fieldRef_state get state run, rfl, rfl, ?_, h₁, h₂⟩
    have := ok.fields _ _ get
    unfold fieldOk at this
    rw [ite_eq_left (isState_iff.2 state)] at this
    unfold stateFieldOk at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.2
  | entry state lt storage =>
    exact ⟨⟨_, _, none, ty⟩, rfl, rfl, rfl, rfl,
      ⟨pinnedSpace_state state, lt, storage, fun l hl => by cases hl⟩, _, state, rfl⟩

/-- Writing a value at `r` leaves what is read at `r'`: if a load at `r'` gives `x`, it still gives `x` after a store
    at `r`, of any value of its type, that succeeds. -/
def WriteKeeps (prog : Program) (host : Host ρ σ) (valid : ρ → σ → Prop) (r : Ref) (ty : TypeId) (r' : Ref)
    (ty' : TypeId) : Prop :=
  ∀ (ctx : ρ) (s s₁ s₂ : σ) (st st₁ st₂ : InterpState) (tys : Array TypeId) (typing : Nat) (v x : Value),
    valid ctx s → hasType prog tys typing ty v = true →
    Runs (loadRef prog host r' ty') st ctx s x st₂ s₂ →
    Runs (storeRef prog host r ty v) st ctx s () st₁ s₁ →
    Runs (loadRef prog host r' ty') st₁ ctx s₁ x st₁ s₁

/-- **Different contract fields do not overlap.**  Writing one field, or a part of it however deep, leaves what is
    read in a different field, or in a part of it. -/
theorem field_write_keeps_field (ok : programOk prog = true) (laws : StorageLaws host valid) {fr fr' : Frame}
    {i j : Nat} {f g : ContractField} (hij : i ≠ j) (hf : prog.contract.fields[i]? = some f)
    (hg : prog.contract.fields[j]? = some g) (sf : StateSpace f.space) (sg : StateSpace g.space)
    {ctx ctx' : ρ} {st st₁ st' st₁' : InterpState} {s s₁ s' s₁' : σ} {r₀ r₀' r r' : Ref} {ty ty' : TypeId}
    (fieldAt : Runs (fieldRef prog host i) st ctx s r₀ st₁ s₁)
    (fieldAt' : Runs (fieldRef prog host j) st' ctx' s' r₀' st₁' s₁')
    (within : Reach ρ σ prog fr (pinRef prog f.ty r₀) f.ty r ty)
    (within' : Reach ρ σ prog fr' (pinRef prog g.ty r₀') g.ty r' ty') :
    WriteKeeps prog host valid r ty r' ty' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨okf, pf, -⟩ := placedField_ok sf (lay.fields _ _ hf)
  obtain ⟨okg, pg, -⟩ := placedField_ok sg (lay.fields _ _ hg)
  rw [fieldRef_state hf sf fieldAt] at within
  rw [fieldRef_state hg sg fieldAt'] at within'
  obtain ⟨p, rfl, rfl, okp, -, hp⟩ := Reach.within lay.types okf pf within
  obtain ⟨q, rfl, rfl, okq, -, hq⟩ := Reach.within lay.types okg pg within'
  intro ctx s s₁ s₂ st st₁ st₂ tys typing v x hval hv hload hstore
  exact (store_keeps_apart lay.types laws okp okq
    (fun sp n k hsp h h' => fields_apart lay hij hf hg sf sg hsp (hp _ _ _ h) (hq _ _ _ h')) hv hval hload hstore).2

/-- Two steps that select different parts of one value: different fields, different fields of one variant, or indices
    of different values in their frames. -/
def StepsApart (fr fr' : Frame) (a b : Step) : Prop :=
  ∀ k k', StepKey fr a k → StepKey fr' b k' → k.Apart k'

/-- **Different parts of one value do not overlap.**  From any place in contract state, writing the part that one step
    selects, or a part of that however deep, leaves what is read in the part that a different step selects. -/
theorem part_write_keeps_part (ok : programOk prog = true) (laws : StorageLaws host valid) {fr₀ fr fr' : Frame}
    {root r₀ r₁ r₁' r r' : Ref} {rootTy ty₀ ty₁ ty₁' ty ty' : TypeId} {slot n : Nat} {a b : Step}
    {ctx ctx' : ρ} {st st₁ st' st₁' : InterpState} {s s₁ s' s₁' : σ}
    (base : Root prog host root rootTy slot n) (to : Reach ρ σ prog fr₀ root rootTy r₀ ty₀)
    (hab : StepsApart fr fr' a b) (bound : InBounds prog fr ty₀ a) (bound' : InBounds prog fr' ty₀ b)
    (step : Runs (refStep prog fr r₀ ty₀ a) st ctx s (r₁, ty₁) st₁ s₁)
    (step' : Runs (refStep prog fr' r₀ ty₀ b) st' ctx' s' (r₁', ty₁') st₁' s₁')
    (within : Reach ρ σ prog fr r₁ ty₁ r ty) (within' : Reach ρ σ prog fr' r₁' ty₁' r' ty') :
    WriteKeeps prog host valid r ty r' ty' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨p₀, rfl, rfl, -, -, ok₀, pin₀⟩ := base.placed lay
  obtain ⟨p, rfl, rfl, okp, -, -⟩ := Reach.within lay.types ok₀ pin₀ to
  obtain ⟨q, k, hout, hk, hq⟩ := refStep_part okp.space bound step
  obtain ⟨q', k', hout', hk', hq'⟩ := refStep_part okp.space bound' step'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout'
  obtain ⟨o, rfl, rfl, oko, -, ho⟩ := Reach.within lay.types (hq.within lay.types okp).1
    ⟨_, okp.space, hq.choose_spec.2.1⟩ within
  obtain ⟨o', rfl, rfl, oko', -, ho'⟩ := Reach.within lay.types (hq'.within lay.types okp).1
    ⟨_, okp.space, hq'.choose_spec.2.1⟩ within'
  intro ctx s s₁ s₂ st st₁ st₂ tys typing v x hval hv hload hstore
  exact (store_keeps_apart lay.types laws oko oko'
    (fun sp n k hsp h h' => hq.apart lay.types okp (hab _ _ hk hk') hq' hsp (ho _ _ _ h) (ho' _ _ _ h'))
    hv hval hload hstore).2

/-- **An enum's tag does not overlap its payload.**  Writing a field of a variant, or a part of it, leaves the tag. -/
theorem payload_write_keeps_tag (ok : programOk prog = true) (laws : StorageLaws host valid) {fr₀ fr : Frame}
    {root r₀ r₁ r : Ref} {rootTy ty₀ ty₁ ty : TypeId} {slot n w i : Nat}
    {ctx : ρ} {st st₁ : InterpState} {s s₁ : σ}
    (base : Root prog host root rootTy slot n) (to : Reach ρ σ prog fr₀ root rootTy r₀ ty₀)
    (step : Runs (refStep prog fr r₀ ty₀ (.variantField w i)) st ctx s (r₁, ty₁) st₁ s₁)
    (within : Reach ρ σ prog fr r₁ ty₁ r ty)
    {ctx' : ρ} {st' st₁' st₂' : InterpState} {s' s₁' s₂' : σ} {tys : Array TypeId} {typing tag : Nat} {v : Value}
    (hval : valid ctx' s') (hv : hasType prog tys typing ty v = true)
    (hload : Runs (loadEnumTag prog host r₀ ty₀) st' ctx' s' tag st₂' s₂')
    (hstore : Runs (storeRef prog host r ty v) st' ctx' s' () st₁' s₁') :
    Runs (loadEnumTag prog host r₀ ty₀) st₁' ctx' s₁' tag st₁' s₁' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨p₀, rfl, rfl, -, -, ok₀, pin₀⟩ := base.placed lay
  obtain ⟨p, rfl, rfl, okp, -, -⟩ := Reach.within lay.types ok₀ pin₀ to
  obtain ⟨q, k, hout, hk, hq⟩ := refStep_part okp.space (fun _ _ _ _ _ h => by cases h) step
  obtain rfl : k = .variant w i := hk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
  obtain ⟨o, rfl, rfl, oko, -, ho⟩ := Reach.within lay.types (hq.within lay.types okp).1
    ⟨_, okp.space, hq.choose_spec.2.1⟩ within
  have hne : ∀ sp n k, Claim prog o sp n k → n ≠ p.slot := fun sp n k h =>
    payload_ne_tag lay.types okp hq (ho _ _ _ h)
  have es : storeRef prog host (.host o.space o.slot o.lane) o.ty v =
      storeState prog host (prog.types.size + 1) o.space o.slot o.lane o.ty v := by
    rcases oko.space with h | h <;> rw [h] <;> rfl
  rw [es] at hstore
  obtain ⟨rfl, hval', ha⟩ := store_keeps laws tys _ o.space o.slot o.lane o.ty v typing oko.space oko.slot hv
    (fun _ _ _ h => h) _ _ _ _ _ hval hstore
  have hkeep := ha.mono (R' := fun _ n _ => n = p.slot) fun sp n k h h' =>
    hne sp n k (touch_claim lay.types _ _ _ _ _ _ oko.storage oko.lane oko.slot sp n k h') h
  obtain ⟨info, hty, -, variants, variant, hk, -⟩ := hq
  have etag : (loadEnumTag prog host (.host p.space p.slot p.lane) p.ty : InterpM ρ σ Nat) = (do
      let w ← stateRead host p.space p.slot
      if w % 2 ^ enumTagBits variants.size < variants.size then pure (w % 2 ^ enumTagBits variants.size)
      else liftHost (Fe.M.panic 0x21)) := by
    unfold loadEnumTag typeInfo
    rcases okp.space with h | h <;> rw [h] <;> simp [hty, hk, expectSome]
  rw [etag] at hload ⊢
  obtain ⟨word, _, _, h₁, h₂⟩ := hload.bind_inv
  obtain ⟨rfl, rfl, hlt, w', h₃, hlt', e⟩ := read_local laws hval hval' hkeep okp.space okp.slot h₁
  obtain rfl : w' = word := word_ext hlt hlt' fun b hb => e b hb rfl
  refine h₃.bind ?_
  split at h₂
  · rename_i hb
    obtain ⟨rfl, rfl, rfl⟩ := h₂.pure_inv
    rw [ite_eq_left hb]
    exact Runs.pure _
  · exact absurd h₂ (by unfold Runs; intro h; cases h)

/-- **What lies apart by its slots stays apart.**  Two whole values (contract fields, entries of mappings or dynamic
    arrays) whose slots do not meet: writing one, or a part of it, leaves what is read in the other.  For two entries,
    or an entry and a field, `slots` is the assumption that the hashes that place them do not collide. -/
theorem root_write_keeps_root (ok : programOk prog = true) (laws : StorageLaws host valid) {fr fr' : Frame}
    {root root' r r' : Ref} {rootTy rootTy' ty ty' : TypeId} {slot slot' n n' : Nat}
    (base : Root prog host root rootTy slot n) (base' : Root prog host root' rootTy' slot' n')
    (slots : ∀ d e, d < n → e < n' → (slot + d) % 2 ^ 256 ≠ (slot' + e) % 2 ^ 256)
    (within : Reach ρ σ prog fr root rootTy r ty) (within' : Reach ρ σ prog fr' root' rootTy' r' ty') :
    WriteKeeps prog host valid r ty r' ty' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨p₀, rfl, rfl, rfl, rfl, ok₀, pin₀⟩ := base.placed lay
  obtain ⟨q₀, rfl, rfl, rfl, rfl, ok₀', pin₀'⟩ := base'.placed lay
  obtain ⟨p, rfl, rfl, okp, -, hp⟩ := Reach.within lay.types ok₀ pin₀ within
  obtain ⟨q, rfl, rfl, okq, -, hq⟩ := Reach.within lay.types ok₀' pin₀' within'
  intro ctx s s₁ s₂ st st₁ st₂ tys typing v x hval hv hload hstore
  refine (store_keeps_apart lay.types laws okp okq (fun sp m k hsp h h' => ?_) hv hval hload hstore).2
  obtain ⟨-, ⟨d, hd, e₁⟩, -⟩ := hp _ _ _ h
  obtain ⟨-, ⟨e, he, e₂⟩, -⟩ := hq _ _ _ h'
  exact slots d e hd he (e₁.symm.trans e₂)

/-- A value stored at `r` reads back: if a store there of a value of its type succeeds, a load there gives the value. -/
def ReadsBack (prog : Program) (host : Host ρ σ) (valid : ρ → σ → Prop) (r : Ref) (ty : TypeId) : Prop :=
  ∀ (ctx : ρ) (s s₁ : σ) (st st₁ : InterpState) (tys : Array TypeId) (v : Value),
    valid ctx s → hasType prog tys (prog.types.size + 1) ty v = true →
    Runs (storeRef prog host r ty v) st ctx s () st₁ s₁ → Runs (loadRef prog host r ty) st₁ ctx s₁ v st₁ s₁

theorem ReadBack.reads (wf : stateTypesOk prog = true) (laws : StorageLaws host valid) {p : Placed}
    (h : ReadBack prog p) : ReadsBack prog host valid (.host p.space p.slot p.lane) p.ty := by
  obtain ⟨ok, hin, cap, hcap⟩ := h
  intro ctx s s₁ st st₁ tys v hval hv hstore
  have el : loadRef prog host (.host p.space p.slot p.lane) p.ty =
      loadState prog host (prog.types.size + 1) p.space p.slot p.lane p.ty := by
    rcases ok.space with h | h <;> rw [h] <;> rfl
  have es : storeRef prog host (.host p.space p.slot p.lane) p.ty v =
      storeState prog host (prog.types.size + 1) p.space p.slot p.lane p.ty v := by
    rcases ok.space with h | h <;> rw [h] <;> rfl
  rw [es] at hstore
  rw [el]
  obtain ⟨rfl, -, h⟩ := round_trip wf laws _ p ok hin hcap hv hval hstore
  exact h

/-- **A value stored in a contract field reads back**, and so does one stored in a part of a field, however deep.  So
    the parts of a value do not overlap, lanes lose nothing, and a store of a whole value leaves all of it. -/
theorem field_reads_back (ok : programOk prog = true) (laws : StorageLaws host valid) {fr : Frame} {i : Nat}
    {f : ContractField} (hf : prog.contract.fields[i]? = some f) (sf : StateSpace f.space)
    {ctx : ρ} {st st₁ : InterpState} {s s₁ : σ} {r₀ r : Ref} {ty : TypeId}
    (fieldAt : Runs (fieldRef prog host i) st ctx s r₀ st₁ s₁)
    (within : Reach ρ σ prog fr (pinRef prog f.ty r₀) f.ty r ty) : ReadsBack prog host valid r ty := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  rw [fieldRef_state hf sf fieldAt] at within
  obtain ⟨q, rfl, rfl, hq⟩ := Reach.readBack lay.types (placedField_readBack sf (lay.fields _ _ hf)) within
  exact hq.reads lay.types laws

/-- As `field_reads_back`, for a value at any slot, as an entry of a mapping or a dynamic array is, whose type has no
    access or closure in it (`storable`; the check says so of every contract field's type). -/
theorem entry_reads_back (ok : programOk prog = true) (laws : StorageLaws host valid) {fr : Frame}
    {space : AddressSpace} {slot cap : Nat} {ty₀ ty : TypeId} {r : Ref} (state : StateSpace space)
    (lt : slot < 2 ^ 256) (storage : hasStorage prog ty₀ = true) (plain : storable prog cap ty₀ = true)
    (within : Reach ρ σ prog fr (pinRef prog ty₀ (.host space slot none)) ty₀ r ty) :
    ReadsBack prog host valid r ty := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨q, rfl, rfl, hq⟩ := Reach.readBack (p := ⟨pinnedSpace prog ty₀ space, slot, none, ty₀⟩) lay.types
    ⟨⟨pinnedSpace_state state, lt, storage, fun l hl => (by cases hl)⟩, fun l hl => (by cases hl), cap, plain⟩ within
  exact hq.reads lay.types laws

/-- A lane of a part of a recorded layout lies within its slot; it holds every value of an integer type (or a `bool`)
    of that part, or the bytes a newtype says it takes. -/
theorem lane_holds (ok : programOk prog = true) {ty part : TypeId} {info partInfo : TypeInfo}
    {tys : Array TypeId} {places : Array Placement} {i : Nat} {p : Placement} {l : Lane}
    (hty : prog.types[ty]? = some info) (hf : fieldTys info = some tys)
    (hp : info.storage.bind (·.fields) = some places) (hn : newtype? info = none)
    (hi : tys[i]? = some part) (hpi : places[i]? = some p) (hl : placementLane p = some l)
    (hpart : prog.types[part]? = some partInfo) :
    l.offset + l.width ≤ 32 ∧
      (∀ bits signed, partInfo.kind = .int bits signed → bits ≤ 8 * l.width) ∧
      (partInfo.kind = .bool → 1 ≤ l.width) ∧
      (∀ width field, newtype? partInfo = some (width, field) → width ≤ l.width) := by
  obtain ⟨hparts, -⟩ := product_ok (programOk_inv ok).1.types hty hn hf hp
  obtain ⟨-, -, -, h⟩ := hparts i part p hi hpi
  rw [hl, Option.all_some] at h
  unfold laneOk isAccess kind? at h
  simp only [hpart, Option.map_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, -⟩, -⟩, -⟩ := h
  refine ⟨h₁, fun bits signed hk => ?_, fun hk => ?_, fun width field hnt => ?_⟩
  · unfold laneNeed at h₂
    simp only [hpart, hk] at h₂
    split at h₂
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      simp at h₂
      omega
    · simp at h₂
  · unfold laneNeed at h₂
    simpa only [hpart, hk, Option.any_some, decide_eq_true_eq, Bool.false_eq_true, false_or] using h₂
  · unfold laneNeed typeFuel at h₂
    rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;>
    · simp only [hpart, hk, hnt, Bool.false_eq_true, false_or] at h₂
      split at h₂
      · split at h₂
        · simpa using h₂
        · simp at h₂
      · simp at h₂

/-! ## Collections -/

theorem collection_claims {ty : TypeId} (h : collectionOk prog ty = true) {p : Placed} (ok : PlacedOk prog p)
    (pin : Pinned prog p) (hty : p.ty = ty) (k : Nat) : Claim prog p p.space p.slot k := by
  subst hty
  unfold collectionOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  obtain ⟨space, hsp, hspace⟩ := pin
  refine ⟨?_, ⟨0, h₁, (Nat.mod_eq_of_lt ok.slot).symm⟩, ?_⟩
  · rw [hspace]; rcases hsp with rfl | rfl <;> assumption
  · unfold laneless at h₂
    rw [Option.any_eq_true] at h₂
    obtain ⟨info, hty, h₂⟩ := h₂
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h₂
    apply ok.laneAll hty h₂.1 <;> intros <;> intro hk <;> simp [hk] at h₂

/-- A type whose values lie in one slot and have no parts: a collection, an integer, a `bool`, a pointer or a short
    string. -/
def Leaf (prog : Program) (ty : TypeId) : Prop :=
  ty ∈ collections prog ∨ ∃ info, prog.types[ty]? = some info ∧
    ((∃ bits signed, info.kind = .int bits signed) ∨ info.kind = .bool ∨ (∃ t space, info.kind = .ptr t space) ∨
      ∃ capacity, info.kind = .string capacity)

theorem Leaf.claims (lay : LayoutOk prog) {p : Placed} (h : Leaf prog p.ty) (ok : PlacedOk prog p)
    (pin : Pinned prog p) : ∃ k, Claim prog p p.space p.slot k := by
  rcases h with h | ⟨info, hty, h⟩
  · exact ⟨0, collection_claims (lay.collections _ h) ok pin rfl 0⟩
  · obtain ⟨info', layout, hty', hl⟩ := hasStorage_iff.1 ok.storage
    obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
    have hok := stateTypeOk_of lay.types hty hl
    unfold stateTypeOk at hok
    have hlane : ∃ k, laneSet p.lane k := by
      cases hp : p.lane with
      | none => exact ⟨0, trivial⟩
      | some l =>
        refine ⟨l.offset, fun hs => ⟨Nat.le_refl _, ?_⟩⟩
        rcases (ok.lane l hp hs).2 with ha | ⟨_, _, -, hw⟩
        · unfold isAccess kind? at ha
          rw [hty] at ha
          rcases h with ⟨_, _, hk⟩ | hk | ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp [hk] at ha
        · omega
    obtain ⟨k, hk⟩ := hlane
    refine ⟨k, ?_, ⟨0, ?_, (Nat.mod_eq_of_lt ok.slot).symm⟩, hk⟩
    · unfold ProgramOk.claims
      rcases h with ⟨_, _, hk⟩ | hk | ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp [hty, hk]
    · rw [slotsOf_eq hty hl]
      rcases h with ⟨_, _, hk⟩ | hk | ⟨_, _, hk⟩ | ⟨_, hk⟩ <;>
        simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hok <;> omega

/-- `r` and `r'` are not at one slot of one space. -/
def SlotsDiffer (r r' : Ref) : Prop :=
  ∀ space slot lane lane', r = .host space slot lane → r' ≠ .host space slot lane'

/-- **A collection has its slot to itself.**  A collection whose entries the program reaches (a mapping or a dynamic
    array) in one contract field, and another one, or a scalar, in a different field, have different slots or lie in
    different spaces.  So the hashes that place the entries of two collections have different inputs. -/
theorem collection_ne_fields (ok : programOk prog = true) {fr fr' : Frame}
    {i j : Nat} {f g : ContractField} (hij : i ≠ j) (hf : prog.contract.fields[i]? = some f)
    (hg : prog.contract.fields[j]? = some g) (sf : StateSpace f.space) (sg : StateSpace g.space)
    {ctx ctx' : ρ} {st st₁ st' st₁' : InterpState} {s s₁ s' s₁' : σ} {r₀ r₀' r r' : Ref} {ty ty' : TypeId}
    (fieldAt : Runs (fieldRef prog host i) st ctx s r₀ st₁ s₁)
    (fieldAt' : Runs (fieldRef prog host j) st' ctx' s' r₀' st₁' s₁')
    (within : Reach ρ σ prog fr (pinRef prog f.ty r₀) f.ty r ty)
    (within' : Reach ρ σ prog fr' (pinRef prog g.ty r₀') g.ty r' ty')
    (coll : ty ∈ collections prog) (leaf : Leaf prog ty') : SlotsDiffer r r' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨okf, pf, -⟩ := placedField_ok sf (lay.fields _ _ hf)
  obtain ⟨okg, pg, -⟩ := placedField_ok sg (lay.fields _ _ hg)
  rw [fieldRef_state hf sf fieldAt] at within
  rw [fieldRef_state hg sg fieldAt'] at within'
  obtain ⟨p, rfl, hp, okp, pinp, hp'⟩ := Reach.within lay.types okf pf within
  obtain ⟨q, rfl, rfl, okq, pinq, hq'⟩ := Reach.within lay.types okg pg within'
  intro space slot lane lane' e e'
  injection e with e₁ e₂
  injection e' with e₃ e₄
  obtain ⟨k, h₂⟩ := leaf.claims lay okq pinq
  have h₁ := collection_claims (lay.collections _ coll) okp pinp hp k
  rw [e₃, e₄, ← e₁, ← e₂] at h₂
  exact fields_apart lay hij hf hg sf sg okp.space (hp' _ _ _ h₁) (hq' _ _ _ h₂)

/-- As `collection_ne_fields`, for a collection and another one, or a scalar, in different parts of one value. -/
theorem collection_ne_parts (ok : programOk prog = true) {fr₀ fr fr' : Frame}
    {root r₀ r₁ r₁' r r' : Ref} {rootTy ty₀ ty₁ ty₁' ty ty' : TypeId} {slot n : Nat} {a b : Step}
    {ctx ctx' : ρ} {st st₁ st' st₁' : InterpState} {s s₁ s' s₁' : σ}
    (base : Root prog host root rootTy slot n) (to : Reach ρ σ prog fr₀ root rootTy r₀ ty₀)
    (hab : StepsApart fr fr' a b) (bound : InBounds prog fr ty₀ a) (bound' : InBounds prog fr' ty₀ b)
    (step : Runs (refStep prog fr r₀ ty₀ a) st ctx s (r₁, ty₁) st₁ s₁)
    (step' : Runs (refStep prog fr' r₀ ty₀ b) st' ctx' s' (r₁', ty₁') st₁' s₁')
    (within : Reach ρ σ prog fr r₁ ty₁ r ty) (within' : Reach ρ σ prog fr' r₁' ty₁' r' ty')
    (coll : ty ∈ collections prog) (leaf : Leaf prog ty') : SlotsDiffer r r' := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨p₀, rfl, rfl, -, -, ok₀, pin₀⟩ := base.placed lay
  obtain ⟨p, rfl, rfl, okp, -, -⟩ := Reach.within lay.types ok₀ pin₀ to
  obtain ⟨q, k, hout, hk, hq⟩ := refStep_part okp.space bound step
  obtain ⟨q', k', hout', hk', hq'⟩ := refStep_part okp.space bound' step'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout'
  obtain ⟨o, rfl, hty, oko, pino, ho⟩ := Reach.within lay.types (hq.within lay.types okp).1
    ⟨_, okp.space, hq.choose_spec.2.1⟩ within
  obtain ⟨o', rfl, rfl, oko', pino', ho'⟩ := Reach.within lay.types (hq'.within lay.types okp).1
    ⟨_, okp.space, hq'.choose_spec.2.1⟩ within'
  intro space slot lane lane' e e'
  injection e with e₁ e₂
  injection e' with e₃ e₄
  obtain ⟨k, h₂⟩ := leaf.claims lay oko' pino'
  have h₁ := collection_claims (lay.collections _ coll) oko pino hty k
  rw [e₃, e₄, ← e₁, ← e₂] at h₂
  exact hq.apart lay.types okp (hab _ _ hk hk') hq' oko.space (ho _ _ _ h₁) (ho' _ _ _ h₂)

/-! ## Immutable fields -/

theorem codeApart_get {l : List ContractField} {i j : Nat} {a b : ContractField} (h : codeApart l = true)
    (hij : i < j) (hi : l[i]? = some a) (hj : l[j]? = some b) :
    a.slot.val.toNat + a.slotCount ≤ b.slot.val.toNat ∨ b.slot.val.toNat + b.slotCount ≤ a.slot.val.toNat := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [codeApart, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hi
      cases hi
      simpa using h.1 _ (List.mem_of_getElem? hj)
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      exact ih h.2 (by omega) hi hj

theorem codeField_ok (ok : LayoutOk prog) {i : Nat} {f : ContractField}
    (hf : prog.contract.fields[i]? = some f) (sf : f.space = .code) :
    memSize prog f.ty ≤ 32 * f.slotCount ∧
      f.slot.val.toNat + f.slotCount ≤ prog.contract.codeSlotCount ∧ prog.contract.codeSlotCount * 32 ≤ wordMod := by
  have := ok.fields _ _ hf
  unfold fieldOk at this
  rw [sf] at this
  have e : isState .code = false := rfl
  simp only [e, Bool.false_eq_true, ite_false, BEq.rfl, Bool.true_and] at this
  unfold codeFieldOk at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.2, this.1.2, this.2⟩

theorem fieldRef_code {i : Nat} {f : ContractField} (hi : prog.contract.fields[i]? = some f)
    (sf : f.space = .code) {st st₁ : InterpState} {ctx : ρ} {s s₁ : σ} {r : Ref}
    (h : Runs (fieldRef prog host i) st ctx s r st₁ s₁) : ∃ size st₂ s₂,
      Runs (liftHost (host.ctx .codeSize) : InterpM ρ σ Nat) st ctx s size st₂ s₂ ∧ r = .host .code
        ((size + wordMod - (prog.contract.codeSlotCount - f.slot.val.toNat) * 32) % wordMod) none := by
  unfold fieldRef at h
  obtain ⟨f', _, _, h₁, h'⟩ := h.bind_inv
  obtain ⟨hf, rfl, rfl⟩ := Runs.expectSome_inv h₁
  obtain rfl : f = f' := by rw [hi] at hf; exact Option.some.inj hf
  rw [sf] at h'
  obtain ⟨size, _, _, h₂, h₃⟩ := h'.bind_inv
  obtain ⟨rfl, -, -⟩ := h₃.pure_inv
  exact ⟨size, _, _, h₂, rfl⟩

/-- **Different immutable fields do not overlap**: in one state, the bytes of code that fe-spec reads two of them
    from are different ones. -/
theorem immutables_apart (ok : programOk prog = true) {i j : Nat} {f g : ContractField} (hij : i ≠ j)
    (hf : prog.contract.fields[i]? = some f) (hg : prog.contract.fields[j]? = some g)
    (sf : f.space = .code) (sg : g.space = .code)
    {ctx : ρ} {st st₁ st₁' : InterpState} {s s₁ s₁' : σ} {r r' : Ref}
    (fieldAt : Runs (fieldRef prog host i) st ctx s r st₁ s₁)
    (fieldAt' : Runs (fieldRef prog host j) st ctx s r' st₁' s₁') :
    ∃ a b, r = .host .code a none ∧ r' = .host .code b none ∧
      ∀ x y, x < memSize prog f.ty → y < memSize prog g.ty → (a + x) % 2 ^ 256 ≠ (b + y) % 2 ^ 256 := by
  obtain ⟨lay, -⟩ := programOk_inv ok
  obtain ⟨size, _, _, h₁, rfl⟩ := fieldRef_code hf sf fieldAt
  obtain ⟨size', _, _, h₂, rfl⟩ := fieldRef_code hg sg fieldAt'
  obtain ⟨rfl, -, -⟩ := h₁.det h₂
  refine ⟨_, _, rfl, rfl, fun x y hx hy e => ?_⟩
  obtain ⟨m₁, b₁, w⟩ := codeField_ok lay hf sf
  obtain ⟨m₂, b₂, -⟩ := codeField_ok lay hg sg
  have main : ∀ {i j : Nat} {f g : ContractField}, i < j → prog.contract.fields[i]? = some f →
      prog.contract.fields[j]? = some g → f.space = .code → g.space = .code →
      f.slot.val.toNat + f.slotCount ≤ g.slot.val.toNat ∨ g.slot.val.toNat + g.slotCount ≤ f.slot.val.toNat := by
    intro i j f g hij hi hj hf hg
    obtain ⟨i', j', h, h₁, h₂⟩ := getElem?_filter_lt (p := fun f : ContractField => !isState f.space)
      (l := prog.contract.fields.toList) hij (by simpa using hi) (by simpa using hj) (by rw [hf]; rfl) (by rw [hg]; rfl)
    exact codeApart_get lay.code h h₁ h₂
  have ha : f.slot.val.toNat + f.slotCount ≤ g.slot.val.toNat ∨
      g.slot.val.toNat + g.slotCount ≤ f.slot.val.toNat := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact main h hf hg sf sg
    · exact (main h hg hf sg sf).symm
  have e' : ((size + wordMod - prog.contract.codeSlotCount * 32) + (f.slot.val.toNat * 32 + x)) % wordMod =
      ((size + wordMod - prog.contract.codeSlotCount * 32) + (g.slot.val.toNat * 32 + y)) % wordMod := by
    change (_ % wordMod + x) % wordMod = (_ % wordMod + y) % wordMod at e
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at e
    have shift (slot x : Nat) (h : slot ≤ prog.contract.codeSlotCount) :
        size + wordMod - (prog.contract.codeSlotCount - slot) * 32 + x =
          (size + wordMod - prog.contract.codeSlotCount * 32) + (slot * 32 + x) := by omega
    rwa [shift _ _ (by omega), shift _ _ (by omega)] at e
  have := offset_inj (by omega) (by omega) e'
  omega

/-! ## Memory -/

/-- A value stored in memory reads back as it was (fe-spec's `storeRef_loadRef_memory`): the parts of a value do not
    overlap there. -/
theorem memory_round_trip (ok : programOk prog = true) (laws : MemoryLaws host valid) (tys : Array TypeId)
    (addr : Nat) (ty : TypeId) (v : Value) (hT : hasType prog tys (prog.types.size + 1) ty v = true)
    (hfit : addr + memSize prog ty < 2 ^ 256) (st st' : InterpState) (ctx : ρ) (s s' : σ) (hval : valid ctx s)
    (h : Runs (storeRef prog host (.host .memory addr none) ty v) st ctx s () st' s') :
    valid ctx s' ∧ Runs (loadRef prog host (.host .memory addr none) ty) st' ctx s' v st' s' :=
  storeRef_loadRef_memory prog host laws (programOk_inv ok).1.memory tys addr none ty v hT hfit st st' ctx s s' hval h

/-- A store in memory changes nothing outside the value's own bytes (fe-spec's `storeRef_memory_frame`). -/
theorem memory_frame (ok : programOk prog = true) (laws : MemoryLaws host valid) (tys : Array TypeId)
    (addr : Nat) (ty : TypeId) (v : Value) (hT : hasType prog tys (prog.types.size + 1) ty v = true)
    (hfit : addr + memSize prog ty < 2 ^ 256) (st st' : InterpState) (ctx : ρ) (s s' : σ) (hval : valid ctx s)
    (h : Runs (storeRef prog host (.host .memory addr none) ty v) st ctx s () st' s') :
    st' = st ∧ KeepsOutside host ctx addr (addr + memSize prog ty) s s' :=
  storeRef_memory_frame prog host laws (programOk_inv ok).1.memory tys addr none ty v hT hfit st st' ctx s s' hval h

/-! ## The entry plan -/

/-- The arguments the entry passes the body `body` of function `func`: one for each parameter, each a field of the
    decoded arguments (of type `argsTy`), of the type of the body's parameter (a `view` parameter may be given a plain
    value of its target: `givenTy`). -/
def ArgsOk (prog : Program) (func : FuncId) (body : Body) (argsTy : TypeId) (argFields : Array Nat) : Prop :=
  argFields.size = body.paramCount ∧
    ∀ (i field : Nat), argFields[i]? = some field → ∃ ty, (productFields prog argsTy).bind (·[field]?) = some ty ∧
      ∀ param, paramTy? prog func i = some param → givenTy prog param = ty

/-- The effects the entry passes `body`: each contract field named is one of the contract's, of the type named; a
    place that the body says is contract field `f` has that field's type, and the effect passed for its provider is
    field `f`; and an effect is passed for every other provider the body takes from its caller. -/
structure EffectsOk (prog : Program) (body : Body) (effects : Array EntryEffect) : Prop where
  fields : ∀ e ∈ effects, ∀ i, e.source = .contractField i →
    ∃ f, prog.contract.fields[i]? = some f ∧ f.ty = e.ty
  places : ∀ root ∈ body.roots, ∀ binding i, root.kind = .provider binding → binding.source = .contractField i →
    (∃ f, prog.contract.fields[i]? = some f ∧ f.ty = root.ty) ∧
      ∃ e, effects.toList.find? (·.provider == binding.provider) = some e ∧ e.source = .contractField i
  params : ∀ root ∈ body.roots, ∀ binding i, root.kind = .provider binding → binding.source = .usesParam i →
    ∃ e, effects.toList.find? (·.provider == binding.provider) = some e
  values : ∀ input ∈ body.inputs, ∀ provider, input.input = .effect provider →
    ∃ e, effects.toList.find? (·.provider == provider) = some e

/-- A recv arm's plan is well formed. -/
structure ArmOk (prog : Program) (arm : ArmPlan) : Prop where
  /-- An arm that is no fallback has a selector below `2 ^ 32`, and a decoder. -/
  selector : arm.fallback = false → (∃ n, arm.selector = some n ∧ n < 2 ^ 32) ∧ arm.decode.isSome
  /-- A fallback has no selector and takes no arguments. -/
  fallback : arm.fallback = true → arm.selector = none ∧ arm.argFields = #[]
  /-- The decoder takes one argument, the root object, and gives the decoded arguments. -/
  decoder : ∀ d, arm.decode = some d → prog.arity d = some 1 ∧ resultTy? prog d = some arm.argsTy
  /-- The arm's function is a recv arm's body, whose arguments and effects the plan supplies; its result is returned
      through `returnValue` exactly if it is not `()`, and `returnValue` takes a value of its type. -/
  body : ∃ func projection dropImpl result body, prog.funcs[arm.func]? = some func ∧
    func.kind = .body .recv projection dropImpl result body ∧ ArgsOk prog arm.func body arm.argsTy arm.argFields ∧
    EffectsOk prog body arm.effects ∧ (arm.returnValue.isSome ↔ isUnit prog result = false) ∧
    arm.retTy = (if isUnit prog result then none else some result) ∧
    ∀ f, arm.returnValue = some f → prog.arity f = some 2 ∧ paramTy? prog f 1 = some result

theorem owner_eq {a b : Owner} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem source_eq {a : Option ProviderSource} {i : Nat} (h : (a == some (.contractField i)) = true) :
    a = some (.contractField i) := by
  cases a with
  | none => cases h
  | some a =>
    cases a with
    | contractField j => exact congrArg (some ∘ ProviderSource.contractField) (of_decide_eq_true h)
    | _ => cases h

theorem planBody?_inv {owner : Owner} {f : FuncId} {result : TypeId} {body : Body}
    (h : planBody? prog owner f = some (result, body)) : ∃ func projection dropImpl,
      prog.funcs[f]? = some func ∧ func.kind = .body owner projection dropImpl result body := by
  unfold planBody? at h
  split at h
  · rename_i name mayReturn o projection dropImpl result' body' hf
    split at h
    · rename_i ho
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, projection, dropImpl, hf, by rw [owner_eq ho]⟩
    · cases h
  · cases h

theorem argsOk_inv {func : FuncId} {body : Body} {argsTy : TypeId} {argFields : Array Nat}
    (h : argsOk prog func body argsTy argFields.toList = true) : ArgsOk prog func body argsTy argFields := by
  unfold argsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨by simpa using h.1, fun i field hi => ?_⟩
  have := h.2 (field, i) (List.mem_of_getElem? (i := i) (by simp [hi]))
  dsimp only at this
  split at this
  · rename_i ty hty
    refine ⟨ty, hty, fun param hp => ?_⟩
    rw [hp] at this
    simpa using this
  · cases this

theorem effectsOk_inv {body : Body} {effects : Array EntryEffect}
    (h : effectsOk prog body effects.toList = true) : EffectsOk prog body effects := by
  unfold effectsOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨fun e he i hs => ?_, fun root hr binding i hk hs => ?_, fun root hr binding i hk hs => ?_,
    fun input hi provider hk => ?_⟩
  · have := h₁ e (by simpa using he)
    rw [hs] at this
    simpa [Option.any_eq_true] using this
  · have := h₂ root (by simpa using hr)
    simp only [hk, hs, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at this
    exact ⟨this.2, Option.map_eq_some_iff.1 (source_eq this.1)⟩
  · have := h₂ root (by simpa using hr)
    simp only [hk, hs, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this
  · have := h₃ input (by simpa using hi)
    simp only [hk, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this

theorem armOk_inv {arm : ArmPlan} (h : armOk prog arm = true) : ArmOk prog arm := by
  unfold armOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  split at h₂
  · cases h₂
  · rename_i result body hb
    obtain ⟨func, projection, dropImpl, hf, hk⟩ := planBody?_inv hb
    simp only [Bool.and_eq_true] at h₂
    obtain ⟨⟨⟨ha, he⟩, hd⟩, hr⟩ := h₂
    refine ⟨fun hfb => ?_, fun hfb => ?_, fun d hdec => ?_, func, projection, dropImpl, result, body, hf, hk,
      argsOk_inv ha, effectsOk_inv he, ?_, ?_, ?_⟩
    · simpa [hfb, Option.any_eq_true] using h₁
    · simpa [hfb] using h₁
    · rw [hdec] at hd
      simpa using hd
    all_goals
      cases hv : arm.returnValue <;> simp only [hv, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at hr
    · simp [hr]
    · simp [hr]
    · simp [hr]
    · simp [hr]
    · intro f hf; cases hf
    · rintro f hf; cases hf; exact ⟨hr.1.2, hr.2⟩

theorem planOk_inv (h : planOk prog = true) : initOk prog prog.contract.init = true ∧
    (∀ arm ∈ prog.contract.runtime.arms, armOk prog arm = true) ∧
    distinct (selectors prog.contract.runtime.arms.toList) = true ∧
    (prog.contract.runtime.arms.toList.filter (·.fallback)).length ≤ 1 := by
  unfold planOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, fun arm ha => h.1.1.1.2 arm (by simpa using ha), h.1.1.2, h.1.2⟩

/-- **Every recv arm's plan is well formed** (`ArmOk`). -/
theorem arms_ok (ok : programOk prog = true) {arm : ArmPlan} (h : arm ∈ prog.contract.runtime.arms) :
    ArmOk prog arm := armOk_inv ((planOk_inv (programOk_inv ok).2).2.1 arm h)

theorem distinct_get {l : List (Option Nat)} {i j : Nat} {a b : Option Nat} (h : distinct l = true) (hij : i < j)
    (hi : l[i]? = some a) (hj : l[j]? = some b) : a ≠ b := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [distinct, Bool.and_eq_true] at h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hi
      cases hi
      rintro rfl
      have := List.mem_of_getElem? hj
      simp [this] at h
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      exact ih h.2 (by omega) hi hj

/-- **Two arms that are no fallbacks have different selectors.** -/
theorem selectors_distinct (ok : programOk prog = true) {i j : Nat} {a b : ArmPlan} (hij : i ≠ j)
    (hi : prog.contract.runtime.arms[i]? = some a) (hj : prog.contract.runtime.arms[j]? = some b)
    (ha : a.fallback = false) (hb : b.fallback = false) : a.selector ≠ b.selector := by
  have hd := (planOk_inv (programOk_inv ok).2).2.2.1
  have main : ∀ {i j : Nat} {a b : ArmPlan}, i < j → prog.contract.runtime.arms[i]? = some a →
      prog.contract.runtime.arms[j]? = some b → a.fallback = false → b.fallback = false →
      a.selector ≠ b.selector := by
    intro i j a b hij hi hj ha hb
    obtain ⟨i', j', h, h₁, h₂⟩ := getElem?_filter_lt (p := fun a : ArmPlan => !a.fallback)
      (l := prog.contract.runtime.arms.toList) hij (by simpa using hi) (by simpa using hj) (by simp [ha]) (by simp [hb])
    refine distinct_get hd h (i := i') (j := j') ?_ ?_ <;> unfold selectors <;> rw [List.getElem?_map]
    · rw [h₁]; rfl
    · rw [h₂]; rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact main h hi hj ha hb
  · exact (main h hj hi hb ha).symm

/-- **There is at most one fallback.** -/
theorem fallback_unique (ok : programOk prog = true) {i j : Nat} {a b : ArmPlan}
    (hi : prog.contract.runtime.arms[i]? = some a) (hj : prog.contract.runtime.arms[j]? = some b)
    (ha : a.fallback = true) (hb : b.fallback = true) : i = j := by
  have hl := (planOk_inv (programOk_inv ok).2).2.2.2
  have main : ∀ {i j : Nat} {a b : ArmPlan}, i < j → prog.contract.runtime.arms[i]? = some a →
      prog.contract.runtime.arms[j]? = some b → a.fallback = true → b.fallback = true → False := by
    intro i j a b hij hi hj ha hb
    obtain ⟨i', j', h, h₁, h₂⟩ := getElem?_filter_lt (p := fun a : ArmPlan => a.fallback)
      (l := prog.contract.runtime.arms.toList) hij (by simpa using hi) (by simpa using hj) ha hb
    have := (List.getElem?_eq_some_iff.1 h₂).1
    omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (main h hi hj ha hb).elim
  · exact h
  · exact (main h hj hi hb ha).elim

/-- **The dispatch picks the one arm that has the selector**: fe-spec's `runtime` looks an arm up by this very search,
    and what it finds for an arm's selector is that arm. -/
theorem dispatch (ok : programOk prog = true) {i : Nat} {arm : ArmPlan} {selector : Nat}
    (hi : prog.contract.runtime.arms[i]? = some arm) (hf : arm.fallback = false)
    (hs : arm.selector = some selector) :
    prog.contract.runtime.arms.find? (fun arm => !arm.fallback && arm.selector == some selector) = some arm := by
  cases hfind : prog.contract.runtime.arms.find? (fun arm => !arm.fallback && arm.selector == some selector) with
  | none =>
    rw [Array.find?_eq_none] at hfind
    have := hfind arm (Array.mem_of_getElem? hi)
    simp [hf, hs] at this
  | some arm' =>
    have hp := Array.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    obtain ⟨j, hj⟩ := Array.getElem?_of_mem (Array.mem_of_find?_eq_some hfind)
    by_cases hij : i = j
    · subst hij; rw [hi] at hj; exact hj.symm
    · exact absurd (hs.trans hp.2.symm) (selectors_distinct ok hij hi hj hf hp.1)

/-- The plan of `init` is well formed: its function is an `init` body, whose arguments and effects the plan supplies;
    its decoder takes the input, a position and a length, and gives the decoded arguments; without one, `init` takes no
    arguments. -/
theorem init_ok (ok : programOk prog = true) :
    (∃ func projection dropImpl result body, prog.funcs[prog.contract.init.func]? = some func ∧
      func.kind = .body .init projection dropImpl result body ∧
      ArgsOk prog prog.contract.init.func body prog.contract.init.argsTy prog.contract.init.argFields ∧
      EffectsOk prog body prog.contract.init.effects) ∧
    (∀ d, prog.contract.init.decode = some d →
      prog.arity d.decode = some 3 ∧ resultTy? prog d.decode = some prog.contract.init.argsTy) ∧
    (prog.contract.init.decode = none → prog.contract.init.argFields = #[]) := by
  have h := (planOk_inv (programOk_inv ok).2).1
  unfold initOk at h
  split at h
  · cases h
  · rename_i result body hb
    obtain ⟨func, projection, dropImpl, hf, hk⟩ := planBody?_inv hb
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha, he⟩, hd⟩ := h
    refine ⟨⟨func, projection, dropImpl, result, body, hf, hk, argsOk_inv ha, effectsOk_inv he⟩, fun d hdec => ?_,
      fun hdec => ?_⟩
    · rw [hdec] at hd; simpa using hd
    · rw [hdec] at hd
      simp only [Bool.and_eq_true] at hd
      simpa using hd.1

/-- **A selector is its signature's hash**: what the separate check `selectorsOk` gives, for an arm that records its
    signature. -/
theorem selector_is_hash (ok : selectorsOk prog = true) {arm : ArmPlan} (h : arm ∈ prog.contract.runtime.arms)
    {signature : String} (hs : arm.signature = some signature) :
    arm.selector = some (bytesNat ((Fe.Host.Keccak.keccak256 signature.toUTF8).extract 0 4)) := by
  unfold selectorsOk at ok
  have := List.all_eq_true.1 ok arm (by simpa using h)
  unfold selectorOk selectorOf at this
  simpa [hs] using this

end Fe.Link2.ProgramOk
