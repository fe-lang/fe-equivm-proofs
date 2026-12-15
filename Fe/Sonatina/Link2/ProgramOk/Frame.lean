import Fe.Sonatina.Link2.ProgramOk.Touch

/-!
# Loads read, and stores write, only what they touch

`load_local`, `store_keeps` and `store_load_apart` (see `Touch.lean`), for every type the state
codecs handle: scalars, newtypes, arrays, enums, structs and tuples, packed or not, pinned to a
state space or not.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type}

theorem wordMod_pos : 0 < wordMod := by decide

section
variable {prog : Program} {host : Host ρ σ} {valid : ρ → σ → Prop}

/-- A read of a slot, in two states that agree on some of its bytes. -/
theorem read_local (laws : StorageLaws host valid) {r : ρ} {s s' : σ} {R : Bytes}
    (hv : valid r s) (hv' : valid r s') (ha : Agree host r R s s') {space : AddressSpace}
    (hsp : StateSpace space) {slot : Nat} (hn : slot < wordMod) {st st₁ : InterpState} {w : Nat}
    {s₁ : σ} (h : Runs (stateRead host space slot) st r s w st₁ s₁) :
    st₁ = st ∧ s₁ = s ∧ w < 2 ^ 256 ∧ ∃ w', Runs (stateRead host space slot) st r s' w' st s' ∧
      w' < 2 ^ 256 ∧ ∀ b, b < 256 → R space slot (b / 8) → w'.testBit b = w.testBit b := by
  unfold Runs at h ⊢
  rw [stateRead_eq hsp] at h ⊢
  obtain ⟨hr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h
  have hlt := laws.read_lt hsp hv hr
  obtain rfl := laws.read_pure hsp hv hr
  obtain ⟨w', hw', e⟩ := ha space slot w hsp hn hr
  exact ⟨rfl, rfl, hlt, w', runI_liftHost_ok _ _ _ _ _ _ hw', laws.read_lt hsp hv' hw', e⟩

/-- What `load_local` says of one load `x`, from `s` to `s'`. -/
def Local {α : Type} (r : ρ) (s s' : σ) (x : InterpM ρ σ α) : Prop :=
  ∀ a st st₁ s₁, Runs x st r s a st₁ s₁ → st₁ = st ∧ s₁ = s ∧ Runs x st r s' a st s'

theorem Local.pure {α : Type} {r : ρ} {s s' : σ} (a : α) :
    Local r s s' (pure a : InterpM ρ σ α) := by
  intro b st st₁ s₁ h
  obtain ⟨rfl, rfl, rfl⟩ := h.pure_inv
  exact ⟨rfl, rfl, Runs.pure _⟩

theorem Local.bind {α β : Type} {r : ρ} {s s' : σ} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β}
    (hx : Local r s s' x) (hf : ∀ a, Local r s s' (f a)) : Local r s s' (x >>= f) := by
  intro b st st₁ s₁ h
  obtain ⟨a, st₂, s₂, h₁, h₂⟩ := h.bind_inv
  obtain ⟨rfl, rfl, h₁'⟩ := hx _ _ _ _ h₁
  obtain ⟨rfl, rfl, h₂'⟩ := hf a _ _ _ _ h₂
  exact ⟨rfl, rfl, h₁'.bind h₂'⟩

theorem Local.expectSome {α : Type} {r : ρ} {s s' : σ} (what : String) (o : Option α) :
    Local r s s' (Sem.expectSome what o : InterpM ρ σ α) := by
  intro a st st₁ s₁ h
  obtain ⟨rfl, rfl, rfl⟩ := h.expectSome_inv
  exact ⟨rfl, rfl, Runs.pure _⟩

theorem Local.someBind {α β : Type} {r : ρ} {s s' : σ} {what : String} {o : Option α}
    {f : α → InterpM ρ σ β} (h : ∀ a, o = some a → Local r s s' (f a)) :
    Local r s s' (Sem.expectSome what o >>= f) := by
  intro b st st₁ s₁ hr
  obtain ⟨a, _, _, h₁, h₂⟩ := hr.bind_inv
  obtain ⟨rfl, rfl, rfl⟩ := h₁.expectSome_inv
  obtain ⟨rfl, rfl, h₃⟩ := h a rfl _ _ _ _ h₂
  exact ⟨rfl, rfl, Runs.bind (Runs.pure a) h₃⟩

theorem Local.malformed {α : Type} {r : ρ} {s s' : σ} (what : String) :
    Local r s s' (Sem.malformed what : InterpM ρ σ α) :=
  fun _ _ _ _ h => h.malformed_inv.elim

theorem Local.unsupported {α : Type} {r : ρ} {s s' : σ} (what : String) :
    Local r s s' (Sem.unsupported what : InterpM ρ σ α) :=
  fun _ _ _ _ h => h.unsupported_inv.elim

theorem Local.zipExact {α β : Type} {r : ρ} {s s' : σ} (what : String) (a : Array α) (b : Array β) :
    Local r s s' (Sem.zipExact what a b : InterpM ρ σ (Array (α × β))) := by
  unfold Sem.zipExact
  split
  · exact .pure _
  · exact .malformed _

theorem Local.someMapBind {α β γ : Type} {r : ρ} {s s' : σ} {what : String} {o : Option α} {g : α → β}
    {f : β → InterpM ρ σ γ} (h : ∀ a, o = some a → Local r s s' (f (g a))) :
    Local r s s' (g <$> Sem.expectSome what o >>= f) := by
  rw [map_eq_pure_bind, bind_assoc]
  exact Local.someBind fun a ha => by rw [pure_bind]; exact h a ha

theorem Local.zipBind {α β γ : Type} {r : ρ} {s s' : σ} {what : String} {a : Array α} {b : Array β}
    {f : Array (α × β) → InterpM ρ σ γ} (h : Local r s s' (f (a.zip b))) :
    Local r s s' (Sem.zipExact what a b >>= f) := by
  intro c st st₁ s₁ hr
  obtain ⟨z, _, _, h₁, h₂⟩ := hr.bind_inv
  obtain ⟨-, -, h₁'⟩ := Local.zipExact (s' := s') what a b _ _ _ _ h₁
  obtain ⟨-, rfl, rfl, rfl⟩ := h₁.zipExact_inv
  obtain ⟨rfl, rfl, h₂'⟩ := h _ _ _ _ h₂
  exact ⟨rfl, rfl, h₁'.bind h₂'⟩

theorem Local.panic {α : Type} {r : ρ} {s s' : σ} (code : Nat) :
    Local r s s' (liftHost (Fe.M.panic code) : InterpM ρ σ α) :=
  fun _ _ _ _ h => absurd h (liftOp_error (α := α) (.panic code) _ _ _ _ _ _)

theorem Local.mapM {α β : Type} {r : ρ} {s s' : σ} {f : α → InterpM ρ σ β} :
    ∀ {l : List α}, (∀ a ∈ l, Local r s s' (f a)) → Local r s s' (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact .pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (Local.mapM fun b hb => h b (by simp [hb])).bind fun _ => .pure _

theorem slotsOf_eq {ty : TypeId} {info : TypeInfo} {layout : StorageLayout}
    (hty : prog.types[ty]? = some info) (hl : info.storage = some layout) :
    slotsOf prog ty = layout.slots := by simp [slotsOf, hty, hl]

theorem slotSpan_inv {what : String} {ty : TypeId} {st st₁ : InterpState} {r : ρ} {s s₁ : σ} {n : Nat}
    (h : Runs (slotSpan prog what ty : InterpM ρ σ Nat) st r s n st₁ s₁) :
    n = slotsOf prog ty ∧ st₁ = st ∧ s₁ = s := by
  unfold slotSpan at h
  obtain ⟨info, _, _, h₃, h₁⟩ := h.bind_inv
  obtain ⟨l, _, _, h₄, h₂⟩ := h₁.bind_inv
  obtain ⟨hty, rfl, rfl⟩ := Runs.expectSome_inv h₃
  obtain ⟨hl, rfl, rfl⟩ := Runs.expectSome_inv h₄
  obtain ⟨rfl, rfl, rfl⟩ := h₂.pure_inv
  exact ⟨(slotsOf_eq hty hl).symm, rfl, rfl⟩

theorem Local.slotSpan {r : ρ} {s s' : σ} (what : String) (ty : TypeId) :
    Local r s s' (Sem.slotSpan prog what ty : InterpM ρ σ Nat) := by
  unfold Sem.slotSpan Sem.typeInfo
  exact (Local.expectSome _ _).bind fun _ => (Local.expectSome _ _).bind fun _ => .pure _

theorem Local.variantFields {r : ρ} {s s' : σ} (what : String) (load : Nat → TypeId → InterpM ρ σ Value) :
    ∀ (tys : List TypeId) (at_ : Nat),
      (∀ i part, tys[i]? = some part →
        Local r s s' (load (at_ + ((tys.take i).map (slotsOf prog)).sum) part)) →
      Local r s s' (loadVariantFields prog what load at_ tys)
  | [], _, _ => .pure _
  | ty :: tys, at_, h => by
    unfold loadVariantFields
    have h₀ : Local r s s' (load at_ ty) := by simpa using h 0 ty (by simp)
    refine h₀.bind fun x => ?_
    intro a st st₁ s₁ hr
    obtain ⟨n, _, _, h₁, h₂⟩ := hr.bind_inv
    obtain ⟨rfl, rfl, rfl⟩ := slotSpan_inv h₁
    obtain ⟨-, -, h₁'⟩ := Local.slotSpan (prog := prog) (s' := s') what ty _ _ _ _ h₁
    have := Local.variantFields what load tys (at_ + slotsOf prog ty) fun i part hi => by
      have := h (i + 1) part (by simpa using hi)
      simpa [Nat.add_assoc] using this
    obtain ⟨e₁, e₂, h₂'⟩ := this.bind (f := fun xs => Pure.pure (x :: xs)) (fun _ => .pure _) _ _ _ _ h₂
    exact ⟨e₁, e₂, h₁'.bind h₂'⟩

/-- A load reads only what it touches: in a state that agrees with `s` there, it gives what it
    gives in `s`; and it changes nothing. -/
theorem load_local (laws : StorageLaws host valid) {r : ρ} {s s' : σ} {R : Bytes}
    (hv : valid r s) (hv' : valid r s') (ha : Agree host r R s s') :
    ∀ (fuel : Nat) (space : AddressSpace) (slot : Nat) (lane : Option Lane) (ty : TypeId),
      StateSpace space → slot < wordMod →
      (∀ sp n k, Touch prog fuel space slot lane ty sp n k → R sp n k) →
      Local r s s' (loadState prog host fuel space slot lane ty) := by
  -- One slot read and decoded: `f` decodes alike the words that agree on the slot's bytes in `R`.
  have hword : ∀ (space : AddressSpace) (slot : Nat) (f : Nat → Value), StateSpace space →
      slot < wordMod → (∀ w w', w < 2 ^ 256 → w' < 2 ^ 256 →
        (∀ b, b < 256 → R space slot (b / 8) → w'.testBit b = w.testBit b) → f w' = f w) →
      Local r s s' (do let w ← stateRead host space slot; pure (f w)) := by
    intro space slot f hsp hn hf a st st₁ s₁ h
    obtain ⟨w, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨rfl, rfl, hlt, w', h₁', hlt', e⟩ := read_local laws hv hv' ha hsp hn h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₂.pure_inv
    rw [← hf w w' hlt hlt' e]
    exact ⟨rfl, rfl, h₁'.bind (Runs.pure _)⟩
  -- A slot whose bytes are all in `R` reads the same.
  have hread : ∀ (space : AddressSpace) (slot : Nat), StateSpace space → slot < wordMod →
      (∀ k, R space slot k) → Local r s s' (stateRead host space slot) := by
    intro space slot hsp hn hl a st st₁ s₁ h
    obtain ⟨rfl, rfl, hlt, w', h₁', hlt', e⟩ := read_local laws hv hv' ha hsp hn h
    obtain rfl := word_ext hlt hlt' fun b hb => e b hb (hl _)
    exact ⟨rfl, rfl, h₁'⟩
  intro fuel
  induction fuel with
  | zero => ?_
  | succ fuel ih => ?_
  all_goals
    intro space slot lane ty hsp hn hR
    unfold loadState
    unfold Touch at hR
    unfold typeInfo
    refine Local.someBind fun info hty => ?_
    replace hR := fun sp n k h => hR sp n k ⟨info, hty, h⟩
    have hlane : ∀ (l : Lane), lane = some l → (∀ k, laneSet lane k → R space slot k) →
        ∀ w w', w < 2 ^ 256 → w' < 2 ^ 256 →
        (∀ b, b < 256 → R space slot (b / 8) → w'.testBit b = w.testBit b) → l.get w' = l.get w := by
      rintro l rfl hl w w' hw hw' e
      exact lane_get_congr l hw hw' fun b hb hb' => e b hb (hl _ fun _ => hb')
    have hwhole : ∀ w w', w < 2 ^ 256 → w' < 2 ^ 256 → (∀ k, R space slot k) →
        (∀ b, b < 256 → R space slot (b / 8) → w'.testBit b = w.testBit b) → w' = w :=
      fun w w' hw hw' hl e => word_ext hw hw' fun b hb => e b hb (hl _)
    cases hk : info.kind <;> simp only [hk] at hR ⊢
  case zero.never | zero.constArg | zero.capability | succ.never | succ.constArg | succ.capability =>
    exact .unsupported _
  case zero.array | zero.enum | zero.tuple | zero.closure | zero.struct => exact .malformed _
  case zero.item | succ.item => exact .pure _
  case zero.bool | succ.bool =>
    refine hword space slot (fun w => Value.bool (match (generalizing := false) lane with
      | none => w != 0 | some l => l.get w != 0)) hsp hn fun w w' hw hw' e => ?_
    cases hl : lane with
    | none => simp only; rw [hwhole w w' hw hw' (fun k => hR _ _ _ ⟨rfl, rfl, by rw [hl]; trivial⟩) e]
    | some l => simp only; rw [hlane l hl (fun k h => hR _ _ _ ⟨rfl, rfl, h⟩) w w' hw hw' e]
  case zero.int bits signed | succ.int bits signed =>
    refine hword space slot (fun w => Value.int (match (generalizing := false) lane with
      | none => (⟨bits, signed⟩ : IntTy).ofPattern (w % 2 ^ bits)
      | some l => (l.intTy ⟨bits, signed⟩).ofPattern (l.get w))) hsp hn fun w w' hw hw' e => ?_
    cases hl : lane with
    | none => simp only; rw [hwhole w w' hw hw' (fun k => hR _ _ _ ⟨rfl, rfl, by rw [hl]; trivial⟩) e]
    | some l => simp only; rw [hlane l hl (fun k h => hR _ _ _ ⟨rfl, rfl, h⟩) w w' hw hw' e]
  case zero.ptr | succ.ptr =>
    refine hword space slot Value.ptr hsp hn fun w w' hw hw' e => ?_
    rw [hwhole w w' hw hw' (fun k => hR _ _ _ ⟨rfl, rfl⟩) e]
  case zero.string | succ.string =>
    refine hword space slot Value.word hsp hn fun w w' hw hw' e => ?_
    rw [hwhole w w' hw hw' (fun k => hR _ _ _ ⟨rfl, rfl⟩) e]
  case succ.array elem len =>
    refine Local.someBind fun einfo hety => ?_
    refine Local.someMapBind fun layout hl => ?_
    refine Local.bind (Local.mapM fun i hi => ?_) fun _ => .pure _
    refine ih _ _ _ _ (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos) fun sp n k h => ?_
    exact hR _ _ _ ⟨i, List.mem_range.1 hi, by rw [slotsOf_eq hety hl]; exact h⟩
  case succ.enum variants =>
    refine (hread space slot hsp hn fun k => hR _ _ _ (.inl ⟨rfl, rfl⟩)).bind fun w => ?_
    split
    · rename_i htag
      refine Local.bind (Local.variantFields _ _ _ _ fun i part hi => ?_) fun _ => .pure _
      refine ih _ _ _ _ (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos) fun sp n k h => ?_
      exact hR _ _ _ (.inr ⟨_, _, i, part, Array.getElem?_eq_getElem htag, by simpa using hi, h⟩)
    · exact .panic _
  case succ.tuple | succ.closure | succ.struct =>
    cases hnt : newtype? info with
    | some wf =>
      obtain ⟨width, field⟩ := wf
      simp only [hnt] at hR ⊢
      exact (ih _ _ _ _ hsp hn hR).bind fun _ => .pure _
    | none =>
      simp only [hnt] at hR ⊢
      refine Local.someBind fun tys htys => Local.someBind fun places hpl => ?_
      refine Local.zipBind ?_
      refine Local.bind (Local.mapM fun q hq => ?_) fun _ => .pure _
      obtain ⟨part, p⟩ := q
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
      rw [Array.getElem?_toList, Array.getElem?_zip_eq_some] at hi
      refine ih _ _ _ _ (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos) fun sp n k h => ?_
      exact hR _ _ _ ⟨tys, places, i, part, p, htys, hpl, hi.1, hi.2, .inl h⟩

/-! ## Stores -/

/-- `x` changes no byte of contract state outside `T`, and nothing of the interpreter's state. -/
def Writes {α : Type} (host : Host ρ σ) (valid : ρ → σ → Prop) (r : ρ) (T : Bytes)
    (x : InterpM ρ σ α) : Prop :=
  ∀ a st st₁ s s₁, valid r s → Runs x st r s a st₁ s₁ →
    st₁ = st ∧ valid r s₁ ∧ Agree host r (fun sp n k => ¬ T sp n k) s s₁

section Writes
variable {r : ρ} {T : Bytes} {α β γ : Type}

/-- What changes nothing at all. -/
theorem Writes.of_same {x : InterpM ρ σ α}
    (h : ∀ a st st₁ s s₁, valid r s → Runs x st r s a st₁ s₁ → st₁ = st ∧ s₁ = s) :
    Writes host valid r T x := by
  intro a st st₁ s s₁ hv hr
  obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ hv hr
  exact ⟨rfl, hv, .refl _ _ _ _⟩

theorem Writes.pure (a : α) : Writes host valid r T (pure a : InterpM ρ σ α) :=
  .of_same fun _ _ _ _ _ _ h => h.pure_inv.2

theorem Writes.expectSome (what : String) (o : Option α) :
    Writes host valid r T (Sem.expectSome what o : InterpM ρ σ α) :=
  .of_same fun _ _ _ _ _ _ h => h.expectSome_inv.2

theorem Writes.liftOp (o : OpResult α) : Writes host valid r T (Sem.liftOp o : InterpM ρ σ α) :=
  .of_same fun _ _ _ _ _ _ h => h.liftOp_inv.2

theorem Writes.malformed (what : String) :
    Writes host valid r T (Sem.malformed what : InterpM ρ σ α) :=
  fun _ _ _ _ _ _ h => h.malformed_inv.elim

theorem Writes.unsupported (what : String) :
    Writes host valid r T (Sem.unsupported what : InterpM ρ σ α) :=
  fun _ _ _ _ _ _ h => h.unsupported_inv.elim

theorem Writes.bind {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} (hx : Writes host valid r T x)
    (hf : ∀ a, Writes host valid r T (f a)) : Writes host valid r T (x >>= f) := by
  intro b st st₁ s s₁ hv h
  obtain ⟨a, _, _, h₁, h₂⟩ := h.bind_inv
  obtain ⟨rfl, hv₁, e₁⟩ := hx _ _ _ _ _ hv h₁
  obtain ⟨rfl, hv₂, e₂⟩ := hf a _ _ _ _ _ hv₁ h₂
  exact ⟨rfl, hv₂, e₁.trans e₂⟩

theorem Writes.someBind {what : String} {o : Option α} {f : α → InterpM ρ σ β}
    (h : ∀ a, o = some a → Writes host valid r T (f a)) :
    Writes host valid r T (Sem.expectSome what o >>= f) := by
  intro b st st₁ s s₁ hv hr
  obtain ⟨a, _, _, h₁, h₂⟩ := hr.bind_inv
  obtain ⟨rfl, rfl, rfl⟩ := h₁.expectSome_inv
  exact h a rfl _ _ _ _ _ hv h₂

theorem Writes.someMapBind {what : String} {o : Option α} {g : α → β} {f : β → InterpM ρ σ γ}
    (h : ∀ a, o = some a → Writes host valid r T (f (g a))) :
    Writes host valid r T (g <$> Sem.expectSome what o >>= f) := by
  rw [map_eq_pure_bind, bind_assoc]
  exact Writes.someBind fun a ha => by rw [pure_bind]; exact h a ha

theorem Writes.zipBind {what : String} {a : Array α} {b : Array β}
    {f : Array (α × β) → InterpM ρ σ γ} (h : a.size = b.size → Writes host valid r T (f (a.zip b))) :
    Writes host valid r T (Sem.zipExact what a b >>= f) := by
  intro c st st₁ s s₁ hv hr
  obtain ⟨z, _, _, h₁, h₂⟩ := hr.bind_inv
  obtain ⟨hsz, rfl, rfl, rfl⟩ := h₁.zipExact_inv
  exact h hsz _ _ _ _ _ hv h₂

theorem Writes.forM {f : α → InterpM ρ σ PUnit} :
    ∀ {l : List α}, (∀ a ∈ l, Writes host valid r T (f a)) → Writes host valid r T (l.forM f)
  | [], _ => Writes.pure (host := host) PUnit.unit
  | a :: l, h => by
    show Writes host valid r T (f a >>= fun _ => l.forM f)
    exact (h a (by simp)).bind fun _ => Writes.forM fun b hb => h b (by simp [hb])

theorem Writes.read (laws : StorageLaws host valid) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) : Writes host valid r T (stateRead host space slot) := by
  refine .of_same fun w st st₁ s s₁ hv h => ?_
  unfold Runs at h
  rw [stateRead_eq hsp] at h
  obtain ⟨hr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h
  exact ⟨rfl, laws.read_pure hsp hv hr⟩

/-- What a write of `word` at `slot` leaves: every other slot, and the bits of this one that
    `word` has as the slot had them. -/
theorem write_agree (laws : StorageLaws host valid) {space : AddressSpace} (hsp : StateSpace space)
    {slot word : Nat} (hn : slot < wordMod) {st st₁ : InterpState} {s s₁ : σ} (hv : valid r s)
    (h : Runs (stateWrite host space slot word) st r s () st₁ s₁)
    (hkeep : ∀ w, runM (hostRead host space slot) r s = some (.ok (w, s)) →
      ∀ b, b < 256 → ¬ T space slot (b / 8) → word.testBit b = w.testBit b) :
    st₁ = st ∧ valid r s₁ ∧ Agree host r (fun sp n k => ¬ T sp n k) s s₁ := by
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  refine ⟨rfl, laws.write_valid hsp hv hw, ?_⟩
  intro sp n w hsp' hn' hr
  by_cases hsame : sp = space ∧ n = slot
  · obtain ⟨rfl, rfl⟩ := hsame
    refine ⟨_, laws.read_write hsp hv hw, fun b hb hT => ?_⟩
    rw [Nat.testBit_mod_two_pow, ← hkeep w hr b hb hT]
    simp [hb]
  · refine ⟨w, laws.read_write_ne hsp hsp' hv ?_ hw hr, fun _ _ _ => rfl⟩
    unfold wordMod at hn hn'
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn']
    by_cases he : sp = space
    · exact .inr fun hne => hsame ⟨he, hne⟩
    · exact .inl he

theorem Writes.write (laws : StorageLaws host valid) {space : AddressSpace} (hsp : StateSpace space)
    {slot : Nat} (word : Nat) (hn : slot < wordMod) (hT : ∀ k, T space slot k) :
    Writes host valid r T (stateWrite host space slot word) :=
  fun _ _ _ _ _ hv h => write_agree laws hsp hn hv h fun _ _ _ _ hne => (hne (hT _)).elim

/-- A store of `bits` in a shared lane changes the lane's bytes only. -/
theorem Writes.lane (laws : StorageLaws host valid) {space : AddressSpace} (hsp : StateSpace space)
    {slot : Nat} (l : Lane) {bits : Nat} (hb : bits < 2 ^ (8 * l.width)) (hn : slot < wordMod)
    (hT : ∀ k, l.offset ≤ k ∧ k < l.offset + l.width → T space slot k) :
    Writes host valid r T (do
      let w ← stateRead host space slot
      stateWrite host space slot (l.put w bits)) := by
  intro a st st₁ s s₁ hv h
  obtain ⟨w, _, _, h₁, h₂⟩ := h.bind_inv
  unfold Runs at h₁
  rw [stateRead_eq hsp] at h₁
  obtain ⟨hr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h₁
  obtain rfl := laws.read_pure hsp hv hr
  refine write_agree laws hsp hn hv h₂ fun w' hw' b hb' hne => ?_
  obtain ⟨rfl, -⟩ := runM_det hr hw'
  exact lane_put_testBit l w bits b hb fun hin => hne (hT _ hin)

theorem Writes.packedScalar : ∀ (fuel : Nat) (ty : TypeId) (v : Value),
    Writes host valid r T (Sem.packedScalar prog fuel ty v : InterpM ρ σ (IntTy × Int)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v
    unfold Sem.packedScalar
    refine Writes.bind (Writes.expectSome _ _) fun info => ?_
    split
    · exact .pure _
    · exact .pure _
    · exact .malformed _
  | succ fuel ih =>
    intro ty v
    unfold Sem.packedScalar
    refine Writes.bind (Writes.expectSome _ _) fun info => ?_
    split
    · exact .pure _
    · exact .pure _
    · simp only
      split
      · exact ih _ _
      · exact .unsupported _

theorem Writes.slotSpan (what : String) (ty : TypeId) :
    Writes host valid r T (Sem.slotSpan prog what ty : InterpM ρ σ Nat) :=
  .of_same fun _ _ _ _ _ _ h => (slotSpan_inv h).2

theorem Writes.variantFields (what : String) (store : Nat → TypeId → Value → InterpM ρ σ Unit) :
    ∀ (parts : List (TypeId × Value)) (at_ : Nat),
      (∀ i part x, parts[i]? = some (part, x) → Writes host valid r T
        (store (at_ + (((parts.map (·.1)).take i).map (slotsOf prog)).sum) part x)) →
      Writes host valid r T (storeVariantFields prog what store at_ parts)
  | [], _, _ => .pure _
  | (ty, x) :: rest, at_, h => by
    unfold storeVariantFields
    have h₀ : Writes host valid r T (store at_ ty x) := by simpa using h 0 ty x (by simp)
    refine h₀.bind fun _ => ?_
    intro a st st₁ s s₁ hv hr
    obtain ⟨n, _, _, h₁, h₂⟩ := hr.bind_inv
    obtain ⟨rfl, rfl, rfl⟩ := slotSpan_inv h₁
    exact Writes.variantFields what store rest (at_ + slotsOf prog ty) (fun i part y hi => by
      have := h (i + 1) part y (by simpa using hi)
      simpa [Nat.add_assoc] using this) _ _ _ _ _ hv h₂

/-- The fields of a product, stored: `P` holds of the slots the lane fields lie in. -/
theorem Writes.productFields (what : String) (write : Nat → Nat → InterpM ρ σ Unit)
    (store : TypeId → Placement → Value → InterpM ρ σ Unit)
    (pack : TypeId → Lane → Value → InterpM ρ σ Nat) (P : Nat → Prop)
    (hwrite : ∀ n w, P n → Writes host valid r T (write n w))
    (hpack : ∀ ty l x, Writes host valid r T (pack ty l x)) :
    ∀ (parts : List ((TypeId × Placement) × Value)) (pendingSlot : Nat) (pending : Option Nat),
      (pending.isSome → P pendingSlot) →
      (∀ ty p x l, ((ty, p), x) ∈ parts → placementLane p = some l → P p.slot) →
      (∀ ty p x, ((ty, p), x) ∈ parts → placementLane p = none →
        Writes host valid r T (store ty p x)) →
      Writes host valid r T (storeProductFields prog what write store pack pendingSlot pending parts)
  | [], n, pending, hp, _, _ => by
    unfold storeProductFields flushLanes
    cases pending with
    | none => exact .pure _
    | some w => exact hwrite _ _ (hp rfl)
  | ((ty, p), x) :: rest, n, pending, hp, hl, hs => by
    have ih := Writes.productFields what write store pack P hwrite hpack rest
    have hflush : Writes host valid r T (flushLanes write n pending) := by
      unfold flushLanes
      cases pending with
      | none => exact .pure _
      | some w => exact hwrite _ _ (hp rfl)
    have hl' := fun ty p x l h => hl ty p x l (List.mem_cons_of_mem _ h)
    have hs' := fun ty p x h => hs ty p x (List.mem_cons_of_mem _ h)
    unfold storeProductFields
    cases hpl : placementLane p with
    | none =>
      simp only
      refine (Writes.slotSpan _ _).bind fun span => ?_
      split
      · exact hflush.bind fun _ => (hs ty p x (by simp) hpl).bind fun _ => ih _ _ (by simp) hl' hs'
      · exact ih _ _ hp hl' hs'
    | some l =>
      simp only
      have hP : P p.slot := hl ty p x l (by simp) hpl
      by_cases hne : (p.slot != n) = true
      · simp only [hne, ↓reduceIte, bind_assoc, pure_bind]
        exact hflush.bind fun _ => (hpack _ _ _).bind fun _ => ih _ _ (fun _ => hP) hl' hs'
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind]
        have : p.slot = n := by simpa using hne
        exact (hpack _ _ _).bind fun _ => ih _ _ (fun _ => this ▸ hP) hl' hs'

end Writes

/-! ## Values of a type -/

section HasType
variable {tys : Array TypeId} {fuel : Nat} {ty : TypeId} {info : TypeInfo} {v : Value}

theorem hasType_array {elem : TypeId} {len : Nat} {xs : Array Value}
    (hty : prog.types[ty]? = some info) (hk : info.kind = .array elem len)
    (h : hasType prog tys (fuel + 1) ty (.agg xs) = true) :
    xs.size = len ∧ ∀ x ∈ xs.toList, hasType prog tys fuel elem x = true := by
  cases info; cases hk
  simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun x hx => (Array.all_eq_true'.1 h.2) x (Array.mem_toList_iff.1 hx)⟩

theorem hasType_enum {variants : Array VariantInfo} {i : Nat} {xs : Array Value}
    (hty : prog.types[ty]? = some info) (hk : info.kind = .enum variants)
    (h : hasType prog tys (fuel + 1) ty (.variant i xs) = true) :
    ∃ variant, variants[i]? = some variant ∧ variant.fields.size = xs.size ∧
      ∀ t x, (t, x) ∈ (variant.fields.zip xs).toList → hasType prog tys fuel t x = true := by
  cases info; cases hk
  simp only [hasType, hty] at h
  split at h
  · rename_i variant hv
    rw [Bool.and_eq_true] at h
    refine ⟨variant, hv, by simpa using h.1, fun t x hx => ?_⟩
    have := (Array.all_eq_true'.1 h.2) (t, x) (Array.mem_toList_iff.1 hx)
    exact this
  · cases h

theorem hasType_product {fields : Array TypeId} {xs : Array Value}
    (hty : prog.types[ty]? = some info) (hf : fieldTys info = some fields)
    (h : hasType prog tys (fuel + 1) ty (.agg xs) = true) :
    fields.size = xs.size ∧
      ∀ t x, (t, x) ∈ (fields.zip xs).toList → hasType prog tys fuel t x = true := by
  obtain ⟨name, kind, _, _, _, _, _, _, _⟩ := info
  cases kind <;> simp only [fieldTys, Option.some.injEq, reduceCtorEq] at hf
  case tuple | closure =>
    subst hf
    simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, fun t x hx => (Array.all_eq_true'.1 h.2) (t, x) (Array.mem_toList_iff.1 hx)⟩
  case struct fs =>
    subst hf
    simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨by simpa using h.1, fun t x hx => ?_⟩
    rw [Array.zip_map_left] at hx
    simp only [Array.toList_map, List.mem_map, Prod.map] at hx
    obtain ⟨⟨f, y⟩, hm, he⟩ := hx
    cases he
    exact (Array.all_eq_true'.1 h.2) (f, y) (Array.mem_toList_iff.1 hm)

theorem newtype_fields {width : Nat} {field : TypeId} (h : newtype? info = some (width, field)) :
    fieldTys info = some #[field] := by
  unfold newtype? oneField at h
  cases hf : fieldTys info with
  | none => simp [hf, bind, Option.bind] at h; split at h <;> simp at h; split at h <;> simp at h
  | some tys =>
    obtain ⟨l⟩ := tys
    match l with
    | [] => simp [hf, bind, Option.bind] at h; split at h <;> simp at h; split at h <;> simp at h
    | [f] =>
      simp [hf, bind, Option.bind] at h
      split at h <;> simp at h
      split at h <;> simp at h
      rw [h.2]
    | _ :: _ :: _ => simp [hf, bind, Option.bind] at h; split at h <;> simp at h; split at h <;> simp at h

end HasType

/-- A store of a value of its type writes only what it touches: every other byte of storage and
    transient storage is as it was, and so is the interpreter's state. -/
theorem store_keeps (laws : StorageLaws host valid) {r : ρ} (tys : Array TypeId) {T : Bytes} :
    ∀ (fuel : Nat) (space : AddressSpace) (slot : Nat) (lane : Option Lane) (ty : TypeId) (v : Value)
      (typing : Nat), StateSpace space → slot < wordMod → hasType prog tys typing ty v = true →
      (∀ sp n k, Touch prog fuel space slot lane ty sp n k → T sp n k) →
      Writes host valid r T (storeState prog host fuel space slot lane ty v) := by
  intro fuel
  induction fuel with
  | zero => ?_
  | succ fuel ih => ?_
  all_goals
    intro space slot lane ty v typing hsp hn hv hT
    obtain _ | typing := typing
    · cases hv
    unfold storeState
    unfold Touch at hT
    unfold typeInfo
    refine Writes.someBind fun info hty => ?_
    replace hT := fun sp n k h => hT sp n k ⟨info, hty, h⟩
    have hint : ∀ (t : IntTy) (n : Int), (∀ k, laneSet lane k → T space slot k) →
        Writes host valid r T (match (generalizing := false) lane with
          | none => stateWrite host space slot (t.pattern n)
          | some l => do
            let bits ← liftOp (l.pack t n)
            if l.shared then
              let w ← stateRead host space slot
              stateWrite host space slot (l.put w bits)
            else stateWrite host space slot (bits * 2 ^ (8 * l.offset))) := by
      intro t n hl
      cases lane with
      | none => exact .write laws hsp _ hn fun k => hl k trivial
      | some l =>
        intro a st st₁ s s₁ hv h
        obtain ⟨bits, _, _, h₁, h₂⟩ := h.bind_inv
        obtain ⟨hpk, rfl, rfl⟩ := h₁.liftOp_inv
        by_cases hs : l.shared = true
        · simp only [hs, ↓reduceIte] at h₂
          exact Writes.lane laws hsp l (pack_lt hpk) hn (fun k hk => hl k fun _ => hk) _ _ _ _ _ hv h₂
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h₂
          exact Writes.write laws hsp _ hn (fun k => hl k fun h => (hs h).elim) _ _ _ _ _ hv h₂
    cases hk : info.kind <;> cases v <;> simp only [hk] at hT ⊢
  all_goals try with_reducible_and_instances exact Writes.unsupported _
  all_goals try with_reducible_and_instances exact Writes.malformed _
  all_goals try with_reducible_and_instances exact Writes.pure _
  case zero.succ.int.int bits signed n | succ.succ.int.int bits signed n =>
    exact hint ⟨bits, signed⟩ n fun k h => hT _ _ _ ⟨rfl, rfl, h⟩
  case zero.succ.bool.bool b | succ.succ.bool.bool b =>
    have := hint ⟨8, false⟩ (if b then 1 else 0) fun k h => hT _ _ _ ⟨rfl, rfl, h⟩
    cases lane with
    | none => exact .write laws hsp _ hn fun k => hT _ _ _ ⟨rfl, rfl, trivial⟩
    | some l => exact this
  case zero.succ.ptr.ptr | succ.succ.ptr.ptr | zero.succ.string.word | succ.succ.string.word =>
    exact .write laws hsp _ hn fun k => hT _ _ _ ⟨rfl, rfl⟩
  case succ.succ.array.agg elem len xs =>
    obtain ⟨hlen, helem⟩ := hasType_array hty hk hv
    refine Writes.someBind fun einfo hety => Writes.someMapBind fun layout hl => Writes.forM ?_
    rintro ⟨x, i⟩ hx
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 hx
    have hilt : i < len := by
      have := (List.getElem?_eq_some_iff.1 hi).1; simpa [hlen] using this
    refine ih _ _ _ _ _ typing (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos)
      (helem x (List.mem_of_getElem? hi)) fun sp n k h => ?_
    exact hT _ _ _ ⟨i, hilt, by rw [slotsOf_eq hety hl]; exact h⟩
  case succ.succ.enum.variant variants tag xs =>
    obtain ⟨variant, hvar, hsz, hfield⟩ := hasType_enum hty hk hv
    refine Writes.someBind fun variant' hvar' => ?_
    obtain rfl : variant = variant' := by rw [hvar] at hvar'; exact Option.some.inj hvar'
    refine (Writes.write laws hsp _ hn fun k => hT _ _ _ (.inl ⟨rfl, rfl⟩)).bind fun _ => ?_
    refine Writes.zipBind fun _ => Writes.variantFields _ _ _ _ fun i part x hi => ?_
    refine ih _ _ _ _ _ typing (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos)
      (hfield part x (List.mem_of_getElem? hi)) fun sp n k h => ?_
    have hmap : (variant.fields.zip xs).toList.map (·.1) = variant.fields.toList := by
      rw [Array.toList_zip, List.map_fst_zip (by simp [hsz])]
    rw [hmap] at h
    rw [Array.getElem?_toList, Array.getElem?_zip_eq_some] at hi
    exact hT _ _ _ (.inr ⟨tag, variant, i, part, hvar, hi.1, h⟩)
  case succ.succ.tuple.agg _ xs | succ.succ.closure.agg _ xs | succ.succ.struct.agg _ xs =>
    cases hnt : newtype? info with
    | some wf =>
      obtain ⟨width, field⟩ := wf
      obtain ⟨hsz, hpart⟩ := hasType_product hty (newtype_fields hnt) hv
      obtain ⟨x, rfl⟩ : ∃ x, xs = #[x] := Array.size_eq_one_iff.1 (by simpa using hsz.symm)
      simp only [hnt] at hT ⊢
      exact ih _ _ _ _ _ typing hsp hn (hpart field x (by simp)) hT
    | none =>
      simp only [hnt] at hT ⊢
      refine Writes.someBind fun fields hf => Writes.someBind fun places hpl => ?_
      obtain ⟨hsz, hpart⟩ := hasType_product hty hf hv
      refine Writes.zipBind fun hsz₁ => Writes.zipBind fun hsz₂ => ?_
      -- Where a part lies among the fields.
      have hat : ∀ part p x, ((part, p), x) ∈ ((fields.zip places).zip xs).toList →
          ∃ i : Nat, fields[i]? = some part ∧ places[i]? = some p ∧ xs[i]? = some x := by
        intro part p x h
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        rw [Array.getElem?_toList, Array.getElem?_zip_eq_some, Array.getElem?_zip_eq_some] at hi
        exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
      refine Writes.productFields _ _ _ _ (fun n => ∀ k, T space ((slot + n) % wordMod) k)
        (fun n w hP => .write laws hsp _ (Nat.mod_lt _ wordMod_pos) hP)
        (fun part l x => (Writes.packedScalar _ _ _).bind fun _ => .liftOp _) _ _ _ (by simp) ?_ ?_
      · intro part p x l h hl k
        obtain ⟨i, h₁, h₂, -⟩ := hat part p x h
        refine hT _ _ _ ⟨fields, places, i, part, p, hf, hpl, h₁, h₂, .inr ⟨?_, rfl, rfl⟩⟩
        unfold placementLane at hl
        cases hpl' : p.lane <;> simp [hpl'] at hl ⊢
      · intro part p x h hl
        obtain ⟨i, h₁, h₂, h₃⟩ := hat part p x h
        refine ih _ _ _ _ _ typing (pinnedSpace_state hsp) (Nat.mod_lt _ wordMod_pos)
          (hpart part x ?_) fun sp n k ht => ?_
        · apply Array.mem_toList_iff.2
          exact Array.mem_of_getElem? (i := i) (by rw [Array.getElem?_zip_eq_some]; exact ⟨h₁, h₃⟩)
        · exact hT _ _ _ ⟨fields, places, i, part, p, hf, hpl, h₁, h₂, .inl (by rw [hl]; exact ht)⟩

/-- A store of a value of its type leaves a load that touches none of the store's bytes as it was.
    `x` is what the load gives before the store. -/
theorem store_load_apart (laws : StorageLaws host valid) {r : ρ} (tys : Array TypeId)
    {fuel fuel' typing : Nat} {space space' : AddressSpace} {slot slot' : Nat} {lane lane' : Option Lane}
    {ty ty' : TypeId} {v x : Value} {st st₁ st₂ : InterpState} {s s₁ s₂ : σ}
    (hsp : StateSpace space) (hsp' : StateSpace space') (hn : slot < wordMod) (hn' : slot' < wordMod)
    (hv : hasType prog tys typing ty v = true)
    (hapart : ∀ sp n k, Touch prog fuel space slot lane ty sp n k →
      ¬ Touch prog fuel' space' slot' lane' ty' sp n k) (hval : valid r s)
    (hload : Runs (loadState prog host fuel' space' slot' lane' ty') st r s x st₂ s₂)
    (hstore : Runs (storeState prog host fuel space slot lane ty v) st r s () st₁ s₁) :
    st₁ = st ∧ valid r s₁ ∧
      Runs (loadState prog host fuel' space' slot' lane' ty') st r s₁ x st s₁ := by
  obtain ⟨rfl, hval', ha⟩ := store_keeps laws tys fuel space slot lane ty v typing hsp hn hv
    (fun _ _ _ h => h) _ _ _ _ _ hval hstore
  have ha' := ha.mono (R' := Touch prog fuel' space' slot' lane' ty') fun sp n k h h' => hapart sp n k h' h
  exact ⟨rfl, hval', (load_local laws hval hval' ha' fuel' space' slot' lane' ty' hsp' hn'
    (fun _ _ _ h => h) _ _ _ _ hload).2.2⟩

end

end Fe.Link2.ProgramOk
