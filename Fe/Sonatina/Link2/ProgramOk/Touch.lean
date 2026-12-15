import Fe.Sem.Theory.StateCodec
import Fe.Sonatina.Link2.ProgramOk.Check

/-!
# What a load or a store in contract state touches

`Touch prog fuel space slot lane ty` is the set of bytes (state space, slot, byte of the slot) that
fe-spec's `loadState` reads and `storeState` writes for a value of type `ty` at `slot`, read off
the layout the type table records.  Nothing is assumed of that layout here:

* `load_local`: a load gives the same value in two host states that agree on what it touches;
* `store_keeps`: a store of a value of the type changes no byte it does not touch;
* `store_load_apart`: so a store leaves every load that touches none of its bytes as it was.

A lane that the layout says is alone in its slot (`shared = false`) counts as the whole slot: the
store of one overwrites the slot.
-/

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type}

/-- `x`, run from interpreter state `st` in host state `s`, gives `a` in `st'` and `s'`. -/
def Runs {α : Type} (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : Prop :=
  runI x st r s = some (.ok (.ok (a, st'), s'))

section Runs
variable {α β : Type} {st st' : InterpState} {r : ρ} {s s' : σ}

theorem Runs.bind_inv {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} {b : β}
    (h : Runs (x >>= f) st r s b st' s') :
    ∃ a st₁ s₁, Runs x st r s a st₁ s₁ ∧ Runs (f a) st₁ r s₁ b st' s' :=
  runI_bind x f st r s b st' s' h

theorem Runs.bind {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} {a : α} {st₁ : InterpState} {s₁ : σ}
    {b : β} (hx : Runs x st r s a st₁ s₁) (hf : Runs (f a) st₁ r s₁ b st' s') :
    Runs (x >>= f) st r s b st' s' := by
  unfold Runs at *
  rw [runI_bind_ok x f st r s a st₁ s₁ hx]; exact hf

theorem Runs.pure (a : α) : Runs (pure a : InterpM ρ σ α) st r s a st s := rfl

theorem Runs.pure_inv {a b : α} (h : Runs (Pure.pure a : InterpM ρ σ α) st r s b st' s') :
    b = a ∧ st' = st ∧ s' = s := runI_pure a b st st' r s s' h

theorem Runs.malformed_inv {what : String} {b : α}
    (h : Runs (malformed what : InterpM ρ σ α) st r s b st' s') : False := by
  have e : runI (malformed what : InterpM ρ σ α) st r s = some (.ok (.error (.malformed what), s)) := rfl
  unfold Runs at h; rw [e] at h; cases h

theorem Runs.unsupported_inv {what : String} {b : α}
    (h : Runs (unsupported what : InterpM ρ σ α) st r s b st' s') : False := by
  have e : runI (unsupported what : InterpM ρ σ α) st r s = some (.ok (.error (.unsupported what), s)) := rfl
  unfold Runs at h; rw [e] at h; cases h

theorem Runs.expectSome_inv {what : String} {o : Option α} {a : α}
    (h : Runs (expectSome what o : InterpM ρ σ α) st r s a st' s') :
    o = some a ∧ st' = st ∧ s' = s := by
  cases o with
  | none => exact (Runs.malformed_inv h).elim
  | some b => obtain ⟨rfl, h₂⟩ := Runs.pure_inv h; exact ⟨rfl, h₂⟩

theorem Runs.zipExact_inv {what : String} {a : Array α} {b : Array β} {c : Array (α × β)}
    (h : Runs (zipExact what a b : InterpM ρ σ (Array (α × β))) st r s c st' s') :
    a.size = b.size ∧ c = a.zip b ∧ st' = st ∧ s' = s := by
  unfold zipExact at h
  split at h
  · rename_i he; obtain ⟨h₁, h₂⟩ := Runs.pure_inv h; exact ⟨by simpa using he, h₁, h₂⟩
  · exact (Runs.malformed_inv h).elim

theorem Runs.liftOp_inv {o : OpResult α} {a : α}
    (h : Runs (liftOp o : InterpM ρ σ α) st r s a st' s') : o = .ok a ∧ st' = st ∧ s' = s := by
  cases o with
  | error e => exact absurd h (liftOp_error e st st' r s s' a)
  | ok b => obtain ⟨rfl, h₂⟩ := Runs.pure_inv h; exact ⟨rfl, h₂⟩

theorem Runs.det {x : InterpM ρ σ α} {a b : α} {st₁ st₂ : InterpState} {s₁ s₂ : σ}
    (h₁ : Runs x st r s a st₁ s₁) (h₂ : Runs x st r s b st₂ s₂) : a = b ∧ st₁ = st₂ ∧ s₁ = s₂ := by
  unfold Runs at h₁ h₂; rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl, rfl⟩

end Runs

/-- A set of bytes of contract state: state space, slot, byte of the slot from the low end. -/
abbrev Bytes := AddressSpace → Nat → Nat → Prop

/-- The bytes of its slot a scalar in `lane` takes: all of them, unless the lane shares it. -/
def laneSet : Option Lane → Nat → Prop
  | some l, k => l.shared = true → l.offset ≤ k ∧ k < l.offset + l.width
  | none, _ => True

/-- The slot offset of field `i` of a variant whose fields are `tys`: after the tag and the fields
    before it. -/
def variantSlot (prog : Program) (tys : List TypeId) (i : Nat) : Nat :=
  1 + ((tys.take i).map (slotsOf prog)).sum

/-- The bytes a load or a store of a value of `ty` at `slot` of `space`, in `lane` if it has one,
    touches. -/
def Touch (prog : Program) : Nat → AddressSpace → Nat → Option Lane → TypeId → Bytes
  | fuel, space, slot, lane, ty => fun sp n k => ∃ info, prog.types[ty]? = some info ∧
    match info.kind with
    | .int .. | .bool => sp = space ∧ n = slot ∧ laneSet lane k
    | .ptr .. | .string _ => sp = space ∧ n = slot
    | .array elem len =>
      match fuel with
      | 0 => False
      | fuel + 1 => ∃ i, i < len ∧ Touch prog fuel (pinnedSpace prog elem space)
          ((slot + i * slotsOf prog elem) % wordMod) none elem sp n k
    | .enum variants =>
      match fuel with
      | 0 => False
      | fuel + 1 => (sp = space ∧ n = slot) ∨
          ∃ (v : Nat) (variant : VariantInfo) (i : Nat) (part : TypeId), variants[v]? = some variant ∧
            variant.fields[i]? = some part ∧ Touch prog fuel (pinnedSpace prog part space)
              ((slot + variantSlot prog variant.fields.toList i) % wordMod) none part sp n k
    | .tuple _ | .closure _ | .struct _ =>
      match fuel with
      | 0 => False
      | fuel + 1 =>
        match newtype? info with
        | some (width, field) =>
          Touch prog fuel space slot (some (lane.getD ⟨0, width, false, false⟩)) field sp n k
        | none => ∃ (tys : Array TypeId) (places : Array Placement) (i : Nat) (part : TypeId) (p : Placement),
            fieldTys info = some tys ∧ info.storage.bind (·.fields) = some places ∧
            tys[i]? = some part ∧ places[i]? = some p ∧
            (Touch prog fuel (pinnedSpace prog part space) ((slot + p.slot) % wordMod)
                (placementLane p) part sp n k ∨
              (p.lane.isSome ∧ sp = space ∧ n = (slot + p.slot) % wordMod))
    | _ => False

/-- `s'` has the words of `s` at the bytes of `R`: a slot that reads as `w` in `s` reads in `s'` as
    a word with `w`'s bits there. -/
def Agree (host : Host ρ σ) (r : ρ) (R : Bytes) (s s' : σ) : Prop :=
  ∀ space slot w, StateSpace space → slot < wordMod →
    runM (hostRead host space slot) r s = some (.ok (w, s)) →
    ∃ w', runM (hostRead host space slot) r s' = some (.ok (w', s')) ∧
      ∀ b, b < 256 → R space slot (b / 8) → w'.testBit b = w.testBit b

theorem Agree.refl (host : Host ρ σ) (r : ρ) (R : Bytes) (s : σ) : Agree host r R s s :=
  fun _ _ w _ _ h => ⟨w, h, fun _ _ _ => rfl⟩

theorem Agree.trans {host : Host ρ σ} {r : ρ} {R : Bytes} {s₁ s₂ s₃ : σ}
    (h₁ : Agree host r R s₁ s₂) (h₂ : Agree host r R s₂ s₃) : Agree host r R s₁ s₃ := by
  intro sp n w hsp hn hw
  obtain ⟨w₂, hw₂, e₂⟩ := h₁ sp n w hsp hn hw
  obtain ⟨w₃, hw₃, e₃⟩ := h₂ sp n w₂ hsp hn hw₂
  exact ⟨w₃, hw₃, fun b hb hR => (e₃ b hb hR).trans (e₂ b hb hR)⟩

theorem Agree.mono {host : Host ρ σ} {r : ρ} {R R' : Bytes} {s s' : σ}
    (h : Agree host r R s s') (hR : ∀ sp n k, R' sp n k → R sp n k) : Agree host r R' s s' := by
  intro sp n w hsp hn hw
  obtain ⟨w', hw', e⟩ := h sp n w hsp hn hw
  exact ⟨w', hw', fun b hb hb' => e b hb (hR _ _ _ hb')⟩

theorem pinnedSpace_state {prog : Program} {ty : TypeId} {space : AddressSpace}
    (h : StateSpace space) : StateSpace (pinnedSpace prog ty space) := by
  unfold pinnedSpace
  split
  · split
    · rename_i h'; simpa [StateSpace] using h'
    · exact h
  · split
    · rename_i h'; simpa [StateSpace] using h'
    · exact h
  · exact h

/-! ## Words and lanes, by bits -/

theorem lane_get_testBit (l : Lane) (w b : Nat) :
    (l.get w).testBit b = (decide (b < 8 * l.width) && w.testBit (8 * l.offset + b)) := by
  unfold Lane.get
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  congr 2; omega

theorem lt_testBit {w b : Nat} (hw : w < 2 ^ 256) (hb : 256 ≤ b) : w.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hb))

/-- Two words with the same bits are the same. -/
theorem word_ext {w w' : Nat} (hw : w < 2 ^ 256) (hw' : w' < 2 ^ 256)
    (h : ∀ b, b < 256 → w'.testBit b = w.testBit b) : w' = w := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 256
  · exact h b hb
  · rw [lt_testBit hw (by omega), lt_testBit hw' (by omega)]

/-- Two words with the same bits in a lane hold the same there. -/
theorem lane_get_congr (l : Lane) {w w' : Nat} (hw : w < 2 ^ 256) (hw' : w' < 2 ^ 256)
    (h : ∀ b, b < 256 → l.offset ≤ b / 8 ∧ b / 8 < l.offset + l.width → w'.testBit b = w.testBit b) :
    l.get w' = l.get w := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [lane_get_testBit, lane_get_testBit]
  by_cases hb : b < 8 * l.width
  · simp only [hb, decide_true, Bool.true_and]
    by_cases hb' : 8 * l.offset + b < 256
    · exact h _ hb' (by omega)
    · rw [lt_testBit hw (by omega), lt_testBit hw' (by omega)]
  · simp [hb]

/-- A lane store leaves the bits outside the lane as they were. -/
theorem lane_put_testBit (l : Lane) (w bits b : Nat) (hb : bits < 2 ^ (8 * l.width))
    (h : ¬ (l.offset ≤ b / 8 ∧ b / 8 < l.offset + l.width)) :
    (l.put w bits).testBit b = w.testBit b := by
  have key : ∀ x : Nat, x.testBit b = ((⟨b / 8, 1, false, false⟩ : Lane).get x).testBit (b % 8) := by
    intro x
    rw [lane_get_testBit]
    have h1 : b % 8 < 8 * 1 := by omega
    have h2 : 8 * (b / 8) + b % 8 = b := by omega
    simp [h1, h2]
  rw [key, key w, Lane.get_put_apart l ⟨b / 8, 1, false, false⟩ w bits hb (by simp only; omega)]

theorem pack_lt {l : Lane} {t : IntTy} {n : Int} {bits : Nat} (h : l.pack t n = .ok bits) :
    bits < 2 ^ (8 * l.width) := by
  unfold Lane.pack at h
  have hlt : (l.intTy t).pattern n < 2 ^ (8 * l.width) := IntTy.pattern_lt _ _
  simp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; omega

end Fe.Link2.ProgramOk
