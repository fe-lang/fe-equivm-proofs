import Fe.Sonatina.Link2.ProgramOk.Place

/-!
# fe-spec's place resolution, inverted

Where `fieldRef` puts a contract field, and where `refStep` puts a part, in terms of `Placed`.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Host Fe.Sem

variable {ρ σ : Type} {prog : Program} {host : Host ρ σ}

/-- The index a step names has the value `n` in frame `fr`. -/
def IndexIs (fr : Frame) : Index → Nat → Prop
  | .const i, n => i = n
  | .value v, n => fr.env[v]? = some (some (.int n))

/-- The part that `step` selects in frame `fr`. -/
def StepKey (fr : Frame) : Step → Key → Prop
  | .field i, k => k = .field i
  | .variantField v i, k => k = .variant v i
  | .index index, k => ∃ n, IndexIs fr index n ∧ k = .index n
  | .entry _, _ => False

/-- An index step stays within the array (the machine's `checkIndex` comes before it). -/
def InBounds (prog : Program) (fr : Frame) (ty : TypeId) (step : Step) : Prop :=
  ∀ index info elem len n, step = .index index → prog.types[ty]? = some info →
    info.kind = .array elem len → IndexIs fr index n → n < len

theorem indexNat_inv {fr : Frame} {index : Index} {st st₁ : InterpState} {r : ρ} {s s₁ : σ} {n : Nat}
    (h : Runs (indexNat fr index : InterpM ρ σ Nat) st r s n st₁ s₁) : IndexIs fr index n ∧ st₁ = st ∧ s₁ = s := by
  cases index with
  | const i =>
    obtain ⟨rfl, rfl, rfl⟩ := Runs.pure_inv (by simpa only [indexNat] using h)
    exact ⟨rfl, rfl, rfl⟩
  | value v =>
    unfold indexNat at h
    obtain ⟨x, _, _, h₁, h₂⟩ := h.bind_inv
    unfold Frame.value at h₁
    split at h₁
    · rename_i y hy
      obtain ⟨rfl, rfl, rfl⟩ := h₁.pure_inv
      split at h₂
      · rename_i m
        split at h₂
        · obtain ⟨rfl, rfl, rfl⟩ := h₂.pure_inv
          refine ⟨?_, rfl, rfl⟩
          rename_i hm
          show _ = some (some (Value.int (m.toNat : Int)))
          rw [Int.toNat_of_nonneg hm, hy]
        · exact h₂.malformed_inv.elim
      · exact h₂.malformed_inv.elim
    · exact h₁.malformed_inv.elim
    · exact h₁.malformed_inv.elim

theorem variantFold_inv : ∀ (tys : List TypeId) (init : Nat) {n : Nat} {st st₁ : InterpState} {r : ρ} {s s₁ : σ},
    Runs (tys.foldlM (init := init) fun slot fieldTy => do
        pure (slot + (← expectSome "storage layout" ((← typeInfo prog fieldTy).storage)).slots) :
      InterpM ρ σ Nat) st r s n st₁ s₁ →
    n = init + (tys.map (slotsOf prog)).sum ∧ st₁ = st ∧ s₁ = s
  | [], init, n, st, st₁, r, s, s₁, h => by
    obtain ⟨rfl, rfl, rfl⟩ := Runs.pure_inv (by simpa only [List.foldlM_nil] using h)
    simp
  | ty :: tys, init, n, st, st₁, r, s, s₁, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨m, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨info, _, _, h₃, h₄⟩ := h₁.bind_inv
    obtain ⟨l, _, _, h₅, h₆⟩ := h₄.bind_inv
    obtain ⟨hty, rfl, rfl⟩ := Runs.expectSome_inv h₃
    obtain ⟨hl, rfl, rfl⟩ := Runs.expectSome_inv h₅
    obtain ⟨rfl, rfl, rfl⟩ := h₆.pure_inv
    obtain ⟨rfl, rfl, rfl⟩ := variantFold_inv tys _ h₂
    simp [slotsOf_eq hty hl, Nat.add_assoc]

theorem stepTy_inv {ty part : TypeId} {step : Step} {st st₁ : InterpState} {r : ρ} {s s₁ : σ}
    (h : Runs (stepTy prog ty step : InterpM ρ σ TypeId) st r s part st₁ s₁) :
    st₁ = st ∧ s₁ = s ∧ ∃ info, prog.types[ty]? = some info ∧
      match (generalizing := false) step with
      | .field i => ∃ tys, fieldTys info = some tys ∧ tys[i]? = some part
      | .variantField v i => ∃ variants variant, info.kind = .enum variants ∧ variants[v]? = some variant ∧
          variant.fields[i]? = some part
      | .index _ => ∃ len, info.kind = .array part len
      | .entry _ => False := by
  unfold stepTy at h
  replace h := h.bind_inv
  obtain ⟨info, _, _, h₁, h⟩ := h
  obtain ⟨hty, rfl, rfl⟩ := Runs.expectSome_inv h₁
  split at h
  · rename_i fields i hk
    obtain ⟨hi, rfl, rfl⟩ := Runs.expectSome_inv h
    exact ⟨rfl, rfl, info, hty, fields, by simp [fieldTys, hk], hi⟩
  · rename_i fields i hk
    obtain ⟨hi, rfl, rfl⟩ := Runs.expectSome_inv h
    exact ⟨rfl, rfl, info, hty, fields, by simp [fieldTys, hk], hi⟩
  · rename_i fields i hk
    rw [map_eq_pure_bind] at h
    obtain ⟨f, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨hi, rfl, rfl⟩ := Runs.expectSome_inv h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₂.pure_inv
    exact ⟨rfl, rfl, info, hty, fields.map (·.ty), by simp [fieldTys, hk], by simp [hi]⟩
  · rename_i variants v i hk
    obtain ⟨variant, _, _, h₁, h₂⟩ := h.bind_inv
    obtain ⟨hv, rfl, rfl⟩ := Runs.expectSome_inv h₁
    obtain ⟨hi, rfl, rfl⟩ := Runs.expectSome_inv h₂
    exact ⟨rfl, rfl, info, hty, variants, variant, hk, hv, hi⟩
  · rename_i elem len _ hk
    obtain ⟨rfl, rfl, rfl⟩ := h.pure_inv
    exact ⟨rfl, rfl, info, hty, len, hk⟩
  · exact h.unsupported_inv.elim
  · exact h.malformed_inv.elim

/-- Where fe-spec's `refStep` puts the part a step selects of a value in contract state. -/
theorem refStep_part {fr : Frame} {p : Placed} {step : Step} {out : Ref × TypeId} {st st₁ : InterpState}
    {r : ρ} {s s₁ : σ} (hsp : StateSpace p.space) (hin : InBounds prog fr p.ty step)
    (h : Runs (refStep prog fr (.host p.space p.slot p.lane) p.ty step : InterpM ρ σ _) st r s out st₁ s₁) :
    ∃ q key, out = (.host q.space q.slot q.lane, q.ty) ∧ StepKey fr step key ∧ PartAt prog p key q := by
  obtain ⟨space, slot, lane, ty⟩ := p
  dsimp only at hsp hin h ⊢
  unfold refStep at h
  obtain ⟨part, _, _, h₁, h'⟩ := h.bind_inv
  obtain ⟨rfl, rfl, info, hty, hpart⟩ := stepTy_inv h₁
  obtain ⟨info', _, _, h₂, h''⟩ := h'.bind_inv
  obtain ⟨hty', rfl, rfl⟩ := Runs.expectSome_inv h₂
  obtain rfl : info = info' := by rw [hty] at hty'; exact Option.some.inj hty'
  have key : ∃ slot' lane' key, out = (.host (pinnedSpace prog part space) slot' lane', part) ∧
      StepKey fr step key ∧
      PartAt prog ⟨space, slot, lane, ty⟩ key ⟨pinnedSpace prog part space, slot', lane', part⟩ := by
    rcases hsp with rfl | rfl <;>
    · cases step with
      | field i =>
        obtain ⟨tys, hf, hi⟩ := hpart
        dsimp only at h''
        cases hnt : newtype? info with
        | some wf =>
          obtain ⟨width, field⟩ := wf
          simp only [hnt] at h''
          obtain ⟨r', _, _, h₈, h₉⟩ := h''.bind_inv
          obtain ⟨rfl, rfl, rfl⟩ := h₈.pure_inv
          obtain ⟨rfl, -, -⟩ := h₉.pure_inv
          refine ⟨_, _, .field i, rfl, rfl, info, hty, rfl, tys, hf, hi, ?_⟩
          simp only [hnt]
          refine ⟨trivial, ?_⟩
          cases lane with
          | none => exact .inr ⟨_, rfl, rfl, fun l hl => (by cases hl), rfl, rfl⟩
          | some l =>
            cases hp : l.partial with
            | true => left; simp [hp]
            | false => exact .inr ⟨_, by simp only [hp]; rfl, rfl, fun l' hl => (by cases hl; exact hp), rfl, rfl⟩
        | none =>
          simp only [hnt] at h''
          obtain ⟨places, _, _, h₄, h₅⟩ := h''.bind_inv
          obtain ⟨hp, rfl, rfl⟩ := Runs.expectSome_inv h₄
          obtain ⟨pl, _, _, h₆, h₇⟩ := h₅.bind_inv
          obtain ⟨hpi, rfl, rfl⟩ := Runs.expectSome_inv h₆
          obtain ⟨r', _, _, h₈, h₉⟩ := h₇.bind_inv
          obtain ⟨rfl, rfl, rfl⟩ := h₈.pure_inv
          obtain ⟨rfl, -, -⟩ := h₉.pure_inv
          refine ⟨_, _, .field i, rfl, rfl, info, hty, rfl, tys, hf, hi, ?_⟩
          simp only [hnt]
          exact ⟨places, pl, hp, hpi, rfl, rfl⟩
      | variantField v i =>
        obtain ⟨variants, variant, hk, hv, hi⟩ := hpart
        simp only [hk] at h''
        obtain ⟨variant', _, _, h₄, h₅⟩ := h''.bind_inv
        obtain ⟨hv', rfl, rfl⟩ := Runs.expectSome_inv h₄
        obtain rfl : variant = variant' := by rw [hv] at hv'; exact Option.some.inj hv'
        obtain ⟨n, _, _, h₆, h₇⟩ := h₅.bind_inv
        rw [← Array.foldlM_toList] at h₆
        obtain ⟨rfl, rfl, rfl⟩ := variantFold_inv _ _ h₆
        obtain ⟨r', _, _, h₈, h₉⟩ := h₇.bind_inv
        obtain ⟨rfl, rfl, rfl⟩ := h₈.pure_inv
        obtain ⟨rfl, -, -⟩ := h₉.pure_inv
        refine ⟨_, _, .variant v i, rfl, rfl, info, hty, rfl, variants, variant, hk, hv, hi, rfl, ?_⟩
        simp [variantSlot]
      | index index =>
        obtain ⟨len, hk⟩ := hpart
        dsimp only at h''
        obtain ⟨n, _, _, h₄, h₅⟩ := h''.bind_inv
        obtain ⟨hn, rfl, rfl⟩ := indexNat_inv h₄
        obtain ⟨info', _, _, h₆, h₇⟩ := h₅.bind_inv
        obtain ⟨hp, rfl, rfl⟩ := Runs.expectSome_inv h₆
        obtain ⟨l, _, _, h₈, h₉⟩ := h₇.bind_inv
        obtain ⟨hl, rfl, rfl⟩ := Runs.expectSome_inv h₈
        obtain ⟨r', _, _, h₁₀, h₁₁⟩ := h₉.bind_inv
        obtain ⟨rfl, rfl, rfl⟩ := h₁₀.pure_inv
        obtain ⟨rfl, -, -⟩ := h₁₁.pure_inv
        refine ⟨_, _, .index n, rfl, ⟨n, hn, rfl⟩, info, hty, rfl, part, len, hk,
          hin index info part len n rfl hty hk hn, rfl, rfl, ?_⟩
        simp only [slotsOf_eq hp hl]
      | entry _ => exact hpart.elim
  obtain ⟨slot', lane', key, rfl, hkey, hq⟩ := key
  exact ⟨_, key, rfl, hkey, hq⟩

/-- `r'`, of type `ty'`, is reached from `r`, of type `ty`, by steps of fe-spec's `refStep` (fields,
    variant fields, indices in bounds), in frame `fr`. -/
inductive Reach (ρ σ : Type) (prog : Program) (fr : Frame) : Ref → TypeId → Ref → TypeId → Prop
  | here (r : Ref) (ty : TypeId) : Reach ρ σ prog fr r ty r ty
  | step {r r₁ r₂ : Ref} {ty ty₁ ty₂ : TypeId} {step : Step} {st st' : InterpState} {ctx : ρ} {s s' : σ}
      (bound : InBounds prog fr ty step)
      (part : Runs (refStep prog fr r ty step : InterpM ρ σ _) st ctx s (r₁, ty₁) st' s')
      (rest : Reach ρ σ prog fr r₁ ty₁ r₂ ty₂) : Reach ρ σ prog fr r ty r₂ ty₂

/-- The place `q` is reached at lies in a space that its type's pinning leaves as it is. -/
def Pinned (prog : Program) (q : Placed) : Prop := ∃ space, StateSpace space ∧ q.space = pinnedSpace prog q.ty space

theorem Reach.within (wf : stateTypesOk prog = true) {fr : Frame} {p : Placed} {r' : Ref} {ty' : TypeId}
    (ok : PlacedOk prog p) (hpin : Pinned prog p)
    (h : Reach ρ σ prog fr (.host p.space p.slot p.lane) p.ty r' ty') :
    ∃ q, r' = .host q.space q.slot q.lane ∧ q.ty = ty' ∧ PlacedOk prog q ∧ Pinned prog q ∧
      ∀ sp n k, Claim prog q sp n k → Claim prog p sp n k := by
  generalize hr : Ref.host p.space p.slot p.lane = r at h
  generalize ht : p.ty = ty at h
  induction h generalizing p with
  | here r ty => exact ⟨p, hr.symm, ht, ok, hpin, fun _ _ _ h => h⟩
  | step bound part _ ih =>
    subst hr ht
    obtain ⟨q, key, hout, -, hq⟩ := refStep_part ok.space bound part
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
    obtain ⟨okq, hle⟩ := hq.within wf ok
    obtain ⟨q', h₁, h₂, h₃, h₄, h₅⟩ := ih okq ⟨p.space, ok.space, hq.choose_spec.2.1⟩ rfl rfl
    exact ⟨q', h₁, h₂, h₃, h₄, fun sp n k h => hle sp n k (h₅ sp n k h)⟩

/-- A load or a store in contract state touches contract state only. -/
theorem touch_state : ∀ (fuel : Nat) {space : AddressSpace} {slot : Nat} {lane : Option Lane} {ty : TypeId}
    {sp : AddressSpace} {n k : Nat}, StateSpace space → Touch prog fuel space slot lane ty sp n k →
    StateSpace sp := by
  intro fuel
  induction fuel with
  | zero =>
    intro space slot lane ty sp n k hsp h
    unfold Touch at h
    obtain ⟨info, hty, h⟩ := h
    cases hk : info.kind <;> simp only [hk] at h <;> first | (obtain ⟨rfl, -⟩ := h; exact hsp) | cases h
  | succ fuel ih =>
    intro space slot lane ty sp n k hsp h
    unfold Touch at h
    obtain ⟨info, hty, h⟩ := h
    cases hk : info.kind <;> simp only [hk] at h
    case int | bool | ptr | string => obtain ⟨rfl, -⟩ := h; exact hsp
    case array => obtain ⟨i, -, h⟩ := h; exact ih (pinnedSpace_state hsp) h
    case «enum» =>
      rcases h with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, h⟩
      · exact hsp
      · exact ih (pinnedSpace_state hsp) h
    case tuple | closure | struct =>
      split at h
      · exact ih hsp h
      · obtain ⟨_, _, _, _, _, -, -, -, -, h | ⟨-, rfl, -⟩⟩ := h
        · exact ih (pinnedSpace_state hsp) h
        · exact hsp
    all_goals cases h

/-- A store of a value at one place leaves what a load gives at another whose region it shares no
    byte with, through fe-spec's `storeRef` and `loadRef`. -/
theorem store_keeps_apart {valid : ρ → σ → Prop} (wf : stateTypesOk prog = true) (laws : StorageLaws host valid)
    {p q : Placed} (okp : PlacedOk prog p) (okq : PlacedOk prog q)
    (hapart : ∀ sp n k, StateSpace sp → Claim prog p sp n k → Claim prog q sp n k → False)
    {ctx : ρ} {tys : Array TypeId} {typing : Nat} {v x : Value} {st st₁ st₂ : InterpState} {s s₁ s₂ : σ}
    (hv : hasType prog tys typing p.ty v = true) (hval : valid ctx s)
    (hload : Runs (loadRef prog host (.host q.space q.slot q.lane) q.ty) st ctx s x st₂ s₂)
    (hstore : Runs (storeRef prog host (.host p.space p.slot p.lane) p.ty v) st ctx s () st₁ s₁) :
    valid ctx s₁ ∧ Runs (loadRef prog host (.host q.space q.slot q.lane) q.ty) st₁ ctx s₁ x st₁ s₁ := by
  have el : loadRef prog host (.host q.space q.slot q.lane) q.ty =
      loadState prog host (prog.types.size + 1) q.space q.slot q.lane q.ty := by
    rcases okq.space with h | h <;> rw [h] <;> rfl
  have es : storeRef prog host (.host p.space p.slot p.lane) p.ty v =
      storeState prog host (prog.types.size + 1) p.space p.slot p.lane p.ty v := by
    rcases okp.space with h | h <;> rw [h] <;> rfl
  rw [el] at hload ⊢
  rw [es] at hstore
  obtain ⟨rfl, hval', h⟩ := store_load_apart laws tys okp.space okq.space okp.slot okq.slot hv
    (fun sp n k h h' => hapart sp n k (touch_state _ okp.space h)
      (touch_claim wf _ _ _ _ _ _ okp.storage okp.lane okp.slot sp n k h)
      (touch_claim wf _ _ _ _ _ _ okq.storage okq.lane okq.slot sp n k h')) hval hload hstore
  exact ⟨hval', h⟩

/-! ## Contract fields -/

structure LayoutOk (prog : Program) : Prop where
  types : stateTypesOk prog = true
  memory : MemWF prog
  fields : ∀ (i : Nat) f, prog.contract.fields[i]? = some f → fieldOk prog f = true
  apart : allApart prog ((stateFields prog).map (placedField prog)) = true
  code : codeApart (codeFields prog) = true
  collections : ∀ ty ∈ collections prog, collectionOk prog ty = true

theorem layoutOk_inv (h : layoutOk prog = true) : LayoutOk prog := by
  unfold layoutOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  exact ⟨h₁, memWF?_sound prog h₂, fun i f hi => h₃ f (List.mem_of_getElem? (i := i) (by simpa using hi)),
    h₄, h₅, h₆⟩

theorem isState_iff {space : AddressSpace} : isState space = true ↔ StateSpace space := by
  cases space <;> simp [isState, StateSpace]

theorem placedField_ok {f : ContractField} (hsp : StateSpace f.space) (h : fieldOk prog f = true) :
    PlacedOk prog (placedField prog f) ∧ Pinned prog (placedField prog f) ∧
      f.slot.val.toNat + slotsOf prog f.ty < wordMod := by
  unfold fieldOk at h
  rw [ite_eq_left (isState_iff.2 hsp)] at h
  unfold stateFieldOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, h₁⟩, -⟩, -⟩, h₂⟩, h₃⟩ := h
  refine ⟨⟨pinnedSpace_state hsp, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h₂, h₁, ?_⟩, ⟨_, hsp, rfl⟩, h₂⟩
  intro l hl hs
  have hl : fieldLane f = some l := hl
  unfold fieldLane at hl
  cases hf : f.lane with
  | none => simp [hf] at hl
  | some l' =>
    rw [hf] at hl h₃
    simp only [Option.bind_some, Option.all_some] at hl h₃
    split at hl
    · rename_i hp
      cases hl
      rw [hp] at h₃
      exact laneOk_fits h₃ _ rfl hs
    · cases hl

/-- Where fe-spec's `fieldRef` puts a field of contract state. -/
theorem fieldRef_state {i : Nat} {f : ContractField} (hi : prog.contract.fields[i]? = some f)
    (hsp : StateSpace f.space) {st st₁ : InterpState} {ctx : ρ} {s s₁ : σ} {r : Ref}
    (h : Runs (fieldRef prog host i) st ctx s r st₁ s₁) :
    pinRef prog f.ty r = .host (placedField prog f).space (placedField prog f).slot (placedField prog f).lane := by
  unfold fieldRef at h
  obtain ⟨f', _, _, h₁, h'⟩ := h.bind_inv
  obtain ⟨hf, rfl, rfl⟩ := Runs.expectSome_inv h₁
  obtain rfl : f = f' := by rw [hi] at hf; exact Option.some.inj hf
  rcases hsp with hsp | hsp <;> rw [hsp] at h' <;> dsimp only at h' <;> obtain ⟨rfl, -, -⟩ := h'.pure_inv <;>
    simp only [pinRef, placedField, fieldLane, hsp]

theorem getElem?_filter_lt {α : Type} {p : α → Bool} {l : List α} {i j : Nat} {a b : α} (hij : i < j)
    (hi : l[i]? = some a) (hj : l[j]? = some b) (ha : p a = true) (hb : p b = true) :
    ∃ i' j' : Nat, i' < j' ∧ (l.filter p)[i']? = some a ∧ (l.filter p)[j']? = some b := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hi
      cases hi
      obtain ⟨j', hj'⟩ := List.getElem?_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? hj, hb⟩)
      exact ⟨0, j' + 1, by omega, by simp [ha], by simpa [ha] using hj'⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      obtain ⟨i', j', h, h₁, h₂⟩ := ih (by omega) hi hj
      by_cases hx : p x = true
      · exact ⟨i' + 1, j' + 1, by omega, by simpa [hx] using h₁, by simpa [hx] using h₂⟩
      · exact ⟨i', j', h, by simpa [hx] using h₁, by simpa [hx] using h₂⟩

/-- The regions of two different fields of contract state share no byte. -/
theorem fields_apart (ok : LayoutOk prog) {i j : Nat} {f g : ContractField} (hij : i ≠ j)
    (hi : prog.contract.fields[i]? = some f) (hj : prog.contract.fields[j]? = some g)
    (hf : StateSpace f.space) (hg : StateSpace g.space) {sp : AddressSpace} {n k : Nat} (hsp : StateSpace sp)
    (h₁ : Claim prog (placedField prog f) sp n k) (h₂ : Claim prog (placedField prog g) sp n k) : False := by
  obtain ⟨okf, -, bf⟩ := placedField_ok hf (ok.fields i f hi)
  obtain ⟨okg, -, bg⟩ := placedField_ok hg (ok.fields j g hj)
  have base : ∀ p : Placed, p.slot < wordMod → { p with slot := (0 + p.slot) % wordMod } = p := by
    intro p hp; cases p; simp at hp ⊢; exact Nat.mod_eq_of_lt hp
  have main : ∀ {i j : Nat} {f g : ContractField}, i < j → prog.contract.fields[i]? = some f →
      prog.contract.fields[j]? = some g → StateSpace f.space → StateSpace g.space →
      apart prog (placedField prog f) (placedField prog g) = true := by
    intro i j f g hij hi hj hf hg
    obtain ⟨i', j', h, h₁, h₂⟩ := getElem?_filter_lt (p := fun f : ContractField => isState f.space)
      (l := prog.contract.fields.toList) hij
      (by simpa using hi) (by simpa using hj) (isState_iff.2 hf) (isState_iff.2 hg)
    refine allApart_get ok.apart h (i := i') (j := j') ?_ ?_ <;> rw [List.getElem?_map] <;> unfold stateFields
    · rw [h₁]; rfl
    · rw [h₂]; rfl
  rw [← base _ okf.slot] at h₁
  rw [← base _ okg.slot] at h₂
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact apart_claim (main h hi hj hf hg) (Nat.le_of_lt bf) (Nat.le_of_lt bg) 0 hsp h₁ h₂
  · exact apart_claim (main h hj hi hg hf) (Nat.le_of_lt bg) (Nat.le_of_lt bf) 0 hsp h₂ h₁

end Fe.Link2.ProgramOk
