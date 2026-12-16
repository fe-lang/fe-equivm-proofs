import Fe.Sonatina.Term.Step
import Fe.Sonatina.RealFeed

/-!
# The gas bound is sound

`check_sound`: if `Term.check lim code nodes = some G`, every call of `code` within `lim` that starts with at least `G`
gas ends, and not for want of gas or of stack (`EndsFrom`).
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina.Check

/-! ## Memory words -/

/-- Each word the checker knows is in its interval. -/
def MemRel (mem : List (Nat × Iv)) (m : ByteArray) : Prop :=
  ∀ p ∈ mem, p.2.has (uInt256OfByteArray (m.readWithPadding p.1 32))

theorem MemRel.forget {mem : List (Nat × Iv)} {m src : ByteArray} {off size : Iv} {a c : UInt256} {sa : Nat}
    (h : MemRel mem m) (ha : off.has a) (hc : size.has c) :
    MemRel (forget off size mem) (src.write sa m a.toNat c.toNat) := by
  intro p hp
  have hcu := hc.2
  unfold Term.forget at hp
  split_ifs at hp with h0
  · have : c.toNat = 0 := by simp only [beq_iff_eq] at h0; omega
    rw [this, show src.write sa m a.toNat 0 = m by unfold ByteArray.write; rw [ite_eq_left rfl]]
    exact h p hp
  · simp only [List.mem_filter, Bool.or_eq_true, Nat.ble_eq] at hp
    obtain ⟨hp, hd⟩ := hp
    rw [readWithPadding_congr (m := m) fun i hi => write_outside _ _ _ _ _ _ (by
      have := ha.1; have := ha.2; omega)]
    exact h p hp

theorem MemRel.store {mem : List (Nat × Iv)} {m : ByteArray} {off v : Iv} {a b : UInt256} (h : MemRel mem m)
    (ha : off.has a) (hb : v.has b) (hlt : a.toNat < 2 ^ 32) :
    MemRel (store off v mem) (b.toByteArray.write 0 m a.toNat 32) := by
  have hf : MemRel (Term.forget off (.const 32) mem) (b.toByteArray.write 0 m a.toNat 32) :=
    h.forget (c := .ofNat 32) ha (Iv.const_has rfl)
  unfold Term.store
  split_ifs with hc
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [← Iv.isConst_eq hc ha]
      have hus : 2 ^ 32 ≤ USize.size := by rcases USize.size_eq with h | h <;> rw [h] <;> decide
      have : (b.toByteArray.write 0 m a.toNat 32).readWithPadding a.toNat 32 = b.toByteArray := by
        apply ByteArray.ext
        apply Array.ext
        · rw [ByteArray.size_data, ByteArray.size_data, readWithPadding_size', Reasoning.Theory.toByteArray_size]
        · intro i h1 h2
          have hi : i < 32 := by rwa [ByteArray.size_data, readWithPadding_size'] at h1
          have e := readWithPadding_getD (b.toByteArray.write 0 m a.toNat 32) a.toNat 32 i hi
          rw [mstore_getD b m a.toNat _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left] at e
          simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
            Option.getD_some] using e
      rw [this, Reasoning.Theory.uInt256OfByteArray_toByteArray]
      exact hb
    · exact hf p hp
  · exact hf

theorem MemRel.load {mem : List (Nat × Iv)} {m : ByteArray} {off : Iv} {a : UInt256} (h : MemRel mem m)
    (ha : off.has a) : (load off mem).has (uInt256OfByteArray (m.readWithPadding a.toNat 32)) := by
  unfold Term.load
  split_ifs with hc
  · cases hf : mem.find? fun p => p.1 == off.lo with
    | none => exact Iv.top_has _
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [beq_iff_eq] at he
      rw [Iv.isConst_eq hc ha, ← he]
      exact h p hp
  · exact Iv.top_has _

/-! ## States -/

/-- The run's state `s` is one of the abstract state `a`. -/
structure Rel (lim : Limits) (I : ExecutionEnv) (a : AState) (s : State) : Prop where
  env : s.executionEnv = I
  pc : s.machineState.pc.toNat = a.pc
  stack : List.Forall₂ Iv.has a.stack s.machineState.stack
  mem : MemRel a.mem s.machineState.memory
  words : s.machineState.activeWords.toNat ≤ lim.words

/-- `G` gas and the fee of the cap on active memory cover the rest of the run. -/
def Enough (lim : Limits) (G : Nat) (s : State) : Prop :=
  G + memCost lim.words ≤ s.machineState.gasAvailable.toNat + memCost s.machineState.activeWords.toNat

theorem stackLe_has : ∀ {as bs : List Iv} {l : List UInt256}, stackLe as bs = true → List.Forall₂ Iv.has as l →
    List.Forall₂ Iv.has bs l
  | [], [], _, _, .nil => .nil
  | a :: as, b :: bs, x :: xs, h, .cons hx hxs => by
    simp only [stackLe, Bool.and_eq_true] at h
    exact .cons (Iv.le_has h.1 hx) (stackLe_has h.2 hxs)
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

theorem Rel.mono {lim : Limits} {I : ExecutionEnv} {a b : AState} {s : State} (h : Rel lim I a s)
    (hle : a.le b = true) : Rel lim I b s := by
  simp only [AState.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hle
  refine ⟨h.env, h.pc.trans hle.1.1, stackLe_has hle.1.2 h.stack, fun p hp => ?_, h.words⟩
  obtain ⟨q, hq, he, hl⟩ := hle.2 p hp
  rw [← he]
  exact Iv.le_has hl (h.mem q hq)

/-! ## One instruction -/

/-- The states an instruction goes on to. -/
def Out.succs : Out → List AState
  | .halt => []
  | .next t => [t]
  | .jump ts => ts

/-- How the step from `s` leaves the run: it has ended, not for want of gas or of stack, or it goes on to a state of one
    of `ts` with `G` gas left. -/
def Leaves (lim : Limits) (I : ExecutionEnv) (ts : List AState) (G : Nat) (s : State) : Prop :=
  (∃ e, Xstep (D_J s.executionEnv.code 0) s = .error e ∧ Own e) ∨
  (∃ s' r, Xstep (D_J s.executionEnv.code 0) s = .ok (s', some r)) ∨
  ∃ s' t, Xstep (D_J s.executionEnv.code 0) s = .ok (s', none) ∧ t ∈ ts ∧ Rel lim I t s' ∧ Enough lim G s'

theorem Goes.leaves {lim : Limits} {I : ExecutionEnv} {ts : List AState} {G c c' : Nat} {s : State} {pc : UInt256}
    {P : List UInt256 → Prop} {m : ByteArray} {aw : Nat} (h : Goes s c' pc P m aw) (hI : s.executionEnv = I)
    (hh : s.machineState.stack.length < 1024) (hg : Enough lim (c + G) s) (hc : c' ≤ c) (haw : aw ≤ lim.words)
    (hts : ∃ t ∈ ts, pc.toNat = t.pc ∧ (∀ l, P l → List.Forall₂ Iv.has t.stack l) ∧ MemRel t.mem m) :
    Leaves lim I ts G s := by
  have hm := memCost_mono haw
  unfold Enough at hg
  rcases h (by omega) hh with h | ⟨s', hx, he, hpc, hst, hmem, hw, hgas⟩
  · exact .inl h
  · obtain ⟨t, ht, htpc, hts, htm⟩ := hts
    refine .inr (.inr ⟨s', t, hx, ht, ⟨he.trans hI, by rw [hpc, htpc], hts _ hst, by rw [hmem]; exact htm,
      by rw [hw]; exact haw⟩, ?_⟩)
    unfold Enough
    rw [hw]
    omega

theorem Halts.leaves {lim : Limits} {I : ExecutionEnv} {ts : List AState} {G c : Nat} {s : State}
    {aw : Nat} (h : Halts s aw) (hh : s.machineState.stack.length < 1024) (hg : Enough lim (c + G) s)
    (haw : aw ≤ lim.words) : Leaves lim I ts G s := by
  have hm := memCost_mono haw
  unfold Enough at hg
  rcases h (by omega) hh with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem forall₂_take_drop {as : List Iv} {l : List UInt256} (h : List.Forall₂ Iv.has as l) (n : Nat) :
    List.Forall₂ Iv.has (as.take n) (l.take n) ∧ List.Forall₂ Iv.has (as.drop n) (l.drop n) :=
  ⟨List.forall₂_take n h, List.forall₂_drop n h⟩

theorem forall₂_get {as : List Iv} {l : List UInt256} (h : List.Forall₂ Iv.has as l) {n : Nat} {a : Iv}
    (ha : as[n]? = some a) : ∃ x, l[n]? = some x ∧ a.has x := by
  induction h generalizing n with
  | nil => simp at ha
  | cons hx _ ih =>
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢; subst ha; exact ⟨_, rfl, hx⟩
    | succ n => simp only [List.getElem?_cons_succ] at ha ⊢; exact ih ha

theorem forall₂_set {as : List Iv} {l : List UInt256} (h : List.Forall₂ Iv.has as l) {a : Iv} {x : UInt256}
    (hx : a.has x) (n : Nat) : List.Forall₂ Iv.has (as.set n a) (l.set n x) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons hy hs ih =>
    cases n with
    | zero => exact .cons hx hs
    | succ n => exact .cons hy (ih n)

/-- An access within the cap leaves active memory within it. -/
theorem within_M {lim : Limits} {off size : Iv} {a c : UInt256} {aw : Nat} (h : within lim off size = true)
    (ha : off.has a) (hc : size.has c) (haw : aw ≤ lim.words) :
    MachineState.M aw a.toNat c.toNat ≤ lim.words := by
  simp only [within, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  have := ha.2; have := hc.2
  exact M_le haw (by omega)

/-- What `Limits.ok` and a call within the limits give. -/
structure Fits (lim : Limits) (I : ExecutionEnv) : Prop where
  calldata : I.calldata.size ≤ lim.calldata
  codeLo : lim.codeLo ≤ I.code.size
  code : I.code.size ≤ lim.code
  calldataWord : lim.calldata < UInt256.size
  codeWord : lim.code < UInt256.size
  words : lim.words ≤ 2 ^ 27

theorem uncons {as t : List Iv} {a : Iv} {l : List UInt256} (h : List.Forall₂ Iv.has as l) (e : as = a :: t) :
    ∃ x l', l = x :: l' ∧ a.has x ∧ List.Forall₂ Iv.has t l' := by
  subst e
  cases h with
  | cons hx ht => exact ⟨_, _, rfl, hx, ht⟩

theorem sizeWords_has {size : Iv} {c : UInt256} (h : size.has c) : (c.toNat + 31) / 32 ≤ sizeWords size :=
  Nat.div_le_div_right (by have := h.2; omega)

/-- The facts the soundness of an opcode without immediate needs of the step from `s`. -/
structure At (lim : Limits) (I : ExecutionEnv) (a : AState) (s : State) (op : Operation) (nx c G : Nat) : Prop where
  fits : Fits lim I
  rel : Rel lim I a s
  room : s.machineState.stack.length < 1024
  gas : Enough lim (c + G) s
  dec : decode s.executionEnv.code s.machineState.pc = some (op, none)
  one : (s.machineState.pc + ⟨1⟩).toNat = nx

theorem At.cap {lim : Limits} {I : ExecutionEnv} {a : AState} {s : State} {op : Operation} {nx c G n : Nat}
    (h : At lim I a s op nx c G) (hn : n ≤ lim.words) : n < UInt256.size :=
  lt_of_le_of_lt (hn.trans h.fits.words) (by decide)

/-- An instruction that goes on to the next one. -/
theorem At.keep {lim : Limits} {I : ExecutionEnv} {a : AState} {s : State} {op : Operation}
    {nx c G c' aw : Nat} {P : List UInt256 → Prop} {stk : List Iv} {m : ByteArray} {mem : List (Nat × Iv)}
    (h : At lim I a s op nx c G) (hgo : Goes s c' (s.machineState.pc + ⟨1⟩) P m aw) (hc : c' ≤ c)
    (haw : aw ≤ lim.words) (hP : ∀ l, P l → List.Forall₂ Iv.has stk l) (hm : MemRel mem m) :
    Leaves lim I (Out.next ⟨nx, stk, mem⟩).succs G s :=
  hgo.leaves h.rel.env h.room h.gas hc haw ⟨_, List.mem_singleton.mpr rfl, h.one, hP, hm⟩

theorem const32_has : (Iv.const 32).has (.ofNat 32) := Iv.const_has rfl

theorem const1_has : (Iv.const 1).has (.ofNat 1) := Iv.const_has rfl

section ops

variable {lim : Limits} {I : ExecutionEnv} {a : AState} {s : State} {arg : Option Nat} {nx c G : Nat} {o : Out}

theorem push_sound {p : Operation.POp} {da : Option (UInt256 × Nat)} (hr : Rel lim I a s)
    (room : s.machineState.stack.length < 1024) (gas : Enough lim (c + G) s)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (.Push p, da))
    (harg : arg = ((da.map (·.1.toNat)).orElse fun _ => if Operation.Push p == .PUSH0 then some 0 else none))
    (hnx : nx = a.pc + 1 + (da.map (·.2)).getD 0) (hlt : nx < UInt256.size)
    (h : execRest lim (.Push p) arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  have hst := hr.stack
  simp only [execRest] at h
  split at h
  · cases h
    cases da with
    | some xw =>
      obtain ⟨x, wd⟩ := xw
      simp only [Option.map_some, Option.orElse_some, Option.some.injEq] at harg
      subst harg
      obtain ⟨q, hq, hq0⟩ := decode_push hdec
      cases hq
      simp only [Option.map_some, Option.getD_some] at hnx
      refine (push_goes hq0 hdec).leaves hr.env room gas le_rfl hr.words
        ⟨_, List.mem_singleton.mpr rfl, ?_, ?_, hr.mem⟩
      · rw [Nat.succ_eq_add_one, pc_add _ _ (by rw [hr.pc]; omega), hr.pc, hnx]
        simp only [Nat.add_assoc, Nat.add_comm wd 1]
      · rintro _ rfl
        exact .cons (Iv.const_has rfl) hst
    | none =>
      simp only [Option.map_none, Option.orElse_none] at harg
      split_ifs at harg with hq
      simp only [beq_iff_eq] at hq
      rw [hq] at hdec
      cases harg
      simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hnx
      refine (push0_goes hdec).leaves hr.env room gas le_rfl hr.words
        ⟨_, List.mem_singleton.mpr rfl, ?_, ?_, hr.mem⟩
      · rw [pc_one _ (by rw [hr.pc]; omega), hr.pc, hnx]
      · rintro _ rfl
        exact .cons (Iv.const_has rfl) hst
  · cases h

theorem dup_sound {d : Operation.DOp} (hat : At lim I a s (.Dup d) nx c G)
    (h : execRest lim (.Dup d) arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next n hn =>
    split at h
    · next e he =>
      cases h
      obtain ⟨x, hx, hex⟩ := forall₂_get hat.rel.stack he
      refine hat.keep (dup_goes hn hat.dec hx) le_rfl hat.rel.words ?_ hat.rel.mem
      rintro _ rfl
      exact .cons hex hat.rel.stack
    · cases h
  · cases h

theorem swap_sound {x : Operation.ExOp} (hat : At lim I a s (.Exchange x) nx c G)
    (h : execRest lim (.Exchange x) arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next n hn =>
    split at h
    · next e f he hf =>
      cases h
      obtain ⟨u, hu, heu⟩ := forall₂_get hat.rel.stack he
      obtain ⟨v, hv, hfv⟩ := forall₂_get hat.rel.stack hf
      refine hat.keep (swap_goes hn hat.dec hu hv) le_rfl hat.rel.words ?_ hat.rel.mem
      rintro _ rfl
      exact forall₂_set (forall₂_set hat.rel.stack hfv 0) heu n
    · cases h
  · cases h

theorem pop_sound (hat : At lim I a s .POP nx c G)
    (h : execRest lim .POP arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e t hes =>
    cases h
    obtain ⟨x, l, hs, -, ht⟩ := uncons hat.rel.stack hes
    exact hat.keep (pop_goes hat.dec hs) le_rfl hat.rel.words (by rintro _ rfl; exact ht) hat.rel.mem
  · cases h

theorem jumpdest_sound (hat : At lim I a s .JUMPDEST nx c G)
    (h : execRest lim .JUMPDEST arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  cases h
  exact hat.keep (jumpdest_goes hat.dec) le_rfl hat.rel.words (by rintro _ rfl; exact hat.rel.stack) hat.rel.mem

theorem jump_sound (hat : At lim I a s .JUMP nx c G)
    (h : execRest lim .JUMP arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e t hes =>
    split_ifs at h with hc
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    exact (jump_goes hat.dec hs).leaves hat.rel.env hat.room hat.gas le_rfl hat.rel.words
      ⟨_, List.mem_singleton.mpr rfl, Iv.isConst_eq hc hx, (by rintro _ rfl; exact ht), hat.rel.mem⟩
  · cases h

theorem jumpi_sound (hat : At lim I a s .JUMPI nx c G)
    (h : execRest lim .JUMPI arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have hgo := jumpi_goes hat.dec hs
    have hy0 : y = ⟨0⟩ ↔ y.toNat = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => by rw [← Reasoning.Theory.u256_ofNat_toNat (a := y), h]; rfl⟩
    by_cases h0 : y = ⟨0⟩
    · have hb : (y != ⟨0⟩) = false := by simp [h0]
      rw [hb, ite_eq_right (by simp)] at hgo
      have hylo := hy.1
      rw [hy0.mp h0] at hylo
      have hlo : f.lo = 0 := by omega
      split_ifs at h with h1 h2 h3
      · cases h
        exact hgo.leaves hat.rel.env hat.room hat.gas le_rfl hat.rel.words
          ⟨_, List.mem_singleton.mpr rfl, hat.one, (by rintro _ rfl; exact ht), hat.rel.mem⟩
      · cases h
        exact hgo.leaves hat.rel.env hat.room hat.gas le_rfl hat.rel.words
          ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), hat.one, (by rintro _ rfl; exact ht), hat.rel.mem⟩
      · simp [hlo] at h3
    · have hb : (y != ⟨0⟩) = true := by simp [h0]
      rw [hb, ite_eq_left rfl] at hgo
      have hyhi := hy.2
      have hne : y.toNat ≠ 0 := fun h => h0 (hy0.mpr h)
      split_ifs at h with h1 h2 h3
      · simp only [beq_iff_eq] at h1; omega
      all_goals
        cases h
        exact hgo.leaves hat.rel.env hat.room hat.gas le_rfl hat.rel.words
          ⟨_, List.mem_cons_self, Iv.isConst_eq h2 hx, (by rintro _ rfl; exact ht), hat.rel.mem⟩
  · cases h

theorem mload_sound (hat : At lim I a s .MLOAD nx c G)
    (h : execRest lim .MLOAD arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    have hM := within_M hw hx const32_has hat.rel.words
    exact hat.keep (mload_goes hat.dec hs (hat.cap hM)) le_rfl hM
      (by rintro _ rfl; exact .cons (hat.rel.mem.load hx) ht) hat.rel.mem
  · cases h

theorem mstore_sound (hat : At lim I a s .MSTORE nx c G)
    (h : execRest lim .MSTORE arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  have hw32 := hat.fits.words
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have hM := within_M hw hx const32_has hat.rel.words
    refine hat.keep (mstore_goes hat.dec hs (hat.cap hM)) le_rfl hM
      (by rintro _ rfl; exact ht) (hat.rel.mem.store hx hy ?_)
    simp only [within, Iv.const, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hw
    have := hx.2
    omega
  · cases h

theorem mstore8_sound (hat : At lim I a s .MSTORE8 nx c G)
    (h : execRest lim .MSTORE8 arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have h1 : (UInt256.ofNat 1).toNat = 1 := by decide
    have hM := within_M hw hx const1_has hat.rel.words
    rw [h1] at hM
    refine hat.keep (mstore8_goes hat.dec hs (hat.cap hM)) le_rfl hM (by rintro _ rfl; exact ht) ?_
    have hm := fun src sa => hat.rel.mem.forget (src := src) (sa := sa) hx const1_has
    rw [h1] at hm
    exact hm _ _
  · cases h

theorem keccak256_sound (hat : At lim I a s .KECCAK256 nx c G)
    (h : execRest lim .KECCAK256 arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hy hat.rel.words
    have := sizeWords_has hy
    exact hat.keep (keccak_goes hat.dec hs (hat.cap hM)) (by omega) hM
      (by rintro _ ⟨r, rfl⟩; exact .cons (Iv.top_has _) ht) hat.rel.mem
  · cases h

theorem calldatacopy_sound (hat : At lim I a s .CALLDATACOPY nx c G)
    (h : execRest lim .CALLDATACOPY arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f g t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    obtain ⟨z, l, rfl, hz, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hz hat.rel.words
    have := sizeWords_has hz
    exact hat.keep (calldatacopy_goes hat.dec hs (hat.cap hM)) (by omega) hM
      (by rintro _ rfl; exact ht) (hat.rel.mem.forget hx hz)
  · cases h

theorem codecopy_sound (hat : At lim I a s .CODECOPY nx c G)
    (h : execRest lim .CODECOPY arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f g t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    obtain ⟨z, l, rfl, hz, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hz hat.rel.words
    have := sizeWords_has hz
    exact hat.keep (codecopy_goes hat.dec hs (hat.cap hM)) (by omega) hM
      (by rintro _ rfl; exact ht) (hat.rel.mem.forget hx hz)
  · cases h

theorem returndatacopy_sound (hat : At lim I a s .RETURNDATACOPY nx c G)
    (h : execRest lim .RETURNDATACOPY arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f g t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    obtain ⟨z, l, rfl, hz, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hz hat.rel.words
    have := sizeWords_has hz
    exact hat.keep (returndatacopy_goes hat.dec hs (hat.cap hM)) (by omega) hM
      (by rintro _ rfl; exact ht) (hat.rel.mem.forget hx hz)
  · cases h

theorem mcopy_sound (hat : At lim I a s .MCOPY nx c G)
    (h : execRest lim .MCOPY arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f g t hes =>
    split_ifs at h with hw
    cases h
    simp only [Bool.and_eq_true] at hw
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    obtain ⟨z, l, rfl, hz, ht⟩ := uncons ht rfl
    have hM : MachineState.M s.machineState.activeWords.toNat (max x.toNat y.toNat) z.toNat ≤ lim.words := by
      rcases max_choice x.toNat y.toNat with h | h <;> rw [h]
      · exact within_M hw.1 hx hz hat.rel.words
      · exact within_M hw.2 hy hz hat.rel.words
    have := sizeWords_has hz
    exact hat.keep (mcopy_goes hat.dec hs (hat.cap hM)) (by omega) hM
      (by rintro _ rfl; exact ht) (hat.rel.mem.forget hx hz)
  · cases h

theorem sstore_sound (hat : At lim I a s .SSTORE nx c G)
    (h : execRest lim .SSTORE arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    exact hat.keep (sstore_goes hat.dec hs) le_rfl hat.rel.words (by rintro _ rfl; exact ht) hat.rel.mem
  · cases h

theorem tstore_sound (hat : At lim I a s .TSTORE nx c G)
    (h : execRest lim .TSTORE arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    exact hat.keep (tstore_goes hat.dec hs) le_rfl hat.rel.words (by rintro _ rfl; exact ht) hat.rel.mem
  · cases h

theorem codesize_sound (hat : At lim I a s .CODESIZE nx c G)
    (h : execRest lim .CODESIZE arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  cases h
  have h1 := hat.fits.codeLo
  have h2 := hat.fits.code
  have h3 := hat.fits.codeWord
  refine hat.keep (codesize_goes hat.dec) le_rfl hat.rel.words ?_ hat.rel.mem
  rintro _ rfl
  refine .cons ?_ hat.rel.stack
  have : (UInt256.ofNat s.executionEnv.code.size).toNat = I.code.size := by
    rw [hat.rel.env]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

theorem stop_sound (hat : At lim I a s .STOP nx c G)
    (h : execRest lim .STOP arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  cases h
  exact (stop_halts hat.dec _).leaves hat.room hat.gas hat.rel.words

theorem invalid_sound (hat : At lim I a s .INVALID nx c G)
    (h : execRest lim .INVALID arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  cases h
  exact (invalid_halts hat.dec _).leaves hat.room hat.gas hat.rel.words

theorem return_sound (hat : At lim I a s .RETURN nx c G)
    (h : execRest lim .RETURN arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hy hat.rel.words
    exact (return_halts hat.dec hs (hat.cap hM)).leaves hat.room hat.gas hM
  · cases h

theorem revert_sound (hat : At lim I a s .REVERT nx c G)
    (h : execRest lim .REVERT arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  simp only [execRest] at h
  split at h
  · next e f t hes =>
    split_ifs at h with hw
    cases h
    obtain ⟨x, l, hs, hx, ht⟩ := uncons hat.rel.stack hes
    obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
    have hM := within_M hw hx hy hat.rel.words
    exact (revert_halts hat.dec hs (hat.cap hM)).leaves hat.room hat.gas hM
  · cases h

theorem execRest_sound {op : Operation} {da : Option (UInt256 × Nat)}
    (hf : Fits lim I) (hr : Rel lim I a s) (room : s.machineState.stack.length < 1024) (gas : Enough lim (c + G) s)
    (hdec : decode s.executionEnv.code s.machineState.pc = some (op, da))
    (harg : arg = ((da.map (·.1.toNat)).orElse fun _ => if op == .PUSH0 then some 0 else none))
    (hnx : nx = a.pc + 1 + (da.map (·.2)).getD 0) (hlt : nx < UInt256.size)
    (h : execRest lim op arg nx a = .ok (c, o)) : Leaves lim I o.succs G s := by
  have hat : da = none → At lim I a s op nx c G := fun hn => by
    subst hn
    simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hnx
    exact ⟨hf, hr, room, gas, hdec, by rw [pc_one _ (by rw [hr.pc]; omega), hr.pc, hnx]⟩
  have h' := h
  unfold execRest at h
  split at h
  · exact push_sound hr room gas hdec harg hnx hlt h'
  · exact dup_sound (hat (decode_none hdec rfl)) h'
  · exact swap_sound (hat (decode_none hdec rfl)) h'
  · exact pop_sound (hat (decode_none hdec rfl)) h'
  · exact jumpdest_sound (hat (decode_none hdec rfl)) h'
  · exact jump_sound (hat (decode_none hdec rfl)) h'
  · exact jumpi_sound (hat (decode_none hdec rfl)) h'
  · exact mload_sound (hat (decode_none hdec rfl)) h'
  · exact mstore_sound (hat (decode_none hdec rfl)) h'
  · exact mstore8_sound (hat (decode_none hdec rfl)) h'
  · exact keccak256_sound (hat (decode_none hdec rfl)) h'
  · exact calldatacopy_sound (hat (decode_none hdec rfl)) h'
  · exact codecopy_sound (hat (decode_none hdec rfl)) h'
  · exact returndatacopy_sound (hat (decode_none hdec rfl)) h'
  · exact mcopy_sound (hat (decode_none hdec rfl)) h'
  · exact sstore_sound (hat (decode_none hdec rfl)) h'
  · exact tstore_sound (hat (decode_none hdec rfl)) h'
  · exact codesize_sound (hat (decode_none hdec rfl)) h'
  · exact stop_sound (hat (decode_none hdec rfl)) h'
  · exact invalid_sound (hat (decode_none hdec rfl)) h'
  · exact return_sound (hat (decode_none hdec rfl)) h'
  · exact revert_sound (hat (decode_none hdec rfl)) h'
  · cases h

end ops

theorem exec_sound {lim : Limits} {I : ExecutionEnv} (hf : Fits lim I) {a : AState} {s : State} {op : Operation}
    {arg : Option Nat} {da : Option (UInt256 × Nat)} {nx c G : Nat} {o : Out}
    (hdec : decode s.executionEnv.code s.machineState.pc = some (op, da))
    (harg : arg = ((da.map (·.1.toNat)).orElse fun _ => if op == .PUSH0 then some 0 else none))
    (hnx : nx = a.pc + 1 + (da.map (·.2)).getD 0) (hlt : nx < UInt256.size) (hr : Rel lim I a s)
    (hh : a.stack.length < 1024) (h : exec lim op arg nx a = .ok (c, o)) (hg : Enough lim (c + G) s) :
    Leaves lim I o.succs G s := by
  have hst := hr.stack
  have hlen := hst.length_eq
  have hh' : s.machineState.stack.length < 1024 := by omega
  have hws : lim.words < UInt256.size := lt_of_le_of_lt hf.words (by decide)
  have hone : da = none → (s.machineState.pc + ⟨1⟩).toNat = nx := fun hn => by
    subst hn
    simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hnx
    rw [pc_one _ (by rw [hr.pc]; omega), hr.pc, hnx]
  -- An instruction that goes on to the next with a stack of `stk` and the memory unchanged.
  have keep : ∀ {c' : Nat} {P : List UInt256 → Prop} {stk : List Iv} {aw : Nat} {m : ByteArray}
      {mem : List (Nat × Iv)}, da = none → o = .next ⟨nx, stk, mem⟩ → Goes s c' (s.machineState.pc + ⟨1⟩) P m aw →
      c' ≤ c → aw ≤ lim.words → (∀ l, P l → List.Forall₂ Iv.has stk l) → MemRel mem m →
      Leaves lim I o.succs G s := by
    intro c' P stk aw m mem hn ho hgo hc haw hP hm
    subst ho
    exact hgo.leaves hr.env hh' hg hc haw ⟨_, List.mem_singleton.mpr rfl, hone hn, hP, hm⟩
  unfold exec at h
  cases hp : pureInfo op with
  | some nc =>
    obtain ⟨n, k⟩ := nc
    have hd : da = none := decode_none hdec (by
      unfold pureInfo at hp; split at hp <;> first | rfl | cases hp)
    simp only [hp] at h
    split_ifs at h with hn
    cases h
    subst hd
    obtain ⟨r, hev, hgo⟩ := pure_goes hp hdec (by omega)
    have htd := forall₂_take_drop hst n
    exact keep rfl rfl hgo le_rfl hr.words (by
      rintro _ rfl
      rw [hr.env] at hev
      exact .cons (absOp_sound hf.calldata hf.calldataWord htd.1 hev) htd.2) hr.mem
  | none =>
  simp only [hp] at h
  cases hp' : readInfo op with
  | some nc =>
    obtain ⟨n, k⟩ := nc
    have hd : da = none := decode_none hdec (by
      unfold readInfo at hp'; split at hp' <;> first | rfl | cases hp')
    simp only [hp'] at h
    split_ifs at h with hn
    cases h
    subst hd
    exact keep rfl rfl (read_goes hp' hdec (by omega)) le_rfl hr.words (by
      rintro _ ⟨r, rfl⟩
      exact .cons (Iv.top_has _) (forall₂_take_drop hst n).2) hr.mem
  | none =>
  simp only [hp'] at h
  cases hl : logTopics op with
  | some n =>
    have hd : da = none := decode_none hdec (by
      unfold logTopics at hl; split at hl <;> first | rfl | cases hl)
    subst hd
    simp only [hl] at h
    split at h
    · next e f t hes =>
      obtain ⟨x, l, hs, hx, ht⟩ := uncons hst hes
      obtain ⟨y, l, rfl, hy, ht⟩ := uncons ht rfl
      split_ifs at h with hn hw
      cases h
      have hM := within_M hw hx hy hr.words
      have hyh := hy.2
      have htl := ht.length_eq
      exact keep rfl rfl (log_goes hl hdec hs (by omega) (lt_of_le_of_lt hM hws)) (by omega) hM
        (by rintro _ rfl; exact (forall₂_take_drop ht n).2) hr.mem
    · cases h
  | none =>
  simp only [hl] at h
  exact execRest_sound hf hr hh' hg hdec harg hnx hlt h

/-! ## Blocks and nodes -/

/-- The run from `s` with `f` fuel does not stop for want of gas or of stack. -/
def Done (f : Nat) (s : State) : Prop := ∀ e, X f (D_J s.executionEnv.code 0) s = .error e → Own e

/-- Each node of the certificate bounds the gas of the runs with `f` fuel that start at it. -/
def NodesOk (lim : Limits) (I : ExecutionEnv) (cert : PcTree Node) (f : Nat) : Prop :=
  ∀ h n s, cert.find h = some n → Rel lim I n.st s → Enough lim n.gas s → Done f s

theorem Enough.le {lim : Limits} {G G' : Nat} {s : State} (h : Enough lim G s) (hle : G' ≤ G) : Enough lim G' s := by
  unfold Enough at h ⊢; omega

theorem enter_sound {cert : PcTree Node} : ∀ {hs : List Nat} {ts : List AState} {g : Nat},
    enter cert hs ts = .ok g → ∀ t ∈ ts, ∃ h n, cert.find h = some n ∧ t.le n.st = true ∧ n.gas ≤ g
  | _, [], _, _, _, ht => by cases ht
  | [], _ :: _, _, h, _, _ => by cases h
  | h :: hs, u :: ts, g, he, t, ht => by
    simp only [enter] at he
    split at he
    · cases he
    · next n hn =>
      split_ifs at he with hle
      split at he
      · next g' hg' =>
        cases he
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨h, n, hn, hle, le_max_left _ _⟩
        · obtain ⟨h', n', h1, h2, h3⟩ := enter_sound hg' t ht
          exact ⟨h', n', h1, h2, h3.trans (le_max_right _ _)⟩
      · cases he

/-- A run in one of the states `ts` is done if the nodes are. -/
theorem NodesOk.enter {lim : Limits} {I : ExecutionEnv} {cert : PcTree Node} {f g : Nat} {hs : List Nat}
    {ts : List AState} {t : AState} {s : State} (hk : NodesOk lim I cert f) (he : enter cert hs ts = .ok g)
    (ht : t ∈ ts) (hr : Rel lim I t s) (hg : Enough lim g s) : Done f s := by
  obtain ⟨h, n, hn, hle, hgas⟩ := enter_sound he t ht
  exact hk h n s hn (hr.mono hle) (hg.le hgas)

/-- The step from `s` ends the run or goes on to a run that is done. -/
theorem Leaves.done {lim : Limits} {I : ExecutionEnv} {ts : List AState} {G f : Nat} {s : State}
    (h : Leaves lim I ts G s) (hI : s.executionEnv = I)
    (hn : ∀ s' t, t ∈ ts → Rel lim I t s' → Enough lim G s' → Done f s') : Done (f + 1) s := by
  intro e he
  rcases h with ⟨e', hx, ho⟩ | ⟨s', r, hx⟩ | ⟨s', t, hx, ht, hr, hg⟩
  · rw [Xstep_X_X_except f _ _ _ hx] at he
    cases he
    exact ho
  · obtain ⟨k, o⟩ := r
    cases k
    · rw [Xstep_X_X_halt_success f _ _ _ _ hx] at he; cases he
    · rw [Xstep_X_X_halt_revert f _ _ _ _ hx] at he; cases he
  · rw [Xstep_X_X_continue f _ _ _ _ hx rfl] at he
    exact hn s' t ht hr hg e (by rw [hr.env, ← hI]; exact he)

/-- What `check_sound` walks with. -/
structure Setup (lim : Limits) (code tail : ByteArray) (I : ExecutionEnv) : Prop where
  fits : Fits lim I
  size : code.size < UInt256.size
  code : I.code = code ++ tail

/-- The instruction at `s`, once the walk has decided that it is in the block. -/
theorem step_done {lim : Limits} {code tail : ByteArray} {I : ExecutionEnv} {cert : PcTree Node} {f wf nx G : Nat}
    {op : Operation} {arg : Option Nat} {hs : List Nat} {a : AState} {s : State}
    (hset : Setup lim code tail I) (hk : NodesOk lim I cert f)
    (hw : ∀ a' s' G', walk lim code (codeTree code) cert wf false hs a' = .ok G' → Rel lim I a' s' →
      Enough lim G' s' → Done f s')
    (hop : opAt code (codeTree code) a.pc = some (op, arg, nx)) (hh : a.stack.length < 1024)
    (hr : Rel lim I a s) (hg : Enough lim G s)
    (h : (match exec lim op arg nx a with
      | .error e => .error e
      | .ok (c, .halt) => .ok c
      | .ok (c, .next t) => match walk lim code (codeTree code) cert wf false hs t with
        | .ok g => .ok (c + g)
        | .error e => .error e
      | .ok (c, .jump ts) => match enter cert hs ts with
        | .ok g => .ok (c + g)
        | .error e => .error e : Except Reason Nat) = .ok G) : Done (f + 1) s := by
  obtain ⟨da, hdec, harg, hnx, hlt⟩ := opAt_decode hset.size hop (hr.env ▸ hset.code) hr.pc
  have hlt' := lt_of_le_of_lt hlt hset.size
  split at h
  · cases h
  · next hx =>
    cases h
    exact (exec_sound (G := 0) hset.fits hdec harg hnx hlt' hr hh hx hg).done hr.env
      fun _ _ ht => by cases ht
  · next hx =>
    split at h
    · next g hg' =>
      cases h
      exact (exec_sound hset.fits hdec harg hnx hlt' hr hh hx hg).done hr.env fun s' t' ht hr' hg'' => by
        cases List.mem_singleton.mp ht
        exact hw _ _ _ hg' hr' hg''
    · cases h
  · next hx =>
    split at h
    · next g hg' =>
      cases h
      exact (exec_sound hset.fits hdec harg hnx hlt' hr hh hx hg).done hr.env fun s' t' ht hr' hg'' =>
        hk.enter hg' ht hr' hg''
    · cases h

theorem walk_first {lim : Limits} {code tail : ByteArray} {I : ExecutionEnv} {cert : PcTree Node}
    {f wf G : Nat} {hs : List Nat} {a : AState} {s : State} (hset : Setup lim code tail I)
    (hk : NodesOk lim I cert f)
    (hw : ∀ wf hs a' s' G', walk lim code (codeTree code) cert wf false hs a' = .ok G' → Rel lim I a' s' →
      Enough lim G' s' → Done f s')
    (h : walk lim code (codeTree code) cert wf true hs a = .ok G) (hr : Rel lim I a s) (hg : Enough lim G s) :
    Done (f + 1) s := by
  cases wf with
  | zero => cases h
  | succ wf =>
    simp only [walk] at h
    split at h
    · cases h
    · next op arg nx hop =>
      rw [ite_eq_right (by simp)] at h
      split_ifs at h with hh
      exact step_done hset hk (hw wf hs) hop (by omega) hr hg h

theorem walk_rest {lim : Limits} {code tail : ByteArray} {I : ExecutionEnv} {cert : PcTree Node}
    {f wf G : Nat} {hs : List Nat} {a : AState} {s : State} (hset : Setup lim code tail I)
    (hk : NodesOk lim I cert f) (hk' : NodesOk lim I cert (f + 1))
    (hw : ∀ wf hs a' s' G', walk lim code (codeTree code) cert wf false hs a' = .ok G' → Rel lim I a' s' →
      Enough lim G' s' → Done f s')
    (h : walk lim code (codeTree code) cert wf false hs a = .ok G) (hr : Rel lim I a s) (hg : Enough lim G s) :
    Done (f + 1) s := by
  cases wf with
  | zero => cases h
  | succ wf =>
    simp only [walk] at h
    split at h
    · cases h
    · next op arg nx hop =>
      split_ifs at h with hj hh
      · exact hk'.enter h (List.mem_singleton.mpr rfl) hr hg
      · exact step_done hset hk (hw wf hs) hop (by omega) hr hg h

theorem mem_index {nodes : List Node} {h : Nat} {n : Node} (hn : (index nodes).find h = some n) : n ∈ nodes := by
  have := PcTree.mem_of_find rfl hn
  rw [List.mem_mapIdx] at this
  obtain ⟨i, hi, he⟩ := this
  cases he
  exact List.getElem_mem hi

theorem nodes_sound {lim : Limits} {code tail : ByteArray} {I : ExecutionEnv} {nodes : List Node}
    (hset : Setup lim code tail I)
    (hn : ∀ n ∈ nodes, checkNode lim code (codeTree code) (index nodes) n = true) (f : Nat) :
    NodesOk lim I (index nodes) f ∧
      ∀ wf hs a s G, walk lim code (codeTree code) (index nodes) wf false hs a = .ok G → Rel lim I a s →
        Enough lim G s → Done f s := by
  induction f with
  | zero =>
    have h0 : ∀ s, Done 0 s := fun s e he => by
      simp only [X, Except.error.injEq] at he
      subst he
      exact ⟨nofun, nofun⟩
    exact ⟨fun _ _ s _ _ _ => h0 s, fun _ _ _ s _ _ _ _ => h0 s⟩
  | succ f ih =>
    have hk : NodesOk lim I (index nodes) (f + 1) := by
      intro h n s hf hr hg
      have hc := hn n (mem_index hf)
      unfold checkNode at hc
      split at hc
      · next g hw => exact walk_first hset ih.1 ih.2 hw hr (hg.le (Nat.le_of_ble_eq_true hc))
      · cases hc
    exact ⟨hk, fun _ _ _ _ _ h hr hg => walk_rest hset ih.1 hk ih.2 h hr hg⟩

/-! ## The theorem -/

/-- **Enough gas.**  A call of `code`, whatever follows it, with at most `cd` bytes of calldata, at most `cs` bytes of
    code in all and at least `G` gas is not cut short: it runs out neither of gas nor of stack, whatever the accounts,
    the block, the caller and the value.

    `G` is a number, so for the statement to say anything about a real call it must be one that a block can supply, and
    `cd` and `cs` must be sizes that real calls have: read them where the statement is used.  Nothing is said of a call
    with less gas.  Near `2 ^ 256` nothing special happens: gas is only ever subtracted from, and stops at 0. -/
def EndsFrom (code : ByteArray) (cd cs G : Nat) : Prop :=
  ∀ (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv) (tail : ByteArray), I.code = code ++ tail →
    I.calldata.size ≤ cd → I.code.size ≤ cs → G ≤ g.toNat → ¬ Exhausted (Ξ σ σ₀ g A I)

theorem EndsFrom.mono {code : ByteArray} {cd cd' cs cs' G G' : Nat} (h : EndsFrom code cd cs G) (hd : cd' ≤ cd)
    (hs : cs' ≤ cs) (hG : G ≤ G') : EndsFrom code cd' cs' G' :=
  fun σ σ₀ g A I tail hc h1 h2 h3 => h σ σ₀ g A I tail hc (h1.trans hd) (h2.trans hs) (hG.trans h3)

/-- **The gas bound is sound.** -/
theorem check_sound {lim : Limits} {code : ByteArray} {nodes : List Node} {G : Nat}
    (h : check lim code nodes = some G) : EndsFrom code lim.calldata lim.code G := by
  intro σ σ₀ g A I tail hc hcd hcs hg
  simp only [check] at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, List.all_eq_true, Limits.ok, decide_eq_true_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hn⟩ := hok
  split at h
  · next G0 he =>
    cases h
    have hset : Setup lim code tail I := ⟨⟨hcd, by rw [hc, ByteArray.size_append]; omega, hcs, h3, h4, h5⟩, h2, hc⟩
    have hr : Rel lim I ⟨0, [], []⟩ (Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I) :=
      ⟨rfl, rfl, .nil, (by intro p hp; cases hp), Nat.zero_le _⟩
    have hgas : Enough lim G0 (Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I) := by
      unfold Enough
      have : (Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I).machineState.gasAvailable.toNat = g.toNat := rfl
      omega
    have hd := (nodes_sound hset hn (g.toNat + 1)).1.enter he (List.mem_singleton.mpr rfl) hr hgas
    intro hex
    cases hX : X (g.toNat + 1) (D_J I.code 0) (Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I) with
    | error e =>
      have ho := hd e hX
      rw [Reasoning.Theory.Xi_error_of_X hX] at hex
      rcases hex with hex | hex <;> cases hex
      · exact ho.1 rfl
      · exact ho.2 rfl
    | ok r =>
      cases r with
      | success s' o => rw [Reasoning.Theory.Xi_success_of_X hX] at hex; rcases hex with hex | hex <;> cases hex
      | revert g' o => rw [Reasoning.Theory.Xi_revert_of_X hX] at hex; rcases hex with hex | hex <;> cases hex
  · cases h

/-- EVMLean's own fuel never runs out, so `EndsFrom` hides no such case. -/
theorem Xi_fuel (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv) :
    Ξ σ σ₀ g A I ≠ .error .OutOfFuel := by
  intro h
  have hne := X_no_OufOfFuel_of_gas_lt_fuel (f := g.toNat + 1)
    (s := Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I) (D_J I.code 0) (Nat.lt_succ_self _)
  cases hX : X (g.toNat + 1) (D_J I.code 0) (Reasoning.Theory.initState σ σ₀ (.ofUInt256 g) A I) with
  | error e =>
    rw [Reasoning.Theory.Xi_error_of_X hX] at h
    cases h
    exact hne hX
  | ok r =>
    cases r with
    | success s' o => rw [Reasoning.Theory.Xi_success_of_X hX] at h; cases h
    | revert g' o => rw [Reasoning.Theory.Xi_revert_of_X hX] at h; cases h

end Fe.Sonatina.Term
