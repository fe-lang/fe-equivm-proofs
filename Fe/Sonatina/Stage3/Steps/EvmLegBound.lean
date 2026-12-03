import Fe.Sonatina.Stage3.Steps.EvmLegWin

/-!
# EVM legalization, core tier: the bounds of a block (`s3/s7a`)

What `newBound` records is true: a `shr` by a constant, an `and` with a low mask, a `bitcast` or `zext`
of an `i1` gives an integer below a power of two.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem word_lt (st : H.State) {v : H.Val} (h : (∃ b, v = .int 256 b ∧ b < 2 ^ 256) ∨ ∃ blk o, v = .ptr blk o) :
    st.word v < 2 ^ 256 := by
  rcases h with ⟨b, rfl, hb⟩ | ⟨blk, o, rfl⟩
  · simpa [H.State.word, H.Val.word] using hb
  · simp [H.State.word, H.Val.word]; exact Nat.mod_lt _ (Nat.two_pow_pos 256)

/-- `binVal` of a constant and a 256-bit value is an integer of the operation on their words. -/
theorem binVal_const {st : H.State} {op : BinOp} {c₀ : Nat} {y : H.Val} (hop : op = .shr ∨ op = .and)
    (hy : (∃ b, y = .int 256 b) ∨ ∃ blk o, y = .ptr blk o) (hc : c₀ ≠ 2 ^ 256 - 1 ∨ op = .shr) :
    H.binVal st op (.int 256 c₀) y = some (.int 256 (op.eval 256 c₀ (st.word y))) := by
  rcases hy with ⟨b, rfl⟩ | ⟨blk, o, rfl⟩
  · rcases hop with rfl | rfl <;> simp [H.binVal, BinOp.generic, H.Val.bits, H.State.word, H.Val.word]
  · rcases hop with rfl | rfl
    · simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin]
    · rcases hc with hc | hc
      · have hc2 : ¬ c₀ = 115792089237316195423570985008687907853269984665640564039457584007913129639935 :=
          fun h => hc (by simpa using h)
        simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin, hc2]
      · cases hc

theorem isScalar_int (n c : Nat) : (H.Val.int n c).isScalar = true := rfl

theorem binVal_const_r {st : H.State} {c₀ : Nat} {y : H.Val}
    (hy : (∃ b, y = .int 256 b) ∨ ∃ blk o, y = .ptr blk o) (hc : c₀ ≠ 2 ^ 256 - 1) :
    H.binVal st .and y (.int 256 c₀) = some (.int 256 (BinOp.and.eval 256 (st.word y) c₀)) := by
  rcases hy with ⟨b, rfl⟩ | ⟨blk, o, rfl⟩
  · simp [H.binVal, BinOp.generic, H.Val.bits, H.State.word, H.Val.word]
  · have hc2 : ¬ c₀ = 115792089237316195423570985008687907853269984665640564039457584007913129639935 :=
      fun h => hc (by simpa using h)
    simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin, hc2]

theorem shr_lt {W c₀ : Nat} (hW : W < 2 ^ 256) (hc : c₀ ≤ 256) :
    BinOp.shr.eval 256 c₀ W < 2 ^ (256 - c₀) := by
  simp only [BinOp.eval]
  by_cases h : c₀ ≥ 256
  · simp [h]
  · have h2 : c₀ < 256 := by omega
    simp only [h, ite_false]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c₀), ← Nat.pow_add]
    have : 256 - c₀ + c₀ = 256 := by omega
    rw [this]; exact hW

theorem maskBits_spec {c k : Nat} (h : maskBits c = some k) : c = 2 ^ k - 1 := by
  unfold maskBits at h
  have := List.find?_some h
  simpa using this

theorem and_lt_left {u m k : Nat} (hm : m = 2 ^ k - 1) : u &&& m < 2 ^ k := by
  have h1 : u &&& m ≤ m := Nat.and_le_right
  have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

theorem and_lt_right {u m k : Nat} (hm : m = 2 ^ k - 1) : m &&& u < 2 ^ k := by
  have h1 : m &&& u ≤ m := Nat.and_le_left
  have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- A 256-bit operand's value is an integer or a pointer. -/
theorem operand_256 {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {y : Operand} {v : H.Val}
    (hy : opBits D y = some 256) (hx : evalOp e y = some v) :
    (∃ b, v = .int 256 b ∧ b < 2 ^ 256) ∨ ∃ blk o, v = .ptr blk o := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hy
  exact fits_256 hval hbits (operand_fits hE hvo ht hx)

theorem shr_arm {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' e : HEnv}
    {st st' : H.State} {vs : List H.Val} {n c₀ : Nat} {y : Operand} (hE : EnvT c.structs D ρ e' e)
    (hc : c₀ ≤ 256) (hy : opBits D y = some 256)
    (h : H.stepInst c I e st (.base (.bin .shr (.imm n c₀) y)) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ (256 - c₀) := by
  cases hyv : evalOp e y with
  | none => simp [H.stepInst, evalOp_imm, hyv, H.Val.isScalar] at h
  | some y' =>
    have hy256 := operand_256 hE hy hyv
    rcases hy256 with ⟨b, rfl, hb⟩ | ⟨blk, o, rfl⟩
    · by_cases hn : n = 256
      · subst hn
        simp [H.stepInst, evalOp_imm, hyv, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨_, rfl, shr_lt hb hc⟩
      · simp [H.stepInst, evalOp_imm, hyv, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar, hn] at h
    · by_cases hn : n = 256
      · subst hn
        simp [H.stepInst, evalOp_imm, hyv, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar,
          H.ptrBin] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨_, rfl, shr_lt (word_lt st (.inr ⟨blk, o, rfl⟩)) hc⟩
      · simp [H.stepInst, evalOp_imm, hyv, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar, hn] at h

theorem opBits_imm {D : List (Nat × Ty)} {n c k : Nat} (h : opBits D (.imm n c) = some k) : k = n := by
  unfold opBits at h
  by_cases hv : valOp D (.imm n c) = true
  · simp [hv, opTy, Ty.bits] at h; omega
  · simp [hv] at h

theorem and_left_mask {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} {st st' : H.State} {vs : List H.Val} {c₁ k : Nat} {y : Operand}
    (hE : EnvT c.structs D ρ e' e) (hc : c₁ = 2 ^ k - 1) (hk : k < 256) (hy : opBits D y = some 256)
    (h : H.stepInst c I e st (.base (.bin .and (.imm 256 c₁) y)) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ k := by
  have hne : c₁ ≠ 2 ^ 256 - 1 := by
    intro h2
    have : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
    have h3 := Nat.two_pow_pos k
    omega
  cases hyv : evalOp e y with
  | none => simp [H.stepInst, evalOp_imm, hyv, H.Val.isScalar] at h
  | some y' =>
    have hy256 := operand_256 hE hy hyv
    have hy' : (∃ b, y' = .int 256 b) ∨ ∃ blk o, y' = .ptr blk o := by
      rcases hy256 with ⟨b, h1, _⟩ | h2
      · exact .inl ⟨b, h1⟩
      · exact .inr h2
    have hsc : y'.isScalar = true := by
      rcases hy' with ⟨b, hb⟩ | ⟨blk, o, hb⟩ <;> simp [hb, H.Val.isScalar]
    have hb := binVal_const (st := st) (op := .and) (c₀ := c₁) (y := y') (Or.inr rfl) hy' (Or.inl hne)
    simp [H.stepInst, evalOp_imm, hyv, hsc, isScalar_int, hb] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl, by simpa [BinOp.eval] using and_lt_right hc⟩

theorem and_right_mask {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} {st st' : H.State} {vs : List H.Val} {c₁ k : Nat} {y : Operand}
    (hE : EnvT c.structs D ρ e' e) (hc : c₁ = 2 ^ k - 1) (hk : k < 256) (hy : opBits D y = some 256)
    (h : H.stepInst c I e st (.base (.bin .and y (.imm 256 c₁))) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ k := by
  have hne : c₁ ≠ 2 ^ 256 - 1 := by
    intro h2
    have : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
    have h3 := Nat.two_pow_pos k
    omega
  cases hyv : evalOp e y with
  | none => simp [H.stepInst, evalOp_imm, hyv, H.Val.isScalar] at h
  | some y' =>
    have hy256 := operand_256 hE hy hyv
    have hy' : (∃ b, y' = .int 256 b) ∨ ∃ blk o, y' = .ptr blk o := by
      rcases hy256 with ⟨b, h1, _⟩ | h2
      · exact .inl ⟨b, h1⟩
      · exact .inr h2
    have hsc : y'.isScalar = true := by
      rcases hy' with ⟨b, hb⟩ | ⟨blk, o, hb⟩ <;> simp [hb, H.Val.isScalar]
    have hb := binVal_const_r (st := st) hy' hne
    simp [H.stepInst, evalOp_imm, hyv, hsc, isScalar_int, hb] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl, by simpa [BinOp.eval] using and_lt_left hc⟩

theorem and_arm {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} {st st' : H.State} {vs : List H.Val} {a b : Operand} {k : Nat}
    (hE : EnvT c.structs D ρ e' e)
    (hm : (maskOf a <|> maskOf b) = some k) (hk : k < 256)
    (ha : opBits D a = some 256) (hb : opBits D b = some 256)
    (h : H.stepInst c I e st (.base (.bin .and a b)) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ k := by
  cases a with
  | var x₁ =>
    cases b with
    | var _ => simp [maskOf] at hm
    | imm n₂ c₂ =>
      simp [maskOf] at hm
      have hn : n₂ = 256 := (opBits_imm hb).symm
      subst hn
      exact and_right_mask hE (maskBits_spec hm) hk ha h
  | imm n₁ c₁ =>
    have hn : n₁ = 256 := (opBits_imm ha).symm
    subst hn
    cases hmc : maskBits c₁ with
    | some k' =>
      simp [maskOf, hmc] at hm
      subst hm
      exact and_left_mask hE (maskBits_spec hmc) hk hb h
    | none =>
      cases b with
      | var _ => simp [maskOf, hmc] at hm
      | imm n₂ c₂ =>
        simp [maskOf, hmc] at hm
        have hn : n₂ = 256 := (opBits_imm hb).symm
        subst hn
        exact and_right_mask hE (maskBits_spec hm) hk ha h

theorem cast_i1_arm {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} {st st' : H.State} {vs : List H.Val} {x : Operand} {op : CastOp}
    (hE : EnvT c.structs D ρ e' e) (hop : op = .bitcast ∨ op = .zext) (hx : opBits D x = some 1)
    (h : H.stepInst c I e st (.base (.cast op x (.int 256))) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ 1 := by
  cases hxv : evalOp e x with
  | none => simp [H.stepInst, hxv] at h
  | some v =>
    obtain ⟨y, rfl, hy⟩ := operand_narrow hE hx (by decide) hxv
    have hy' : y < 2 ^ 256 := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by decide))
    have hy'' : y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      simpa using hy'
    rcases hop with rfl | rfl <;>
    · simp [H.stepInst, hxv, isScalar_int, H.castVal, Ty.value, Ty.bits, widths, CastOp.eval,
        H.Val.bits, H.State.word, H.Val.word, wrap_natCast, Nat.mod_eq_of_lt hy''] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, rfl, hy⟩

/-- `zext` of a narrow operand to 256 bits: an integer below `2 ^ k`. -/
theorem zext_arm {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e : HEnv} {st st' : H.State} {vs : List H.Val} {x : Operand} {k : Nat}
    (hE : EnvT c.structs D ρ e' e) (hx : opBits D x = some k) (hk : k = 1 ∨ narrow k = true)
    (h : H.stepInst c I e st (.base (.cast .zext x (.int 256))) = .ok vs st') :
    ∃ w, vs = [.int 256 w] ∧ w < 2 ^ k := by
  have hk256 : k < 256 := by
    rcases hk with rfl | hn
    · decide
    · simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn; omega
  cases hxv : evalOp e x with
  | none => simp [H.stepInst, hxv] at h
  | some v =>
    obtain ⟨y, rfl, hy⟩ := operand_narrow hE hx hk256 hxv
    have hy' : y < 2 ^ 256 := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hk256.le)
    have hy'' : y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      simpa using hy'
    simp [H.stepInst, hxv, isScalar_int, H.castVal, Ty.value, Ty.bits, widths, CastOp.eval,
      H.Val.bits, H.State.word, H.Val.word, wrap_natCast, Nat.mod_eq_of_lt hy''] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl, hy⟩

theorem newBound_spec {D : List (Nat × Ty)} {s : HStmt} {p : Nat × Nat} (h : newBound D s = some p) :
    (∃ v n c₀ y, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.bin .shr (.imm n c₀) y) ∧ c₀ ≤ 256 ∧
        opBits D y = some 256 ∧ p = (v, 256 - c₀)) ∨
    (∃ v a b k, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.bin .and a b) ∧
        (maskOf a <|> maskOf b) = some k ∧ k < 256 ∧
        opBits D a = some 256 ∧ opBits D b = some 256 ∧ p = (v, k)) ∨
    (∃ v x, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.cast .bitcast x (.int 256)) ∧
        opBits D x = some 1 ∧ p = (v, 1)) ∨
    (∃ v x k, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.cast .zext x (.int 256)) ∧
        opBits D x = some k ∧ (k = 1 ∨ narrow k = true) ∧ p = (v, k)) := by
  unfold newBound at h
  split at h
  · next v n c₀ y h1 h2 =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain rfl := Option.some.inj h
      exact .inl ⟨v, n, c₀, y, h1, h2, hc.1, hc.2, rfl⟩
    · simp at h
  · next v a b h1 h2 =>
    split at h
    · next k hk =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain rfl := Option.some.inj h
        exact .inr (.inl ⟨v, a, b, k, h1, h2, hk, hc.1.1, hc.1.2, hc.2, rfl⟩)
      · simp at h
    · simp at h
  · next v x h1 h2 =>
    split at h
    · next hc =>
      simp only [beq_iff_eq] at hc
      obtain rfl := Option.some.inj h
      exact .inr (.inr (.inl ⟨v, x, h1, h2, hc, rfl⟩))
    · simp at h
  · next v x h1 h2 =>
    split at h
    · next k hk =>
      split at h
      · next hc =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        obtain rfl := Option.some.inj h
        exact .inr (.inr (.inr ⟨v, x, k, h1, h2, hk, hc, rfl⟩))
      · simp at h
    · simp at h
  · simp at h

/-- The bounds of an in-place statement's block after it: `newBound`'s is true of its result. -/
theorem bounds_inplace {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e' e e₁ : HEnv} {st st' : H.State} {vs : List H.Val} {s : HStmt} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd)
    (hdst : ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ ρ d.1 = d.1 ∧ d.1 ∈ D.map (·.1))
    (hst : HStep c I e st s (.ok vs st')) (hbind : H.bindVals c.structs e s.dsts vs = some e₁) :
    BoundsOk D e₁ (updBounds D bnd s) := by
  intro p hp
  unfold updBounds at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · -- the new bound
    have hnb : newBound D s = some p := by
      cases hn : newBound D s with
      | none => simp [hn] at hp
      | some q => simp [hn] at hp; rw [hp]
    have hok : H.stepInst c I e st s.inst = .ok vs st' := by
      cases hst with
      | ok h => exact h
      | alloca hs _ _ _ =>
        exfalso
        rcases newBound_spec hnb with ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ |
          ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ <;> rw [hs] at h2 <;> cases h2
      | objAlloc hs _ _ _ =>
        exfalso
        rcases newBound_spec hnb with ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ |
          ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ <;> rw [hs] at h2 <;> cases h2
      | objStoreEnum hs _ _ _ _ _ _ _ =>
        exfalso
        rcases newBound_spec hnb with ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ |
          ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ <;> rw [hs] at h2 <;> cases h2
      | malloc hs _ _ _ _ _ =>
        exfalso
        rcases newBound_spec hnb with ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ |
          ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ <;> rw [hs] at h2 <;> cases h2
    have hfin : ∀ v w, s.dsts = [(v, .int 256)] → vs = [.int 256 w] → e₁[v]? = some (.int 256 w) := by
      intro v w hd hv
      rw [AdceH.bindVals_iff] at hbind
      obtain ⟨-, -, rfl⟩ := hbind
      rw [hd, hv]
      simp [List.zip, List.foldl, Cfg.insert_get]
    rcases newBound_spec hnb with ⟨v, n, c₀, y, hd, hi, hc, hy, rfl⟩ |
        ⟨v, a, b, k, hd, hi, hm, hk, ha, hb', rfl⟩ | ⟨v, x, hd, hi, hx, rfl⟩ |
        ⟨v, x, k, hd, hi, hx, hkn, rfl⟩
    · rw [hi] at hok
      obtain ⟨w, hvs, hw⟩ := shr_arm hE hc hy hok
      exact ⟨(hdst (v, .int 256) (by simp [hd])).2.2, w, hfin v w hd hvs, hw⟩
    · rw [hi] at hok
      obtain ⟨w, hvs, hw⟩ := and_arm hE hm hk ha hb' hok
      exact ⟨(hdst (v, .int 256) (by simp [hd])).2.2, w, hfin v w hd hvs, hw⟩
    · rw [hi] at hok
      obtain ⟨w, hvs, hw⟩ := cast_i1_arm hE (Or.inl rfl) hx hok
      exact ⟨(hdst (v, .int 256) (by simp [hd])).2.2, w, hfin v w hd hvs, hw⟩
    · rw [hi] at hok
      obtain ⟨w, hvs, hw⟩ := zext_arm hE hx hkn hok
      exact ⟨(hdst (v, .int 256) (by simp [hd])).2.2, w, hfin v w hd hvs, hw⟩
  · exact hB.bind hbind p hp

end Fe.Sonatina.Stage3.Place.EvmLeg
