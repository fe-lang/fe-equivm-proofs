import Fe.Sonatina.Stage3.Steps.EvmLegBswap

/-!
# EVM legalization: `ctz` (`s3/s7b`)

`d.iK = ctz a` is, in the output, `f = xor a (2^K - 1)` (`not a` at 256 bits), `b = sub a 1`,
`l = and b f`, `c = clz l` and `d' = sub 256 c`: the bits below the lowest set bit of `a` are `l`, as
many as its trailing zeros, and `clz` counts the others.  This file is the arithmetic of it, on
numbers: the count `ctzNat` H computes, and that the five operations give it.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The index of the lowest set bit among the first `k`, or `k`: what H's `ctz` computes. -/
def ctzNat (k x : Nat) : Nat := ((List.range k).find? x.testBit).getD k

theorem ctzNat_succ (k x : Nat) : ctzNat (k + 1) x =
    if ctzNat k x < k then ctzNat k x else if x.testBit k then k else k + 1 := by
  unfold ctzNat
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? x.testBit with
  | some t =>
    have : t < k := by simpa using List.mem_of_find?_eq_some h
    simp [h, this]
  | none =>
    cases hb : x.testBit k <;> simp [List.find?, hb]

theorem ctzNat_spec (x : Nat) : ∀ k, ctzNat k x ≤ k ∧ (∀ j < ctzNat k x, x.testBit j = false) ∧
    (ctzNat k x < k → x.testBit (ctzNat k x) = true)
  | 0 => by simp [ctzNat]
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := ctzNat_spec x k
    rw [ctzNat_succ]
    by_cases hlt : ctzNat k x < k
    · rw [if_pos hlt]
      exact ⟨by omega, h2, fun _ => h3 hlt⟩
    · have heq : ctzNat k x = k := by omega
      rw [if_neg hlt]
      rw [heq] at h2
      cases hb : x.testBit k
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨le_refl _, ?_, fun h => absurd h (lt_irrefl _)⟩
        intro j hj
        by_cases hjk : j < k
        · exact h2 j hjk
        · have : j = k := by omega
          subst this; exact hb
      · simp only [ite_true]
        exact ⟨by omega, h2, fun _ => hb⟩

theorem ctzNat_zero (k : Nat) : ctzNat k 0 = k := by
  obtain ⟨h1, -, h3⟩ := ctzNat_spec 0 k
  by_contra hne
  have := h3 (by omega)
  simp at this

/-- `clz` at 256 bits. -/
def clz256 (l : Nat) : Nat := if l = 0 then 256 else 256 - 1 - l.log2

theorem clz256_ones {t : Nat} (ht : t ≤ 256) : clz256 (2 ^ t - 1) = 256 - t := by
  unfold clz256
  by_cases h0 : t = 0
  · subst h0; simp
  · have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    have h2 : 0 < 2 ^ (t - 1) := Nat.two_pow_pos _
    have hne : 2 ^ t - 1 ≠ 0 := by omega
    rw [if_neg hne]
    have hlog : (2 ^ t - 1).log2 = t - 1 := by
      rw [Nat.log2_eq_iff hne, Nat.sub_add_cancel (by omega)]
      omega
    omega

theorem sub_one_eval {x : Nat} (hx : x < 2 ^ 256) :
    BinOp.eval .sub 256 x 1 = if x = 0 then 2 ^ 256 - 1 else x - 1 := by
  simp only [BinOp.eval]
  by_cases h0 : x = 0
  · subst h0
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, if_true]
    exact wrap_neg_one 256
  · rw [if_neg h0]
    have : ((x : Int) - ((1 : Nat) : Int)) = (((x - 1 : Nat)) : Int) := by omega
    rw [this, wrap_natCast, Nat.mod_eq_of_lt (by omega)]

theorem ctz_low_mask {k x : Nat} (hk256 : k ≤ 256) (hx : x < 2 ^ k) :
    BinOp.eval .sub 256 x 1 &&& (x ^^^ (2 ^ k - 1)) = 2 ^ ctzNat k x - 1 := by
  have hx256 : x < 2 ^ 256 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hk256)
  rw [sub_one_eval hx256]
  by_cases h0 : x = 0
  · subst h0
    simp only [if_true, ctzNat_zero, Nat.zero_xor]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact ones256_mod hk256
  · rw [if_neg h0]
    obtain ⟨hle, hlow, hbit⟩ := ctzNat_spec x k
    set t := ctzNat k x with ht
    have htk : t < k := by
      by_contra hc
      have : t = k := by omega
      -- all bits below `k` are clear, and `x < 2 ^ k`, so `x = 0`
      apply h0
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < k
      · rw [Nat.zero_testBit]; exact hlow i (by omega)
      · rw [Nat.zero_testBit]; exact Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hxt := hbit htk
    -- `x = 2 ^ (t + 1) * m + 2 ^ t`
    have hmod : x % 2 ^ (t + 1) = 2 ^ t := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      by_cases h1 : i < t
      · rw [hlow i h1]; simp; omega
      · by_cases h2 : i = t
        · subst h2; simp [hxt]
        · have : ¬ i < t + 1 := by omega
          simp [this]; omega
    set m := x / 2 ^ (t + 1) with hm
    have hxe : x = 2 ^ (t + 1) * m + 2 ^ t := by
      have := Nat.div_add_mod x (2 ^ (t + 1))
      rw [hmod] at this
      exact this.symm
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    have hp2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have hb : x - 1 = 2 ^ (t + 1) * m + (2 ^ t - 1) := by omega
    rw [hb]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ t - 1 < 2 ^ (t + 1)), Nat.testBit_two_pow_sub_one]
    have hxi : x.testBit i = (if i < t + 1 then decide (t = i) else m.testBit (i - (t + 1))) := by
      conv_lhs => rw [hxe]
      rw [Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ t < 2 ^ (t + 1)), Nat.testBit_two_pow]
    by_cases h1 : i < t
    · have e1 : i < t + 1 := by omega
      have e2 : i < k := by omega
      have e3 : t ≠ i := by omega
      rw [hxi, if_pos e1, if_pos e1]
      simp [h1, e2, e3]
    · by_cases h2 : i = t
      · subst h2; simp
      · have h3 : t < i := by omega
        have h4 : ¬ i < t + 1 := by omega
        rw [if_neg h4] at hxi ⊢
        by_cases hik : i < k
        · simp [hxi.symm, hik, h1]
        · have hfalse : x.testBit i = false := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
          rw [hxi] at hfalse
          simp [hfalse, h1, hik, h4]

/-- The five operations of a `ctz` window give the count. -/
theorem ctz_net {k x : Nat} (hk256 : k ≤ 256) (hx : x < 2 ^ k) :
    BinOp.eval .sub 256 256 (clz256 (BinOp.eval .sub 256 x 1 &&& (x ^^^ (2 ^ k - 1)))) =
      ctzNat k x := by
  rw [ctz_low_mask hk256 hx]
  have ht : ctzNat k x ≤ 256 := le_trans (ctzNat_spec x k).1 hk256
  rw [clz256_ones ht]
  simp only [BinOp.eval]
  have : ((256 : Nat) : Int) - ((256 - ctzNat k x : Nat) : Int) = ((ctzNat k x : Nat) : Int) := by omega
  rw [this, wrap_natCast, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 8 ≤ 256 by norm_num); omega)]

theorem winStmt_not (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (a : Operand) :
    WinStmt c I ⟨[(x, τ)], .base (.not a)⟩ := by
  refine ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => ?_, fun e st vs st' h => ?_⟩
  · refine ⟨fun y h => ?_, fun h => ?_⟩ <;>
    · simp only [H.stepInst] at h
      repeat' split at h
      all_goals simp at h
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp_all

/-- `clz` is a value on Osaka. -/
theorem winStmt_clz (c : H.Ctx) (I : ExecutionEnv) (hf : I.header.fork = .Osaka) (x : Nat) (τ : Ty)
    (a : Operand) : WinStmt c I ⟨[(x, τ)], .base (.clz a)⟩ := by
  refine ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => ?_, fun e st vs st' h => ?_⟩
  · refine ⟨fun y h => ?_, fun h => ?_⟩ <;>
    · simp only [H.stepInst, hf, eq_self_iff_true, ite_true] at h
      repeat' split at h
      all_goals simp at h
  · simp only [H.stepInst, hf, eq_self_iff_true, ite_true] at h
    repeat' split at h
    all_goals simp_all

theorem stepInst_bin_of_binVal {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    {a b : Operand} {x y r : H.Val} (hx : evalOp e a = some x) (hy : evalOp e b = some y)
    (hxs : x.isScalar = true) (hys : y.isScalar = true) (hb : H.binVal st op x y = some r) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [r] st := by
  simp [H.stepInst, hx, hy, hxs, hys, hb]

/-- The word of the sum of a scalar word and `-1`, with the pointer's origin kept. -/
theorem binVal_sub_one {st : H.State} {v : H.Val} (hv : v.bits = 256) (hs : v.isScalar = true) :
    ∃ v₂, H.binVal st .sub v (.int 256 1) = some v₂ ∧ v₂.bits = 256 ∧ v₂.isScalar = true ∧
      st.word v₂ = BinOp.eval .sub 256 (st.word v) 1 := by
  cases v with
  | int n x =>
    simp only [H.Val.bits] at hv
    subst hv
    exact ⟨.int 256 (BinOp.eval .sub 256 x 1), by simp [H.binVal, BinOp.generic, H.Val.bits],
      rfl, rfl, by simp [H.State.word, H.Val.word]⟩
  | ptr b o =>
    refine ⟨.ptr b ((o + (2 ^ 256 - 1 % 2 ^ 256)) % 2 ^ 256), ?_, rfl, rfl, ?_⟩
    · simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin]
    · have hlt : (st.addrOf b + o) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)
      simp only [H.State.word, H.Val.word]
      rw [sub_one_eval hlt]
      by_cases h0 : (st.addrOf b + o) % 2 ^ 256 = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; omega
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

/-- `and` of a scalar word with an integer: the word `and`, with the pointer's origin kept if the
    integer is all ones. -/
theorem binVal_and_word {st : H.State} {v : H.Val} {F : Nat} (hv : v.bits = 256)
    (hs : v.isScalar = true) :
    ∃ v₃, H.binVal st .and v (.int 256 F) = some v₃ ∧ v₃.bits = 256 ∧ v₃.isScalar = true ∧
      st.word v₃ = st.word v &&& F := by
  cases v with
  | int n x =>
    simp only [H.Val.bits] at hv
    subst hv
    exact ⟨.int 256 (BinOp.eval .and 256 x F), by simp [H.binVal, BinOp.generic, H.Val.bits],
      rfl, rfl, by simp [H.State.word, H.Val.word, BinOp.eval]⟩
  | ptr b o =>
    by_cases hF : F = 2 ^ 256 - 1
    · refine ⟨.ptr b o, ?_, rfl, rfl, ?_⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin, hF]
      · simp only [H.State.word, H.Val.word]
        rw [hF, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    · have hF' : ¬ F = 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
        simpa using hF
      refine ⟨.int 256 (BinOp.eval .and 256 ((st.addrOf b + o) % 2 ^ 256) F), ?_, rfl, rfl, ?_⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, H.ptrBin, hF', H.State.word, H.Val.word]
      · simp [H.State.word, H.Val.word, BinOp.eval]
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

/-- The window of a `ctz` on Osaka: its five results are bound, the last the count of the word's
    trailing zeros. -/
theorem ctzWin_run {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k i₁ i₂ i₃ i₄ i₅ : Nat}
    {word : Operand} {e e₅ : HEnv} {v : H.Val} (hf : I.header.fork = .Osaka) (hk : k ≤ 256)
    (hv : evalOp e word = some v) (hvb : v.bits = 256) (hvs : v.isScalar = true)
    (hW : st.word v < 2 ^ k) (hnarrow : k ≠ 256 → ∃ x, v = .int 256 x)
    (hs1 : ∀ E vv, evalOp (E.insert i₁ vv) word = evalOp E word) (h12 : i₁ ≠ i₂)
    (hr : WinRun c I (ctzWin k word i₁ i₂ i₃ i₄ i₅) e st e₅) :
    ∃ v₁ v₂ v₃ v₄, e₅ = ((((e.insert i₁ v₁).insert i₂ v₂).insert i₃ v₃).insert i₄ v₄).insert i₅
      (.int 256 (ctzNat k (st.word v))) := by
  have hW256 : st.word v < 2 ^ 256 :=
    lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) hk)
  -- the first result is the complement of the word within `k` bits
  have hfirst : ∀ {v₁ : H.Val} {i : HInst}, ∀ e₀ : HEnv, evalOp e₀ word = some v →
      (i = if k == 256 then .base (.not word) else .base (.bin .xor word (.imm 256 (2 ^ k - 1)))) →
      H.stepInst c I e₀ st i = .ok [v₁] st → v₁ = .int 256 (st.word v ^^^ (2 ^ k - 1)) := by
    intro v₁ i e₀ he₀ hi hs
    by_cases hk256 : k = 256
    · subst hk256
      simp only [beq_self_eq_true, ite_true] at hi
      subst hi
      simp only [H.stepInst, he₀, hvs, ite_true, IRes.ok.injEq, List.cons.injEq, and_true] at hs
      rw [← hs, hvb, xor_mask 256 _ hW256]
    · have hkb : (k == 256) = false := by simpa using hk256
      simp only [hkb, Bool.false_eq_true, ite_false] at hi
      subst hi
      obtain ⟨x, rfl⟩ := hnarrow hk256
      rw [step_bin_words (by rfl) he₀ (evalOp_imm e₀ 256 _)] at hs
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs
      rw [← hs]
      simp [H.State.word, H.Val.word, BinOp.eval]
  unfold ctzWin at hr
  obtain ⟨v₁, v₂, v₃, v₄, v₅, s1, s2, s3, s4, s5, rfl⟩ := WinRun.five_inv hr
  have hv₁ := hfirst e hv rfl s1
  subst hv₁
  have hv1 : evalOp (e.insert i₁ (.int 256 (st.word v ^^^ (2 ^ k - 1)))) word = some v := by
    rw [hs1, hv]
  obtain ⟨v₂', hb2, hb2b, hb2s, hb2w⟩ := binVal_sub_one (st := st) hvb hvs
  rw [stepInst_bin_of_binVal hv1 (evalOp_imm _ 256 _) hvs rfl hb2] at s2
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s2
  subst s2
  have hx2 : evalOp ((e.insert i₁ (.int 256 (st.word v ^^^ (2 ^ k - 1)))).insert i₂ v₂') (.var i₂) =
      some v₂' := evalOp_var_insert rfl
  have hx1 : evalOp ((e.insert i₁ (.int 256 (st.word v ^^^ (2 ^ k - 1)))).insert i₂ v₂') (.var i₁) =
      some (.int 256 (st.word v ^^^ (2 ^ k - 1))) := by
    rw [evalOp_var_insert_ne h12]
    exact evalOp_var_insert rfl
  obtain ⟨v₃', hb3, hb3b, hb3s, hb3w⟩ := binVal_and_word (st := st) (F := st.word v ^^^ (2 ^ k - 1)) hb2b hb2s
  rw [stepInst_bin_of_binVal hx2 hx1 hb2s rfl hb3] at s3
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s3
  subst s3
  have hx3 : evalOp (((e.insert i₁ (.int 256 (st.word v ^^^ (2 ^ k - 1)))).insert i₂ v₂').insert i₃ v₃')
      (.var i₃) = some v₃' := evalOp_var_insert rfl
  simp only [H.stepInst, hx3, hb3s, hf, ite_true, eq_self_iff_true, IRes.ok.injEq, List.cons.injEq,
    and_true, hb3b] at s4
  subst s4
  have hx4 : evalOp ((((e.insert i₁ (.int 256 (st.word v ^^^ (2 ^ k - 1)))).insert i₂ v₂').insert i₃ v₃').insert i₄
      (.int 256 (if st.word v₃' = 0 then 256 else 256 - 1 - (st.word v₃').log2)))
      (.var i₄) = some (.int 256 (if st.word v₃' = 0 then 256 else 256 - 1 - (st.word v₃').log2)) :=
    evalOp_var_insert rfl
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hx4] at s5
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s5
  subst s5
  have key : BinOp.eval .sub 256 256 (if st.word v₃' = 0 then 256 else 256 - 1 - (st.word v₃').log2) =
      ctzNat k (st.word v) := by
    have : (if st.word v₃' = 0 then 256 else 256 - 1 - (st.word v₃').log2) = clz256 (st.word v₃') := rfl
    rw [this, hb3w, hb2w]
    exact ctz_net hk hW
  rw [key]
  exact ⟨_, _, _, _, rfl⟩

theorem newBound_ctz {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} {a : Operand}
    (hsd : s.dsts = [(d, .int k)]) (hsi : s.inst = .base (.ctz a)) : newBound D s = none := by
  unfold newBound
  rw [hsd, hsi]
  split <;> simp_all

theorem stepInst_not_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand}
    {vs : List H.Val} {st' : H.State} (h : H.stepInst c I e st (.base (.not a)) = .ok vs st') :
    ∃ v, evalOp e a = some v ∧ v.isScalar = true := by
  simp only [H.stepInst] at h
  cases hv : evalOp e a with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h
    by_cases hs : v.isScalar = true
    · exact ⟨v, rfl, hs⟩
    · simp [hs] at h

theorem stepInst_xor_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a b : Operand}
    {vs : List H.Val} {st' : H.State} (h : H.stepInst c I e st (.base (.bin .xor a b)) = .ok vs st') :
    ∃ v, evalOp e a = some v ∧ v.isScalar = true := by
  simp only [H.stepInst] at h
  cases hv : evalOp e a with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h
    by_cases hs : v.isScalar = true
    · exact ⟨v, rfl, hs⟩
    · simp [hs] at h

/-- The first statement of a `ctz` window reads the operand, a scalar. -/
theorem ctz_first_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {k m : Nat}
    {word : Operand} {vs : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st (if k == 256 then .base (.not word) else .base (.bin .xor word (.imm 256 m))) =
      .ok vs st') : ∃ v, evalOp e word = some v ∧ v.isScalar = true := by
  by_cases hk : (k == 256) = true
  · rw [if_pos hk] at h; exact stepInst_not_ok h
  · rw [if_neg hk] at h; exact stepInst_xor_ok h

theorem stepInst_clz_nonOsaka {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand}
    (hf : I.header.fork ≠ .Osaka) :
    (∀ vs st', H.stepInst c I e st (.base (.clz a)) ≠ .ok vs st') ∧
    (∀ x, H.stepInst c I e st (.base (.clz a)) = .exit x → x = .trap) ∧
    H.stepInst c I e st (.base (.clz a)) ≠ .ub := by
  refine ⟨fun vs st' h => ?_, fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst, hf, ite_false] at h
    repeat' split at h
    all_goals simp_all

/-- What `ctz` and its window read, from the input's operand: the output's word, a scalar of 256
    bits below `2 ^ k`, an integer if narrow; and the input's result. -/
theorem ctz_operand {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' e : HEnv} {st : H.State} {a : Operand} {k : Nat}
    {va : H.Val} (hE : EnvT structs D ρ e' e) (ha : opBits D a = some k)
    (hk : narrow k = true ∨ k = 256) (hf : I.header.fork = .Osaka) (hxa : evalOp e a = some va) :
    ∃ v, evalOp e' (wop ρ a) = some v ∧ v.bits = 256 ∧ v.isScalar = true ∧ st.word v < 2 ^ k ∧
      (k ≠ 256 → ∃ x, v = .int 256 x) ∧
      H.stepInst c I e st (.base (.ctz a)) = .ok [.int k (ctzNat k (st.word v))] st := by
  by_cases hk256 : k = 256
  · subst hk256
    have hva : valOp D a = true := (opBits_value ha).choose_spec.2.2.2
    have hw : evalOp e' (wop ρ a) = some va := by
      rw [evalOp_wide hE hva, hxa]
      rcases operand_256 hE ha hxa with ⟨b, rfl, _⟩ | ⟨blk, o, rfl⟩ <;> simp [norm, wbits, narrow]
    rcases operand_256 hE ha hxa with ⟨b, rfl, hb⟩ | ⟨blk, o, rfl⟩
    · refine ⟨.int 256 b, hw, rfl, rfl, by simpa [H.State.word, H.Val.word] using hb, fun h => absurd rfl h, ?_⟩
      simp [H.stepInst, hf, hxa, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, ctzNat]
    · refine ⟨.ptr blk o, hw, rfl, rfl, ?_, fun h => absurd rfl h, ?_⟩
      · simp only [H.State.word, H.Val.word]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · simp [H.stepInst, hf, hxa, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, ctzNat]
  · have hkn : narrow k = true := hk.resolve_right hk256
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hkn hxa
    refine ⟨.int 256 x, hwa, rfl, rfl, by simpa [H.State.word, H.Val.word] using hx,
      fun _ => ⟨x, rfl⟩, ?_⟩
    simp [H.stepInst, hf, hxa, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, ctzNat]

theorem ctzWin_winStmt {c : H.Ctx} {I : ExecutionEnv} (hf : I.header.fork = .Osaka) (k : Nat)
    (word : Operand) (i₁ i₂ i₃ i₄ i₅ : Nat) : ∀ w ∈ ctzWin k word i₁ i₂ i₃ i₄ i₅, WinStmt c I w := by
  intro w hw
  simp only [ctzWin, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · by_cases hk : (k == 256) = true
    · simp only [hk, ite_true]; exact winStmt_not c I _ _ _
    · simp only [hk, ite_false]; exact winStmt_bin c I _ _ _ _ _
  · exact winStmt_bin c I _ _ _ _ _
  · exact winStmt_bin c I _ _ _ _ _
  · exact winStmt_clz c I hf _ _ _
  · exact winStmt_bin c I _ _ _ _ _

/-- `d.iK = ctz a`: on Osaka the five results are pure and the last is the count; before it the `clz`
    of the window exits with the trap that `ctz` exits with (`stepInst_ctz_nonOsaka`). -/
theorem ctzW_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k i₁ i₂ i₃ i₄ i₅ : Nat} {a : Operand} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .base (.ctz a)) (ha : opBits D a = some k) (hk : narrow k = true ∨ k = 256)
    (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = i₅)
    (hnd : [i₁, i₂, i₃, i₄, i₅].Nodup) (ht : ∀ t ∈ [i₁, i₂, i₃, i₄], ∀ x ∈ D.map (·.1), ρ x ≠ t)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (ctzWin k (wop ρ a) i₁ i₂ i₃ i₄ i₅ ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  have hk256 : k ≤ 256 := by rcases hk with hk | rfl <;> [exact (narrow_lt hk).le; exact le_refl _]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ := hnd
  have hti : ∀ t, t ∈ [i₁, i₂, i₃, i₄] → ∀ x ∈ D.map (·.1), ρ x ≠ t := ht
  have ht1 := hti i₁ (by simp)
  have ht2 := hti i₂ (by simp)
  have ht3 := hti i₃ (by simp)
  have ht4 := hti i₄ (by simp)
  by_cases hf : I.header.fork = .Osaka
  · refine winN_sim1 hsd (newBound_ctz hsd hsi) (ctzWin_winStmt hf k _ _ _ _ _ _) hB ?_ h
    intro e'₂ hrun
    -- the operand
    obtain ⟨wv, hwv⟩ : ∃ wv, evalOp e' (wop ρ a) = some wv := by
      unfold ctzWin at hrun
      cases hrun with
      | cons x τ i v hs hf' hr =>
        obtain ⟨v', hv', -⟩ := ctz_first_ok hs
        exact ⟨v', hv'⟩
    cases hxa : evalOp e a with
    | none => rw [evalOp_wide hE hva, hxa] at hwv; simp at hwv
    | some va =>
      obtain ⟨v, hv, hvb, hvs, hW, hnarrow, hin⟩ := ctz_operand (c := c) (I := I) (st := st) hE ha hk hf hxa
      obtain ⟨v₁, v₂, v₃, v₄, he₂⟩ := ctzWin_run hf hk256 hv hvb hvs hW hnarrow
        (fun E vv => evalOp_wop_insert_tmp hva ht1) n12 hrun
      have hlt : ctzNat k (st.word v) < 2 ^ k :=
        lt_of_le_of_lt (ctzNat_spec _ k).1 (Nat.lt_two_pow_self)
      have hfit : (H.Val.int k (ctzNat k (st.word v))).fitsIn c.structs (.int k) = true := by
        simp [H.Val.fitsIn, hlt]
      refine ⟨.int k (ctzNat k (st.word v)), by rw [hsi]; exact hin, hfit, e'₂, rfl, ?_⟩
      rw [he₂]
      have hnorm : wbits k = 256 := by
        rcases hk with hk | rfl
        · exact narrow_wbits hk
        · simp [wbits, narrow]
      refine ((((hE.insert_tmp ht1 v₁).insert_tmp ht2 v₂).insert_tmp ht3 v₃).insert_tmp ht4 v₄).insert_eq
        hinj hdl hfit hρ hdk ?_
      simp [norm, hnorm]
  · -- before Osaka the `clz` of the window exits with the trap that `ctz` exits with
    have hws3 : ∀ w ∈ [(⟨[(i₁, .int 256)], if k == 256 then .base (.not (wop ρ a))
        else .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ k - 1)))⟩ : HStmt),
        ⟨[(i₂, .int 256)], .base (.bin .sub (wop ρ a) (.imm 256 1))⟩,
        ⟨[(i₃, .int 256)], .base (.bin .and (.var i₂) (.var i₁))⟩], WinStmt c' I w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · by_cases hk' : (k == 256) = true
        · simp only [hk', ite_true]; exact winStmt_not c' I _ _ _
        · simp only [hk', ite_false]; exact winStmt_bin c' I _ _ _ _ _
      · exact winStmt_bin c' I _ _ _ _ _
      · exact winStmt_bin c' I _ _ _ _ _
    have h' : ExecBodyO (HLang c' I) C' e'
        ([(⟨[(i₁, .int 256)], if k == 256 then .base (.not (wop ρ a))
          else .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ k - 1)))⟩ : HStmt),
          ⟨[(i₂, .int 256)], .base (.bin .sub (wop ρ a) (.imm 256 1))⟩,
          ⟨[(i₃, .int 256)], .base (.bin .and (.var i₂) (.var i₁))⟩] ++
          (⟨[(i₄, .int 256)], .base (.clz (.var i₃))⟩ ::
            ⟨[(i₅, .int 256)], .base (.bin .sub (.imm 256 256) (.var i₄))⟩ :: rest')) st b' := by
      simpa [ctzWin] using h
    obtain ⟨e'₃, hrun3, hrest⟩ := exec_win _ _ e' st b' hws3 h'
    obtain ⟨v₁, v₂, v₃, s1, -, s2, -, s3, -, rfl⟩ := WinRun.three_inv hrun3
    obtain ⟨wv, hwv, hwvs⟩ := ctz_first_ok s1
    cases hxa : evalOp e a with
    | none => rw [evalOp_wide hE hva, hxa] at hwv; simp at hwv
    | some va =>
      have hvas : va.isScalar = true := by
        rw [evalOp_wide hE hva, hxa] at hwv
        simp only [Option.map_some, Option.some.injEq] at hwv
        rw [← hwv, norm_isScalar] at hwvs
        exact hwvs
      have hin : H.stepInst c I e st (.base (.ctz a)) = .exit .trap := by
        rw [H.stepInst_ctz_nonOsaka hf]
        simp [H.stepInst, hxa, hvas, hf]
      rcases ExecBodyO.cons_inv hrest with ⟨vs, st₁, e'₁, hst, -, -⟩ | ⟨y, hst, rfl⟩ |
          ⟨g', as', vs', rs', st', e'', hs', _⟩ | ⟨g', as', vs', y, hs', _⟩
      · exfalso
        have hst' : HStep c' I _ st ⟨[(i₄, .int 256)], .base (.clz (.var i₃))⟩ (.ok vs st₁) := hst
        cases hst' with
        | ok hh => exact (stepInst_clz_nonOsaka hf).1 _ _ hh
        | alloca hs => simp at hs
        | objAlloc hs => simp at hs
        | objStoreEnum hs => simp at hs
        | malloc hs => simp at hs
      · refine .inr (.inl ⟨y, rfl, fun rest => ?_⟩)
        have hst' : HStep c' I _ st ⟨[(i₄, .int 256)], .base (.clz (.var i₃))⟩ (.halt y) := hst
        cases hst' with
        | exit hh =>
          have := (stepInst_clz_nonOsaka hf).2.1 _ hh
          subst this
          exact .halt (HStep.exit (by rw [hsi]; exact hin))
        | ub hh => exact absurd hh (stepInst_clz_nonOsaka hf).2.2
        | exhausted hs => simp at hs
      · exact absurd (hSyn_call.mp hs') (by simp)
      · exact absurd (hSyn_call.mp hs') (by simp)

end Fe.Sonatina.Stage3.Place.EvmLeg
