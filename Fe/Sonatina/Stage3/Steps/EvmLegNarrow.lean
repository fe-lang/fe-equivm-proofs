import Fe.Sonatina.Stage3.Steps.EvmLegAggSim
import Fe.Sonatina.Stage3.Steps.EvmLegRules

/-!
# EVM legalization, tier C: narrow arithmetic (`s3/s7a`)

A narrow value is its integer, below `2 ^ N`, in a 256-bit word after the pass.  `and`, `or`, `xor`,
`shr`, the unsigned comparisons and `is_zero` of such words give the words of the narrow results
(`same_*_sim`); `not` is an `xor` with the mask (`notN_sim`).
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem xor_mask (k : Nat) : ∀ x, x < 2 ^ k → x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x := by
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this
    simp
  | succ k ih =>
    intro x hx
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    have hq : x / 2 < 2 ^ k := by omega
    have hm : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    have hm2 : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
    have h1 : (x ^^^ (2 ^ (k + 1) - 1)) / 2 = 2 ^ k - 1 - x / 2 := by
      rw [Nat.xor_div_two, hm, ih _ hq]
    have h2 : (x ^^^ (2 ^ (k + 1) - 1)) % 2 = 1 - x % 2 := by
      have := @Nat.xor_mod_two_eq_one x (2 ^ (k + 1) - 1)
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
      · have : (x ^^^ (2 ^ (k + 1) - 1)) % 2 = 1 := by
          rw [Nat.xor_mod_two_eq_one]; simp [h0, hm2]
        omega
      · have : ¬ ((x ^^^ (2 ^ (k + 1) - 1)) % 2 = 1) := by
          rw [Nat.xor_mod_two_eq_one]; simp [h0, hm2]
        omega
    omega

theorem shr_zero {y x k : Nat} (hy : y < 2 ^ k) (hx : k ≤ x) : y >>> x = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hx))

/-- The word of a narrow operand in the output: its integer. -/
theorem narrow_wide {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand} {k : Nat}
    (hk : opBits D o = some k) (hkn : narrow k = true) {v : H.Val} (hx : evalOp e o = some v) :
    ∃ x, v = .int k x ∧ x < 2 ^ k ∧ evalOp e' (wop ρ o) = some (.int 256 x) := by
  have hk256 : k < 256 := by simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hkn; omega
  obtain ⟨x, rfl, hx2⟩ := operand_narrow hE hk hk256 hx
  obtain ⟨-, -, -, -, hvo⟩ := opBits_value hk
  refine ⟨x, rfl, hx2, ?_⟩
  rw [evalOp_wide hE hvo, hx]
  simp [norm, wbits, hkn]

theorem narrow_wbits {k : Nat} (hkn : narrow k = true) : wbits k = 256 := by simp [wbits, hkn]

theorem narrow_lt {k : Nat} (hkn : narrow k = true) : k < 256 := by
  simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hkn; omega

theorem pow_le_256 {k : Nat} (hkn : narrow k = true) : 2 ^ k ≤ 2 ^ 256 :=
  Nat.pow_le_pow_right (by decide) (narrow_lt hkn).le

theorem newBound_ne256 {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} (hk : k ≠ 256)
    (hsd : s.dsts = [(d, .int k)]) : newBound D s = none := by
  unfold newBound
  rw [hsd]
  split <;> simp_all

theorem newBound_narrow {D : List (Nat × Ty)} {s : HStmt} {d k : Nat} (hk : narrow k = true)
    (hsd : s.dsts = [(d, .int k)]) : newBound D s = none :=
  newBound_ne256 (by have := narrow_lt hk; omega) hsd

/-- The narrow result of `shr` on two narrow words, and the output's on their widened words. -/
theorem bin_eval_narrow_shr {x y k : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    BinOp.shr.eval 256 x y = BinOp.shr.eval k x y ∧ BinOp.shr.eval k x y < 2 ^ k := by
  -- the amount `x` first, then the value `y`
  simp only [BinOp.eval]
  have hk256 := narrow_lt hk
  refine ⟨?_, ?_⟩
  · by_cases h1 : x ≥ k
    · rw [if_pos h1]
      by_cases h2 : x ≥ 256
      · rw [if_pos h2]
      · rw [if_neg h2]
        exact shr_zero hy h1
    · have h2 : ¬ x ≥ 256 := by omega
      rw [if_neg h1, if_neg h2]
  · by_cases h1 : x ≥ k
    · rw [if_pos h1]; exact Nat.two_pow_pos k
    · rw [if_neg h1, Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hy

/-- The narrow result of `and`, `or`, `xor`, `shr`, `evm_udiv`, `evm_umod` on two narrow words, and the
    output's on their widened words. -/
theorem bin_eval_narrow {op : BinOp}
    (hop : op = .and ∨ op = .or ∨ op = .xor ∨ op = .shr ∨ op = .evmUdiv ∨ op = .evmUmod) {x y k : Nat}
    (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    op.eval 256 x y = op.eval k x y ∧ op.eval k x y < 2 ^ k := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, Nat.and_lt_two_pow x hy⟩
  · exact ⟨rfl, Nat.or_lt_two_pow hx hy⟩
  · exact ⟨rfl, Nat.xor_lt_two_pow hx hy⟩
  · exact bin_eval_narrow_shr hk hx hy
  · refine ⟨rfl, ?_⟩
    simp only [BinOp.eval]
    split
    · exact Nat.two_pow_pos k
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
  · refine ⟨rfl, ?_⟩
    simp only [BinOp.eval]
    split
    · exact Nat.two_pow_pos k
    · exact lt_of_le_of_lt (Nat.mod_le _ _) hx

/-- `and`, `or`, `xor`, `shr`, `evm_udiv`, `evm_umod` of two narrow operands, in place with the types widened. -/
theorem same_bin_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k : Nat} {op : BinOp} {a b : Operand} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .base (.bin op a b))
    (hop : op = .and ∨ op = .or ∨ op = .xor ∨ op = .shr ∨ op = .evmUdiv ∨ op = .evmUmod)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d, .int 256)], .base (.bin op (wop ρ a) (wop ρ b))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hgen : op.generic = false := by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.bin op (wop ρ a) (wop ρ b))) (by simp) (by simp)
    (by simp) (stepInst_bin_pure c' I e' st _ _ _) ?_ hE h
  intro vs st₁ hok
  cases hxa : evalOp e a with
  | none =>
    have : evalOp e' (wop ρ a) = none := by
      obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
      rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
    cases hxb : evalOp e b with
    | none =>
      have : evalOp e' (wop ρ b) = none := by
        obtain ⟨-, -, -, -, hvo⟩ := opBits_value hb
        rw [evalOp_wide hE hvo, hxb]; rfl
      simp [H.stepInst, hwa, this, H.Val.isScalar] at hok
    | some vb =>
      obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
      obtain ⟨heq, hlt⟩ := bin_eval_narrow hop hk hx hy
      simp only [H.stepInst, hwa, hwb, H.Val.isScalar, ite_true, H.binVal, hgen, H.Val.bits,
        Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hok
      simp only [IRes.ok.injEq, Option.some.injEq] at hok
      obtain ⟨hv, hs⟩ := hok
      have hin : H.stepInst c I e st s.inst = .ok [.int k (op.eval k x y)] st := by
        rw [hsi]
        simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.binVal, hgen, H.Val.bits]
      have hlt256 : op.eval k x y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using lt_of_lt_of_le hlt (pow_le_256 hk)
      refine ⟨.int k (op.eval k x y), .int 256 (op.eval 256 x y), ?_, hs.symm, hin, ?_, ?_, ?_, ?_⟩
      · rw [← hv]
      · simp [norm, narrow_wbits hk, heq]
      · simp [H.Val.fitsIn, hlt]
      · simp [H.Val.fitsIn, heq, hlt256]
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_narrow hk hsd, Option.toList_none, List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)

/-- An unsigned comparison of two narrow operands, in place. -/
theorem same_cmp_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k : Nat} {cop : CmpOp} {a b : Operand} (hsd : s.dsts = [(d, .int 1)])
    (hsi : s.inst = .base (.cmp cop a b))
    (hcop : cop = .lt ∨ cop = .gt ∨ cop = .le ∨ cop = .ge ∨ cop = .eq ∨ cop = .ne)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d, .int 1)], .base (.cmp cop (wop ρ a) (wop ρ b))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.cmp cop (wop ρ a) (wop ρ b))) (by simp)
    (by simp) (by simp) (stepInst_cmp_pure c' I e' st _ _ _) ?_ hE h
  intro vs st₁ hok
  cases hxa : evalOp e a with
  | none =>
    have : evalOp e' (wop ρ a) = none := by
      obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
      rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
    cases hxb : evalOp e b with
    | none =>
      have : evalOp e' (wop ρ b) = none := by
        obtain ⟨-, -, -, -, hvo⟩ := opBits_value hb
        rw [evalOp_wide hE hvo, hxb]; rfl
      simp [H.stepInst, hwa, this, H.Val.isScalar] at hok
    | some vb =>
      obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
      have heq : cop.eval 256 x y = cop.eval k x y := by rcases hcop with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [H.stepInst, hwa, hwb, H.Val.isScalar, ite_true, H.Val.bits, beq_self_eq_true,
        H.State.word, H.Val.word, IRes.ok.injEq] at hok
      obtain ⟨hv, hs⟩ := hok
      simp only [heq] at hv
      have hin : H.stepInst c I e st s.inst =
          .ok [.int 1 (if cop.eval k x y then 1 else 0)] st := by
        rw [hsi]
        simp only [H.stepInst, hxa, hxb, H.Val.isScalar, ite_true, H.Val.bits, beq_self_eq_true,
          H.State.word, H.Val.word]
        rfl
      refine ⟨.int 1 (if cop.eval k x y then 1 else 0), .int 1 (if cop.eval k x y then 1 else 0),
        ?_, hs.symm, hin, ?_, fits_flag _, fits_flag _, ?_⟩
      · exact hv.symm
      · exact (norm_flag _).symm
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_ne256 (by decide) hsd, Option.toList_none,
          List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)

/-- `is_zero` of a narrow operand, in place. -/
theorem same_isZero_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d k : Nat} {a : Operand} (hsd : s.dsts = [(d, .int 1)]) (hsi : s.inst = .base (.isZero a))
    (ha : opBits D a = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d, .int 1)], .base (.isZero (wop ρ a))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.isZero (wop ρ a))) (by simp)
    (by simp) (by simp) ?_ ?_ hE h
  · refine ⟨fun x hx => ?_, fun hx => ?_⟩ <;>
    · simp only [H.stepInst] at hx
      repeat' split at hx
      all_goals simp at hx
  intro vs st₁ hok
  cases hxa : evalOp e a with
  | none =>
    have : evalOp e' (wop ρ a) = none := by
      obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
      rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
    simp only [H.stepInst, hwa, H.Val.isScalar, ite_true, H.State.word, H.Val.word, beq_iff_eq,
      IRes.ok.injEq] at hok
    obtain ⟨hv, hs⟩ := hok
    have hin : H.stepInst c I e st s.inst = .ok [.int 1 (if x = 0 then 1 else 0)] st := by
      rw [hsi]
      simp [H.stepInst, hxa, H.Val.isScalar, H.State.word, H.Val.word]
    refine ⟨.int 1 (if x = 0 then 1 else 0), .int 1 (if x = 0 then 1 else 0), hv.symm,
      hs.symm, hin, (norm_flag _).symm, fits_flag _, fits_flag _, ?_⟩
    refine hB.upd hdk ?_
    intro p hp
    simp only [updBounds, newBound_ne256 (by decide) hsd, Option.toList_none, List.nil_append] at hp
    exact .inl (filter_ext hsd p hp)

/-- `not` of a narrow operand: `xor` with the mask. -/
theorem notN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d d' k : Nat} {a : Operand} (hsd : s.dsts = [(d, .int k)]) (hsi : s.inst = .base (.not a))
    (ha : opBits D a = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d', .int 256)], .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ k - 1)))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ k - 1))))
    (by simp) (by simp) (by simp) (stepInst_bin_pure c' I e' st _ _ _) ?_ hE h
  intro vs st₁ hok
  cases hxa : evalOp e a with
  | none =>
    have : evalOp e' (wop ρ a) = none := by
      obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
      rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
    have hxor := xor_mask k x hx
    have hlt : 2 ^ k - 1 - x < 2 ^ k := by have := Nat.two_pow_pos k; omega
    have hlt256 : 2 ^ k - 1 - x < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      simpa using lt_of_lt_of_le hlt (pow_le_256 hk)
    simp only [H.stepInst, hwa, evalOp_imm, H.Val.isScalar, ite_true, H.binVal, H.Val.bits,
      Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, BinOp.generic,
      BinOp.eval, hxor, IRes.ok.injEq] at hok
    obtain ⟨hv, hs⟩ := hok
    have hin : H.stepInst c I e st s.inst = .ok [.int k (2 ^ k - 1 - x)] st := by
      rw [hsi]
      simp [H.stepInst, hxa, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word]
    refine ⟨.int k (2 ^ k - 1 - x), .int 256 (2 ^ k - 1 - x), ?_, hs.symm, hin, ?_, ?_, ?_, ?_⟩
    · rw [← hv]
    · simp [norm, narrow_wbits hk]
    · simp [H.Val.fitsIn, hlt]
    · simp [H.Val.fitsIn, hlt256]
    · refine hB.upd hdk ?_
      intro p hp
      simp only [updBounds, newBound_narrow hk hsd, Option.toList_none, List.nil_append] at hp
      exact .inl (filter_ext hsd p hp)

theorem sameOk_cases {D : List (Nat × Ty)} {τ : Ty} {i : HInst} (h : sameOk D τ i = true) :
    (∃ op a b k, i = .base (.bin op a b) ∧
      (op = .and ∨ op = .or ∨ op = .xor ∨ op = .shr ∨ op = .evmUdiv ∨ op = .evmUmod) ∧
      opBits D a = some k ∧ opBits D b = some k ∧ narrow k = true ∧ τ = .int k) ∨
    (∃ cop a b k, i = .base (.cmp cop a b) ∧
      (cop = .lt ∨ cop = .gt ∨ cop = .le ∨ cop = .ge ∨ cop = .eq ∨ cop = .ne) ∧
      opBits D a = some k ∧ opBits D b = some k ∧ narrow k = true ∧ τ = .int 1) ∨
    (∃ a k, i = .base (.isZero a) ∧ opBits D a = some k ∧ narrow k = true ∧ τ = .int 1) ∨
    (∃ a k, i = .base (.mload a (.int k)) ∧ opBits D a = some 256 ∧ narrow k = true ∧ τ = .int k) := by
  cases i with
  | base j =>
    cases j with
    | bin op a b =>
      simp only [sameOk, Bool.and_eq_true] at h
      obtain ⟨hop, h2⟩ := h
      cases hk : opBits D a with
      | none => simp [hk] at h2
      | some k =>
        simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        obtain ⟨⟨hn, hb⟩, hτ⟩ := h2
        refine .inl ⟨op, a, b, k, rfl, ?_, hk, hb, hn, hτ⟩
        cases op <;> simp_all
    | cmp cop a b =>
      simp only [sameOk, Bool.and_eq_true] at h
      obtain ⟨hop, h2⟩ := h
      cases hk : opBits D a with
      | none => simp [hk] at h2
      | some k =>
        simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        obtain ⟨⟨hn, hb⟩, hτ⟩ := h2
        refine .inr (.inl ⟨cop, a, b, k, rfl, ?_, hk, hb, hn, hτ⟩)
        cases cop <;> simp_all
    | isZero a =>
      simp only [sameOk] at h
      cases hk : opBits D a with
      | none => simp [hk] at h
      | some k =>
        simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .inr (.inr (.inl ⟨a, k, rfl, hk, h.1, h.2⟩))
    | mload a ty =>
      cases ty with
      | int k =>
        simp only [sameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact .inr (.inr (.inr ⟨a, k, rfl, h.1.1, h.1.2, h.2⟩))
      | _ => simp [sameOk] at h
    | _ => simp [sameOk] at h
  | _ => simp [sameOk] at h

theorem notOk_cases {D : List (Nat × Ty)} {τ : Ty} {a : Operand} {n : Nat}
    (h : notOk D τ a = some n) : opBits D a = some n ∧ narrow n = true ∧ τ = .int n := by
  unfold notOk at h
  cases hk : opBits D a with
  | none => simp [hk] at h
  | some k =>
    simp only [hk] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · simp at h

theorem wrap_mod_pow {k : Nat} (hk : k ≤ 256) (z : Int) : wrap 256 z % 2 ^ k = wrap k z := by
  unfold wrap
  have hpos : (0 : Int) < 2 ^ 256 := by positivity
  have hnn : 0 ≤ z % (2 ^ 256 : Int) := Int.emod_nonneg _ hpos.ne'
  have hnn' : 0 ≤ z % (2 ^ k : Int) := Int.emod_nonneg _ (by positivity)
  apply Int.ofNat_inj.mp
  have h1 : (((z % (2 ^ 256 : Int)).toNat : Nat) : Int) = z % (2 ^ 256 : Int) := Int.toNat_of_nonneg hnn
  have h2 : (((z % (2 ^ k : Int)).toNat : Nat) : Int) = z % (2 ^ k : Int) := Int.toNat_of_nonneg hnn'
  have hdvd : (2 ^ k : Int) ∣ 2 ^ 256 := pow_dvd_pow 2 hk
  rw [h2, Int.natCast_mod, h1]
  push_cast
  exact Int.emod_emod_of_dvd _ hdvd

theorem arith_lt {op : BinOp} (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl) (bits x y : Nat) :
    op.eval bits x y < 2 ^ bits := by
  rcases hop with rfl | rfl | rfl | rfl
  · exact Fe.Sonatina.Cfg.AdceH.wrap_lt bits _
  · exact Fe.Sonatina.Cfg.AdceH.wrap_lt bits _
  · exact Fe.Sonatina.Cfg.AdceH.wrap_lt bits _
  · simp only [BinOp.eval]
    split
    · exact Nat.two_pow_pos bits
    · exact Fe.Sonatina.Cfg.AdceH.wrap_lt bits _

/-- The narrow result of `add`, `sub`, `mul`, `shl` is the 256-bit one's low bits. -/
theorem arith_eval_mod {op : BinOp} (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl)
    {x y k : Nat} (hk : narrow k = true) :
    op.eval 256 x y % 2 ^ k = op.eval k x y := by
  have hk256 := (narrow_lt hk).le
  rcases hop with rfl | rfl | rfl | rfl
  · exact wrap_mod_pow hk256 _
  · exact wrap_mod_pow hk256 _
  · exact wrap_mod_pow hk256 _
  · simp only [BinOp.eval]
    by_cases h1 : x ≥ k
    · rw [if_pos h1]
      by_cases h2 : x ≥ 256
      · simp [h2]
      · rw [if_neg h2, wrap_mod_pow hk256, wrap_natCast, Nat.shiftLeft_eq]
        exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 h1) y)
    · have h2 : ¬ x ≥ 256 := by have := narrow_lt hk; omega
      rw [if_neg h1, if_neg h2]
      exact wrap_mod_pow hk256 _

/-- `add`, `sub`, `mul`, `shl` of two narrow operands: the 256-bit operation, then the mask. -/
theorem arithN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d r d' k : Nat} {op : BinOp} {a b : Operand} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .base (.bin op a b)) (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (hr : ∀ x ∈ D.map (·.1), ρ x ≠ r)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(r, .int 256)], .base (.bin op (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hgen : op.generic = false := by rcases hop with rfl | rfl | rfl | rfl <;> rfl
  refine win2t_sim hinj hsd hdl hdk hρ hr (i₁ := .base (.bin op (wop ρ a) (wop ρ b)))
    (i₂ := .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1))))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (stepInst_bin_pure c' I e' st _ _ _) (fun _ => stepInst_bin_pure c' I _ st _ _ _) ?_ hE h
  intro vs₁ st₁ hok₁
  cases hxa : evalOp e a with
  | none =>
    exfalso
    have : evalOp e' (wop ρ a) = none := by
      obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
      rw [evalOp_wide hE hvo, hxa]; rfl
    simp [H.stepInst, this] at hok₁
  | some va =>
    obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
    cases hxb : evalOp e b with
    | none =>
      exfalso
      have : evalOp e' (wop ρ b) = none := by
        obtain ⟨-, -, -, -, hvo⟩ := opBits_value hb
        rw [evalOp_wide hE hvo, hxb]; rfl
      simp [H.stepInst, hwa, this, H.Val.isScalar] at hok₁
    | some vb =>
      obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
      simp only [H.stepInst, hwa, hwb, H.Val.isScalar, ite_true, H.binVal, hgen, H.Val.bits,
        Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, IRes.ok.injEq] at hok₁
      obtain ⟨hv₁, hs₁⟩ := hok₁
      have hz := arith_lt hop 256 x y
      have hz' : op.eval 256 x y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using hz
      refine ⟨.int 256 (op.eval 256 x y), ?_, hs₁.symm, by simp [H.Val.fitsIn, hz'], ?_⟩
      · simpa using hv₁.symm
      intro vs₂ st₂ hok₂
      have hw : evalOp (e'.insert r (.int 256 (op.eval 256 x y))) (.var r) =
          some (.int 256 (op.eval 256 x y)) := by simp [H.evalOp, Cfg.insert_get]
      rw [and_out (c := c') (I := I) (st := st) hk hw (Or.inl ⟨_, rfl⟩)] at hok₂
      simp only [IRes.ok.injEq] at hok₂
      obtain ⟨hv₂, hs₂⟩ := hok₂
      have hmod : op.eval 256 x y % 2 ^ k = op.eval k x y := arith_eval_mod hop hk
      have hlt := arith_lt hop k x y
      have hlt256 : op.eval k x y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using lt_of_lt_of_le hlt (pow_le_256 hk)
      have hin : H.stepInst c I e st s.inst = .ok [.int k (op.eval k x y)] st := by
        rw [hsi]
        simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.binVal, hgen, H.Val.bits]
      refine ⟨.int k (op.eval k x y), .int 256 (op.eval k x y), ?_, hs₂.symm, hin, ?_, ?_, ?_, ?_⟩
      · rw [← hv₂]; simp [H.State.word, H.Val.word, hmod]
      · simp [norm, narrow_wbits hk]
      · simp [H.Val.fitsIn, hlt]
      · simp [H.Val.fitsIn, hlt256]
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_narrow hk hsd, Option.toList_none, List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)

theorem arithOk_cases {D : List (Nat × Ty)} {τ : Ty} {op : BinOp} {a b : Operand} {k : Nat}
    (h : arithOk D τ op a b = some k) :
    (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl ∨ op = .sar) ∧ opBits D a = some k ∧
      opBits D b = some k ∧ narrow k = true ∧ τ = .int k := by
  have hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl ∨ op = .sar := by
    cases op <;> simp [arithOk] at h ⊢
  refine ⟨hop, ?_⟩
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
  · cases hk : opBits D a with
    | none => simp [arithOk, hk] at h
    | some k' =>
      simp only [arithOk, hk, if_true] at h
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact ⟨rfl, hc.1.2, hc.1.1, hc.2⟩
      · simp at h

theorem narrow_range {k : Nat} (hk : narrow k = true) : 1 ≤ k ∧ k ≤ 128 := by
  simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hk
  omega

/-- The word `shl (256 - k) x` of a narrow `x`: `x` shifted to the top, with no bit lost. -/
theorem shl_top {k x : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) :
    BinOp.eval .shl 256 (256 - k) x = x * 2 ^ (256 - k) := by
  obtain ⟨hk1, hk2⟩ := narrow_range hk
  have hpq : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
    rw [← pow_add]; congr 1; omega
  have hlt : x * 2 ^ (256 - k) < 2 ^ 256 := by
    calc x * 2 ^ (256 - k) < 2 ^ k * 2 ^ (256 - k) :=
          Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
      _ = 2 ^ 256 := by rw [mul_comm, hpq]
  simp only [BinOp.eval]
  rw [if_neg (by omega), wrap_natCast, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

/-- `sar (256 - k)` of the word `shl (256 - k) x` is the 256-bit sign extension of the `k`-bit `x`. -/
theorem sar_top {k x : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) :
    BinOp.eval .sar 256 (256 - k) (x * 2 ^ (256 - k)) = wrap 256 (signed k x) := by
  obtain ⟨hk1, hk2⟩ := narrow_range hk
  have hpq : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
    rw [← pow_add]; congr 1; omega
  have hhp : 2 ^ (k - 1) * 2 ^ (256 - k) = 2 ^ 255 := by
    rw [← pow_add]; congr 1; omega
  have hq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (256 - k) := Nat.two_pow_pos _
  simp only [BinOp.eval]
  rw [if_neg (by omega)]
  congr 1
  unfold signed
  by_cases hc : x < 2 ^ (k - 1)
  · have h1 : x * 2 ^ (256 - k) < 2 ^ (256 - 1) := by
      calc x * 2 ^ (256 - k) < 2 ^ (k - 1) * 2 ^ (256 - k) := Nat.mul_lt_mul_of_pos_right hc hpos
        _ = 2 ^ (256 - 1) := hhp
    rw [if_pos hc, if_pos h1]
    push_cast
    exact Int.mul_ediv_cancel _ (by positivity)
  · have h1 : ¬ x * 2 ^ (256 - k) < 2 ^ (256 - 1) := by
      have : 2 ^ (k - 1) * 2 ^ (256 - k) ≤ x * 2 ^ (256 - k) :=
        Nat.mul_le_mul_right _ (Nat.not_lt.mp hc)
      omega
    rw [if_neg hc, if_neg h1]
    have h2 : ((2 : Int) ^ 256) = (2 : Int) ^ k * 2 ^ (256 - k) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (↑(x * 2 ^ (256 - k)) : Int) - 2 ^ 256 = ((x : Int) - 2 ^ k) * 2 ^ (256 - k) := by
      rw [h2]; push_cast; ring
    rw [h3]
    exact Int.mul_ediv_cancel _ (by positivity)

theorem WinRun.two_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x₁ x₂ : Nat} {τ₁ τ₂ : Ty}
    {i₁ i₂ : HInst} {e e₂ : HEnv} (h : WinRun c I [⟨[(x₁, τ₁)], i₁⟩, ⟨[(x₂, τ₂)], i₂⟩] e st e₂) :
    ∃ v₁ v₂, H.stepInst c I e st i₁ = .ok [v₁] st ∧ v₁.fitsIn c.structs τ₁ = true ∧
      H.stepInst c I (e.insert x₁ v₁) st i₂ = .ok [v₂] st ∧ v₂.fitsIn c.structs τ₂ = true ∧
      e₂ = (e.insert x₁ v₁).insert x₂ v₂ := by
  cases h with
  | cons x τ i v hs hf hr =>
    obtain ⟨v₂, hs₂, hf₂, rfl⟩ := WinRun.single_inv hr
    exact ⟨v, v₂, hs, hf, hs₂, hf₂, rfl⟩

theorem WinRun.three_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x₁ x₂ x₃ : Nat}
    {τ₁ τ₂ τ₃ : Ty} {i₁ i₂ i₃ : HInst} {e e₃ : HEnv}
    (h : WinRun c I [⟨[(x₁, τ₁)], i₁⟩, ⟨[(x₂, τ₂)], i₂⟩, ⟨[(x₃, τ₃)], i₃⟩] e st e₃) :
    ∃ v₁ v₂ v₃, H.stepInst c I e st i₁ = .ok [v₁] st ∧ v₁.fitsIn c.structs τ₁ = true ∧
      H.stepInst c I (e.insert x₁ v₁) st i₂ = .ok [v₂] st ∧ v₂.fitsIn c.structs τ₂ = true ∧
      H.stepInst c I ((e.insert x₁ v₁).insert x₂ v₂) st i₃ = .ok [v₃] st ∧
      v₃.fitsIn c.structs τ₃ = true ∧ e₃ = ((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃ := by
  cases h with
  | cons x τ i v hs hf hr =>
    obtain ⟨v₂, v₃, hs₂, hf₂, hs₃, hf₃, rfl⟩ := WinRun.two_inv hr
    exact ⟨v, v₂, v₃, hs, hf, hs₂, hf₂, hs₃, hf₃, rfl⟩

theorem newBound_sext {D : List (Nat × Ty)} {s : HStmt} {a : Operand} {ty : Ty}
    (hsi : s.inst = .base (.cast .sext a ty)) : newBound D s = none := by
  unfold newBound
  rw [hsi]
  split <;> simp_all

/-- A binary operation on two 256-bit words. -/
theorem step_bin_words {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    {a b : Operand} {x y : Nat} (hgen : op.generic = false) (ha : evalOp e a = some (.int 256 x))
    (hb : evalOp e b = some (.int 256 y)) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [.int 256 (op.eval 256 x y)] st := by
  simp [H.stepInst, ha, hb, H.Val.isScalar, H.binVal, hgen, H.Val.bits]

/-- The input's `sext` of a narrow word. -/
theorem step_sext {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} {k m x : Nat}
    (hm : m ∈ widths) (ha : evalOp e a = some (.int k x)) :
    H.stepInst c I e st (.base (.cast .sext a (.int m))) = .ok [.int m (wrap m (signed k x))] st := by
  have : Ty.value (.int m) = true := by simp [Ty.value, hm]
  simp [H.stepInst, ha, H.Val.isScalar, H.castVal, this, Ty.bits, CastOp.eval, H.Val.bits,
    H.State.word, H.Val.word]

/-- `sext` of a narrow operand to `i256`: `shl (256 - k)`, `sar (256 - k)`. -/
theorem sext256_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d t d' k : Nat} {a : Operand} (hsd : s.dsts = [(d, .int 256)])
    (hsi : s.inst = .base (.cast .sext a (.int 256)))
    (ha : opBits D a = some k) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int 256)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (ht : ∀ x ∈ D.map (·.1), ρ x ≠ t)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩ ::
        [⟨[(d', .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine winN_sim1 hsd (newBound_sext hsi) ?_ hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact winStmt_bin c' I _ _ _ _ _
  · intro e'₂ hrun
    obtain ⟨v₁, v₂, hs1, hf1, hs2, hf2, rfl⟩ := WinRun.two_inv hrun
    cases hxa : evalOp e a with
    | none =>
      exfalso
      have : evalOp e' (wop ρ a) = none := by
        obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
        rw [evalOp_wide hE hvo, hxa]; rfl
      simp [H.stepInst, this, evalOp_imm, H.Val.isScalar] at hs1
    | some va =>
      obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
      rw [step_bin_words (by rfl) (evalOp_imm e' 256 _) hwa, shl_top hk hx] at hs1
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs1
      subst hs1
      have hw : evalOp (e'.insert t (.int 256 (x * 2 ^ (256 - k)))) (.var t) =
          some (.int 256 (x * 2 ^ (256 - k))) := by simp [H.evalOp, Cfg.insert_get]
      rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw, sar_top hk hx] at hs2
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs2
      subst hs2
      have hlt : wrap 256 (signed k x) < 2 ^ 256 := Fe.Sonatina.Cfg.AdceH.wrap_lt 256 _
      have hlt' : wrap 256 (signed k x) < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using hlt
      have hfit : (H.Val.int 256 (wrap 256 (signed k x))).fitsIn c.structs (.int 256) = true := by
        simp [H.Val.fitsIn, hlt']
      refine ⟨.int 256 (wrap 256 (signed k x)), ?_, hfit, _, rfl, ?_⟩
      · rw [hsi]; exact step_sext (by decide) hxa
      · exact (hE.insert_tmp ht _).insert_eq hinj hdl hfit hρ hdk (by simp [norm, wbits, narrow])

/-- `sext` of a narrow operand to a narrow type: `shl`, `sar`, and `and` with the mask. -/
theorem sextN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d t u d' k m : Nat} {a : Operand} (hsd : s.dsts = [(d, .int m)])
    (hsi : s.inst = .base (.cast .sext a (.int m)))
    (ha : opBits D a = some k) (hk : narrow k = true) (hm : narrow m = true)
    (hdl : D.lookup d = some (.int m)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (ht : ∀ x ∈ D.map (·.1), ρ x ≠ t) (hu : ∀ x ∈ D.map (·.1), ρ x ≠ u)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩ ::
        ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩ ::
        [⟨[(d', .int 256)], .base (.bin .and (.var u) (.imm 256 (2 ^ m - 1)))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine winN_sim1 hsd (newBound_sext hsi) ?_ hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact winStmt_bin c' I _ _ _ _ _
  · intro e'₂ hrun
    obtain ⟨v₁, v₂, v₃, hs1, hf1, hs2, hf2, hs3, hf3, rfl⟩ := WinRun.three_inv hrun
    cases hxa : evalOp e a with
    | none =>
      exfalso
      have : evalOp e' (wop ρ a) = none := by
        obtain ⟨-, -, -, -, hvo⟩ := opBits_value ha
        rw [evalOp_wide hE hvo, hxa]; rfl
      simp [H.stepInst, this, evalOp_imm, H.Val.isScalar] at hs1
    | some va =>
      obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
      rw [step_bin_words (by rfl) (evalOp_imm e' 256 _) hwa, shl_top hk hx] at hs1
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs1
      subst hs1
      have hw : evalOp (e'.insert t (.int 256 (x * 2 ^ (256 - k)))) (.var t) =
          some (.int 256 (x * 2 ^ (256 - k))) := by simp [H.evalOp, Cfg.insert_get]
      rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw, sar_top hk hx] at hs2
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs2
      subst hs2
      have hw2 : evalOp ((e'.insert t (.int 256 (x * 2 ^ (256 - k)))).insert u
          (.int 256 (wrap 256 (signed k x)))) (.var u) = some (.int 256 (wrap 256 (signed k x))) := by
        simp [H.evalOp, Cfg.insert_get]
      rw [step_bin_words (by rfl) hw2 (evalOp_imm _ 256 _)] at hs3
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs3
      subst hs3
      have hmask : BinOp.and.eval 256 (wrap 256 (signed k x)) (2 ^ m - 1) = wrap m (signed k x) := by
        simp only [BinOp.eval]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact wrap_mod_pow (narrow_lt hm).le _
      rw [hmask]
      have hlt : wrap m (signed k x) < 2 ^ m := Fe.Sonatina.Cfg.AdceH.wrap_lt m _
      have hlt' : wrap m (signed k x) < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using lt_of_lt_of_le hlt (pow_le_256 hm)
      have hfit : (H.Val.int m (wrap m (signed k x))).fitsIn c.structs (.int m) = true := by
        simp [H.Val.fitsIn, hlt]
      refine ⟨.int m (wrap m (signed k x)), ?_, hfit, _, rfl, ?_⟩
      · rw [hsi]; exact step_sext (widths_narrow hm) hxa
      · exact ((hE.insert_tmp ht _).insert_tmp hu _).insert_eq hinj hdl hfit hρ hdk
          (by simp [norm, narrow_wbits hm])

theorem winStmt_ovfFlag (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (op : OvfOp)
    (a b : Operand) (r s : Nat) : WinStmt c I ⟨[(x, τ)], .base (ovfFlag op a b r s)⟩ := by
  cases op <;> exact winStmt_cmp c I x τ _ _ _

theorem evalOp_wop_insert_tmp {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' : HEnv} {a : Operand}
    {w : Nat} {v : H.Val} (hv : valOp D a = true) (hw : ∀ x ∈ D.map (·.1), ρ x ≠ w) :
    evalOp (e'.insert w v) (wop ρ a) = evalOp e' (wop ρ a) := by
  cases a with
  | var x =>
    simp only [valOp, opTy, Bool.and_eq_true, Option.any_eq_true] at hv
    obtain ⟨-, τ, hτ, -⟩ := hv
    have : ¬ w = ρ x := fun h => hw x (mem_decls_of_lookup hτ) h.symm
    simp [wop, H.evalOp, Cfg.insert_get, this]
  | imm n c => rfl

theorem cmp_gen {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {cop : CmpOp}
    {A B : Operand} {p q : H.Val} (hA : evalOp e A = some p) (hB : evalOp e B = some q)
    (hp : p.isScalar = true) (hq : q.isScalar = true) (hbits : p.bits = q.bits) :
    H.stepInst c I e st (.base (.cmp cop A B)) =
      .ok [.int 1 (if cop.eval p.bits (st.word p) (st.word q) then 1 else 0)] st := by
  simp [H.stepInst, hA, hB, hp, hq, hbits]

/-- The two words that narrow `uaddo`, `usubo`, `umulo` first compute: the 256-bit operation of the
    widened operands, and its mask. -/
theorem ovfN_two {c' : H.Ctx} {I : ExecutionEnv} {e' : HEnv} {st : H.State} {r k x y : Nat}
    {bop : BinOp} {a' b' : Operand} {v₁ v₂ : H.Val}
    (hop : bop = .add ∨ bop = .sub ∨ bop = .mul) (hk : narrow k = true)
    (hwa : evalOp e' a' = some (.int 256 x)) (hwb : evalOp e' b' = some (.int 256 y))
    (hs1 : H.stepInst c' I e' st (.base (.bin bop a' b')) = .ok [v₁] st)
    (hs2 : H.stepInst c' I (e'.insert r v₁) st
      (.base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))) = .ok [v₂] st) :
    v₁ = .int 256 (bop.eval 256 x y) ∧ v₂ = .int 256 (bop.eval k x y) := by
  have hgen : bop.generic = false := by rcases hop with rfl | rfl | rfl <;> rfl
  simp only [H.stepInst, hwa, hwb, H.Val.isScalar, ite_true, H.binVal, hgen, H.Val.bits,
    Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, IRes.ok.injEq,
    List.cons.injEq, and_true] at hs1
  subst hs1
  refine ⟨rfl, ?_⟩
  have hw : evalOp (e'.insert r (.int 256 (bop.eval 256 x y))) (.var r) =
      some (.int 256 (bop.eval 256 x y)) := by simp [H.evalOp, Cfg.insert_get]
  rw [and_out (c := c') (I := I) (st := st) hk hw (Or.inl ⟨_, rfl⟩)] at hs2
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs2
  subst hs2
  have hop4 : bop = .add ∨ bop = .sub ∨ bop = .mul ∨ bop = .shl := by
    rcases hop with h | h | h <;> simp [h]
  simp [H.State.word, H.Val.word, arith_eval_mod hop4 hk]

theorem ne_mod_iff (z m : Nat) (hm : 0 < m) : (z != z % m) = decide (m ≤ z) := by
  by_cases h : z < m
  · simp [Nat.mod_eq_of_lt h, h]
  · have h1 := Nat.mod_lt z hm
    have h2 : z ≠ z % m := by omega
    have h3 : m ≤ z := by omega
    simp [h2, h3]

/-- The raw word of a narrow `uaddo` or `umulo` is the integer sum or product, and the flag says it
    reaches `2 ^ k`. -/
theorem ovfN_arith {op : OvfOp} (hop : op = .uaddo ∨ op = .umulo) {k x y : Nat}
    (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    ∃ z, (ovfBin op).eval 256 x y = z ∧ (ovfBin op).eval k x y = z % 2 ^ k ∧
      op.eval k x y = (z % 2 ^ k, decide (2 ^ k ≤ z)) := by
  obtain ⟨-, hk128⟩ := narrow_range hk
  have h128 : 2 ^ k ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) hk128
  rcases hop with rfl | rfl
  · have hz : x + y < 2 ^ 256 := by
      have : 2 ^ 128 + 2 ^ 128 ≤ 2 ^ 256 := by norm_num
      omega
    refine ⟨x + y, ?_, ?_, ?_⟩
    · simp only [ovfBin, BinOp.eval, ← Nat.cast_add, wrap_natCast]
      exact Nat.mod_eq_of_lt hz
    · simp only [ovfBin, BinOp.eval, ← Nat.cast_add, wrap_natCast]
    · simp only [OvfOp.eval, ← Nat.cast_add, wrap_natCast, ge_iff_le]
  · have hz : x * y < 2 ^ 256 :=
      calc x * y < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hx hy
        _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul h128 h128
        _ = 2 ^ 256 := by norm_num
    refine ⟨x * y, ?_, ?_, ?_⟩
    · simp only [ovfBin, BinOp.eval, ← Nat.cast_mul, wrap_natCast]
      exact Nat.mod_eq_of_lt hz
    · simp only [ovfBin, BinOp.eval, ← Nat.cast_mul, wrap_natCast]
    · simp only [OvfOp.eval, ← Nat.cast_mul, wrap_natCast, ge_iff_le]

/-- The input's `uaddo`, `usubo`, `umulo` of two narrow words. -/
theorem stepInst_ovfN_src {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : OvfOp}
    {a b : Operand} {k x y S : Nat} {F : Bool}
    (hop : op = .uaddo ∨ op = .usubo ∨ op = .umulo)
    (hxa : evalOp e a = some (.int k x)) (hxb : evalOp e b = some (.int k y))
    (hov : op.eval k x y = (S, F)) :
    H.stepInst c I e st (.base (.ovf op a b)) = .ok [.int k S, .int 1 (if F then 1 else 0)] st := by
  have h1 := congrArg Prod.fst hov
  rcases hop with rfl | rfl | rfl
  · simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, hov,
      H.binVal, BinOp.generic]
    simpa [OvfOp.eval, BinOp.eval] using h1
  · simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, hov,
      H.binVal, BinOp.generic]
    simpa [OvfOp.eval, BinOp.eval] using h1
  · simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, hov]

/-- `d.iK, f.i1 = uaddo, usubo, umulo a b` at a narrow width, and its window of three statements. -/
theorem ovfN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {op : OvfOp} {d f r w₁ w₂ k : Nat} {a b : Operand}
    (hsd : s.dsts = [(d, .int k), (f, .int 1)]) (hsi : s.inst = .base (.ovf op a b))
    (hop : op = .uaddo ∨ op = .usubo ∨ op = .umulo)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int k)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = w₁) (hρ₂ : ρ f = w₂)
    (hr : ∀ x ∈ D.map (·.1), ρ x ≠ r)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((⟨[(r, .int 256)], .base (.bin (ovfBin op) (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(w₁, .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩ ::
        [⟨[(w₂, .int 1)], .base (ovfFlag op (wop ρ a) (wop ρ b) r w₁)⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hop3 : ovfBin op = .add ∨ ovfBin op = .sub ∨ ovfBin op = .mul := by
    rcases hop with rfl | rfl | rfl <;> simp [ovfBin]
  have hrw : w₁ ≠ r := hρ₁ ▸ hr d hdk₁
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
  refine winN_sim2 hinj hsd (newBound_two hsd) ?_ hE hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_ovfFlag c' I _ _ _ _ _ _ _
  · intro e'₁ hrun
    obtain ⟨v₁, v₂, v₃, hs1, hf1, hs2, hf2, hs3, hf3, rfl⟩ := WinRun.three_inv hrun
    cases hxa : evalOp e a with
    | none =>
      exfalso
      have : evalOp e' (wop ρ a) = none := by rw [evalOp_wide hE hva, hxa]; rfl
      simp [H.stepInst, this] at hs1
    | some va =>
      obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
      cases hxb : evalOp e b with
      | none =>
        exfalso
        have : evalOp e' (wop ρ b) = none := by rw [evalOp_wide hE hvb, hxb]; rfl
        simp [H.stepInst, hwa, this, H.Val.isScalar] at hs1
      | some vb =>
        obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
        obtain ⟨rfl, rfl⟩ := ovfN_two hop3 hk hwa hwb hs1 hs2
        have hA : evalOp ((e'.insert r (.int 256 ((ovfBin op).eval 256 x y))).insert w₁
            (.int 256 ((ovfBin op).eval k x y))) (.var r) =
            some (.int 256 ((ovfBin op).eval 256 x y)) := by
          simp only [H.evalOp, Cfg.insert_get, hrw, eq_self, ↓reduceIte]
        have hS : evalOp ((e'.insert r (.int 256 ((ovfBin op).eval 256 x y))).insert w₁
            (.int 256 ((ovfBin op).eval k x y))) (.var w₁) =
            some (.int 256 ((ovfBin op).eval k x y)) := by
          simp [H.evalOp, Cfg.insert_get]
        have hXa : evalOp ((e'.insert r (.int 256 ((ovfBin op).eval 256 x y))).insert w₁
            (.int 256 ((ovfBin op).eval k x y))) (wop ρ a) = some (.int 256 x) := by
          rw [evalOp_wop_insert hinj hva had hdk₁ hρ₁, evalOp_wop_insert_tmp hva hr]; exact hwa
        have hXb : evalOp ((e'.insert r (.int 256 ((ovfBin op).eval 256 x y))).insert w₁
            (.int 256 ((ovfBin op).eval k x y))) (wop ρ b) = some (.int 256 y) := by
          rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁, evalOp_wop_insert_tmp hvb hr]; exact hwb
        obtain ⟨S, F, hov, hSlt, hv₂, hv₃⟩ : ∃ S F, op.eval k x y = (S, F) ∧ S < 2 ^ k ∧
            (ovfBin op).eval k x y = S ∧ v₃ = .int 1 (if F then 1 else 0) := by
          rcases hop with rfl | rfl | rfl
          · obtain ⟨z, hz256, hzk, hovz⟩ := ovfN_arith (Or.inl rfl) hk hx hy
            refine ⟨z % 2 ^ k, decide (2 ^ k ≤ z), hovz, Nat.mod_lt _ (Nat.two_pow_pos _), hzk, ?_⟩
            simp only [ovfFlag] at hs3
            rw [hz256, hzk] at hA hS hs3
            rw [cmp_gen hA hS rfl rfl rfl] at hs3
            simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs3
            rw [← hs3]
            simp only [CmpOp.eval, H.Val.bits, H.State.word, H.Val.word, ne_mod_iff _ _ (Nat.two_pow_pos k)]
          · refine ⟨_, decide (x < y), rfl, arith_lt (Or.inr (Or.inl rfl)) k x y, rfl, ?_⟩
            simp only [ovfFlag] at hs3
            rw [cmp_gen hXa hXb rfl rfl rfl] at hs3
            simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs3
            rw [← hs3]
            by_cases hxy : x < y <;> simp [CmpOp.eval, H.State.word, H.Val.word, hxy]
          · obtain ⟨z, hz256, hzk, hovz⟩ := ovfN_arith (Or.inr rfl) hk hx hy
            refine ⟨z % 2 ^ k, decide (2 ^ k ≤ z), hovz, Nat.mod_lt _ (Nat.two_pow_pos _), hzk, ?_⟩
            simp only [ovfFlag] at hs3
            rw [hz256, hzk] at hA hS hs3
            rw [cmp_gen hA hS rfl rfl rfl] at hs3
            simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs3
            rw [← hs3]
            simp only [CmpOp.eval, H.Val.bits, H.State.word, H.Val.word, ne_mod_iff _ _ (Nat.two_pow_pos k)]
        subst hv₃
        rw [hv₂]
        have hfit : (H.Val.int k S).fitsIn c.structs (.int k) = true := by simp [H.Val.fitsIn, hSlt]
        refine ⟨.int k S, .int 1 (if F then 1 else 0), ?_, hfit, fits_flag _, ?_⟩
        · rw [hsi]; exact stepInst_ovfN_src hop hxa hxb hov
        · exact ((hE.insert_tmp hr _).insert_eq hinj hdl₁ hfit hρ₁ hdk₁
            (by simp [norm, narrow_wbits hk])).insert_eq hinj hdl₂ (fits_flag _) hρ₂ hdk₂
            (norm_flag _).symm

/-- `mload` never exits. -/
theorem stepInst_mload_noexit (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (a : Operand)
    (ty : Ty) : ∀ x, H.stepInst c I e st (.base (.mload a ty)) ≠ .exit x := by
  intro x h
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

/-- One output statement that loads, for an input statement that loads: the output ends in `ub` only
    where the input does, and gives the widened value where the input gives its value. -/
theorem load1_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d w : Nat} {τ τ' : Ty} (hsd : s.dsts = [(d, τ)]) (hdl : D.lookup d = some τ)
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w) {i' : HInst}
    (hna : ∀ ty, i' ≠ .base (.alloca ty) ∧ i' ≠ .objAlloc ty) (hnm : ∀ a, i' ≠ .base (.malloc a))
    (hnc : ∀ g as, i' ≠ .base (.call g as)) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hnx : ∀ x, H.stepInst c' I e' st i' ≠ .exit x)
    (hub : H.stepInst c' I e' st i' = .ub → H.stepInst c I e st s.inst = .ub)
    (hsim : ∀ vs st₁, H.stepInst c' I e' st i' = .ok vs st₁ →
      H.stepInst c I e st s.inst = .ub ∨
      ∃ v v', vs = [v'] ∧ st₁ = st ∧ H.stepInst c I e st s.inst = .ok [v] st ∧ v' = norm v ∧
        v.fitsIn c.structs τ = true ∧ v'.fitsIn c'.structs τ' = true ∧
        BoundsOk D (e.insert d v) (updBounds D bnd s))
    {rest' : List HStmt} {b' : (HLang c' I).BO} (hE : EnvT c.structs D ρ e' e)
    (h : ExecBodyO (HLang c' I) C' e' (⟨[(w, τ')], i'⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hhalt : ∀ x, HStep c' I e' st ⟨[(w, τ')], i'⟩ (.halt x) →
      H.stepInst c I e st s.inst = .ub := by
    intro x hst
    cases hst with
    | exit h => exact absurd h (hnx _)
    | ub h => exact hub h
    | exhausted hs => exact absurd hs (hnm _)
  rcases ExecBodyO.cons_inv h with ⟨vs, st₁, e'₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
      ⟨g', as', vs', rs', st', e'', hs, _⟩ | ⟨g', as', vs', x, hs, _⟩
  · have hok : H.stepInst c' I e' st i' = .ok vs st₁ := by
      cases hst with
      | ok h => exact h
      | alloca hs => exact absurd hs (hna _).1
      | malloc hs => exact absurd hs (hnm _)
      | objAlloc hs => exact absurd hs (hna _).2
      | objStoreEnum hs' =>
        simp only [Lang.bindV, hSyn, HLang] at hb
        rw [AdceH.bindVals_iff] at hb
        obtain ⟨hl, -⟩ := hb
        simp at hl
    rcases hsim _ _ hok with hubi | ⟨v, v', rfl, hst₁, hin, hv, hfit, hfit', hB⟩
    · exact .inl ⟨.ub, Or.inl rfl, fun rest => ExecBodyO.halt (HStep.ub hubi)⟩
    rw [hst₁] at hr
    have hb' := hb
    simp only [Lang.bindV, hSyn, HLang] at hb'
    rw [AdceH.bindVals_iff] at hb'
    obtain ⟨-, -, rfl⟩ := hb'
    have hstep : HStep c I e st s (.ok [v] st) := HStep.ok hin
    have hbind : H.bindVals c.structs e s.dsts [v] = some (e.insert d v) := by
      rw [AdceH.bindVals_iff]
      refine ⟨by simp [hsd], ?_, by simp [hsd]⟩
      intro z hz; simp [hsd] at hz; subst hz; exact hfit
    refine .inr (.inr ⟨e'.insert w v', e.insert d v, st, ?_, hB,
      fun rest b hr' => ExecBodyO.step hstep hbind hr', ?_⟩)
    · have := hE.insert hinj hdl hfit hρ hdk
      simpa [hv, List.zip, List.foldl] using this
    · simpa [List.zip, List.foldl] using hr
  · exact .inl ⟨.ub, Or.inl rfl, fun rest => ExecBodyO.halt (HStep.ub (hhalt x hst))⟩
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc _ _ h')
  · exact absurd (hSyn_call.mp hs) (fun h' => hnc _ _ h')

/-- A narrow `mload` and the output's `i256` one: the input is `ub`, or both give the word. -/
theorem mload_narrow_rel {c' c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {a : Operand} {k : Nat} (ha : opBits D a = some 256)
    (hk : narrow k = true ∨ k = 1) {e' e : HEnv} (hE : EnvT c.structs D ρ e' e) (st : H.State) :
    ∀ r, H.stepInst c' I e' st (.base (.mload (wop ρ a) (.int 256))) = r →
      ((∃ vs st₁, r = .ok vs st₁) ∨ r = .ub) →
      H.stepInst c I e st (.base (.mload a (.int k))) = .ub ∨
        ∃ w, w < 2 ^ k ∧ H.stepInst c I e st (.base (.mload a (.int k))) = .ok [.int k w] st ∧
          r = .ok [.int 256 w] st := by
  intro r hr hr'
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ha
  have hev : evalOp e' (wop ρ a) = (evalOp e a).map norm := evalOp_wide hE hvo
  cases hxa : evalOp e a with
  | none =>
    rw [hxa] at hev
    simp [H.stepInst, hev] at hr
    subst hr
    simp at hr'
  | some x =>
    have hW := W256_of_fits hval (by rw [hbits]) (operand_fits hE hvo ht hxa)
    rw [hxa] at hev
    simp only [Option.map_some] at hev
    have hk' : Ty.value (.int k) = true := by
      rcases hk with hk | rfl
      · simp [Ty.value, widths_narrow hk]
      · decide
    have h256 : Ty.value (.int 256) = true := by decide
    have hxs := hW.isScalar
    simp only [H.stepInst, hev, hxa, norm_isScalar, hxs, ite_true, hk', h256, norm_range] at hr ⊢
    cases hrng : st.range x 32 with
    | none => left; simp [hrng]
    | some rg =>
      cases rg with
      | empty => left; simp [hrng]
      | «at» b o =>
        rcases H.State.load_narrow st b o (narrow_or_one_lt hk) with hn | ⟨w, hw, hl, hl256⟩
        · left; simp [hrng, hn]
        · right
          refine ⟨w, hw, by simp [hrng, hl], ?_⟩
          simp only [hrng, hl256] at hr
          exact hr.symm

/-- A narrow `mload` through an address word, with the output's `i256` one, in place. -/
theorem same_mload_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    (hinj : RInj D ρ) {s : HStmt} {d k : Nat} {a : Operand} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .base (.mload a (.int k))) (ha : opBits D a = some 256) (hk : narrow k = true)
    (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(d, .int 256)], .base (.mload (wop ρ a) (.int 256))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hrel := mload_narrow_rel (c' := c') (c := c) (I := I) ha (.inl hk) hE st
  have hk256 := narrow_lt hk
  have hnorm : H.Val.int 256 = H.Val.int 256 := rfl
  refine load1_sim hinj hsd hdl hdk hρ (i' := .base (.mload (wop ρ a) (.int 256)))
    (by simp) (by simp) (by simp) (stepInst_mload_noexit c' I e' st _ _) ?_ ?_ hE h
  · intro hu
    rw [hsi]
    rcases hrel _ rfl (.inr hu) with hi | ⟨w, -, -, hw⟩
    · exact hi
    · rw [hu] at hw; simp at hw
  · intro vs st₁ hok
    rw [hsi]
    rcases hrel _ rfl (.inl ⟨vs, st₁, hok⟩) with hi | ⟨w, hw, hin, hout⟩
    · exact .inl hi
    · right
      rw [hok] at hout
      simp only [IRes.ok.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      refine ⟨.int k w, .int 256 w, rfl, rfl, hin, ?_, ?_, ?_, ?_⟩
      · simp [norm, narrow_wbits hk]
      · simp [H.Val.fitsIn, hw]
      · simp [H.Val.fitsIn]
        exact lt_of_lt_of_le hw (pow_le_256 hk)
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, newBound_narrow hk hsd, Option.toList_none, List.nil_append] at hp
        exact .inl (filter_ext hsd p hp)

end Fe.Sonatina.Stage3.Place.EvmLeg
