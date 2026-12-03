import Fe.Sonatina.Stage3.Steps.EvmLegNarrow

/-!
# EVM legalization: `sar` of narrow operands (`s3/s7b`)

`d.iK = sar a b` (the amount `a` first, the value `b`, both `K` bits) is, in the output, `t = shl (256 - K) b`,
`u = sar (256 - K) t` (the sign extension of `b`), `r = sar a u` and `d' = and r (2^K - 1)`: the shift of the
sign extension, then the mask.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The signed value of a narrow word is a 128-bit signed integer. -/
theorem signed_range {k y : Nat} (hk : narrow k = true) (hy : y < 2 ^ k) :
    -(2 : Int) ^ 127 ≤ signed k y ∧ signed k y < 2 ^ 127 := by
  obtain ⟨hk1, hk2⟩ := narrow_range hk
  have hP : 2 ^ (k - 1) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hqi : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    have := congrArg (fun n : Nat => (n : Int)) hq
    simpa using this
  have hPi : ((2 ^ (k - 1) : Nat) : Int) ≤ 2 ^ 127 := by exact_mod_cast hP
  have hPi' : ((2 ^ (k - 1) : Nat) : Int) = 2 ^ (k - 1) := by push_cast; rfl
  unfold signed
  split
  · next h =>
    have h' : (y : Int) < 2 ^ (k - 1) := by exact_mod_cast h
    constructor <;> omega
  · next h =>
    have h' : ¬ (y : Int) < 2 ^ (k - 1) := by exact_mod_cast h
    have hy' : (y : Int) < 2 ^ k := by exact_mod_cast hy
    constructor <;> omega

/-- A 256-bit word that is the wrap of a small signed integer reads back as it. -/
theorem signed_wrap256 {z : Int} (h1 : -(2 : Int) ^ 127 ≤ z) (h2 : z < 2 ^ 127) :
    signed 256 (wrap 256 z) = z := by
  have hN : (2 : Int) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    norm_num
  have hH : (2 : Int) ^ 127 = 170141183460469231731687303715884105728 := by norm_num
  have hH' : (2 : Nat) ^ (256 - 1) = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
    norm_num
  unfold signed wrap
  have hnn : 0 ≤ z % (2 : Int) ^ 256 := Int.emod_nonneg _ (by positivity)
  have hcast : (((z % (2 : Int) ^ 256).toNat : Nat) : Int) = z % (2 : Int) ^ 256 := Int.toNat_of_nonneg hnn
  rw [hN] at hnn hcast ⊢
  rw [hH] at h1 h2
  rw [hH']
  by_cases hz : 0 ≤ z
  · have : z % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = z :=
      Int.emod_eq_of_lt hz (by omega)
    have h3 : (z % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat < 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
      rw [this]; omega
    rw [if_pos h3]
    rw [hcast, this]
  · have : z % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
        z + 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      omega
    have h3 : ¬ (z % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat < 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
      rw [this]; omega
    rw [if_neg h3, hcast, this]
    omega

theorem signed_bounds {k y : Nat} (hk1 : 1 ≤ k) (hy : y < 2 ^ k) :
    -(2 : Int) ^ (k - 1) ≤ signed k y ∧ signed k y < 2 ^ (k - 1) ∧
      (signed k y < 0 ↔ ¬ y < 2 ^ (k - 1)) := by
  have hq : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hy' : (y : Int) < 2 ^ k := by exact_mod_cast hy
  unfold signed
  split
  · next h =>
    have h' : (y : Int) < 2 ^ (k - 1) := by exact_mod_cast h
    refine ⟨by omega, by omega, ?_⟩
    constructor <;> intro h2 <;> omega
  · next h =>
    have h' : ¬ (y : Int) < 2 ^ (k - 1) := by exact_mod_cast h
    refine ⟨by omega, by omega, ?_⟩
    constructor <;> intro h2 <;> omega

theorem wrap_neg_one (n : Nat) : wrap n (-1) = 2 ^ n - 1 := by
  have hN : (0 : Int) < 2 ^ n := by positivity
  have h1 : (-1 : Int) % 2 ^ n = 2 ^ n - 1 := by
    have : (-1 : Int) = (2 ^ n - 1) - 2 ^ n := by ring
    rw [this, Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold wrap
  rw [h1]
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : ((2 : Int) ^ n - 1) = (((2 ^ n - 1 : Nat)) : Int) := by
    rw [Nat.cast_sub h2]; push_cast; rfl
  rw [h3, Int.toNat_natCast]

/-- The all-ones word of 256 bits, below `2 ^ k`, is the all-ones word of `k` bits. -/
theorem ones256_mod {k : Nat} (hk : k ≤ 256) : (2 ^ 256 - 1) % 2 ^ k = 2 ^ k - 1 := by
  have h1 := wrap_mod_pow hk (-1)
  rw [wrap_neg_one, wrap_neg_one] at h1
  exact h1

/-- A narrow `sar` is the 256-bit `sar` of the sign extension, masked. -/
theorem sar_widen {k x y : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    BinOp.sar.eval 256 x (wrap 256 (signed k y)) % 2 ^ k = BinOp.sar.eval k x y := by
  obtain ⟨hk1, hk2⟩ := narrow_range hk
  obtain ⟨hs1, hs2⟩ := signed_range hk hy
  obtain ⟨hb1, hb2, hneg⟩ := signed_bounds hk1 hy
  have hsw := signed_wrap256 hs1 hs2
  have hk256 : k ≤ 256 := by omega
  simp only [BinOp.eval, hsw]
  by_cases h256 : x ≥ 256
  · have hxk : x ≥ k := by omega
    rw [if_pos h256, if_pos hxk]
    by_cases hn : signed k y < 0
    · rw [if_pos hn, if_pos hn]; exact ones256_mod hk256
    · rw [if_neg hn, if_neg hn]; simp
  · rw [if_neg h256, wrap_mod_pow hk256]
    by_cases hxk : x ≥ k
    · rw [if_pos hxk]
      have hpx : (2 : Int) ^ (k - 1) ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) (by omega)
      by_cases hn : signed k y < 0
      · rw [if_pos hn, Int.ediv_eq_neg_one_of_neg_of_le hn (by omega), wrap_neg_one]
      · rw [if_neg hn, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
        simp [wrap]
    · rw [if_neg hxk]

theorem WinRun.four_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x₁ x₂ x₃ x₄ : Nat}
    {τ₁ τ₂ τ₃ τ₄ : Ty} {i₁ i₂ i₃ i₄ : HInst} {e e₄ : HEnv}
    (h : WinRun c I [⟨[(x₁, τ₁)], i₁⟩, ⟨[(x₂, τ₂)], i₂⟩, ⟨[(x₃, τ₃)], i₃⟩, ⟨[(x₄, τ₄)], i₄⟩] e st e₄) :
    ∃ v₁ v₂ v₃ v₄, H.stepInst c I e st i₁ = .ok [v₁] st ∧ v₁.fitsIn c.structs τ₁ = true ∧
      H.stepInst c I (e.insert x₁ v₁) st i₂ = .ok [v₂] st ∧ v₂.fitsIn c.structs τ₂ = true ∧
      H.stepInst c I ((e.insert x₁ v₁).insert x₂ v₂) st i₃ = .ok [v₃] st ∧
      v₃.fitsIn c.structs τ₃ = true ∧
      H.stepInst c I (((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃) st i₄ = .ok [v₄] st ∧
      v₄.fitsIn c.structs τ₄ = true ∧
      e₄ = (((e.insert x₁ v₁).insert x₂ v₂).insert x₃ v₃).insert x₄ v₄ := by
  cases h with
  | cons x τ i v hs hf hr =>
    obtain ⟨v₂, v₃, v₄, hs₂, hf₂, hs₃, hf₃, hs₄, hf₄, rfl⟩ := WinRun.three_inv hr
    exact ⟨v, v₂, v₃, v₄, hs, hf, hs₂, hf₂, hs₃, hf₃, hs₄, hf₄, rfl⟩

theorem stepInst_bin_ok_ops {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    {A B : Operand} {vs : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st (.base (.bin op A B)) = .ok vs st') :
    ∃ x y, evalOp e A = some x ∧ evalOp e B = some y := by
  simp only [H.stepInst] at h
  cases ha : evalOp e A with
  | none => simp [ha] at h
  | some x =>
    cases hb : evalOp e B with
    | none => simp only [ha, hb] at h; split at h <;> simp at h
    | some y => exact ⟨x, y, rfl, rfl⟩

/-- `d.iK = sar a b`, both operands `K` bits: the shift of the sign extension, masked. -/
theorem sarN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d t u r d' k : Nat} {a b : Operand} (hsd : s.dsts = [(d, .int k)])
    (hsi : s.inst = .base (.bin .sar a b)) (ha : opBits D a = some k) (hb : opBits D b = some k)
    (hk : narrow k = true) (hdl : D.lookup d = some (.int k)) (hdk : d ∈ D.map (·.1))
    (hρ : ρ d = d') (ht : ∀ x ∈ D.map (·.1), ρ x ≠ t) (hu : ∀ x ∈ D.map (·.1), ρ x ≠ u)
    (hr : ∀ x ∈ D.map (·.1), ρ x ≠ r) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd) {rest' : List HStmt}
    {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ b))⟩ ::
        ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩ ::
        ⟨[(r, .int 256)], .base (.bin .sar (wop ρ a) (.var u))⟩ ::
        [⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
  refine winN_sim1 hsd (newBound_narrow hk hsd) ?_ hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact winStmt_bin c' I _ _ _ _ _
  · intro e'₂ hrun
    obtain ⟨v₁, v₂, v₃, v₄, hs1, hf1, hs2, hf2, hs3, hf3, hs4, hf4, rfl⟩ := WinRun.four_inv hrun
    obtain ⟨-, wbv, -, hwbv⟩ := stepInst_bin_ok_ops hs1
    obtain ⟨wav, -, hwav, -⟩ := stepInst_bin_ok_ops hs3
    have hwav' : evalOp e' (wop ρ a) = some wav := by
      rwa [evalOp_wop_insert_tmp hva hu, evalOp_wop_insert_tmp hva ht] at hwav
    cases hxa : evalOp e a with
    | none => rw [evalOp_wide hE hva, hxa] at hwav'; simp at hwav'
    | some va =>
      cases hxb : evalOp e b with
      | none => rw [evalOp_wide hE hvb, hxb] at hwbv; simp at hwbv
      | some vb =>
        obtain ⟨x, rfl, hx, hwa⟩ := narrow_wide hE ha hk hxa
        obtain ⟨y, rfl, hy, hwb⟩ := narrow_wide hE hb hk hxb
        rw [step_bin_words (by rfl) (evalOp_imm e' 256 _) hwb, shl_top hk hy] at hs1
        simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs1
        subst hs1
        have hw : evalOp (e'.insert t (.int 256 (y * 2 ^ (256 - k)))) (.var t) =
            some (.int 256 (y * 2 ^ (256 - k))) := by simp [H.evalOp, Cfg.insert_get]
        rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw, sar_top hk hy] at hs2
        simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs2
        subst hs2
        have hwa' : evalOp ((e'.insert t (.int 256 (y * 2 ^ (256 - k)))).insert u
            (.int 256 (wrap 256 (signed k y)))) (wop ρ a) = some (.int 256 x) := by
          rw [evalOp_wop_insert_tmp hva hu, evalOp_wop_insert_tmp hva ht]; exact hwa
        have hwu : evalOp ((e'.insert t (.int 256 (y * 2 ^ (256 - k)))).insert u
            (.int 256 (wrap 256 (signed k y)))) (.var u) =
            some (.int 256 (wrap 256 (signed k y))) := by
          simp [H.evalOp, Cfg.insert_get]
        rw [step_bin_words (by rfl) hwa' hwu] at hs3
        simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs3
        subst hs3
        have hwr : evalOp (((e'.insert t (.int 256 (y * 2 ^ (256 - k)))).insert u
            (.int 256 (wrap 256 (signed k y)))).insert r
            (.int 256 (BinOp.sar.eval 256 x (wrap 256 (signed k y))))) (.var r) =
            some (.int 256 (BinOp.sar.eval 256 x (wrap 256 (signed k y)))) := by
          simp [H.evalOp, Cfg.insert_get]
        rw [and_out (c := c') (I := I) (st := st) hk hwr (Or.inl ⟨_, rfl⟩)] at hs4
        simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs4
        subst hs4
        have hmod : BinOp.sar.eval 256 x (wrap 256 (signed k y)) % 2 ^ k = BinOp.sar.eval k x y :=
          sar_widen hk hx hy
        have hlt : BinOp.sar.eval k x y < 2 ^ k := by
          rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
        have hfit : (H.Val.int k (BinOp.sar.eval k x y)).fitsIn c.structs (.int k) = true := by
          simp [H.Val.fitsIn, hlt]
        have hin : H.stepInst c I e st s.inst = .ok [.int k (BinOp.sar.eval k x y)] st := by
          rw [hsi]
          simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits]
        have hv4 : st.word (H.Val.int 256 (BinOp.sar.eval 256 x (wrap 256 (signed k y)))) % 2 ^ k =
            BinOp.sar.eval k x y := by
          simpa [H.State.word, H.Val.word] using hmod
        rw [hv4]
        refine ⟨.int k (BinOp.sar.eval k x y), hin, hfit, _, rfl, ?_⟩
        exact (((hE.insert_tmp ht _).insert_tmp hu _).insert_tmp hr _).insert_eq hinj hdl hfit hρ hdk
          (by simp [norm, narrow_wbits hk])

end Fe.Sonatina.Stage3.Place.EvmLeg
