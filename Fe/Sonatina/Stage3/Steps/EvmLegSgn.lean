import Fe.Sonatina.Stage3.Steps.EvmLegScmp
import Fe.Sonatina.Stage3.Steps.EvmLegDiv

/-!
# EVM legalization: signed overflow and `evm_sdivo` of narrow operands (`s3/s7c`), numbers

The facts about two's complement words the windows of `saddo`, `ssubo` and `evm_sdivo` use: the wrap of a
sum of signed values is the sum of the wraps, a word that reads back as the signed integer it wraps iff
the integer fits, and the flag `ne` of the sign extension of the low bits and the full sum is the input's
`!fitsSigned`.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem wrap_cast (n : Nat) (a : Int) : ((wrap n a : Nat) : Int) = a % 2 ^ n := by
  unfold wrap
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem wrap_congr {n : Nat} {a b : Int} (h : a % 2 ^ n = b % 2 ^ n) : wrap n a = wrap n b := by
  unfold wrap
  rw [h]

theorem wrap_cast_add (n : Nat) (a b : Int) :
    wrap n (((wrap n a : Nat) : Int) + ((wrap n b : Nat) : Int)) = wrap n (a + b) := by
  apply wrap_congr
  rw [wrap_cast, wrap_cast]
  exact (Int.add_emod a b _).symm

theorem wrap_cast_sub (n : Nat) (a b : Int) :
    wrap n (((wrap n a : Nat) : Int) - ((wrap n b : Nat) : Int)) = wrap n (a - b) := by
  apply wrap_congr
  rw [wrap_cast, wrap_cast]
  exact (Int.sub_emod a b _).symm

theorem signed_emod {k x : Nat} : signed k x % 2 ^ k = (x : Int) % 2 ^ k := by
  unfold signed
  split
  · rfl
  · exact Int.sub_emod_right _ _

/-- A 256-bit word that is the wrap of an integer in the signed range reads back as it. -/
theorem signed_wrap256_wide {z : Int} (h1 : -(2 : Int) ^ 255 ≤ z) (h2 : z < 2 ^ 255) :
    signed 256 (wrap 256 z) = z := by
  have hN : (2 : Int) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    norm_num
  have hH : (2 : Int) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
    norm_num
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

/-- An integer that fits `k` signed bits reads back from its wrap. -/
theorem signed_wrap_of_fits {k : Nat} (hk : 1 ≤ k) {z : Int} (h : fitsSigned k z = true) :
    signed k (wrap k z) = z := by
  have hq : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hnn : 0 ≤ z % (2 : Int) ^ k := Int.emod_nonneg _ (by positivity)
  have hcast : (((z % (2 : Int) ^ k).toNat : Nat) : Int) = z % (2 : Int) ^ k := Int.toNat_of_nonneg hnn
  have hP : ((2 ^ (k - 1) : Nat) : Int) = 2 ^ (k - 1) := by push_cast; rfl
  unfold signed wrap
  by_cases hz : 0 ≤ z
  · have hm : z % (2 : Int) ^ k = z := Int.emod_eq_of_lt hz (by omega)
    have h3 : (z % (2 : Int) ^ k).toNat < 2 ^ (k - 1) := by
      have : (((z % (2 : Int) ^ k).toNat : Nat) : Int) < ((2 ^ (k - 1) : Nat) : Int) := by
        rw [hcast, hm, hP]; omega
      exact_mod_cast this
    rw [if_pos h3, hcast, hm]
  · have hm : z % (2 : Int) ^ k = z + 2 ^ k := by
      have h5 := Int.add_mul_emod_self_right z 1 (2 ^ k)
      rw [one_mul] at h5
      rw [← h5]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h3 : ¬ (z % (2 : Int) ^ k).toNat < 2 ^ (k - 1) := by
      intro hlt
      have : (((z % (2 : Int) ^ k).toNat : Nat) : Int) < ((2 ^ (k - 1) : Nat) : Int) := by exact_mod_cast hlt
      rw [hcast, hm, hP] at this
      omega
    rw [if_neg h3, hcast, hm]
    omega

/-- The sign extension of the low `k` bits of the sum differs from the sum exactly when the sum does not
    fit `k` signed bits. -/
theorem sext_wrap_iff {k : Nat} (hk : narrow k = true) {z : Int} (h1 : -(2 : Int) ^ 128 ≤ z)
    (h2 : z < 2 ^ 128) :
    wrap 256 (signed k (wrap k z)) = wrap 256 z ↔ fitsSigned k z = true := by
  obtain ⟨hk1, hk2⟩ := narrow_range hk
  constructor
  · intro heq
    have hw : wrap k z < 2 ^ k := Fe.Sonatina.Cfg.AdceH.wrap_lt k z
    obtain ⟨hb1, hb2, -⟩ := signed_bounds hk1 hw
    have hp : (2 : Int) ^ (k - 1) ≤ 2 ^ 127 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : (2 : Int) ^ 127 ≤ 2 ^ 255 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq' : (2 : Int) ^ 128 ≤ 2 ^ 255 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : signed k (wrap k z) = z := by
      have := congrArg (signed 256) heq
      rwa [signed_wrap256_wide (by omega) (by omega), signed_wrap256_wide (by omega) (by omega)] at this
    rw [hs] at hb1 hb2
    simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb1, hb2⟩
  · intro h
    rw [signed_wrap_of_fits hk1 h]

/-- The signed sum or difference of two narrow words. -/
def sz (add : Bool) (k x y : Nat) : Int :=
  if add then signed k x + signed k y else signed k x - signed k y

theorem sz_range {add : Bool} {k x y : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    -(2 : Int) ^ 128 ≤ sz add k x y ∧ sz add k x y < 2 ^ 128 := by
  obtain ⟨hx1, hx2⟩ := signed_range hk hx
  obtain ⟨hy1, hy2⟩ := signed_range hk hy
  have h : (2 : Int) ^ 128 = 2 * 2 ^ 127 := by norm_num
  unfold sz
  cases add <;> simp only [Bool.false_eq_true, ↓reduceIte, if_true] <;> constructor <;> omega

/-- The 256-bit `add` or `sub` of the sign extensions is the wrap of the signed sum. -/
theorem sov_word {add : Bool} {sx sy : Int} :
    (if add then BinOp.add else BinOp.sub).eval 256 (wrap 256 sx) (wrap 256 sy) =
      wrap 256 (if add then sx + sy else sx - sy) := by
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte, BinOp.eval]
    exact wrap_cast_sub 256 sx sy
  · simp only [if_true, BinOp.eval]
    exact wrap_cast_add 256 sx sy

theorem sov_word' {add : Bool} {k x y : Nat} :
    (if add then BinOp.add else BinOp.sub).eval 256 (wrap 256 (signed k x)) (wrap 256 (signed k y)) =
      wrap 256 (sz add k x y) := sov_word

/-- The low `k` bits of that word. -/
theorem sov_mask {k : Nat} (hk : narrow k = true) (z : Int) :
    BinOp.and.eval 256 (wrap 256 z) (2 ^ k - 1) = wrap k z := by
  simp only [BinOp.eval]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact wrap_mod_pow (narrow_lt hk).le _

/-- The input's flag and result: `OvfOp.eval` of `saddo`, `ssubo` is the wrap and the fit of the signed
    sum, and the sum `binVal` gives is the wrap of the words' sum, the same. -/
theorem sov_src {add : Bool} {k x y : Nat} :
    (if add then OvfOp.saddo else OvfOp.ssubo).eval k x y =
      (wrap k (sz add k x y), !fitsSigned k (sz add k x y)) := by
  cases add <;> simp [OvfOp.eval, sz]

theorem sov_binval {add : Bool} {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (if add then BinOp.add else BinOp.sub).eval k x y = wrap k (sz add k x y) := by
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte, BinOp.eval, sz]
    apply wrap_congr
    rw [Int.sub_emod (signed k x), signed_emod, signed_emod, ← Int.sub_emod]
  · simp only [if_true, BinOp.eval, sz]
    apply wrap_congr
    rw [Int.add_emod (signed k x), signed_emod, signed_emod, ← Int.add_emod]

/-- The input's `saddo` or `ssubo` of two narrow words. -/
theorem stepInst_sov_src {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {add : Bool}
    {a b : Operand} {k x y : Nat} (hxa : evalOp e a = some (.int k x)) (hxb : evalOp e b = some (.int k y))
    (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    H.stepInst c I e st (.base (.ovf (if add then .saddo else .ssubo) a b)) =
      .ok [.int k (wrap k (sz add k x y)),
        .int 1 (if (!fitsSigned k (sz add k x y)) = true then 1 else 0)] st := by
  have h1 := sov_binval (add := add) hx hy
  have h2 := sov_src (add := add) (k := k) (x := x) (y := y)
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, H.binVal,
      BinOp.generic, h1, h2]
  · simp only [if_true] at h1 h2 ⊢
    simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, H.binVal,
      BinOp.generic, h1, h2]

/-- One sign extension of a narrow word runs to its word. -/
theorem sext1_run {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {k t u x : Nat} {A : Operand}
    {e e₂ : HEnv} (hk : narrow k = true) (hx : x < 2 ^ k) (hA : evalOp e A = some (.int 256 x))
    (hr : WinRun c I (sextWin k A t u) e st e₂) :
    e₂ = (e.insert t (.int 256 (x * 2 ^ (256 - k)))).insert u (.int 256 (wrap 256 (signed k x))) := by
  simp only [sextWin, List.cons_append, List.nil_append] at hr
  obtain ⟨v₁, v₂, s1, -, s2, -, rfl⟩ := WinRun.two_inv hr
  rw [step_bin_words (by rfl) (evalOp_imm e 256 _) hA, shl_top hk hx] at s1
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s1
  subst s1
  have hw1 : evalOp (e.insert t (.int 256 (x * 2 ^ (256 - k)))) (.var t) =
      some (.int 256 (x * 2 ^ (256 - k))) := evalOp_var_insert rfl
  rw [step_bin_words (by rfl) (evalOp_imm _ 256 _) hw1, sar_top hk hx] at s2
  simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s2
  subst s2
  rfl

/-- `(d.iK, f.i1) = saddo/ssubo a b` at a narrow width, and its window of nine statements. -/
theorem sovfN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {add : Bool} {d f k t₁ u₁ t₂ u₂ s' r t₃ u₃ f' : Nat} {a b : Operand}
    (hsd : s.dsts = [(d, .int k), (f, .int 1)])
    (hsi : s.inst = .base (.ovf (if add then .saddo else .ssubo) a b))
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (hdl₁ : D.lookup d = some (.int k)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = r) (hρ₂ : ρ f = f')
    (hnd : [t₁, u₁, t₂, u₂, s', r, t₃, u₃, f'].Nodup)
    (ht1 : ∀ x ∈ D.map (·.1), ρ x ≠ t₁) (hu1 : ∀ x ∈ D.map (·.1), ρ x ≠ u₁)
    (ht2 : ∀ x ∈ D.map (·.1), ρ x ≠ t₂) (hu2 : ∀ x ∈ D.map (·.1), ρ x ≠ u₂)
    (hs : ∀ x ∈ D.map (·.1), ρ x ≠ s') (ht3 : ∀ x ∈ D.map (·.1), ρ x ≠ t₃)
    (hu3 : ∀ x ∈ D.map (·.1), ρ x ≠ u₃)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var s') (.imm 256 (2 ^ k - 1)))⟩] ++
        sextWin k (.var r) t₃ u₃ ++
        [⟨[(f', .int 1)], .base (.cmp .ne (.var u₃) (.var s'))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, n18, n19⟩, ⟨n23, n24, n25, n26, n27, n28, n29⟩,
    ⟨n34, n35, n36, n37, n38, n39⟩, ⟨n45, n46, n47, n48, n49⟩, ⟨n56, n57, n58, n59⟩,
    ⟨n67, n68, n69⟩, ⟨n78, n79⟩, n89⟩ := hnd
  have hbop : (if add then BinOp.add else BinOp.sub).generic = false := by cases add <;> rfl
  refine winN_sim2 hinj hsd (newBound_two hsd) ?_ hE hB ?_ h
  · intro w hw
    simp only [sextWin, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact winStmt_bin c' I _ _ _ _ _
      | exact winStmt_cmp c' I _ _ _ _ _
  · intro e'₁ hrun
    obtain ⟨e'₈, hX, hF⟩ := WinRun.append_inv hrun
    obtain ⟨e'₆, hY, hW3⟩ := WinRun.append_inv hX
    obtain ⟨e'₄, hZ, hSR⟩ := WinRun.append_inv hY
    obtain ⟨x, y, hxa, hxb, hx, hy, he₄⟩ := scmp_pre (c' := c') (I := I) hE ha hb hk ht1 hu1 hZ
    subst he₄
    obtain ⟨v₅, v₆, s5, -, s6, -, rfl⟩ := WinRun.two_inv hSR
    -- the operands of the sum: the two sign extensions
    have hu1v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₁) = some (.int 256 (wrap 256 (signed k x))) := by
      rw [evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hu2v : evalOp ((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))) (.var u₂) = some (.int 256 (wrap 256 (signed k y))) :=
      evalOp_var_insert rfl
    rw [step_bin_words hbop hu1v hu2v, sov_word'] at s5
    simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s5
    subst s5
    have hS : evalOp (((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))).insert s' (.int 256 (wrap 256 (sz add k x y)))) (.var s') =
        some (.int 256 (wrap 256 (sz add k x y))) := evalOp_var_insert rfl
    rw [and_out hk hS (Or.inl ⟨_, rfl⟩)] at s6
    simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.State.word, H.Val.word] at s6
    rw [wrap_mod_pow (narrow_lt hk).le] at s6
    subst s6
    -- the sign extension of the low bits
    have hR : wrap k (sz add k x y) < 2 ^ k := Fe.Sonatina.Cfg.AdceH.wrap_lt k _
    have hRv : evalOp ((((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))).insert s' (.int 256 (wrap 256 (sz add k x y)))).insert r
        (.int 256 (wrap k (sz add k x y)))) (.var r) = some (.int 256 (wrap k (sz add k x y))) :=
      evalOp_var_insert rfl
    have he₈ := sext1_run hk hR hRv hW3
    subst he₈
    obtain ⟨v, hs7, hf7, rfl⟩ := WinRun.single_inv hF
    have hU : evalOp ((((((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))).insert s' (.int 256 (wrap 256 (sz add k x y)))).insert r
        (.int 256 (wrap k (sz add k x y)))).insert t₃
        (.int 256 (wrap k (sz add k x y) * 2 ^ (256 - k)))).insert u₃
        (.int 256 (wrap 256 (signed k (wrap k (sz add k x y)))))) (.var u₃) =
        some (.int 256 (wrap 256 (signed k (wrap k (sz add k x y))))) := evalOp_var_insert rfl
    have hSv : evalOp ((((((((e'.insert t₁ (.int 256 (x * 2 ^ (256 - k)))).insert u₁
        (.int 256 (wrap 256 (signed k x)))).insert t₂ (.int 256 (y * 2 ^ (256 - k)))).insert u₂
        (.int 256 (wrap 256 (signed k y)))).insert s' (.int 256 (wrap 256 (sz add k x y)))).insert r
        (.int 256 (wrap k (sz add k x y)))).insert t₃
        (.int 256 (wrap k (sz add k x y) * 2 ^ (256 - k)))).insert u₃
        (.int 256 (wrap 256 (signed k (wrap k (sz add k x y)))))) (.var s') =
        some (.int 256 (wrap 256 (sz add k x y))) := by
      rw [evalOp_var_insert_ne n58, evalOp_var_insert_ne n57, evalOp_var_insert_ne n56]
      exact evalOp_var_insert rfl
    obtain ⟨hz1, hz2⟩ := sz_range (add := add) hk hx hy
    have hiff := sext_wrap_iff hk hz1 hz2
    have hv : v = .int 1 (if (!fitsSigned k (sz add k x y)) = true then 1 else 0) := by
      rw [cmp_gen hU hSv rfl rfl rfl] at hs7
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at hs7
      rw [← hs7]
      by_cases hf : fitsSigned k (sz add k x y) = true
      · simp [H.Val.bits, H.State.word, H.Val.word, CmpOp.eval, hiff.mpr hf, hf]
      · have hn : ¬ wrap 256 (signed k (wrap k (sz add k x y))) = wrap 256 (sz add k x y) :=
          fun hh => hf (hiff.mp hh)
        simp [H.Val.bits, H.State.word, H.Val.word, CmpOp.eval, hn, hf]
    subst hv
    have hfit : (H.Val.int k (wrap k (sz add k x y))).fitsIn c.structs (.int k) = true := by
      simp [H.Val.fitsIn, hR]
    refine ⟨.int k (wrap k (sz add k x y)),
      .int 1 (if (!fitsSigned k (sz add k x y)) = true then 1 else 0), ?_, hfit, fits_flag _, ?_⟩
    · rw [hsi]; exact stepInst_sov_src hxa hxb hx hy
    · exact (((((((((hE.insert_tmp ht1 _).insert_tmp hu1 _).insert_tmp ht2 _).insert_tmp hu2 _).insert_tmp
        hs _).insert_eq hinj hdl₁ hfit hρ₁ hdk₁ (by simp [norm, narrow_wbits hk])).insert_tmp ht3 _).insert_tmp
        hu3 _).insert_eq hinj hdl₂ (fits_flag _) hρ₂ hdk₂ (norm_flag _).symm)

/-! ## 256-bit signed overflow: the signs of the operands and the result -/

def negW (w : Nat) : Bool := decide (2 ^ 255 ≤ w)

theorem slt_zero {w : Nat} (hw : w < 2 ^ 256) : CmpOp.slt.eval 256 w 0 = negW w := by
  have h : (2:Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by norm_num
  have h' : (2:Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  rw [h] at hw
  simp only [CmpOp.eval, negW, signed, h']
  by_cases h1 : w < 57896044618658097711785492504343953926634992332820282019728792003956564819968
  · simp [h1]; omega
  · simp [h1]; omega


theorem sov256_add {wx wy : Nat} (hx : wx < 2 ^ 256) (hy : wy < 2 ^ 256) :
    ((negW wx == negW wy) && (negW ((wx + wy) % 2 ^ 256) != negW wx)) =
      !fitsSigned 256 (signed 256 wx + signed 256 wy) := by
  have h : (2:Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by norm_num
  have h' : (2:Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  have h'' : (2:Int) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  have h2 : (2:Int) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by norm_num
  have h3 : (2:Int) ^ (256 - 1) = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  rw [h] at hx hy ⊢
  rw [Bool.eq_iff_iff]
  simp only [negW, fitsSigned, signed, h', h'', h2, h3, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', not_and, not_lt, not_le]
  split_ifs
  all_goals omega

theorem sov256_sub {wx wy : Nat} (hx : wx < 2 ^ 256) (hy : wy < 2 ^ 256) :
    ((negW wx != negW wy) && (negW ((wx + (2 ^ 256 - wy)) % 2 ^ 256) != negW wx)) =
      !fitsSigned 256 (signed 256 wx - signed 256 wy) := by
  have h : (2:Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by norm_num
  have h' : (2:Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  have h'' : (2:Int) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  have h2 : (2:Int) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by norm_num
  have h3 : (2:Int) ^ (256 - 1) = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by norm_num
  rw [h] at hx hy ⊢
  rw [Bool.eq_iff_iff]
  simp only [negW, fitsSigned, signed, h', h'', h2, h3, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', not_and, not_lt, not_le]
  split_ifs
  all_goals omega


/-- The word of a difference `binVal` gives of two 256-bit values: the difference of the words. -/
theorem binVal_sub_word {st : H.State} {x y s : H.Val} (hx : W256 x) (hy : W256 y)
    (h : H.binVal st .sub x y = some s) :
    st.word s = (st.word x + (2 ^ 256 - st.word y)) % 2 ^ 256 := by
  have hg : BinOp.sub.generic = false := rfl
  rcases hx with ⟨a, rfl, ha⟩ | ⟨b₁, o₁, rfl, ho₁⟩ <;> rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [BinOp.eval, H.State.word, H.Val.word, wrap]
    omega
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, ptrBin, Option.getD_none, Option.some.injEq] at h
    subst h
    simp only [BinOp.eval, H.State.word, H.Val.word, wrap]
    omega
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, ptrBin, Option.getD_some, Option.some.injEq] at h
    subst h
    simp only [H.State.word, H.Val.word]
    omega
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [BinOp.eval, H.State.word, H.Val.word, wrap]
    omega

theorem step_bin_bits {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    {a b : Operand} {bits x y : Nat} (hgen : op.generic = false) (ha : evalOp e a = some (.int bits x))
    (hb : evalOp e b = some (.int bits y)) :
    H.stepInst c I e st (.base (.bin op a b)) = .ok [.int bits (op.eval bits x y)] st := by
  simp [H.stepInst, ha, hb, H.Val.isScalar, H.binVal, hgen, H.Val.bits]

theorem WinRun.cons_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x : Nat} {τ : Ty} {i : HInst}
    {ws : List HStmt} {e e₂ : HEnv} (h : WinRun c I (⟨[(x, τ)], i⟩ :: ws) e st e₂) :
    ∃ v, H.stepInst c I e st i = .ok [v] st ∧ v.fitsIn c.structs τ = true ∧
      WinRun c I ws (e.insert x v) st e₂ := by
  cases h with
  | cons x τ i v hs hf hr => exact ⟨v, hs, hf, hr⟩

/-- `stepInst` of `saddo` or `ssubo` on scalars whose sum or difference `binVal` gives. -/
theorem ovfStepS (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (add : Bool) (a b : Operand)
    (x y s : H.Val) (hx : evalOp e a = some x) (hy : evalOp e b = some y) (hxs : x.isScalar = true)
    (hys : y.isScalar = true) (h : H.binVal st (if add then .add else .sub) x y = some s) :
    H.stepInst c I e st (.base (.ovf (if add then .saddo else .ssubo) a b)) =
      .ok [s, .int 1 (if ((if add then OvfOp.saddo else OvfOp.ssubo).eval x.bits (st.word x)
        (st.word y)).2 then 1 else 0)] st := by
  have hb : x.bits = y.bits := by
    by_contra hne
    have : (x.bits != y.bits) = true := by simpa using hne
    simp [H.binVal, this] at h
  cases add <;>
    simp_all [H.stepInst]

/-- The `and` of the two flags of the window is the input's flag. -/
theorem sov256_out {add : Bool} {nx ny nr fits : Bool}
    (hkey : ((if add then (nx == ny) else (nx != ny)) && (nr != nx)) = !fits) :
    BinOp.and.eval 1
      (if (CmpOp.eval (if add then .eq else .ne) 1 (if nx then 1 else 0) (if ny then 1 else 0)) = true
        then 1 else 0)
      (if (CmpOp.ne.eval 1 (if nr then 1 else 0) (if nx then 1 else 0)) = true then 1 else 0) =
      if (!fits) = true then 1 else 0 := by
  cases add <;> cases nx <;> cases ny <;> cases nr <;> cases fits <;>
    simp_all [CmpOp.eval, BinOp.eval]

/-- `(d.i256, f.i1) = saddo/ssubo a b` at 256 bits, and its window of seven statements. -/
theorem sovf_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {add : Bool} {d f s' sa sb sr e₀ n f' : Nat} {a b : Operand}
    (hsd : s.dsts = [(d, .int 256), (f, .int 1)])
    (hsi : s.inst = .base (.ovf (if add then .saddo else .ssubo) a b))
    (ha : opBits D a = some 256) (hb : opBits D b = some 256) (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int 256)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = s') (hρ₂ : ρ f = f')
    (hnd : [s', sa, sb, sr, e₀, n, f'].Nodup)
    (hsa : ∀ x ∈ D.map (·.1), ρ x ≠ sa) (hsb : ∀ x ∈ D.map (·.1), ρ x ≠ sb)
    (hsr : ∀ x ∈ D.map (·.1), ρ x ≠ sr) (he₀ : ∀ x ∈ D.map (·.1), ρ x ≠ e₀)
    (hn : ∀ x ∈ D.map (·.1), ρ x ≠ n)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ([⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩,
        ⟨[(sa, .int 1)], .base (.cmp .slt (wop ρ a) (.imm 256 0))⟩,
        ⟨[(sb, .int 1)], .base (.cmp .slt (wop ρ b) (.imm 256 0))⟩,
        ⟨[(sr, .int 1)], .base (.cmp .slt (.var s') (.imm 256 0))⟩,
        ⟨[(e₀, .int 1)], .base (.cmp (if add then .eq else .ne) (.var sa) (.var sb))⟩,
        ⟨[(n, .int 1)], .base (.cmp .ne (.var sr) (.var sa))⟩,
        ⟨[(f', .int 1)], .base (.bin .and (.var e₀) (.var n))⟩] ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩, ⟨n34, n35, n36, n37⟩,
    ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩ := hnd
  have hbop : (if add then BinOp.add else BinOp.sub).generic = false := by cases add <;> rfl
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
  refine winN_sim2 hinj hsd (newBound_two hsd) ?_ hE hB ?_ h
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact winStmt_bin c' I _ _ _ _ _
      | exact winStmt_cmp c' I _ _ _ _ _
  · intro e'₁ hrun
    obtain ⟨v₁, s1, -, r1⟩ := WinRun.cons_inv hrun
    obtain ⟨xv, yv, sv, hxe, hye, hx, hy, hxo, hyo, hbin, hv₁, -⟩ := bin_out hE ha hb s1
    have hv₁' : sv = v₁ := by simpa using hv₁.symm
    subst hv₁'
    obtain ⟨v₂, s2, -, r2⟩ := WinRun.cons_inv r1
    obtain ⟨v₃, s3, -, r3⟩ := WinRun.cons_inv r2
    obtain ⟨v₄, s4, -, r4⟩ := WinRun.cons_inv r3
    obtain ⟨v₅, s5, -, r5⟩ := WinRun.cons_inv r4
    obtain ⟨v₆, s6, -, r6⟩ := WinRun.cons_inv r5
    obtain ⟨v₇, s7, -, r7⟩ := WinRun.cons_inv r6
    cases r7
    have hlx := hx.lt (st := st)
    have hly := hy.lt (st := st)
    -- the sum and its word
    obtain ⟨hs, hsw⟩ : W256 sv ∧ st.word sv =
        if add then (st.word xv + st.word yv) % 2 ^ 256 else
          (st.word xv + (2 ^ 256 - st.word yv)) % 2 ^ 256 := by
      cases add
      · exact ⟨(binVal_sum (Or.inr rfl) hx hy hbin).1, binVal_sub_word hx hy hbin⟩
      · exact ⟨(binVal_sum (Or.inl rfl) hx hy hbin).1, (binVal_sum (Or.inl rfl) hx hy hbin).2 rfl⟩
    -- the signs
    have h0 : ∀ e₁ : HEnv, evalOp e₁ (.imm 256 0) = some (.int 256 0) := fun _ => rfl
    have hA₁ : evalOp (e'.insert s' sv) (wop ρ a) = some xv := by
      rw [evalOp_wop_insert hinj hva had hdk₁ hρ₁]; exact hxo
    have hB₁ : evalOp (e'.insert s' sv) (wop ρ b) = some yv := by
      rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁]; exact hyo
    have hv₂ : v₂ = .int 1 (if negW (st.word xv) = true then 1 else 0) := by
      rw [cmp_gen hA₁ (h0 _) hx.isScalar rfl (by rw [hx.bits]; rfl)] at s2
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s2
      rw [← s2]
      have hw0 : st.word (H.Val.int 256 0) = 0 := rfl
      simp only [hx.bits, hw0, slt_zero hlx]
    subst hv₂
    have hA₂ : evalOp ((e'.insert s' sv).insert sa (.int 1 (if negW (st.word xv) = true then 1 else 0)))
        (wop ρ b) = some yv := by
      rw [evalOp_wop_insert_tmp hvb hsa]; exact hB₁
    have hv₃ : v₃ = .int 1 (if negW (st.word yv) = true then 1 else 0) := by
      rw [cmp_gen hA₂ (h0 _) hy.isScalar rfl (by rw [hy.bits]; rfl)] at s3
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s3
      rw [← s3]
      have hw0 : st.word (H.Val.int 256 0) = 0 := rfl
      simp only [hy.bits, hw0, slt_zero hly]
    subst hv₃
    have hS₃ : evalOp (((e'.insert s' sv).insert sa (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert
        sb (.int 1 (if negW (st.word yv) = true then 1 else 0))) (.var s') = some sv := by
      rw [evalOp_var_insert_ne n13, evalOp_var_insert_ne n12]
      exact evalOp_var_insert rfl
    have hv₄ : v₄ = .int 1 (if negW (st.word sv) = true then 1 else 0) := by
      rw [cmp_gen hS₃ (h0 _) hs.isScalar rfl (by rw [hs.bits]; rfl)] at s4
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s4
      rw [← s4]
      have hw0 : st.word (H.Val.int 256 0) = 0 := rfl
      simp only [hs.bits, hw0, slt_zero (hs.lt (st := st))]
    subst hv₄
    have hSa : evalOp ((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))) (.var sa) =
        some (.int 1 (if negW (st.word xv) = true then 1 else 0)) := by
      rw [evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hSb : evalOp ((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))) (.var sb) =
        some (.int 1 (if negW (st.word yv) = true then 1 else 0)) := by
      rw [evalOp_var_insert_ne n34]
      exact evalOp_var_insert rfl
    have hv₅ : v₅ = .int 1 (if CmpOp.eval (if add then .eq else .ne) 1
        (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
        then 1 else 0) := by
      rw [cmp_gen hSa hSb rfl rfl rfl] at s5
      have hw1 : ∀ x, st.word (H.Val.int 1 x) = x := fun _ => rfl
      simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.Val.bits, hw1] at s5
      rw [← s5]
    subst hv₅
    have hSr : evalOp (((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))).insert e₀
        (.int 1 (if CmpOp.eval (if add then .eq else .ne) 1
          (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
          then 1 else 0))) (.var sr) = some (.int 1 (if negW (st.word sv) = true then 1 else 0)) := by
      rw [evalOp_var_insert_ne n45]
      exact evalOp_var_insert rfl
    have hSa' : evalOp (((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))).insert e₀
        (.int 1 (if CmpOp.eval (if add then .eq else .ne) 1
          (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
          then 1 else 0))) (.var sa) = some (.int 1 (if negW (st.word xv) = true then 1 else 0)) := by
      rw [evalOp_var_insert_ne n25, evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hv₆ : v₆ = .int 1 (if CmpOp.ne.eval 1 (if negW (st.word sv) = true then 1 else 0)
        (if negW (st.word xv) = true then 1 else 0) = true then 1 else 0) := by
      rw [cmp_gen hSr hSa' rfl rfl rfl] at s6
      have hw1 : ∀ x, st.word (H.Val.int 1 x) = x := fun _ => rfl
      simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.Val.bits, hw1] at s6
      rw [← s6]
    subst hv₆
    have hE₀ : evalOp ((((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))).insert e₀
        (.int 1 (if CmpOp.eval (if add then .eq else .ne) 1
          (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
          then 1 else 0))).insert n
        (.int 1 (if CmpOp.ne.eval 1 (if negW (st.word sv) = true then 1 else 0)
          (if negW (st.word xv) = true then 1 else 0) = true then 1 else 0))) (.var e₀) =
        some (.int 1 (if CmpOp.eval (if add then .eq else .ne) 1
          (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
          then 1 else 0)) := by
      rw [evalOp_var_insert_ne n56]
      exact evalOp_var_insert rfl
    have hN : evalOp ((((((e'.insert s' sv).insert sa
        (.int 1 (if negW (st.word xv) = true then 1 else 0))).insert sb
        (.int 1 (if negW (st.word yv) = true then 1 else 0))).insert sr
        (.int 1 (if negW (st.word sv) = true then 1 else 0))).insert e₀
        (.int 1 (if CmpOp.eval (if add then .eq else .ne) 1
          (if negW (st.word xv) = true then 1 else 0) (if negW (st.word yv) = true then 1 else 0) = true
          then 1 else 0))).insert n
        (.int 1 (if CmpOp.ne.eval 1 (if negW (st.word sv) = true then 1 else 0)
          (if negW (st.word xv) = true then 1 else 0) = true then 1 else 0))) (.var n) =
        some (.int 1 (if CmpOp.ne.eval 1 (if negW (st.word sv) = true then 1 else 0)
          (if negW (st.word xv) = true then 1 else 0) = true then 1 else 0)) :=
      evalOp_var_insert rfl
    -- the flag
    have hkey : ((if add then (negW (st.word xv) == negW (st.word yv))
        else (negW (st.word xv) != negW (st.word yv))) &&
        (negW (st.word sv) != negW (st.word xv))) =
        !fitsSigned 256 (if add then signed 256 (st.word xv) + signed 256 (st.word yv)
          else signed 256 (st.word xv) - signed 256 (st.word yv)) := by
      rw [hsw]
      cases add
      · exact sov256_sub hlx hly
      · exact sov256_add hlx hly
    have hv₇ : v₇ = .int 1 (if (!fitsSigned 256 (if add then signed 256 (st.word xv) + signed 256 (st.word yv)
          else signed 256 (st.word xv) - signed 256 (st.word yv))) = true then 1 else 0) := by
      rw [step_bin_bits (by rfl) hE₀ hN] at s7
      simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s7
      rw [← s7]
      simp only [sov256_out hkey]
    subst hv₇
    refine ⟨sv, .int 1 (if (!fitsSigned 256 (if add then signed 256 (st.word xv) + signed 256 (st.word yv)
          else signed 256 (st.word xv) - signed 256 (st.word yv))) = true then 1 else 0), ?_, hs.fits,
      fits_flag _, ?_⟩
    · rw [hsi, ovfStepS c I e st add a b xv yv sv hxe hye hx.isScalar hy.isScalar
        (by cases add <;> simpa using hbin), hx.bits]
      cases add <;> simp [OvfOp.eval]
    · exact ((((((hE.insert_eq hinj hdl₁ hs.fits hρ₁ hdk₁ hs.norm.symm).insert_tmp hsa _).insert_tmp
        hsb _).insert_tmp hsr _).insert_tmp he₀ _).insert_tmp hn _).insert_eq hinj hdl₂ (fits_flag _)
        hρ₂ hdk₂ (norm_flag _).symm

/-! ## `evm_sdivo` of narrow operands -/

theorem signed_eq_zero {k y : Nat} (hk : 1 ≤ k) (hy : y < 2 ^ k) : signed k y = 0 ↔ y = 0 := by
  have hq : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hy' : (y : Int) < 2 ^ k := by exact_mod_cast hy
  unfold signed
  split
  · next h => omega
  · next h =>
    have h' : ¬ (y : Int) < 2 ^ (k - 1) := by exact_mod_cast h
    omega

/-- The 256-bit `evm_sdiv` of two sign extensions, masked, is the narrow `evm_sdiv`. -/
theorem sdiv_mask {k x y : Nat} (hk : narrow k = true) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    BinOp.eval .evmSdiv 256 (wrap 256 (signed k x)) (wrap 256 (signed k y)) % 2 ^ k =
      BinOp.eval .evmSdiv k x y := by
  obtain ⟨hk1, -⟩ := narrow_range hk
  obtain ⟨hx1, hx2⟩ := signed_range hk hx
  obtain ⟨hy1, hy2⟩ := signed_range hk hy
  by_cases hy0 : y = 0
  · subst hy0
    have h0 : signed k 0 = 0 := (signed_eq_zero hk1 (Nat.two_pow_pos k)).mpr rfl
    simp [BinOp.eval, h0, wrap]
  · have hsy : signed k y ≠ 0 := fun h => hy0 ((signed_eq_zero hk1 hy).mp h)
    have huy : wrap 256 (signed k y) ≠ 0 := by
      intro h
      have := signed_wrap256 hy1 hy2
      rw [h] at this
      exact hsy (by simpa [signed] using this.symm)
    simp only [BinOp.eval, if_neg huy, if_neg hy0, signed_wrap256 hx1 hx2, signed_wrap256 hy1 hy2]
    exact wrap_mod_pow (narrow_lt hk).le _

/-- The input's `evm_sdivo` of two narrow words. -/
theorem stepInst_sdivo_src {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a b : Operand}
    {k x y : Nat} (hxa : evalOp e a = some (.int k x)) (hxb : evalOp e b = some (.int k y)) :
    H.stepInst c I e st (.divOvf .sdivo a b) =
      .ok [.int k (BinOp.eval .evmSdiv k x y),
        .int 1 (if (y == 0 || (x == 2 ^ (k - 1) && y == 2 ^ k - 1)) = true then 1 else 0)] st := by
  simp [H.stepInst, hxa, hxb, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, DivOvfOp.eval]

/-- `(d.iK, f.i1) = evm_sdivo a b` at a narrow width, and its window of eleven statements. -/
theorem sdivoN_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d f k t₁ u₁ t₂ u₂ q r z m n o f' : Nat} {a b : Operand}
    (hsd : s.dsts = [(d, .int k), (f, .int 1)]) (hsi : s.inst = .divOvf .sdivo a b)
    (ha : opBits D a = some k) (hb : opBits D b = some k) (hk : narrow k = true)
    (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int k)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = r) (hρ₂ : ρ f = f')
    (hnd : [t₁, u₁, t₂, u₂, q, r, z, m, n, o, f'].Nodup)
    (ht1 : ∀ x ∈ D.map (·.1), ρ x ≠ t₁) (hu1 : ∀ x ∈ D.map (·.1), ρ x ≠ u₁)
    (ht2 : ∀ x ∈ D.map (·.1), ρ x ≠ t₂) (hu2 : ∀ x ∈ D.map (·.1), ρ x ≠ u₂)
    (hq : ∀ x ∈ D.map (·.1), ρ x ≠ q) (hz : ∀ x ∈ D.map (·.1), ρ x ≠ z)
    (hm : ∀ x ∈ D.map (·.1), ρ x ≠ m) (hn : ∀ x ∈ D.map (·.1), ρ x ≠ n)
    (ho : ∀ x ∈ D.map (·.1), ρ x ≠ o)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      ((sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(q, .int 256)], .base (.bin .evmSdiv (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var q) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(z, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩,
         ⟨[(m, .int 1)], .base (.cmp .eq (wop ρ a) (.imm 256 (2 ^ (k - 1))))⟩,
         ⟨[(n, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(o, .int 1)], .base (.bin .and (.var m) (.var n))⟩,
         ⟨[(f', .int 1)], .base (.bin .or (.var z) (.var o))⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨n23, n24, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨n78, n79, n7a, _⟩, ⟨n89, _, _⟩,
    ⟨_, _⟩, _⟩ := hnd
  obtain ⟨-, -, -, -, hva⟩ := opBits_value ha
  obtain ⟨-, -, -, -, hvb⟩ := opBits_value hb
  refine winN_sim2 hinj hsd (newBound_two hsd) ?_ hE hB ?_ h
  · intro w hw
    simp only [sextWin, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact winStmt_bin c' I _ _ _ _ _
      | exact winStmt_cmp c' I _ _ _ _ _
  · intro e'₁ hrun
    obtain ⟨e'₄, hZ, hR⟩ := WinRun.append_inv hrun
    obtain ⟨x, y, hxa, hxb, hx, hy, he₄⟩ := scmp_pre (c' := c') (I := I) hE ha hb hk ht1 hu1 hZ
    obtain ⟨x', hxx, -, hwa⟩ := narrow_wide hE ha hk hxa
    obtain ⟨y', hyy, -, hwb⟩ := narrow_wide hE hb hk hxb
    simp only [H.Val.int.injEq, true_and] at hxx hyy
    subst hxx hyy
    have hu1v : evalOp e'₄ (.var u₁) = some (.int 256 (wrap 256 (signed k x))) := by
      rw [he₄, evalOp_var_insert_ne n24, evalOp_var_insert_ne n23]
      exact evalOp_var_insert rfl
    have hu2v : evalOp e'₄ (.var u₂) = some (.int 256 (wrap 256 (signed k y))) := by
      rw [he₄]; exact evalOp_var_insert rfl
    have hwa4 : evalOp e'₄ (wop ρ a) = some (.int 256 x) := by
      rw [he₄, evalOp_wop_insert_tmp hva hu2, evalOp_wop_insert_tmp hva ht2,
        evalOp_wop_insert_tmp hva hu1, evalOp_wop_insert_tmp hva ht1]; exact hwa
    have hwb4 : evalOp e'₄ (wop ρ b) = some (.int 256 y) := by
      rw [he₄, evalOp_wop_insert_tmp hvb hu2, evalOp_wop_insert_tmp hvb ht2,
        evalOp_wop_insert_tmp hvb hu1, evalOp_wop_insert_tmp hvb ht1]; exact hwb
    have hE₄ : EnvT c.structs D ρ e'₄ e := by
      rw [he₄]; exact (((hE.insert_tmp ht1 _).insert_tmp hu1 _).insert_tmp ht2 _).insert_tmp hu2 _
    obtain ⟨vq, s5, -, r5⟩ := WinRun.cons_inv hR
    obtain ⟨vr, s6, -, r6⟩ := WinRun.cons_inv r5
    obtain ⟨vz, s7, -, r7⟩ := WinRun.cons_inv r6
    obtain ⟨vm, s8, -, r8⟩ := WinRun.cons_inv r7
    obtain ⟨vn, s9, -, r9⟩ := WinRun.cons_inv r8
    obtain ⟨vo, s10, -, r10⟩ := WinRun.cons_inv r9
    obtain ⟨vf, s11, -, r11⟩ := WinRun.cons_inv r10
    cases r11
    -- the quotient and its low bits
    rw [step_bin_words (by rfl) hu1v hu2v] at s5
    simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s5
    subst s5
    generalize hQ : BinOp.eval .evmSdiv 256 (wrap 256 (signed k x)) (wrap 256 (signed k y)) = Q at s6 s7 s8 s9 s10 s11 r6 r7 r8 r9 r10
    have hRv : Q % 2 ^ k = BinOp.eval .evmSdiv k x y := by rw [← hQ]; exact sdiv_mask hk hx hy
    have hq' : evalOp (e'₄.insert q (.int 256 Q)) (.var q) = some (.int 256 Q) := evalOp_var_insert rfl
    rw [and_out hk hq' (Or.inl ⟨_, rfl⟩)] at s6
    simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s6
    have hwQ : st.word (H.Val.int 256 Q) = Q := rfl
    rw [hwQ, hRv] at s6
    subst s6
    -- the flags
    have hwI : ∀ bits v, st.word (H.Val.int bits v) = v := fun _ _ => rfl
    have hZb : evalOp ((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y)))
        (wop ρ b) = some (.int 256 y) := by
      rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁, evalOp_wop_insert_tmp hvb hq]; exact hwb4
    obtain ⟨Zn, hZn⟩ : ∃ Zn : Nat, Zn = (if (y == 0) = true then 1 else 0) := ⟨_, rfl⟩
    have hvz : vz = .int 1 Zn := by
      rw [cmp_gen hZb (evalOp_imm _ 256 0) rfl rfl rfl] at s7
      simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.Val.bits, hwI] at s7
      rw [← s7, hZn]; rfl
    subst hvz
    have hMa : evalOp (((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)) (wop ρ a) = some (.int 256 x) := by
      rw [evalOp_wop_insert_tmp hva hz, evalOp_wop_insert hinj hva had hdk₁ hρ₁,
        evalOp_wop_insert_tmp hva hq]; exact hwa4
    obtain ⟨Mn, hMn⟩ : ∃ Mn : Nat, Mn = (if (x == 2 ^ (k - 1)) = true then 1 else 0) := ⟨_, rfl⟩
    have hvm : vm = .int 1 Mn := by
      rw [cmp_gen hMa (evalOp_imm _ 256 (2 ^ (k - 1))) rfl rfl rfl] at s8
      simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.Val.bits, hwI] at s8
      rw [← s8, hMn]; rfl
    subst hvm
    have hNb : evalOp ((((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)).insert m (.int 1 Mn)) (wop ρ b) = some (.int 256 y) := by
      rw [evalOp_wop_insert_tmp hvb hm, evalOp_wop_insert_tmp hvb hz,
        evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁, evalOp_wop_insert_tmp hvb hq]; exact hwb4
    obtain ⟨Nn, hNn⟩ : ∃ Nn : Nat, Nn = (if (y == 2 ^ k - 1) = true then 1 else 0) := ⟨_, rfl⟩
    have hvn : vn = .int 1 Nn := by
      rw [cmp_gen hNb (evalOp_imm _ 256 (2 ^ k - 1)) rfl rfl rfl] at s9
      simp only [IRes.ok.injEq, List.cons.injEq, and_true, H.Val.bits, hwI] at s9
      rw [← s9, hNn]; rfl
    subst hvn
    have hMv : evalOp (((((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)).insert m (.int 1 Mn)).insert n (.int 1 Nn)) (.var m) = some (.int 1 Mn) := by
      rw [evalOp_var_insert_ne n89]; exact evalOp_var_insert rfl
    have hNv : evalOp (((((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)).insert m (.int 1 Mn)).insert n (.int 1 Nn)) (.var n) = some (.int 1 Nn) :=
      evalOp_var_insert rfl
    rw [step_bin_bits (op := .and) (by rfl) hMv hNv] at s10
    simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s10
    subst s10
    have hZv : evalOp ((((((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)).insert m (.int 1 Mn)).insert n (.int 1 Nn)).insert o
        (.int 1 (BinOp.and.eval 1 Mn Nn))) (.var z) = some (.int 1 Zn) := by
      rw [evalOp_var_insert_ne n7a, evalOp_var_insert_ne n79, evalOp_var_insert_ne n78]
      exact evalOp_var_insert rfl
    have hOv : evalOp ((((((e'₄.insert q (.int 256 Q)).insert r (.int 256 (BinOp.eval .evmSdiv k x y))).insert z
        (.int 1 Zn)).insert m (.int 1 Mn)).insert n (.int 1 Nn)).insert o
        (.int 1 (BinOp.and.eval 1 Mn Nn))) (.var o) = some (.int 1 (BinOp.and.eval 1 Mn Nn)) :=
      evalOp_var_insert rfl
    rw [step_bin_bits (op := .or) (by rfl) hZv hOv] at s11
    simp only [IRes.ok.injEq, List.cons.injEq, and_true] at s11
    subst s11
    -- the numbers
    have hflag : BinOp.or.eval 1 Zn (BinOp.and.eval 1 Mn Nn) =
        if (y == 0 || (x == 2 ^ (k - 1) && y == 2 ^ k - 1)) = true then 1 else 0 := by
      subst hZn hMn hNn
      by_cases h1 : (y == 0) = true <;> by_cases h2 : (x == 2 ^ (k - 1)) = true <;>
        by_cases h3 : (y == 2 ^ k - 1) = true <;> simp [h1, h2, h3, BinOp.eval]
    rw [hflag]
    have hRlt : BinOp.eval .evmSdiv k x y < 2 ^ k := by
      simp only [BinOp.eval]
      split
      · exact Nat.two_pow_pos k
      · exact Fe.Sonatina.Cfg.AdceH.wrap_lt k _
    have hfit : (H.Val.int k (BinOp.eval .evmSdiv k x y)).fitsIn c.structs (.int k) = true := by
      simp [H.Val.fitsIn, hRlt]
    refine ⟨.int k (BinOp.eval .evmSdiv k x y),
      .int 1 (if (y == 0 || (x == 2 ^ (k - 1) && y == 2 ^ k - 1)) = true then 1 else 0), ?_, hfit,
      fits_flag _, ?_⟩
    · rw [hsi]; exact stepInst_sdivo_src hxa hxb
    · exact (((((hE₄.insert_tmp hq _).insert_eq hinj hdl₁ hfit hρ₁ hdk₁
        (by simp [norm, narrow_wbits hk])).insert_tmp hz _).insert_tmp hm _).insert_tmp hn _).insert_tmp
        ho _ |>.insert_eq hinj hdl₂ (fits_flag _) hρ₂ hdk₂ (norm_flag _).symm

end Fe.Sonatina.Stage3.Place.EvmLeg
