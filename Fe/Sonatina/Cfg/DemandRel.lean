import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Steps.KnownBitsDemand

/-!
# Values that agree on demanded bits (`s3/demand`)

A pass that replaces a value by one that differs from it only in bits no use reads (`known_bits_simplify`'s demand rounds:
`and x m` read only inside `m` becomes `x`) is not a value equality.  `AgreeOn st d v' v` relates the output's value `v'` to the
input's `v` on the demanded bits `d`, at the state `st` of the run:

* a FULL demand (`d &&& M = M`, every bit of a word) is equality, a pointer's origin included (`AgreeOn.eq_of_full`): word
  agreement is not enough there, since `H.ptrBin` keeps the origin of `or p 0`, `and p (2^256 − 1)`, `add p k` and `trunc_nuw` is
  `ub` on a pointer;
* a partial demand compares WORDS (`State.word`: a pointer's is its block's address plus its offset): both values are scalars of
  one width, in the range of their kind (`Val.Fits`), and their words agree on `d` (`Agree`, `Steps/KnownBitsDemand.lean`).  A
  pointer's word is the same at every later state of a run where it is valid (`AgreeOn.ext`).

The lemmas a demand simulation needs of one instruction: where its operands agree on the bits it reads, the input's run of it gives
results that agree with the output's on the bits demanded of them.  For the binary operations of `i256` words the bits are
`demand2` of `Steps/KnownBitsDemand.lean`, Sonatina's backward function, whose word-level soundness is `demand2_sound`
(`bin_agree`); `not` and `is_zero` are `demand1` (`not_agree`, `agree_zero`); `trunc` and `zext` read the bits of the result's
width (`cast_agree`), `sext` the sign bit too (`sext_agree`); `evm_mstore8` the low byte of its value (`mstore8_eq`).
-/

namespace Fe.Sonatina.Cfg.DemandRel

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Steps.Schemas (W Agree agree_iff agree_of_W agree_full lowMask testBit_lowMask testBit_M Op1 Op2 demand1
  demand2 demand2' demand1_sound demand2_sound)

/-- Every bit of a word (`Schemas.M`). -/
local notation "MW" => Fe.Sonatina.Steps.Schemas.M

/-! ## The relation -/

/-- The output's value `v'` agrees with the input's `v` on the bits `d`, at the state `st`: equal, or (for a demand short of a
    full word) scalars of one width in the range of their kind whose words agree on `d`. -/
def AgreeOn (st : H.State) (d : Nat) (v' v : H.Val) : Prop :=
  v' = v ∨ (v'.isScalar = true ∧ v.isScalar = true ∧ v'.bits = v.bits ∧ v'.Fits ∧ v.Fits ∧ d &&& MW ≠ MW ∧
    Agree (d &&& lowMask v.bits) (st.word v') (st.word v))

variable {st : H.State} {d : Nat} {v' v : H.Val}

theorem AgreeOn.refl (st : H.State) (d : Nat) (v : H.Val) : AgreeOn st d v v := .inl rfl

/-- A full demand is equality. -/
theorem AgreeOn.eq_of_full (hd : d &&& MW = MW) (h : AgreeOn st d v' v) : v' = v := by
  rcases h with h | ⟨-, -, -, -, -, h, -⟩
  · exact h
  · exact absurd hd h

theorem AgreeOn.bits (h : AgreeOn st d v' v) : v'.bits = v.bits := by
  rcases h with rfl | ⟨-, -, h, -⟩
  · rfl
  · exact h

theorem AgreeOn.isScalar (h : AgreeOn st d v' v) : v'.isScalar = v.isScalar := by
  rcases h with rfl | ⟨h1, h2, -⟩
  · rfl
  · rw [h1, h2]

theorem AgreeOn.fits (h : AgreeOn st d v' v) (hv : v.Fits) : v'.Fits := by
  rcases h with rfl | ⟨-, -, -, h, -⟩
  · exact hv
  · exact h

/-- The words agree on `d`, within the width. -/
theorem AgreeOn.word (h : AgreeOn st d v' v) : Agree (d &&& lowMask v.bits) (st.word v') (st.word v) := by
  rcases h with rfl | ⟨-, -, -, -, -, -, h⟩
  · rfl
  · exact h

theorem testBit_of_sub {d' d i : Nat} (hd : d' &&& d = d') (hi : d'.testBit i = true) : d.testBit i = true := by
  have := congrArg (·.testBit i) hd
  simp only [Nat.testBit_and, hi] at this
  simpa using this

theorem full_of_sub {d' d : Nat} (hd : d' &&& d = d') (h : d' &&& MW = MW) : d &&& MW = MW := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_and] at this ⊢
  cases hM : Nat.testBit MW i
  · simp
  · rw [hM, Bool.and_true] at this
    simp [testBit_of_sub hd this]

/-- Agreement on a demand gives agreement on any demand within it. -/
theorem AgreeOn.mono {d' : Nat} (hd : d' &&& d = d') (h : AgreeOn st d v' v) : AgreeOn st d' v' v := by
  rcases h with rfl | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl rfl
  · refine .inr ⟨h1, h2, h3, h4, h5, fun hf => h6 (full_of_sub hd hf), h7.mono ?_⟩
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]
    cases h' : d'.testBit i
    · simp
    · simp [testBit_of_sub hd h']

/-- The relation is kept by a later state of the run, for valid values. -/
theorem AgreeOn.ext {st₁ : H.State} (hext : st.Ext st₁) (hv' : v'.Valid st.blocks.size)
    (hv : v.Valid st.blocks.size) (h : AgreeOn st d v' v) : AgreeOn st₁ d v' v := by
  rcases h with rfl | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl rfl
  · refine .inr ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    rw [word_stable hext rfl hv', word_stable hext rfl hv]
    exact h7

/-- A value that fits a type: the input's does too. -/
theorem AgreeOn.fitsIn {structs : List (String × List Ty)} {ty : Ty} (h : AgreeOn st d v' v)
    (hf : v'.fitsIn structs ty = true) : v.fitsIn structs ty = true := by
  rcases h with rfl | ⟨h1, h2, h3, h4, h5, -⟩
  · exact hf
  · cases v' <;> cases v <;> cases ty <;>
      simp only [H.Val.fitsIn, H.Val.isScalar, H.Val.bits, H.Val.Fits, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, reduceCtorEq, Bool.false_eq_true] at h1 h2 h3 h4 h5 hf ⊢ <;>
      (try subst_vars) <;> (try omega) <;> simp_all

/-- The word of a value in the range of its kind is below `2 ^ bits`. -/
theorem word_lt_of_fits {x : H.Val} (hs : x.isScalar = true) (hf : x.Fits) : st.word x < 2 ^ x.bits := by
  cases x with
  | int b n => exact hf
  | ptr b o => exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

theorem Agree.symm {m x y : Nat} (h : Agree m x y) : Agree m y x := h.symm

/-- The words of 256-bit values that agree, as `demand2_sound` takes them. -/
theorem AgreeOn.agree256 (hb : v.bits = 256) (hs : v.isScalar = true) (hf : v.Fits) (h : AgreeOn st d v' v) :
    Agree d (st.word v) (st.word v') := by
  have hw := word_lt_of_fits (st := st) hs hf
  have hw' := word_lt_of_fits (st := st) (h.isScalar ▸ hs) (h.fits hf)
  rw [hb] at hw
  rw [h.bits, hb] at hw'
  have := h.word
  rw [hb] at this
  exact (agree_of_W hw' hw this).symm

/-- Agreement on no bit of a word: scalars of one width, in range. -/
theorem agreeOn_zero (hd : d &&& MW = 0) (h1 : v'.isScalar = true) (h2 : v.isScalar = true) (h3 : v'.bits = v.bits)
    (h4 : v'.Fits) (h5 : v.Fits) (hb : v.bits ≤ 256) : AgreeOn st d v' v := by
  refine .inr ⟨h1, h2, h3, h4, h5, fun h => by rw [hd] at h; exact absurd h (by decide), ?_⟩
  have h0 : d &&& lowMask v.bits = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (·.testBit i) hd
    simp only [Nat.testBit_and, testBit_lowMask, Nat.zero_testBit, testBit_M] at this ⊢
    by_cases hi : i < v.bits
    · have : i < 256 := by omega
      simp_all
    · simp [hi]
  simp [Agree, h0]

/-- Words below `2 ^ n` that agree on every bit of `d` below `n` agree on `d`. -/
theorem agree_of_low {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : Agree (d &&& lowMask n) x y) : Agree d x y := by
  apply agree_iff.mpr; intro i hi
  by_cases hin : i < n
  · exact h.at (by simp [Nat.testBit_and, testBit_lowMask, hi, hin])
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## Binary operations of words -/

/-- The machine operations that may keep a pointer's origin (`H.ptrBin`). -/
def keepsPtr : Op2 → Bool
  | .add | .sub | .and | .or | .xor => true
  | _ => false

theorem binOp_generic {o : Op2} {op : BinOp} (ho : o.binOp? = some op) : op.generic = false := by
  cases o <;> simp only [Op2.binOp?, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;> rfl

/-- A non-generic binary operation of two scalars of one width gives a value. -/
theorem binVal_some {op : BinOp} (hg : op.generic = false) {x y : H.Val} (hx : x.isScalar = true)
    (hy : y.isScalar = true) (hb : x.bits = y.bits) : ∃ r, binVal st op x y = some r := by
  cases x <;> cases y <;> simp_all [H.binVal, H.Val.isScalar, H.Val.bits]

/-- The operations that keep no origin give an integer. -/
theorem binVal_int {o : Op2} {op : BinOp} (ho : o.binOp? = some op) (hk : keepsPtr o = false) {x y r : H.Val}
    (hx : x.bits = 256) (h : binVal st op x y = some r) : ∃ n, r = .int 256 n := by
  have hp : ∀ b off k f, H.ptrBin op b off k f = none := by
    intro b off k f
    cases o <;> simp only [Op2.binOp?, keepsPtr, Option.some.injEq, reduceCtorEq] at ho hk <;> subst ho <;> rfl
  unfold H.binVal at h
  split at h
  · cases h
  · split at h
    · obtain rfl := Option.some.inj h
      simp only [H.Val.bits] at hx
      subst hx
      exact ⟨_, rfl⟩
    · rw [hp, Option.getD_none] at h
      obtain rfl := Option.some.inj h
      exact ⟨_, rfl⟩
    · rw [hp, Option.getD_none] at h
      obtain rfl := Option.some.inj h
      exact ⟨_, rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨_, rfl⟩
    · cases h

/-- The result of a binary operation of words in range is in range, and a scalar. -/
theorem binVal_fits {o : Op2} {op : BinOp} (ho : o.binOp? = some op) {x y r : H.Val} (hxb : x.bits = 256)
    (hyb : y.bits = 256) (hxf : x.Fits) (hyf : y.Fits) (h : binVal st op x y = some r) : r.Fits ∧ r.isScalar = true := by
  have hev : ∀ a b, a < W → b < W → BinOp.eval op 256 a b < W := fun a b ha hb => by
    rw [Op2.eval_eq_bin ho ha hb]; exact Op2.eval_lt o ha hb
  have hg := binOp_generic ho
  have hW : ∀ n, n % 2 ^ 256 < W := fun n => Nat.mod_lt _ (Nat.two_pow_pos 256)
  cases x with
  | int bx a =>
    simp only [H.Val.bits] at hxb; subst hxb
    simp only [H.Val.Fits] at hxf
    cases y with
    | int byy b =>
      simp only [H.Val.bits] at hyb; subst hyb
      simp only [H.Val.Fits] at hyf
      simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      exact ⟨hev a b hxf hyf, rfl⟩
    | ptr b o' =>
      simp only [H.Val.Fits] at hyf
      simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      unfold H.ptrBin
      split <;> (try split) <;> simp only [Option.getD_some, Option.getD_none, H.Val.Fits, H.Val.isScalar, and_true]
      all_goals first | exact hev _ _ hxf (hW _) | exact hW _ | exact hyf
    | agg _ => simp [H.Val.bits] at hyb
    | cref _ _ _ => simp [H.Val.bits] at hyb
  | ptr b o' =>
    simp only [H.Val.Fits] at hxf
    cases y with
    | int byy k =>
      simp only [H.Val.bits] at hyb; subst hyb
      simp only [H.Val.Fits] at hyf
      simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      unfold H.ptrBin
      split <;> (try split) <;> simp only [Option.getD_some, Option.getD_none, H.Val.Fits, H.Val.isScalar, and_true]
      all_goals first | exact hev _ _ (hW _) hyf | exact hW _ | exact hxf
    | ptr b2 o2 =>
      simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      exact ⟨hev _ _ (hW _) (hW _), rfl⟩
    | agg _ => simp [H.Val.bits] at hyb
    | cref _ _ _ => simp [H.Val.bits] at hyb
  | agg _ => simp [H.Val.bits] at hxb
  | cref _ _ _ => simp [H.Val.bits] at hxb

/-- `demand2` of an operation that may keep a pointer's origin reads every bit of both operands when the result is fully
    demanded. -/
theorem demand2_keepsPtr {o : Op2} (hk : keepsPtr o = true) {imm : Option Nat} (hd : d &&& MW = MW) :
    demand2 o imm d = (MW, MW) := by
  unfold demand2 demand2'
  rw [hd, ite_cond_eq_false _ _ (by decide)]
  cases o <;> simp only [keepsPtr, reduceCtorEq] at hk <;> cases imm <;> rfl

/-- A binary operation of `i256` words whose machine form is `o`: where the operands agree on what `demand2` reads of them, the
    input's result agrees with the output's on `d`. -/
theorem bin_agree {op : BinOp} {o : Op2} (ho : o.binOp? = some op) {imm : Option Nat} {x' x y' y r' : H.Val}
    (hx : x.bits = 256) (hy : y.bits = 256) (hxf : x.Fits) (hyf : y.Fits)
    (himm : ∀ n, imm = some n → st.word x = n ∧ st.word x' = n)
    (h1 : AgreeOn st (demand2 o imm d).1 x' x) (h2 : AgreeOn st (demand2 o imm d).2 y' y)
    (hr' : binVal st op x' y' = some r') (hr'f : r'.Fits) :
    ∃ r, binVal st op x y = some r ∧ AgreeOn st d r' r := by
  have hg := binOp_generic ho
  -- the output's operands are scalars, so the input's are
  have hsc : ∀ {a b : H.Val} {r : H.Val}, binVal st op a b = some r → a.isScalar = true ∧ b.isScalar = true := by
    intro a b r h
    cases a <;> cases b <;> simp_all [H.binVal, H.Val.isScalar, H.Val.bits]
  obtain ⟨hxs', hys'⟩ := hsc hr'
  have hxs : x.isScalar = true := h1.isScalar ▸ hxs'
  have hys : y.isScalar = true := h2.isScalar ▸ hys'
  obtain ⟨r, hr⟩ := binVal_some (st := st) hg hxs hys (by rw [hx, hy])
  refine ⟨r, hr, ?_⟩
  have hx' : x'.bits = 256 := h1.bits.trans hx
  have hy' : y'.bits = 256 := h2.bits.trans hy
  obtain ⟨hrb, hrw⟩ := RangeH.binVal_word hx hy hr
  obtain ⟨hrb', hrw'⟩ := RangeH.binVal_word hx' hy' hr'
  have hxw := word_lt_of_fits (st := st) hxs hxf; rw [hx] at hxw
  have hyw := word_lt_of_fits (st := st) hys hyf; rw [hy] at hyw
  have hxw' := word_lt_of_fits (st := st) hxs' (h1.fits hxf); rw [hx'] at hxw'
  have hyw' := word_lt_of_fits (st := st) hys' (h2.fits hyf); rw [hy'] at hyw'
  rw [Op2.eval_eq_bin ho hxw hyw] at hrw
  rw [Op2.eval_eq_bin ho hxw' hyw'] at hrw'
  have hag : Agree d (st.word r) (st.word r') := by
    rw [hrw, hrw']
    exact demand2_sound o imm hxw hyw hxw' hyw' himm (h1.agree256 hx hxs hxf) (h2.agree256 hy hys hyf)
  obtain ⟨hrf, hrs⟩ := binVal_fits ho hx hy hxf hyf hr
  obtain ⟨-, hrs'⟩ := binVal_fits ho hx' hy' (h1.fits hxf) (h2.fits hyf) hr'
  by_cases hd : d &&& MW = MW
  · -- a full demand: equal results
    left
    cases hk : keepsPtr o
    · obtain ⟨n, rfl⟩ := binVal_int ho hk hx hr
      obtain ⟨n', rfl⟩ := binVal_int ho hk hx' hr'
      have hn : n' = n := by
        have hnw : n < W := hrf
        have hnw' : n' < W := hr'f
        have := agree_full hnw hnw' (hag.mono (by rw [Nat.land_comm, hd]))
        simpa [State.word, H.Val.word] using this.symm
      rw [hn]
    · rw [demand2_keepsPtr hk hd] at h1 h2
      obtain rfl := h1.eq_of_full (by decide)
      obtain rfl := h2.eq_of_full (by decide)
      rw [hr] at hr'
      exact (Option.some.inj hr').symm
  · right
    refine ⟨hrs', hrs, hrb'.trans hrb.symm, hr'f, hrf, hd, ?_⟩
    rw [hrb]
    exact (hag.mono (by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      cases d.testBit i <;> simp)).symm


/-! ## `not`, casts, `evm_mstore8` -/

/-- `not` of an `i256` word: where the operands agree on `demand1 .not d`, the results agree on `d`. -/
theorem not_agree {x' x : H.Val} (hx : x.bits = 256) (hs : x.isScalar = true) (hxf : x.Fits)
    (h : AgreeOn st (demand1 .not d) x' x) :
    AgreeOn st d (.int x'.bits (2 ^ x'.bits - 1 - st.word x')) (.int x.bits (2 ^ x.bits - 1 - st.word x)) := by
  have hx' : x'.bits = 256 := h.bits.trans hx
  rw [hx, hx']
  have hw := word_lt_of_fits (st := st) hs hxf; rw [hx] at hw
  have hw' := word_lt_of_fits (st := st) (h.isScalar ▸ hs) (h.fits hxf); rw [hx'] at hw'
  have hag : Agree d (MW - st.word x) (MW - st.word x') :=
    demand1_sound .not hw hw' (h.agree256 hx hs hxf)
  have hlt : ∀ n, MW - n < W := fun n => lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  by_cases hd : d &&& MW = MW
  · left
    have := agree_full (hlt _) (hlt _) (hag.mono (by rw [Nat.land_comm, hd]))
    show H.Val.int 256 (MW - st.word x') = H.Val.int 256 (MW - st.word x)
    rw [this]
  · right
    refine ⟨rfl, rfl, rfl, hlt _, hlt _, hd, ?_⟩
    exact (hag.mono (by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      cases d.testBit i <;> simp)).symm

theorem wrap_nat (N n : Nat) : wrap N (n : Int) = n % 2 ^ N := by
  unfold wrap
  rw [show (2 : Int) ^ N = ((2 ^ N : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

/-- `trunc` and `zext` of a scalar to an integer type: the word modulo the width. -/
theorem castVal_tz {op : CastOp} (hop : op = .trunc ∨ op = .zext) {x : H.Val} {ty : Ty} (hv : Ty.value ty = true)
    (hs : x.isScalar = true) : castVal st op x ty = some (.int ty.bits (st.word x % 2 ^ ty.bits)) := by
  rcases hop with rfl | rfl <;> cases x <;> cases ty <;>
    simp_all [H.castVal, CastOp.eval, wrap_nat, H.Val.isScalar, Ty.value]

theorem value_bits_le {ty : Ty} (hv : Ty.value ty = true) : ty.bits ≤ 256 := by
  cases ty with
  | int n =>
    have hm : n ∈ H.widths := by simpa [Ty.value] using hv
    simp only [H.widths, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ty.bits]
  | ptr _ => simp [Ty.bits]
  | _ => simp [Ty.value] at hv

/-- `trunc` or `zext` to `N` bits: where the operands agree on the bits of `d` below `N`, the results agree on `d`. -/
theorem cast_agree {N : Nat} (hN : N ≤ 256) {x' x : H.Val} (hs : x.isScalar = true) (hxf : x.Fits)
    (h : AgreeOn st (d &&& lowMask N) x' x) :
    AgreeOn st d (.int N (st.word x' % 2 ^ N)) (.int N (st.word x % 2 ^ N)) := by
  have hw := word_lt_of_fits (st := st) hs hxf
  have hw' := word_lt_of_fits (st := st) (h.isScalar ▸ hs) (h.fits hxf)
  rw [h.bits] at hw'
  have hag : Agree (d &&& lowMask N) (st.word x') (st.word x) := agree_of_low hw' hw h.word
  have hbit : ∀ i, i < N → d.testBit i = true → (st.word x' % 2 ^ N).testBit i = (st.word x % 2 ^ N).testBit i := by
    intro i hi hdi
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    exact hag.at (by simp [Nat.testBit_and, testBit_lowMask, hdi, hi])
  by_cases hd : d &&& MW = MW
  · left
    congr 1
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < N
    · have hdi : d.testBit i = true := by
        have := congrArg (·.testBit i) hd
        simp only [Nat.testBit_and, testBit_M] at this
        have h256 : i < 256 := by omega
        simpa [h256] using this
      exact hbit i hi hdi
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp [hi]
  · right
    refine ⟨rfl, rfl, rfl, Nat.mod_lt _ (Nat.two_pow_pos N), Nat.mod_lt _ (Nat.two_pow_pos N), hd, ?_⟩
    apply agree_iff.mpr; intro i hi
    simp only [Nat.testBit_and, testBit_lowMask, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hbit i hi.2 hi.1

theorem uint8_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat, h]

/-- `evm_mstore8` writes the low byte of its value's word: values that agree on it give the same result. -/
theorem mstore8_eq {I : Ethereum.ExecutionEnv} {p v' v : H.Val} (hs : v.isScalar = true) (hf : v.Fits) (h : AgreeOn st 255 v' v) :
    evmH I st .mstore8 [p, v'] = evmH I st .mstore8 [p, v] := by
  have hw := word_lt_of_fits (st := st) hs hf
  have hw' := word_lt_of_fits (st := st) (h.isScalar ▸ hs) (h.fits hf)
  rw [h.bits] at hw'
  have hag : Agree 255 (st.word v') (st.word v) := agree_of_low hw' hw h.word
  have hmod : st.word v' % 256 = st.word v % 256 := by
    have := hag
    unfold Agree at this
    rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  simp [H.evmH, EvmOp.arity, EvmOp.memFree, uint8_ofNat_eq hmod]

/-! ## A mask the input computes, the output reads past -/

theorem binVal_bits {op : BinOp} {x y r : H.Val} (h : binVal st op x y = some r) : x.bits = y.bits := by
  unfold H.binVal at h
  split at h
  · cases h
  · rename_i hb; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hb; exact hb.2

/-- `and` with an immediate, either way round. -/
theorem binVal_and_comm {x : H.Val} {m : Nat} : binVal st .and (.int 256 m) x = binVal st .and x (.int 256 m) := by
  cases x with
  | int b n =>
    by_cases hb : b = 256
    · subst hb; simp [H.binVal, BinOp.eval, Nat.land_comm, H.Val.bits, BinOp.generic]
    · have hb' : ¬ (256 = b) := fun h => hb h.symm
      simp [H.binVal, H.Val.bits, BinOp.generic, hb, hb']
  | _ => simp [H.binVal, H.ptrBin, BinOp.eval, Nat.land_comm, H.Val.bits, BinOp.generic]

/-- `and` with all ones is the identity of an `i256` scalar in range. -/
theorem binVal_and_full {x : H.Val} (hb : x.bits = 256) (hs : x.isScalar = true) (hf : x.Fits) :
    binVal st .and x (.int 256 MW) = some x := by
  cases x with
  | int b n =>
    simp only [H.Val.bits] at hb; subst hb
    simp only [H.binVal, BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, BinOp.eval, Option.some.injEq, H.Val.int.injEq, true_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hf
  | ptr b o => simp [H.binVal, H.ptrBin, BinOp.generic, H.Val.bits]
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

/-- The output reads `a'` where the input reads `w = and a m`: where `a'` agrees with `a` on `dx` and the demand `dv` is within
    `m` and `dx`, `a'` agrees with `w` on `dv`. -/
theorem and_mask_agree {dv dx m : Nat} {a' a w : H.Val} (hm : m < W) (hdm : dv &&& m = dv) (hdx : dv &&& dx = dv)
    (hs : a.isScalar = true) (hf : a.Fits) (h : AgreeOn st dx a' a) (hw : binVal st .and a (.int 256 m) = some w) :
    AgreeOn st dv a' w := by
  have hb : a.bits = 256 := binVal_bits hw
  have hmf : (H.Val.int 256 m).Fits := hm
  obtain ⟨hwf, hws⟩ := binVal_fits (o := .and) rfl hb rfl hf hmf hw
  obtain ⟨hwb, hww⟩ := RangeH.binVal_word hb rfl hw
  by_cases hd : dv &&& MW = MW
  · have hmM : m = MW := by
      have h1 := full_of_sub hdm hd
      have : m &&& MW = m := Nat.and_two_pow_sub_one_of_lt_two_pow hm
      rw [this] at h1; exact h1
    subst hmM
    rw [binVal_and_full hb hs hf] at hw
    obtain rfl := Option.some.inj hw
    exact .inl (h.eq_of_full (full_of_sub hdx hd))
  · right
    refine ⟨h.isScalar ▸ hs, hws, h.bits.trans (hb.trans hwb.symm), h.fits hf, hwf, hd, ?_⟩
    rw [hwb]
    apply agree_iff.mpr; intro i hi
    simp only [Nat.testBit_and, testBit_lowMask, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hdxi := testBit_of_sub hdx hi.1
    have hmi := testBit_of_sub hdm hi.1
    rw [hww]
    simp only [BinOp.eval, Nat.testBit_and, H.State.word, H.Val.word, hmi, Bool.and_true]
    have := h.word.at (i := i) (by simp [Nat.testBit_and, testBit_lowMask, hdxi, hb, hi.2])
    exact this

end Fe.Sonatina.Cfg.DemandRel
