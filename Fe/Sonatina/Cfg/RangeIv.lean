import Fe.Sonatina.Interp

/-!
# Intervals of naturals and their transfer functions (tier 3 of `known_bits_simplify`, `s3/kb3`)

The abstract domain of the range checker: an interval `[lo, hi]` of unsigned naturals (`Iv`), and, for each operation of
`BinOp.eval` at width 256 that the corpus's masks depend on, the interval of the result from the intervals of the operands
(`binIv`), with its soundness against `BinOp.eval`.  Where the result could wrap, the rule gives `none`, except a shift left by a
known amount `k`, which wraps to a multiple of `2 ^ k` (`shlTop`).  The edges of a comparison: the intervals of its operands where it is
true or false (`Iv.refLt` ... and, for `eq`/`ne`, the meet and `Iv.dropPoint`).

The shifts take the amount first (`BinOp.eval .shl bits x y = wrap bits (y <<< x)`).

Nothing here mentions H: the Nat-level facts (`Cfg/RangeH.lean` lifts them to values).
-/

namespace Fe.Sonatina.Cfg.RangeH

open Fe.Sonatina

/-- An interval `[lo, hi]` of naturals (empty if `hi < lo`). -/
structure Iv where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Iv.Sat (i : Iv) (n : Nat) : Prop := i.lo ≤ n ∧ n ≤ i.hi

/-- `a ⊆ b`, as a check. -/
def Iv.subset (a b : Iv) : Bool := b.lo ≤ a.lo && a.hi ≤ b.hi

def Iv.join (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩

def Iv.meet (a b : Iv) : Iv := ⟨max a.lo b.lo, min a.hi b.hi⟩

def Iv.point (n : Nat) : Iv := ⟨n, n⟩

/-- The interval is empty: no natural satisfies it. -/
def Iv.isEmpty (a : Iv) : Bool := a.hi < a.lo

theorem Iv.sat_of_subset {a b : Iv} (h : a.subset b = true) {n : Nat} (hn : a.Sat n) : b.Sat n := by
  simp only [Iv.subset, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Iv.Sat at hn ⊢
  omega

theorem Iv.sat_join_left {a b : Iv} {n : Nat} (hn : a.Sat n) : (a.join b).Sat n := by
  unfold Iv.Sat at hn
  simp only [Iv.join, Iv.Sat]
  omega

theorem Iv.sat_join_right {a b : Iv} {n : Nat} (hn : b.Sat n) : (a.join b).Sat n := by
  unfold Iv.Sat at hn
  simp only [Iv.join, Iv.Sat]
  omega

theorem Iv.sat_meet {a b : Iv} {n : Nat} : (a.meet b).Sat n ↔ a.Sat n ∧ b.Sat n := by
  simp only [Iv.meet, Iv.Sat]
  constructor <;> intro hh <;> omega

theorem Iv.sat_point {n : Nat} : (Iv.point n).Sat n := by
  unfold Iv.point Iv.Sat
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Iv.not_empty_of_sat {a : Iv} {n : Nat} (h : a.Sat n) : a.isEmpty = false := by
  unfold Iv.Sat at h
  simp only [Iv.isEmpty, decide_eq_false_iff_not]
  omega

/-- Every word: the claim that a value is an integer of 256 bits, and nothing more. -/
def Iv.word : Iv := ⟨0, 2 ^ 256 - 1⟩

theorem Iv.sat_word {n : Nat} (h : n < 2 ^ 256) : Iv.word.Sat n := by
  show 0 ≤ n ∧ n ≤ 2 ^ 256 - 1
  omega

/-- `shl k y` at 256 bits, for any `y`: a multiple of `2 ^ k` below `2 ^ 256`, so at most `2 ^ 256 - 2 ^ k`; `0` for `k ≥ 256`. -/
def shlTop (k : Nat) : Iv := if k < 256 then ⟨0, 2 ^ 256 - 2 ^ k⟩ else ⟨0, 0⟩

/-- The interval of `BinOp.eval op 256 x y` from the intervals of `x` and `y` (`none`: no rule, or the result may wrap).
    The amount of a shift is the first operand; a shift by a known amount whose result may wrap is `shlTop`. -/
def binIv : BinOp → Iv → Iv → Option Iv
  | .add, a, b => if a.hi + b.hi < 2 ^ 256 then some ⟨a.lo + b.lo, a.hi + b.hi⟩ else none
  | .sub, a, b => if b.hi ≤ a.lo then some ⟨a.lo - b.hi, a.hi - b.lo⟩ else none
  | .mul, a, b => if a.hi * b.hi < 2 ^ 256 then some ⟨a.lo * b.lo, a.hi * b.hi⟩ else none
  | .and, a, b => some ⟨0, min a.hi b.hi⟩
  | .or, a, b => some ⟨max a.lo b.lo, 2 ^ (Nat.log2 (max a.hi b.hi) + 1) - 1⟩
  | .xor, a, b => some ⟨0, 2 ^ (Nat.log2 (max a.hi b.hi) + 1) - 1⟩
  | .shl, a, b =>
    if a.lo = a.hi then
      (if a.lo < 256 ∧ b.hi <<< a.lo < 2 ^ 256 then some ⟨b.lo <<< a.lo, b.hi <<< a.lo⟩ else some (shlTop a.lo))
    else none
  | .shr, a, b => some ⟨if a.hi < 256 then b.lo >>> a.hi else 0, b.hi >>> a.lo⟩
  | .evmUdiv, a, b => if 0 < b.lo then some ⟨a.lo / b.hi, a.hi / b.lo⟩ else some ⟨0, a.hi⟩
  | .evmUmod, a, b => some ⟨0, min a.hi (b.hi - 1)⟩
  | .evmByte, _, _ => some ⟨0, 255⟩
  | _, _, _ => none

/-- A result of `wrap 256` is a word. -/
theorem wrap_lt (n : Int) : wrap 256 n < 2 ^ 256 := by
  unfold wrap
  have hpos' : (0 : Int) < 2 ^ 256 := by positivity
  have h1 := Int.emod_nonneg n hpos'.ne'
  have h2 := Int.emod_lt_of_pos n hpos'
  have h3 : ((n % (2 ^ 256 : Int)).toNat : Int) = n % (2 ^ 256 : Int) := Int.toNat_of_nonneg h1
  have h4 : ((n % (2 ^ 256 : Int)).toNat : Int) < ((2 ^ 256 : Nat) : Int) := by
    rw [h3]; push_cast; exact h2
  exact_mod_cast h4

/-- The byte `UInt256.byteAt` gives is below 256. -/
theorem byteAt_le (a b : Ethereum.UInt256) : (Ethereum.UInt256.byteAt a b).toNat ≤ 255 := by
  unfold Ethereum.UInt256.byteAt
  split
  · exact Nat.zero_le _
  · generalize b >>> Ethereum.UInt256.ofNat ((31 - a.toNat) * 8) = z
    rcases z with ⟨⟨z, hz⟩⟩
    show (z &&& 255) % Ethereum.UInt256.size ≤ 255
    exact le_trans (Nat.mod_le _ _) Nat.and_le_right

/-- `evm_byte` gives a byte at every width: `BinOp.eval` computes it on the words, whatever `bits` is. -/
theorem eval_evmByte_le (bits x y : Nat) : BinOp.eval .evmByte bits x y ≤ 255 := byteAt_le _ _

/-- The integer `wrap 256 z` is `z` modulo `2 ^ 256`. -/
theorem wrap256_cast (z : Int) : ((wrap 256 z : Nat) : Int) = z % 2 ^ 256 := by
  unfold wrap
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- A multiple of `2 ^ k` below `2 ^ 256` leaves room for `2 ^ k` more. -/
theorem shl_mod_add_le {k y : Nat} (hk : k < 256) : (y <<< k) % 2 ^ 256 + 2 ^ k ≤ 2 ^ 256 := by
  have h1 : 2 ^ k ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ k ∣ (y <<< k) % 2 ^ 256 :=
    (Nat.dvd_mod_iff h1).2 (by rw [Nat.shiftLeft_eq]; exact Dvd.intro_left _ rfl)
  have hlt : (y <<< k) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨q, hq⟩ := h2
  obtain ⟨r, hr⟩ := h1
  rw [hq] at hlt ⊢
  rw [hr] at hlt ⊢
  have hqr : q < r := Nat.lt_of_mul_lt_mul_left hlt
  calc 2 ^ k * q + 2 ^ k = 2 ^ k * (q + 1) := by ring
    _ ≤ 2 ^ k * r := Nat.mul_le_mul_left _ hqr

/-- `shl k y` at 256 bits is in `shlTop k`, whatever `y` is. -/
theorem eval_shl_shlTop (k y : Nat) : (shlTop k).Sat (BinOp.eval .shl 256 k y) := by
  unfold shlTop
  split
  · rename_i hk
    have hlt : ¬ k ≥ 256 := by omega
    simp only [BinOp.eval, ite_eq_right hlt, Iv.Sat]
    have h1 := shl_mod_add_le (y := y) hk
    have h2 := wrap256_cast ((y <<< k : Nat) : Int)
    omega
  · rename_i hk
    have hge : k ≥ 256 := by omega
    simp only [BinOp.eval, ite_eq_left hge, Iv.Sat]
    omega

/-- A result of `binIv` is an interval of the result of the operation. -/
theorem binIv_sound {op : BinOp} {a b r : Iv} {x y : Nat} (h : binIv op a b = some r) (hx : a.Sat x) (hy : b.Sat y)
    (hx' : x < 2 ^ 256) (hy' : y < 2 ^ 256) : r.Sat (BinOp.eval op 256 x y) := by
  have hw : ∀ (bits n : Nat), n < 2 ^ bits → wrap bits (n : Int) = n := by
    intro bits n hn
    have h1 : (n : Int) % (2 ^ bits : Int) = n := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)
    unfold wrap
    rw [h1]
    simp
  unfold Iv.Sat at hx hy
  obtain ⟨hxl, hxh⟩ := hx
  obtain ⟨hyl, hyh⟩ := hy
  cases op
  case add =>
    by_cases hlt : a.hi + b.hi < 2 ^ 256
    · simp only [binIv, ite_eq_left hlt] at h
      cases h
      have e : BinOp.eval .add 256 x y = x + y := by
        simp only [BinOp.eval]
        rw [show ((x : Int) + y) = ((x + y : Nat) : Int) by omega]
        exact hw 256 (x + y) (by omega)
      simp only [e, Iv.Sat]
      omega
    · have h' : binIv .add a b = none := by simp only [binIv, ite_eq_right hlt]
      rw [h'] at h
      cases h
  case sub =>
    by_cases hle : b.hi ≤ a.lo
    · simp only [binIv, ite_eq_left hle] at h
      cases h
      have e : BinOp.eval .sub 256 x y = x - y := by
        simp only [BinOp.eval]
        rw [show ((x : Int) - y) = ((x - y : Nat) : Int) by omega]
        exact hw 256 (x - y) (by omega)
      simp only [e, Iv.Sat]
      omega
    · have h' : binIv .sub a b = none := by simp only [binIv, ite_eq_right hle]
      rw [h'] at h
      cases h
  case mul =>
    by_cases hlt : a.hi * b.hi < 2 ^ 256
    · simp only [binIv, ite_eq_left hlt] at h
      cases h
      have hm : x * y ≤ a.hi * b.hi := Nat.mul_le_mul hxh hyh
      have e : BinOp.eval .mul 256 x y = x * y := by
        simp only [BinOp.eval]
        rw [show ((x : Int) * y) = ((x * y : Nat) : Int) by norm_cast]
        exact hw 256 (x * y) (by omega)
      simp only [e, Iv.Sat]
      exact ⟨Nat.mul_le_mul hxl hyl, hm⟩
    · have h' : binIv .mul a b = none := by simp only [binIv, ite_eq_right hlt]
      rw [h'] at h
      cases h
  case and =>
    simp only [binIv] at h
    cases h
    simp only [BinOp.eval, Iv.Sat]
    have h1 : x &&& y ≤ x := Nat.and_le_left
    have h2 : x &&& y ≤ y := Nat.and_le_right
    omega
  case or =>
    simp only [binIv] at h
    cases h
    simp only [BinOp.eval, Iv.Sat]
    have hm : max a.hi b.hi < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := Nat.lt_log2_self
    have h1 : x ||| y < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := Nat.or_lt_two_pow (by omega) (by omega)
    have h2 : x ≤ x ||| y := Nat.left_le_or
    have h3 : y ≤ x ||| y := Nat.right_le_or
    omega
  case xor =>
    simp only [binIv] at h
    cases h
    simp only [BinOp.eval, Iv.Sat]
    have hm : max a.hi b.hi < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := Nat.lt_log2_self
    have h1 : x ^^^ y < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := Nat.xor_lt_two_pow (by omega) (by omega)
    omega
  case shl =>
    by_cases hp : a.lo = a.hi
    · have hxe : x = a.lo := by omega
      subst hxe
      by_cases hg : a.lo < 256 ∧ b.hi <<< a.lo < 2 ^ 256
      · simp only [binIv, ite_eq_left hp, ite_eq_left hg] at h
        cases h
        obtain ⟨h2, h3⟩ := hg
        have hs1 : b.lo <<< a.lo ≤ y <<< a.lo := by
          simp only [Nat.shiftLeft_eq]
          exact Nat.mul_le_mul_right _ hyl
        have hs2 : y <<< a.lo ≤ b.hi <<< a.lo := by
          simp only [Nat.shiftLeft_eq]
          exact Nat.mul_le_mul_right _ hyh
        have hlt : ¬ (a.lo ≥ 256) := by omega
        have e : BinOp.eval .shl 256 a.lo y = y <<< a.lo := by
          simp only [BinOp.eval, ite_eq_right hlt]
          exact hw 256 (y <<< a.lo) (by omega)
        simp only [e, Iv.Sat]
        exact ⟨hs1, hs2⟩
      · simp only [binIv, ite_eq_left hp, ite_eq_right hg] at h
        cases h
        exact eval_shl_shlTop _ _
    · have h' : binIv .shl a b = none := by simp only [binIv, ite_eq_right hp]
      rw [h'] at h
      cases h
  case shr =>
    simp only [binIv] at h
    cases h
    have hup : y >>> x ≤ b.hi >>> a.lo := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div hyh (Nat.pow_le_pow_right (by omega) hxl) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    have hlow : b.lo >>> a.hi ≤ y >>> x := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div hyl (Nat.pow_le_pow_right (by omega) hxh) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    simp only [BinOp.eval, Iv.Sat]
    generalize y >>> x = q at hup hlow ⊢
    generalize b.lo >>> a.hi = lo at hlow ⊢
    generalize b.hi >>> a.lo = hi at hup ⊢
    split_ifs <;> omega
  case evmUdiv =>
    by_cases hb : 0 < b.lo
    · simp only [binIv, ite_eq_left hb] at h
      cases h
      have hy0 : y ≠ 0 := by omega
      simp only [BinOp.eval, Iv.Sat, ite_eq_right hy0]
      exact ⟨Nat.div_le_div hxl hyh hy0, Nat.div_le_div hxh hyl (by omega)⟩
    · simp only [binIv, ite_eq_right hb] at h
      cases h
      simp only [BinOp.eval, Iv.Sat]
      have h1 : x / y ≤ x := Nat.div_le_self x y
      generalize x / y = q at h1 ⊢
      split_ifs <;> omega
  case evmUmod =>
    simp only [binIv] at h
    cases h
    simp only [BinOp.eval, Iv.Sat]
    have h1 : x % y ≤ x := Nat.mod_le x y
    split_ifs with hy0
    · omega
    · have h2 : x % y < y := Nat.mod_lt x (by omega)
      omega
  case evmByte =>
    simp only [binIv] at h
    cases h
    simp only [Iv.Sat]
    exact ⟨Nat.zero_le _, byteAt_le _ _⟩
  all_goals simp [binIv] at h

/-- Every operation at 256 bits gives a word on words (the generic divisions too, which H leaves stuck). -/
theorem eval_lt_two_pow256 {op : BinOp} {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    BinOp.eval op 256 x y < 2 ^ 256 := by
  have hpos : 0 < 2 ^ 256 := Nat.two_pow_pos 256
  have hu : ∀ u : Ethereum.UInt256, u.toNat < 2 ^ 256 := fun u => u.val.isLt
  cases op
  case add => exact wrap_lt _
  case sub => exact wrap_lt _
  case mul => exact wrap_lt _
  case and => exact lt_of_le_of_lt Nat.and_le_left hx
  case or => exact Nat.or_lt_two_pow hx hy
  case xor => exact Nat.xor_lt_two_pow hx hy
  case evmExp => exact hu _
  case evmByte => exact hu _
  case evmSignExtend => exact hu _
  all_goals simp only [BinOp.eval]
  all_goals split
  all_goals first
    | exact hpos
    | exact wrap_lt _
    | exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact lt_of_le_of_lt (Nat.mod_le _ _) hx
    | exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hy
    | (split <;> omega)

/-! ## The edges of a comparison -/

/-- The intervals of `x` and `y` given `x < y`. -/
def Iv.refLt (a b : Iv) : Iv × Iv := (a.meet ⟨0, b.hi - 1⟩, b.meet ⟨a.lo + 1, b.hi⟩)

/-- ... given `x ≥ y`. -/
def Iv.refGe (a b : Iv) : Iv × Iv := (a.meet ⟨b.lo, a.hi⟩, b.meet ⟨b.lo, a.hi⟩)

/-- ... given `x ≤ y`. -/
def Iv.refLe (a b : Iv) : Iv × Iv := (a.meet ⟨a.lo, b.hi⟩, b.meet ⟨a.lo, b.hi⟩)

/-- ... given `x > y`. -/
def Iv.refGt (a b : Iv) : Iv × Iv := (a.meet ⟨b.lo + 1, a.hi⟩, b.meet ⟨b.lo, a.hi - 1⟩)

/-- `a` without the point `p` where `p` is one of its ends (`a` itself otherwise: an interval cannot lose an inner point). -/
def Iv.dropPoint (a p : Iv) : Iv :=
  if p.lo = p.hi ∧ p.lo = a.lo then ⟨a.lo + 1, a.hi⟩
  else if p.lo = p.hi ∧ p.lo = a.hi then ⟨a.lo, a.hi - 1⟩
  else a

theorem Iv.refEq_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : x = y) :
    (a.meet b).Sat x ∧ (b.meet a).Sat y := by
  unfold Iv.Sat at hx hy
  simp only [Iv.meet, Iv.Sat]
  omega

theorem Iv.refNe_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : x ≠ y) :
    (a.dropPoint b).Sat x ∧ (b.dropPoint a).Sat y := by
  unfold Iv.Sat at hx hy
  unfold Iv.dropPoint
  constructor <;> split_ifs <;> simp only [Iv.Sat] <;> omega

theorem Iv.refLt_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : x < y) :
    (a.refLt b).1.Sat x ∧ (a.refLt b).2.Sat y := by
  unfold Iv.Sat at hx hy
  simp only [Iv.refLt, Iv.meet, Iv.Sat]
  omega

theorem Iv.refGe_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : y ≤ x) :
    (a.refGe b).1.Sat x ∧ (a.refGe b).2.Sat y := by
  unfold Iv.Sat at hx hy
  simp only [Iv.refGe, Iv.meet, Iv.Sat]
  omega

theorem Iv.refLe_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : x ≤ y) :
    (a.refLe b).1.Sat x ∧ (a.refLe b).2.Sat y := by
  unfold Iv.Sat at hx hy
  simp only [Iv.refLe, Iv.meet, Iv.Sat]
  omega

theorem Iv.refGt_sound {a b : Iv} {x y : Nat} (hx : a.Sat x) (hy : b.Sat y) (h : y < x) :
    (a.refGt b).1.Sat x ∧ (a.refGt b).2.Sat y := by
  unfold Iv.Sat at hx hy
  simp only [Iv.refGt, Iv.meet, Iv.Sat]
  omega

/-! ## Masks -/

/-- `m` is `2 ^ k - 1` for some `k`. -/
def isLowMask (m : Nat) : Bool := (m + 1) == 2 ^ Nat.log2 (m + 1)

theorem isLowMask_eq {m : Nat} (h : isLowMask m = true) : ∃ k, m = 2 ^ k - 1 := by
  refine ⟨Nat.log2 (m + 1), ?_⟩
  unfold isLowMask at h
  simp only [beq_iff_eq] at h
  omega

/-- `and x m` is `x` when `m` is a low mask that bounds `x`. -/
theorem and_mask_redundant {m x : Nat} {a : Iv} (hm : isLowMask m = true) (ha : a.hi ≤ m) (hx : a.Sat x) :
    x &&& m = x := by
  obtain ⟨k, hk⟩ := isLowMask_eq hm
  unfold Iv.Sat at hx
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt : x < 2 ^ k := by omega
  rw [hk]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hlt

/-- The same through `BinOp.eval`, the mask first or second. -/
theorem eval_and_mask_right {m x : Nat} {a : Iv} (hm : isLowMask m = true) (ha : a.hi ≤ m) (hx : a.Sat x) :
    BinOp.eval .and 256 x m = x := by
  simp only [BinOp.eval]
  exact and_mask_redundant hm ha hx

theorem eval_and_mask_left {m x : Nat} {a : Iv} (hm : isLowMask m = true) (ha : a.hi ≤ m) (hx : a.Sat x) :
    BinOp.eval .and 256 m x = x := by
  simp only [BinOp.eval]
  rw [Nat.and_comm]
  exact and_mask_redundant hm ha hx

end Fe.Sonatina.Cfg.RangeH
