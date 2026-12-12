import Fe.Sonatina.Stage3.Steps.ScalarCanonCheck
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Steps.KnownBits
import Fe.Sonatina.Steps.SchemasS
import Fe.Sonatina.Steps.SchemasI
import Fe.Sonatina.Steps.SchemasS2
import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.CastAlias

/-!
# The word identities `scalar_canonicalize` rewrites by (`s3/aggcomb`, tier 2)

`scalar_canonicalize` rewrites a statement of a word identity to a shorter one and removes the temporary it no longer reads:

| the statements (`t`, `v` values, `x` a value) | become |
|---|---|
| `t = shr k x; v = and t 255` (`k` a multiple of 8 up to 248) | `v = evm_byte ((248 - k) / 8) x` |
| `t = shl k x; v = sar k t` (`k` a multiple of 8, 8 to 248) | `v = evm_signextend ((248 - k) / 8) x` |
| `v = mul y 2^j`, `v = mul 2^j y` (`y` an operand, `j ≥ 1` as the pass's `nontrivial_pow2_shift`; the immediate on the left first) | `v = shl j y` |
| `v = evm_udiv y 2^j` (`j ≥ 1`) | `v = shr j y` |
| `v = evm_umod y 2^j` (`j ≥ 1`) | `v = and y (2^j - 1)` |
| `t = sar a x; v = sar b t` (`a`, `b` below 256) | `v = sar (min (a + b) 255) x` |
| `t = shr a x; v = shr b t` (`a + b` below 256) | `v = shr (a + b) x` |
| `t = shl a x; v = shl b t` (`a + b` below 256) | `v = shl (a + b) x` |
| `v = shr 248 x` | `v = evm_byte 0 x` |
| `v = eq x 0` (`x` declared `i256`) | `v = is_zero x` |
| `u = bitcast t i1; t = bitcast x i256` (`x` declared `i1`, or an `i1` immediate) | the uses of `u` read `x` (`CastAlias`) |
| `t = shl k c; v = sar k t` (`c` an operand) | `v = evm_signextend ((248 - k) / 8) c` |

(at `i256`).  `checkFunc f₁ f₂` is, as `KbAlias`'s, two hops:

* `rwFunc f₁` (**hop A**, `rwSim`): the statement `v` of each of these is replaced by its new instruction; the temporary stays.  The
  environments and states are equal, and no dominance is needed: the temporary is the statement just before (or before statements that
  keep the state and bind neither it nor the variable it reads, `keepsState`, `nextPrev`: a hoisted `sym_addr` between the two
  shifts of a pair), so what it computed is still in the environment and the state is still the one it ran in (`PrevFact`, `rwGo_sim`).  The identities are `BinOp.eval`
  equalities on words (`eval_byte`, `byte_pair`, `sext_pair`, `mul_shl`, `shl_shl`, `udiv_shr`, `umod_and`), true of a pointer operand
  too: none of the operations keeps a pointer's origin, they compute on its word (`binVal_L`, `binVal_R`; an `and` by `2^j - 1`,
  `j < 256`, is no `and` by the all-ones word, which alone keeps a pointer: `binVal_R_of`);
* the removal of the dead temporary (**hop B**) is `AdceH.checkFunc`.
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps Fe.Sonatina.Steps.Schemas

/-! ## Word identities -/

theorem ofNat_mod (n : Nat) : UInt256.ofNat n = UInt256.ofNat (n % W) := by
  unfold UInt256.ofNat
  simp [Fin.ofNat, W, UInt256.size]

theorem eval_byte {i : Nat} (n : Nat) (hi : i < 32) : BinOp.eval .evmByte 256 i n = byteW i (n % W) := by
  simp only [BinOp.eval]
  rw [ofNat_mod n]
  exact byteAt_toNat (lt_trans hi (by decide)) (Nat.mod_lt _ (by decide))

theorem eval_signextend {b : Nat} (n : Nat) (hb : b < 32) :
    BinOp.eval .evmSignExtend 256 b n = signextendW b (n % W) := by
  simp only [BinOp.eval]
  rw [ofNat_mod n]
  exact signextend_toNat (lt_trans hb (by decide)) (Nat.mod_lt _ (by decide))

theorem eval_shr (k n : Nat) : BinOp.eval .shr 256 k n = shrW k n := rfl

theorem eval_shl (k n : Nat) : BinOp.eval .shl 256 k n = shlW k n := by
  simp only [BinOp.eval, shlW, wrap_natCast]

theorem eval_mul (x y : Nat) : BinOp.eval .mul 256 x y = x * y % W := by
  simp only [BinOp.eval]
  exact_mod_cast wrap_natCast (x * y)

theorem eval_and (x y : Nat) : BinOp.eval .and 256 x y = x &&& y := rfl

theorem testBit_mod_W {n i : Nat} (hi : i < 256) : (n % W).testBit i = n.testBit i := by
  simp only [W]
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

/-- `(x >>> 8 (31 - i)) & 255` is byte `i`. -/
theorem byte_pair {i : Nat} (n : Nat) (hi : i < 32) :
    BinOp.eval .and 256 (BinOp.eval .shr 256 ((31 - i) * 8) n) 255 = BinOp.eval .evmByte 256 i n := by
  rw [eval_byte n hi, eval_and, eval_shr]
  simp only [byteW, if_neg (show ¬ 31 < i by omega), shrW, if_neg (show ¬ 256 ≤ (31 - i) * 8 by omega)]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases ht : t < 8
  · rw [testBit_mod_W (by omega)]
  · rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [ht]

theorem shlW_lt' (s y : Nat) : shlW s y < W := by
  unfold shlW
  split
  · exact by decide
  · exact Nat.mod_lt _ (by simp [W])

/-- `sar k (shl k x)` is the sign extension from bit `255 - k`, `k = 248 - 8 b`. -/
theorem sext_pair {b : Nat} (n : Nat) (hb : b < 31) :
    BinOp.eval .sar 256 (248 - 8 * b) (BinOp.eval .shl 256 (248 - 8 * b) n) = BinOp.eval .evmSignExtend 256 b n := by
  have hs : 248 - 8 * b < 256 := by omega
  rw [eval_shl, eval_signextend n (by omega), sar_eq (shlW_lt' _ _)]
  have hy : n % W < W := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [testBit_sarW (shlW_lt' _ _) hs hi, testBit_signextendW hy (by omega) hi]
    have hsh : ∀ j, j < 256 → (shlW (248 - 8 * b) n).testBit j =
        (decide (248 - 8 * b ≤ j) && n.testBit (j - (248 - 8 * b))) := fun j hj => testBit_shlW hs hj
    split
    · next h1 =>
      rw [hsh _ h1, if_pos (by omega), testBit_mod_W (by omega)]
      simp only [show 248 - 8 * b ≤ 248 - 8 * b + i by omega, decide_true, Bool.true_and]
      congr 1; omega
    · next h1 =>
      rw [hsh 255 (by omega), if_neg (by omega), testBit_mod_W (by omega)]
      simp only [show 248 - 8 * b ≤ 255 by omega, decide_true, Bool.true_and]
      congr 1; omega
  · rw [testBit_hi (sarW_lt (shlW_lt' _ _)) (by omega)]
    have h1 : signextendW b (n % W) < W := by
      have := Op2.eval_lt .signextend (x := b) (y := n % W) (lt_trans (show b < 32 by omega) (by decide)) hy
      simpa [Op2.eval] using this
    rw [testBit_hi h1 (by omega)]

/-- A multiplication by `2 ^ j` is a shift. -/
theorem mul_shl {j : Nat} (hj : j < 256) (n : Nat) : BinOp.eval .mul 256 n (2 ^ j) = BinOp.eval .shl 256 j n := by
  rw [eval_mul, eval_shl]
  unfold shlW
  rw [if_neg (by omega), Nat.shiftLeft_eq]

theorem mul_shl' {j : Nat} (hj : j < 256) (n : Nat) : BinOp.eval .mul 256 (2 ^ j) n = BinOp.eval .shl 256 j n := by
  rw [← mul_shl hj n, eval_mul, eval_mul, Nat.mul_comm]

/-- An EVM division by `2 ^ j` is a shift. -/
theorem udiv_shr {j : Nat} (hj : j < 256) (n : Nat) : BinOp.eval .evmUdiv 256 n (2 ^ j) = BinOp.eval .shr 256 j n := by
  simp only [BinOp.eval]
  rw [if_neg (Nat.two_pow_pos j).ne', if_neg (by omega), Nat.shiftRight_eq_div_pow]

/-- An EVM remainder by `2 ^ j` is a mask. -/
theorem umod_and (j n : Nat) : BinOp.eval .evmUmod 256 n (2 ^ j) = BinOp.eval .and 256 n (2 ^ j - 1) := by
  simp only [BinOp.eval]
  rw [if_neg (Nat.two_pow_pos j).ne', Nat.and_two_pow_sub_one_eq_mod]

theorem shr_shr {a b : Nat} (hab : a + b < 256) (n : Nat) :
    BinOp.eval .shr 256 b (BinOp.eval .shr 256 a n) = BinOp.eval .shr 256 (a + b) n := by
  simp only [eval_shr, shrW, if_neg (show ¬ 256 ≤ a by omega), if_neg (show ¬ 256 ≤ b by omega),
    if_neg (show ¬ 256 ≤ a + b by omega)]
  exact (Nat.shiftRight_add n a b).symm

theorem shl_shl {a b : Nat} (hab : a + b < 256) (n : Nat) :
    BinOp.eval .shl 256 b (BinOp.eval .shl 256 a n) = BinOp.eval .shl 256 (a + b) n := by
  simp only [eval_shl, shlW, if_neg (show ¬ 256 ≤ a by omega), if_neg (show ¬ 256 ≤ b by omega),
    if_neg (show ¬ 256 ≤ a + b by omega), Nat.shiftLeft_eq, Nat.pow_add]
  rw [Nat.mod_mul_mod, Nat.mul_assoc]

/-- `shr 248` of a word is its top byte.  The word must be below `2 ^ 256`: `evm_byte` reads `n % 2 ^ 256` and `shr` reads `n`
    (`n = 2 ^ 256` gives `256` and `0`, `shr_byte0_wrap`). -/
theorem shr_byte0 {n : Nat} (hn : n < W) : BinOp.eval .shr 256 248 n = BinOp.eval .evmByte 256 0 n := by
  rw [eval_byte n (by decide), eval_shr, Nat.mod_eq_of_lt hn]
  simp only [byteW, shrW, if_neg (show ¬ 31 < 0 by omega), if_neg (show ¬ 256 ≤ 248 by omega)]
  rw [show (31 - 0) * 8 = 248 from rfl, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
  exact lt_of_lt_of_eq hn (by decide)

/-- Without the bound the two differ. -/
theorem shr_byte0_wrap : BinOp.eval .shr 256 248 W ≠ BinOp.eval .evmByte 256 0 W := by
  rw [eval_byte W (by decide), eval_shr]
  decide +kernel

/-- Two arithmetic shifts are one, saturating at 255, of a word. -/
theorem sar_sar {a b : Nat} (ha : a < 256) (hb : b < 256) {n : Nat} (hn : n < W) :
    BinOp.eval .sar 256 b (BinOp.eval .sar 256 a n) = BinOp.eval .sar 256 (min (a + b) 255) n := by
  rw [sar_eq hn, sar_eq (sarW_lt hn), sar_eq hn]
  have hc : min (a + b) 255 < 256 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [testBit_sarW (sarW_lt hn) hb hi, testBit_sarW hn hc hi]
    by_cases h1 : b + i < 256
    · rw [if_pos h1, testBit_sarW hn ha h1]
      by_cases h2 : a + (b + i) < 256
      · have h3 : min (a + b) 255 + i < 256 := by omega
        rw [if_pos h2, if_pos h3]
        congr 1
        omega
      · rw [if_neg h2]
        by_cases h3 : min (a + b) 255 + i < 256
        · rw [if_pos h3]
          congr 1
          omega
        · rw [if_neg h3]
    · rw [if_neg h1, testBit_sarW hn ha (show 255 < 256 by omega)]
      have h3 : ¬ min (a + b) 255 + i < 256 := by omega
      rw [if_neg h3]
      by_cases h2 : a + 255 < 256
      · rw [if_pos h2]
        congr 1
        omega
      · rw [if_neg h2]
  · rw [testBit_hi (sarW_lt (sarW_lt hn)) (by omega), testBit_hi (sarW_lt hn) (by omega)]

/-- A scalar of 256 bits that fits a type has a word below `2 ^ 256`. -/
theorem word_lt_of_fits {structs : List (String × List Ty)} {ty : Ty} {xv : H.Val} (st : H.State)
    (hs : xv.isScalar = true) (hb : xv.bits = 256) (hf : xv.fitsIn structs ty = true) : st.word xv < W := by
  cases xv with
  | int bits n =>
    simp only [H.Val.bits] at hb
    subst hb
    rw [H.Val.fitsIn_eq_fits_of_scalar hs] at hf
    show n < 2 ^ 256
    cases ty <;> simp [H.Val.fits] at hf
    all_goals first | exact hf | (obtain ⟨h1, h2⟩ := hf; subst h1; exact h2) | exact hf.2
  | ptr b o => exact Nat.mod_lt _ (by decide)
  | agg fs => simp [H.Val.isScalar] at hs
  | cref g ty p => simp [H.Val.isScalar] at hs

/-- The declared values of the environment that are words have a word below `2 ^ 256`. -/
def WordsLt (D : List (Nat × Ty)) (e : HEnv) : Prop :=
  ∀ x ty xv, (x, ty) ∈ D → e[x]? = some xv → xv.isScalar = true → xv.bits = 256 → ∀ st : H.State, st.word xv < W

theorem wordsLt_of_fits {c : H.Ctx} {f : HFunc} {e : HEnv} (hf : EnvFits c.structs f e) : WordsLt (Cfg.declsOf f) e := by
  intro x ty xv hty hxe hs hb st
  exact word_lt_of_fits st hs hb (hf x ty xv hty hxe)

/-- The values declared `i256` of the environment that are scalars are of 256 bits. -/
def Bits256 (D : List (Nat × Ty)) (e : HEnv) : Prop :=
  ∀ x xv, (x, Ty.int 256) ∈ D → e[x]? = some xv → xv.isScalar = true → xv.bits = 256

theorem bits256_of_fits {c : H.Ctx} {f : HFunc} {e : HEnv} (hf : EnvFits c.structs f e) : Bits256 (Cfg.declsOf f) e := by
  intro x xv hx hxe hs
  have hfit := hf x (Ty.int 256) xv hx hxe
  cases xv with
  | int bits n =>
    rw [H.Val.fitsIn_eq_fits_of_scalar hs] at hfit
    simp [H.Val.fits] at hfit
    simp [H.Val.bits, hfit.1]
  | ptr b o => rfl
  | agg fs => simp [H.Val.isScalar] at hs
  | cref g ty p => simp [H.Val.isScalar] at hs

/-! ## The operations on words, on a pointer or an integer operand -/

/-- The operations whose result on a pointer operand is that on its word: `binVal` keeps no origin. -/
def PtrFree (op : BinOp) : Prop :=
  op = .shr ∨ op = .shl ∨ op = .sar ∨ op = .mul ∨ op = .evmByte ∨ op = .evmSignExtend

theorem PtrFree.not_generic {op : BinOp} (h : PtrFree op) : op.generic = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem PtrFree.ptrBin {op : BinOp} (h : PtrFree op) (b o k : Nat) (f : Bool) : H.ptrBin op b o k f = none := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.ptrBin]

theorem binVal_L {st : H.State} {op : BinOp} (hop : PtrFree op) {a : Nat} {x : H.Val} (hx : x.isScalar = true) :
    H.binVal st op (.int 256 a) x = if x.bits = 256 then some (.int 256 (op.eval 256 a (st.word x))) else none := by
  cases x with
  | int bits n =>
    by_cases hb : bits = 256
    · subst hb
      simp [H.binVal, hop.not_generic, H.Val.bits, H.State.word, H.Val.word]
    · simp [H.binVal, hop.not_generic, H.Val.bits, hb, Ne.symm hb]
  | ptr b o =>
    simp [H.binVal, hop.not_generic, H.Val.bits, hop.ptrBin]
  | agg fs => simp [H.Val.isScalar] at hx
  | cref g ty p => simp [H.Val.isScalar] at hx

/-- An operation by an immediate on the right that keeps no pointer's origin at that immediate computes on the word. -/
theorem binVal_R_of {st : H.State} {op : BinOp} (hg : op.generic = false) {b : Nat}
    (hp : ∀ blk o, H.ptrBin op blk o b true = none) {x : H.Val} (hx : x.isScalar = true) :
    H.binVal st op x (.int 256 b) = if x.bits = 256 then some (.int 256 (op.eval 256 (st.word x) b)) else none := by
  cases x with
  | int bits n =>
    by_cases hb : bits = 256
    · subst hb
      simp [H.binVal, hg, H.Val.bits, H.State.word, H.Val.word]
    · simp [H.binVal, hg, H.Val.bits, hb]
  | ptr b' o =>
    simp [H.binVal, hg, H.Val.bits, hp]
  | agg fs => simp [H.Val.isScalar] at hx
  | cref g ty p => simp [H.Val.isScalar] at hx

theorem binVal_R {st : H.State} {op : BinOp} (hop : PtrFree op) {b : Nat} {x : H.Val} (hx : x.isScalar = true) :
    H.binVal st op x (.int 256 b) = if x.bits = 256 then some (.int 256 (op.eval 256 (st.word x) b)) else none :=
  binVal_R_of hop.not_generic (fun blk o => hop.ptrBin blk o b true) hx

/-- `and` by `2 ^ j - 1`, `j < 256`, keeps no pointer's origin (only the all-ones mask does). -/
theorem ptrBin_and_mask {j : Nat} (hj : j < 256) (blk o : Nat) : H.ptrBin .and blk o (2 ^ j - 1) true = none := by
  have h1 : 2 ^ j < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hj
  have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simp only [H.ptrBin]
  rw [if_neg (by omega)]

/-- A binary instruction that gives values: its operands are scalars that evaluate, and `binVal` gives the value; it keeps the
    state. -/
theorem stepInst_bin_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {op : BinOp} {a b : Operand}
    {vals : List H.Val} :
    H.stepInst c I e st (.base (.bin op a b)) = .ok vals st₁ ↔
      ∃ x y v, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧
        H.binVal st op x y = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hb : H.evalOp e b with
      | none => simp [hx, hb]
      | some y =>
        cases hy : y.isScalar with
        | false => simp [hx, hy, hb]
        | true =>
          cases hv : H.binVal st op x y with
          | none => simp [hx, hy, hv]
          | some v =>
            simp [hx, hy, hv]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem stepInst_bin_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand}
    {x : Exit World} : H.stepInst c I e st (.base (.bin op a b)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      cases H.binVal st op x' y <;> simp

theorem stepInst_bin_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} :
    H.stepInst c I e st (.base (.bin op a b)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      cases H.binVal st op x' y <;> simp

theorem stepInst_isZero_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {a : Operand}
    {vals : List H.Val} :
    H.stepInst c I e st (.base (.isZero a)) = .ok vals st₁ ↔
      ∃ x, H.evalOp e a = some x ∧ x.isScalar = true ∧
        vals = [.int 1 (if st.word x == 0 then 1 else 0)] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      simp [hx]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem stepInst_cmp_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {cop : CmpOp} {a b : Operand}
    {vals : List H.Val} :
    H.stepInst c I e st (.base (.cmp cop a b)) = .ok vals st₁ ↔
      ∃ x y, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧
        x.bits = y.bits ∧
        vals = [.int 1 (if cop.eval x.bits (st.word x) (st.word y) then 1 else 0)] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hb : H.evalOp e b with
      | none => simp [hx]
      | some y =>
        cases hy : y.isScalar with
        | false => simp [hx, hy]
        | true =>
          by_cases hbits : x.bits = y.bits
          · simp [hx, hy, hbits]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
          · simp [hx, hy, hbits]

theorem stepInst_isZero_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand}
    {x : Exit World} : H.stepInst c I e st (.base (.isZero a)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' => cases x'.isScalar <;> simp

theorem stepInst_isZero_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} :
    H.stepInst c I e st (.base (.isZero a)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' => cases x'.isScalar <;> simp

/-- An instruction the rewrites produce: a binary operation or `is_zero`.  It gives values or is stuck. -/
def Pure (i : HInst) : Prop := (∃ op a b, i = .base (.bin op a b)) ∨ ∃ a, i = .base (.isZero a)

theorem pure_ok {c : H.Ctx} {I : ExecutionEnv} {i : HInst} (hp : Pure i) {ds : List (Nat × Ty)} {e : HEnv}
    {st st₁ : H.State} {vs : List H.Val} (hs : HStep c I e st ⟨ds, i⟩ (.ok vs st₁)) :
    H.stepInst c I e st i = .ok vs st₁ := by
  rcases hp with ⟨op, a, b, rfl⟩ | ⟨a, rfl⟩ <;>
  (cases hs with
    | ok hi => exact hi
    | alloca hs' _ _ _ => cases hs'
    | objAlloc hs' _ _ _ => cases hs'
    | malloc hs' _ _ _ _ _ => cases hs')

theorem pure_halt {c : H.Ctx} {I : ExecutionEnv} {i : HInst} (hp : Pure i) {ds : List (Nat × Ty)} {e : HEnv}
    {st : H.State} {x : H.Outcome} (hs : HStep c I e st ⟨ds, i⟩ (.halt x)) : False := by
  rcases hp with ⟨op, a, b, rfl⟩ | ⟨a, rfl⟩
  · cases hs with
    | exit hi => exact stepInst_bin_not_exit hi
    | ub hi => exact stepInst_bin_not_ub hi
    | exhausted hs' _ _ _ => cases hs'
  · cases hs with
    | exit hi => exact stepInst_isZero_not_exit hi
    | ub hi => exact stepInst_isZero_not_ub hi
    | exhausted hs' _ _ _ => cases hs'

/-! ## The rewrites -/

/-- What a statement just before this one has left in the environment and the state: a `shr` or `shl` of an immediate by a
    value gave its result, which is bound, and running it again gives it. -/
def PrevFact (prev : Option HStmt) (e : HEnv) (st : H.State) : Prop :=
  ∀ (op : BinOp) (k : Nat) (xo : Operand) (t : Nat) (ty : Ty),
    prev = some ⟨[(t, ty)], .base (.bin op (.imm 256 k) xo)⟩ →
    (op = .shr ∨ op = .shl ∨ op = .sar) → (∀ x, xo = .var x → x ≠ t) →
    ∃ xv w, H.evalOp e xo = some xv ∧ xv.isScalar = true ∧ e[t]? = some w ∧ H.binVal st op (.int 256 k) xv = some w

theorem pow2?_spec {c j : Nat} (h : pow2? c = some j) : j < 256 ∧ 2 ^ j = c := by
  have := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp hm, by simpa using this⟩

theorem binOf?_eq {s : HStmt} {v : Nat} {ty : Ty} {op : BinOp} {a b : Operand}
    (h : binOf? s = some (v, ty, op, a, b)) : s = ⟨[(v, ty)], .base (.bin op a b)⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty'⟩, _ | ⟨d₂, ds⟩⟩ <;> try (simp [binOf?] at h; done)
  cases i with
  | base b' =>
    cases b' <;> try (simp [binOf?] at h; done)
    simp only [binOf?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  | _ => simp [binOf?] at h

theorem notVar_iff {xo : Operand} {t : Nat} : notVar xo t = true ↔ ∀ x, xo = .var x → x ≠ t := by
  cases xo with
  | var y => simp [notVar]
  | imm n m => simp [notVar]

theorem shiftOf?_spec {o : Operand} {j : Nat} (h : shiftOf? o = some j) : ∃ c, o = .imm 256 c ∧ pow2? c = some j := by
  unfold shiftOf? at h
  split at h
  · next c =>
    refine ⟨c, rfl, ?_⟩
    cases hp : pow2? c with
    | none => simp [hp] at h
    | some j' =>
      rw [hp] at h
      obtain rfl : j' = j := by
        by_cases hz : (j' != 0) = true
        · simpa [Option.filter, hz] using h
        · simp [Option.filter, hz] at h
      rfl
  · cases h

theorem cmpOf?_eq {s : HStmt} {v : Nat} {ty : Ty} {op : CmpOp} {a b : Operand}
    (h : cmpOf? s = some (v, ty, op, a, b)) : s = ⟨[(v, ty)], .base (.cmp op a b)⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty'⟩, _ | ⟨d₂, ds⟩⟩ <;> try (simp [cmpOf?] at h; done)
  cases i with
  | base b' =>
    cases b' <;> try (simp [cmpOf?] at h; done)
    simp only [cmpOf?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  | _ => simp [cmpOf?] at h

/-! ## The rewrites are sound -/

/-- The rewrites, as relations: the statement before, the statement, and the instruction it becomes. -/
inductive Rw (D : List (Nat × Ty)) : Option HStmt → HStmt → HInst → Prop
  | byte {v t k x : Nat} {ty ty' : Ty} (hx : x ≠ t) (hk : k % 8 = 0) (hk' : k ≤ 248) :
      Rw D (some ⟨[(t, ty')], .base (.bin .shr (.imm 256 k) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .and (.var t) (.imm 256 255))⟩
        (.base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)))
  | sext {v t k : Nat} {xo : Operand} {ty ty' : Ty} (hx : ∀ x, xo = .var x → x ≠ t) (hk : k % 8 = 0) (hk1 : 8 ≤ k)
      (hk2 : k ≤ 248) :
      Rw D (some ⟨[(t, ty')], .base (.bin .shl (.imm 256 k) xo)⟩)
        ⟨[(v, ty)], .base (.bin .sar (.imm 256 k) (.var t))⟩
        (.base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) xo))
  | sarsar {v t a b x : Nat} {ty ty' : Ty} (hx : x ≠ t) (ha : a < 256) (hb : b < 256) (hd : ∃ ty'', (x, ty'') ∈ D) :
      Rw D (some ⟨[(t, ty')], .base (.bin .sar (.imm 256 a) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .sar (.imm 256 b) (.var t))⟩
        (.base (.bin .sar (.imm 256 (min (a + b) 255)) (.var x)))
  | shrshr {v t a b x : Nat} {ty ty' : Ty} (hx : x ≠ t) (hab : a + b < 256) :
      Rw D (some ⟨[(t, ty')], .base (.bin .shr (.imm 256 a) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .shr (.imm 256 b) (.var t))⟩
        (.base (.bin .shr (.imm 256 (a + b)) (.var x)))
  | shlshl {v t a b x : Nat} {ty ty' : Ty} (hx : x ≠ t) (hab : a + b < 256) :
      Rw D (some ⟨[(t, ty')], .base (.bin .shl (.imm 256 a) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .shl (.imm 256 b) (.var t))⟩
        (.base (.bin .shl (.imm 256 (a + b)) (.var x)))
  | byte0 {prev : Option HStmt} {v x : Nat} {ty : Ty} (hd : ∃ ty', (x, ty') ∈ D) :
      Rw D prev ⟨[(v, ty)], .base (.bin .shr (.imm 256 248) (.var x))⟩ (.base (.bin .evmByte (.imm 256 0) (.var x)))
  | eqz {prev : Option HStmt} {v x : Nat} {ty : Ty} (hd : (x, Ty.int 256) ∈ D) :
      Rw D prev ⟨[(v, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩ (.base (.isZero (.var x)))
  | mulR {prev : Option HStmt} {v c j : Nat} {xo : Operand} {ty : Ty} (hj : pow2? c = some j) :
      Rw D prev ⟨[(v, ty)], .base (.bin .mul xo (.imm 256 c))⟩ (.base (.bin .shl (.imm 256 j) xo))
  | mulL {prev : Option HStmt} {v c j : Nat} {xo : Operand} {ty : Ty} (hj : pow2? c = some j) :
      Rw D prev ⟨[(v, ty)], .base (.bin .mul (.imm 256 c) xo)⟩ (.base (.bin .shl (.imm 256 j) xo))
  | udiv {prev : Option HStmt} {v c j : Nat} {xo : Operand} {ty : Ty} (hj : pow2? c = some j) :
      Rw D prev ⟨[(v, ty)], .base (.bin .evmUdiv xo (.imm 256 c))⟩ (.base (.bin .shr (.imm 256 j) xo))
  | umod {prev : Option HStmt} {v c j : Nat} {xo : Operand} {ty : Ty} (hj : pow2? c = some j) :
      Rw D prev ⟨[(v, ty)], .base (.bin .evmUmod xo (.imm 256 c))⟩ (.base (.bin .and xo (.imm 256 (2 ^ j - 1))))

theorem Rw.pure {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : Rw D prev s i') : Pure i' := by
  cases h <;> first | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩

theorem byteRw_spec {t : Nat} {p : HStmt} {i' : HInst} (h : byteRw t p = some i') :
    ∃ (ty' : Ty) (k x : Nat), p = ⟨[(t, ty')], .base (.bin .shr (.imm 256 k) (.var x))⟩ ∧ x ≠ t ∧ k % 8 = 0 ∧
      k ≤ 248 ∧ i' = .base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)) := by
  unfold byteRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a, b⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a <;> try (simp at h; done)
    cases b <;> try (simp at h; done)
    next w k x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && k % 8 == 0 && decide (k ≤ 248)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨ht, hw⟩, hx⟩, hk⟩, hk'⟩ := hc
        subst ht hw
        exact ⟨ty', k, x, binOf?_eq hb, hx, hk, hk', (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem sextRw_spec {k' t : Nat} {p : HStmt} {i' : HInst} (h : sextRw k' t p = some i') :
    ∃ (ty' : Ty) (k : Nat) (xo : Operand), p = ⟨[(t, ty')], .base (.bin .shl (.imm 256 k) xo)⟩ ∧
      (∀ x, xo = .var x → x ≠ t) ∧ k = k' ∧ k % 8 = 0 ∧ 8 ≤ k ∧ k ≤ 248 ∧
      i' = .base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) xo) := by
  unfold sextRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a, b⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a <;> try (simp at h; done)
    next w k =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && notVar b t && k == k' && k % 8 == 0 && decide (8 ≤ k) && decide (k ≤ 248)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨ht, hw⟩, hx⟩, hkk⟩, hk⟩, hk1⟩, hk2⟩ := hc
        subst ht hw
        exact ⟨ty', k, b, binOf?_eq hb, notVar_iff.mp hx, hkk, hk, hk1, hk2, (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem sarRw_spec {D : List (Nat × Ty)} {b t : Nat} {p : HStmt} {i' : HInst} (h : sarRw D b t p = some i') :
    ∃ (ty' : Ty) (a x : Nat), p = ⟨[(t, ty')], .base (.bin .sar (.imm 256 a) (.var x))⟩ ∧ x ≠ t ∧ a < 256 ∧ b < 256 ∧
      (∃ ty'', (x, ty'') ∈ D) ∧ i' = .base (.bin .sar (.imm 256 (min (a + b) 255)) (.var x)) := by
  unfold sarRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a₁, a₂⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a₁ <;> try (simp at h; done)
    cases a₂ <;> try (simp at h; done)
    next w a x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && decide (a < 256) && decide (b < 256) && D.any (·.1 == x)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨ht, hw⟩, hx⟩, ha⟩, hb'⟩, hd⟩ := hc
        subst ht hw
        obtain ⟨⟨y, ty''⟩, hm, hy⟩ := List.any_eq_true.mp hd
        simp only [beq_iff_eq] at hy
        exact ⟨ty', a, x, binOf?_eq hb, hx, ha, hb', ⟨ty'', hy ▸ hm⟩, (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem shrRw_spec {b t : Nat} {p : HStmt} {i' : HInst} (h : shrRw b t p = some i') :
    ∃ (ty' : Ty) (a x : Nat), p = ⟨[(t, ty')], .base (.bin .shr (.imm 256 a) (.var x))⟩ ∧ x ≠ t ∧ a + b < 256 ∧
      i' = .base (.bin .shr (.imm 256 (a + b)) (.var x)) := by
  unfold shrRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a₁, a₂⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a₁ <;> try (simp at h; done)
    cases a₂ <;> try (simp at h; done)
    next w a x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && decide (a + b < 256)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨ht, hw⟩, hx⟩, hab⟩ := hc
        subst ht hw
        exact ⟨ty', a, x, binOf?_eq hb, hx, hab, (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem shlRw_spec {b t : Nat} {p : HStmt} {i' : HInst} (h : shlRw b t p = some i') :
    ∃ (ty' : Ty) (a x : Nat), p = ⟨[(t, ty')], .base (.bin .shl (.imm 256 a) (.var x))⟩ ∧ x ≠ t ∧ a + b < 256 ∧
      i' = .base (.bin .shl (.imm 256 (a + b)) (.var x)) := by
  unfold shlRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a₁, a₂⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a₁ <;> try (simp at h; done)
    cases a₂ <;> try (simp at h; done)
    next w a x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && decide (a + b < 256)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨ht, hw⟩, hx⟩, hab⟩ := hc
        subst ht hw
        exact ⟨ty', a, x, binOf?_eq hb, hx, hab, (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem byte0Rw_spec {D : List (Nat × Ty)} {b x : Nat} {i' : HInst} (h : byte0Rw D b x = some i') :
    b = 248 ∧ (∃ ty', (x, ty') ∈ D) ∧ i' = .base (.bin .evmByte (.imm 256 0) (.var x)) := by
  unfold byte0Rw at h
  by_cases hc : (b == 248 && D.any (·.1 == x)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hb, hd⟩ := hc
    obtain ⟨⟨y, ty''⟩, hm, hy⟩ := List.any_eq_true.mp hd
    simp only [beq_iff_eq] at hy
    exact ⟨hb, ⟨ty'', hy ▸ hm⟩, (Option.some.inj h).symm⟩
  · rw [if_neg hc] at h
    cases h

theorem mulRw_spec {a b : Operand} {i' : HInst} (h : mulRw a b = some i') :
    (∃ c j, a = .imm 256 c ∧ pow2? c = some j ∧ i' = .base (.bin .shl (.imm 256 j) b)) ∨
      ∃ c j, b = .imm 256 c ∧ pow2? c = some j ∧ i' = .base (.bin .shl (.imm 256 j) a) := by
  unfold mulRw at h
  cases ha : shiftOf? a with
  | some j =>
    simp only [ha, Option.some.injEq] at h
    obtain ⟨c, rfl, hc⟩ := shiftOf?_spec ha
    exact .inl ⟨c, j, rfl, hc, h.symm⟩
  | none =>
    cases hb : shiftOf? b with
    | none => simp [ha, hb] at h
    | some j =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at h
      obtain ⟨c, rfl, hc⟩ := shiftOf?_spec hb
      exact .inr ⟨c, j, rfl, hc, h.symm⟩

theorem udivRw_spec {a b : Operand} {i' : HInst} (h : udivRw a b = some i') :
    ∃ c j, b = .imm 256 c ∧ pow2? c = some j ∧ i' = .base (.bin .shr (.imm 256 j) a) := by
  unfold udivRw at h
  cases hd : shiftOf? b with
  | none => simp [hd] at h
  | some j =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    obtain ⟨c, rfl, hc⟩ := shiftOf?_spec hd
    exact ⟨c, j, rfl, hc, h.symm⟩

theorem umodRw_spec {a b : Operand} {i' : HInst} (h : umodRw a b = some i') :
    ∃ c j, b = .imm 256 c ∧ pow2? c = some j ∧ i' = .base (.bin .and a (.imm 256 (2 ^ j - 1))) := by
  unfold umodRw at h
  cases hd : shiftOf? b with
  | none => simp [hd] at h
  | some j =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    obtain ⟨c, rfl, hc⟩ := shiftOf?_spec hd
    exact ⟨c, j, rfl, hc, h.symm⟩

theorem rewriteBin_rw {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst}
    (h : rewriteBin D prev s = some i') : Rw D prev s i' := by
  unfold rewriteBin at h
  cases hb : binOf? s with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨v, ty, op, a, b⟩ := r
    rw [hb] at h
    have hs := binOf?_eq hb
    subst hs
    cases op <;> try (simp at h; done)
    case and =>
      cases a <;> try (simp at h; done)
      cases b <;> try (simp at h; done)
      next t w c =>
        dsimp only at h
        by_cases hc : (w == 256 && c == 255) = true
        · rw [if_pos hc] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hw, hc⟩ := hc
          subst hw hc
          cases prev with
          | none => simp at h
          | some p =>
            obtain ⟨ty', k, x, rfl, hx, hk, hk', rfl⟩ := byteRw_spec (by simpa using h)
            exact .byte hx hk hk'
        · rw [if_neg hc] at h
          cases h
    case mul =>
      dsimp only at h
      rcases mulRw_spec h with ⟨c, j, rfl, hj, rfl⟩ | ⟨c, j, rfl, hj, rfl⟩
      · exact .mulL hj
      · exact .mulR hj
    case evmUdiv =>
      dsimp only at h
      obtain ⟨c, j, rfl, hj, rfl⟩ := udivRw_spec h
      exact .udiv hj
    case evmUmod =>
      dsimp only at h
      obtain ⟨c, j, rfl, hj, rfl⟩ := umodRw_spec h
      exact .umod hj
    case sar =>
      cases a <;> try (simp at h; done)
      next w k =>
        cases b <;> try (simp at h; done)
        next t =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            cases prev with
            | none => simp at h
            | some p =>
              cases hs : sextRw k t p with
              | some i =>
                simp only [Option.bind_some, hs, Option.some.injEq] at h
                subst h
                obtain ⟨ty', k', xo, rfl, hx, rfl, hk, hk1, hk2, rfl⟩ := sextRw_spec hs
                exact .sext hx hk hk1 hk2
              | none =>
                simp only [Option.bind_some, hs] at h
                obtain ⟨ty', a, x, rfl, hx, ha, hb, hd, rfl⟩ := sarRw_spec h
                exact .sarsar hx ha hb hd
          · rw [if_neg hc] at h
            cases h
    case shl =>
      cases a <;> try (simp at h; done)
      next w k =>
        cases b <;> try (simp at h; done)
        next t =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            obtain ⟨p, hp, hsp⟩ := Option.bind_eq_some_iff.mp h
            subst hp
            obtain ⟨ty', a, x, rfl, hx, hab, rfl⟩ := shlRw_spec hsp
            exact .shlshl hx hab
          · rw [if_neg hc] at h
            cases h
    case shr =>
      cases a <;> try (simp at h; done)
      next w k =>
        cases b <;> try (simp at h; done)
        next t =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            cases hs : prev.bind (shrRw k t) with
            | some i =>
              simp only [hs, Option.some.injEq] at h
              subst h
              obtain ⟨p, hp, hsp⟩ := Option.bind_eq_some_iff.mp hs
              subst hp
              obtain ⟨ty', a, x, rfl, hx, hab, rfl⟩ := shrRw_spec hsp
              exact .shrshr hx hab
            | none =>
              simp only [hs] at h
              obtain ⟨rfl, hd, rfl⟩ := byte0Rw_spec h
              exact .byte0 hd
          · rw [if_neg hc] at h
            cases h

theorem eqzRw_spec {D : List (Nat × Ty)} {s : HStmt} {i' : HInst} (h : eqzRw D s = some i') :
    ∃ (v x : Nat) (ty : Ty), s = ⟨[(v, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩ ∧ (x, Ty.int 256) ∈ D ∧
      i' = .base (.isZero (.var x)) := by
  unfold eqzRw at h
  cases hb : cmpOf? s with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨v, ty, op, a, b⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a <;> try (simp at h; done)
    cases b <;> try (simp at h; done)
    next x w c =>
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hw, hc0⟩, hd⟩ := hc
        subst hw hc0
        exact ⟨v, x, ty, cmpOf?_eq hb, hd, (Option.some.inj h).symm⟩
      · cases h

theorem rewriteInst_rw {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst}
    (h : rewriteInst D prev s = some i') : Rw D prev s i' := by
  unfold rewriteInst at h
  cases hb : rewriteBin D prev s with
  | some i =>
    rw [hb] at h
    cases h
    exact rewriteBin_rw hb
  | none =>
    rw [hb] at h
    obtain ⟨v, x, ty, rfl, hd, rfl⟩ := eqzRw_spec h
    exact .eqz hd

theorem binVal_int {st : H.State} {op : BinOp} (hop : op.generic = false) (bits a b : Nat) :
    H.binVal st op (.int bits a) (.int bits b) = some (.int bits (op.eval bits a b)) := by
  simp [H.binVal, hop, H.Val.bits]

/-- The values a rewritten instruction gives, from the environment and the state its predecessor left, are the original's. -/
theorem rewrite_ok {c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst}
    (h : Rw D prev s i') {e : HEnv} {st : H.State} (hp : PrevFact prev e st) (hl : WordsLt D e) (hb6 : Bits256 D e)
    {vals : List H.Val}
    {st₁ : H.State}
    (hi : H.stepInst c I e st i' = .ok vals st₁) : H.stepInst c I e st s.inst = .ok vals st₁ := by
  cases h with
  | @byte v t k x ty ty' hx hk hk' =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inl rfl) (fun y hy => by cases hy; exact hx)
    have hxe : e[x]? = some xv := hxe
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha hy
    subst ha
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inl rfl) hxs] at hw
      by_contra hb
      simp [hb] at hw
    rw [binVal_L (Or.inl rfl) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨w, .int 256 255, v, ?_, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_int rfl]
      congr 2
      have h31 : (31 - (248 - k) / 8) * 8 = k := by omega
      have := byte_pair (i := (248 - k) / 8) (st₁.word xv) (by omega)
      rw [h31] at this
      exact this
  | @sext v t k xo ty ty' hx hk hk1 hk2 =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inr (Or.inl rfl)) hx
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hxs] at hw
      by_contra hb
      simp [hb] at hw
    rw [binVal_L (Or.inr (Or.inl rfl)) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 _, w, v, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_L (Or.inr (Or.inr (Or.inl rfl))) rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word, ↓reduceIte]
      congr 2
      have h1 : 248 - 8 * ((248 - k) / 8) = k := by omega
      have := sext_pair (b := (248 - k) / 8) (st₁.word xv) (by omega)
      rw [h1] at this
      exact this
  | @sarsar v t a b x ty ty' hx ha hb hd =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inr (Or.inr rfl)) (fun y hy => by cases hy; exact hx)
    have hxe : e[x]? = some xv := hxe
    obtain ⟨c', y, v', hc', hcs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hc' hy
    subst hc'
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inr (Or.inl rfl))) hxs] at hw
      by_contra hb'
      simp [hb'] at hw
    obtain ⟨ty'', hd''⟩ := hd
    have hlt := hl x ty'' xv hd'' hxe hxs hbits st₁
    rw [binVal_L (Or.inr (Or.inr (Or.inl rfl))) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inr (Or.inl rfl))) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 b, w, v', rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_L (Or.inr (Or.inr (Or.inl rfl))) rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word, ↓reduceIte]
      congr 2
      exact sar_sar ha hb hlt
  | @shrshr v t a b x ty ty' hx hab =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inl rfl) (fun y hy => by cases hy; exact hx)
    have hxe : e[x]? = some xv := hxe
    obtain ⟨c', y, v', hc', hcs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hc' hy
    subst hc'
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inl rfl) hxs] at hw
      by_contra hb'
      simp [hb'] at hw
    rw [binVal_L (Or.inl rfl) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inl rfl) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 b, w, v', rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_L (Or.inl rfl) rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word, ↓reduceIte]
      congr 2
      exact shr_shr hab _
  | @shlshl v t a b x ty ty' hx hab =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inr (Or.inl rfl)) (fun y hy => by cases hy; exact hx)
    have hxe : e[x]? = some xv := hxe
    obtain ⟨c', y, v', hc', hcs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hc' hy
    subst hc'
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hxs] at hw
      by_contra hb'
      simp [hb'] at hw
    rw [binVal_L (Or.inr (Or.inl rfl)) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inl rfl)) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 b, w, v', rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_L (Or.inr (Or.inl rfl)) rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word, ↓reduceIte]
      congr 2
      exact shl_shl hab _
  | @byte0 prev v x ty hd =>
    obtain ⟨c', y, v', hc', hcs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hc'
    subst hc'
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hys] at hv
      by_contra hb'
      simp [hb'] at hv
    obtain ⟨ty'', hd''⟩ := hd
    have hy' : e[x]? = some y := hy
    have hlt := hl x ty'' y hd'' hy' hys hbits st₁
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 248, y, v', rfl, rfl, hy, hys, ?_, rfl, rfl⟩
    rw [hv', binVal_L (Or.inl rfl) hys, if_pos hbits]
    congr 2
    exact shr_byte0 hlt
  | @eqz prev v x ty hd =>
    obtain ⟨xv, hxe, hxs, hvals, rfl⟩ := stepInst_isZero_ok.mp hi
    simp only [H.evalOp] at hxe
    have hbits := hb6 x xv hd hxe hxs
    refine stepInst_cmp_ok.mpr ⟨xv, .int 256 0, ?_, hxs, rfl, rfl, ?_, ?_, rfl⟩
    · simpa [H.evalOp] using hxe
    · exact hbits
    · rw [hvals]
      simp [CmpOp.eval, H.State.word, H.Val.word]
  | mulR hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_L (Or.inr (Or.inl rfl)) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨y, .int 256 _, _, hy, hys, rfl, rfl, ?_, rfl, rfl⟩
    rw [binVal_R (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact mul_shl hj1 _
  | mulL hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_L (Or.inr (Or.inl rfl)) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨.int 256 _, y, _, rfl, rfl, hy, hys, ?_, rfl, rfl⟩
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact mul_shl' hj1 _
  | udiv hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inl rfl) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_L (Or.inl rfl) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨y, .int 256 _, _, hy, hys, rfl, rfl, ?_, rfl, rfl⟩
    rw [binVal_R_of rfl (fun _ _ => rfl) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact udiv_shr hj1 _
  | umod hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨y, a, v, hy, hys, ha, has, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_R_of rfl (ptrBin_and_mask hj1) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_R_of rfl (ptrBin_and_mask hj1) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨y, .int 256 _, _, hy, hys, rfl, rfl, ?_, rfl, rfl⟩
    rw [binVal_R_of rfl (fun _ _ => rfl) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact umod_and _ _

/-! ## The statements one after the other -/

theorem prevFact_none (e : HEnv) (st : H.State) : PrevFact none e st := by
  intro op k x t ty h
  cases h

/-- After a statement of the shape `PrevFact` speaks of that gave values: what it computed is bound, and running it again gives
    it. -/
theorem prevFact_succ {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} {e e₁ : HEnv} {st st₁ : H.State} {vs : List H.Val}
    (hs : HStep c I e st s (.ok vs st₁)) (hbv : H.bindVals c.structs e s.dsts vs = some e₁) :
    PrevFact (some s) e₁ st₁ := by
  intro op k xo t ty hsome hop hxt
  have hs' : s = ⟨[(t, ty)], .base (.bin op (.imm 256 k) xo)⟩ := Option.some.inj hsome
  subst hs'
  cases hs with
  | ok hi =>
    obtain ⟨x', y, v, hx', hxs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hx'
    subst hx'
    have he₁ := DefFacts.bindVals_single (show H.bindVals c.structs e [(t, ty)] [v] = some e₁ from hbv)
    refine ⟨y, v, ?_, hys, ?_, hv⟩
    · rw [he₁]
      cases xo with
      | imm n m => exact hy
      | var x =>
        simp only [H.evalOp] at hy ⊢
        rw [insert_get, if_neg (hxt x rfl).symm]
        exact hy
    · rw [he₁]; simp
  | alloca hs' _ _ _ => cases hs'
  | objAlloc hs' _ _ _ => cases hs'
  | malloc hs' _ _ _ _ _ => cases hs'

/-- An instruction of `keepsState` that gives values keeps the state. -/
theorem stepInst_keeps {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {i : HInst} {vals : List H.Val}
    (h : keepsState i = true) (hi : H.stepInst c I e st i = .ok vals st₁) : st₁ = st := by
  cases i with
  | base i =>
    cases i <;> simp [keepsState] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
      first | (cases hi; rfl) | cases hi
  | truncNuw _ _ | bswap _ =>
    simp only [H.stepInst] at hi
    (repeat' split at hi) <;> first | (cases hi; rfl) | cases hi
  | _ => simp [keepsState] at h

/-- A statement that keeps the state and binds no name the fact speaks of (the shifted value, and the variable it reads) keeps the
    fact. -/
theorem prevFact_skip {c : H.Ctx} {I : ExecutionEnv} {prev : Option HStmt} {s : HStmt} {e e₁ : HEnv} {st st₁ : H.State}
    {vs : List H.Val} (hk : keepsState s.inst = true)
    (hd : ∀ op k xo t ty, prev = some ⟨[(t, ty)], .base (.bin op (.imm 256 k) xo)⟩ →
      ∀ d ∈ s.dsts, d.1 ≠ t ∧ ∀ x, xo = .var x → x ≠ d.1)
    (hp : PrevFact prev e st) (hs : HStep c I e st s (.ok vs st₁)) (hbv : H.bindVals c.structs e s.dsts vs = some e₁) :
    PrevFact prev e₁ st₁ := by
  have hst : st₁ = st := by
    cases hs with
    | ok hi => exact stepInst_keeps hk hi
    | alloca hs' _ _ _ => rw [hs'] at hk; simp [keepsState] at hk
    | objAlloc hs' _ _ _ => rw [hs'] at hk; simp [keepsState] at hk
    | malloc hs' _ _ _ _ _ => rw [hs'] at hk; simp [keepsState] at hk
  subst hst
  intro op k xo t ty hsome hop hxt
  obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp op k xo t ty hsome hop hxt
  have hdt := hd op k xo t ty hsome
  have hkeep : ∀ y, (∀ d ∈ s.dsts, d.1 ≠ y) → e₁[y]? = e[y]? := fun y hy =>
    (DefinedH.bindVals_get hbv).1 y (fun hm => by
      obtain ⟨d, hdm, hdp⟩ := List.mem_map.mp hm
      exact hy d hdm hdp)
  refine ⟨xv, w, ?_, hxs, ?_, hw⟩
  · cases xo with
    | imm n m => exact hxe
    | var x =>
      simp only [H.evalOp] at hxe ⊢
      rw [hkeep x (fun d hdm => Ne.symm ((hdt d hdm).2 x rfl))]
      exact hxe
  · rw [hkeep t (fun d hdm => (hdt d hdm).1)]
    exact hte

/-- After a statement that gave values: the fact about `nextPrev prev s`. -/
theorem prevFact_next {c : H.Ctx} {I : ExecutionEnv} {prev : Option HStmt} {s : HStmt} {e e₁ : HEnv} {st st₁ : H.State}
    {vs : List H.Val} (hp : PrevFact prev e st) (hs : HStep c I e st s (.ok vs st₁))
    (hbv : H.bindVals c.structs e s.dsts vs = some e₁) : PrevFact (nextPrev prev s) e₁ st₁ := by
  unfold nextPrev
  cases hb : prev.bind binOf? with
  | none => exact prevFact_succ hs hbv
  | some r =>
    obtain ⟨t, ty, op, a, xo⟩ := r
    dsimp only
    by_cases hc : (keepsState s.inst && !shiftImm s && s.dsts.all fun d => d.1 != t && notVar xo d.1) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨⟨hk, -⟩, hall⟩ := hc
      refine prevFact_skip hk ?_ hp hs hbv
      intro op' k xo' t' ty' hsome d hdm
      rw [hsome] at hb
      simp only [Option.bind_some, binOf?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -, -, -, rfl⟩ := hb
      have h1 := hall d hdm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      exact ⟨h1.1, notVar_iff.mp h1.2⟩
    · rw [if_neg hc]
      exact prevFact_succ hs hbv

/-- After a call, which keeps no state fact: the statement itself is next. -/
theorem nextPrev_call {prev : Option HStmt} {s : HStmt} {g : String} {as : List Operand}
    (hi : s.inst = .base (.call g as)) : nextPrev prev s = some s := by
  unfold nextPrev
  cases hb : prev.bind binOf? with
  | none => rfl
  | some r =>
    obtain ⟨t, ty, op, a, xo⟩ := r
    simp [hi, keepsState]

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem hstep_rw_ok {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : Rw D prev s i') {e : HEnv}
    {st : H.State} (hp : PrevFact prev e st) (hl : WordsLt D e) (hb6 : Bits256 D e) {vs : List H.Val} {st₁ : H.State}
    (hs : HStep c I e st ⟨s.dsts, i'⟩ (.ok vs st₁)) : HStep c I e st s (.ok vs st₁) :=
  .ok (rewrite_ok h hp hl hb6 (pure_ok h.pure hs))

theorem hstep_rw_halt {D : List (Nat × Ty)} {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : Rw D prev s i') {e : HEnv}
    {st : H.State} {x : H.Outcome} (hs : HStep c I e st ⟨s.dsts, i'⟩ (.halt x)) : False :=
  pure_halt h.pure hs

/-- The rewritten statements of a block of `f` run as the original, from a point where the predecessor's fact holds and the
    values fit their types (`EnvFits`, kept along the block). -/
theorem rwGo_sim {C : CallRel (HLang c I)} {f : HFunc} (hn : DeclsNodup f) {b : HBlock} (hb : b ∈ f.blocks) :
    ∀ (l : List HStmt) (prev : Option HStmt) {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      (∀ s ∈ l, s ∈ b.body) → EnvFits c.structs f e → PrevFact prev e st →
      ExecBodyO (HLang c I) C e (rwGo (Cfg.declsOf f) prev l) st o → ExecBodyO (HLang c I) C e l st o
  | [], prev, e, st, o, _, _, _, h => by simpa [rwGo] using h
  | s :: rest, prev, e, st, o, hss, hf, hp, h => by
    simp only [rwGo] at h
    have hrest : ∀ s' ∈ rest, s' ∈ b.body := fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')
    have hdst : ∀ d ∈ s.dsts, d ∈ Cfg.declsOf f := fun d hd => Cfg.declsOf_dst hb (hss s (List.mem_cons_self ..)) hd
    cases hr : rewriteInst (Cfg.declsOf f) prev s with
    | some i' =>
      simp only [hr] at h
      have hrw := rewriteInst_rw hr
      have hl : WordsLt (Cfg.declsOf f) e := wordsLt_of_fits hf
      have hb6 : Bits256 (Cfg.declsOf f) e := bits256_of_fits hf
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · have hs₀ := hstep_rw_ok hrw hp hl hb6 hs
        exact .step hs₀ hbv
          (rwGo_sim hn hb rest (nextPrev prev s) hrest (EnvFits.bindVals hn hdst hf hbv) (prevFact_next hp hs₀ hbv) hrr)
      · exact (hstep_rw_halt hrw hs).elim
      · rcases hrw.pure with ⟨op, a, b, rfl⟩ | ⟨a, rfl⟩ <;> cases hi
      · rcases hrw.pure with ⟨op, a, b, rfl⟩ | ⟨a, rfl⟩ <;> cases hi
    | none =>
      simp only [hr] at h
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · exact .step hs hbv
          (rwGo_sim hn hb rest (nextPrev prev s) hrest (EnvFits.bindVals hn hdst hf hbv) (prevFact_next hp hs hbv) hrr)
      · exact .halt hs
      · refine .call (hSyn_call.mpr hi) ha hc hbv
          (rwGo_sim hn hb rest (nextPrev prev s) hrest (EnvFits.bindVals hn hdst hf hbv) ?_ hrr)
        rw [nextPrev_call hi]
        intro op k xo t ty hsome
        have hs' : s = ⟨[(t, ty)], .base (.bin op (.imm 256 k) xo)⟩ := Option.some.inj hsome
        subst hs'
        cases hi
      · exact .callHalt (hSyn_call.mpr hi) ha hc

theorem block_rwFunc {f : HFunc} {id : Nat} {b' : HBlock} (h : hSyn.block? (rwFunc f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = rwBlock (Cfg.declsOf f) b := by
  simp only [Syn.block?, hSyn, rwFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, rwBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, rwBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

theorem oneBlock_rw {C : CallRel (HLang c I)} {f : HFunc} (hn : DeclsNodup f) {s : (HLang c I).BState}
    {n : Next (HLang c I)} (hf : EnvFits c.structs f s.1) (h : OneBlock (HLang c I) C (rwFunc f) s n) :
    OneBlock (HLang c I) C f s n := by
  obtain ⟨env, prev, id, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hb₀
    exact .goto hb₀ he (rwGo_sim hn hbm b.body none (fun _ h => h) (EnvFits.enter hn hbm hf he) (prevFact_none _ _) hbody) ht
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hb₀
    exact .ret hb₀ he (rwGo_sim hn hbm b.body none (fun _ h => h) (EnvFits.enter hn hbm hf he) (prevFact_none _ _) hbody) ht
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hb₀
    exact .halt hb₀ he (rwGo_sim hn hbm b.body none (fun _ h => h) (EnvFits.enter hn hbm hf he) (prevFact_none _ _) hbody) ht
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hb₀
    exact .bodyHalt hb₀ he (rwGo_sim hn hbm b.body none (fun _ h => h) (EnvFits.enter hn hbm hf he) (prevFact_none _ _) hbody)

theorem execBlocks_rw {C : CallRel (HLang c I)} {f : HFunc} (hn : DeclsNodup f) {s : (HLang c I).BState}
    {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (rwFunc f) s o) :
    EnvFits c.structs f s.1 → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hf
    have h₁' := oneBlock_rw hn hf h₁
    exact .next h₁' (ih (EnvFits.oneBlock hn h₁' hf _ rfl))
  | done h₁ =>
    intro hf
    exact .done (oneBlock_rw hn hf h₁)

/-- The rewrites substituted: the same behaviour, for any calls. -/
theorem rwSim {f : HFunc} (hn : DeclsNodup f) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (rwFunc f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (rwFunc f) C C' hC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (rwBlock (Cfg.declsOf f))).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = rwBlock (Cfg.declsOf f) b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_rw hn hr (EnvFits.entry hn hp)⟩, hog⟩

end sim

/-! ## The check -/

private theorem nodup_of_nodupNatsGo :
    ∀ (m : Steps.NatMap Unit) (xs : List Nat),
      nodupNatsGo m xs = true → (∀ y ∈ xs, (m.find? y).isNone = true) ∧ xs.Nodup
  | _, [], _ => ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  | m, x :: xs, h => by
    simp only [nodupNatsGo, Bool.and_eq_true] at h
    obtain ⟨hnone, hrest⟩ := nodup_of_nodupNatsGo (m.insert x ()) xs h.2
    refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hrest⟩⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · have := hnone y hy'
        rw [Steps.NatMap.find?_insert] at this
        split at this
        · cases this
        · exact this
    · have := hnone x hmem
      simp [Steps.NatMap.find?_insert] at this

private theorem declsNodup_of_fast {f : HFunc} (h : declsNodupFast f = true) : DeclsNodup f :=
  (nodup_of_nodupNatsGo .empty _ h).2

private theorem pow2FastGo_some :
    ∀ (k n acc j : Nat), pow2FastGo k n acc = some j → acc ≤ j ∧ j < acc + k ∧ n = 2 ^ (j - acc)
  | 0, _, _, _, h => by cases h
  | k + 1, n, acc, j, h => by
    unfold pow2FastGo at h
    by_cases h1 : n = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, by omega, by simp⟩
    · have hb1 : (n == 1) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : n = 0 ∨ n % 2 = 1
      · have hb2 : (n == 0 || n % 2 == 1) = true := by
          rcases h2 with rfl | hm
          · simp
          · simp [hm]
        simp [hb2] at h
      · have hb2 : (n == 0 || n % 2 == 1) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, hlt, hpow⟩ := pow2FastGo_some k (n / 2) (acc + 1) j h
        refine ⟨by omega, by omega, ?_⟩
        have hmod : n % 2 = 0 := by omega
        have heq : n = 2 * (n / 2) := by omega
        have hexp : j - acc = (j - (acc + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm, ← hpow, ← heq]

private theorem pow2FastGo_none :
    ∀ (k n acc j : Nat), pow2FastGo k n acc = none → acc ≤ j → j < acc + k → n ≠ 2 ^ (j - acc)
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, n, acc, j, h, h1, h2 => by
    unfold pow2FastGo at h
    by_cases hn1 : n = 1
    · subst hn1; simp at h
    · have hb1 : (n == 1) = false := beq_false_of_ne hn1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn2 : n = 0 ∨ n % 2 = 1
      · intro heq
        rcases hn2 with rfl | hmod
        · exact absurd heq.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
        · cases hd : j - acc with
          | zero => rw [hd, Nat.pow_zero] at heq; exact hn1 heq
          | succ m =>
            rw [hd, Nat.pow_succ] at heq
            omega
      · have hb2 : (n == 0 || n % 2 == 1) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        intro heq
        by_cases hj : j = acc
        · subst hj; simp at heq; exact hn1 heq
        · have hexp : j - acc = (j - (acc + 1)) + 1 := by omega
          rw [hexp, Nat.pow_succ] at heq
          exact pow2FastGo_none k (n / 2) (acc + 1) j h (by omega) (by omega) (by omega)

private theorem pow2_eq_some_iff (c j : Nat) : pow2? c = some j ↔ j < 256 ∧ 2 ^ j = c := by
  constructor
  · exact pow2?_spec
  · rintro ⟨hlt, rfl⟩
    unfold pow2?
    cases hf : (List.range 256).find? fun i => 2 ^ i == 2 ^ j with
    | none =>
      have := List.find?_eq_none.mp hf j (List.mem_range.mpr hlt)
      simp at this
    | some k =>
      have hk : 2 ^ k = 2 ^ j := by simpa using List.find?_some hf
      have : k = j := Nat.pow_right_injective (by omega) hk
      rw [this]

private theorem pow2Fast?_eq (c : Nat) : pow2Fast? c = pow2? c := by
  cases hf : pow2Fast? c with
  | some j =>
    obtain ⟨_, hlt, hpow⟩ := pow2FastGo_some 256 c 0 j hf
    simp only [Nat.zero_add, Nat.sub_zero] at hlt hpow
    exact ((pow2_eq_some_iff c j).mpr ⟨hlt, hpow.symm⟩).symm
  | none =>
    cases hp : pow2? c with
    | none => rfl
    | some j =>
      obtain ⟨hlt, hpow⟩ := pow2?_spec hp
      exact absurd hpow.symm (pow2FastGo_none 256 c 0 j hf (Nat.zero_le _) (by simpa using hlt))

private theorem lookup_isSome_eq_any : ∀ (l : List (Nat × Ty)) (x : Nat),
    (l.lookup x).isSome = l.any (·.1 == x)
  | [], _ => rfl
  | (a, b) :: ps, x => by
    simp only [List.lookup, List.any_cons]
    by_cases h : x = a
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h), lookup_isSome_eq_any ps x]

private theorem tyMap_isSome_eq (f : HFunc) (x : Nat) :
    (f.tyMap.find? x).isSome = (Cfg.declsOf f).any (·.1 == x) := by
  rw [HFunc.tyMap, Steps.NatMap.find?_ofList]
  exact lookup_isSome_eq_any (Cfg.declsOf f) x

private theorem lookup_eq_mem_of_nodup :
    ∀ {l : List (Nat × Ty)}, (l.map (·.1)).Nodup → ∀ (x : Nat) (t : Ty),
      (l.lookup x == some t) = decide ((x, t) ∈ l)
  | [], _, _, _ => rfl
  | (a, b) :: ps, hnd, x, t => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : x = a
    · subst h
      have hnot : (x, t) ∉ ps := fun hm => hnd.1 (List.mem_map.mpr ⟨(x, t), hm, rfl⟩)
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and,
        hnot, or_false]
      by_cases ht : b = t
      · subst ht; simp
      · simp [beq_false_of_ne ht, Ne.symm ht]
    · have hne : (x == a) = false := beq_false_of_ne h
      simp only [List.lookup, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, h,
        false_and, false_or]
      exact lookup_eq_mem_of_nodup hnd.2 x t

private theorem tyMap_eq_mem_iff {f : HFunc} (hn : DeclsNodup f) (x : Nat) (t : Ty) :
    (f.tyMap.find? x == some t) = decide ((x, t) ∈ Cfg.declsOf f) := by
  rw [HFunc.tyMap, Steps.NatMap.find?_ofList]
  exact lookup_eq_mem_of_nodup hn x t

private theorem rwFuncFast_eq {f : HFunc} (hn : DeclsNodup f) : rwFuncFast f = rwFunc f := by
  have hsh : ∀ o, shiftOfFast? o = shiftOf? o := fun o => by
    cases o <;> simp [shiftOfFast?, shiftOf?, pow2Fast?_eq]
  have hmul : ∀ a b, mulRwFast a b = mulRw a b := fun a b => by simp [mulRwFast, mulRw, hsh]
  have hudiv : ∀ a b, udivRwFast a b = udivRw a b := fun a b => by simp [udivRwFast, udivRw, hsh]
  have humod : ∀ a b, umodRwFast a b = umodRw a b := fun a b => by simp [umodRwFast, umodRw, hsh]
  have hsar : ∀ b t p, sarRwM f.tyMap b t p = sarRw (Cfg.declsOf f) b t p := fun b t p => by
    unfold sarRwM sarRw
    cases binOf? p with
    | none => rfl
    | some q =>
      rcases q with ⟨t', _, op, a, xo⟩
      cases op <;> cases a <;> cases xo <;> simp only [tyMap_isSome_eq f]
  have hbyte0 : ∀ b x, byte0RwM f.tyMap b x = byte0Rw (Cfg.declsOf f) b x := fun b x => by
    simp only [byte0RwM, byte0Rw, tyMap_isSome_eq f]
  have heqz : ∀ s, eqzRwM f.tyMap s = eqzRw (Cfg.declsOf f) s := fun s => by
    unfold eqzRwM eqzRw
    cases cmpOf? s with
    | none => rfl
    | some q =>
      rcases q with ⟨_, _, op, a, b⟩
      cases op <;> cases a <;> cases b <;> simp [tyMap_eq_mem_iff hn]
  have hbin : ∀ prev s, rewriteBinM f.tyMap prev s = rewriteBin (Cfg.declsOf f) prev s := fun prev s => by
    unfold rewriteBinM rewriteBin
    cases binOf? s with
    | none => rfl
    | some q =>
      rcases q with ⟨_, _, op, a, b⟩
      cases op <;> cases a <;> cases b <;> simp [hmul, hudiv, humod, hsar, hbyte0]
  have hinst : ∀ prev s, rewriteInstM f.tyMap prev s = rewriteInst (Cfg.declsOf f) prev s := fun prev s => by
    simp [rewriteInstM, rewriteInst, hbin, heqz]
  have hgo : ∀ prev ss, rwGoM f.tyMap prev ss = rwGo (Cfg.declsOf f) prev ss := by
    intro prev ss
    induction ss generalizing prev with
    | nil => rfl
    | cons s rest ih => simp [rwGoM, rwGo, hinst, ih]
  unfold rwFuncFast rwFunc
  dsimp only
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [rwBlockM, rwBlock, hgo]

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFunc at h
  cases hnd : declsNodupFast f₁ with
  | false => simp [hnd] at h
  | true =>
    have hn : DeclsNodup f₁ := declsNodup_of_fast hnd
    simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rwFuncFast_eq hn, Bool.or_eq_true] at h
    rcases h with h₂ | h₂
    · exact FuncSim.trans_eqWith (AdceH.checkFunc_sound h₂ c I hc hg) (rwSim hn c I)
    · exact FuncSim.trans_eqWith (CastAlias.checkFunc_sound h₂ c I hc hg) (rwSim hn c I)

/-- Soundness of witness-passing `ScalarCanon.checkFuncWithDom`. -/
theorem checkFuncWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {TD : Steps.DomTree} {f₁ f₂ : HFunc} (h : checkFuncWithDom structs globals TD f₁ f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFuncWithDom at h
  cases hnd : declsNodupFast f₁ with
  | false => simp [hnd] at h
  | true =>
    have hn : DeclsNodup f₁ := declsNodup_of_fast hnd
    simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rwFuncFast_eq hn, Bool.or_eq_true] at h
    rcases h with h₂ | h₂
    · exact FuncSim.trans_eqWith (AdceH.checkFuncWithDom_sound h₂ c I hc hg) (rwSim hn c I)
    · exact FuncSim.trans_eqWith (CastAlias.checkFunc_sound h₂ c I hc hg) (rwSim hn c I)

/-! ## As a step -/

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.ScalarCanon
