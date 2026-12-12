import Fe.Sonatina.Stage3.Steps.CaeGuard
import Fe.Sonatina.Stage3.Steps.EvmLegSar
import Fe.Sonatina.Stage3.Steps.EvmLegSgn
import Fe.Sonatina.Stage3.Steps.SccpAlias

/-!
# The flag of a checked operation, decided (`s4/passes`, `checked_arith_elim`)

`checked_arith_elim` turns a checked operation `(v, o) = uaddo a b` (`usubo`, `umulo`, `saddo`, `ssubo`, `evm_udivo`,
`evm_sdivo`) whose overflow flag is false in every run into its plain operation (`plainOf`: `add`, `sub`, `mul`, `evm_udiv`,
`evm_sdiv` of the same operands).  This file has what the checker needs of one statement:

* **The values** (`stepInst_checked`): a checked statement that gives values gives the value of its plain operation first
  (`pureVal` of `plainOf`: the sum and the difference are `binVal`'s by definition, `mul`, `evm_udiv` and `evm_sdiv` keep no
  pointer, `binVal_word_op`) and the flag second, `flagOf` of the width and the words of its operands.
* **The flag decided by intervals** (`ovfSafe`, `ovfSafe_sound`): from an interval of each operand's word, the flag is false
  (`uaddo`: the sum stays below `2 ^ n`; `usubo`: the subtrahend is at most the minuend; `umulo`; `saddo` of non-negative
  values; a divisor that is not zero, and for `evm_sdivo` not the signed minimum by `-1`).
* **The local bound** (`bnd`, `bnd_sound`): an interval of an operand's word read off its definitions, at any width, with no
  flow: an immediate is its point; a value declared `iM` (or a pointer, 256) is below `2 ^ M` (`EnvFits`: a run binds values of
  their declared types); `zext x` and `trunc x` to `iM` are `x`'s interval where it ends below `2 ^ M`; `add`, `sub`, `mul`,
  `and`, `shr`, `evm_udiv` of bounded operands where nothing wraps at the declared width (`binIv`, and `eval_narrow`: at a width
  `m ≤ 256`, on operands below `2 ^ m`, those operations give what they give at 256 bits).  A definition's value is its value
  now (`DefPoint pureSpec`), as in `RangeRel.tzOf_dvd`.
* **The signed bound of `saddo`** (`sbnd`, `sbnd_sound`, `saddoSafe`): an interval of the signed reading of an operand's word
  at the width of the flag, read off its definitions: an immediate's point; `sext y` from a variable declared `iM` is a signed
  `M`-bit integer; `add` of two such where the sum of the intervals cannot wrap.  `saddo` whose sum of intervals is a signed
  integer of the width does not overflow.
* **The interval at the statement** (`ivAt`): `bnd`, met with the operand's integer claim (transfer `T`), its claim about the
  words before the statement (`Cfg/RangeWord.lean`), and its claim about the words by a second transfer `TZ` (the checker's has
  the `zext` rule, `CaeZext.lean`).
* **The guard** (`guardOk`): `usubo a b` where a block on the dominator chain of the statement's block was entered on the edge
  of a comparison that gives `word b ≤ word a`, both in scope at its entry (`CaeGuard.lean`, `guardDom`, `GuardPoint`).

`flagFalse` is the check of one statement and `flagFalse_sound` its soundness: at a point where the claims, the guard's facts,
the definitions and the types hold, the flag the statement gives is `0`.
-/

namespace Fe.Sonatina.Stage3.Place.Cae

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureSupp pureVal pureVal_bin pureOne)
open Fe.Sonatina.Stage3.Place.RangeRel (defOf defOf_spec defOf_val defOf_op_dom binVal_bits)
open Fe.Sonatina.Stage3.Place.EvmLeg (signed_bounds signed_wrap_of_fits wrap_congr)
open Fe.Sonatina.Stage3.Place.SccpAlias (tysOf)

/-! ## The plain operation, the flag and the values -/

/-- The flag a checked instruction sets at the width `n`, on the words `x` and `y` of its operands. -/
def flagOf : HInst → Nat → Nat → Nat → Bool
  | .base (.ovf op _ _), n, x, y => (op.eval n x y).2
  | .divOvf op _ _, n, x, y => (op.eval n x y).2
  | _, _, _, _ => false

/-- `mul`, `evm_udiv` and `evm_sdiv` keep no pointer (`ptrBin`): on two scalars of one width they give the integer of the
    operation on the words. -/
theorem binVal_word_op {st : H.State} {op : BinOp} (hop : op = .mul ∨ op = .evmUdiv ∨ op = .evmSdiv) {x y : H.Val}
    (hx : x.isScalar = true) (hy : y.isScalar = true) (hb : x.bits = y.bits) :
    H.binVal st op x y = some (.int x.bits (op.eval x.bits (st.word x) (st.word y))) := by
  rcases hop with rfl | rfl | rfl <;> cases x <;> cases y <;>
    simp_all [H.binVal, H.ptrBin, BinOp.generic, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word]

/-- The value of a binary operation whose operands are scalars and whose `binVal` is `w`. -/
theorem pureVal_of_bin {c : H.Ctx} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {x y w : H.Val}
    (ha : H.evalOp e a = some x) (hx : x.isScalar = true) (hb : H.evalOp e b = some y) (hy : y.isScalar = true)
    (hv : H.binVal st op x y = some w) : pureVal c e st (.base (.bin op a b)) = some w := by
  unfold pureVal
  rw [(FoldRules.stepInst_bin_ok (c := c) (I := default)).mpr ⟨x, y, w, ha, hx, hb, hy, hv, rfl, rfl⟩]

/-- The operands of an instruction whose run gives values evaluate to scalars of one width. -/
theorem stepInst_ops {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a b : Operand} {vals : List H.Val}
    {i : HInst} (hi : i = .base (.ovf .uaddo a b) ∨ i = .base (.ovf .saddo a b) ∨ i = .base (.ovf .usubo a b) ∨
      i = .base (.ovf .ssubo a b) ∨ i = .base (.ovf .umulo a b) ∨ i = .divOvf .udivo a b ∨ i = .divOvf .sdivo a b)
    (h : H.stepInst c I e st i = .ok vals st') :
    ∃ x y, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧ x.bits = y.bits := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.stepInst] at h <;>
  · rcases hxa : H.evalOp e a with _ | x <;> rw [hxa] at h
    · simp at h
    rcases hxs : x.isScalar with _ | _
    · simp [hxs] at h
    simp only [hxs, ite_true] at h
    rcases hyb : H.evalOp e b with _ | y <;> rw [hyb] at h
    · simp at h
    rcases hys : y.isScalar with _ | _
    · simp [hys] at h
    by_cases hxy : x.bits = y.bits
    · exact ⟨x, y, rfl, hxs, rfl, hys, hxy⟩
    · simp [hys, hxy] at h

/-- A checked statement that gives values: its operands, of one width, the value of its plain operation first, and its flag. -/
theorem stepInst_checked {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i p : HInst}
    {vals : List H.Val} (hp : plainOf i = some p) (h : H.stepInst c I e st i = .ok vals st') :
    ∃ a b x y w, opsOf i = some (a, b) ∧ H.evalOp e a = some x ∧ H.evalOp e b = some y ∧ x.bits = y.bits ∧
      pureVal c e st p = some w ∧
      vals = [w, .int 1 (if flagOf i x.bits (st.word x) (st.word y) then 1 else 0)] ∧ st' = st := by
  have hcase : ∃ a b, (i = .base (.ovf .uaddo a b) ∧ p = .base (.bin .add a b)) ∨
      (i = .base (.ovf .saddo a b) ∧ p = .base (.bin .add a b)) ∨ (i = .base (.ovf .usubo a b) ∧ p = .base (.bin .sub a b)) ∨
      (i = .base (.ovf .ssubo a b) ∧ p = .base (.bin .sub a b)) ∨ (i = .base (.ovf .umulo a b) ∧ p = .base (.bin .mul a b)) ∨
      (i = .divOvf .udivo a b ∧ p = .base (.bin .evmUdiv a b)) ∨ (i = .divOvf .sdivo a b ∧ p = .base (.bin .evmSdiv a b)) := by
    cases i with
    | base i =>
      cases i <;> simp only [plainOf, reduceCtorEq] at hp
      rename_i op a b
      cases op <;> simp only [reduceCtorEq, Option.some.injEq] at hp <;> subst hp <;> exact ⟨a, b, by simp⟩
    | divOvf op a b =>
      cases op <;> simp only [plainOf, Option.some.injEq] at hp <;> subst hp <;> exact ⟨a, b, by simp⟩
    | _ => simp [plainOf] at hp
  obtain ⟨a, b, hc⟩ := hcase
  obtain ⟨x, y, hxa, hxs, hyb, hys, hxy⟩ := stepInst_ops (a := a) (b := b) (by
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) h
  refine ⟨a, b, x, y, ?_⟩
  have hxy' : (x.bits == y.bits) = true := beq_iff_eq.mpr hxy
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [H.stepInst] at h <;> rw [hxa] at h <;> simp only [hxs, ite_true] at h <;> rw [hyb] at h <;>
    simp only [hys, hxy', ite_true] at h
  · cases hv : H.binVal st .add x y with
    | none => simp [hv] at h
    | some w =>
      simp only [hv, H.IRes.ok.injEq] at h
      exact ⟨w, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys hv, by rw [← h.1]; rfl, h.2.symm⟩
  · cases hv : H.binVal st .add x y with
    | none => simp [hv] at h
    | some w =>
      simp only [hv, H.IRes.ok.injEq] at h
      exact ⟨w, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys hv, by rw [← h.1]; rfl, h.2.symm⟩
  · cases hv : H.binVal st .sub x y with
    | none => simp [hv] at h
    | some w =>
      simp only [hv, H.IRes.ok.injEq] at h
      exact ⟨w, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys hv, by rw [← h.1]; rfl, h.2.symm⟩
  · cases hv : H.binVal st .sub x y with
    | none => simp [hv] at h
    | some w =>
      simp only [hv, H.IRes.ok.injEq] at h
      exact ⟨w, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys hv, by rw [← h.1]; rfl, h.2.symm⟩
  · simp only [H.IRes.ok.injEq] at h
    exact ⟨_, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys (binVal_word_op (.inl rfl) hxs hys hxy),
      by rw [← h.1]; rfl, h.2.symm⟩
  · simp only [H.IRes.ok.injEq] at h
    exact ⟨_, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys (binVal_word_op (.inr (.inl rfl)) hxs hys hxy),
      by rw [← h.1]; rfl, h.2.symm⟩
  · simp only [H.IRes.ok.injEq] at h
    exact ⟨_, rfl, hxa, hyb, hxy, pureVal_of_bin hxa hxs hyb hys (binVal_word_op (.inr (.inr rfl)) hxs hys hxy),
      by rw [← h.1]; rfl, h.2.symm⟩

/-! ## The flag decided by intervals -/

theorem ovfSafe_sound {i : HInst} {n : Nat} {ia ib : Iv} {x y : Nat} (h : ovfSafe i n ia ib = true) (hx : ia.Sat x)
    (hy : ib.Sat y) : flagOf i n x y = false := by
  unfold Iv.Sat at hx hy
  obtain ⟨hxl, hxh⟩ := hx
  obtain ⟨hyl, hyh⟩ := hy
  unfold ovfSafe at h
  split at h
  · simp only [decide_eq_true_eq] at h
    simp only [flagOf, OvfOp.eval, decide_eq_false_iff_not, not_le]
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [flagOf, OvfOp.eval, decide_eq_false_iff_not, not_lt]
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [flagOf, OvfOp.eval, decide_eq_false_iff_not, not_le]
    exact lt_of_le_of_lt (Nat.mul_le_mul hxh hyh) h
  · simp only [decide_eq_true_eq] at h
    have hx' : x < 2 ^ (n - 1) := by omega
    have hy' : y < 2 ^ (n - 1) := by omega
    have hsx : signed n x = x := by simp [signed, hx']
    have hsy : signed n y = y := by simp [signed, hy']
    have hfit : fitsSigned n ((x : Int) + y) = true := by
      have hc : ((2 : Int) ^ (n - 1)) = ((2 ^ (n - 1) : Nat) : Int) := by push_cast; rfl
      simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq, hc]
      constructor <;> omega
    simp [flagOf, OvfOp.eval, hsx, hsy, hfit]
  · simp only [decide_eq_true_eq] at h
    simp only [flagOf, DivOvfOp.eval, beq_eq_false_iff_ne]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    simp only [flagOf, DivOvfOp.eval, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff]
    refine ⟨by omega, ?_⟩
    rcases h1 with h1 | h1
    · exact .inr (by simp only [ne_eq]; omega)
    · exact .inl (by simp only [ne_eq]; omega)
  · simp at h

/-! ## The local bound -/

/-- A value that fits a type of a width has that width, and its word is below `2 ^` it. -/
theorem fitsIn_width {structs : List (String × List Ty)} {X : H.Val} {t : Ty} {m : Nat} (h : X.fitsIn structs t = true)
    (ht : tyWidth t = some m) (st : H.State) : X.bits = m ∧ st.word X < 2 ^ m := by
  cases t <;> simp only [tyWidth, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> cases X <;>
    simp_all [H.Val.fitsIn, H.Val.bits, H.State.word, H.Val.word, Ty.fieldTys, Nat.mod_lt]

theorem fitsIn_bits {structs : List (String × List Ty)} {X : H.Val} {t : Ty} {m : Nat} (h : X.fitsIn structs t = true)
    (ht : tyWidth t = some m) : X.bits = m := by
  cases t <;> simp only [tyWidth, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> cases X <;>
    simp_all [H.Val.fitsIn, H.Val.bits, Ty.fieldTys]

/-- The width of an operand: an immediate's, or the width of a variable's declared type. -/
def opWidth (f : HFunc) : Operand → Option Nat
  | .imm w _ => some w
  | .var x => (tysOf f x).bind tyWidth

theorem opWidth_bits {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} (hT : EnvFits structs f e) {o : Operand}
    {X : H.Val} {n : Nat} (hX : H.evalOp e o = some X) (h : opWidth f o = some n) : X.bits = n := by
  cases o with
  | imm w v =>
    simp only [opWidth, Option.some.injEq] at h
    simp only [H.evalOp, Option.some.injEq] at hX
    subst hX h
    rfl
  | var x =>
    obtain ⟨t, ht, htw⟩ := Option.bind_eq_some_iff.mp h
    exact fitsIn_bits (hT x t X (Steps.mem_of_lookup ht) hX) htw

/-- The words of a variable declared at a type of width `m`: below `2 ^ m`. -/
def tyIv (f : HFunc) (x : Nat) : Option Iv := ((tysOf f x).bind tyWidth).map fun m => ⟨0, 2 ^ m - 1⟩

theorem meetOpt_sat {a b : Option Iv} {i : Iv} {n : Nat} (h : meetOpt a b = some i) (ha : ∀ j, a = some j → j.Sat n)
    (hb : ∀ j, b = some j → j.Sat n) : i.Sat n := by
  cases a with
  | some a =>
    cases b with
    | some b =>
      simp only [meetOpt, Option.some.injEq] at h
      subst h
      exact Iv.sat_meet.mpr ⟨ha a rfl, hb b rfl⟩
    | none =>
      simp only [meetOpt, Option.some.injEq] at h
      subst h
      exact ha a rfl
  | none => exact hb i h

theorem wrap_nat {bits n : Nat} (h : n < 2 ^ bits) : wrap bits (n : Int) = n := RangeH.wrap_natCast_of_lt h

/-- At a width `m ≤ 256`, on operands below `2 ^ m`, an operation `bndOp` reads gives what it gives at 256 bits where the interval
    `binIv` gives its result ends below `2 ^ m`: nothing wraps. -/
theorem eval_narrow {op : BinOp} (hop : bndOp op = true) {m : Nat} (hm : m ≤ 256) {a b r : Iv} {x y : Nat}
    (h : binIv op a b = some r) (hx : a.Sat x) (hy : b.Sat y) (hxm : x < 2 ^ m) (hym : y < 2 ^ m) (hr : r.hi < 2 ^ m) :
    BinOp.eval op m x y = BinOp.eval op 256 x y := by
  have h256 : 2 ^ m ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) hm
  unfold Iv.Sat at hx hy
  cases op <;> simp only [bndOp, reduceCtorEq] at hop
  · simp only [binIv] at h
    split at h
    · cases h
      have hs : x + y < 2 ^ m := lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) hr
      simp only [BinOp.eval]
      rw [← Nat.cast_add, wrap_nat hs, wrap_nat (lt_of_lt_of_le hs h256)]
    · cases h
  · simp only [binIv] at h
    split at h
    · cases h
      rename_i hle
      have hyx : y ≤ x := by omega
      have he : ((x : Int) - (y : Int)) = ((x - y : Nat) : Int) := by omega
      simp only [BinOp.eval, he]
      rw [wrap_nat (by omega), wrap_nat (by omega)]
    · cases h
  · simp only [binIv] at h
    split at h
    · cases h
      have hs : x * y < 2 ^ m := lt_of_le_of_lt (Nat.mul_le_mul hx.2 hy.2) hr
      simp only [BinOp.eval]
      rw [← Nat.cast_mul, wrap_nat hs, wrap_nat (lt_of_lt_of_le hs h256)]
    · cases h
  · simp only [BinOp.eval]
    by_cases hxm' : x ≥ m
    · by_cases hx256 : x ≥ 256
      · simp [hxm', hx256]
      · have hy0 : y >>> x = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (lt_of_lt_of_le hym (Nat.pow_le_pow_right (by norm_num) hxm'))
        simp [hxm', hx256, hy0]
    · have hx256 : ¬ x ≥ 256 := by omega
      simp [hxm', hx256]
  · rfl
  · rfl

/-- The word of a binary operation at width `m ≤ 256` (its first operand's): the operation on the words at that width, a pointer
    operand included (at 256 bits, `binVal_word`; below, both are integers). -/
theorem binVal_wordAt {st : H.State} {op : BinOp} {A B X : H.Val} {m : Nat} (h : H.binVal st op A B = some X)
    (hA : A.bits = m) : st.word X = op.eval m (st.word A) (st.word B) := by
  have hB : B.bits = m := (binVal_bits h).symm.trans hA
  by_cases h256 : m = 256
  · subst h256
    exact (RangeH.binVal_word hA hB h).2
  · cases A with
    | ptr _ _ => simp [H.Val.bits] at hA; omega
    | agg _ => simp [H.binVal] at h
    | cref _ _ _ => simp [H.binVal] at h
    | int ba a =>
      cases B with
      | ptr _ _ => simp [H.Val.bits] at hB; omega
      | agg _ => simp [H.binVal] at h
      | cref _ _ _ => simp [H.binVal] at h
      | int bb b' =>
        simp only [H.Val.bits] at hA hB
        subst hA hB
        have hg : op.generic = false := by
          cases hgo : op.generic
          · rfl
          · simp [H.binVal, hgo] at h
        simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
          Option.some.injEq] at h
        subst h
        rfl

/-- `ptrBin` keeps a pointer or gives the default: a scalar of 256 bits either way. -/
theorem ptrBin_bits {op : BinOp} {b o k : Nat} {pf : Bool} {n : Nat} :
    ((H.ptrBin op b o k pf).getD (.int 256 n)).bits = 256 := by
  cases op <;> simp only [H.ptrBin] <;> (try split) <;> rfl

/-- A binary operation gives a value of its first operand's width. -/
theorem binVal_res_bits {st : H.State} {op : BinOp} {A B X : H.Val} (h : H.binVal st op A B = some X) :
    X.bits = A.bits := by
  have hb := binVal_bits h
  unfold H.binVal at h
  split at h
  · cases h
  · rcases A with ⟨ba, a⟩ | ⟨b1, o1⟩ | fs | ⟨t, g, p⟩ <;> rcases B with ⟨bb, b⟩ | ⟨b2, o2⟩ | fs' | ⟨t', g', p'⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> (try rw [ptrBin_bits]) <;> simp_all [H.Val.bits]

/-- `zext` to `iM` gives the integer of the word wrapped to `M` bits. -/
theorem castVal_zext {st : H.State} {A X : H.Val} {m : Nat} (h : H.castVal st .zext A (.int m) = some X) :
    X = .int m (wrap m (st.word A)) := by
  rcases A with ⟨ab, av⟩ | ⟨ab, ao⟩ | fs | ⟨t, g, p⟩ <;> simp [H.castVal, Ty.value, Ty.bits, CastOp.eval] at h
  · exact h.2.symm
  · exact h.2.symm

/-- `zext` and `trunc` to `iM` give the integer of the word wrapped to `M` bits. -/
theorem castVal_wrap {st : H.State} {op : CastOp} (hop : (op matches .zext | .trunc) = true) {A X : H.Val} {m : Nat}
    (h : H.castVal st op A (.int m) = some X) : X = .int m (wrap m (st.word A)) := by
  cases op <;> simp only [reduceCtorEq] at hop <;>
    rcases A with ⟨ab, av⟩ | ⟨ab, ao⟩ | fs | ⟨t, g, p⟩ <;> simp [H.castVal, Ty.value, Ty.bits, CastOp.eval] at h <;>
    exact h.2.symm

/-- `sext` to `iM` gives the integer of the signed reading of the word at the operand's width, wrapped to `M` bits. -/
theorem castVal_sext {st : H.State} {A X : H.Val} {m : Nat} (h : H.castVal st .sext A (.int m) = some X) :
    X = .int m (wrap m (signed A.bits (st.word A))) := by
  rcases A with ⟨ab, av⟩ | ⟨ab, ao⟩ | fs | ⟨t, g, p⟩ <;> simp [H.castVal, Ty.value, Ty.bits, CastOp.eval] at h <;>
    exact h.2.symm

/-- An interval of the word of an operand by its definitions, `n` levels deep (`fuel`): an immediate's point, a variable's declared
    width met with what its definition gives (`defIv`). -/
def bnd (f : HFunc) : Nat → Operand → Option Iv
  | _, .imm _ v => some ⟨v, v⟩
  | 0, .var x => tyIv f x
  | n + 1, .var x =>
    match defOf f x with
    | some (_, _, s) => meetOpt (tyIv f x) (defIv (bnd f n) s)
    | none => tyIv f x

theorem tyIv_sat {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} (hT : EnvFits structs f e) {x : Nat}
    {X : H.Val} (hX : e[x]? = some X) {i : Iv} (h : tyIv f x = some i) (st : H.State) : i.Sat (st.word X) := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨t, ht, htw⟩ := Option.bind_eq_some_iff.mp hm
  have hw := (fitsIn_width (hT x t X (Steps.mem_of_lookup ht) hX) htw st).2
  exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt hw⟩

/-- What `defIv` says of the value of a definition, from what its operands' intervals say of theirs. -/
theorem defIv_sat {c : H.Ctx} {f : HFunc} {e : HEnv} {st : H.State} (hT : EnvFits c.structs f e) {s : HStmt}
    {ba : Nat} {sblk : HBlock} (hsb : f.block? ba = some sblk) (hsm : s ∈ sblk.body) {x : Nat}
    (hxs : x ∈ s.dsts.map (·.1)) {X : H.Val} (hX : e[x]? = some X) (hv : pureSupp s = true → pureVal c e st s.inst = some X)
    {rec : Operand → Option Iv} (hrec : ∀ y ∈ s.inst.ops, ∀ Y i, H.evalOp e y = some Y → rec y = some i → i.Sat (st.word Y))
    {i : Iv} (h : defIv rec s = some i) : i.Sat (st.word X) := by
  unfold defIv at h
  split at h
  · rename_i d m op a b hsd hsi
    have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
    split at h
    · rename_i hc
      obtain ⟨hop, hm⟩ := hc
      cases hra : rec a with
      | none => simp [hra] at h
      | some ia =>
        cases hrb : rec b with
        | none => simp [hra, hrb] at h
        | some ib =>
          simp only [hra, hrb] at h
          obtain ⟨r, hr, hri⟩ := Option.bind_eq_some_iff.mp h
          split at hri
          · rename_i hlt
            cases hri
            have hpv := hv hsupp
            rw [hsi] at hpv
            obtain ⟨A, B, hA, -, hB, hbin⟩ := pureVal_bin hpv
            have hops : a ∈ s.inst.ops ∧ b ∈ s.inst.ops := by simp [hsi, H.HInst.ops, Inst.args]
            have hsa := hrec a hops.1 A ia hA hra
            have hsbb := hrec b hops.2 B ib hB hrb
            -- the width of the operation is the declared width of the result
            have hdecl : (x, Ty.int m) ∈ Cfg.declsOf f := by
              have hxd : x = d := by simpa [hsd] using hxs
              subst hxd
              exact Cfg.declsOf_dst (List.mem_of_find?_eq_some hsb) hsm (by simp [hsd])
            have hXb := (fitsIn_width (hT x _ X hdecl hX) rfl st).1
            have hAb : A.bits = m := (binVal_res_bits hbin).symm.trans hXb
            have hwA : st.word A < 2 ^ m := lt_of_le_of_lt hsa.2 hlt.2.1
            have hwB : st.word B < 2 ^ m := lt_of_le_of_lt hsbb.2 hlt.2.2
            have h256 : 2 ^ m ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) hm
            rw [binVal_wordAt hbin hAb, eval_narrow hop hm hr hsa hsbb hwA hwB hlt.1]
            exact binIv_sound hr hsa hsbb (lt_of_lt_of_le hwA h256) (lt_of_lt_of_le hwB h256)
          · cases hri
    · cases h
  · rename_i d op a m' hsd hsi
    have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
    split_ifs at h with hop
    · obtain ⟨ia, hra, hri⟩ := Option.bind_eq_some_iff.mp h
      split at hri
      · rename_i hlt
        obtain rfl := Option.some.inj hri
        have hpv := hv hsupp
        rw [hsi] at hpv
        unfold pureVal at hpv
        split at hpv
        · rename_i w st₁ hi
          cases hpv
          obtain ⟨A, V, hA, -, hcast, hvals, -⟩ := (FoldRules.stepInst_cast_ok (c := c) (I := default)).mp hi
          obtain rfl := List.singleton_inj.mp hvals
          have hsa := hrec a (by simp [hsi, H.HInst.ops, Inst.args]) A ia hA hra
          have hwa : st.word A < 2 ^ m' := lt_of_le_of_lt hsa.2 hlt
          rw [castVal_wrap hop hcast]
          show ia.Sat (wrap m' (st.word A : Int))
          rw [wrap_nat hwa]
          exact hsa
        · cases hpv
      · cases hri
  · cases h

/-- What `bnd` says at a point where the definitions hold now (`DefPoint`) and the environment holds values of their declared types:
    the word of the operand's value is in the interval. -/
theorem bnd_sound {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hT : EnvFits c.structs f e) :
    ∀ (n : Nat) (o : Operand) (X : H.Val), (∀ x d, o = .var x → defOf f x = some d → DomAt f.skel f.dom b k x) →
      H.evalOp e o = some X → ∀ i, bnd f n o = some i → i.Sat (st.word X)
  | _, .imm w v, X, _, hX, i, h => by
    simp only [bnd, Option.some.injEq] at h
    simp only [H.evalOp, Option.some.injEq] at hX
    subst h hX
    exact Iv.sat_point
  | 0, .var x, X, _, hX, i, h => tyIv_sat hT hX h st
  | n + 1, .var x, X, hdom, hX, i, h => by
    have hXe : e[x]? = some X := hX
    simp only [bnd] at h
    cases hdef : defOf f x with
    | none =>
      rw [hdef] at h
      exact tyIv_sat hT hXe h st
    | some dd =>
      obtain ⟨ba, ka, s⟩ := dd
      rw [hdef] at h
      have hx := hdom x _ rfl hdef
      obtain ⟨sblk, hsb, hss, hxs⟩ := defOf_spec hP hdef
      refine meetOpt_sat h (fun j hj => tyIv_sat hT hXe hj st) (fun j hj => ?_)
      exact defIv_sat hT hsb (List.mem_of_getElem? hss) hxs hXe (fun hsupp => defOf_val hP hd hdef hx hsupp hXe)
        (fun y hy Y iy hY hiy => bnd_sound hP hb hr hd hT n y Y (fun x' d' hyx hdy => by
          subst hyx
          exact defOf_op_dom hP hb hr hd hdef (by
            unfold defIv at hj
            split at hj
            · rename_i hsd hsi
              simp [pureSupp, hsd, hsi, pureOne]
            · rename_i hsd hsi
              simp [pureSupp, hsd, hsi, pureOne]
            · cases hj) hx hy hdy) hY iy hiy) hj

/-! ## The signed bound of `saddo` -/

/-- An interval `(l, h)` of the signed reading at width `n` (`signed n`) of an operand's word, from its definitions: an
    immediate's point; `sext y` to `in` from a variable `y` declared at a width `1 ≤ M ≤ n`: the signed `M`-bit integers,
    `[-2 ^ (M - 1), 2 ^ (M - 1) - 1]`; `add a b` with `a` of width `n ≥ 1`, where both ends of the sum of the operands'
    intervals are signed `n`-bit integers (nothing wraps). -/
def sbnd (f : HFunc) (n : Nat) : Nat → Operand → Option (Int × Int)
  | _, .imm _ v => some (signed n v, signed n v)
  | 0, .var _ => none
  | d + 1, .var x =>
    match defOf f x with
    | some (_, _, s) =>
      match s.dsts, s.inst with
      | [_], .base (.cast .sext (.var y) (.int m)) =>
        match opWidth f (.var y) with
        | some k => if m = n ∧ 1 ≤ k ∧ k ≤ n then some (-2 ^ (k - 1), 2 ^ (k - 1) - 1) else none
        | none => none
      | [_], .base (.bin .add a b) =>
        match sbnd f n d a, sbnd f n d b with
        | some (la, ha), some (lb, hb) =>
          if opWidth f a = some n ∧ 1 ≤ n ∧ fitsSigned n (la + lb) ∧ fitsSigned n (ha + hb) then some (la + lb, ha + hb)
          else none
        | _, _ => none
      | _, _ => none
    | none => none

/-- An integer between two signed `n`-bit integers is one. -/
theorem fits_between {n : Nat} {l h z : Int} (hl : fitsSigned n l = true) (hh : fitsSigned n h = true) (hlz : l ≤ z)
    (hzh : z ≤ h) : fitsSigned n z = true := by
  simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq] at hl hh ⊢
  omega

/-- What `sbnd` says at a point where the definitions hold now (`DefPoint`) and the environment holds values of their declared
    types: the signed reading at `n` of the operand's word is in the interval. -/
theorem sbnd_sound {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hT : EnvFits c.structs f e) (n : Nat) :
    ∀ (d : Nat) (o : Operand) (X : H.Val), (∀ x dd, o = .var x → defOf f x = some dd → DomAt f.skel f.dom b k x) →
      H.evalOp e o = some X → ∀ l h, sbnd f n d o = some (l, h) → l ≤ signed n (st.word X) ∧ signed n (st.word X) ≤ h
  | _, .imm w v, X, _, hX, l, h, hs => by
    simp only [sbnd, Option.some.injEq, Prod.mk.injEq] at hs
    simp only [H.evalOp, Option.some.injEq] at hX
    subst hX
    obtain ⟨rfl, rfl⟩ := hs
    simp [H.State.word, H.Val.word]
  | 0, .var x, X, _, hX, l, h, hs => by simp [sbnd] at hs
  | d + 1, .var x, X, hdom, hX, l, h, hs => by
    have hXe : e[x]? = some X := hX
    simp only [sbnd] at hs
    cases hdef : defOf f x with
    | none => rw [hdef] at hs; cases hs
    | some dd =>
      obtain ⟨ba, ka, s⟩ := dd
      rw [hdef] at hs
      have hx := hdom x _ rfl hdef
      simp only at hs
      split at hs
      · rename_i y m hsd hsi
        have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
        have hpv := defOf_val hP hd hdef hx hsupp hXe
        rw [hsi] at hpv
        split at hs
        · rename_i k' hk'
          split at hs
          · rename_i hc
            obtain ⟨rfl, hk1, hkn⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            unfold pureVal at hpv
            split at hpv
            · rename_i w st₁ hi
              cases hpv
              obtain ⟨A, V, hA, -, hcast, hvals, -⟩ := (FoldRules.stepInst_cast_ok (c := c) (I := default)).mp hi
              obtain rfl := List.singleton_inj.mp hvals
              obtain ⟨t, ht, htw⟩ := Option.bind_eq_some_iff.mp hk'
              obtain ⟨hAb, hwA⟩ := fitsIn_width (hT y t A (Steps.mem_of_lookup ht) hA) htw st
              rw [castVal_sext hcast, hAb]
              obtain ⟨h1, h2, -⟩ := signed_bounds hk1 hwA
              have hpow : (2 : Int) ^ (k' - 1) ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              have hfit : fitsSigned m (signed k' (st.word A)) = true := by
                simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq]
                omega
              show _ ≤ signed m (wrap m (signed k' (st.word A))) ∧ signed m (wrap m (signed k' (st.word A))) ≤ _
              rw [signed_wrap_of_fits (by omega) hfit]
              omega
            · cases hpv
          · cases hs
        · cases hs
      · rename_i a b' hsd hsi
        have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
        have hpv := defOf_val hP hd hdef hx hsupp hXe
        rw [hsi] at hpv
        split at hs
        · rename_i la ua lb ub hra hrb
          split at hs
          · rename_i hc
            obtain ⟨hwa, hn1, hfl, hfh⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨A, B, hA, -, hB, hbin⟩ := pureVal_bin hpv
            have hops : a ∈ s.inst.ops ∧ b' ∈ s.inst.ops := by simp [hsi, H.HInst.ops, Inst.args]
            have hdo : ∀ o ∈ s.inst.ops, ∀ x' dd, o = .var x' → defOf f x' = some dd → DomAt f.skel f.dom b k x' :=
              fun o ho x' dd hox hdy => by
                subst hox
                exact defOf_op_dom hP hb hr hd hdef hsupp hx ho hdy
            have hsa := sbnd_sound hP hb hr hd hT n d a A (hdo a hops.1) hA la ua hra
            have hsb := sbnd_sound hP hb hr hd hT n d b' B (hdo b' hops.2) hB lb ub hrb
            have hfit : fitsSigned n (signed n (st.word A) + signed n (st.word B)) = true :=
              fits_between hfl hfh (by omega) (by omega)
            have hw : st.word X = wrap n (signed n (st.word A) + signed n (st.word B)) := by
              rw [binVal_wordAt hbin (opWidth_bits hT hA hwa)]
              simp only [BinOp.eval]
              apply wrap_congr
              rw [Int.add_emod, ← signed_emod n (st.word A), ← signed_emod n (st.word B), ← Int.add_emod]
            rw [hw, signed_wrap_of_fits hn1 hfit]
            omega
          · cases hs
        · cases hs
      · cases hs

/-- `saddo a b` at the width `n` of `a`, where both ends of the sum of the intervals `sbnd` gives of the operands' signed readings
    at `n` are signed `n`-bit integers. -/
def saddoSafe (f : HFunc) : HInst → Bool
  | .base (.ovf .saddo a b) =>
    match opWidth f a with
    | some n =>
      match sbnd f n bndDepth a, sbnd f n bndDepth b with
      | some (la, ha), some (lb, hb) => fitsSigned n (la + lb) && fitsSigned n (ha + hb)
      | _, _ => false
    | none => false
  | _ => false

/-- The flag of a checked statement that `saddoSafe` accepts is false, at a point where the definitions and the types hold, for
    operands in scope there. -/
theorem saddoSafe_sound {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st)
    (hT : EnvFits c.structs f e) {i : HInst} {a b' : Operand} (hab : opsOf i = some (a, b'))
    (hdom : ∀ o ∈ [a, b'], ∀ z, o = .var z → DomAt f.skel f.dom b k z) {x y : H.Val} (hxa : H.evalOp e a = some x)
    (hyb : H.evalOp e b' = some y) (h : saddoSafe f i = true) : flagOf i x.bits (st.word x) (st.word y) = false := by
  unfold saddoSafe at h
  split at h
  · rename_i a₀ b₀
    simp only [opsOf, Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    split at h
    · rename_i n hn
      split at h
      · rename_i la ua lb ub hsa hsb
        simp only [Bool.and_eq_true] at h
        rw [opWidth_bits hT hxa hn]
        have hx := sbnd_sound hP hb hr hd hT n bndDepth a₀ x (fun z _ hz _ => hdom a₀ (by simp) z hz) hxa la ua hsa
        have hy := sbnd_sound hP hb hr hd hT n bndDepth b₀ y (fun z _ hz _ => hdom b₀ (by simp) z hz) hyb lb ub hsb
        have hfit := fits_between (z := signed n (st.word x) + signed n (st.word y)) h.1 h.2 (by omega) (by omega)
        simp [flagOf, OvfOp.eval, hfit]
      · cases h
    · cases h
  · cases h

/-! ## The interval at the statement, the guard, and the check of a flag -/

/-- An interval of the word of the operand `o` before statement `k` of `blk`: `bnd`, met with the integer claim (transfer `T`), the
    claim about the words and the claim about the words of the transfer `TZ` there. -/
def ivAt (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (o : Operand) :
    Option Iv :=
  meetOpt (meetOpt (meetOpt (bnd f bndDepth o) ((factsTakeT T R blk k).opIv o)) ((factsTakeW RW blk k).opIv o))
    ((factsTakeT TZ RZ blk k).opIv o)

/-- `usubo a b` in `blk`, where the scoped guard of a block on its dominator chain says `word b ≤ word a`. -/
def guardOk (f : HFunc) (RW : Hint) (blk : HBlock) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.ovf .usubo (.var a) (.var b)) => guardDom f RW blk a b
  | _ => false

/-- The flag of the checked statement `s`, statement `k` of `blk`, is false: by the guard, by the signed readings of the operands
    of `saddo` (`saddoSafe`), or by the intervals of its operands at the width of the first (`ivAt`, `ovfSafe`). -/
def flagFalse (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt) :
    Bool :=
  guardOk f RW blk s || saddoSafe f s.inst ||
    match opsOf s.inst with
    | some (a, b) =>
      match opWidth f a, ivAt f T R RW TZ RZ blk k a, ivAt f T R RW TZ RZ blk k b with
      | some n, some ia, some ib => ovfSafe s.inst n ia ib
      | _, _, _ => false
    | none => false

theorem opWidthM_eq (f : HFunc) (o : Operand) : opWidthM f.tyMap o = opWidth f o := by
  cases o <;> simp [opWidthM, opWidth, tysOf, HFunc.tyMap_find?_declsOf]

theorem tyIvM_eq (f : HFunc) (x : Nat) : tyIvM f.tyMap x = tyIv f x := by
  simp [tyIvM, tyIv, tysOf, HFunc.tyMap_find?_declsOf]

theorem bndM_eq (f : HFunc) : ∀ n o, bndM f.tyMap f.defMap n o = bnd f n o
  | n, .imm _ _ => by cases n <;> rfl
  | 0, .var x => tyIvM_eq f x
  | n + 1, .var x => by
    simp only [bndM, bnd, RangeRel.defMap_find?_eq_defOf, tyIvM_eq]
    cases defOf f x with
    | none => rfl
    | some d =>
      have ih : bndM f.tyMap f.defMap n = bnd f n := funext (bndM_eq f n)
      rw [ih]

theorem sbndM_eq (f : HFunc) (n : Nat) : ∀ d o, sbndM f.tyMap f.defMap n d o = sbnd f n d o
  | d, .imm _ _ => by cases d <;> rfl
  | 0, .var _ => rfl
  | d + 1, .var x => by
    simp only [sbndM, sbnd, RangeRel.defMap_find?_eq_defOf, opWidthM_eq]
    cases defOf f x with
    | none => rfl
    | some dd =>
      have ih : ∀ o, sbndM f.tyMap f.defMap n d o = sbnd f n d o := sbndM_eq f n d
      simp only [ih]; rfl

theorem saddoSafeM_eq (f : HFunc) (i : HInst) : saddoSafeM f.tyMap f.defMap i = saddoSafe f i := by
  cases i with
  | base bi =>
    cases bi with
    | ovf op a b => cases op <;> simp [saddoSafeM, saddoSafe, opWidthM_eq, sbndM_eq] <;> rfl
    | _ => rfl
  | _ => rfl

theorem ivAtM_eq (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (o : Operand) :
    ivAtM f.tyMap f.defMap T R RW TZ RZ blk k o = ivAt f T R RW TZ RZ blk k o := by
  simp only [ivAtM, ivAt, bndM_eq]

theorem guardOkM_eq (f : HFunc) (RW : Hint) (blk : HBlock) (s : HStmt) :
    guardOkM f f.blockMap (Steps.defsOf f.skel) f.dom RW blk s = guardOk f RW blk s := by
  rcases s with ⟨ds, i⟩
  cases i with
  | base bi =>
    cases bi with
    | ovf op a b => cases op <;> cases a <;> cases b <;> simp [guardOkM, guardOk, guardDomM_eq]
    | _ => rfl
  | _ => rfl

theorem flagFalseM_eq (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt) :
    flagFalseM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap T R RW TZ RZ blk k s =
      flagFalse f T R RW TZ RZ blk k s := by
  simp only [flagFalseM, flagFalse, guardOkM_eq, saddoSafeM_eq, opWidthM_eq, ivAtM_eq]; rfl

theorem ivAtFM_eq {t1 t2 t3 : Option Nat} {FM FWM FZM : RangeH.FactsM}
    (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat)
    (h1 : FM.Equiv t1 (factsTakeT T R blk k))
    (h2 : FWM.Equiv t2 (factsTakeW RW blk k))
    (h3 : FZM.Equiv t3 (factsTakeT TZ RZ blk k)) (o : Operand) :
    ivAtFM f.tyMap f.defMap FM FWM FZM o = ivAt f T R RW TZ RZ blk k o := by
  simp only [ivAtFM, ivAt, bndM_eq, h1.opIv_eq, h2.opIv_eq, h3.opIv_eq]

theorem flagFalseFM_eq {t1 t2 t3 : Option Nat} {FM FWM FZM : RangeH.FactsM}
    (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt)
    (h1 : FM.Equiv t1 (factsTakeT T R blk k))
    (h2 : FWM.Equiv t2 (factsTakeW RW blk k))
    (h3 : FZM.Equiv t3 (factsTakeT TZ RZ blk k)) :
    flagFalseFM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap RW FM FWM FZM blk s =
      flagFalse f T R RW TZ RZ blk k s := by
  simp only [flagFalseFM, flagFalse, guardOkM_eq, saddoSafeM_eq, opWidthM_eq,
    ivAtFM_eq f T R RW TZ RZ blk k h1 h2 h3]; rfl

/-- What `ivAt` says, at a point where the claims, the definitions and the types hold. -/
theorem ivAt_sat {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {T TZ : Transfer} {R RW RZ : Hint} {b k : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hF : (factsTakeT T R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e) (hZ : (factsTakeT TZ RZ blk k).WHolds st e)
    (hd : DefPoint (pureSpec c) f b k e st) (hT : EnvFits c.structs f e) {o : Operand}
    (hdom : ∀ x, o = .var x → DomAt f.skel f.dom b k x) {X : H.Val} (hX : H.evalOp e o = some X) {i : Iv}
    (h : ivAt f T R RW TZ RZ blk k o = some i) : i.Sat (st.word X) := by
  refine meetOpt_sat h (fun j hj => meetOpt_sat hj (fun j' hj' => meetOpt_sat hj' (fun j'' hj'' => ?_) (fun j'' hj'' => ?_))
    (fun j' hj' => ?_)) (fun j hj => ?_)
  · exact bnd_sound hP hb hr hd hT bndDepth o X (fun x _ hx _ => hdom x hx) hX j'' hj''
  · obtain ⟨n, hn, -, hs⟩ := Facts.holds_opIv hF hj''
    rw [hX] at hn
    obtain rfl := Option.some.inj hn
    exact hs
  · exact (wsat_of_eval hW hj' hX).2.2
  · exact (wsat_of_eval hZ hj hX).2.2

/-- The flag of a checked statement that `flagFalse` accepts is false, at a point where the claims, the guard's facts, the
    definitions and the types hold. -/
theorem flagFalse_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {T TZ : Transfer}
    {R RW RZ : Hint} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} {p : HInst} (hF : (factsTakeT T R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e)
    (hZ : (factsTakeT TZ RZ blk k).WHolds st e) (hG : GuardPoint f RW b e st)
    (hd : DefPoint (pureSpec c) f b k e st) (hT : EnvFits c.structs f e) (hp : plainOf s.inst = some p)
    (hi : H.stepInst c I e st s.inst = .ok vals st') (hff : flagFalse f T R RW TZ RZ blk k s = true) :
    ∃ w, pureVal c e st p = some w ∧ vals = [w, .int 1 0] := by
  obtain ⟨a, b', x, y, w, hab, hxa, hyb, hxy, hw, hvals, -⟩ := stepInst_checked hp hi
  refine ⟨w, hw, ?_⟩
  rw [hvals]
  suffices hfl : flagOf s.inst x.bits (st.word x) (st.word y) = false by rw [hfl]; rfl
  have hdom : ∀ o ∈ [a, b'], ∀ z, o = .var z → DomAt f.skel f.dom b k z := fun o ho z hz =>
    MemLeg.ops_domAt hP hb hr hs o (by
      rcases s with ⟨ds, i⟩
      simp only at hab
      cases i <;> simp only [opsOf, reduceCtorEq] at hab
      · rename_i i
        cases i <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        simpa [H.HInst.args, H.HInst.skel, Inst.args] using ho
      · obtain ⟨rfl, rfl⟩ := hab
        simpa [H.HInst.args, H.HInst.skel, Inst.args] using ho) z hz
  rcases (Bool.or_eq_true_iff.mp hff).imp_left Bool.or_eq_true_iff.mp with (hg | hsa) | hv
  · -- the guard
    unfold guardOk at hg
    split at hg
    · rename_i a₀ b₀ hsi
      obtain ⟨X, Y, hX, hY, -, -, hle⟩ := guardDom_sound hb hG hg
      rw [hsi] at hab
      simp only [opsOf, Option.some.injEq, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      have hX' : x = X := Option.some.inj (hxa.symm.trans (by simpa [H.evalOp] using hX))
      have hY' : y = Y := Option.some.inj (hyb.symm.trans (by simpa [H.evalOp] using hY))
      subst hX' hY'
      rw [hsi]
      simp only [flagOf, OvfOp.eval, decide_eq_false_iff_not, not_lt]
      exact hle
    · cases hg
  · exact saddoSafe_sound hP hb hr hd hT hab hdom hxa hyb hsa
  · rw [hab] at hv
    simp only at hv
    split at hv
    · rename_i n ia ib hn hia hib
      have hxn : x.bits = n := opWidth_bits hT hxa hn
      rw [hxn]
      exact ovfSafe_sound hv (ivAt_sat hP hb hr hF hW hZ hd hT (hdom a (by simp)) hxa hia)
        (ivAt_sat hP hb hr hF hW hZ hd hT (hdom b' (by simp)) hyb hib)
    · cases hv

/-- Witness-parameterized `bnd_sound`. -/
theorem bnd_soundW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hT : EnvFits c.structs f e) :
    ∀ (n : Nat) (o : Operand) (X : H.Val), (∀ x d, o = .var x → defOf f x = some d → DomAt f.skel TD b k x) →
      H.evalOp e o = some X → ∀ i, bnd f n o = some i → i.Sat (st.word X)
  | _, .imm w v, X, _, hX, i, h => by
    simp only [bnd, Option.some.injEq] at h
    simp only [H.evalOp, Option.some.injEq] at hX
    subst h hX
    exact Iv.sat_point
  | 0, .var x, X, _, hX, i, h => tyIv_sat hT hX h st
  | n + 1, .var x, X, hdom, hX, i, h => by
    have hXe : e[x]? = some X := hX
    simp only [bnd] at h
    cases hdef : defOf f x with
    | none =>
      rw [hdef] at h
      exact tyIv_sat hT hXe h st
    | some dd =>
      obtain ⟨ba, ka, s⟩ := dd
      rw [hdef] at h
      have hx := hdom x _ rfl hdef
      obtain ⟨sblk, hsb, hss, hxs⟩ := RangeRel.defOf_specW hP hdef
      refine meetOpt_sat h (fun j hj => tyIv_sat hT hXe hj st) (fun j hj => ?_)
      exact defIv_sat hT hsb (List.mem_of_getElem? hss) hxs hXe (fun hsupp => RangeRel.defOf_valW hP hd hdef hx hsupp hXe)
        (fun y hy Y iy hY hiy => bnd_soundW hP hb hr hd hT n y Y (fun x' d' hyx hdy => by
          subst hyx
          exact RangeRel.defOf_op_domW hP hb hr hd hdef (by
            unfold defIv at hj
            split at hj
            · rename_i hsd hsi
              simp [pureSupp, hsd, hsi, pureOne]
            · rename_i hsd hsi
              simp [pureSupp, hsd, hsi, pureOne]
            · cases hj) hx hy hdy) hY iy hiy) hj

/-- Witness-parameterized `sbnd_sound`. -/
theorem sbnd_soundW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hT : EnvFits c.structs f e) (n : Nat) :
    ∀ (d : Nat) (o : Operand) (X : H.Val), (∀ x dd, o = .var x → defOf f x = some dd → DomAt f.skel TD b k x) →
      H.evalOp e o = some X → ∀ l h, sbnd f n d o = some (l, h) → l ≤ signed n (st.word X) ∧ signed n (st.word X) ≤ h
  | _, .imm w v, X, _, hX, l, h, hs => by
    simp only [sbnd, Option.some.injEq, Prod.mk.injEq] at hs
    simp only [H.evalOp, Option.some.injEq] at hX
    subst hX
    obtain ⟨rfl, rfl⟩ := hs
    simp [H.State.word, H.Val.word]
  | 0, .var x, X, _, hX, l, h, hs => by simp [sbnd] at hs
  | d + 1, .var x, X, hdom, hX, l, h, hs => by
    have hXe : e[x]? = some X := hX
    simp only [sbnd] at hs
    cases hdef : defOf f x with
    | none => rw [hdef] at hs; cases hs
    | some dd =>
      obtain ⟨ba, ka, s⟩ := dd
      rw [hdef] at hs
      have hx := hdom x _ rfl hdef
      simp only at hs
      split at hs
      · rename_i y m hsd hsi
        have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
        have hpv := RangeRel.defOf_valW hP hd hdef hx hsupp hXe
        rw [hsi] at hpv
        split at hs
        · rename_i k' hk'
          split at hs
          · rename_i hc
            obtain ⟨rfl, hk1, hkn⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            unfold pureVal at hpv
            split at hpv
            · rename_i w st₁ hi
              cases hpv
              obtain ⟨A, V, hA, -, hcast, hvals, -⟩ := (FoldRules.stepInst_cast_ok (c := c) (I := default)).mp hi
              obtain rfl := List.singleton_inj.mp hvals
              obtain ⟨t, ht, htw⟩ := Option.bind_eq_some_iff.mp hk'
              obtain ⟨hAb, hwA⟩ := fitsIn_width (hT y t A (Steps.mem_of_lookup ht) hA) htw st
              rw [castVal_sext hcast, hAb]
              obtain ⟨h1, h2, -⟩ := signed_bounds hk1 hwA
              have hpow : (2 : Int) ^ (k' - 1) ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              have hfit : fitsSigned m (signed k' (st.word A)) = true := by
                simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq]
                omega
              show _ ≤ signed m (wrap m (signed k' (st.word A))) ∧ signed m (wrap m (signed k' (st.word A))) ≤ _
              rw [signed_wrap_of_fits (by omega) hfit]
              omega
            · cases hpv
          · cases hs
        · cases hs
      · rename_i a b' hsd hsi
        have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, pureOne]
        have hpv := RangeRel.defOf_valW hP hd hdef hx hsupp hXe
        rw [hsi] at hpv
        split at hs
        · rename_i la ua lb ub hra hrb
          split at hs
          · rename_i hc
            obtain ⟨hwa, hn1, hfl, hfh⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨A, B, hA, -, hB, hbin⟩ := pureVal_bin hpv
            have hops : a ∈ s.inst.ops ∧ b' ∈ s.inst.ops := by simp [hsi, H.HInst.ops, Inst.args]
            have hdo : ∀ o ∈ s.inst.ops, ∀ x' dd, o = .var x' → defOf f x' = some dd → DomAt f.skel TD b k x' :=
              fun o ho x' dd hox hdy => by
                subst hox
                exact RangeRel.defOf_op_domW hP hb hr hd hdef hsupp hx ho hdy
            have hsa := sbnd_soundW hP hb hr hd hT n d a A (hdo a hops.1) hA la ua hra
            have hsb := sbnd_soundW hP hb hr hd hT n d b' B (hdo b' hops.2) hB lb ub hrb
            have hfit : fitsSigned n (signed n (st.word A) + signed n (st.word B)) = true :=
              fits_between hfl hfh (by omega) (by omega)
            have hw : st.word X = wrap n (signed n (st.word A) + signed n (st.word B)) := by
              rw [binVal_wordAt hbin (opWidth_bits hT hA hwa)]
              simp only [BinOp.eval]
              apply wrap_congr
              rw [Int.add_emod, ← signed_emod n (st.word A), ← signed_emod n (st.word B), ← Int.add_emod]
            rw [hw, signed_wrap_of_fits hn1 hfit]
            omega
          · cases hs
        · cases hs
      · cases hs

/-- Witness-parameterized `saddoSafe_sound`. -/
theorem saddoSafe_soundW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st)
    (hT : EnvFits c.structs f e) {i : HInst} {a b' : Operand} (hab : opsOf i = some (a, b'))
    (hdom : ∀ o ∈ [a, b'], ∀ z, o = .var z → DomAt f.skel TD b k z) {x y : H.Val} (hxa : H.evalOp e a = some x)
    (hyb : H.evalOp e b' = some y) (h : saddoSafe f i = true) : flagOf i x.bits (st.word x) (st.word y) = false := by
  unfold saddoSafe at h
  split at h
  · rename_i a₀ b₀
    simp only [opsOf, Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    split at h
    · rename_i n hn
      split at h
      · rename_i la ua lb ub hsa hsb
        simp only [Bool.and_eq_true] at h
        rw [opWidth_bits hT hxa hn]
        have hx := sbnd_soundW hP hb hr hd hT n bndDepth a₀ x (fun z _ hz _ => hdom a₀ (by simp) z hz) hxa la ua hsa
        have hy := sbnd_soundW hP hb hr hd hT n bndDepth b₀ y (fun z _ hz _ => hdom b₀ (by simp) z hz) hyb lb ub hsb
        have hfit := fits_between (z := signed n (st.word x) + signed n (st.word y)) h.1 h.2 (by omega) (by omega)
        simp [flagOf, OvfOp.eval, hfit]
      · cases h
    · cases h
  · cases h

/-- Witness-parameterized `ivAt_sat`. -/
theorem ivAt_satW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {T TZ : Transfer} {R RW RZ : Hint} {b k : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hF : (factsTakeT T R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e) (hZ : (factsTakeT TZ RZ blk k).WHolds st e)
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hT : EnvFits c.structs f e) {o : Operand}
    (hdom : ∀ x, o = .var x → DomAt f.skel TD b k x) {X : H.Val} (hX : H.evalOp e o = some X) {i : Iv}
    (h : ivAt f T R RW TZ RZ blk k o = some i) : i.Sat (st.word X) := by
  refine meetOpt_sat h (fun j hj => meetOpt_sat hj (fun j' hj' => meetOpt_sat hj' (fun j'' hj'' => ?_) (fun j'' hj'' => ?_))
    (fun j' hj' => ?_)) (fun j hj => ?_)
  · exact bnd_soundW hP hb hr hd hT bndDepth o X (fun x _ hx _ => hdom x hx) hX j'' hj''
  · obtain ⟨n, hn, -, hs⟩ := Facts.holds_opIv hF hj''
    rw [hX] at hn
    obtain rfl := Option.some.inj hn
    exact hs
  · exact (wsat_of_eval hW hj' hX).2.2
  · exact (wsat_of_eval hZ hj hX).2.2

/-- Map-backed `flagFalseFM` equals `flagFalseM` for an arbitrary dominator tree `TD`. -/
theorem flagFalseFM_eq_M {t1 t2 t3 : Option Nat} {FM FWM FZM : RangeH.FactsM} {TD : Steps.DomTree}
    (f : HFunc) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt)
    (h1 : FM.Equiv t1 (factsTakeT T R blk k))
    (h2 : FWM.Equiv t2 (factsTakeW RW blk k))
    (h3 : FZM.Equiv t3 (factsTakeT TZ RZ blk k)) :
    flagFalseFM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap RW FM FWM FZM blk s =
      flagFalseM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap T R RW TZ RZ blk k s := by
  simp only [flagFalseFM, flagFalseM, ivAtM_eq, ivAtFM_eq f T R RW TZ RZ blk k h1 h2 h3]

/-- Witness-parameterized `flagFalse_sound` for `flagFalseM` with an arbitrary dominator tree `TD`. -/
theorem flagFalseM_soundW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree}
    (hP : hPreWith f.skel TD = true) {T TZ : Transfer}
    {R RW RZ : Hint} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} {p : HInst} (hF : (factsTakeT T R blk k).Holds e) (hW : (factsTakeW RW blk k).WHolds st e)
    (hZ : (factsTakeT TZ RZ blk k).WHolds st e) (hG : GuardPointW f TD RW b e st)
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hT : EnvFits c.structs f e) (hp : plainOf s.inst = some p)
    (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hff : flagFalseM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap T R RW TZ RZ blk k s = true) :
    ∃ w, pureVal c e st p = some w ∧ vals = [w, .int 1 0] := by
  obtain ⟨a, b', x, y, w, hab, hxa, hyb, hxy, hw, hvals, -⟩ := stepInst_checked hp hi
  refine ⟨w, hw, ?_⟩
  rw [hvals]
  suffices hfl : flagOf s.inst x.bits (st.word x) (st.word y) = false by rw [hfl]; rfl
  have hdom : ∀ o ∈ [a, b'], ∀ z, o = .var z → DomAt f.skel TD b k z := fun o ho z hz =>
    MemLeg.ops_domAtW hP hb hr hs o (by
      rcases s with ⟨ds, i⟩
      simp only at hab
      cases i <;> simp only [opsOf, reduceCtorEq] at hab
      · rename_i i
        cases i <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        simpa [H.HInst.args, H.HInst.skel, Inst.args] using ho
      · obtain ⟨rfl, rfl⟩ := hab
        simpa [H.HInst.args, H.HInst.skel, Inst.args] using ho) z hz
  unfold flagFalseM at hff
  simp only [saddoSafeM_eq, opWidthM_eq, ivAtM_eq] at hff
  rcases (Bool.or_eq_true_iff.mp hff).imp_left Bool.or_eq_true_iff.mp with (hg | hsa) | hv
  · unfold guardOkM at hg
    split at hg
    · rename_i a₀ b₀ hsi
      obtain ⟨X, Y, hX, hY, -, -, hle⟩ := guardDomM_soundW hb hG hg
      rw [hsi] at hab
      simp only [opsOf, Option.some.injEq, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      have hX' : x = X := Option.some.inj (hxa.symm.trans (by simpa [H.evalOp] using hX))
      have hY' : y = Y := Option.some.inj (hyb.symm.trans (by simpa [H.evalOp] using hY))
      subst hX' hY'
      rw [hsi]
      simp only [flagOf, OvfOp.eval, decide_eq_false_iff_not, not_lt]
      exact hle
    · cases hg
  · exact saddoSafe_soundW hP hb hr hd hT hab hdom hxa hyb hsa
  · rw [hab] at hv
    simp only at hv
    split at hv
    · rename_i n ia ib hn hia hib
      have hxn : x.bits = n := opWidth_bits hT hxa hn
      rw [hxn]
      exact ovfSafe_sound hv (ivAt_satW hP hb hr hF hW hZ hd hT (hdom a (by simp)) hxa hia)
        (ivAt_satW hP hb hr hF hW hZ hd hT (hdom b' (by simp)) hyb hib)
    · cases hv

end Fe.Sonatina.Stage3.Place.Cae
