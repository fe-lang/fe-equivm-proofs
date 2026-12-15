import Fe.Sonatina.Term.Check
import Fe.Sonatina.CheckArith

/-!
# The checker's intervals are sound

`absOp_sound`: the word a pure opcode pushes is in the interval `Term.absOp` gives from intervals its operands are in.
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe.Sonatina.Check

/-- The word `x` is in the interval. -/
def Iv.has (a : Iv) (x : UInt256) : Prop := a.lo ≤ x.toNat ∧ x.toNat ≤ a.hi

theorem toNat_lt (x : UInt256) : x.toNat < UInt256.size := x.val.isLt

theorem Iv.top_has (x : UInt256) : Iv.top.has x :=
  ⟨Nat.zero_le _, Nat.le_of_lt_succ (toNat_lt x)⟩

theorem Iv.const_has {n : Nat} {x : UInt256} (h : x.toNat = n) : (Iv.const n).has x :=
  ⟨h.symm.le, h.le⟩

theorem Iv.le_has {a b : Iv} {x : UInt256} (h : a.le b = true) (hx : a.has x) : b.has x := by
  simp only [Iv.le, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.trans hx.1, hx.2.trans h.2⟩

/-- A constant interval holds one word. -/
theorem Iv.isConst_eq {a : Iv} {x : UInt256} (h : a.isConst = true) (hx : a.has x) : x.toNat = a.lo := by
  simp only [Iv.isConst, beq_iff_eq] at h
  have := hx.1; have := hx.2
  omega

theorem has_bool (b : Bool) : Iv.bool.has (UInt256.fromBool b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem fromBool_toNat' (b : Bool) : (UInt256.fromBool b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem toNat_add (x y : UInt256) : (x + y).toNat = (x.toNat + y.toNat) % UInt256.size := rfl

theorem toNat_sub (x y : UInt256) : (UInt256.sub x y).toNat = (UInt256.size - y.toNat + x.toNat) % UInt256.size := rfl

theorem toNat_mul (x y : UInt256) : (UInt256.mul x y).toNat = (x.toNat * y.toNat) % UInt256.size := rfl

theorem toNat_div (x y : UInt256) : (UInt256.div x y).toNat = x.toNat / y.toNat := rfl

theorem ofNat_toNat (x : UInt256) : UInt256.ofNat x.toNat = x := Reasoning.Theory.u256_ofNat_toNat x

theorem toNat_mod_le (x y : UInt256) : (UInt256.mod x y).toNat ≤ min x.toNat (y.toNat - 1) := by
  rw [← ofNat_toNat x, ← ofNat_toNat y, mod_word (toNat_lt x) (toNat_lt y)]
  simp only [ofNat_toNat]
  split_ifs with h
  · exact Nat.zero_le _
  · have h1 := Nat.mod_le x.toNat y.toNat
    have h2 := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero h)
    rw [toNat_ofNat_lt (lt_of_le_of_lt h1 (toNat_lt x))]
    omega

theorem toNat_land_le (x y : UInt256) : (UInt256.land x y).toNat ≤ min x.toNat y.toNat := by
  rw [← ofNat_toNat x, ← ofNat_toNat y, and_word (toNat_lt x) (toNat_lt y)]
  simp only [ofNat_toNat]
  have h1 : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
  have h2 : x.toNat &&& y.toNat ≤ y.toNat := Nat.and_le_right
  rw [toNat_ofNat_lt (lt_of_le_of_lt h1 (toNat_lt x))]
  omega

theorem toNat_lt' (x y : UInt256) : (UInt256.lt x y).toNat = if x.toNat < y.toNat then 1 else 0 := by
  conv_lhs => rw [← ofNat_toNat x, ← ofNat_toNat y, lt_word (toNat_lt x) (toNat_lt y)]
  split_ifs <;> rfl

theorem toNat_gt' (x y : UInt256) : (UInt256.gt x y).toNat = if y.toNat < x.toNat then 1 else 0 := by
  conv_lhs => rw [← ofNat_toNat x, ← ofNat_toNat y, gt_word (toNat_lt x) (toNat_lt y)]
  simp only [gt_iff_lt]
  split_ifs <;> rfl

theorem toNat_eq' (x y : UInt256) : (UInt256.eq x y).toNat = if x.toNat = y.toNat then 1 else 0 := by
  conv_lhs => rw [← ofNat_toNat x, ← ofNat_toNat y, eq_word (toNat_lt x) (toNat_lt y)]
  split_ifs <;> rfl

theorem toNat_isZero (x : UInt256) : (UInt256.isZero x).toNat = if x.toNat = 0 then 1 else 0 := by
  conv_lhs => rw [← ofNat_toNat x, isZero_word (toNat_lt x)]
  split_ifs <;> rfl

theorem toNat_shr (s x : UInt256) : (UInt256.shiftRight x s).toNat = x.toNat >>> s.toNat := by
  conv_lhs => rw [← ofNat_toNat x, ← ofNat_toNat s, shr_word (toNat_lt s) (toNat_lt x)]
  have hx := toNat_lt x
  split_ifs with h
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    · rfl
    · exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) h)
  · rw [toNat_ofNat_lt]
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem toNat_shl (s x : UInt256) (hs : s.toNat < 256) (h : x.toNat <<< s.toNat < UInt256.size) :
    (UInt256.shiftLeft x s).toNat = x.toNat <<< s.toNat := by
  conv_lhs => rw [← ofNat_toNat x, ← ofNat_toNat s, shl_word (toNat_lt s) (toNat_lt x)]
  rw [ite_eq_right (by omega), wrap_nat, Nat.mod_eq_of_lt h, toNat_ofNat_lt h]

/-- The operands are constants: they are the words of the abstract ones. -/
theorem args_const : ∀ {as : List Iv} {args : List UInt256}, as.all Iv.isConst = true →
    List.Forall₂ Iv.has as args → (as.map fun a => UInt256.ofNat a.lo) = args
  | [], _, _, .nil => rfl
  | a :: as, x :: xs, hc, .cons hx hxs => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [List.map_cons, args_const hc.2 hxs, ← Iv.isConst_eq hc.1 hx, ofNat_toNat]

theorem absConst_sound {I : ExecutionEnv} {op : Operation} {as : List Iv} {args : List UInt256} {r : UInt256} {a : Iv}
    (h : absConst op as = some a) (ha : List.Forall₂ Iv.has as args) (hr : opEval I op args = some r) : a.has r := by
  unfold absConst at h
  split_ifs at h with hc
  rw [args_const hc ha] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [opEval, hw] at hr
  cases hr
  exact Iv.const_has rfl

section ranges

variable {a b : Iv} {x y : UInt256}

theorem add_has (ha : a.has x) (hb : b.has y) :
    (if a.hi + b.hi < UInt256.size then ⟨a.lo + b.lo, a.hi + b.hi⟩
      else if UInt256.size ≤ a.lo + b.lo then ⟨a.lo + b.lo - UInt256.size, a.hi + b.hi - UInt256.size⟩
      else .top : Iv).has (x + y) := by
  have hx := toNat_lt x; have hy := toNat_lt y
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  split_ifs
  · constructor <;> rw [toNat_add] <;> unfold UInt256.size at * <;> dsimp only <;> omega
  · constructor <;> rw [toNat_add] <;> unfold UInt256.size at * <;> dsimp only <;> omega
  · exact Iv.top_has _

theorem sub_has (ha : a.has x) (hb : b.has y) :
    (if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩
      else if a.hi < b.lo then ⟨a.lo + UInt256.size - b.hi, a.hi + UInt256.size - b.lo⟩
      else .top : Iv).has (UInt256.sub x y) := by
  have hx := toNat_lt x; have hy := toNat_lt y
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  split_ifs
  · constructor <;> rw [toNat_sub] <;> unfold UInt256.size at * <;> dsimp only <;> omega
  · constructor <;> rw [toNat_sub] <;> unfold UInt256.size at * <;> dsimp only <;> omega
  · exact Iv.top_has _

theorem mul_has (ha : a.has x) (hb : b.has y) :
    (if a.hi * b.hi < UInt256.size then ⟨a.lo * b.lo, a.hi * b.hi⟩ else .top : Iv).has (UInt256.mul x y) := by
  split_ifs with h
  · have hu := Nat.mul_le_mul ha.2 hb.2
    constructor <;> rw [toNat_mul, Nat.mod_eq_of_lt (lt_of_le_of_lt hu h)]
    · exact Nat.mul_le_mul ha.1 hb.1
    · exact hu
  · exact Iv.top_has _

theorem div_has (ha : a.has x) (hb : b.has y) :
    (if 0 < b.lo then ⟨a.lo / b.hi, a.hi / b.lo⟩ else ⟨0, a.hi⟩ : Iv).has (UInt256.div x y) := by
  have h3 := hb.1; have h4 := hb.2
  split_ifs with h <;> constructor <;> rw [toNat_div]
  · exact Nat.div_le_div ha.1 h4 (by omega)
  · exact Nat.div_le_div ha.2 h3 (by omega)
  · exact Nat.zero_le _
  · exact (Nat.div_le_self _ _).trans ha.2

theorem mod_has (ha : a.has x) (hb : b.has y) : (⟨0, min a.hi (b.hi - 1)⟩ : Iv).has (UInt256.mod x y) := by
  refine ⟨Nat.zero_le _, (toNat_mod_le x y).trans ?_⟩
  have := ha.2; have := hb.2
  dsimp only; omega

theorem and_has (ha : a.has x) (hb : b.has y) : (⟨0, min a.hi b.hi⟩ : Iv).has (UInt256.land x y) := by
  refine ⟨Nat.zero_le _, (toNat_land_le x y).trans ?_⟩
  have := ha.2; have := hb.2
  dsimp only; omega

theorem lt_has (ha : a.has x) (hb : b.has y) :
    (if a.hi < b.lo then .const 1 else if b.hi ≤ a.lo then .const 0 else .bool : Iv).has (UInt256.lt x y) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  split_ifs
  · exact Iv.const_has (by rw [toNat_lt', ite_eq_left (by omega)])
  · exact Iv.const_has (by rw [toNat_lt', ite_eq_right (by omega)])
  · exact has_bool _

theorem gt_has (ha : a.has x) (hb : b.has y) :
    (if b.hi < a.lo then .const 1 else if a.hi ≤ b.lo then .const 0 else .bool : Iv).has (UInt256.gt x y) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  split_ifs
  · exact Iv.const_has (by rw [toNat_gt', ite_eq_left (by omega)])
  · exact Iv.const_has (by rw [toNat_gt', ite_eq_right (by omega)])
  · exact has_bool _

theorem eq_has (ha : a.has x) (hb : b.has y) :
    (if a.hi < b.lo then .const 0 else if b.hi < a.lo then .const 0 else .bool : Iv).has (UInt256.eq x y) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  split_ifs
  · exact Iv.const_has (by rw [toNat_eq', ite_eq_right (by omega)])
  · exact Iv.const_has (by rw [toNat_eq', ite_eq_right (by omega)])
  · exact has_bool _

theorem isZero_has (ha : a.has x) : (if 0 < a.lo then .const 0 else .bool : Iv).has (UInt256.isZero x) := by
  have := ha.1
  split_ifs
  · exact Iv.const_has (by rw [toNat_isZero, ite_eq_right (by omega)])
  · exact has_bool _

theorem shr_has (ha : a.has x) (hb : b.has y) :
    (if a.isConst then ⟨b.lo >>> a.lo, b.hi >>> a.lo⟩ else ⟨0, b.hi⟩ : Iv).has (UInt256.shiftRight y x) := by
  split_ifs with h
  · have hx := Iv.isConst_eq h ha
    constructor <;> rw [toNat_shr, hx, Nat.shiftRight_eq_div_pow] <;> dsimp only <;> rw [Nat.shiftRight_eq_div_pow]
    · exact Nat.div_le_div_right hb.1
    · exact Nat.div_le_div_right hb.2
  · refine ⟨Nat.zero_le _, ?_⟩
    rw [toNat_shr, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans hb.2

theorem shl_has (ha : a.has x) (hb : b.has y) :
    (if a.isConst && a.lo < 256 && b.hi <<< a.lo < UInt256.size then ⟨b.lo <<< a.lo, b.hi <<< a.lo⟩
      else .top : Iv).has (UInt256.shiftLeft y x) := by
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hx := Iv.isConst_eq h1 ha
    have hu : y.toNat <<< a.lo ≤ b.hi <<< a.lo := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ hb.2
    constructor <;> rw [toNat_shl x y (by omega) (by rw [hx]; exact lt_of_le_of_lt hu h3), hx]
    · dsimp only
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ hb.1
    · exact hu
  · exact Iv.top_has _

end ranges

theorem evalOp_range {lim : Limits} {op : Operation} {as : List Iv} {args : List UInt256} {r : UInt256}
    (ha : List.Forall₂ Iv.has as args) (hr : evalOp op args = some r) : (absRange lim op as).has r := by
  unfold evalOp at hr
  split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
    rcases ha with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> unfold absRange <;> dsimp only <;>
    first
    | exact Iv.top_has _
    | exact has_bool _
    | exact add_has ha hb
    | exact sub_has ha hb
    | exact mul_has ha hb
    | exact div_has ha hb
    | exact mod_has ha hb
    | exact and_has ha hb
    | exact lt_has ha hb
    | exact gt_has ha hb
    | exact eq_has ha hb
    | exact isZero_has ha
    | exact shr_has ha hb
    | exact shl_has ha hb

theorem envOp_range {lim : Limits} {I : ExecutionEnv} {op : Operation} {as : List Iv} {args : List UInt256}
    {r : UInt256} (hcd : I.calldata.size ≤ lim.calldata) (hlim : lim.calldata < UInt256.size)
    (ha : List.Forall₂ Iv.has as args) (hr : envOp I op args = some r) : (absRange lim op as).has r := by
  unfold envOp at hr
  split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
    rcases ha with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> unfold absRange <;> dsimp only <;>
    first
    | exact Iv.top_has _
    | exact ⟨Nat.zero_le _, by rw [toNat_ofNat_lt (lt_of_le_of_lt hcd hlim)]; exact hcd⟩

/-- The word a pure opcode pushes is in the interval the checker gives it. -/
theorem absOp_sound {lim : Limits} {I : ExecutionEnv} {op : Operation} {as : List Iv} {args : List UInt256}
    {r : UInt256} (hcd : I.calldata.size ≤ lim.calldata) (hlim : lim.calldata < UInt256.size)
    (ha : List.Forall₂ Iv.has as args) (hr : opEval I op args = some r) : (absOp lim op as).has r := by
  unfold absOp
  cases hc : absConst op as with
  | some a => exact absConst_sound hc ha hr
  | none =>
    rw [Option.getD_none]
    cases he : evalOp op args with
    | some w =>
      rw [opEval, he] at hr
      cases hr
      exact evalOp_range ha he
    | none =>
      rw [opEval, he] at hr
      exact envOp_range hcd hlim ha hr

end Fe.Sonatina.Term
