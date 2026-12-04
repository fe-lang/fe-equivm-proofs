import Fe.Sonatina.Cfg.RangeFacts

/-!
# Deciding a comparison from the claims (tier 3 of `known_bits_simplify`, `s3/kb3`)

`Facts.decideCmp F op a b` is `some t` when the intervals the claims `F` give the operands `a` and `b` decide the comparison
`op a b` to `t`, and `Facts.decideIsZero F a` the same for `is_zero a`.  Each rule is on the intervals alone (`Iv.decideCmp`):

* `lt`, `gt`, `le`, `ge`: decided when the intervals do not overlap, or touch at one end the right way round (`lt a b` is
  `true` when `a.hi < b.lo`, `false` when `b.hi ≤ a.lo`);
* `eq`, `ne`: decided when the intervals are disjoint, or both are the same point;
* `slt`, `sgt`, `sle`, `sge`: only where both operands are below `2 ^ 255`, which is where the signed order of a word of 256
  bits is the unsigned one (`CmpOp.eval_slt` ...), by the rule of the unsigned counterpart.

`Facts.decideCmp_sound` and `Facts.decideIsZero_sound`: where a decision is `some t`, the operands are integers of 256 bits
(`Facts.Holds`) and the comparison of their values is `t`.  Nothing here depends on the state of H.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The unsigned comparisons and `eq`, `ne` on intervals (`none` for the signed operations, and where the intervals do not
    decide it). -/
def Iv.decideU : CmpOp → Iv → Iv → Option Bool
  | .lt, a, b => if a.hi < b.lo then some true else if b.hi ≤ a.lo then some false else none
  | .gt, a, b => if b.hi < a.lo then some true else if a.hi ≤ b.lo then some false else none
  | .le, a, b => if a.hi ≤ b.lo then some true else if b.hi < a.lo then some false else none
  | .ge, a, b => if b.hi ≤ a.lo then some true else if a.hi < b.lo then some false else none
  | .eq, a, b =>
    if a.hi < b.lo ∨ b.hi < a.lo then some false
    else if a.lo = a.hi ∧ b.lo = b.hi ∧ a.lo = b.lo then some true else none
  | .ne, a, b =>
    if a.hi < b.lo ∨ b.hi < a.lo then some true
    else if a.lo = a.hi ∧ b.lo = b.hi ∧ a.lo = b.lo then some false else none
  | _, _, _ => none

/-- The unsigned comparison a signed one agrees with where both operands are below `2 ^ 255`. -/
def unsignedCmp : CmpOp → CmpOp
  | .slt => .lt
  | .sgt => .gt
  | .sle => .le
  | .sge => .ge
  | op => op

/-- The decision of the comparison `op` on operands in the intervals `a` and `b` (`none`: the intervals do not decide it).
    Where both are below `2 ^ 255` a signed comparison is its unsigned counterpart. -/
def Iv.decideCmp (op : CmpOp) (a b : Iv) : Option Bool :=
  if a.hi < 2 ^ 255 ∧ b.hi < 2 ^ 255 then Iv.decideU (unsignedCmp op) a b else Iv.decideU op a b

/-- The comparison `op a b` is decided by the intervals of its operands. -/
def Facts.decideCmp (F : Facts) (op : CmpOp) (a b : Operand) : Option Bool :=
  match F.opIv a, F.opIv b with
  | some ia, some ib => Iv.decideCmp op ia ib
  | _, _ => none

/-- `is_zero a` is decided by the interval of `a`: zero when the interval is the point 0, nonzero when it excludes it. -/
def Facts.decideIsZero (F : Facts) (a : Operand) : Option Bool :=
  match F.opIv a with
  | some i => if i.hi = 0 then some true else if 0 < i.lo then some false else none
  | none => none

/-! ## Soundness -/

theorem CmpOp.eval_lt (bits x y : Nat) : CmpOp.eval .lt bits x y = decide (x < y) := rfl

theorem CmpOp.eval_gt (bits x y : Nat) : CmpOp.eval .gt bits x y = decide (y < x) := rfl

theorem CmpOp.eval_le (bits x y : Nat) : CmpOp.eval .le bits x y = decide (x ≤ y) := rfl

theorem CmpOp.eval_ge (bits x y : Nat) : CmpOp.eval .ge bits x y = decide (y ≤ x) := rfl

theorem CmpOp.eval_eq (bits x y : Nat) : CmpOp.eval .eq bits x y = (x == y) := rfl

theorem CmpOp.eval_ne (bits x y : Nat) : CmpOp.eval .ne bits x y = (x != y) := rfl

/-- The signed integer of 256 bits of a word below `2 ^ 255` is the word. -/
theorem signed256_of_lt {x : Nat} (h : x < 2 ^ 255) : signed 256 x = (x : Int) := by
  have h' : x < 2 ^ (256 - 1) := h
  simp only [signed, ite_eq_left h']

theorem CmpOp.eval_slt {x y : Nat} (hx : x < 2 ^ 255) (hy : y < 2 ^ 255) :
    CmpOp.eval .slt 256 x y = CmpOp.eval .lt 256 x y := by
  show decide (signed 256 x < signed 256 y) = decide (x < y)
  rw [signed256_of_lt hx, signed256_of_lt hy]
  simp

theorem CmpOp.eval_sgt {x y : Nat} (hx : x < 2 ^ 255) (hy : y < 2 ^ 255) :
    CmpOp.eval .sgt 256 x y = CmpOp.eval .gt 256 x y := by
  show decide (signed 256 x > signed 256 y) = decide (x > y)
  rw [signed256_of_lt hx, signed256_of_lt hy]
  simp

theorem CmpOp.eval_sle {x y : Nat} (hx : x < 2 ^ 255) (hy : y < 2 ^ 255) :
    CmpOp.eval .sle 256 x y = CmpOp.eval .le 256 x y := by
  show decide (signed 256 x ≤ signed 256 y) = decide (x ≤ y)
  rw [signed256_of_lt hx, signed256_of_lt hy]
  simp

theorem CmpOp.eval_sge {x y : Nat} (hx : x < 2 ^ 255) (hy : y < 2 ^ 255) :
    CmpOp.eval .sge 256 x y = CmpOp.eval .ge 256 x y := by
  show decide (signed 256 x ≥ signed 256 y) = decide (x ≥ y)
  rw [signed256_of_lt hx, signed256_of_lt hy]
  simp

/-- A signed comparison of words below `2 ^ 255` is its unsigned counterpart. -/
theorem CmpOp.eval_unsigned {op : CmpOp} {x y : Nat} (hx : x < 2 ^ 255) (hy : y < 2 ^ 255) :
    op.eval 256 x y = (unsignedCmp op).eval 256 x y := by
  cases op
  case slt => exact CmpOp.eval_slt hx hy
  case sgt => exact CmpOp.eval_sgt hx hy
  case sle => exact CmpOp.eval_sle hx hy
  case sge => exact CmpOp.eval_sge hx hy
  all_goals rfl

/-- A decision of an unsigned comparison or of `eq`, `ne` on intervals is the value of the comparison. -/
theorem Iv.decideU_sound {op : CmpOp} {a b : Iv} {x y : Nat} {t : Bool} (hx : a.Sat x) (hy : b.Sat y)
    (h : Iv.decideU op a b = some t) : op.eval 256 x y = t := by
  obtain ⟨hxl, hxh⟩ := hx
  obtain ⟨hyl, hyh⟩ := hy
  cases op
  case lt =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_lt]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case gt =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_gt]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case le =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_le]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case ge =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_ge]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case eq =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_eq]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case ne =>
    simp only [Iv.decideU] at h
    rw [CmpOp.eval_ne]
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h
  case slt => cases h
  case sgt => cases h
  case sle => cases h
  case sge => cases h

theorem Iv.decideCmp_sound {op : CmpOp} {a b : Iv} {x y : Nat} {t : Bool} (hx : a.Sat x) (hy : b.Sat y)
    (h : Iv.decideCmp op a b = some t) : op.eval 256 x y = t := by
  unfold Iv.decideCmp at h
  split at h
  · rename_i hc
    have hx' : x < 2 ^ 255 := by obtain ⟨-, hxh⟩ := hx; omega
    have hy' : y < 2 ^ 255 := by obtain ⟨-, hyh⟩ := hy; omega
    rw [CmpOp.eval_unsigned hx' hy']
    exact Iv.decideU_sound hx hy h
  · exact Iv.decideU_sound hx hy h

theorem Facts.decideCmp_sound {F : Facts} {e : HEnv} (hF : F.Holds e) {op a b t} (h : F.decideCmp op a b = some t) :
    ∃ x y, evalOp e a = some (.int 256 x) ∧ evalOp e b = some (.int 256 y) ∧ op.eval 256 x y = t := by
  unfold Facts.decideCmp at h
  cases hia : F.opIv a with
  | none => simp [hia] at h
  | some ia =>
    cases hib : F.opIv b with
    | none => simp [hia, hib] at h
    | some ib =>
      simp only [hia, hib] at h
      obtain ⟨x, hx, -, hsx⟩ := Facts.holds_opIv hF hia
      obtain ⟨y, hy, -, hsy⟩ := Facts.holds_opIv hF hib
      exact ⟨x, y, hx, hy, Iv.decideCmp_sound hsx hsy h⟩

theorem Facts.decideIsZero_sound {F : Facts} {e : HEnv} (hF : F.Holds e) {a t} (h : F.decideIsZero a = some t) :
    ∃ x, evalOp e a = some (.int 256 x) ∧ (x == 0) = t := by
  unfold Facts.decideIsZero at h
  cases hia : F.opIv a with
  | none => simp [hia] at h
  | some i =>
    simp only [hia] at h
    obtain ⟨x, hx, -, hxl, hxh⟩ := Facts.holds_opIv hF hia
    refine ⟨x, hx, ?_⟩
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h

/-! ## Checks -/

/-- Facts for the checks: `v1` in `[0, 10]`, `v2` in `[20, 30]`, `v3` the point 7, `v4` the point 0, `v5` in `[5, 25]`, `v6`
    in `[2 ^ 255, 2 ^ 255 + 1]`. -/
private def checkFacts : Facts :=
  ⟨[(1, ⟨0, 10⟩), (2, ⟨20, 30⟩), (3, ⟨7, 7⟩), (4, ⟨0, 0⟩), (5, ⟨5, 25⟩), (6, ⟨2 ^ 255, 2 ^ 255 + 1⟩)], []⟩

-- decided true
#guard checkFacts.decideCmp .lt (.var 1) (.var 2) == some true
#guard checkFacts.decideCmp .gt (.var 2) (.var 1) == some true
#guard checkFacts.decideCmp .le (.var 1) (.var 2) == some true
#guard checkFacts.decideCmp .le (.var 1) (.imm 256 10) == some true
#guard checkFacts.decideCmp .ge (.var 2) (.var 1) == some true
#guard checkFacts.decideCmp .eq (.var 3) (.imm 256 7) == some true
#guard checkFacts.decideCmp .ne (.var 1) (.var 2) == some true
#guard checkFacts.decideCmp .slt (.var 1) (.var 2) == some true
#guard checkFacts.decideCmp .sge (.var 2) (.var 1) == some true
#guard checkFacts.decideIsZero (.var 4) == some true
-- decided false
#guard checkFacts.decideCmp .lt (.var 2) (.var 1) == some false
#guard checkFacts.decideCmp .gt (.var 1) (.var 2) == some false
#guard checkFacts.decideCmp .le (.var 2) (.var 1) == some false
#guard checkFacts.decideCmp .ge (.var 1) (.var 2) == some false
#guard checkFacts.decideCmp .ge (.var 1) (.imm 256 11) == some false
#guard checkFacts.decideCmp .eq (.var 1) (.var 2) == some false
#guard checkFacts.decideCmp .ne (.var 3) (.imm 256 7) == some false
#guard checkFacts.decideCmp .sgt (.var 1) (.var 2) == some false
#guard checkFacts.decideCmp .sle (.var 2) (.var 1) == some false
#guard checkFacts.decideIsZero (.var 2) == some false
#guard checkFacts.decideIsZero (.imm 256 1) == some false
-- undecided: overlapping intervals, a missing fact, a signed comparison of words that may be negative, a width other than 256
#guard checkFacts.decideCmp .lt (.var 1) (.var 5) == none
#guard checkFacts.decideCmp .gt (.var 5) (.var 2) == none
#guard checkFacts.decideCmp .le (.var 1) (.imm 256 5) == none
#guard checkFacts.decideCmp .ge (.var 5) (.var 2) == none
#guard checkFacts.decideCmp .eq (.var 1) (.var 5) == none
#guard checkFacts.decideCmp .ne (.var 5) (.var 2) == none
#guard checkFacts.decideCmp .lt (.var 1) (.var 9) == none
#guard checkFacts.decideCmp .slt (.var 1) (.var 6) == none
#guard checkFacts.decideCmp .lt (.var 1) (.imm 64 100) == none
#guard checkFacts.decideIsZero (.var 1) == none
#guard checkFacts.decideIsZero (.var 9) == none

end Fe.Sonatina.Cfg.RangeH
