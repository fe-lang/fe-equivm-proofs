import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.RangeStep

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

`decideCond F k` is the decision of a comparison `k` the claims record (`Cond`), and `decideCond_sound` its soundness.  A statement
`v = lt a b`, `v = is_zero a`, ... whose comparison the claims before it decide has `decidedBy F s v`, the value `v` has
(`decidedBy_sound`, under `CalldataFits`): the comparison is the one `resultCond` gives, on the claims after the statement, which
keep the intervals of the operands.  Only the comparisons `resultCond` gives are decided that way: `lt`, `gt`, `le`, `ge`, `eq`, `ne`
and `is_zero`.  It is the one definition of "the claims decide this comparison" that the checkers of `known_bits_simplify`
(`Stage3/Steps/KbAlias.lean`) and of the branch pruning (`Stage3/Steps/BranchPruneRange.lean`) share.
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

/-! ## A comparison the claims record -/

/-- The value of the comparison `k` that the claims `F` give, if they give one. -/
def decideCond (F : Facts) : Cond → Option Bool
  | .cmp _ op a b => F.decideCmp op a b
  | .isZero _ a => F.decideIsZero a

/-- A comparison that the claims decide has the value they say. -/
theorem decideCond_sound {F : Facts} {e : HEnv} {k : Cond} {bb : Bool} (hd : decideCond F k = some bb)
    (hF : Facts.Holds e F) (hk : Cond.Holds e k) : e[k.dst]? = some (.int 1 (if bb then 1 else 0)) := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, ha, hb, hc⟩ := hk
    obtain ⟨x', y', ha', hb', hev⟩ := Facts.decideCmp_sound hF (show F.decideCmp op a b = some bb from hd)
    rw [ha] at ha'
    rw [hb] at hb'
    obtain rfl : x = x' := by simpa using ha'
    obtain rfl : y = y' := by simpa using hb'
    show e[c]? = _
    rw [hc, hev]
  | isZero c a =>
    obtain ⟨x, ha, hc⟩ := hk
    obtain ⟨x', ha', hev⟩ := Facts.decideIsZero_sound hF (show F.decideIsZero a = some bb from hd)
    rw [ha] at ha'
    obtain rfl : x = x' := by simpa using ha'
    show e[c]? = _
    rw [hc, hev]

/-! ## A statement the claims decide -/

/-- The value of the comparison `v` that the claims `F` before the statement `s` give, if `s` makes that comparison and its operands'
    intervals decide it. -/
def decidedBy (F : Facts) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, resultCond F s with
  | [(v', _)], some k => if v' == v then decideCond (stepFacts F s) k else none
  | _, _ => none

theorem decidedBy_dsts {F : Facts} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedBy F s v = some bb) :
    ∃ ty, s.dsts = [(v, ty)] := by
  unfold decidedBy at h
  rcases hd : s.dsts with _ | ⟨⟨v', ty⟩, _ | ⟨d2, ds⟩⟩ <;> simp only [hd] at h
  · cases h
  · cases hk : resultCond F s with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      by_cases hv : v' == v
      · exact ⟨ty, by rw [beq_iff_eq.mp hv]⟩
      · simp [hv] at h
  · cases h

/-- A statement that is a call decides no comparison: `resultCond` gives one only for a comparison or an `is_zero`. -/
theorem decidedBy_ne_call {F : Facts} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedBy F s v = some bb) {g : String}
    {as : List Operand} (hsi : s.inst = .base (.call g as)) : False := by
  obtain ⟨ty, hty⟩ := decidedBy_dsts h
  unfold decidedBy at h
  simp only [hty] at h
  cases hk : resultCond F s with
  | none => simp [hk] at h
  | some kk =>
    rcases resultCond_some hty hk with ⟨op, a, b, hsi', -⟩ | ⟨a, hsi', -⟩ <;> rw [hsi] at hsi' <;> cases hsi'

/-- The comparison a statement makes is among the claims after it. -/
theorem cond_mem_stepFacts {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond}
    (hsd : s.dsts = [(v, ty)]) (hk : resultCond F s = some k) : k ∈ (stepFacts F s).cond := by
  have hr : resultIv F s = none := by
    rcases resultCond_some hsd hk with ⟨op, a, b, hsi, -⟩ | ⟨a, hsi, -⟩ <;>
      exact resultIv_none (fun _ _ _ h => by rw [hsi] at h; cases h) fun h => by rw [hsi] at h; cases h
  rw [stepFacts_single_cond hsd hr hk]
  exact List.mem_cons_self ..

/-- A statement the claims decide gives that value: a statement that gives values, from claims that hold. -/
theorem decidedBy_sound {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e₁ : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {bb : Bool} (hcf : CalldataFits I) (hF : Facts.Holds e F)
    (hd : decidedBy F s v = some bb) (h : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, hsd⟩ := decidedBy_dsts hd
  unfold decidedBy at hd
  simp only [hsd] at hd
  cases hk : resultCond F s with
  | none => simp [hk] at hd
  | some k =>
    simp only [hk, beq_self_eq_true, ite_true] at hd
    have hS := stepFacts_holds hcf hF h hbv
    have hkH := hS.2 k (cond_mem_stepFacts hsd hk)
    have hdst : k.dst = v := by
      rcases resultCond_some hsd hk with ⟨op, a, b, -, rfl, -⟩ | ⟨a, -, rfl, -⟩ <;> rfl
    have hval := decideCond_sound hd hS hkH
    rw [hdst] at hval
    refine ⟨ty, hsd, ?_⟩
    rw [hsd] at hbv
    rcases vals with _ | ⟨val, _ | ⟨v2, vs⟩⟩
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)
    · have he := bindVals_single_env hbv
      rw [he, insert_get] at hval
      simp only [ite_true] at hval
      rw [Option.some.injEq] at hval
      rw [hval]
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)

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

/-! ## Map-backed comparison decisions (`decidedByM`) -/

/-- `Facts.decideCmp` reading operand intervals from `FactsM`. -/
def FactsM.decideCmp (M : FactsM) (op : CmpOp) (a b : Operand) : Option Bool :=
  match M.opIv a, M.opIv b with
  | some ia, some ib => Iv.decideCmp op ia ib
  | _, _ => none

/-- `Facts.decideIsZero` reading operand intervals from `FactsM`. -/
def FactsM.decideIsZero (M : FactsM) (a : Operand) : Option Bool :=
  match M.opIv a with
  | some i => if i.hi = 0 then some true else if 0 < i.lo then some false else none
  | none => none

/-- `decideCond` reading operand intervals from `FactsM`. -/
def decideCondM (M : FactsM) : Cond → Option Bool
  | .cmp _ op a b => M.decideCmp op a b
  | .isZero _ a => M.decideIsZero a

/-- Map-backed `decidedBy` (`decidedByM_eq`). -/
def decidedByM (M : FactsM) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, resultCondM M s with
  | [(v', _)], some k => if v' == v then decideCondM (stepFactsM none M s) k else none
  | _, _ => none

theorem decideCondM_eq {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (k : Cond) :
    decideCondM M k = decideCond F k := by
  cases k with
  | cmp _ op a b => simp only [decideCondM, decideCond, FactsM.decideCmp, Facts.decideCmp, h.opIv_eq]
  | isZero _ a => simp only [decideCondM, decideCond, FactsM.decideIsZero, Facts.decideIsZero, h.opIv_eq]

theorem decidedByM_eq {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (s : HStmt) (v : Nat) :
    decidedByM M s v = decidedBy F s v := by
  have hnone : M.Equiv none F := ⟨h.1, fun _ hc => by cases hc⟩
  unfold decidedByM decidedBy
  rw [resultCondM_eq h]
  cases s.dsts with
  | nil => rfl
  | cons d ds =>
    cases ds with
    | cons _ _ => rfl
    | nil =>
      cases resultCond F s with
      | none => rfl
      | some k =>
        dsimp only
        rw [decideCondM_eq (stepFactsM_equiv hnone s) k]

end Fe.Sonatina.Cfg.RangeH
