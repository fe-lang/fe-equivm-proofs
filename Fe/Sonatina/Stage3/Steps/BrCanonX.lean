import Fe.Sonatina.Stage3.Steps.TermEq
import Fe.Sonatina.Stage3.Steps.PureSpec
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# `branch_canonicalize` in general: BC1 (`s4/passes/DESIGN-EXT-CONTROL.md` §4.5, tip C6)

Sonatina's `BranchCanonicalize` (`optim/branch_canonicalize.rs`) rewrites the condition of a `br`: it strips `is_zero` and `not` of an
`i1`, reads comparisons with `0` or with an `i1` literal as the value they test, inverts the comparisons it finds costly, and swaps the
targets when the new condition is the negation of the old.  `BrCanon` checks three adjacent shapes of it; this check takes the
condition's meaning off the definitions, whatever their shape.

**The normal form.**  `normCond defs tys n c = (neg, atom)` says that `c ≠ 0` is `neg ⊕ atom` (`normCond_spec`), read off the
single-result statements of the function (`condDefs`): `is_zero a` and `not a` (`a` declared `i1`) negate `a`; `eq x 1.i1`, `ne x 1.i1`
(`x` declared `i1`) are `x` or its negation; a comparison of `x` with `0` that says `x ≠ 0` (`ne`, `gt x 0`, `lt 0 x`) is `x`, one that
says `x = 0` (`eq`, `le x 0`, `ge 0 x`) its negation (`stepOf`); another comparison is the atom, `le`, `ge`, `sle`, `sge`, `ne` as the
negation of `gt`, `lt`, `sgt`, `slt`, `eq` (`atomOf`); anything else is the atom `nz c`.  The meaning holds at a point where the
definitions in scope hold their values (`DefPoint` of `Gvn.pureSpec`, at the run's state) and the values fit their declared types
(`EnvFits`, for the `i1` cases): `condVal` of `c` is the atom's value, negated by `neg`.

**The check** (`checkFunc S f f'`), three hops through functions it infers:
* `f₁`: `f` with the output's new statements (comparisons, `is_zero`, `not`; results `f` does not name), where the output has them
  (`AddFresh`, `Rel.eqSub`);
* `f₂`: `f₁` with the output's terminators; a changed one is a `br c' T' F'` where `f₁`'s is `br c T F`, `c'` in scope at the end of the
  block (`useOk`), the two normal forms of one atom, the targets the same and the negations equal, or swapped and the negations
  different (`TermEq`, at `Rel.eqSubV`: the client carries `DefPoint` of `pureSpec` and `EnvFits`);
* `f'`: `f₂` without the statements it no longer needs (`AdceH`).
-/

namespace Fe.Sonatina.Stage3.Place.BrCanonX

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureVal pureOne pureSpec_not_call)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.SccpAlias (tysOf declsNodup_of_hPre fitAt_tysOf)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem root_anc stmtAt_of_hblock term_ops_domAt uniqueDefs_of)

/-! ## The normal form of a condition -/

/-- What a condition's `≠ 0` is: a word that is not zero, or a comparison. -/
inductive Atom where
  | nz (x : Operand)
  | cmp (op : CmpOp) (a b : Operand)
  deriving DecidableEq, Repr

/-- The comparisons whose negation is another: `le` is `¬gt`, `ge` is `¬lt`, … -/
def invCmp : CmpOp → Option CmpOp
  | .le => some .gt
  | .ge => some .lt
  | .sle => some .sgt
  | .sge => some .slt
  | .ne => some .eq
  | _ => none

/-- A comparison of `x` with `0` that is `x ≠ 0` (`false`) or its negation (`true`). -/
def zeroCmp (op : CmpOp) (a b : Operand) : Option (Bool × Operand) :=
  match op, a, b with
  | .ne, x, .imm _ 0 | .ne, .imm _ 0, x | .gt, x, .imm _ 0 | .lt, .imm _ 0, x => some (false, x)
  | .eq, x, .imm _ 0 | .eq, .imm _ 0, x | .le, x, .imm _ 0 | .ge, .imm _ 0, x => some (true, x)
  | _, _, _ => none

/-- `eq x 1.i1` (`false`) and `ne x 1.i1` (`true`), in either order, of `x` declared `i1`. -/
def litCmp (tys : Nat → Option Ty) (op : CmpOp) (a b : Operand) : Option (Bool × Operand) :=
  match op, a, b with
  | .eq, .var x, .imm 1 1 | .eq, .imm 1 1, .var x => if tys x = some (.int 1) then some (false, .var x) else none
  | .ne, .var x, .imm 1 1 | .ne, .imm 1 1, .var x => if tys x = some (.int 1) then some (true, .var x) else none
  | _, _, _ => none

/-- An instruction whose value is `≠ 0` exactly when an operand's is (`false`) or is not (`true`). -/
def stepOf (tys : Nat → Option Ty) : HInst → Option (Bool × Operand)
  | .base (.isZero a) => some (true, a)
  | .base (.not (.var a)) => if tys a = some (.int 1) then some (true, .var a) else none
  | .base (.cmp op a b) => (zeroCmp op a b).or (litCmp tys op a b)
  | _ => none

/-- A comparison as an atom, its negation for `le`, `ge`, `sle`, `sge`, `ne`. -/
def atomOf : HInst → Option (Bool × Atom)
  | .base (.cmp op a b) =>
    some (match invCmp op with
      | some op' => (true, .cmp op' a b)
      | none => (false, .cmp op a b))
  | _ => none

/-- The instructions `normCond` reads, and the ones the check adds: comparisons, `is_zero`, `not`. -/
def condInst : HInst → Bool
  | .base (.cmp ..) | .base (.isZero _) | .base (.not _) => true
  | _ => false

/-- The single-result statements of `f` of `condInst`, by result. -/
def condList (f : HFunc) : List (Nat × HStmt) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.dsts with
    | [(v, _)] => if condInst s.inst then some (v, s) else none
    | _ => none

def condDefs (f : HFunc) : Steps.NatMap HStmt := Steps.NatMap.ofList (condList f)

/-- `c ≠ 0` as `(neg, atom)`: `neg ⊕ atom` (`normCond_spec`). -/
def normCond (defs : Steps.NatMap HStmt) (tys : Nat → Option Ty) : Nat → Operand → Bool × Atom
  | 0, c => (false, .nz c)
  | n + 1, c =>
    match c with
    | .var v =>
      match defs.find? v with
      | some s =>
        match stepOf tys s.inst with
        | some (ng, x) =>
          let r := normCond defs tys n x
          (ng != r.1, r.2)
        | none => (atomOf s.inst).getD (false, .nz c)
      | none => (false, .nz c)
    | .imm .. => (false, .nz c)

/-! ## What the normal form means -/

/-- Whether the condition `o` is `≠ 0` at the environment and the state (`none` if it has no scalar value). -/
def condVal (e : HEnv) (st : H.State) (o : Operand) : Option Bool :=
  (H.evalOp e o).bind fun x => if x.isScalar then some (st.word x != 0) else none

/-- The value of an atom. -/
def atomVal (e : HEnv) (st : H.State) : Atom → Option Bool
  | .nz x => condVal e st x
  | .cmp op a b =>
    (H.evalOp e a).bind fun x => (H.evalOp e b).bind fun y =>
      if x.isScalar && y.isScalar && x.bits == y.bits then some (op.eval x.bits (st.word x) (st.word y)) else none

section meaning

variable {c : H.Ctx}

theorem pureVal_isZero {e : HEnv} {st : H.State} {a : Operand} {w : H.Val}
    (h : pureVal c e st (.base (.isZero a)) = some w) :
    ∃ x, H.evalOp e a = some x ∧ x.isScalar = true ∧ w = .int 1 (if st.word x == 0 then 1 else 0) := by
  unfold pureVal at h
  simp only [H.stepInst] at h
  split at h <;> rename_i hx <;> split at hx
  · next x hev =>
    split at hx
    · next hs =>
      cases hx
      cases h
      exact ⟨x, hev, hs, rfl⟩
    · cases hx
  · cases hx
  all_goals simp_all

theorem pureVal_not {e : HEnv} {st : H.State} {a : Operand} {w : H.Val}
    (h : pureVal c e st (.base (.not a)) = some w) :
    ∃ x, H.evalOp e a = some x ∧ x.isScalar = true ∧ w = .int x.bits (2 ^ x.bits - 1 - st.word x) := by
  unfold pureVal at h
  simp only [H.stepInst] at h
  split at h <;> rename_i hx <;> split at hx
  · next x hev =>
    split at hx
    · next hs =>
      cases hx
      cases h
      exact ⟨x, hev, hs, rfl⟩
    · cases hx
  · cases hx
  all_goals simp_all

theorem pureVal_cmp {e : HEnv} {st : H.State} {op : CmpOp} {a b : Operand} {w : H.Val}
    (h : pureVal c e st (.base (.cmp op a b)) = some w) :
    ∃ x y, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧ x.bits = y.bits ∧
      w = .int 1 (if op.eval x.bits (st.word x) (st.word y) then 1 else 0) := by
  unfold pureVal at h
  simp only [H.stepInst] at h
  split at h <;> rename_i hx
  · split at hx
    · next x hev =>
      split at hx
      · next hs =>
        split at hx
        · next y hev' =>
          split at hx
          · next hs' =>
            split at hx
            · next hb =>
              cases hx
              cases h
              exact ⟨x, y, hev, hs, hev', hs', by simpa using hb, rfl⟩
            · cases hx
          · cases hx
        · cases hx
      · cases hx
    · cases hx
  all_goals simp_all

theorem word_int {st : H.State} {n k : Nat} : st.word (.int n k) = k := rfl

/-- `condVal` of a scalar. -/
theorem condVal_of {e : HEnv} {st : H.State} {o : Operand} {x : H.Val} (h : H.evalOp e o = some x) (hs : x.isScalar = true) :
    condVal e st o = some (st.word x != 0) := by
  simp [condVal, h, hs]

/-- A comparison with an immediate `0` on one side, read at the value `xv` of the other. -/
theorem zero_case {e : HEnv} {st : H.State} {x : Operand} {xv : H.Val} (hx : H.evalOp e x = some xv) (hs : xv.isScalar = true)
    (ng : Bool) (b : Bool) (hb : b = (ng ^^ (st.word xv != 0))) :
    ∃ bx, condVal e st x = some bx ∧ (st.word (.int 1 (if b then 1 else 0)) != 0) = (ng ^^ bx) :=
  ⟨_, condVal_of hx hs, by subst hb; cases ng <;> cases (st.word xv != 0) <;> rfl⟩

/-- What `stepOf` reads: the instruction's value is `≠ 0` as `neg ⊕` the operand's. -/
theorem stepOf_val {structs : List (String × List Ty)} {tys : Nat → Option Ty} {e : HEnv} (hfit : FoldRules.FitAt tys structs e)
    {st : H.State} {i : HInst} {ng : Bool} {x : Operand} {w : H.Val} (h : stepOf tys i = some (ng, x))
    (hv : pureVal c e st i = some w) :
    x ∈ i.ops ∧ ∃ bx, condVal e st x = some bx ∧ (st.word w != 0) = (ng ^^ bx) := by
  unfold stepOf at h
  split at h
  · next a =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨xv, hev, hs, rfl⟩ := pureVal_isZero hv
    refine ⟨by simp [HInst.ops, Inst.args], st.word xv != 0, condVal_of hev hs, ?_⟩
    rw [word_int]
    by_cases h0 : st.word xv = 0 <;> simp [h0]
  · next a =>
    split at h
    · next hty =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨xv, hev, hs, rfl⟩ := pureVal_not hv
      obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit a _ xv hty hev) (by decide)
      refine ⟨by simp [HInst.ops, Inst.args], st.word (.int 1 k) != 0, condVal_of hev hs, ?_⟩
      simp only [word_int, H.Val.bits]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · cases h
  · next op a b =>
    obtain ⟨xv, yv, hxa, hxs, hyb, hys, hbits, rfl⟩ := pureVal_cmp hv
    have hops : a ∈ HInst.ops (.base (.cmp op a b)) ∧ b ∈ HInst.ops (.base (.cmp op a b)) := by
      simp [HInst.ops, Inst.args]
    cases hz : zeroCmp op a b with
    | some p =>
      simp only [hz, Option.some_or, Option.some.injEq] at h
      subst h
      unfold zeroCmp at hz
      split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
      · have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        exact ⟨hops.1, zero_case hxa hxs false _ (by cases st.word xv <;> simp [CmpOp.eval, word_int])⟩
      · have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        exact ⟨hops.2, zero_case hyb hys false _ (by cases st.word yv <;> simp [CmpOp.eval, word_int])⟩
      · have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        exact ⟨hops.1, zero_case hxa hxs false _ (by cases st.word xv <;> simp [CmpOp.eval, word_int])⟩
      · have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        exact ⟨hops.2, zero_case hyb hys false _ (by cases st.word yv <;> simp [CmpOp.eval, word_int])⟩
      · have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        exact ⟨hops.1, zero_case hxa hxs true _ (by cases st.word xv <;> simp [CmpOp.eval, word_int])⟩
      · have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        exact ⟨hops.2, zero_case hyb hys true _ (by cases st.word yv <;> simp [CmpOp.eval, word_int])⟩
      · have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        exact ⟨hops.1, zero_case hxa hxs true _ (by cases st.word xv <;> simp [CmpOp.eval, word_int])⟩
      · have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        exact ⟨hops.2, zero_case hyb hys true _ (by cases st.word yv <;> simp [CmpOp.eval, word_int])⟩
    | none =>
      simp only [hz, Option.none_or] at h
      unfold litCmp at h
      split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · next x hty =>
        have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit x _ xv hty hxa) (by decide)
        refine ⟨hops.1, zero_case hxa hxs false _ ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
      · next x hty =>
        have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit x _ yv hty hyb) (by decide)
        refine ⟨hops.2, zero_case hyb hys false _ ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
      · next x hty =>
        have hy := hyb
        simp only [H.evalOp, Option.some.injEq] at hy
        subst hy
        obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit x _ xv hty hxa) (by decide)
        refine ⟨hops.1, zero_case hxa hxs true _ ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
      · next x hty =>
        have hx := hxa
        simp only [H.evalOp, Option.some.injEq] at hx
        subst hx
        obtain ⟨k, rfl, hk⟩ := FoldRules.fit_int (hfit x _ yv hty hyb) (by decide)
        refine ⟨hops.2, zero_case hyb hys true _ ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  · cases h

/-- The negation `invCmp` names is the negation. -/
theorem invCmp_eval {op op' : CmpOp} (h : invCmp op = some op') (bits x y : Nat) :
    op.eval bits x y = !(op'.eval bits x y) := by
  cases op <;> simp only [invCmp, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> simp only [CmpOp.eval]
  all_goals first
    | rfl
    | (rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega)

/-- What `atomOf` reads: the comparison's value is `≠ 0` as `neg ⊕` the atom's. -/
theorem atomOf_val {e : HEnv} {st : H.State} {i : HInst} {ng : Bool} {a : Atom} {w : H.Val} (h : atomOf i = some (ng, a))
    (hv : pureVal c e st i = some w) : ∃ z, atomVal e st a = some z ∧ (st.word w != 0) = (ng ^^ z) := by
  unfold atomOf at h
  split at h
  · next op a₁ b₁ =>
    obtain ⟨xv, yv, hxa, hxs, hyb, hys, hbits, rfl⟩ := pureVal_cmp hv
    have hat : ∀ op', atomVal e st (.cmp op' a₁ b₁) = some (op'.eval xv.bits (st.word xv) (st.word yv)) := by
      intro op'
      simp [atomVal, hxa, hyb, hxs, hys, hbits]
    simp only [Option.some.injEq] at h
    cases hinv : invCmp op with
    | none =>
      rw [hinv] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨_, hat op, ?_⟩
      rw [word_int]
      cases op.eval xv.bits (st.word xv) (st.word yv) <;> rfl
    | some op' =>
      rw [hinv] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨_, hat op', ?_⟩
      rw [word_int, invCmp_eval hinv]
      cases op'.eval xv.bits (st.word xv) (st.word yv) <;> rfl
  · cases h

/-- A `condInst` statement's value is an integer. -/
theorem condInst_int {e : HEnv} {st : H.State} {i : HInst} {w : H.Val} (hc : condInst i = true)
    (hv : pureVal c e st i = some w) : ∃ n m, w = .int n m := by
  unfold condInst at hc
  split at hc
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pureVal_cmp hv; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := pureVal_isZero hv; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := pureVal_not hv; exact ⟨_, _, rfl⟩
  · cases hc

theorem condInst_pureOne {i : HInst} (h : condInst i = true) : pureOne i = true := by
  unfold condInst at h
  split at h <;> first | rfl | cases h

theorem condDefs_spec {f : HFunc} (hP : hPre f = true) {v : Nat} {s : HStmt} (h : (condDefs f).find? v = some s) :
    ∃ (ba ka : Nat) (blk : HBlock), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ (∃ t, s.dsts = [(v, t)]) ∧
      condInst s.inst = true := by
  rw [condDefs, Steps.NatMap.find?_ofList] at h
  obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp (Steps.mem_of_lookup h)
  obtain ⟨s', hs', hfm⟩ := List.mem_filterMap.mp hm
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs'
  split at hfm
  · next v' t hd =>
    split at hfm
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hfm
      obtain ⟨rfl, rfl⟩ := hfm
      exact ⟨b.id, ka, b, hblock?_of_mem hP hb, hka, ⟨t, hd⟩, hc⟩
    · cases hfm
  · cases hfm

/-- **What the normal form means.**  At a point where the definitions in scope hold their values (`DefPoint` of `pureSpec`) and the
    values fit their declared types (`EnvFits`), the condition `o` (in scope there) is `≠ 0` as its atom is, negated by the flag. -/
theorem normCond_spec {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {k : Nat} {e : HEnv} {st : H.State}
    (hd : DefPoint (pureSpec c) f b k e st) (hfit : EnvFits c.structs f e) :
    ∀ (n : Nat) (o : Operand), (∀ x, o = .var x → DomAt f.skel f.dom b k x) →
      condVal e st o =
        (atomVal e st (normCond (condDefs f) (tysOf f) n o).2).map ((normCond (condDefs f) (tysOf f) n o).1 ^^ ·)
  | 0, o, _ => by
    simp only [normCond, atomVal, Bool.false_xor]
    cases condVal e st o <;> rfl
  | n + 1, .imm w m, _ => by
    simp only [normCond, atomVal, Bool.false_xor]
    cases condVal e st (.imm w m) <;> rfl
  | n + 1, .var v, hdom => by
    cases hdf : (condDefs f).find? v with
    | none =>
      simp only [normCond, hdf, atomVal, Bool.false_xor]
      cases condVal e st (.var v) <;> rfl
    | some s =>
      obtain ⟨ba, ka, bk, hbk, hsk, ⟨t, hdst⟩, hci⟩ := condDefs_spec hP hdf
      have hsupp : (pureSpec c).supp s = true := by
        simp [Gvn.pureSpec, Gvn.pureSupp, hdst, condInst_pureOne hci]
      obtain ⟨hopd, w, hw, hpv⟩ := hd ba ka bk s hbk hsk hsupp v (by simp [hdst]) (hdom v rfl)
      have hpv' : pureVal c e st s.inst = some w := hpv
      have hcv : condVal e st (.var v) = some (st.word w != 0) := by
        obtain ⟨n', m', rfl⟩ := condInst_int hci hpv'
        exact condVal_of hw rfl
      cases hso : stepOf (tysOf f) s.inst with
      | some p =>
        obtain ⟨ng, x⟩ := p
        obtain ⟨hxo, bx, hbx, heq⟩ := stepOf_val (fitAt_tysOf hfit) hso hpv'
        have hxdom : ∀ y, x = .var y → DomAt f.skel f.dom b k y := fun y hy => by
          obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
          exact AliasGen.domAt_after (uniqueDefs_of hP) hroot hre (stmtAt_of_hblock hbk hsk (by simp [hdst])) (hdom v rfl)
            (.inr (hopd x hxo y hy))
        have ih := normCond_spec hP hb hr hd hfit n x hxdom
        simp only [normCond, hdf, hso]
        rw [hcv]
        rw [hbx] at ih
        cases ha : atomVal e st (normCond (condDefs f) (tysOf f) n x).2 with
        | none => rw [ha] at ih; cases ih
        | some z =>
          rw [ha] at ih
          simp only [Option.map_some, Option.some.injEq] at ih ⊢
          rw [heq, ih]
          cases ng <;> cases (normCond (condDefs f) (tysOf f) n x).1 <;> cases z <;> rfl
      | none =>
        cases hao : atomOf s.inst with
        | some p =>
          obtain ⟨ng, a⟩ := p
          obtain ⟨z, hz, heq⟩ := atomOf_val hao hpv'
          simp only [normCond, hdf, hso, hao, Option.getD_some, hz, hcv, Option.map_some, heq]
        | none =>
          simp only [normCond, hdf, hso, hao, Option.getD_none, atomVal, Bool.false_xor]
          cases condVal e st (.var v) <;> rfl

end meaning

/-! ## The terminators -/

/-- What `termEqOk` reads of `f₁`: the definitions, the declared types, the fuel and the scope. -/
structure TCtx where
  defs : Steps.NatMap HStmt
  tys : Nat → Option Ty
  fuel : Nat
  D : Steps.NatMap Steps.Def
  dom : Steps.DomTree

/-- Build `TCtx` from `f` reusing precomputed `D` and `dom`, with a `NatMap`-backed type lookup. -/
def ctxOfWith (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) : TCtx :=
  let tm := Steps.NatMap.ofList (Cfg.declsOf f)
  ⟨condDefs f, fun x => tm.find? x, f.blocks.foldl (fun n b => n + b.body.length) 1, D, dom⟩

def ctxOf (f : HFunc) : TCtx := ctxOfWith f (Steps.defsOf f.skel) f.dom

theorem ctxOf_tys (f : HFunc) : (ctxOf f).tys = tysOf f := by
  funext x
  simp [ctxOf, ctxOfWith, tysOf, Steps.NatMap.find?_ofList]

theorem ctxOf_defs (f : HFunc) : (ctxOf f).defs = condDefs f := rfl

/-- The terminator `t'` replaces the block `b`'s: it is `b`'s, or a `br c' T' F'` where `b` ends in `br c T F`, `c'` is in scope at the
    end of `b`, the two conditions have one atom, the targets are the same and the negations equal, or swapped and different. -/
def termEqOk (X : TCtx) (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br c nz z), .base (.br c' nz' z') =>
      Steps.useOkE X.D X.dom b.id b.body.length c' &&
        let r₁ := normCond X.defs X.tys X.fuel c
        let r₂ := normCond X.defs X.tys X.fuel c'
        decide (r₁.2 = r₂.2) && ((nz' == nz && z' == z && r₁.1 == r₂.1) || (nz' == z && z' == nz && r₁.1 != r₂.1))
    | _, _ => false

theorem br_hTRes {I : ExecutionEnv} {e : HEnv} {st : H.State} {c : Operand} {nz z : Nat} {r : TRes H.Val H.State H.Outcome}
    (h : hTRes st (H.stepTerm I e st (.base (.br c nz z))) = some r) :
    ∃ x, H.evalOp e c = some x ∧ x.isScalar = true ∧ r = .goto (if st.word x != 0 then nz else z) st := by
  simp only [H.stepTerm] at h
  split at h
  · next x hx =>
    split at h
    · next hs =>
      simp only [hTRes, Option.some.injEq] at h
      exact ⟨x, hx, hs, h.symm⟩
    · simp [hTRes] at h
  · simp [hTRes] at h

theorem br_of {I : ExecutionEnv} {e : HEnv} {st : H.State} {c : Operand} {nz z : Nat} {x : H.Val} (hx : H.evalOp e c = some x)
    (hs : x.isScalar = true) :
    hTRes st (H.stepTerm I e st (.base (.br c nz z))) = some (.goto (if st.word x != 0 then nz else z) st) := by
  simp [H.stepTerm, hx, hs, hTRes]

theorem condVal_some {e : HEnv} {st : H.State} {o : Operand} {bv : Bool} (h : condVal e st o = some bv) :
    ∃ x, H.evalOp e o = some x ∧ x.isScalar = true ∧ (st.word x != 0) = bv := by
  unfold condVal at h
  obtain ⟨x, hx, h'⟩ := Option.bind_eq_some_iff.mp h
  split at h'
  · next hs => exact ⟨x, hx, hs, Option.some.inj h'⟩
  · cases h'

section client

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc}

/-- The definitions of the `pureOne` statements at the run's state and the declared types, along a run of `f` with no aliases: the
    client of `TermEq` at `SimInv.eqSubV` (as `GvnPrune.client`). -/
def client (hP : hPre f = true) : AliasGen.ClientV f [] c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := DefPoint (pureSpec c) f b k e st ∧ EnvFits c.structs f e
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  hidStep _ _ _ _ _ _ _ _ := fun _ _ hl => by simp at hl
  hidCall _ _ _ _ _ _ _ _ := fun _ _ hl => by simp at hl
  Pb e st prev _ := DefBlk (pureSpec c) f e st prev ∧ EnvFits c.structs f e
  zero hb hi _ _ hpb he :=
    ⟨DefFacts.defPoint_zero hP hb hi hpb.1 he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2 (by rw [← enter_eq c I]; exact he)⟩
  edge hb _ _ _ hd _ := ⟨DefFacts.defPoint_edge hb hd.1, hd.2⟩
  init _ hbv _ := ⟨(fun _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv⟩

/-- The terminators `termEqOk` accepts go where `f`'s go, at the end of a reachable block of a run (the client's facts there). -/
theorem termOk_sound (hP : hPre f = true) : TermEq.TermOk (client (c := c) (I := I) hP) (fun b t' => termEqOk (ctxOf f) b t' = true) := by
  intro b blk e st t' r hb hr _ hK hok ht'
  obtain ⟨hd, hfit⟩ := hK
  simp only [termEqOk, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with rfl | hok
  · exact ht'
  split at hok
  · next _ _ _ cnd nz z c' nz' z' hbt =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
    obtain ⟨hu, hat, htg⟩ := hok
    obtain ⟨x', hx', hs', hr'⟩ := br_hTRes ht'
    rw [hr']
    have hid : blk.id = b := by simpa using List.find?_some hb
    have hu' : Steps.useOkE (Steps.defsOf f.skel) f.dom b blk.body.length c' = true := by rw [← hid]; exact hu
    have hc'dom : ∀ y, c' = .var y → DomAt f.skel f.dom b blk.body.length y := fun y hy => by
      subst hy
      exact Steps.useOkE_sound (hPre_ids hP) (hPre_valid hP) hu'
    have hcdom := term_ops_domAt hP hb hr cnd (by rw [hbt]; simp [HTerm.ops, Term.args])
    have h₂ := normCond_spec hP hb hr hd hfit (ctxOf f).fuel c' hc'dom
    have h₁ := normCond_spec hP hb hr hd hfit (ctxOf f).fuel cnd hcdom
    simp only [ctxOf_defs, ctxOf_tys] at hat htg
    generalize normCond (condDefs f) (tysOf f) (ctxOf f).fuel cnd = n₁ at h₁ hat htg
    generalize normCond (condDefs f) (tysOf f) (ctxOf f).fuel c' = n₂ at h₂ hat htg
    obtain ⟨ng₁, a₁⟩ := n₁
    obtain ⟨ng₂, a₂⟩ := n₂
    simp only at hat htg h₁ h₂
    subst hat
    rw [condVal_of hx' hs'] at h₂
    cases ha : atomVal e st a₁ with
    | none => rw [ha] at h₂; cases h₂
    | some zv =>
      rw [ha] at h₁ h₂
      simp only [Option.map_some, Option.some.injEq] at h₁ h₂
      obtain ⟨x, hx, hs, hxv⟩ := condVal_some h₁
      rw [hbt, br_of hx hs, hxv, h₂]
      rcases htg with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, hneg⟩
      · rfl
      · cases ng₁ <;> cases ng₂ <;> cases zv <;> first | rfl | exact absurd rfl hneg
  · cases hok

end client

/-! ## The check -/

/-- The block's statements with the output's new ones (results the input lacks) put where the output has them (fuel: the two
    lengths; untrusted). -/
def addNew (fids : Steps.NatMap Unit) : Nat → List HStmt → List HStmt → List HStmt
  | 0, inp, _ => inp
  | _ + 1, [], out => out.filter fun o => !o.dsts.isEmpty && o.dsts.all fun d => (fids.find? d.1).isNone
  | n + 1, s :: inp, [] => s :: addNew fids n inp []
  | n + 1, s :: inp, o :: out =>
    if s = o then s :: addNew fids n inp out
    else if !o.dsts.isEmpty && o.dsts.all (fun d => (fids.find? d.1).isNone) then o :: addNew fids n (s :: inp) out
    else s :: addNew fids n inp (o :: out)

/-- `f` with the output's new statements, and that with the output's terminators (untrusted). -/
def mids (f f' : HFunc) : HFunc × HFunc :=
  let fids : Steps.NatMap Unit := f.ids.foldl (fun m x => m.insert x ()) .empty
  let f₁ : HFunc := { f with blocks := (f.blocks.zip f'.blocks).map fun (b, b') =>
    { b with body := addNew fids (b.body.length + b'.body.length + 1) b.body b'.body } }
  (f₁, { f₁ with blocks := (f₁.blocks.zip f'.blocks).map fun (b, b') => { b with term := b'.term } })

/-- `f₂` is `f₁` with terminators `termEqOk` accepts, reusing precomputed `D` and `dom`. -/
def termsOkWith (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (f₁ f₂ : HFunc) : Bool :=
  let X := ctxOfWith f₁ D dom
  decide (f₂.params = f₁.params) && f₂.blocks.length == f₁.blocks.length &&
    (f₂.blocks.zip f₁.blocks).all fun (b', b) =>
      b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termEqOk X b b'.term

/-- `f₂` is `f₁` with terminators `termEqOk` accepts. -/
def termsOk (f₁ f₂ : HFunc) : Bool := termsOkWith (Steps.defsOf f₁.skel) f₁.dom f₁ f₂

theorem termsOk_spec {f₁ f₂ : HFunc} (h : termsOk f₁ f₂ = true) :
    TermEq.Spec (fun b t' => termEqOk (ctxOf f₁) b t' = true) f₁ f₂ := by
  simp only [termsOk, termsOkWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hlen⟩, hall⟩ := h
  refine ⟨hp, List.forall₂_iff_zip.mpr ⟨hlen, fun {b' b} hm => ?_⟩⟩
  have := hall (b', b) hm
  simp only at this
  obtain ⟨⟨⟨hid, hph⟩, hbd⟩, hok⟩ := this
  exact ⟨hid, hph, hbd, hok⟩

theorem stepInst_cond_cases {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst} (h : condInst i = true)
    {r : H.IRes} (hr : H.stepInst c I e st i = r) : (∃ vs, r = .ok vs st) ∨ ∃ w, r = .stuck w := by
  unfold condInst at h
  split at h
  · simp only [H.stepInst] at hr
    repeat' split at hr
    all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩
  · simp only [H.stepInst] at hr
    repeat' split at hr
    all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩
  · simp only [H.stepInst] at hr
    repeat' split at hr
    all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩
  · cases h

/-- The statements the check adds are `Pure`: no call, and each step gives values and keeps the state (or is stuck). -/
theorem condInst_pure {c : H.Ctx} {I : ExecutionEnv} (s : HStmt) (h : condInst s.inst = true) : AddFresh.Pure c I s := by
  refine ⟨fun g as hc => by rw [hc] at h; simp [condInst] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_cond_cases h hi with ⟨vs, hv⟩ | ⟨w, hw⟩
    · cases hv; exact ⟨_, rfl⟩
    · cases hw
  | exit hi => rcases stepInst_cond_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | ub hi => rcases stepInst_cond_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | alloca hs' => rw [hs'] at h; simp [condInst] at h
  | objAlloc hs' => rw [hs'] at h; simp [condInst] at h
  | malloc hs' => rw [hs'] at h; simp [condInst] at h
  | exhausted hs' => rw [hs'] at h; simp [condInst] at h

/-- `f'` is `f` with conditions of branches rewritten to say the same, perhaps negated with the targets swapped: the new statements
    added, the terminators replaced, the statements no longer needed removed.  `hPre`, the costliest, is checked last. -/
def checkFunc (S : HSection) (f f' : HFunc) : Bool :=
  let p := mids f f'
  AddFresh.addOkWithB condInst f p.1 &&
    let Sc := DomScope.of p.1
    termsOkWith Sc.defs Sc.dom p.1 p.2 && AdceH.checkFunc S.module.structs S.module.globals p.2 f' &&
      hPreWith Sc.skel Sc.dom

theorem checkFunc_sound {S : HSection} {f f' : HFunc} (h : checkFunc S f f' = true) (I : ExecutionEnv) :
    FuncSimV S.ctx I f' f := by
  unfold checkFunc at h
  simp only [DomScope.defs_of, DomScope.dom_of, DomScope.hPreWith_of, Bool.and_eq_true] at h
  obtain ⟨hA, ⟨hT, hD⟩, hP⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hD S.ctx I rfl rfl))
    (FuncSimV.trans (TermEq.termSimV hP (client hP) (termsOk_spec hT) (termOk_sound hP))
      (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun s hs => condInst_pure s hs) hA))))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its canonicalization (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := PairStep.secCheckUpdateWith checkFunc S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool := secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  refine H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_)
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I _ => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc I

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

def whyFunc (S : HSection) (f f' : HFunc) : Option String :=
  let p := mids f f'
  if !AddFresh.addOkWithB condInst f p.1 then
    some "addfresh: the output is not the input with fresh comparisons, is_zero or not added (or the blocks differ)"
  else if !termsOk p.1 p.2 then
    let X := ctxOf p.1
    some s!"a terminator: {(((p.2.blocks.zip p.1.blocks).find? fun (b', b) => !termEqOk X b b'.term).map fun (b', b) =>
      match b.term, b'.term with
      | .base (.br cnd _ _), .base (.br c' _ _) =>
        s!"block{b.id}: {repr (normCond X.defs X.tys X.fuel cnd)} vs {repr (normCond X.defs X.tys X.fuel c')}"
      | _, _ => s!"block{b.id}: another terminator").getD "the blocks differ"}"
  else if !AdceH.checkFunc S.module.structs S.module.globals p.2 f' then
    some s!"adce: {(AdceH.whyFunc S.module.structs S.module.globals p.2 f').getD ""}"
  else if !hPre p.1 then some s!"the input with the new statements fails hPre: {((hWhy p.1).map fun (r, w) => s!"{r} ({w})").getD ""}"
  else none

def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' => if decide (f' = f) then none else (whyFunc S' f f').map fun d => s!"{f.name}: {d}"

def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.BrCanonX
