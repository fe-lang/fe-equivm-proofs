import Fe.Sonatina.Stage3.Steps.BrCanonXCheck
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

theorem ctxOf_tys (f : HFunc) : (ctxOf f).tys = tysOf f := by
  funext x
  simp [ctxOf, ctxOfWith, tysOf, Steps.NatMap.find?_ofList]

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

/-- Every block pair accepted by `termEqOk` preserves the set of successor targets, and
    any rewritten branch condition satisfies `useOkE`. -/
private theorem termEqOk_succs_and_args {D : Steps.NatMap Steps.Def} {T : Steps.DomTree} {f₁ : HFunc}
    {b : HBlock} {t' : HTerm} (h : termEqOk (ctxOfWith f₁ D T) b t' = true) :
    (∀ t, t ∈ t'.skel.succs ↔ t ∈ b.term.skel.succs) ∧
    (t' = b.term ∨ ∀ o ∈ t'.skel.args, Steps.useOkE D T b.id b.body.length o = true) := by
  unfold termEqOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact ⟨fun _ => Iff.rfl, .inl rfl⟩
  · cases hbt : b.term with
    | base tb =>
      cases tb with
      | br c nz z =>
        cases ht' : t' with
        | base tb' =>
          cases tb' with
          | br c' nz' z' =>
            rw [hbt, ht'] at h
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
            obtain ⟨hu, -, htg⟩ := h
            refine ⟨fun t => ?_, .inr fun o ho => ?_⟩
            · rcases htg with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩
              · rfl
              · simp [HTerm.skel, Term.succs, or_comm]
            · simp only [HTerm.skel, Term.args, List.mem_singleton] at ho
              subst ho
              exact hu
          | _ => rw [hbt, ht'] at h; cases h
        | _ => rw [hbt, ht'] at h; cases h
      | _ => rw [hbt] at h; cases h
    | _ => rw [hbt] at h; cases h

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => nomatch h
  | _ :: _, b :: _, .cons hr hl, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self .., hr⟩
    · obtain ⟨b', hb', hrb⟩ := forall₂_mem_left hl ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hrb⟩

private theorem predMap_fold_equiv {bs₂ bs₁ : List Block}
    (hall : List.Forall₂ (fun b' b => b'.id = b.id ∧ ∀ t, t ∈ b'.term.succs ↔ t ∈ b.term.succs) bs₂ bs₁) :
    ∀ {m₂ m₁ : Steps.NatMap (List Nat)},
      (∀ k x, x ∈ (m₂.find? k).getD [] ↔ x ∈ (m₁.find? k).getD []) →
      ∀ k x,
        x ∈ ((bs₂.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.id :: (m.find? s).getD [])) m) m₂).find? k).getD [] ↔
        x ∈ ((bs₁.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.id :: (m.find? s).getD [])) m) m₁).find? k).getD [] := by
  induction hall with
  | nil => intro m₂ m₁ hm; exact hm
  | @cons b₂ b₁ bs₂ bs₁ hhd _ ih =>
    intro m₂ m₁ hm
    apply ih
    intro k x
    have step : ∀ (ss : List Nat) (m : Steps.NatMap (List Nat)) (bid k x : Nat),
        x ∈ ((ss.foldl (fun m s => m.insert s (bid :: (m.find? s).getD [])) m).find? k).getD [] ↔
        (k ∈ ss ∧ x = bid) ∨ x ∈ (m.find? k).getD [] := by
      intro ss
      induction ss with
      | nil => intro m bid k x; simp
      | cons s ss ihs =>
        intro m bid k x
        rw [List.foldl_cons, ihs, Steps.NatMap.find?_insert]
        by_cases hks : k = s
        · subst hks
          simp only [↓reduceIte, Option.getD_some, List.mem_cons]
          tauto
        · simp only [↓reduceIte, List.mem_cons, hks, false_or]
    rw [step, step, hhd.1, hhd.2 k, hm k x]

private theorem ofListBy_isSome_of_map_eq {α β : Type} (f : α → Nat) (g : β → Nat)
    {l₁ : List α} {l₂ : List β} (h : l₁.map f = l₂.map g) (k : Nat) :
    ((Steps.NatMap.ofListBy f l₁).find? k).isSome = ((Steps.NatMap.ofListBy g l₂).find? k).isSome := by
  have h1 : ∀ {γ : Type} (key : γ → Nat) (l : List γ) (k : Nat),
      ((Steps.NatMap.ofListBy key l).find? k).isSome = (l.map key).contains k := by
    intro γ key l k
    rw [Steps.NatMap.find?_ofListBy]
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.find?_cons, List.map_cons, List.contains_cons]
      by_cases hk : key a = k
      · subst hk; simp
      · have h1 : (key a == k) = false := beq_false_of_ne hk
        have h2 : (k == key a) = false := beq_false_of_ne (Ne.symm hk)
        simp [h1, h2, ih]
  rw [h1, h1, h]

private theorem succMap_equiv {bs₂ bs₁ : List Block}
    (hall : List.Forall₂ (fun b' b => b'.id = b.id ∧ ∀ t, t ∈ b'.term.succs ↔ t ∈ b.term.succs) bs₂ bs₁) (k : Nat) :
    (((Steps.NatMap.ofList (bs₂.map fun b => (b.id, b.term.succs))).find? k).isSome =
     ((Steps.NatMap.ofList (bs₁.map fun b => (b.id, b.term.succs))).find? k).isSome) ∧
    (∀ t, t ∈ ((Steps.NatMap.ofList (bs₂.map fun b => (b.id, b.term.succs))).find? k).getD [] ↔
          t ∈ ((Steps.NatMap.ofList (bs₁.map fun b => (b.id, b.term.succs))).find? k).getD []) := by
  rw [Steps.NatMap.find?_ofList, Steps.NatMap.find?_ofList]
  induction hall with
  | nil => exact ⟨rfl, fun _ => Iff.rfl⟩
  | @cons b₂ b₁ bs₂ bs₁ hhd _ ih =>
    simp only [List.map_cons, List.lookup_cons, hhd.1]
    cases (k == b₁.id) with
    | true => exact ⟨rfl, hhd.2⟩
    | false => exact ih

/-- `termsOkWith` preserves `hPreWith` for any validated dominator tree `T`: swapping or rewriting
    branch conditions keeps block ids, definitions, predecessor sets, successor sets, and terminator SSA. -/
theorem termsOkWith_preserves_hPreWith {T : Steps.DomTree} {f₁ f₂ : HFunc}
    (hP : hPreWith f₁.skel T = true)
    (hT : termsOkWith (Steps.defsOf f₁.skel) T f₁ f₂ = true) :
    hPreWith f₂.skel T = true := by
  simp only [termsOkWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hT
  obtain ⟨⟨hp, hlen⟩, hall⟩ := hT
  have hrel : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
      termEqOk (ctxOfWith f₁ (Steps.defsOf f₁.skel) T) b b'.term = true) f₂.blocks f₁.blocks := by
    rw [List.forall₂_iff_zip]
    refine ⟨hlen, fun {b' b} hm => ?_⟩
    have := hall (b', b) hm
    simp only at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hskrel : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
      (∀ t, t ∈ b'.term.succs ↔ t ∈ b.term.succs) ∧
      (b'.term = b.term ∨ ∀ o ∈ b'.term.args, Steps.useOkE (Steps.defsOf f₁.skel) T b.id b.body.length o = true))
      f₂.skel.blocks f₁.skel.blocks := by
    simp only [skel_blocks]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hrel.imp fun b' b hr => ?_
    obtain ⟨hid, hph, hbd, hok⟩ := hr
    obtain ⟨hsucc, hargs⟩ := termEqOk_succs_and_args hok
    exact ⟨hid, hph, by simp [HBlock.skel, hbd], hsucc,
      hargs.imp (fun heq => by simp [HBlock.skel, heq]) (fun h => by simpa [HBlock.skel] using h)⟩
  have hsksucc : List.Forall₂ (fun b' b => b'.id = b.id ∧ ∀ t, t ∈ b'.term.succs ↔ t ∈ b.term.succs)
      f₂.skel.blocks f₁.skel.blocks :=
    hskrel.imp fun _ _ hr => ⟨hr.1, hr.2.2.2.1⟩
  have hids : f₂.skel.blocks.map (·.id) = f₁.skel.blocks.map (·.id) := by
    have go : ∀ {l₂ l₁ : List Block}, List.Forall₂ (fun b' b => b'.id = b.id ∧ ∀ t, t ∈ b'.term.succs ↔ t ∈ b.term.succs) l₂ l₁ →
        l₂.map (·.id) = l₁.map (·.id) := by
      intro l₂ l₁ h; induction h with
      | nil => rfl
      | cons hhd _ ih => simp [hhd.1, ih]
    exact go hsksucc
  have hlen_sk : f₂.skel.blocks.length = f₁.skel.blocks.length := by
    simpa [skel_blocks] using hlen
  have hcfg₁ := hPreWith_cfgOk hP
  have hval₁ := hPreWith_valid hP
  have hssa₁ := hPreWith_ssa hP
  have hhead : match f₂.skel.blocks.head?, f₁.skel.blocks.head? with
      | none, none => True
      | some e₂, some e₁ => e₂.id = e₁.id ∧ e₂.phis = e₁.phis
      | _, _ => False := by
    cases hb₂ : f₂.skel.blocks with
    | nil =>
      rw [hb₂] at hskrel
      cases hb₁ : f₁.skel.blocks with
      | nil => trivial
      | cons _ _ => rw [hb₁] at hskrel; cases hskrel
    | cons e₂ bs₂ =>
      rw [hb₂] at hskrel
      cases hb₁ : f₁.skel.blocks with
      | nil => rw [hb₁] at hskrel; cases hskrel
      | cons e₁ bs₁ =>
        rw [hb₁] at hskrel
        cases hskrel with
        | cons he _ => exact ⟨he.1, he.2.1⟩
  have hcfg₂ : f₂.skel.cfgOk = true := by
    unfold Func.cfgOk at hcfg₁ ⊢
    cases hh₂ : f₂.skel.blocks.head? with
    | none =>
      cases hh₁ : f₁.skel.blocks.head? with
      | none => rw [hh₁] at hcfg₁; cases hcfg₁
      | some _ => rw [hh₂, hh₁] at hhead; exact hhead.elim
    | some e₂ =>
      cases hh₁ : f₁.skel.blocks.head? with
      | none => rw [hh₂, hh₁] at hhead; exact hhead.elim
      | some e₁ =>
        rw [hh₂, hh₁] at hhead
        rw [hh₁] at hcfg₁
        simp only [Bool.and_eq_true, List.all_eq_true] at hcfg₁ ⊢
        obtain ⟨⟨hephi, hdist⟩, hblks⟩ := hcfg₁
        have hB : ∀ t, ((Steps.NatMap.ofListBy (·.id) f₂.skel.blocks).find? t).isSome =
            ((Steps.NatMap.ofListBy (·.id) f₁.skel.blocks).find? t).isSome :=
          ofListBy_isSome_of_map_eq (fun b : Block => b.id) (fun b : Block => b.id) hids
        have hPeq : ∀ k x,
            x ∈ ((Steps.predMap f₂.skel).find? k).getD [] ↔ x ∈ ((Steps.predMap f₁.skel).find? k).getD [] := by
          unfold Steps.predMap
          exact predMap_fold_equiv hsksucc (fun _ _ => Iff.rfl)
        refine ⟨⟨by rw [hhead.2]; exact hephi, by rw [hids]; exact hdist⟩, ?_⟩
        intro b₂ hb₂
        obtain ⟨b₁, hb₁, hr⟩ := forall₂_mem_left hskrel hb₂
        have h1 := hblks b₁ hb₁
        refine ⟨fun t ht => ?_, fun phi hphi => ?_⟩
        · have := h1.1 t ((hr.2.2.2.1 t).mp ht)
          exact ⟨by rw [hhead.1]; exact this.1, by rw [hB t]; exact this.2⟩
        · have hph1 := h1.2 phi (hr.2.1 ▸ hphi)
          rw [hr.1]
          simp only [List.contains_iff_mem] at hph1 ⊢
          refine ⟨⟨hph1.1.1, fun x hx => (hPeq b₁.id x).mpr (hph1.1.2 x hx)⟩,
            fun x hx => hph1.2 x ((hPeq b₁.id x).mp hx)⟩
  have hval₂ : T.valid f₂.skel = true := by
    unfold Steps.DomTree.valid at hval₁ ⊢
    cases hh₂ : f₂.skel.blocks.head? with
    | none =>
      cases hh₁ : f₁.skel.blocks.head? with
      | none => rw [hh₁] at hval₁; cases hval₁
      | some _ => rw [hh₂, hh₁] at hhead; exact hhead.elim
    | some e₂ =>
      cases hh₁ : f₁.skel.blocks.head? with
      | none => rw [hh₂, hh₁] at hhead; exact hhead.elim
      | some e₁ =>
        rw [hh₂, hh₁] at hhead
        rw [hh₁] at hval₁
        simp only [hhead.1, hlen_sk, Bool.and_eq_true] at hval₁ ⊢
        obtain ⟨hcore, hpost⟩ := hval₁
        refine ⟨hcore, ?_⟩
        cases hpe : T.post.find? e₁.id with
        | none => rw [hpe] at hpost; cases hpost
        | some pe =>
          rw [hpe] at hpost
          simp only [List.all_eq_true] at hpost ⊢
          intro b₂ hb₂
          obtain ⟨b₁, hb₁, hr⟩ := forall₂_mem_left hskrel hb₂
          have h1 := hpost b₁ hb₁
          rw [hr.1]
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true] at h1 ⊢
          rcases h1 with hnr | ⟨hdom, hsucc⟩
          · exact .inl hnr
          · refine .inr ⟨?_, fun t ht => ?_⟩
            · rcases hdom with heq | hdom
              · exact .inl heq
              · right
                cases hid : T.idom.find? b₁.id <;> cases hpk : T.post.find? b₁.id <;>
                  rw [hid, hpk] at hdom
                all_goals try exact hdom
                simp only [Bool.and_eq_true] at hdom ⊢
                exact ⟨⟨hdom.1.1, by unfold Steps.succMap at hdom ⊢; rw [(succMap_equiv hsksucc _).1]; exact hdom.1.2⟩, hdom.2⟩
            · exact hsucc t (by unfold Steps.succsOf Steps.succMap at ht ⊢; exact ((succMap_equiv hsksucc b₁.id).2 t).mp ht)
  have hdefs : Steps.defList f₂.skel = Steps.defList f₁.skel := by
    unfold Steps.defList
    have hpar : f₂.skel.params = f₁.skel.params := by simp [HFunc.skel, hp]
    rw [hpar]
    congr 1
    have go : ∀ {l₂ l₁ : List Block},
        List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body) l₂ l₁ →
        l₂.flatMap (fun b => b.phis.map (fun phi => (phi.dst, Steps.Def.phi b.id)) ++
          b.body.zipIdx.flatMap (fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt b.id p.2)))) =
        l₁.flatMap (fun b => b.phis.map (fun phi => (phi.dst, Steps.Def.phi b.id)) ++
          b.body.zipIdx.flatMap (fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt b.id p.2)))) := by
      intro l₂ l₁ h; induction h with
      | nil => rfl
      | cons hhd _ ih => simp only [List.flatMap_cons, hhd.1, hhd.2.1, hhd.2.2, ih]
    exact go (hskrel.imp fun _ _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩)
  have hssa₂ : Steps.ssa f₂.skel T = true := by
    rw [Steps.ssa_eq_old] at hssa₁ ⊢
    simp only [Steps.defsOf, hdefs, Bool.and_eq_true, List.all_eq_true] at hssa₁ ⊢
    refine ⟨hssa₁.1, fun b₂ hb₂ => ?_⟩
    obtain ⟨b₁, hb₁, hr⟩ := forall₂_mem_left hskrel hb₂
    have h1 := hssa₁.2 b₁ hb₁
    simp only [hr.1, hr.2.1, hr.2.2.1, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h1 ⊢
    rcases h1 with hnr | ⟨⟨hph, hbd⟩, htm⟩
    · exact .inl hnr
    · refine .inr ⟨⟨hph, hbd⟩, fun o ho => ?_⟩
      rcases hr.2.2.2.2 with heq | hargs
      · rw [heq] at ho; exact htm o ho
      · exact hargs o ho
  simp only [hPreWith_eq, hcfg₂, hval₂, hssa₂, Bool.and_self]

theorem checkFunc_sound {S : HSection} {f f' : HFunc} (h : checkFunc S f f' = true) (I : ExecutionEnv) :
    FuncSimV S.ctx I f' f := by
  unfold checkFunc at h
  simp only [DomScope.defs_of, DomScope.dom_of, Bool.and_eq_true] at h
  obtain ⟨hA, ⟨hT, hD⟩, hP⟩ := h
  have hP₂ := termsOkWith_preserves_hPreWith hP hT
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncNoPre_sound hP₂ hD S.ctx I rfl rfl))
    (FuncSimV.trans (TermEq.termSimV hP (client hP) (termsOk_spec hT) (termOk_sound hP))
      (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun s hs => condInst_pure s hs) hA))))

/-- Soundness of `checkWitness`. -/
theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f₁ f₂ : HFunc} (h : checkWitness structs globals f f' f₁ f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSimV c I f' f := by
  unfold checkWitness at h
  simp only [DomScope.defs_of, DomScope.dom_of, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hA, ⟨hT, hD⟩, hP⟩ := h
  have hP₂ := termsOkWith_preserves_hPreWith hP hT
  have h1 : FuncSimV c I f₁ f := by
    rcases hA with rfl | hA
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) f₁)
    · exact FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun s hs => condInst_pure s hs) hA))
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncNoPre_sound hP₂ hD c I hc hg))
    (FuncSimV.trans (TermEq.termSimV hP (client hP) (termsOk_spec hT) (termOk_sound hP)) h1)

/-- Witness-parameterized `condDefs_spec`. -/
theorem condDefs_specW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {v : Nat} {s : HStmt} (h : (condDefs f).find? v = some s) :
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
      exact ⟨b.id, ka, b, MemLeg.hblock?_of_memW hP hb, hka, ⟨t, hd⟩, hc⟩
    · cases hfm
  · cases hfm

/-- Witness-parameterized `normCond_spec`. -/
theorem normCond_specW {c : H.Ctx} {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (T.reach.find? b).isSome = true) {k : Nat} {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f T b k e st) (hfit : EnvFits c.structs f e) :
    ∀ (n : Nat) (o : Operand), (∀ x, o = .var x → DomAt f.skel T b k x) →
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
      obtain ⟨ba, ka, bk, hbk, hsk, ⟨t, hdst⟩, hci⟩ := condDefs_specW hP hdf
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
        have hxdom : ∀ y, x = .var y → DomAt f.skel T b k y := fun y hy => by
          obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_ancW hP hb hr
          exact AliasGen.domAt_after (MemLeg.uniqueDefs_ofW hP) hroot hre (stmtAt_of_hblock hbk hsk (by simp [hdst])) (hdom v rfl)
            (.inr (hopd x hxo y hy))
        have ih := normCond_specW hP hb hr hd hfit n x hxdom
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

/-- Witness-parameterized `client` for `BrCanonX`. -/
def clientW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree}
    (hP : hPreWith f.skel T = true) : AliasGen.ClientVW f T [] c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := DefFacts.DefPointW (pureSpec c) f T b k e st ∧ EnvFits c.structs f e
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hd.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      EnvFits.bindVals (SccpAlias.declsNodup_of_hPreWith hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hd.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (SccpAlias.declsNodup_of_hPreWith hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  hidStep _ _ _ _ _ _ _ _ := fun _ _ hl => by simp at hl
  hidCall _ _ _ _ _ _ _ _ := fun _ _ hl => by simp at hl
  Pb e st prev _ := DefFacts.DefBlkW (pureSpec c) f T e st prev ∧ EnvFits c.structs f e
  zero hb hi _ _ hpb he :=
    ⟨DefFacts.defPointW_zero hP hb hi hpb.1 he,
      EnvFits.enter (SccpAlias.declsNodup_of_hPreWith hP) (List.mem_of_find?_eq_some hb) hpb.2 (by rw [← enter_eq c I]; exact he)⟩
  edge hb _ _ _ hd _ := ⟨DefFacts.defPointW_edge hb hd.1, hd.2⟩
  init _ hbv _ := ⟨(fun _ hp => by cases hp), EnvFits.entry (I := I) (SccpAlias.declsNodup_of_hPreWith hP) hbv⟩

/-- Witness-parameterized `termOk_sound`. -/
theorem termOkW_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree}
    (hP : hPreWith f.skel T = true) :
    TermEq.TermOkW (clientW (c := c) (I := I) hP)
      (fun b t' => termEqOk (ctxOfWith f (Steps.defsOf f.skel) T) b t' = true) := by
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
    have hu' : Steps.useOkE (Steps.defsOf f.skel) T b blk.body.length c' = true := by rw [← hid]; exact hu
    have hc'dom : ∀ y, c' = .var y → DomAt f.skel T b blk.body.length y := fun y hy => by
      subst hy
      exact Steps.useOkE_sound (hPreWith_ids hP) (hPreWith_valid hP) hu'
    have hcdom := MemLeg.term_ops_domAtW hP hb hr cnd (by rw [hbt]; simp [HTerm.ops, Term.args])
    have htys : (ctxOfWith f (Steps.defsOf f.skel) T).tys = tysOf f := by
      funext x; simp [ctxOfWith, tysOf, Steps.NatMap.find?_ofList]
    have hdefs : (ctxOfWith f (Steps.defsOf f.skel) T).defs = condDefs f := rfl
    have h₂ := normCond_specW hP hb hr hd hfit (ctxOfWith f (Steps.defsOf f.skel) T).fuel c' hc'dom
    have h₁ := normCond_specW hP hb hr hd hfit (ctxOfWith f (Steps.defsOf f.skel) T).fuel cnd hcdom
    simp only [hdefs, htys] at hat htg
    generalize normCond (condDefs f) (tysOf f) (ctxOfWith f (Steps.defsOf f.skel) T).fuel cnd = n₁ at h₁ hat htg
    generalize normCond (condDefs f) (tysOf f) (ctxOfWith f (Steps.defsOf f.skel) T).fuel c' = n₂ at h₂ hat htg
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

/-- Witness-parameterized `termsOk_spec`. -/
theorem termsOkWith_spec {f₁ f₂ : HFunc} {D : Steps.NatMap Steps.Def} {T : Steps.DomTree}
    (h : termsOkWith D T f₁ f₂ = true) :
    TermEq.Spec (fun b t' => termEqOk (ctxOfWith f₁ D T) b t' = true) f₁ f₂ := by
  simp only [termsOkWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hlen⟩, hall⟩ := h
  refine ⟨hp, List.forall₂_iff_zip.mpr ⟨hlen, fun {b' b} hm => ?_⟩⟩
  have := hall (b', b) hm
  simp only at this
  obtain ⟨⟨⟨hid, hph⟩, hbd⟩, hok⟩ := this
  exact ⟨hid, hph, hbd, hok⟩

/-- Soundness of `BrCanonX.checkWitnessWithDom`. -/
theorem checkWitnessWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' f₁ f₂ : HFunc}
    (h : checkWitnessWithDom structs globals T f f' f₁ f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSimV c I f' f := by
  unfold checkWitnessWithDom at h
  simp only [DomScope.ofWithDom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hA, ⟨hT, hD⟩, hP⟩ := h
  have hP₂ := termsOkWith_preserves_hPreWith hP hT
  have h1 : FuncSimV c I f₁ f := by
    rcases hA with rfl | hA
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) f₁)
    · exact FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun s hs => condInst_pure s hs) hA))
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncNoPre_sound hP₂ hD c I hc hg))
    (FuncSimV.trans (TermEq.termSimVW hP (clientW hP) (termsOkWith_spec hT) (termOkW_sound hP)) h1)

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
