import Fe.Sonatina.Stage3.Place.InstGep
import Fe.Sonatina.Stage3.Place.SpillSim

/-!
# The shape of a source statement's template (S-3)

The simulation against `ExecSp` (`SpillSim.lean`) moves the havocs inside a template to its ends.
That takes the template's statements to be `LowRO` ones around at most one that reads or writes the
memory of a live block (`TemplShape`).  `stmt_shape` shows it of every statement the checking walk
accepts that is no call and no diamond.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- `gepWalk`'s statements are pure. -/
theorem gepWalk_pure {c : FCtx} {vm : VM} :
    ∀ (idxs : List Operand) (addr : Operand) (k : Nat) (ty : Ty) (ms : List Stmt)
      (res : Operand) (ms' : List Stmt) (ds : List Nat),
    gepWalk c vm addr k ty idxs ms = some (res, ms', ds) →
    ∃ pre, ms = pre ++ ms' ∧ ds = defsOf pre ∧ ∀ st ∈ pre, st.inst.pure = true
  | [], addr, k, ty, ms, res, ms', ds, h => by
    simp only [gepWalk] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl, by simp⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨r, rest⟩, ht, rfl, rfl, rfl⟩ := h
      exact ⟨[_], take1_some ht, (defsOf_one _ _).symm, by simp [Inst.pure]⟩
  | i :: idxs, addr, k, ty, ms, res, ms', ds, h => by
    have ih := gepWalk_pure (c := c) (vm := vm) idxs
    cases ty with
    | struct name =>
      cases i with
      | imm bits idx =>
        simp only [gepWalk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, _, _, _, _, h⟩ := h
        exact ih _ _ _ _ _ _ _ h
      | var y => simp [gepWalk] at h
    | int _ => simp [gepWalk] at h
    | unit => simp [gepWalk] at h
    | objRef _ => simp [gepWalk] at h
    | constRef _ => simp [gepWalk] at h
    | enum _ => simp [gepWalk] at h
    | ptr elem => ?_
    | array elem n => ?_
    all_goals
      simp only [gepWalk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨size, _, h⟩ := h
      cases i with
      | imm bits v => exact ih _ _ _ _ _ _ _ h
      | var y =>
        simp only at h
        split at h
        · exact ih _ _ _ _ _ _ _ h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨⟨addr1, ms1, d1⟩, h1, i', _, ⟨s, ms2⟩, hs, ⟨a2, ms3⟩, ha2, ⟨r4, ms4, d4⟩, h4,
            rfl, rfl, rfl⟩ := h
          obtain ⟨pre4, rfl, rfl, hc4⟩ := ih _ _ _ _ _ _ _ h4
          have hms2 := take1_some hs
          have hms3 := take1_some ha2
          simp only at hms2 hms3
          have hpre1 : ∃ pre1, ms = pre1 ++ ms1 ∧ d1 = defsOf pre1 ∧
              ∀ st ∈ pre1, st.inst.pure = true := by
            split at h1
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl, rfl⟩ := h1
              exact ⟨[], rfl, rfl, by simp⟩
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at h1
              obtain ⟨⟨r, rest⟩, ht, rfl, rfl, rfl⟩ := h1
              exact ⟨[_], take1_some ht, (defsOf_one _ _).symm, by simp [Inst.pure]⟩
          obtain ⟨pre1, rfl, rfl, hc1⟩ := hpre1
          refine ⟨pre1 ++ [⟨[(s, .int 256)], .bin .mul i' (imm size)⟩,
            ⟨[(a2, .int 256)], .bin .add addr1 (.var s)⟩] ++ pre4, by rw [hms2, hms3]; simp, ?_, ?_⟩
          · simp [defsOf]
          · intro st hst
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with (hst | rfl | rfl) | hst
            · exact hc1 st hst
            · simp [Inst.pure]
            · simp [Inst.pure]
            · exact hc4 st hst


theorem wkeep_blackBox (c : Ctx) (I : ExecutionEnv) (ds : List (Nat × Ty)) (a : Operand) :
    WKeepStmt c I ⟨ds, .blackBox a⟩ := by
  intro env w vals w' h
  simp only [runInst] at h
  rcases exec_bind_some h with ⟨e, h1, hr⟩ | ⟨v, w₁, h1, h2⟩
  · cases hr
  · have := QuietM.world (QuietM.evalOperand env a) h1
    subst this
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h2
    exact h2.2.symm

theorem wkeep_sat (c : Ctx) (I : ExecutionEnv) (ds : List (Nat × Ty)) (op : SatOp) (a b : Operand) (ty : Ty) :
    WKeepStmt c I ⟨ds, .sat op a b ty⟩ := by
  intro env w vals w' h
  simp only [runInst] at h
  rcases exec_bind_some h with ⟨e, h1, hr⟩ | ⟨v, w₁, h1, h2⟩
  · cases hr
  · have := QuietM.world (QuietM.evalInt env a) h1
    subst this
    rcases exec_bind_some h2 with ⟨e, h3, hr⟩ | ⟨v', w₂, h3, h4⟩
    · cases hr
    · have := QuietM.world (QuietM.evalInt env b) h3
      subst this
      simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h4
      exact h4.2.symm

theorem wkeep_sym (c : Ctx) (I : ExecutionEnv) (ds : List (Nat × Ty)) (s : String) :
    WKeepStmt c I ⟨ds, .symAddr s⟩ ∧ WKeepStmt c I ⟨ds, .symSize s⟩ := by
  constructor <;>
  · intro env w vals w' h
    simp only [runInst] at h
    split at h
    · simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    · simp [stuck] at h


theorem wkeep_clz (c : Ctx) (I : ExecutionEnv) (ds : List (Nat × Ty)) (a : Operand) :
    WKeepStmt c I ⟨ds, .clz a⟩ := by
  intro env w vals w' h
  simp only [runInst] at h
  rcases exec_bind_some h with ⟨e, h1, hr⟩ | ⟨v, w₁, h1, h2⟩
  · cases hr
  · have := QuietM.world (QuietM.evalInt env a) h1
    subst this
    simp only [Fe.M.exec_bind, Fe.M.exec_read] at h2
    split at h2
    · simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h2
      exact h2.2.symm
    · simp only [Fe.M.exec_bind] at h2
      cases htr : (trap : FeM Empty).exec I w₁ with
      | none => rw [htr] at h2; cases h2
      | some r =>
        rcases r with e | ⟨a, _⟩
        · rw [htr] at h2; cases h2
        · exact nomatch a


theorem shape_pure1 {hh : Bool} {c : Ctx} {I : ExecutionEnv} {r : Nat} {inst : Inst}
    (h : inst.pure = true) :
    TemplShape hh c I [⟨[(r, .int 256)], inst⟩] :=
  Or.inl fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact LowRO.pure h

theorem shape_keep1 {hh : Bool} {c : Ctx} {I : ExecutionEnv} {ds : List (Nat × Ty)} {inst : Inst}
    (hk : WKeepStmt c I ⟨ds, inst⟩) (hnc : ∀ g a, inst ≠ .call g a) :
    TemplShape hh c I [⟨ds, inst⟩] :=
  Or.inr ⟨[], ⟨ds, inst⟩, [], rfl, by simp, by simp, hnc,
    Or.inl fun env w vals w' h => by rw [hk env w vals w' h]⟩

theorem shape_low {hh : Bool} {c : Ctx} {I : ExecutionEnv} {l : List Stmt}
    (h : ∀ s ∈ l, LowRO hh s) :
    TemplShape hh c I l := Or.inl h

/-! ## One lemma per kind of statement -/

section kinds

variable {hh : Bool} {c : FCtx} {cM : Ctx} {I : ExecutionEnv} {vm vm' : VM} {s : HStmt}
  {mb mb' : Nat}
  {ms ms' : List Stmt} {callee? : Option Nat} {ds : List Nat}

theorem shape_pure {ds : List (Nat × Ty)} {inst : Inst} (h : inst.pure = true) :
    TemplShape hh cM I [⟨ds, inst⟩] :=
  Or.inl fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact LowRO.pure h

theorem shape_bin {op : BinOp} {a b : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.bin op a b)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  obtain ⟨ta, tb, a', b', r, -, -, -, -, -, hms, -, -, -, -⟩ := stmt_bin hi hd h
  exact ⟨[_], by rw [hms]; rfl, shape_pure rfl⟩

theorem shape_cmp {op : CmpOp} {a b : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.cmp op a b)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, tb, htb, hok, a', ha', b', hb', h⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsw, hbits⟩, rfl⟩ := hok
  cases hinv : op.inverse with
  | none =>
    simp only [hinv, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨[_], take1_some ht, shape_pure rfl⟩
  | some inv =>
    simp only [hinv, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨t, rest1⟩, ht1, ⟨r, rest⟩, ht2, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    have hms := take1_some ht1
    have hms2 := take1_some ht2
    simp only at hms hms2
    refine ⟨[_, _], by rw [hms, hms2]; rfl, Or.inl fun s hs => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact LowRO.pure rfl

theorem shape_isZero {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.isZero a)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, hval, a', ha', rfl, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_pure rfl⟩

theorem shape_blackBox {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.blackBox a)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨a', ha', ta, hta, hsw, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_keep1 (wkeep_blackBox _ _ _ _) fun g a e => Inst.noConfusion e⟩

theorem shape_sat {op : SatOp} {a b : Operand} {t : Ty} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.sat op a b t)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, tb, htb, hc, a', ha', b', hb', hwx, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl,
    rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_keep1 (wkeep_sat _ _ _ _ _ _ _) fun g a e => Inst.noConfusion e⟩

theorem shape_symAddr {sym : String} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.symAddr sym)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨⟨off, sz⟩, hl, hc, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_keep1 (wkeep_sym _ _ _ _).1 fun g a e => Inst.noConfusion e⟩

theorem shape_symSize {sym : String} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.symSize sym)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨⟨off, sz⟩, hl, hc, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_keep1 (wkeep_sym _ _ _ _).2 fun g a e => Inst.noConfusion e⟩

theorem shape_not {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.not a)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨a', ha', ta, hta, hok, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_pure rfl⟩

theorem shape_neg {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.neg a)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨a', ha', ta, hta, hok, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_pure rfl⟩

theorem shape_clz {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.clz a)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨a', ha', ta, hta, hok, ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_keep1 (wkeep_clz _ _ _ _) fun g a e => Inst.noConfusion e⟩

theorem shape_ovf {op : OvfOp} {a b : Operand} {x y : Nat} {tx ty : Ty}
    (hi : s.inst = .base (.ovf op a b)) (hd : s.dsts = [(x, tx), (y, ty)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, tb, htb, hc, a', ha', b', hb', ⟨rs, rest⟩, htk, h⟩ := h
  obtain ⟨ds', hms, hlen, hty, rfl⟩ := takeN_some htk
  obtain ⟨⟨r1, t1⟩, ⟨r2, t2⟩, rfl⟩ : ∃ d1 d2, ds' = [d1, d2] := by
    match ds', hlen with
    | [d1, d2], _ => exact ⟨d1, d2, rfl⟩
  have e1 : t1 = .int 256 := hty (r1, t1) (by simp)
  have e2 : t2 = .int 256 := hty (r2, t2) (by simp)
  subst e1 e2
  simp only [List.map_cons, List.map_nil, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, ⟨hx, rfl⟩, _, ⟨hy, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], hms, shape_pure rfl⟩

theorem shape_cast {op : CastOp} {a : Operand} {t : Ty} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.cast op a t)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, hc, kk, hk, a', ha', h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, shape_low (by simp)⟩
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨[_], take1_some ht, shape_pure rfl⟩

theorem shape_truncNuw {a : Operand} {t : Ty} {x : Nat} {tx : Ty}
    (hi : s.inst = .truncNuw a t) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨ta, hta, hc, a', ha', _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[], rfl, shape_low (by simp)⟩

theorem shape_mload {a : Operand} {t : Ty} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.mload a t)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨hc, a', ha', ⟨r, rest⟩, ht, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take1_some ht, shape_evm1 (nA := 1) rfl⟩

theorem shape_mstore {a v : Operand} {t : Ty}
    (hi : s.inst = .base (.mstore a v t)) (hd : s.dsts = [])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨tv, htv, hc, a', ha', v', hv', rest, ht0, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[_], take0_some ht0, shape_evm1 (nA := 2) rfl⟩

theorem shape_memzero {d l : Operand}
    (hi : s.inst = .base (.memzero d l)) (hd : s.dsts = [])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨hc, ⟨sz, rest1⟩, hts, d', hd', l', hl', rest, ht0, rfl, rfl, rfl, rfl⟩ := h
  have h1 := take1_some hts
  have h2 := take0_some ht0
  simp only at h1 h2
  refine ⟨[⟨[(sz, .int 256)], .evm .calldataSize []⟩,
    ⟨[], .evm .calldataCopy [d', .var sz, l']⟩], by rw [h1, h2]; rfl, ?_⟩
  exact Or.inr ⟨[⟨[(sz, .int 256)], .evm .calldataSize []⟩], ⟨[], .evm .calldataCopy [d', .var sz, l']⟩, [],
    rfl, fun s hs => by simp at hs; subst hs; exact LowRO.calldataSize, by simp,
    fun _ _ e => Inst.noConfusion e, Or.inr ⟨rfl, [], .calldataCopy, _, 3, rfl, rfl⟩⟩

theorem shape_alloca {t : Ty} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.alloca t)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨hc, loc, hloc, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨[], rfl, shape_low (by simp)⟩

theorem shape_evm {op : EvmOp} {args : List Operand}
    (hi : s.inst = .base (.evm op args))
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨⟨nA, nR⟩, har, hc, args', hargs', ⟨rs, rest⟩, htk, vm2, hfold, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨ds', hms, hlen, hty, rfl⟩ := takeN_some htk
  exact ⟨[_], by rw [hms]; rfl, shape_evm1 (nA := nA) (by rw [hlen]; exact har)⟩

theorem shape_bytesImm {a : Operand} {bits n : Nat} {x : Nat} {tx : Ty}
    (hi : s.inst = .mloadBytes a (.imm bits n)) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  cases n with
  | zero =>
    simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.bind_none, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq,
      reduceCtorEq, false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
    obtain ⟨hc, a', ha', h⟩ := h
    obtain ⟨vm1, ⟨hx, -⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, shape_low (by simp)⟩
  | succ n =>
    simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.bind_none, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq,
      reduceCtorEq, false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
    obtain ⟨hc, a', ha', h⟩ := h
    by_cases h32' : 32 ≤ n + 1
    · rw [if_pos h32'] at h
      obtain ⟨⟨r, ms1⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vm1, hvm1, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨[_], take1_some hr, shape_evm1 (nA := 1) rfl⟩
    · rw [if_neg h32'] at h
      obtain ⟨⟨w0, ms1⟩, hw0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨r, ms2⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vm1, hvm1, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hm1 := take1_some hw0
      have hm2 := take1_some hr
      simp only at hm1 hm2
      refine ⟨[⟨[(w0, .int 256)], .evm .mload [a']⟩,
        ⟨[(r, .int 256)], .bin .shr (imm ((32 - (n + 1)) * 8)) (.var w0)⟩],
        by rw [hm1, hm2]; rfl, ?_⟩
      exact Or.inr ⟨[], ⟨[(w0, .int 256)], .evm .mload [a']⟩,
        [⟨[(r, .int 256)], .bin .shr (imm ((32 - (n + 1)) * 8)) (.var w0)⟩], rfl, by simp,
        fun s hs => by simp at hs; subst hs; exact LowRO.pure rfl, fun _ _ e => Inst.noConfusion e,
        Or.inl fun env w vals w' hr => by rw [runInst_mload_keep hr]⟩

theorem shape_gep {bt : Ty} {base : Operand} {idxs : List Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .gep bt base idxs) (hd : s.dsts = [(x, tx)])
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  simp only [stmt, hi, hd, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨hc, base', hb', ⟨res, ms2, ds2⟩, hw, _, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨pre, hms, -, hp⟩ := gepWalk_pure _ _ _ _ _ _ _ _ hw
  exact ⟨pre, hms, Or.inl fun s hs => LowRO.pure (hp s hs)⟩

theorem shape_trans {a : Operand} {x : Nat} {tx : Ty} {minBase : Nat}
    (hi : s.inst = .base (.malloc a)) (hd : s.dsts = [(x, tx)])
    (hl : c.frec.mallocs.lookup x = some (.heap minBase none false))
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) (hhh : hh = true) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  obtain ⟨-, -, -, b0, hms, -⟩ := stmt_trans hi hd hl h
  exact ⟨[_], by rw [hms]; rfl, Or.inl fun s hs => by simp at hs; subst hs; exact LowRO.mload64 hhh⟩

/-- The statements `mallocSize` takes are pure. -/
theorem mallocSize_pure {vm : VM} {a szo : Operand} {ms ms2 : List Stmt} {dsz : List Nat}
    (h : mallocSize vm a ms = some (szo, ms2, dsz)) :
    ∃ pre, ms = pre ++ ms2 ∧ ∀ s ∈ pre, LowRO hh s := by
  have dyn : mallocSize.dyn vm a ms = some (szo, ms2, dsz) → ∃ pre, ms = pre ++ ms2 ∧
      ∀ s ∈ pre, LowRO hh s := by
    intro h
    simp only [mallocSize.dyn, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨a'', -, ⟨t, r1⟩, ht, ⟨sz, r2⟩, hs, rfl, rfl, rfl⟩ := h
    have hm1 := take1_some ht
    have hm2 := take1_some hs
    simp only at hm1 hm2
    exact ⟨[_, _], by rw [hm1, hm2]; rfl, fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact LowRO.pure rfl⟩
  cases a with
  | imm bits n =>
    simp only [mallocSize] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp⟩
    · exact dyn h
  | var y => exact dyn h

theorem shape_heap {a : Operand} {b0 : Nat} {rest1 : List Stmt} {szo : Operand}
    {ms2 ms3 : List Stmt} {dsz : List Nat} {nf : Nat}
    (hms : ms = ⟨[(b0, .int 256)], .evm .mload [imm 64]⟩ :: rest1)
    (hsz : mallocSize vm a rest1 = some (szo, ms2, dsz))
    (hms2 : ms2 = ⟨[(nf, .int 256)], .bin .add (.var b0) szo⟩ :: ms3)
    (hms3 : ms3 = ⟨[], .evm .mstore [imm 64, .var nf]⟩ :: ms') (hhh : hh = true) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  obtain ⟨pre2, hpre2, hp2⟩ := mallocSize_pure hsz
  refine ⟨⟨[(b0, .int 256)], .evm .mload [imm 64]⟩ :: (pre2 ++ [⟨[(nf, .int 256)],
    .bin .add (.var b0) szo⟩, ⟨[], .evm .mstore [imm 64, .var nf]⟩]),
    by rw [hms, hpre2, hms2, hms3]; simp, ?_⟩
  refine Or.inr ⟨⟨[(b0, .int 256)], .evm .mload [imm 64]⟩ :: (pre2 ++ [⟨[(nf, .int 256)],
    .bin .add (.var b0) szo⟩]), ⟨[], .evm .mstore [imm 64, .var nf]⟩, [], by simp, ?_, by simp,
    fun _ _ e => Inst.noConfusion e, Or.inr ⟨rfl, [], .mstore, _, 2, rfl, rfl⟩⟩
  intro s' hs'
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | hs' | rfl
  · exact LowRO.mload64 hhh
  · exact hp2 s' hs'
  · exact LowRO.pure rfl

/-- An exact-base bumping malloc's template: the size, `nf = add b size`, `mstore 0x40 nf`. -/
theorem shape_exactB {a szo : Operand} {ms2 ms3 : List Stmt} {dsz : List Nat} {nf b : Nat}
    (hsz : mallocSize vm a ms = some (szo, ms2, dsz))
    (hms2 : ms2 = ⟨[(nf, .int 256)], .bin .add (imm b) szo⟩ :: ms3)
    (hms3 : ms3 = ⟨[], .evm .mstore [imm 64, .var nf]⟩ :: ms') (hhh : hh = true) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  obtain ⟨pre2, hpre2, hp2⟩ := mallocSize_pure hsz
  refine ⟨pre2 ++ [⟨[(nf, .int 256)], .bin .add (imm b) szo⟩, ⟨[], .evm .mstore [imm 64, .var nf]⟩],
    by rw [hpre2, hms2, hms3]; simp, ?_⟩
  refine Or.inr ⟨pre2 ++ [⟨[(nf, .int 256)], .bin .add (imm b) szo⟩],
    ⟨[], .evm .mstore [imm 64, .var nf]⟩, [], by simp, ?_, by simp,
    fun _ _ e => Inst.noConfusion e, Or.inr ⟨rfl, [], .mstore, _, 2, rfl, rfl⟩⟩
  intro s' hs'
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with hs' | rfl
  · exact hp2 s' hs'
  · exact LowRO.pure rfl

/-- The template of the dynamic `evm_mload_bytes`' arm keeps the world. -/
theorem keepShape_bytesDyn {w t1 t2 sh : Nat} {a' l' : Operand} :
    KeepShape hh cM I [⟨[(w, .int 256)], .evm .mload [a']⟩, ⟨[(t1, .int 256)], .bin .shl (imm 3) l'⟩,
      ⟨[(t2, .int 256)], .bin .sub (imm 256) (.var t1)⟩,
      ⟨[(sh, .int 256)], .bin .shr (.var t2) (.var w)⟩] := by
  refine ⟨Or.inr ⟨[], ⟨[(w, .int 256)], .evm .mload [a']⟩,
    [⟨[(t1, .int 256)], .bin .shl (imm 3) l'⟩, ⟨[(t2, .int 256)], .bin .sub (imm 256) (.var t1)⟩,
      ⟨[(sh, .int 256)], .bin .shr (.var t2) (.var w)⟩], rfl, by simp,
    fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact LowRO.pure rfl,
    fun _ _ e => Inst.noConfusion e,
    Or.inl fun env w vals w' hr => by rw [runInst_mload_keep hr]⟩, ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact fun env w vals w' hr => runInst_mload_keep hr
  all_goals exact (LowRO.pure (h := hh) rfl).wkeep

/-- The first block's statements of the heap base clamp: `b0 = evm_mload 64` and the comparison. -/
theorem lowRO_clampMs {b0 cnd minBase : Nat} (hhh : hh = true) :
    ∀ s ∈ [(⟨[(b0, .int 256)], .evm .mload [imm 64]⟩ : Stmt),
      ⟨[(cnd, .int 256)], .cmp .gt (.var b0) (imm (minBase - 1))⟩], LowRO hh s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact LowRO.mload64 hhh
  · exact LowRO.pure rfl

theorem keepShape_nil : KeepShape hh cM I [] := ⟨Or.inl (by simp), by simp⟩

/-- The shape of the heap base clamp's blocks, whatever data `DiaOk` chose for them. -/
theorem clampShape {a : Operand} {minBase b0 : Nat} {rest1 : List Stmt} {base : Operand}
    {mb1 : Nat} {ms1 : List Stmt} {dc : List Nat} {szo : Operand} {ms2 ms3 : List Stmt}
    {dsz : List Nat} {nf : Nat}
    (hms : ms = ⟨[(b0, .int 256)], .evm .mload [imm 64]⟩ :: rest1)
    (hcl : ClampAt c mb minBase b0 rest1 base mb1 ms1 dc)
    (hsz : mallocSize vm a ms1 = some (szo, ms2, dsz))
    (hms2 : ms2 = ⟨[(nf, .int 256)], .bin .add base szo⟩ :: ms3)
    (hms3 : ms3 = ⟨[], .evm .mstore [imm 64, .var nf]⟩ :: ms') (hhh : hh = true) :
    ∀ mblk cv t₁ t₂ jb pre₂, c.mf.block? mb = some mblk → mblk.term = .br cv t₁ t₂ →
      c.mf.block? mb1 = some jb → jb.body = pre₂ ++ ms' →
      DiaShape hh cM I c.mf ms t₁ t₂ mb1 pre₂ := by
  intro mblk cv t₁ t₂ jb' pre₂ h1 h2 h3 h4
  obtain ⟨hmb0, cnd, cur, lb, rb, mlb, mrb, jn, jb, φ, hcnd, hcur, hterm, hlr, hmlb, hmrb, hjl, hjr,
    hjb, hφ, hφt, hinc, rfl, hmb1, rfl, rfl⟩ := hcl
  obtain rfl : mblk = cur := Option.some.inj (h1.symm.trans hcur)
  rw [hterm] at h2
  simp only [Term.br.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  subst hmb1
  obtain rfl : jb' = jb := Option.some.inj (h3.symm.trans hjb)
  obtain ⟨pre2, hpre2, hp2⟩ := mallocSize_pure hsz
  have hr1 := take1_some hcnd
  have hb : mlb.body = [] := by
    simp only [jumpOnly, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hjl; exact hjl.1.2
  have hb' : mrb.body = [] := by
    simp only [jumpOnly, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hjr; exact hjr.1.2
  have hpre : pre₂ = pre2 ++ [⟨[(nf, .int 256)], .bin .add (.var φ.dst) szo⟩,
      ⟨[], .evm .mstore [imm 64, .var nf]⟩] := by
    refine List.append_cancel_right (bs := ms') ?_
    rw [← h4, hpre2, hms2, hms3]; simp
  refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [hms, hr1]
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact LowRO.mload64 hhh
    · exact LowRO.pure rfl
  · intro a ha hne ab hab
    rcases ha with rfl | rfl
    · rw [hmlb] at hab; obtain rfl := Option.some.inj hab; rw [hb]; exact keepShape_nil
    · rw [hmrb] at hab; obtain rfl := Option.some.inj hab; rw [hb']; exact keepShape_nil
  · intro a ha hne ab hab
    rcases ha with rfl | rfl
    · rw [hmlb] at hab; obtain rfl := Option.some.inj hab; rw [hb]; simp
    · rw [hmrb] at hab; obtain rfl := Option.some.inj hab; rw [hb']; simp
  · rw [hpre]
    refine Or.inr ⟨pre2 ++ [⟨[(nf, .int 256)], .bin .add (.var φ.dst) szo⟩],
      ⟨[], .evm .mstore [imm 64, .var nf]⟩, [], by simp, ?_, by simp,
      fun _ _ e => Inst.noConfusion e, Or.inr ⟨rfl, [], .mstore, _, 2, rfl, rfl⟩⟩
    intro s' hs'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with hs' | rfl
    · exact hp2 s' hs'
    · exact LowRO.pure rfl

/-- The shape of the dynamic `evm_mload_bytes`' blocks. -/
theorem dynShape {mb jn ld w t1 t2 sh : Nat} {a' l' : Operand} {cur lb jb : Block}
    (hcur : c.mf.block? mb = some cur) (hterm : cur.term = .br l' ld jn)
    (hlb : c.mf.block? ld = some lb)
    (hlbb : lb.body = [⟨[(w, .int 256)], .evm .mload [a']⟩, ⟨[(t1, .int 256)], .bin .shl (imm 3) l'⟩,
      ⟨[(t2, .int 256)], .bin .sub (imm 256) (.var t1)⟩, ⟨[(sh, .int 256)], .bin .shr (.var t2) (.var w)⟩])
    (hjb : c.mf.block? jn = some jb) :
    ∀ mblk cv t₁ t₂ jb' pre₂, c.mf.block? mb = some mblk → mblk.term = .br cv t₁ t₂ →
      c.mf.block? jn = some jb' → jb'.body = pre₂ ++ jb.body →
      DiaShape hh cM I c.mf [] t₁ t₂ jn pre₂ := by
  intro mblk cv t₁ t₂ jb' pre₂ h1 h2 h3 h4
  obtain rfl : mblk = cur := Option.some.inj (h1.symm.trans hcur)
  rw [hterm] at h2
  simp only [Term.br.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain rfl : jb' = jb := Option.some.inj (h3.symm.trans hjb)
  have hp : pre₂ = [] := by
    have h5 := congrArg List.length h4
    simp only [List.length_append] at h5
    exact List.length_eq_zero_iff.mp (by omega)
  subst hp
  refine ⟨by simp, ?_, Or.inr (by simp)⟩
  intro a ha hne ab hab
  rcases ha with rfl | rfl
  · rw [hlb] at hab; obtain rfl := Option.some.inj hab; rw [hlbb]; exact keepShape_bytesDyn
  · exact absurd rfl hne

end kinds

end Fe.Sonatina.Stage3.Place
