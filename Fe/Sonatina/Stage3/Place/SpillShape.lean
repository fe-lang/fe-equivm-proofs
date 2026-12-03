import Fe.Sonatina.Stage3.Place.InstGep
import Fe.Sonatina.Stage3.Place.SpillSim

/-!
# The shape of a source statement's template (S-3)

The simulation against `ExecSp` (`SpillSim.lean`) moves the havocs inside a template to its ends.
That takes the template's statements to be `LowRO` ones around at most one that reads or writes the
memory of a live block (`TemplShape`).  `stmt_shape` shows it of every statement the checking walk
accepts that is no call, no diamond and no fixed buffer.
-/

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


theorem shape_pure1 {c : Ctx} {I : ExecutionEnv} {r : Nat} {inst : Inst} (h : inst.pure = true) :
    TemplShape c I [⟨[(r, .int 256)], inst⟩] :=
  Or.inl fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact LowRO.pure h

theorem shape_keep1 {c : Ctx} {I : ExecutionEnv} {ds : List (Nat × Ty)} {inst : Inst}
    (hk : WKeepStmt c I ⟨ds, inst⟩) (hnc : ∀ g a, inst ≠ .call g a) : TemplShape c I [⟨ds, inst⟩] :=
  Or.inr ⟨[], ⟨ds, inst⟩, [], rfl, by simp, by simp, hnc,
    Or.inl fun env w vals w' h => by rw [hk env w vals w' h]⟩

theorem shape_evm1 {c : Ctx} {I : ExecutionEnv} {ds : List (Nat × Ty)} {op : EvmOp}
    {args : List Operand} {nA : Nat} (h : op.arity = some (nA, ds.length)) :
    TemplShape c I [⟨ds, .evm op args⟩] :=
  Or.inr ⟨[], ⟨ds, .evm op args⟩, [], rfl, by simp, by simp, fun _ _ e => Inst.noConfusion e,
    Or.inr ⟨rfl, ds, op, args, nA, rfl, h⟩⟩

theorem shape_low {c : Ctx} {I : ExecutionEnv} {l : List Stmt} (h : ∀ s ∈ l, LowRO s) :
    TemplShape c I l := Or.inl h

end Fe.Sonatina.Stage3.Place
