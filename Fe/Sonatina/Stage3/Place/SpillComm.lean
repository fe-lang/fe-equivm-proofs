import Fe.Sonatina.Stage3.Place.SpillProt
import Fe.Sonatina.Stage3.Place.InstMem

/-!
# Havocs inside a statement's template

A run of `ExecSp` may change the reserve between any two machine statements, so inside the
machine statements one source statement lowers to.  The simulation proves each template at the
machine world the template starts in (`TemplOk`).  The havocs inside a template move to its ends:

- A statement of the template that reads memory only below `0x60` and leaves the world as it is
  (`LowRO`: the pure statements, `evm_calldata_size`, `evm_mload 64`) runs the same at every world
  a havoc leaves the first `0x60` bytes of, so a prefix of them runs at the world its last havoc
  reaches (`ExecSpBody.low_prefix`).
- The one statement of a template that reads or writes the memory of a live block runs at the
  world after the havocs before it.  Those after it move to the end of the template, since the
  statements that follow it are `LowRO` and leave its world as it is.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## Worlds that agree below `0x60` -/

/-- The worlds agree but for the memory at `0x60` and above. -/
def LowEq (w₁ w₂ : World) : Prop :=
  { w₂ with memory := w₁.memory } = w₁ ∧ ∀ b, b < 0x60 → byteAt w₂.memory b = byteAt w₁.memory b

theorem LowEq.refl (w : World) : LowEq w w := ⟨rfl, fun _ _ => rfl⟩

theorem LowEq.symm {w₁ w₂ : World} (h : LowEq w₁ w₂) : LowEq w₂ w₁ :=
  ⟨by have := congrArg (fun x : World => { x with memory := w₂.memory }) h.1; exact this.symm,
    fun b hb => (h.2 b hb).symm⟩

theorem LowEq.trans {w₁ w₂ w₃ : World} (h₁ : LowEq w₁ w₂) (h₂ : LowEq w₂ w₃) : LowEq w₁ w₃ :=
  ⟨by
    have := congrArg (fun x : World => { x with memory := w₁.memory }) h₂.1
    exact this.trans h₁.1,
    fun b hb => (h₂.2 b hb).trans (h₁.2 b hb)⟩

/-- A havoc of a reserve at or above `0x60` leaves the world as it was below it. -/
theorem Havoc.lowEq {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World}
    (hR : ∀ r ∈ Rs, 0x60 ≤ r.1) (hv : Havoc Rs inh w w') : LowEq w w' := by
  refine ⟨?_, fun b hb => ?_⟩
  · have := congrArg (fun x : World => { x with memory := w.memory }) hv.1
    exact this
  · by_contra hne
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 b hne
    have := hR r hr
    omega

theorem LowEq.fpWord {w w' : World} (h : LowEq w w') : fpWord w'.memory = fpWord w.memory :=
  fpWord_congr fun k hk => h.2 (64 + k) (by omega)

/-! ## The statements that read below `0x60` and change nothing -/

/-- Statements of a template that run the same at every world that agrees below `0x60`, and end
    in the world they start in. -/
inductive LowRO : Stmt → Prop
  | pure {s : Stmt} : s.inst.pure = true → LowRO s
  | calldataSize {ds : List (Nat × Ty)} : LowRO ⟨ds, .evm .calldataSize []⟩
  | mload64 {ds : List (Nat × Ty)} : LowRO ⟨ds, .evm .mload [imm 64]⟩

theorem LowRO.noCall {s : Stmt} (h : LowRO s) : ∀ g args, s.inst ≠ .call g args := by
  intro g args e
  cases h with
  | pure hp => rw [e] at hp; simp [Inst.pure] at hp
  | calldataSize => cases e
  | mload64 => cases e

theorem LowRO.run {c : Ctx} {I : ExecutionEnv} {s : Stmt} (h : LowRO s) (env : Env) :
    (∀ w e, (runInst c env s.inst).exec I w ≠ some (.error e)) ∧
    (∀ w w₂ vals, LowEq w w₂ → (runInst c env s.inst).exec I w = some (.ok (vals, w)) →
      (runInst c env s.inst).exec I w₂ = some (.ok (vals, w₂))) ∧
    (∀ w vals w', (runInst c env s.inst).exec I w = some (.ok (vals, w')) → w' = w) := by
  cases h with
  | pure hp =>
    rw [runInst_pure _ _ _ hp]
    cases hv : pureVals env s.inst with
    | none => simp [lift, stuck]
    | some v => simp [lift, Fe.M.exec_pure]
  | calldataSize =>
    refine ⟨fun w e h => ?_, fun w w₂ vals _ h => ?_, fun w vals w' h => ?_⟩
    · rw [run_calldataSize] at h; cases h
    · rw [run_calldataSize] at h ⊢
      rw [(Prod.mk.inj (Except.ok.inj (Option.some.inj h))).1]
    · rw [run_calldataSize] at h; simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | mload64 =>
    have hm : mval env (imm 64) = some 64 := by simp [mval, imm]
    have hW : 64 < W := by unfold W; norm_num
    refine ⟨fun w e h => ?_, fun w w₂ vals hle h => ?_, fun w vals w' h => ?_⟩
    · rw [run_mload c I w hm hW] at h; cases h
    · rw [run_mload c I w hm hW] at h
      rw [run_mload c I w₂ hm hW]
      have hv := hle.fpWord
      unfold fpWord at hv
      rw [hv, (Prod.mk.inj (Except.ok.inj (Option.some.inj h))).1]
    · rw [run_mload c I w hm hW] at h
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm

/-- A run of `LowRO` statements ends in the world it started in, and runs the same at the
    worlds that agree below `0x60`. -/
theorem runBodyO_lowRO (o : Oracle) (c : Ctx) (I : ExecutionEnv) :
    ∀ (ks : List Stmt) (env env' : Env) (w w₂ : World), (∀ s ∈ ks, LowRO s) → LowEq w w₂ →
      (runBodyO o c env ks).exec I w = some (.ok (env', w)) →
      (runBodyO o c env ks).exec I w₂ = some (.ok (env', w₂))
  | [], env, env', w, w₂, _, _, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    simp [runBodyO, Fe.M.exec_pure, h.1]
  | s :: ks, env, env', w, w₂, hp, hle, h => by
    have hs := hp s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind] at h ⊢
    rcases hx : (runInst c env s.inst).exec I w with _ | (_ | ⟨vals, w₁⟩)
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
    rw [hx] at h
    dsimp only at h
    obtain rfl := (hs.run env).2.2 w vals w₁ hx
    rw [(hs.run env).2.1 w₁ w₂ vals hle hx]
    dsimp only
    rcases hy : (bind env s.dsts vals).exec I w₁ with _ | (_ | ⟨e₁, w₃⟩)
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
    rw [hy] at h
    dsimp only at h
    obtain ⟨rfl, hbw⟩ := bind_world hy
    rw [hbw w₂]
    exact runBodyO_lowRO o c I ks e₁ env' w₃ w₂ (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) hle h

/-- A derivation over `LowRO` statements and then more is a havoc, the statements' run from
    the world it ends in, and a derivation over the rest from there. -/
theorem ExecSpBody.low_prefix {E : SpEnv} {Cl : CallRel} (o : Oracle) {f : String}
    {inh : List Nat} (hR : ∀ r ∈ E.Res f, 0x60 ≤ r.1) :
    ∀ (ks os : List Stmt) (env : Env) (w : World) (out : Except (Exit World) (Env × World)),
      (∀ s ∈ ks, LowRO s) → ExecSpBody E Cl f inh env (ks ++ os) w out →
      ∃ w₁ env₁, Havoc (E.Res f) inh w w₁ ∧
        (runBodyO o E.c env ks).exec E.I w₁ = some (.ok (env₁, w₁)) ∧
        ExecSpBody E Cl f inh env₁ os w₁ out
  | [], os, env, w, out, _, D =>
    ⟨w, env, Havoc.refl _ _ _, by simp [runBodyO, Fe.M.exec_pure], D⟩
  | s :: ks, os, env, w, out, hp, D => by
    have hs := hp s (List.mem_cons_self ..)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', env', hr, hk, hb, D'⟩ | ⟨e, hr, -⟩ | ⟨vals, w', hr, hnk, -⟩
    · obtain rfl := (hs.run (c := E.c) (I := E.I) env).2.2 w1 vals w' hr
      obtain ⟨hbw, hbx⟩ := bind_world hb
      obtain ⟨w₃, env₃, hv', hrun', D''⟩ := ExecSpBody.low_prefix o hR ks os env' w' out
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
      refine ⟨w₃, env₃, hv.trans hv', ?_, D''⟩
      have hle := Havoc.lowEq hR hv'
      simp only [List.cons_append, runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind]
      rw [(hs.run (c := E.c) (I := E.I) env).2.1 _ w₃ vals hle hr]
      dsimp only
      rw [hbx w₃]
      exact hrun'
    · exact absurd hr ((hs.run (c := E.c) (I := E.I) env).1 w1 e)
    · rw [(hs.run (c := E.c) (I := E.I) env).2.2 w1 vals w' hr] at hnk
      exact absurd (Kept.refl _ _) hnk

/-! ## The statement that reads or writes the memory of a block -/

theorem EvmOp.run_len {op : EvmOp} {args : List Ethereum.UInt256} {nA nR : Nat}
    (ha : op.arity = some (nA, nR)) {I : ExecutionEnv} {w : World} {vals : List Val} {w' : World}
    (h : (op.run args).exec I w = some (.ok (vals, w'))) : vals.length = nR := by
  unfold EvmOp.run at h
  split at h <;> simp only [EvmOp.arity, Option.some.injEq, Prod.mk.injEq] at ha <;>
    simp only [Fe.M.exec_bind, Fe.M.exec_pure] at h
  all_goals first
    | (split at h <;> simp_all)
    | simp_all
  all_goals (obtain ⟨rfl, -⟩ := h)
  all_goals (simp only [List.length_cons, List.length_nil]; try omega)

/-- An EVM instruction gives as many values as its operation has results. -/
theorem runInst_evm_len {c : Ctx} {env : Env} {op : EvmOp} {args : List Operand} {nA nR : Nat}
    (ha : op.arity = some (nA, nR)) {I : ExecutionEnv} {w : World} {vals : List Val} {w' : World}
    (h : (runInst c env (.evm op args)).exec I w = some (.ok (vals, w'))) : vals.length = nR := by
  simp only [runInst] at h
  rcases exec_bind_some h with ⟨e, h1, hr⟩ | ⟨vs, w₁, h1, h2⟩
  · cases hr
  · exact EvmOp.run_len ha h2

/-- `evm_mload` leaves the world as it is. -/
theorem runInst_mload_keep {c : Ctx} {env : Env} {a : Operand} {I : ExecutionEnv} {w : World}
    {vals : List Val} {w' : World}
    (h : (runInst c env (.evm .mload [a])).exec I w = some (.ok (vals, w'))) : w' = w := by
  simp only [runInst] at h
  rcases exec_bind_some h with ⟨e, h1, hr⟩ | ⟨vs, w₁, h1, h2⟩
  · cases hr
  · have hw : w₁ = w := QuietM.world (QuietM.mapM (QuietM.evalWord env) [a]) h1
    subst hw
    rcases vs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;>
      simp [EvmOp.run, Fe.EVM.mload, stuck, Fe.M.exec_bind, Fe.M.exec_get, Fe.M.exec_pure] at h2
    exact h2.2.symm

/-- The one statement `m` of a template that is no `LowRO` one: it keeps the memory (a read, or no
    memory access), or it ends the template and is an EVM operation, whose results as many as it
    binds. -/
def MidOk (c : Ctx) (I : ExecutionEnv) (m : Stmt) (pre₂ : List Stmt) : Prop :=
  (∀ env w vals w', (runInst c env m.inst).exec I w = some (.ok (vals, w')) →
    w'.memory = w.memory) ∨
  (pre₂ = [] ∧ ∃ ds op args nA, m = ⟨ds, .evm op args⟩ ∧ op.arity = some (nA, ds.length))

/-- The shape of the machine statements of a template that is no call and no diamond: all of them
    `LowRO`, or one statement `m` between `LowRO` ones. -/
def TemplShape (c : Ctx) (I : ExecutionEnv) (pre : List Stmt) : Prop :=
  (∀ s ∈ pre, LowRO s) ∨
  ∃ pre₁ m pre₂, pre = pre₁ ++ m :: pre₂ ∧ (∀ s ∈ pre₁, LowRO s) ∧ (∀ s ∈ pre₂, LowRO s) ∧
    (∀ g args, m.inst ≠ .call g args) ∧ MidOk c I m pre₂

/-- The machine run of a template from its first world, and the havocs of a derivation over it
    and the statements after it: a havoc, the template's run at the world it ends in, and a
    havoc and the derivation over the rest; or the run ends in an exit; or a statement changes the
    reserve. -/
theorem ExecSpBody.sandwich {E : SpEnv} {Cl : CallRel} (o : Oracle) {f : String} {inh : List Nat}
    (hR : ∀ r ∈ E.Res f, 0x60 ≤ r.1) {pre rest : List Stmt} {env : Env} {w : World}
    {out : Except (Exit World) (Env × World)} (hsh : TemplShape E.c E.I pre)
    (D : ExecSpBody E Cl f inh env (pre ++ rest) w out) :
    ∃ w₁, Havoc (E.Res f) inh w w₁ ∧
      ((∃ env₂ w₂ w₃, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          Havoc (E.Res f) inh w₂ w₃ ∧ ExecSpBody E Cl f inh env₂ rest w₃ out) ∨
        (∃ e, (runBodyO o E.c env pre).exec E.I w₁ = some (.error e) ∧ out = .error e) ∨
        (∃ env₂ w₂, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w₁ w₂ ∧
          out = .error (.panic spillClobbered))) := by
  rcases hsh with hall | ⟨pre₁, m, pre₂, rfl, h1, h2, hnc, hmid⟩
  · obtain ⟨w₁, env₁, hv, hrun, D'⟩ := ExecSpBody.low_prefix o hR pre rest env w out hall D
    exact ⟨w₁, hv, Or.inl ⟨env₁, w₁, w₁, hrun, Havoc.refl _ _ _, D'⟩⟩
  · have D0 : ExecSpBody E Cl f inh env (pre₁ ++ (m :: (pre₂ ++ rest))) w out := by
      simpa only [List.append_assoc, List.cons_append] using D
    obtain ⟨W, env₁, hvW, hrun₁, D₁⟩ := ExecSpBody.low_prefix o hR pre₁ _ env w out h1 D0
    obtain ⟨w₃, hv₃, hcase⟩ := ExecSpBody.cons_nc D₁ hnc
    have hrun₁' := runBodyO_lowRO o E.c E.I pre₁ env env₁ W w₃ h1 (Havoc.lowEq hR hv₃) hrun₁
    refine ⟨w₃, hvW.trans hv₃, ?_⟩
    have hT : (runBodyO o E.c env (pre₁ ++ m :: pre₂)).exec E.I w₃ =
        ((runInst E.c env₁ m.inst) >>= fun vals => bind env₁ m.dsts vals >>= fun e' =>
          runBodyO o E.c e' pre₂).exec E.I w₃ := by
      rw [runBodyO_append, exec_bind_ok hrun₁']
      simp only [runBodyO, runStmtO_inst hnc]
    rcases hcase with ⟨vals, w', env', hr, hk, hb, D'⟩ | ⟨e, hr, rfl⟩ | ⟨vals, w', hr, hnk, rfl⟩
    · obtain ⟨-, hbx⟩ := bind_world hb
      obtain ⟨w₄, env₄, hv₄, hrun₂, D''⟩ := ExecSpBody.low_prefix o hR pre₂ rest env' w' out h2 D'
      have hrun₂' := runBodyO_lowRO o E.c E.I pre₂ env' env₄ w₄ w' h2
        (Havoc.lowEq hR hv₄).symm hrun₂
      refine Or.inl ⟨env₄, w', w₄, ?_, hv₄, D''⟩
      rw [hT, exec_bind_ok hr, exec_bind_ok hb]
      exact hrun₂'
    · exact Or.inr (Or.inl ⟨e, by rw [hT]; exact exec_bind_error hr, rfl⟩)
    · rcases hmid with hkeep | ⟨hp2, ds, op, args, nA, hm, har⟩
      · exact absurd (fun b _ => by simp only [byteAt, hkeep env₁ w₃ vals w' hr]) hnk
      · subst hp2
        subst hm
        have hl : ds.length = vals.length := (runInst_evm_len har hr).symm
        refine Or.inr (Or.inr ⟨(ds.zip vals).foldl bindStep env₁, w', ?_, hnk, rfl⟩)
        rw [hT, exec_bind_ok hr, exec_bind_ok (bind_exec_of (env := env₁) (I := E.I) (w := w') hl)]
        simp [runBodyO, Fe.M.exec_pure]

end Fe.Sonatina.Stage3.Place
