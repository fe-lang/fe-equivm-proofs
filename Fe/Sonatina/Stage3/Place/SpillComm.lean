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

/-! ## Worlds that agree on the free-pointer word -/

/-- The worlds agree but for the memory, and, with a heap (`h`), on the free-pointer word
    `[0x40, 0x60)`. -/
def LowEq (h : Bool) (w₁ w₂ : World) : Prop :=
  { w₂ with memory := w₁.memory } = w₁ ∧
    (h = true → ∀ b, 0x40 ≤ b → b < 0x60 → byteAt w₂.memory b = byteAt w₁.memory b)

theorem LowEq.refl (h : Bool) (w : World) : LowEq h w w := ⟨rfl, fun _ _ _ _ => rfl⟩

theorem LowEq.symm {h : Bool} {w₁ w₂ : World} (hl : LowEq h w₁ w₂) : LowEq h w₂ w₁ :=
  ⟨by have := congrArg (fun x : World => { x with memory := w₂.memory }) hl.1; exact this.symm,
    fun hh b h1 h2 => (hl.2 hh b h1 h2).symm⟩

theorem LowEq.trans {h : Bool} {w₁ w₂ w₃ : World} (h₁ : LowEq h w₁ w₂) (h₂ : LowEq h w₂ w₃) :
    LowEq h w₁ w₃ :=
  ⟨by
    have := congrArg (fun x : World => { x with memory := w₁.memory }) h₂.1
    exact this.trans h₁.1,
    fun hh b hb1 hb2 => (h₂.2 hh b hb1 hb2).trans (h₁.2 hh b hb1 hb2)⟩

/-- A havoc of ranges that, with a heap, miss the free-pointer word leaves it as it was. -/
theorem Havoc.lowEq {h : Bool} {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World}
    (hR : h = true → ∀ r ∈ Rs, 0x60 ≤ r.1 ∨ r.2 ≤ 0x40) (hv : Havoc Rs inh w w') :
    LowEq h w w' := by
  refine ⟨?_, fun hh b hb1 hb2 => ?_⟩
  · have := congrArg (fun x : World => { x with memory := w.memory }) hv.1
    exact this
  · by_contra hne
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 b hne
    rcases hR hh r hr with h3 | h3 <;> omega

/-- A slot havoc keeps the free-pointer word where there is a heap. -/
theorem SlotHavoc.lowEq {S : SecFacts} {E : SpEnv} {f : String} {inh : List Nat} {w w' : World}
    (hRs : ResOk S (E.Res f) (E.Slots f)) (hv : SlotHavoc E f inh w w') :
    LowEq S.hasHeap w w' := by
  refine Havoc.lowEq (fun hh r hr => ?_) hv
  rcases List.mem_append.mp hr with hr | hr
  · exact Or.inl (hRs.lo60 hh r hr)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact Or.inr (hRs.slots x hx)

theorem LowEq.fpWord {w w' : World} (h : LowEq true w w') : fpWord w'.memory = fpWord w.memory :=
  fpWord_congr fun k hk => h.2 rfl (64 + k) (by omega) (by omega)

/-- The worlds agree but for the memory at `0x40` and above: what the word terminators read. -/
def LowEqT (w₁ w₂ : World) : Prop :=
  { w₂ with memory := w₁.memory } = w₁ ∧ ∀ b, b < 0x40 → byteAt w₂.memory b = byteAt w₁.memory b

/-- A havoc of ranges at or above `0x40` leaves the world as it was below it. -/
theorem Havoc.lowEqT {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World}
    (hR : ∀ r ∈ Rs, 0x40 ≤ r.1) (hv : Havoc Rs inh w w') : LowEqT w w' := by
  refine ⟨?_, fun b hb => ?_⟩
  · have := congrArg (fun x : World => { x with memory := w.memory }) hv.1
    exact this
  · by_contra hne
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 b hne
    have := hR r hr
    omega

/-! ## The statements that read below `0x60` and change nothing -/

/-- Statements of a template that run the same at every world that agrees on the free-pointer word
    where there is a heap (`h`: a read of it is a heap template's), and end in the world they start
    in. -/
inductive LowRO (h : Bool) : Stmt → Prop
  | pure {s : Stmt} : s.inst.pure = true → LowRO h s
  | calldataSize {ds : List (Nat × Ty)} : LowRO h ⟨ds, .evm .calldataSize []⟩
  | mload64 {ds : List (Nat × Ty)} : h = true → LowRO h ⟨ds, .evm .mload [imm 64]⟩

theorem LowRO.slotWrite {h : Bool} {s : Stmt} (hs : LowRO h s) : s.slotWrite = false := by
  cases hs with
  | pure hp => exact Stmt.slotWrite_pure hp
  | calldataSize => rfl
  | mload64 => rfl

theorem LowRO.slAfter {h : Bool} {ks : List Stmt} (hs : ∀ s ∈ ks, LowRO h s) (sl : Bool) :
    slAfter sl ks = sl := by
  have : ks.any Stmt.slotWrite = false :=
    List.any_eq_false.mpr fun s h' => by rw [(hs s h').slotWrite]; exact Bool.false_ne_true
  rw [Fe.Sonatina.slAfter, this, Bool.not_false, Bool.and_true]

theorem LowRO.noCall {h : Bool} {s : Stmt} (hs : LowRO h s) : ∀ g args, s.inst ≠ .call g args := by
  intro g args e
  cases hs with
  | pure hp => rw [e] at hp; simp [Inst.pure] at hp
  | calldataSize => cases e
  | mload64 => cases e

theorem LowRO.run {c : Ctx} {I : ExecutionEnv} {h : Bool} {s : Stmt} (hs : LowRO h s) (env : Env) :
    (∀ w e, (runInst c env s.inst).exec I w ≠ some (.error e)) ∧
    (∀ w w₂ vals, LowEq h w w₂ → (runInst c env s.inst).exec I w = some (.ok (vals, w)) →
      (runInst c env s.inst).exec I w₂ = some (.ok (vals, w₂))) ∧
    (∀ w vals w', (runInst c env s.inst).exec I w = some (.ok (vals, w')) → w' = w) := by
  cases hs with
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
  | mload64 hh =>
    have hm : mval env (imm 64) = some 64 := by simp [mval, imm]
    have hW : 64 < W := by unfold W; norm_num
    refine ⟨fun w e h => ?_, fun w w₂ vals hle h => ?_, fun w vals w' h => ?_⟩
    · rw [run_mload c I w hm hW] at h; cases h
    · rw [run_mload c I w hm hW] at h
      rw [run_mload c I w₂ hm hW]
      subst hh
      have hv := hle.fpWord
      unfold fpWord at hv
      rw [hv, (Prod.mk.inj (Except.ok.inj (Option.some.inj h))).1]
    · rw [run_mload c I w hm hW] at h
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm

/-- A run of `LowRO` statements ends in the world it started in, and runs the same at the
    worlds that agree on the free-pointer word. -/
theorem runBodyO_lowRO (o : Oracle) (c : Ctx) (I : ExecutionEnv) {h : Bool} :
    ∀ (ks : List Stmt) (env env' : Env) (w w₂ : World), (∀ s ∈ ks, LowRO h s) → LowEq h w w₂ →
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

/-- A derivation over `LowRO` statements and then more is a slot havoc, the statements' run from
    the world it ends in, and a derivation over the rest from there. -/
theorem ExecSpBody.low_prefix {S : SecFacts} {E : SpEnv} {Cl : SpCallRel} (o : Oracle) {f : String}
    {inh : List Nat} (hRs : ResOk S (E.Res f) (E.Slots f)) :
    ∀ (sl : Bool) (ks os : List Stmt) (env : Env) (w : World)
      (out : Except (Exit World) (Env × World)),
      (∀ s ∈ ks, LowRO S.hasHeap s) → ExecSpBody E Cl f inh sl env (ks ++ os) w out →
      ∃ w₁ env₁, SlotHavoc E f inh w w₁ ∧
        (runBodyO o E.c env ks).exec E.I w₁ = some (.ok (env₁, w₁)) ∧
        ExecSpBody E Cl f inh sl env₁ os w₁ out
  | _, [], os, env, w, out, _, D =>
    ⟨w, env, Havoc.refl _ _ _, by simp [runBodyO, Fe.M.exec_pure], D⟩
  | sl, s :: ks, os, env, w, out, hp, D => by
    have hs := hp s (List.mem_cons_self ..)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, hsv, -, D'⟩ | ⟨e, hr, -⟩ |
      ⟨vals, w', hr, hnk, -⟩
    · rw [hs.slotWrite, Bool.not_false, Bool.and_true] at D'
      obtain rfl := (hs.run (c := E.c) (I := E.I) env).2.2 w1 vals w' hr
      obtain ⟨hbw, hbx⟩ := bind_world hb
      obtain ⟨w₃, env₃, hv', hrun', D''⟩ := ExecSpBody.low_prefix o hRs sl ks os env' w'' out
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
      have hv' := hsv.trans hv'
      refine ⟨w₃, env₃, hv.slot.trans hv', ?_, D''⟩
      have hle := SlotHavoc.lowEq hRs hv'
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
    `LowRO`, or one statement `m` between `LowRO` ones (`h`: the section has a heap). -/
def TemplShape (h : Bool) (c : Ctx) (I : ExecutionEnv) (pre : List Stmt) : Prop :=
  (∀ s ∈ pre, LowRO h s) ∨
  ∃ pre₁ m pre₂, pre = pre₁ ++ m :: pre₂ ∧ (∀ s ∈ pre₁, LowRO h s) ∧ (∀ s ∈ pre₂, LowRO h s) ∧
    (∀ g args, m.inst ≠ .call g args) ∧ MidOk c I m pre₂

/-- One EVM operation that binds as many results as it has. -/
theorem shape_evm1 {hh : Bool} {c : Ctx} {I : ExecutionEnv} {ds : List (Nat × Ty)} {op : EvmOp}
    {args : List Operand} {nA : Nat} (h : op.arity = some (nA, ds.length)) :
    TemplShape hh c I [⟨ds, .evm op args⟩] :=
  Or.inr ⟨[], ⟨ds, .evm op args⟩, [], rfl, by simp, by simp, fun _ _ e => Inst.noConfusion e,
    Or.inr ⟨rfl, ds, op, args, nA, rfl, h⟩⟩

/-- The machine run of a template from its first world, and the havocs of a derivation over it
    and the statements after it: a havoc, the template's run at the world it ends in, and a
    havoc and the derivation over the rest; or the run ends in an exit; or a statement changes the
    reserve. -/
theorem ExecSpBody.sandwich {S : SecFacts} {E : SpEnv} {Cl : SpCallRel} (o : Oracle) {f : String}
    {inh : List Nat} (hRs : ResOk S (E.Res f) (E.Slots f)) {sl : Bool} {pre rest : List Stmt}
    {env : Env} {w : World} {out : Except (Exit World) (Env × World)}
    (hsh : TemplShape S.hasHeap E.c E.I pre)
    (D : ExecSpBody E Cl f inh sl env (pre ++ rest) w out) :
    ∃ w₁, SlotHavoc E f inh w w₁ ∧
      ((∃ env₂ w₂ w₃, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          SlotHavoc E f inh w₂ w₃ ∧ ExecSpBody E Cl f inh (slAfter sl pre) env₂ rest w₃ out) ∨
        (∃ e, (runBodyO o E.c env pre).exec E.I w₁ = some (.error e) ∧ out = .error e) ∨
        (∃ env₂ w₂ s, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          ¬ Kept (KeptBy E f inh s) w₁ w₂ ∧ out = .error (.panic spillClobbered))) := by
  rcases hsh with hall | ⟨pre₁, m, pre₂, rfl, h1, h2, hnc, hmid⟩
  · obtain ⟨w₁, env₁, hv, hrun, D'⟩ := ExecSpBody.low_prefix o hRs sl pre rest env w out hall D
    exact ⟨w₁, hv, Or.inl ⟨env₁, w₁, w₁, hrun, Havoc.refl _ _ _, by rwa [LowRO.slAfter hall]⟩⟩
  · have D0 : ExecSpBody E Cl f inh sl env (pre₁ ++ (m :: (pre₂ ++ rest))) w out := by
      simpa only [List.append_assoc, List.cons_append] using D
    have hsa : slAfter sl (pre₁ ++ m :: pre₂) = (sl && !m.slotWrite) := by
      rw [slAfter_append, LowRO.slAfter h1, slAfter_cons, LowRO.slAfter h2]
    obtain ⟨W, env₁, hvW, hrun₁, D₁⟩ := ExecSpBody.low_prefix o hRs sl pre₁ _ env w out h1 D0
    obtain ⟨w₃, hv₃, hcase⟩ := ExecSpBody.cons_nc D₁ hnc
    have hrun₁' := runBodyO_lowRO o E.c E.I pre₁ env env₁ W w₃ h1
      (SlotHavoc.lowEq hRs hv₃.slot) hrun₁
    refine ⟨w₃, hvW.trans hv₃.slot, ?_⟩
    have hT : (runBodyO o E.c env (pre₁ ++ m :: pre₂)).exec E.I w₃ =
        ((runInst E.c env₁ m.inst) >>= fun vals => bind env₁ m.dsts vals >>= fun e' =>
          runBodyO o E.c e' pre₂).exec E.I w₃ := by
      rw [runBodyO_append, exec_bind_ok hrun₁']
      simp only [runBodyO, runStmtO_inst hnc]
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, hsv, -, D'⟩ | ⟨e, hr, rfl⟩ |
      ⟨vals, w', hr, hnk, rfl⟩
    · obtain ⟨-, hbx⟩ := bind_world hb
      obtain ⟨w₄, env₄, hv₄, hrun₂, D''⟩ := ExecSpBody.low_prefix o hRs _ pre₂ rest env' w'' out
        h2 D'
      have hv₄ := hsv.trans hv₄
      have hrun₂' := runBodyO_lowRO o E.c E.I pre₂ env' env₄ w₄ w' h2
        (SlotHavoc.lowEq hRs hv₄).symm hrun₂
      refine Or.inl ⟨env₄, w', w₄, ?_, hv₄, by rw [hsa]; exact D''⟩
      rw [hT, exec_bind_ok hr, exec_bind_ok hb]
      exact hrun₂'
    · exact Or.inr (Or.inl ⟨e, by rw [hT]; exact exec_bind_error hr, rfl⟩)
    · rcases hmid with hkeep | ⟨hp2, ds, op, args, nA, hm, har⟩
      · exact absurd (fun b _ => by simp only [byteAt, hkeep env₁ w₃ vals w' hr]) hnk
      · subst hp2
        subst hm
        have hl : ds.length = vals.length := (runInst_evm_len har hr).symm
        refine Or.inr (Or.inr ⟨(ds.zip vals).foldl bindStep env₁, w', _, ?_, hnk, rfl⟩)
        rw [hT, exec_bind_ok hr, exec_bind_ok (bind_exec_of (env := env₁) (I := E.I) (w := w') hl)]
        simp [runBodyO, Fe.M.exec_pure]

/-! ## Statements below `0x60`: the stores of a revert -/

theorem evalWord_cases (env : Env) (o : Operand) :
    (∃ x, evalWord env o = pure x) ∨ evalWord env o = stuck := by
  have h : evalWord env o = lift (intVal env o) >>= fun p => pure (UInt256.ofNat p.2) := by
    simp only [evalWord, evalInt_eq]
  rw [h, lift_bind]
  rcases intVal env o with _ | p
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

theorem mstore_exec {c : Ctx} {env : Env} {a v : Operand} {x y : UInt256}
    (hx : evalWord env a = pure x) (hy : evalWord env v = pure y) (I : ExecutionEnv) (w : World) :
    (runInst c env (.evm .mstore [a, v])).exec I w = some (.ok ([],
      { w with memory := y.toByteArray.write 0 w.memory x.toNat 32 })) := by
  simp [runInst, EvmOp.run, Fe.EVM.mstore, hx, hy]

theorem mstore_inv {c : Ctx} {env : Env} {a v : Operand} {I : ExecutionEnv} {w w' : World}
    {vals : List Val} (h : (runInst c env (.evm .mstore [a, v])).exec I w = some (.ok (vals, w'))) :
    ∃ x y, evalWord env a = pure x ∧ evalWord env v = pure y ∧ vals = [] ∧
      w' = { w with memory := y.toByteArray.write 0 w.memory x.toNat 32 } := by
  rcases evalWord_cases env a with ⟨x, hx⟩ | hx
  · rcases evalWord_cases env v with ⟨y, hy⟩ | hy
    · refine ⟨x, y, hx, hy, ?_⟩
      rw [mstore_exec hx hy] at h
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · simp [runInst, EvmOp.run, hx, hy, stuck] at h
  · simp [runInst, EvmOp.run, hx, stuck] at h

theorem Havoc.symm {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World}
    (h : Havoc Rs inh w w') : Havoc Rs inh w' w :=
  ⟨by have := congrArg (fun x : World => { x with memory := w.memory }) h.1; exact this.symm,
    fun b hb => h.2 b fun e => hb e.symm⟩

/-- The statements of a revert: `LowRO` ones and the stores below `0x60`. -/
inductive LowStmt (h : Bool) : Stmt → Prop
  | ro {s : Stmt} : LowRO h s → LowStmt h s
  | store {ds : List (Nat × Ty)} {a : Nat} {v : Operand} :
      a + 32 ≤ 0x40 → LowStmt h ⟨ds, .evm .mstore [imm a, v]⟩

theorem LowStmt.noCall {h : Bool} {s : Stmt} (hs : LowStmt h s) :
    ∀ g args, s.inst ≠ .call g args := by
  intro g args e
  cases hs with
  | ro h => exact h.noCall g args e
  | store => cases e

/-- A store of such statements is below `0x40`. -/
theorem LowStmt.store_lt {h : Bool} {ds : List (Nat × Ty)} {a : Nat} {v : Operand}
    (hs : LowStmt h ⟨ds, .evm .mstore [imm a, v]⟩) : a + 32 ≤ 0x40 := by
  cases hs with
  | ro h => cases h with
    | pure hp => simp [Inst.pure] at hp
  | store h => exact h

/-- A store below `0x40` writes no byte at or above it. -/
theorem LowStmt.kept {c : Ctx} {I : ExecutionEnv} {h : Bool} {s : Stmt} (hs : LowStmt h s)
    (env : Env) {w w' : World} {vals : List Val}
    (hr : (runInst c env s.inst).exec I w = some (.ok (vals, w'))) :
    ∀ b, 0x40 ≤ b → byteAt w'.memory b = byteAt w.memory b := by
  intro b hb
  cases hs with
  | ro h => rw [(h.run env).2.2 w vals w' hr]
  | @store ds a v hlt =>
    obtain ⟨x, y, hx, -, -, rfl⟩ := mstore_inv hr
    have h1 := hx.symm.trans (mval_evalWord (env := env) (o := imm a) (m := a) (by simp [imm, mval]))
    have h2 := congrArg (fun m : FeM UInt256 => m.exec I w) h1
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, and_true] at h2
    have hxn : x.toNat = a := by rw [h2]; exact toNat_ofNat_lt (by unfold W; omega)
    show mem _ b = mem w.memory b
    rw [mem_write, hxn, if_neg (by omega)]

/-- Such a statement never ends in an exit. -/
theorem LowStmt.noErr {c : Ctx} {I : ExecutionEnv} {h : Bool} {s : Stmt} (hs : LowStmt h s)
    (env : Env) : ∀ w e, (runInst c env s.inst).exec I w ≠ some (.error e) := by
  cases hs with
  | ro h => exact (h.run env).1
  | @store ds a v hlt =>
    intro w e he
    rcases evalWord_cases env (imm a) with ⟨x, hx⟩ | hx
    · rcases evalWord_cases env v with ⟨y, hy⟩ | hy
      · rw [mstore_exec hx hy] at he; cases he
      · simp [runInst, EvmOp.run, hx, hy, stuck] at he
    · simp [runInst, EvmOp.run, hx, stuck] at he

/-- Such a statement run at a world a havoc away runs the same: the worlds are a havoc apart. -/
theorem LowStmt.comm {c : Ctx} {I : ExecutionEnv} {hh : Bool} {Rs : List (Nat × Nat)}
    {inh : List Nat} {s : Stmt}
    (hR' : hh = true → ∀ r ∈ Rs, 0x60 ≤ r.1 ∨ r.2 ≤ 0x40) (h : LowStmt hh s) (env : Env)
    {a b : World} (hv : Havoc Rs inh a b) {vals : List Val} {b' : World}
    (hb : (runInst c env s.inst).exec I b = some (.ok (vals, b'))) :
    ∃ a', (runInst c env s.inst).exec I a = some (.ok (vals, a')) ∧ Havoc Rs inh a' b' := by
  cases h with
  | ro h =>
    have hw := (h.run env).2.2 b vals b' hb
    subst hw
    exact ⟨a, (h.run env).2.1 b' a vals (Havoc.lowEq hR' (Havoc.symm hv)) hb, hv⟩
  | @store ds a₀ v hlt =>
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ := mstore_inv hb
    refine ⟨_, mstore_exec hx hy I a, ?_, fun i hi => ?_⟩
    · have e : ∀ m, ({ b with memory := m } : World) = { a with memory := m } := fun m => by
        have := congrArg (fun x : World => { x with memory := m }) hv.1
        exact this
      rw [e]
    · have hi' : mem (y.toByteArray.write 0 b.memory x.toNat 32) i ≠
          mem (y.toByteArray.write 0 a.memory x.toNat 32) i := hi
      rw [mem_write, mem_write] at hi'
      by_cases hw : x.toNat ≤ i ∧ i < x.toNat + 32
      · rw [if_pos hw, if_pos hw] at hi'; exact absurd rfl hi'
      · rw [if_neg hw, if_neg hw] at hi'; exact hv.2 i hi'

theorem runBodyO_low_comm (o : Oracle) (c : Ctx) (I : ExecutionEnv) {hh : Bool}
    {Rs : List (Nat × Nat)} {inh : List Nat}
    (hR' : hh = true → ∀ r ∈ Rs, 0x60 ≤ r.1 ∨ r.2 ≤ 0x40) :
    ∀ (ks : List Stmt) (env env₂ : Env) (a b b₂ : World), (∀ s ∈ ks, LowStmt hh s) →
      Havoc Rs inh a b → (runBodyO o c env ks).exec I b = some (.ok (env₂, b₂)) →
      ∃ a₂, (runBodyO o c env ks).exec I a = some (.ok (env₂, a₂)) ∧ Havoc Rs inh a₂ b₂
  | [], env, env₂, a, b, b₂, _, hv, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, by simp [runBodyO, Fe.M.exec_pure], hv⟩
  | s :: ks, env, env₂, a, b, b₂, hp, hv, h => by
    have hs := hp s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind] at h
    rcases hx : (runInst c env s.inst).exec I b with _ | (_ | ⟨vals, b₁⟩)
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
    rw [hx] at h
    dsimp only at h
    obtain ⟨a₁, ha₁, hv₁⟩ := hs.comm hR' env hv hx
    rcases hy : (bind env s.dsts vals).exec I b₁ with _ | (_ | ⟨e₁, b₃⟩)
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
    rw [hy] at h
    dsimp only at h
    obtain ⟨rfl, hbw⟩ := bind_world hy
    obtain ⟨a₂, ha₂, hv₂⟩ := runBodyO_low_comm o c I hR' ks e₁ env₂ a₁ b₃ b₂
      (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) hv₁ h
    refine ⟨a₂, ?_, hv₂⟩
    simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind]
    rw [ha₁]
    dsimp only
    rw [hbw a₁]
    exact ha₂

/-- The run of such statements from a world where no slot havoc may come is the derivation's,
    with a havoc of the reserve after. -/
theorem ExecSpBody.low_run_res {S : SecFacts} {E : SpEnv} {Cl : SpCallRel} (o : Oracle)
    {f : String} {inh : List Nat} (hRs : ResOk S (E.Res f) (E.Slots f)) :
    ∀ (ks : List Stmt) (env : Env) (w : World) (env₂ : Env) (w₂ : World),
      (∀ s ∈ ks, LowStmt S.hasHeap s) → ExecSpBody E Cl f inh false env ks w (.ok (env₂, w₂)) →
      ∃ W₂, (runBodyO o E.c env ks).exec E.I w = some (.ok (env₂, W₂)) ∧
        Havoc (E.Res f) inh W₂ w₂
  | [], env, w, env₂, w₂, _, D => by
    obtain ⟨w1, hv, ho⟩ := ExecSpBody.nil_inv D
    simp only [Except.ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨w, by simp [runBodyO, Fe.M.exec_pure], hv⟩
  | s :: ks, env, w, env₂, w₂, hp, D => by
    have hs := hp s (List.mem_cons_self ..)
    have hR' : S.hasHeap = true → ∀ r ∈ E.Res f, 0x60 ≤ r.1 ∨ r.2 ≤ 0x40 :=
      fun hh r hr => Or.inl (hRs.lo60 hh r hr)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, -, hsl, D'⟩ | ⟨e, hr, he⟩ |
      ⟨vals, w', hr, hnk, he⟩
    · rw [hsl (Bool.false_and _)] at D'
      obtain ⟨W₂', hrun', hv'⟩ := ExecSpBody.low_run_res o hRs ks env' w' env₂ w₂
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) (by simpa using D')
      obtain ⟨a', ha', hva⟩ := hs.comm hR' env hv hr
      obtain ⟨-, hbx⟩ := bind_world hb
      obtain ⟨W₂, hrun, hvW⟩ := runBodyO_low_comm o E.c E.I hR' ks env' env₂ a' w' W₂'
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) hva hrun'
      refine ⟨W₂, ?_, hvW.trans hv'⟩
      simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind]
      rw [ha']
      dsimp only
      rw [(bind_world hb).2 a']
      exact hrun
    · exact absurd hr (hs.noErr env w1 e)
    · cases he

/-- The run of such statements from a world is the derivation's: a slot havoc before (the slot
    havocs come before the first store, which writes below `0x40`, and the statements before it
    read no slot), the run, and a havoc of the reserve after. -/
theorem ExecSpBody.low_run {S : SecFacts} {E : SpEnv} {Cl : SpCallRel} (o : Oracle) {f : String}
    {inh : List Nat} (hRs : ResOk S (E.Res f) (E.Slots f)) :
    ∀ (sl : Bool) (ks : List Stmt) (env : Env) (w : World) (env₂ : Env) (w₂ : World),
      (∀ s ∈ ks, LowStmt S.hasHeap s) → ExecSpBody E Cl f inh sl env ks w (.ok (env₂, w₂)) →
      ∃ W₀ W₂, SlotHavoc E f inh w W₀ ∧
        (runBodyO o E.c env ks).exec E.I W₀ = some (.ok (env₂, W₂)) ∧ Havoc (E.Res f) inh W₂ w₂
  | false, ks, env, w, env₂, w₂, hp, D => by
    obtain ⟨W₂, hrun, hv⟩ := ExecSpBody.low_run_res o hRs ks env w env₂ w₂ hp D
    exact ⟨w, W₂, Havoc.refl _ _ _, hrun, hv⟩
  | true, [], env, w, env₂, w₂, _, D => by
    obtain ⟨w1, hv, ho⟩ := ExecSpBody.nil_inv D
    simp only [Except.ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨w, w, Havoc.refl _ _ _, by simp [runBodyO, Fe.M.exec_pure], hv⟩
  | true, s :: ks, env, w, env₂, w₂, hp, D => by
    have hs := hp s (List.mem_cons_self ..)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, hsv, hsl, D'⟩ | ⟨e, hr, he⟩ |
      ⟨vals, w', hr, hnk, he⟩
    · obtain ⟨-, hbx⟩ := bind_world hb
      cases hs with
      | ro h =>
        -- A statement that reads no slot: its havocs move before it.
        obtain rfl := (h.run (c := E.c) (I := E.I) env).2.2 w1 vals w' hr
        rw [h.slotWrite, Bool.not_false, Bool.and_true] at D'
        obtain ⟨W₀, W₂, hv₀, hrun, hv₂⟩ := ExecSpBody.low_run o hRs true ks env' w'' env₂ w₂
          (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
        have hv₀' := hsv.trans hv₀
        refine ⟨W₀, W₂, hv.slot.trans hv₀', ?_, hv₂⟩
        simp only [runBodyO, runStmtO_inst h.noCall, Fe.M.exec_bind]
        rw [(h.run (c := E.c) (I := E.I) env).2.1 _ W₀ vals (SlotHavoc.lowEq hRs hv₀') hr]
        dsimp only
        rw [hbx W₀]
        exact hrun
      | @store ds a v hlt =>
        -- The first store: no slot havoc after it.
        have hsw : Stmt.slotWrite ⟨ds, .evm .mstore [imm a, v]⟩ = true := by
          simp [Stmt.slotWrite, Inst.memDest, EvmOp.destArg, imm]; omega
        rw [hsw] at hsl D'
        rw [hsl rfl] at D'
        obtain ⟨W₂, hrun, hv₂⟩ := ExecSpBody.low_run_res o hRs ks env' w' env₂ w₂
          (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) (by simpa using D')
        refine ⟨w1, W₂, hv.slot, ?_, hv₂⟩
        simp only [runBodyO, runStmtO_inst (LowStmt.store (h := S.hasHeap) hlt).noCall,
          Fe.M.exec_bind]
        rw [hr]
        dsimp only
        rw [hb]
        exact hrun
    · exact absurd hr (hs.noErr env w1 e)
    · cases he

/-- Such statements whose stores miss the protected words do not end in an exit. -/
theorem ExecSpBody.low_noErr {S : SecFacts} {E : SpEnv} {Cl : SpCallRel} {f : String}
    {inh : List Nat} (hRs : ResOk S (E.Res f) (E.Slots f)) :
    ∀ (sl : Bool) (ks : List Stmt) (env : Env) (w : World) (e : Exit World),
      (∀ s ∈ ks, LowStmt S.hasHeap s) →
      (∀ s ∈ ks, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ → ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x) →
      ExecSpBody E Cl f inh sl env ks w (.error e) → False
  | _, [], env, w, e, _, _, D => by
    obtain ⟨w1, hv, ho⟩ := ExecSpBody.nil_inv D
    cases ho
  | _, s :: ks, env, w, e, hp, hst, D => by
    have hs := hp s (List.mem_cons_self ..)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, -, -, D'⟩ | ⟨e', hr, he⟩ |
      ⟨vals, w', hr, hnk, he⟩
    · exact ExecSpBody.low_noErr hRs _ ks env' w'' e
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' => hst s' (List.mem_cons_of_mem _ hs')) D'
    · exact hs.noErr env w1 e' hr
    · apply hnk
      intro b hb
      cases hs with
      | ro h => rw [(h.run env).2.2 w1 vals w' hr]
      | @store ds a v hlt =>
        obtain ⟨x, y, hx, -, -, rfl⟩ := mstore_inv hr
        have h1 := hx.symm.trans (mval_evalWord (env := env) (o := imm a) (m := a)
          (by simp [imm, mval]))
        have h2 := congrArg (fun m : FeM UInt256 => m.exec E.I w1) h1
        simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq,
          and_true] at h2
        have hxn : x.toNat = a := by rw [h2]; exact toNat_ofNat_lt (by unfold W; omega)
        show mem _ b = mem w1.memory b
        rw [mem_write, hxn]
        split
        swap
        · rfl
        next hin =>
        exfalso
        obtain ⟨hb1, hb2⟩ := hin
        rcases hb with ⟨y', hy, h3, h4⟩ | ⟨r, hr', h3, h4⟩ | ⟨hsw, -⟩
        · rcases hst _ (List.mem_cons_self ..) ds a v rfl y' hy with h5 | h5 <;> omega
        · have := hRs.lo40 r hr'; omega
        · simp [Stmt.slotWrite, Inst.memDest, EvmOp.destArg, imm] at hsw; omega

/-- The stores before a block's word terminator lie in a range of the function's footprint, or
    the section has no fixed slot and every reserve at or above `0x40`. -/
def StoresOk (E : SpEnv) (fn : Fn) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
    ∀ s ∈ ms, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ →
      (∃ r ∈ fn.F.fpf, r.1 ≤ a ∧ a + 32 ≤ r.2) ∨ ∀ n, E.Slots n = [] ∧ ∀ r ∈ E.Res n, 0x40 ≤ r.1

/-- Such stores miss the words the function's callers protect. -/
theorem StoresOk.inh {S : SecFacts} {E : SpEnv} {fn : Fn} (h : StoresOk E fn) {inh : List Nat}
    {g : Ghost} {hst : H.State} (hP : InhOk S E fn.F.fpf inh g hst) {b : HBlock}
    (hb : b ∈ fn.f.blocks) {mb : Nat} {ms : List Stmt} {cs : List Nat}
    (hp : fn.pos b b.body.length = some (mb, ms, cs)) (hlow : ∀ s ∈ ms, LowStmt S.hasHeap s) :
    ∀ s ∈ ms, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ → ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x := by
  intro s hs ds a v he x hx
  have hlt := LowStmt.store_lt (he ▸ hlow s hs)
  rcases h b hb mb ms cs hp s hs ds a v he with ⟨r, hr, h1, h2⟩ | hno
  · have := hP.inh_fp x hx r hr; omega
  · rcases hP.inh_res x hx with ⟨n, r, hr, h1, h2⟩ | ⟨n, hn⟩
    · have := (hno n).2 r hr; omega
    · rw [(hno n).1] at hn; cases hn

/-- The run of the terminator `evm_revert 0 36`. -/
theorem exec_revert036 (env : Env) (I : ExecutionEnv) (w : World) :
    (runTerm env (.evmRevert (imm 0) (imm 36))).exec I w =
      some (.error (.revert (w.memory.readWithPadding 0 36))) := by
  have hi : ∀ n, evalWord env (imm n) = pure (UInt256.ofNat n) :=
    fun n => mval_evalWord (by simp [imm, mval])
  have h0' : (UInt256.ofNat 0).toNat = 0 := toNat_ofNat_lt (by unfold W; norm_num)
  have h36' : (UInt256.ofNat 36).toNat = 36 := toNat_ofNat_lt (by unfold W; norm_num)
  simp [runTerm, hi, revertData, Fe.M.revert, h0', h36', -Nat.reducePow]

/-- The revert reads only below `0x40`. -/
theorem revert036_lowEq {env : Env} {I : ExecutionEnv} {W w' : World} (h : LowEqT W w')
    {X : Except (Exit World) (Next × World)}
    (hx : (runTerm env (.evmRevert (imm 0) (imm 36))).exec I w' = some X) :
    (runTerm env (.evmRevert (imm 0) (imm 36))).exec I W = some X := by
  rw [exec_revert036] at hx ⊢
  have : w'.memory.readWithPadding 0 36 = W.memory.readWithPadding 0 36 :=
    Check.readWithPadding_congr (fun i hi => h.2 (0 + i) (by omega))
  rw [← this]; exact hx

/-- The run of the terminator `evm_revert 0 32` (`evm_revert_bare_word`'s expansion). -/
theorem exec_revert032 (env : Env) (I : ExecutionEnv) (w : World) :
    (runTerm env (.evmRevert (imm 0) (imm 32))).exec I w =
      some (.error (.revert (w.memory.readWithPadding 0 32))) := by
  have hi : ∀ n, evalWord env (imm n) = pure (UInt256.ofNat n) :=
    fun n => mval_evalWord (by simp [imm, mval])
  have h0' : (UInt256.ofNat 0).toNat = 0 := toNat_ofNat_lt (by unfold W; norm_num)
  have h32' : (UInt256.ofNat 32).toNat = 32 := toNat_ofNat_lt (by unfold W; norm_num)
  simp [runTerm, hi, revertData, Fe.M.revert, h0', h32', -Nat.reducePow]

/-- The run of the terminator `evm_return 0 32` (`evm_return_word`'s expansion): it stops with the memory it reads. -/
theorem exec_return032 (env : Env) (I : ExecutionEnv) (w : World) :
    (runTerm env (.evmReturn (imm 0) (imm 32))).exec I w =
      some (.error (.stop (w.memory.readWithPadding 0 32) w)) := by
  have hi : ∀ n, evalWord env (imm n) = pure (UInt256.ofNat n) :=
    fun n => mval_evalWord (by simp [imm, mval])
  have h0' : (UInt256.ofNat 0).toNat = 0 := toNat_ofNat_lt (by unfold W; norm_num)
  have h32' : (UInt256.ofNat 32).toNat = 32 := toNat_ofNat_lt (by unfold W; norm_num)
  simp [runTerm, hi, returnData, Fe.M.stop, h0', h32', -Nat.reducePow]

/-- The three terminators that follow a block's stores at the end of a section with spill reserves: the revert
    of `[0, 36)` (`evm_revert_word`), the return and the revert of `[0, 32)` (`evm_return_word` and
    `evm_revert_bare_word`). -/
def LowTerm (t : Term) : Prop :=
  t = .evmRevert (imm 0) (imm 36) ∨ t = returnWordTerm ∨ t = revertBareWordTerm

/-- Such a terminator reads memory. -/
theorem LowTerm.memFree {t : Term} (h : LowTerm t) : t.memFree = false := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Such a terminator ends the run, in an exit, at any world. -/
theorem lowTerm_exec {t : Term} (h : LowTerm t) (env : Env) (I : ExecutionEnv) (w : World) :
    ∃ e, (runTerm env t).exec I w = some (.error e) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨_, exec_revert036 env I w⟩
  · exact ⟨_, exec_return032 env I w⟩
  · exact ⟨_, exec_revert032 env I w⟩

end Fe.Sonatina.Stage3.Place
