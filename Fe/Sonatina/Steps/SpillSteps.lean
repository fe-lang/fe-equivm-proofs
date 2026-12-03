import Fe.Sonatina.SpillExec
import Fe.Sonatina.Steps.Run
import Fe.Sonatina.Quiet
import Fe.Sonatina.Steps.CoalesceSound

/-!
# Link 4 on `ExecSp`: the machine pipeline's steps preserve runs with spills

`ExecSp` (`SpillExec.lean`) runs the machine IR with arbitrary writes in each function's spill
reserve between statements.  A step of the machine pipeline changes some functions of a module
(`Steps/Validate.lean`); here, for the step kinds the spill route handles (`edge_split` and
`coalesce_copies`), a run of the output module is matched by a run of the input module: the same
result, in worlds that agree up to the memory's length (`WRel`), or the panic `spillClobbered`
(the input's statements may change a protected byte where the output's one `mcopy` does not).

- Worlds: a havoc of one world is a havoc of a related one, and a related world keeps the bytes a
  statement keeps.
- `SimSp`: the schema, as `Sim` (`Steps/Sim.lean`) is for runs by an oracle: from related states, one
  output block ends as the input's run does, or reaches a state related to one the input's run
  reaches, and a derivation from there is a derivation from the start (`SimSp.lift`).
- Functions a step leaves alone: `SimSp.refl`.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

/-! ## Related worlds -/

theorem byteAt_wrel {w' w : World} (h : WRel w' w) (b : Nat) :
    byteAt w'.memory b = byteAt w.memory b :=
  memEq_iff_getD.mp h.memory b

/-- A havoc of a world is the havoc of a related world to a related world. -/
theorem WRel.havoc {Rs : List (Nat × Nat)} {inh : List Nat} {w' w w1' : World} (hw : WRel w' w)
    (hv : Havoc Rs inh w' w1') : ∃ w1, Havoc Rs inh w w1 ∧ WRel w1' w1 := by
  refine ⟨{ w with memory := w1'.memory }, ⟨rfl, fun b hb => hv.2 b ?_⟩,
    ⟨?_, ?_, MemEq.refl _, ?_, ?_, ?_⟩⟩
  · rwa [byteAt_wrel hw b]
  · exact (congrArg World.accounts hv.1).trans hw.accounts
  · exact (congrArg World.logs hv.1).trans hw.logs
  · exact (congrArg World.returnData hv.1).trans hw.returnData
  · exact (congrArg World.feed hv.1).trans hw.feed
  · exact (congrArg World.calls hv.1).trans hw.calls

theorem Havoc.trans {Rs : List (Nat × Nat)} {inh : List Nat} {w w₁ w₂ : World}
    (h₁ : Havoc Rs inh w w₁) (h₂ : Havoc Rs inh w₁ w₂) : Havoc Rs inh w w₂ := by
  refine ⟨?_, fun b hb => ?_⟩
  · have e₂ := h₂.1
    have e₁ := h₁.1
    rw [e₂, e₁]
  · by_cases h : byteAt w₂.memory b = byteAt w₁.memory b
    · exact h₁.2 b (h ▸ hb)
    · exact h₂.2 b h

/-- A related world keeps the bytes a world keeps. -/
theorem Kept.wrel {P : Nat → Prop} {w₁' w₂' w₁ w₂ : World} (h₁ : WRel w₁' w₁) (h₂ : WRel w₂' w₂)
    (h : Kept P w₁' w₂') : Kept P w₁ w₂ := fun b hb => by
  rw [← byteAt_wrel h₂, ← byteAt_wrel h₁]; exact h b hb

theorem Kept.wrel_not {P : Nat → Prop} {w₁' w₂' w₁ w₂ : World} (h₁ : WRel w₁' w₁)
    (h₂ : WRel w₂' w₂) (h : ¬ Kept P w₁' w₂') : ¬ Kept P w₁ w₂ := fun hk =>
  h (Kept.wrel h₁.symm h₂.symm hk)

/-! ## Havocs at the ends of a derivation -/

theorem ExecSpBody.havoc_end {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {env : Env}
    {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh env ss w out) :
    ∀ env' w₁ w₂, out = .ok (env', w₁) → Havoc (E.Res f) inh w₁ w₂ →
      ExecSpBody E Cl f inh env ss w (.ok (env', w₂)) :=
  match h with
  | .nil => fun _ _ _ ho hv => by
    cases ho
    exact .havoc hv .nil
  | .havoc hv0 h => fun _ _ _ ho hv => .havoc hv0 (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .step hc hr hk hb h => fun _ _ _ ho hv => .step hc hr hk hb (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .exit _ _ => fun _ _ _ ho => by cases ho
  | .clobber _ _ _ => fun _ _ _ ho => by cases ho
  | .call hi ha hws hdis hg hb h => fun _ _ _ ho hv =>
    .call hi ha hws hdis hg hb (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .callExit _ _ _ _ _ => fun _ _ _ ho => by cases ho

/-- Entering a block does not read the world. -/
theorem enter_world {env : Env} {prev : Option Nat} {b : Block} {I : ExecutionEnv} {w₁ w₂ : World}
    {e : Env} (h : (enter env prev b).exec I w₁ = some (.ok (e, w₁))) :
    (enter env prev b).exec I w₂ = some (.ok (e, w₂)) := by
  rw [enter_eq] at h ⊢
  cases hx : enterOpt env prev b with
  | none => rw [hx] at h; simp [lift, stuck] at h
  | some e' =>
    rw [hx] at h
    simp only [lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, and_true]
      at h
    simp only [lift, Fe.M.exec_pure, h]

/-- A derivation from a world is one from a world it may be havocked to. -/
theorem ExecSpBlocks.havoc_front {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w w₁ : World}
    {out : Except (Exit World) (List Val × World)} (hv : Havoc (E.Res f.name) inh w w₁)
    (h : ExecSpBlocks E Cl f inh env prev id w₁ out) : ExecSpBlocks E Cl f inh env prev id w out :=
  match h with
  | .goto hb he hbody ht h => .goto hb (enter_world he) (.havoc hv hbody) ht h
  | .done hb he hbody ht => .done hb (enter_world he) (.havoc hv hbody) ht
  | .termExit hb he hbody ht => .termExit hb (enter_world he) (.havoc hv hbody) ht
  | .bodyExit hb he hbody => .bodyExit hb (enter_world he) (.havoc hv hbody)

/-! ## Results of a run -/

/-- The input's result for the output's: the panic `spillClobbered` (an input statement changed a
    protected byte), or related. -/
def SpResV {α : Type} (R : α → α → Prop) (r' r : Except (Exit World) (α × World)) : Prop :=
  r = .error (.panic spillClobbered) ∨
    match r', r with
    | .ok (a', w'), .ok (a, w) => R a' a ∧ WRel w' w
    | .error e', .error e => ExitRel e' e
    | _, _ => False

theorem SpResV.panic {α : Type} {R : α → α → Prop} (r' : Except (Exit World) (α × World)) :
    SpResV R r' (.error (.panic spillClobbered)) := Or.inl rfl

theorem ExitRel.panic_eq {c : Nat} {e : Exit World} (h : ExitRel (.panic c) e) : e = .panic c := by
  cases e <;> simp only [ExitRel, reduceCtorEq, Exit.panic.injEq] at h <;> simp [h]

theorem SpResV.trans {α : Type} {R : α → α → Prop} (hR : ∀ a b c, R a b → R b c → R a c)
    {r'' r' r : Except (Exit World) (α × World)} (h₁ : SpResV R r'' r') (h₂ : SpResV R r' r) :
    SpResV R r'' r := by
  rcases h₂ with rfl | h₂
  · exact Or.inl rfl
  rcases h₁ with rfl | h₁
  · rcases r with e | ⟨a, w⟩
    · exact Or.inl (by rw [ExitRel.panic_eq h₂])
    · exact h₂.elim
  · right
    rcases r'' with e'' | ⟨a'', w''⟩ <;> rcases r' with e' | ⟨a', w'⟩ <;>
      rcases r with e | ⟨a, w⟩ <;> simp only at h₁ h₂ ⊢
    · exact ExitRel.trans h₁ h₂
    · exact ⟨hR _ _ _ h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-! ## Inverting a derivation -/

theorem Havoc.refl (Rs : List (Nat × Nat)) (inh : List Nat) (w : World) : Havoc Rs inh w w :=
  ⟨rfl, fun _ hb => absurd rfl hb⟩

theorem bind_exec_of {env : Env} {dsts : List (Nat × Ty)} {vals : List Val} {I : ExecutionEnv}
    {w : World} (hl : dsts.length = vals.length) :
    (bind env dsts vals).exec I w = some (.ok ((dsts.zip vals).foldl bindStep env, w)) := by
  rw [bind_ok hl]; simp [Fe.M.exec_pure]

/-- Binding values does not read the world. -/
theorem bind_world {env : Env} {dsts : List (Nat × Ty)} {vals : List Val} {I : ExecutionEnv}
    {w₁ w₁' : World} {e : Env} (h : (bind env dsts vals).exec I w₁ = some (.ok (e, w₁'))) :
    w₁' = w₁ ∧ ∀ w₂, (bind env dsts vals).exec I w₂ = some (.ok (e, w₂)) := by
  unfold bind at h ⊢
  split at h
  · next hl =>
    simp only [hl, ↓reduceIte, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq,
      Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩
  · simp [stuck] at h

theorem ExecSpBody.nil_inv' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {env : Env}
    {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh env ss w out) :
    ss = [] → ∃ w1, Havoc (E.Res f) inh w w1 ∧ out = .ok (env, w1) :=
  match D with
  | .nil => fun _ => ⟨w, Havoc.refl _ _ _, rfl⟩
  | .havoc hv h => fun hss => let ⟨w1, hv1, ho⟩ := ExecSpBody.nil_inv' h hss; ⟨w1, hv.trans hv1, ho⟩
  | .step .. => fun hss => by cases hss
  | .exit .. => fun hss => by cases hss
  | .clobber .. => fun hss => by cases hss
  | .call .. => fun hss => by cases hss
  | .callExit .. => fun hss => by cases hss

theorem ExecSpBody.nil_inv {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {env : Env}
    {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh env [] w out) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧ out = .ok (env, w1) :=
  ExecSpBody.nil_inv' D rfl

/-- The first statement of a derivation that is no call: after some havocs, it steps, exits, or
    clobbers. -/
theorem ExecSpBody.cons_nc' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {env : Env}
    {ss0 : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh env ss0 w out) {s : Stmt} {ss : List Stmt}
    (hss : ss0 = s :: ss) (hnc : ∀ g args, s.inst ≠ .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vals w' env', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w1 w' ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          ExecSpBody E Cl f inh env' ss w' out) ∨
        (∃ e, (runInst E.c env s.inst).exec E.I w1 = some (.error e) ∧ out = .error e) ∨
        (∃ vals w', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w1 w' ∧
          out = .error (.panic spillClobbered))) :=
  match D with
  | .nil => by cases hss
  | .havoc hv h =>
    let ⟨w1, hv1, hr⟩ := ExecSpBody.cons_nc' h hss hnc
    ⟨w1, hv.trans hv1, hr⟩
  | .step _ hr hk hb h => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inl ⟨_, _, _, hr, hk, hb, h⟩⟩
  | .exit _ hr => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inr (Or.inl ⟨_, hr, rfl⟩)⟩
  | .clobber _ hr hk => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inr (Or.inr ⟨_, _, hr, hk, rfl⟩)⟩
  | .call hi .. => by cases hss; exact absurd hi (hnc _ _)
  | .callExit hi .. => by cases hss; exact absurd hi (hnc _ _)

theorem ExecSpBody.cons_nc {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {env : Env}
    {s : Stmt} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh env (s :: ss) w out) (hnc : ∀ g args, s.inst ≠ .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vals w' env', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w1 w' ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          ExecSpBody E Cl f inh env' ss w' out) ∨
        (∃ e, (runInst E.c env s.inst).exec E.I w1 = some (.error e) ∧ out = .error e) ∨
        (∃ vals w', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w1 w' ∧
          out = .error (.panic spillClobbered))) :=
  ExecSpBody.cons_nc' D rfl hnc

/-- The first statement of a derivation that is a call: after some havocs, the callee runs. -/
theorem ExecSpBody.cons_call' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {ss0 : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh env ss0 w out) {s : Stmt} {ss : List Stmt} {g : String}
    {args : List Operand} (hss : ss0 = s :: ss) (hi : s.inst = .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vs vals ws w' env', (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.ok (vals, w')) ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          ExecSpBody E Cl f inh env' ss w' out) ∨
        (∃ vs ws e, (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.error e) ∧ out = .error e)) :=
  match D with
  | .nil => by cases hss
  | .havoc hv h =>
    let ⟨w1, hv1, hr⟩ := ExecSpBody.cons_call' h hss hi
    ⟨w1, hv.trans hv1, hr⟩
  | .step hc .. => by cases hss; exact absurd hi (hc _ _)
  | .exit hc .. => by cases hss; exact absurd hi (hc _ _)
  | .clobber hc .. => by cases hss; exact absurd hi (hc _ _)
  | .call hi' ha hws hdis hg hb h => by
    cases hss
    rw [hi] at hi'
    cases hi'
    exact ⟨w, Havoc.refl _ _ _, Or.inl ⟨_, _, _, _, _, ha, hws, hdis, hg, hb, h⟩⟩
  | .callExit hi' ha hws hdis hg => by
    cases hss
    rw [hi] at hi'
    cases hi'
    exact ⟨w, Havoc.refl _ _ _, Or.inr ⟨_, _, _, ha, hws, hdis, hg, rfl⟩⟩

theorem ExecSpBody.cons_call {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {s : Stmt} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)} {g : String} {args : List Operand}
    (D : ExecSpBody E Cl f inh env (s :: ss) w out) (hi : s.inst = .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vs vals ws w' env', (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.ok (vals, w')) ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          ExecSpBody E Cl f inh env' ss w' out) ∨
        (∃ vs ws e, (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.error e) ∧ out = .error e)) :=
  ExecSpBody.cons_call' D rfl hi

/-- Statements without calls, run alone, have a derivation: it ends as the run does, with the
    protected bytes and the reserve kept, or in the panic when a statement changes one. -/
theorem ExecSpBody.of_exec {E : SpEnv} (Cl : SpCallRel) (o : Oracle) {f : String} {inh : List Nat} :
    ∀ (is : List Stmt) (e : Env) (w : World) (e₂ : Env) (w₂ : World),
      (∀ s ∈ is, ∀ g args, s.inst ≠ .call g args) →
      (runBodyO o E.c e is).exec E.I w = some (.ok (e₂, w₂)) →
      ∃ out, ExecSpBody E Cl f inh e is w out ∧
        ((out = .ok (e₂, w₂) ∧ Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w w₂) ∨
          out = .error (.panic spillClobbered))
  | [], e, w, e₂, w₂, _, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, .nil, Or.inl ⟨rfl, Kept.refl _ _⟩⟩
  | s :: is, e, w, e₂, w₂, hnc, h => by
    have hnc' := hnc s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hnc', Fe.M.exec_bind] at h
    rcases hx : (runInst E.c e s.inst).exec E.I w with _ | (_ | ⟨vals, w₁⟩)
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
    rw [hx] at h
    dsimp only at h
    rcases hy : (bind e s.dsts vals).exec E.I w₁ with _ | (_ | ⟨e₁, w₃⟩)
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
    rw [hy] at h
    obtain rfl := (bind_world hy).1
    by_cases hk : Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w w₃
    · obtain ⟨out, hout, hres⟩ := ExecSpBody.of_exec Cl o is e₁ _ e₂ w₂
        (fun s' hs' => hnc s' (List.mem_cons_of_mem _ hs')) h
      refine ⟨out, .step hnc' hx hk hy hout, ?_⟩
      rcases hres with ⟨ho, hk2⟩ | ho
      · exact Or.inl ⟨ho, hk.trans hk2⟩
      · exact Or.inr ho
    · exact ⟨_, .clobber hnc' hx hk, Or.inr rfl⟩

/-- A derivation that ends in `ok` followed by one from there. -/
theorem ExecSpBody.append_ok {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {ss₁ : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D₁ : ExecSpBody E Cl f inh env ss₁ w out₁) :
    ∀ (e₂ : Env) (w₂ : World) (ss₂ : List Stmt) (out : Except (Exit World) (Env × World)),
      out₁ = .ok (e₂, w₂) → ExecSpBody E Cl f inh e₂ ss₂ w₂ out →
      ExecSpBody E Cl f inh env (ss₁ ++ ss₂) w out :=
  match D₁ with
  | .nil => fun _ _ _ _ h D₂ => by cases h; exact D₂
  | .havoc hv h => fun _ _ _ _ ho D₂ => .havoc hv (ExecSpBody.append_ok h _ _ _ _ ho D₂)
  | .step hc hr hk hb h => fun _ _ _ _ ho D₂ =>
    .step hc hr hk hb (ExecSpBody.append_ok h _ _ _ _ ho D₂)
  | .exit .. => fun _ _ _ _ h => by cases h
  | .clobber .. => fun _ _ _ _ h => by cases h
  | .call hi ha hws hdis hg hb h => fun _ _ _ _ ho D₂ =>
    .call hi ha hws hdis hg hb (ExecSpBody.append_ok h _ _ _ _ ho D₂)
  | .callExit .. => fun _ _ _ _ h => by cases h

/-- A derivation that ends in an exit ends the run of more statements. -/
theorem ExecSpBody.append_err {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {ss₁ : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D₁ : ExecSpBody E Cl f inh env ss₁ w out₁) :
    ∀ (ex : Exit World) (ss₂ : List Stmt), out₁ = .error ex →
      ExecSpBody E Cl f inh env (ss₁ ++ ss₂) w (.error ex) :=
  match D₁ with
  | .nil => fun _ _ h => by cases h
  | .havoc hv h => fun _ _ ho => .havoc hv (ExecSpBody.append_err h _ _ ho)
  | .step hc hr hk hb h => fun _ _ ho => .step hc hr hk hb (ExecSpBody.append_err h _ _ ho)
  | .exit hc hr => fun _ _ ho => by cases ho; exact .exit hc hr
  | .clobber hc hr hk => fun _ _ ho => by cases ho; exact .clobber hc hr hk
  | .call hi ha hws hdis hg hb h => fun _ _ ho =>
    .call hi ha hws hdis hg hb (ExecSpBody.append_err h _ _ ho)
  | .callExit hi ha hws hdis hg => fun _ _ ho => by cases ho; exact .callExit hi ha hws hdis hg

/-- A derivation over pure statements and then more is some havocs, the pure statements' run
    (which reads no world), and a derivation over the rest. -/
theorem ExecSpBody.pure_prefix {E : SpEnv} {Cl : SpCallRel} (o : Oracle) {f : String}
    {inh : List Nat} :
    ∀ (ks os : List Stmt) (env : Env) (w : World) (out : Except (Exit World) (Env × World)),
      (∀ s ∈ ks, s.inst.pure = true) → ExecSpBody E Cl f inh env (ks ++ os) w out →
      ∃ w1 env1, Havoc (E.Res f) inh w w1 ∧
        (∀ w₂, (runBodyO o E.c env ks).exec E.I w₂ = some (.ok (env1, w₂))) ∧
        ExecSpBody E Cl f inh env1 os w1 out
  | [], os, env, w, out, _, D =>
    ⟨w, env, Havoc.refl _ _ _, fun w₂ => by simp [runBodyO, Fe.M.exec_pure], D⟩
  | s :: ks, os, env, w, out, hp, D => by
    have hpure := hp s (List.mem_cons_self ..)
    have hnc : ∀ g args, s.inst ≠ .call g args := fun g args h => by
      rw [h] at hpure; simp [Inst.pure] at hpure
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hnc
    have hrun : runInst E.c env s.inst = lift (pureVals env s.inst) := runInst_pure _ _ _ hpure
    rcases hcase with ⟨vals, w', env', hr, hk, hb, D'⟩ | ⟨e, hr, -⟩ | ⟨vals, w', hr, hnk, -⟩
    · rw [hrun] at hr
      cases hp' : pureVals env s.inst with
      | none => simp [hp', lift, stuck] at hr
      | some v =>
        simp only [hp', lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨-, hbw⟩ := bind_world hb
        obtain ⟨w3, env3, hv', hrun', D''⟩ := ExecSpBody.pure_prefix o ks os env' _ out
          (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
        refine ⟨w3, env3, hv.trans hv', fun w₂ => ?_, D''⟩
        simp only [runBodyO, runStmtO_pure hpure, hp', lift, pure_bind, Fe.M.exec_bind,
          Fe.M.exec_pure, hbw w₂]
        exact hrun' w₂
    · rw [hrun] at hr
      cases hp' : pureVals env s.inst <;> simp [hp', lift, stuck] at hr
    · rw [hrun] at hr
      cases hp' : pureVals env s.inst with
      | none => simp [hp', lift, stuck] at hr
      | some v =>
        simp only [hp', lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact absurd (Kept.refl _ _) hnk

/-! ## The schema -/

/-- The input's run from block state `s` at `w`. -/
abbrev SpFrom (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (s : BState) (w : World) :
    Except (Exit World) (List Val × World) → Prop :=
  ExecSpBlocks E Cl f inh s.1 s.2.1 s.2.2 w

/-- What one output block's outcome must be against the input's run from `s` at `w`: the input
    panics, or ends as the block does, or reaches a state related to the block's next one, from
    which any derivation is one from `s`. -/
def SimStepSp (E : SpEnv) (Cl : SpCallRel) (f : Func) (R : BState → BState → Prop) (id' : Nat)
    (inh : List Nat) (s : BState) (w : World) (r' : Except (Exit World) (Next × World)) : Prop :=
  SpFrom E Cl f inh s w (.error (.panic spillClobbered)) ∨
    match r' with
    | .error e' => ∃ e, SpFrom E Cl f inh s w (.error e) ∧ ExitRel e' e
    | .ok (.done v, w₁') => ∃ w₁, SpFrom E Cl f inh s w (.ok (v, w₁)) ∧ WRel w₁' w₁ ∧ IntVals v
    | .ok (.goto env d, w₁') => ∃ t w₁,
        (∀ out, SpFrom E Cl f inh t w₁ out → SpFrom E Cl f inh s w out) ∧
          R (env, some id', d) t ∧ WRel w₁' w₁

/-- One block of `f` from `s` at `w` ends in `r`: its phis, its statements, its terminator. -/
def BlockStep (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (s : BState) (w : World)
    (r : Except (Exit World) (Next × World)) : Prop :=
  ∃ b env₁, f.block? s.2.2 = some b ∧ (enter s.1 s.2.1 b).exec E.I w = some (.ok (env₁, w)) ∧
    ∃ out, ExecSpBody E Cl f.name inh env₁ b.body w out ∧
      match out with
      | .error e => r = .error e
      | .ok (env₂, w₂) => (runTerm env₂ b.term).exec E.I w₂ = some r

/-- `R` is a simulation of `f` by `f'`: from related states, one block of `f'` ends as the input's
    run does, or reaches a state related to one the input's run reaches. -/
def SimSp (E : SpEnv) (Cl' Cl : SpCallRel) (f' f : Func) (R : BState → BState → Prop) : Prop :=
  ∀ s' s, R s' s → ∀ inh w' w, WRel w' w → ∀ r', BlockStep E Cl' f' inh s' w' r' →
    SimStepSp E Cl f R s'.2.2 inh s w r'

/-- A run of the output from related states is matched by a run of the input, which returns
    integers if it returns. -/
theorem SimSp.lift {E : SpEnv} {Cl' Cl : SpCallRel} {f' f : Func} {R : BState → BState → Prop}
    (hs : SimSp E Cl' Cl f' f R) {inh : List Nat} {e' : Env} {prev' : Option Nat} {id' : Nat}
    {w' : World} {out' : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks E Cl' f' inh e' prev' id' w' out') :
    ∀ (s : BState) (w : World), R (e', prev', id') s → WRel w' w →
      ∃ out, SpFrom E Cl f inh s w out ∧ SpResV Eq out' out ∧
        ∀ vals w₁, out = .ok (vals, w₁) → IntVals vals :=
  match D with
  | .goto hb he hbody ht h => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hbody, ht⟩ with hp | ⟨t, w₁, hpre, hRt, hw₁⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · obtain ⟨out, hout, hres, hint⟩ := SimSp.lift hs h t w₁ hRt hw₁
      exact ⟨out, hpre out hout, hres, hint⟩
  | .done hb he hbody ht => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hbody, ht⟩ with hp | ⟨w₁, hp, hw₁, hint⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · exact ⟨_, hp, Or.inr ⟨rfl, hw₁⟩, fun _ _ h => by cases h; exact hint⟩
  | .termExit hb he hbody ht => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hbody, ht⟩ with hp | ⟨e, hp, he⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · exact ⟨_, hp, Or.inr he, fun _ _ h => by cases h⟩
  | .bodyExit hb he hbody => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hbody, rfl⟩ with hp | ⟨e, hp, he⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · exact ⟨_, hp, Or.inr he, fun _ _ h => by cases h⟩

/-! ## A function a step leaves alone -/

/-- What a call of the output gives the input's: the same arguments, an input call ending as the
    output's does, or in the panic. -/
def CallLift (Cl' Cl : SpCallRel) : Prop :=
  ∀ inh g vs w' r', Cl' inh g vs w' r' → ∀ w, WRel w' w → IntVals vs →
    ∃ r, Cl inh g vs w r ∧ SpResV Eq r' r ∧ ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals

/-- Binding values: the lengths agree, the environment is the fold, the world is as it was. -/
theorem bind_ok_spec {env : Env} {dsts : List (Nat × Ty)} {vals : List Val} {I : ExecutionEnv}
    {w w' : World} {e : Env} (h : (bind env dsts vals).exec I w = some (.ok (e, w'))) :
    dsts.length = vals.length ∧ e = (dsts.zip vals).foldl bindStep env ∧ w' = w := by
  by_cases hl : dsts.length = vals.length
  · rw [bind_ok hl] at h
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨hl, h.1.symm, h.2.symm⟩
  · unfold bind at h
    simp only [beq_iff_eq, hl, ↓reduceIte, stuck, Fe.M.exec_diverge] at h
    cases h

/-- Statements the step leaves alone, run from related worlds in environments satisfying an
    invariant that each statement keeps. -/
theorem ExecSpBody.refl_inv {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl)
    (Inv : List Stmt → Env → Prop) (hIE : ∀ ss env, Inv ss env → EnvInt env)
    (hstep : ∀ s ss env vals, Inv (s :: ss) env → IntVals vals → s.dsts.length = vals.length →
      Inv ss ((s.dsts.zip vals).foldl bindStep env)) {f : String}
    {inh : List Nat} {env : Env} {ss : List Stmt} {w' : World}
    {out' : Except (Exit World) (Env × World)} (D : ExecSpBody E Cl' f inh env ss w' out')
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ∀ w, WRel w' w → Inv ss env →
      ∃ out, ExecSpBody E Cl f inh env ss w out ∧
        SpResV (fun a' a => a' = a ∧ Inv [] a) out' out :=
  match D with
  | .nil => fun w hw hI => ⟨.ok (env, w), .nil, Or.inr ⟨⟨rfl, hI⟩, hw⟩⟩
  | .havoc hv h => fun w hw hI => by
    obtain ⟨w1, hv1, hw1⟩ := WRel.havoc hw hv
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h hm w1 hw1 hI
    exact ⟨out, .havoc hv1 hout, hres⟩
  | .step (s := s) (vals := vals) hc hr hk hb h => fun w hw hI => by
    have he := hIE _ _ hI
    have hmach := hm s (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl s.inst hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env s.inst).exec E.I w with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    have hvi := returns_runInst he E.c s.inst hmach E.I w vals w₂ hx
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    have hy := bind_exec_of (env := env) (I := E.I) (w := w₂) hl
    have hIn := hstep s _ env vals hI hvi hl
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₂ (by rw [hfold]; exact hIn)
    exact ⟨out, .step hc hx (Kept.wrel hw hw₂ hk) (by rw [hfold]; exact hy) hout, hres⟩
  | .exit hc hr => fun w hw hI => by
    have hmach := hm _ (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl _ hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env _).exec E.I w with _ | (e | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1
      exact ⟨_, .exit hc hx, Or.inr h1⟩
    · rw [hx] at h1; exact h1.elim
  | .clobber hc hr hk => fun w hw hI => by
    have hmach := hm _ (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl _ hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env _).exec E.I w with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    exact ⟨_, .clobber hc hx (Kept.wrel_not hw h1.2 hk), SpResV.panic _⟩
  | .call (args := args) (vs := vs) (vals := vals) (s := s) hi ha hws hdis hg hb h =>
    fun w hw hI => by
    have he := hIE _ _ hI
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) E.I _ w hw
    rw [ha] at h1
    rcases hx : (args.mapM (evalOperand env)).exec E.I w with _ | (_ | ⟨vs₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    obtain rfl := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hx
    have hvi := returns_evalOperands he args E.I _ _ _ hx
    obtain ⟨r, hr, hres, hint⟩ := hcall _ _ _ _ _ hg _ hw hvi
    rcases hres with rfl | hres
    · exact ⟨_, .callExit hi hx hws hdis hr, SpResV.panic _⟩
    rcases r with e | ⟨vals₂, w₃⟩
    · exact hres.elim
    obtain ⟨rfl, hw₃⟩ := hres
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    have hy := bind_exec_of (env := env) (I := E.I) (w := w₃) hl
    have hIn := hstep s _ env _ hI (hint _ _ rfl) hl
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₃ (by rw [hfold]; exact hIn)
    exact ⟨out, .call hi hx hws hdis hr (by rw [hfold]; exact hy) hout, hres⟩
  | .callExit (args := args) hi ha hws hdis hg => fun w hw hI => by
    have he := hIE _ _ hI
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) E.I _ w hw
    rw [ha] at h1
    rcases hx : (args.mapM (evalOperand env)).exec E.I w with _ | (_ | ⟨vs₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    obtain rfl := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hx
    have hvi := returns_evalOperands he args E.I _ _ _ hx
    obtain ⟨r, hr, hres, -⟩ := hcall _ _ _ _ _ hg _ hw hvi
    rcases hres with rfl | hres
    · exact ⟨_, .callExit hi hx hws hdis hr, SpResV.panic _⟩
    rcases r with e | ⟨vals₂, w₃⟩
    · exact ⟨_, .callExit hi hx hws hdis hr, Or.inr hres⟩
    · exact hres.elim

/-- Statements the step leaves alone, run from related worlds in an environment of integers. -/
theorem ExecSpBody.refl {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {f : String}
    {inh : List Nat} {env : Env} {ss : List Stmt} {w' : World}
    {out' : Except (Exit World) (Env × World)} (D : ExecSpBody E Cl' f inh env ss w' out')
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ∀ w, WRel w' w → EnvInt env →
      ∃ out, ExecSpBody E Cl f inh env ss w out ∧ SpResV (fun a' a => a' = a ∧ EnvInt a) out' out :=
  ExecSpBody.refl_inv hcall (fun _ env => EnvInt env) (fun _ _ h => h)
    (fun _ _ _ vals he hv _ => fold_int _ _ he fun x hx => intVals_iff.mp hv _ (List.of_mem_zip hx).2)
    D hm

/-- A function a step leaves alone is simulated by itself. -/
theorem SimSp.refl {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {f : Func}
    (hf : f.machine = true) : SimSp E Cl' Cl f f (fun s' s => s' = s ∧ EnvInt s.1) := by
  rintro ⟨env, prev, id⟩ s ⟨rfl, hint⟩ inh w' w hw r' ⟨b, env₁, hb, he, out, hbody, hterm⟩
  have he_in := enter_world (w₂ := w) he
  have hint₁ := returns_enter_int hint prev b E.I w' env₁ w' he
  obtain ⟨out2, hbody2, hres⟩ :=
    ExecSpBody.refl hcall hbody (Func.machine_block hf hb) w hw hint₁
  rcases out with e | ⟨env₂, w₂⟩
  · simp only at hterm
    subst hterm
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hb he_in hbody2)
    · rcases out2 with e2 | ⟨a, w2⟩
      · exact Or.inr ⟨e2, .bodyExit hb he_in hbody2, hres⟩
      · exact hres.elim
  · simp only at hterm
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hb he_in hbody2)
    rcases out2 with e2 | ⟨env₂', w₂'⟩
    · exact hres.elim
    obtain ⟨⟨rfl, hint₂⟩, hw₂⟩ := hres
    have ht := Approx.runTerm env₂ b.term E.I _ w₂' hw₂
    rw [hterm] at ht
    rcases r' with e' | ⟨n', w₁'⟩
    · rcases hx : (runTerm env₂ b.term).exec E.I w₂' with _ | (e3 | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht
        exact Or.inr ⟨e3, .termExit hb he_in hbody2 hx, ht⟩
      · rw [hx] at ht; exact ht.elim
    · rcases hx : (runTerm env₂ b.term).exec E.I w₂' with _ | (e3 | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht; exact ht.elim
      rw [hx] at ht
      obtain ⟨rfl, hw₃⟩ := ht
      obtain ⟨rfl, hn⟩ := runTerm_okQ env₂ b.term E.I w₂' n' w₃ hx
      right
      cases n' with
      | goto e₃ d =>
        obtain rfl := hn e₃ d rfl
        exact ⟨(e₃, some id, d), w₃, fun out h => .goto hb he_in hbody2 hx h,
          ⟨rfl, hint₂⟩, hw₃⟩
      | done vals =>
        have hn' := returns_runTerm hint₂ b.term E.I _ _ _ hx
        exact ⟨w₃, .done hb he_in hbody2 hx, hw₃, hn'⟩

/-! ## The module of an environment does not matter to a function's body -/

mutual

theorem ExecSpBody.withM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody { E with m := M } Cl f inh env ss w out) : ExecSpBody E Cl f inh env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.withM h)
  | .step hc hr hk hb h => .step hc hr hk hb (ExecSpBody.withM h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb h => .call hi ha hws hdis hg hb (ExecSpBody.withM h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.withM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks { E with m := M } Cl f inh env prev id w out) :
    ExecSpBlocks E Cl f inh env prev id w out :=
  match h with
  | .goto hb he hbody ht h => .goto hb he (ExecSpBody.withM hbody) ht (ExecSpBlocks.withM h)
  | .done hb he hbody ht => .done hb he (ExecSpBody.withM hbody) ht
  | .termExit hb he hbody ht => .termExit hb he (ExecSpBody.withM hbody) ht
  | .bodyExit hb he hbody => .bodyExit hb he (ExecSpBody.withM hbody)

end

mutual

theorem ExecSpBody.ofM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh env ss w out) : ExecSpBody { E with m := M } Cl f inh env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.ofM h)
  | .step hc hr hk hb h => .step hc hr hk hb (ExecSpBody.ofM h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb h => .call hi ha hws hdis hg hb (ExecSpBody.ofM h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.ofM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ExecSpBlocks { E with m := M } Cl f inh env prev id w out :=
  match h with
  | .goto hb he hbody ht h => .goto hb he (ExecSpBody.ofM hbody) ht (ExecSpBlocks.ofM h)
  | .done hb he hbody ht => .done hb he (ExecSpBody.ofM hbody) ht
  | .termExit hb he hbody ht => .termExit hb he (ExecSpBody.ofM hbody) ht
  | .bodyExit hb he hbody => .bodyExit hb he (ExecSpBody.ofM hbody)

end

/-- A run depends on its module only through the functions it finds. -/
theorem ExecSp.congr_m {E : SpEnv} {M₁ M₂ : Module} (h : ∀ n, M₁.func? n = M₂.func? n)
    {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)}
    (hr : ExecSp { E with m := M₁ } inh name args w r) :
    ExecSp { E with m := M₂ } inh name args w r :=
  ExecSp.induction (E := { E with m := M₁ }) (P := ExecSp { E with m := M₂ })
    (fun _ name _ _ _ ⟨f, entry, env, hf, he, hp, hr⟩ =>
      ExecSp.run ⟨f, entry, env, (h name) ▸ hf, he, hp,
        ExecSpBlocks.ofM (ExecSpBlocks.withM hr)⟩) hr

/-! ## From functions to modules -/

/-- `R` simulates `f` by `f'` from the entry: the same parameters, the blocks simulated, and the
    entry blocks related when the parameters are bound to integers. -/
def FuncSimSp (E : SpEnv) (Cl' Cl : SpCallRel) (f' f : Func) (R : BState → BState → Prop) : Prop :=
  f'.params = f.params ∧ SimSp E Cl' Cl f' f R ∧
    ∀ entry', f'.blocks.head? = some entry' → ∃ entry, f.blocks.head? = some entry ∧
      ∀ args, IntVals args → ∀ I w w₁ env, (bind {} f.params args).exec I w = some (.ok (env, w₁)) →
        R (env, none, entry'.id) (env, none, entry.id)

/-- A function a step leaves alone. -/
theorem FuncSimSp.refl {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {f : Func}
    (hf : f.machine = true) : FuncSimSp E Cl' Cl f f (fun s' s => s' = s ∧ EnvInt s.1) :=
  ⟨rfl, SimSp.refl hcall hf, fun entry' he => ⟨entry', he, fun args hargs I w w₁ env hb =>
    ⟨rfl, returns_bind_int EnvInt.empty hargs I w env w₁ hb⟩⟩⟩

/-- The run of a function of the output module is matched, from a related world, by the run of
    the input's. -/
theorem FuncSimSp.run {E : SpEnv} {M' : Module} {Cl' Cl : SpCallRel} {f' f : Func}
    {R : BState → BState → Prop} (hF : FuncSimSp E Cl' Cl f' f R) {name : String}
    (hf : E.m.func? name = some f) (hf' : M'.func? name = some f') {inh : List Nat}
    {args : List Val} {w' : World} {r' : Except (Exit World) (List Val × World)}
    (hr : SpRun { E with m := M' } Cl' inh name args w' r') :
    ∀ w, WRel w' w → IntVals args →
      ∃ r, SpRun E Cl inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals := by
  obtain ⟨f₂, entry', env, hf₂, he', hp', hr'⟩ := hr
  have hff : f₂ = f' := by
    have : some f₂ = some f' := hf₂.symm.trans hf'
    exact Option.some.inj this
  subst hff
  obtain ⟨hpar, hsim, hstart⟩ := hF
  obtain ⟨entry, he, hR⟩ := hstart entry' he'
  intro w hw hargs
  rw [hpar] at hp'
  have h1 := (Approx.bindVals {} f.params args) E.I _ w hw
  rw [hp'] at h1
  rcases hb : (bind {} f.params args).exec E.I w with _ | (_ | ⟨env₂, w₂⟩)
  · rw [hb] at h1; exact h1.elim
  · rw [hb] at h1; exact h1.elim
  rw [hb] at h1
  obtain ⟨rfl, hw₂⟩ := h1
  obtain rfl := QuietM.world (QuietM.bindEnv {} f.params args) hb
  obtain ⟨out, hout, hres, hint⟩ := SimSp.lift hsim (ExecSpBlocks.withM hr') (env, none, entry.id) _
    (hR args hargs E.I _ _ _ hb) hw
  exact ⟨out, ⟨f, entry, env, hf, he, hb, hout⟩, hres, hint⟩

/-- The run of the output module is matched by one of the input module, when each function of the
    output is simulated by the input's of its name. -/
theorem ExecSp.lift {E : SpEnv} {M' : Module}
    (hmod : ∀ name f', M'.func? name = some f' → ∃ f R, E.m.func? name = some f ∧
      ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl f' f R)
    {inh : List Nat} {name : String} {args : List Val} {w' : World}
    {r' : Except (Exit World) (List Val × World)}
    (h : ExecSp { E with m := M' } inh name args w' r') :
    ∀ w, WRel w' w → IntVals args →
      ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals :=
  ExecSp.induction (E := { E with m := M' })
    (P := fun inh name args w' r' => ∀ w, WRel w' w → IntVals args →
      ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
    (fun inh name args w' r' hrun => by
      obtain ⟨f₂, entry', env, hf₂, he', hp', hr'⟩ := hrun
      obtain ⟨f, R, hf, hF⟩ := hmod name f₂ hf₂
      intro w hw hargs
      obtain ⟨r, hr, hres, hint⟩ := (hF _ (ExecSp E) fun _ _ _ _ _ hP => hP).run hf hf₂
        ⟨f₂, entry', env, hf₂, he', hp', hr'⟩ w hw hargs
      exact ⟨r, ExecSp.run hr, hres, hint⟩) h

/-! ## A step -/

/-- A step kind whose accepted steps have, for each function of the output module, an input
    function of its name that simulates it, in any context, for any calls. -/
def StepSp (k : StepKind) : Prop :=
  ∀ (syms : List String) (O : Option (List Summary)) (M : Module) (I : IdTab)
    (fs : List FuncStep), M.wf syms = true → checkStep k syms O M I fs = true →
    ∀ (E : SpEnv) (name : String) (f' : Func), (stepOut M fs).func? name = some f' →
      ∃ f R, M.func? name = some f ∧ ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl f' f R

/-- A step kind whose check of each function gives a simulation, with the other functions
    simulated by themselves, is a `StepSp`. -/
theorem StepSp.of_func {k : StepKind}
    (h : ∀ (O : Option (List Summary)) (sig : Sigs) (syms : List String) (E : SpEnv) (f : Func)
      (ids : Option (List (List Nat))) (s : FuncSnap) (F : Schemas.StepFacts),
      f.wf sig syms = true → checkFunc k O f ids s F = true → s.func.name = f.name →
      ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl s.func f R) :
    StepSp k := by
  intro syms O M I fs hM hc E name f' hf'
  rw [stepOut, Module.update_func?] at hf'
  cases hg : M.func? name with
  | none => rw [hg] at hf'; cases hf'
  | some g =>
    rw [hg] at hf'
    simp only [Option.map_some, Option.some.injEq] at hf'
    have hgw := Module.wf_func hM hg
    have hgn : g.name = name := by simpa using List.find?_some hg
    rcases stepOut_func hc hg with hr | ⟨s, hs, hr, hsn, _, _, hck⟩
    · rw [hr] at hf'
      simp only [Option.getD_none] at hf'
      subst hf'
      exact ⟨g, _, rfl, fun Cl' Cl hcl => FuncSimSp.refl hcl (Func.wf_machine hgw)⟩
    · rw [hr] at hf'
      simp only [Option.getD_some] at hf'
      subst hf'
      obtain ⟨R, hR⟩ := h O _ syms E g _ s.out s.facts hgw hck hsn
      exact ⟨g, R, rfl, hR⟩

/-- The run of the output of an accepted step is matched, from a related world, by one of its
    input module. -/
theorem StepSp.lift {k : StepKind} (hk : StepSp k) {syms : List String}
    {O : Option (List Summary)} {M : Module} {I : IdTab} {fs : List FuncStep}
    (hM : M.wf syms = true) (hc : checkStep k syms O M I fs = true) {E : SpEnv} (hE : E.m = M)
    {inh : List Nat} {name : String} {args : List Val} {w' : World}
    {r' : Except (Exit World) (List Val × World)}
    (h : ExecSp { E with m := stepOut M fs } inh name args w' r') :
    ∀ w, WRel w' w → IntVals args →
      ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals :=
  ExecSp.lift (fun name f' hf' => by
    obtain ⟨f, R, hf, hF⟩ := hk syms O M I fs hM hc E name f' hf'
    exact ⟨f, R, hE ▸ hf, hF⟩) h

/-! ## A record of steps -/

/-- `M'` is run by `M`: a run of `M'` from a world is matched by one of `M` from it, which is the
    run's result or the panic. -/
def ExecLift (M' M : Module) : Prop :=
  ∀ (E : SpEnv) (inh : List Nat) (name : String) (args : List Val) (w : World)
    (r' : Except (Exit World) (List Val × World)), IntVals args →
    ExecSp { E with m := M' } inh name args w r' →
      ∃ r, ExecSp { E with m := M } inh name args w r ∧ SpResV Eq r' r

theorem SpResV.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a)
    (r : Except (Exit World) (α × World)) : SpResV R r r :=
  Or.inr (by
    rcases r with e | ⟨a, w⟩
    · exact ExitRel.refl e
    · exact ⟨hR a, WRel.refl w⟩)

theorem ExecLift.refl (M : Module) : ExecLift M M := fun _ _ _ _ _ r' _ h =>
  ⟨r', h, SpResV.refl (fun _ => rfl) r'⟩

theorem ExecLift.trans {M'' M' M : Module} (h₁ : ExecLift M'' M') (h₂ : ExecLift M' M) :
    ExecLift M'' M := fun E inh name args w r'' hargs h => by
  obtain ⟨r', hr', hres₁⟩ := h₁ E inh name args w r'' hargs h
  obtain ⟨r, hr, hres₂⟩ := h₂ E inh name args w r' hargs hr'
  exact ⟨r, hr, SpResV.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hres₁ hres₂⟩

/-- An accepted step's output module is run by its input module. -/
theorem StepSp.execLift {k : StepKind} (hk : StepSp k) {syms : List String}
    {O : Option (List Summary)} {M : Module} {I : IdTab} {fs : List FuncStep}
    (hM : M.wf syms = true) (hc : checkStep k syms O M I fs = true) :
    ExecLift (stepOut M fs) M := fun E inh name args w r' hargs h => by
  obtain ⟨r, hr, hres, -⟩ := StepSp.lift hk hM hc (E := { E with m := M }) rfl h w
    (WRel.refl w) hargs
  exact ⟨r, hr, hres⟩

/-- The steps of a pass, each of a kind with a `StepSp`, run the output by the input. -/
theorem validatePass_execLift {syms : List String} {p : Pass}
    (hk : ∀ st ∈ p.steps, StepSp st.kind) {MI MI' : Module × IdTab} (hM : MI.1.wf syms = true)
    (h : validatePass p syms MI = some MI') :
    MI'.1.wf syms = true ∧ ExecLift MI'.1 MI.1 := by
  unfold validatePass at h
  split at h
  case isFalse => cases h
  next hS =>
  suffices H : ∀ (steps : List Step), (∀ st ∈ steps, StepSp st.kind) → ∀ N N',
      N.1.wf syms = true → steps.foldlM (validateStep p syms) N = some N' →
      N'.1.wf syms = true ∧ ExecLift N'.1 N.1 from H p.steps hk MI MI' hM h
  intro steps
  induction steps with
  | nil =>
    intro _ N N' hN h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, ExecLift.refl _⟩
  | cons st rest ih =>
    intro hks N N' hN h
    simp only [List.foldlM_cons] at h
    unfold validateStep at h
    split at h
    · next hc =>
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨hw, hl⟩ := ih (fun s hs => hks s (List.mem_cons_of_mem _ hs)) _ N' (stepOut_wf hN hc) h
      exact ⟨hw, hl.trans ((hks st (List.mem_cons_self ..)).execLift hN hc)⟩
    · simp at h

/-- A record that validates: the final machine IR is run by the lowered module, given a `StepSp`
    for each step kind it uses. -/
theorem validate_execLift {allowed : List StepKind} {syms : List String} {r : MachineSteps}
    {final : Module} (hk : ∀ k ∈ allowed, StepSp k)
    (h : validateWith allowed syms r final = true) :
    ExecLift final (r.module final.structs) := by
  simp only [validateWith, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hkinds, hlm⟩, _⟩, hfold⟩ := h
  have hks : ∀ p ∈ r.passes, ∀ st ∈ p.steps, StepSp st.kind := fun p hp st hst =>
    hk _ (hkinds _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨st, hst, rfl⟩⟩))
  suffices H : ∀ (ps : List Pass), (∀ p ∈ ps, ∀ st ∈ p.steps, StepSp st.kind) → ∀ N N',
      N.1.wf syms = true → ps.foldlM (fun MI p => validatePass p syms MI) N = some N' →
      N'.1.wf syms = true ∧ ExecLift N'.1 N.1 by
    split at hfold
    · next MI hM =>
      obtain ⟨hm, hl⟩ := H r.passes hks _ MI hlm hM
      refine ExecLift.trans ?_ hl
      intro E inh name args w r' _ h
      exact ⟨r', ExecSp.congr_m (E := E) (fun n => sameFuncs_func? hfold n) h,
        SpResV.refl (fun _ => rfl) r'⟩
    · cases hfold
  intro ps
  induction ps with
  | nil =>
    intro _ N N' hN h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, ExecLift.refl _⟩
  | cons p rest ih =>
    intro hks N N' hN h
    simp only [List.foldlM_cons] at h
    rcases hp : validatePass p syms N with _ | N₁
    · rw [hp] at h; cases h
    rw [hp] at h
    obtain ⟨hm₁, hr₁⟩ := validatePass_execLift (fun st hst => hks p (List.mem_cons_self ..) st hst)
      hN hp
    obtain ⟨hm', hr'⟩ := ih (fun q hq => hks q (List.mem_cons_of_mem _ hq)) N₁ N' hm₁ h
    exact ⟨hm', hr'.trans hr₁⟩

/-! ## The context -/

/-- Machine instructions read only the symbols of the context. -/
theorem runInst_ctx {c' c : Ctx} (hc : c'.symbol = c.symbol) (env : Env) (i : Inst)
    (hi : i.machine = true) : runInst c' env i = runInst c env i := by
  cases i <;> simp only [Inst.machine, Bool.false_eq_true] at hi <;>
    simp only [Fe.Sonatina.runInst, hc]

mutual

theorem ExecSpBody.ctx {E : SpEnv} {c' : Ctx} (hc : c'.symbol = E.c.symbol) {Cl : SpCallRel}
    {f : String} {inh : List Nat} {env : Env} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)} (h : ExecSpBody E Cl f inh env ss w out)
    (hm : ∀ s ∈ ss, s.inst.machine = true) : ExecSpBody { E with c := c' } Cl f inh env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.ctx hc h hm)
  | .step hc' hr hk hb h =>
    .step hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr) hk hb
      (ExecSpBody.ctx hc h fun s hs => hm s (List.mem_cons_of_mem _ hs))
  | .exit hc' hr =>
    .exit hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr)
  | .clobber hc' hr hk =>
    .clobber hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr) hk
  | .call hi ha hws hdis hg hb h =>
    .call hi ha hws hdis hg hb (ExecSpBody.ctx hc h fun s hs => hm s (List.mem_cons_of_mem _ hs))
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.ctx {E : SpEnv} {c' : Ctx} (hc : c'.symbol = E.c.symbol) {Cl : SpCallRel}
    {f : Func} (hf : f.machine = true) {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ExecSpBlocks { E with c := c' } Cl f inh env prev id w out :=
  match h with
  | .goto hb he hbody ht h =>
    .goto hb he (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) ht
      (ExecSpBlocks.ctx hc hf h)
  | .done hb he hbody ht => .done hb he (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) ht
  | .termExit hb he hbody ht =>
    .termExit hb he (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) ht
  | .bodyExit hb he hbody => .bodyExit hb he (ExecSpBody.ctx hc hbody (Func.machine_block hf hb))

end

/-- A run of a machine module depends on its context only through its symbols. -/
theorem ExecSp.ctx {E : SpEnv} {c' : Ctx} (hc : c'.symbol = E.c.symbol)
    (hM : E.m.machine = true) {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)} (h : ExecSp E inh name args w r) :
    ExecSp { E with c := c' } inh name args w r :=
  ExecSp.induction (E := E) (P := ExecSp { E with c := c' })
    (fun _ _ _ _ _ ⟨f, entry, env, hf, he, hp, hr⟩ =>
      ExecSp.run ⟨f, entry, env, hf, he, hp,
        ExecSpBlocks.ctx hc (Module.machine_func hM hf) hr⟩) h

end Fe.Sonatina
