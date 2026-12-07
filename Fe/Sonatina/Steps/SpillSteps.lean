import Fe.Sonatina.SpillExec
import Fe.Sonatina.Steps.Run
import Fe.Sonatina.Quiet
import Fe.Sonatina.Steps.CoalesceSound

/-!
# Link 4 on `ExecSp`: the machine pipeline's steps preserve runs with spills

`ExecSp` (`SpillExec.lean`) runs the machine IR with arbitrary writes in each function's spill
reserve between statements.  A step of the machine pipeline changes some functions of a module
(`Steps/Validate.lean`); here, for the step kinds the spill route handles (every kind: each has a
simulation against `ExecSp`, `StepSp`), a run of the output module is matched by a run of the input module: the same
result, in worlds that agree up to the memory's length (`WRel`), or the panic `spillClobbered`
(the input's statements may change a protected byte where the output's one `mcopy` does not).

- Worlds: a havoc of one world is a havoc of a related one, and a related world keeps the bytes a
  statement keeps.
- `SimSp`: the schema: from related states, one
  output block ends as the input's run does, or reaches a state related to one the input's run
  reaches, and a derivation from there is a derivation from the start (`SimSp.lift`).
- Functions a step leaves alone: `SimSp.refl`.
- Combinators for the kinds' simulations: a statement both blocks run (`ExecSpBody.step_map`), a
  statement the input runs alone (`cons_quiet`), a derivation split at a list boundary (`split`), a
  block's body and terminator against the input's (`SimOut.of_body`, `SimOut.of_term`).
- The reach form (`Reach`, `SimSpR`, `FuncSimSpR`; back by `SimSpR.simSp` only): the input's
  blocks from a state to the related one, not just the prefix property of `SimStepSp`.  A kind that
  checks its output against an intermediate function (`gvn_rewrite`: the input with phis inserted;
  `gvn_prune`: the pruned input) composes that simulation with one of the input by the
  intermediate that runs block for block (`Lock`, `SimSpR.lock`), which carries the path; the
  prefix alone cannot be carried back, since the intermediate need not run where the input does
  (an inserted phi's operand unbound; the pruned input runs as the input only on the prune's
  invariant).
- Calls to functions the summary table claims do not return (`NoRetSp`), which holds of `ExecSp` of
  the module the table is checked against (`noRetSp_execSp`).
- A record: within a pass every step answers calls by `ExecSp` of the pass input (`CallsBy`), and
  C1 on `ExecSp` closes the pass (`CallsBy.execLift`), in contexts with the section's symbols.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

/-! ## Related worlds -/

theorem byteAt_wrel {w' w : World} (h : WRel w' w) (b : Nat) :
    byteAt w'.memory b = byteAt w.memory b :=
  memEq_iff_getD.mp h.memory b

/-- A havoc of a world is the havoc of a related world to a related world. -/
theorem WRel.havoc' {Rs : List (Nat × Nat)} {inh : List Nat} {w' w w1' : World} (hw : WRel w' w)
    (hv : Havoc Rs inh w' w1') :
    Havoc Rs inh w { w with memory := w1'.memory } ∧ WRel w1' { w with memory := w1'.memory } := by
  refine ⟨⟨rfl, fun b hb => hv.2 b ?_⟩, ⟨?_, ?_, MemEq.refl _, ?_, ?_, ?_⟩⟩
  · rwa [byteAt_wrel hw b]
  · exact (congrArg World.accounts hv.1).trans hw.accounts
  · exact (congrArg World.logs hv.1).trans hw.logs
  · exact (congrArg World.returnData hv.1).trans hw.returnData
  · exact (congrArg World.feed hv.1).trans hw.feed
  · exact (congrArg World.calls hv.1).trans hw.calls

theorem WRel.havoc {Rs : List (Nat × Nat)} {inh : List Nat} {w' w w1' : World} (hw : WRel w' w)
    (hv : Havoc Rs inh w' w1') : ∃ w1, Havoc Rs inh w w1 ∧ WRel w1' w1 :=
  ⟨_, (WRel.havoc' hw hv).1, (WRel.havoc' hw hv).2⟩

/-- A slot havoc of a world that is a havoc of the reserve where `c` is false, of a related
    world. -/
theorem WRel.havoc_c {E : SpEnv} {f : String} {inh : List Nat} {c : Bool} {w' w w1' : World}
    (hw : WRel w' w) (hv : SlotHavoc E f inh w' w1')
    (hvr : c = false → Havoc (E.Res f) inh w' w1') :
    ∃ w1, SlotHavoc E f inh w w1 ∧ (c = false → Havoc (E.Res f) inh w w1) ∧ WRel w1' w1 :=
  ⟨_, (WRel.havoc' hw hv).1, fun h => (WRel.havoc' hw (hvr h)).1, (WRel.havoc' hw hv).2⟩

/-- A related world keeps the bytes a world keeps. -/
theorem Kept.wrel {P : Nat → Prop} {w₁' w₂' w₁ w₂ : World} (h₁ : WRel w₁' w₁) (h₂ : WRel w₂' w₂)
    (h : Kept P w₁' w₂') : Kept P w₁ w₂ := fun b hb => by
  rw [← byteAt_wrel h₂, ← byteAt_wrel h₁]; exact h b hb

theorem Kept.wrel_not {P : Nat → Prop} {w₁' w₂' w₁ w₂ : World} (h₁ : WRel w₁' w₁)
    (h₂ : WRel w₂' w₂) (h : ¬ Kept P w₁' w₂') : ¬ Kept P w₁ w₂ := fun hk =>
  h (Kept.wrel h₁.symm h₂.symm hk)

/-! ## Writes below `64` -/

theorem _root_.Fe.Sonatina.Inst.memDest_mapOps (g : Operand → Operand) (i : Inst) :
    (i.mapOps g).memDest = i.memDest.map g := by
  cases i <;> simp only [Inst.mapOps, Inst.memDest, Option.map_none, Option.map_some]
  case evm op args =>
    rcases op.destArg with _ | n <;> simp [List.getElem?_map]

/-- A statement read through an operand map that keeps immediates writes below `64` where the
    statement does. -/
theorem _root_.Fe.Sonatina.Stmt.slotWrite_mapOps {g : Operand → Operand}
    (hg : ∀ b v, g (.imm b v) = .imm b v) {s : Stmt} (h : s.slotWrite = true) :
    (s.mapOps g).slotWrite = true := by
  unfold Stmt.slotWrite at h ⊢
  rw [show (s.mapOps g).inst = s.inst.mapOps g from rfl, Inst.memDest_mapOps]
  rcases hd : s.inst.memDest with _ | (v | ⟨b, a⟩) <;> rw [hd] at h <;> try cases h
  simpa [hg] using h

/-- A pure statement writes no memory. -/
theorem _root_.Fe.Sonatina.Stmt.slotWrite_pure {s : Stmt} (h : s.inst.pure = true) :
    s.slotWrite = false := by
  unfold Stmt.slotWrite
  cases hi : s.inst <;> rw [hi] at h <;> simp only [Inst.pure, Bool.false_eq_true] at h <;>
    simp only [Inst.memDest]
  case evm op args =>
    simp only [Bool.and_eq_true] at h
    cases op <;> simp_all [EvmOp.isMod, EvmOp.destArg]

/-- Related terminators both read memory or neither does. -/
theorem termRel_memFree {P : Nat → Nat → Bool} {t' t : Term} (h : termRel P t' t = true) :
    t'.memFree = t.memFree := by
  cases t' <;> cases t <;> simp_all [termRel, Term.memFree]

theorem _root_.Fe.Sonatina.Term.memFree_mapOps (g : Operand → Operand) (t : Term) :
    (t.mapOps g).memFree = t.memFree := by
  cases t <;> rfl

/-- Blocks with the same statements and terminators that read memory alike are `slotFree` alike. -/
theorem Block.slotFree_eq {ob ib : Block} (hb : ob.body = ib.body)
    (ht : ob.term.memFree = ib.term.memFree) : ob.slotFree = ib.slotFree := by
  simp only [Block.slotFree, hb, ht]

/-! ## Havocs at the ends of a derivation -/

theorem ExecSpBody.havoc_end {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) :
    ∀ env' w₁ w₂, out = .ok (env', w₁) → Havoc (E.Res f) inh w₁ w₂ →
      ExecSpBody E Cl f inh sl env ss w (.ok (env', w₂)) :=
  match h with
  | .nil => fun _ _ _ ho hv => by
    cases ho
    exact .havoc hv .nil
  | .havoc hv0 h => fun _ _ _ ho hv => .havoc hv0 (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .step hc hr hk hb hs hsl h => fun _ _ _ ho hv =>
    .step hc hr hk hb hs hsl (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .exit _ _ => fun _ _ _ ho => by cases ho
  | .clobber _ _ _ => fun _ _ _ ho => by cases ho
  | .call hi ha hws hdis hg hb hs hsl h => fun _ _ _ ho hv =>
    .call hi ha hws hdis hg hb hs hsl (ExecSpBody.havoc_end h _ _ _ ho hv)
  | .callExit _ _ _ _ _ => fun _ _ _ ho => by cases ho

/-- A derivation where fewer slot havocs may follow a statement is one where more may. -/
theorem ExecSpBody.sl_mono {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) {sl₂ : Bool} (hle : sl = true → sl₂ = true) :
    ExecSpBody E Cl f inh sl₂ env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.sl_mono h hle)
  | .step (s := s) hc hr hk hb hs hsl h =>
    .step hc hr hk hb hs
      (fun h₂ => hsl (by cases hx : s.slotWrite <;> cases hy : sl₂ <;> simp_all))
      (ExecSpBody.sl_mono h fun h₁ => by simp_all)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb hs hsl h =>
    .call hi ha hws hdis hg hb hs (fun h₂ => hsl (by cases hx : sl₂ <;> simp_all))
      (ExecSpBody.sl_mono h hle)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

/-- A slot havoc at a position where it may happen only if `c`, of a world, is one of a related
    world, to a related world. -/
theorem WRel.slotHavoc {E : SpEnv} {f : String} {inh : List Nat} {c c' : Bool}
    (hcc : c = false → c' = false) {w' w w₁' : World} (hw : WRel w' w)
    (hv : SlotHavoc E f inh w' w₁') (hc : c' = false → w₁' = w') :
    ∃ w₁, SlotHavoc E f inh w w₁ ∧ (c = false → w₁ = w) ∧ WRel w₁' w₁ := by
  cases c
  · obtain rfl := hc (hcc rfl)
    exact ⟨w, Havoc.refl _ _ _, fun _ => rfl, hw⟩
  · obtain ⟨w₁, h1, h2⟩ := WRel.havoc hw hv
    exact ⟨w₁, h1, (fun h => nomatch h), h2⟩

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

/-- A derivation from a world is one from a world a slot havoc may take it to. -/
theorem ExecSpBlocks.havoc_front {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w w₁ : World}
    {out : Except (Exit World) (List Val × World)} (hv : SlotHavoc E f.name inh w w₁)
    (h : ExecSpBlocks E Cl f inh env prev id w₁ out) : ExecSpBlocks E Cl f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb (enter_world he) (hv.trans hs₀) hbody hs₂ hsf ht h
  | .done hb he hs₀ hbody hs₂ hsf ht => .done hb (enter_world he) (hv.trans hs₀) hbody hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht =>
    .termExit hb (enter_world he) (hv.trans hs₀) hbody hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody => .bodyExit hb (enter_world he) (hv.trans hs₀) hbody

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

theorem ExecSpBody.nil_inv' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env ss w out) :
    ss = [] → ∃ w1, Havoc (E.Res f) inh w w1 ∧ out = .ok (env, w1) :=
  match D with
  | .nil => fun _ => ⟨w, Havoc.refl _ _ _, rfl⟩
  | .havoc hv h => fun hss => let ⟨w1, hv1, ho⟩ := ExecSpBody.nil_inv' h hss; ⟨w1, hv.trans hv1, ho⟩
  | .step .. => fun hss => by cases hss
  | .exit .. => fun hss => by cases hss
  | .clobber .. => fun hss => by cases hss
  | .call .. => fun hss => by cases hss
  | .callExit .. => fun hss => by cases hss

theorem ExecSpBody.nil_inv {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env [] w out) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧ out = .ok (env, w1) :=
  ExecSpBody.nil_inv' D rfl

/-- The first statement of a derivation that is no call: after some havocs, it steps (and a slot
    havoc follows, where one may), exits, or clobbers. -/
theorem ExecSpBody.cons_nc' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss0 : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env ss0 w out) {s : Stmt} {ss : List Stmt}
    (hss : ss0 = s :: ss) (hnc : ∀ g args, s.inst ≠ .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vals w' w'' env', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          Kept (KeptBy E f inh s) w1 w' ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          SlotHavoc E f inh w' w'' ∧ ((sl && !s.slotWrite) = false → w'' = w') ∧
          ExecSpBody E Cl f inh (sl && !s.slotWrite) env' ss w'' out) ∨
        (∃ e, (runInst E.c env s.inst).exec E.I w1 = some (.error e) ∧ out = .error e) ∨
        (∃ vals w', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          ¬ Kept (KeptBy E f inh s) w1 w' ∧ out = .error (.panic spillClobbered))) :=
  match D with
  | .nil => by cases hss
  | .havoc hv h =>
    let ⟨w1, hv1, hr⟩ := ExecSpBody.cons_nc' h hss hnc
    ⟨w1, hv.trans hv1, hr⟩
  | .step _ hr hk hb hs hsl h => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inl ⟨_, _, _, _, hr, hk, hb, hs, hsl, h⟩⟩
  | .exit _ hr => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inr (Or.inl ⟨_, hr, rfl⟩)⟩
  | .clobber _ hr hk => by
    cases hss
    exact ⟨w, Havoc.refl _ _ _, Or.inr (Or.inr ⟨_, _, hr, hk, rfl⟩)⟩
  | .call hi .. => by cases hss; exact absurd hi (hnc _ _)
  | .callExit hi .. => by cases hss; exact absurd hi (hnc _ _)

theorem ExecSpBody.cons_nc {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {s : Stmt} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env (s :: ss) w out) (hnc : ∀ g args, s.inst ≠ .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vals w' w'' env', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          Kept (KeptBy E f inh s) w1 w' ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          SlotHavoc E f inh w' w'' ∧ ((sl && !s.slotWrite) = false → w'' = w') ∧
          ExecSpBody E Cl f inh (sl && !s.slotWrite) env' ss w'' out) ∨
        (∃ e, (runInst E.c env s.inst).exec E.I w1 = some (.error e) ∧ out = .error e) ∨
        (∃ vals w', (runInst E.c env s.inst).exec E.I w1 = some (.ok (vals, w')) ∧
          ¬ Kept (KeptBy E f inh s) w1 w' ∧ out = .error (.panic spillClobbered))) :=
  ExecSpBody.cons_nc' D rfl hnc

/-- The first statement of a derivation that is a call: after some havocs, the callee runs, and a
    slot havoc follows where one may. -/
theorem ExecSpBody.cons_call' {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss0 : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env ss0 w out) {s : Stmt} {ss : List Stmt} {g : String}
    {args : List Operand} (hss : ss0 = s :: ss) (hi : s.inst = .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vs vals ws w' w'' env', (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.ok (vals, w')) ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          SlotHavoc E f inh w' w'' ∧ (sl = false → w'' = w') ∧
          ExecSpBody E Cl f inh sl env' ss w'' out) ∨
        (∃ vs ws e, (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f) ∧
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
  | .call hi' ha hws hdis hg hb hs hsl h => by
    cases hss
    rw [hi] at hi'
    cases hi'
    exact ⟨w, Havoc.refl _ _ _, Or.inl ⟨_, _, _, _, _, _, ha, hws, hdis, hg, hb, hs, hsl, h⟩⟩
  | .callExit hi' ha hws hdis hg => by
    cases hss
    rw [hi] at hi'
    cases hi'
    exact ⟨w, Havoc.refl _ _ _, Or.inr ⟨_, _, _, ha, hws, hdis, hg, rfl⟩⟩

theorem ExecSpBody.cons_call {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {s : Stmt} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)} {g : String} {args : List Operand}
    (D : ExecSpBody E Cl f inh sl env (s :: ss) w out) (hi : s.inst = .call g args) :
    ∃ w1, Havoc (E.Res f) inh w w1 ∧
      ((∃ vs vals ws w' w'' env', (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.ok (vals, w')) ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          SlotHavoc E f inh w' w'' ∧ (sl = false → w'' = w') ∧
          ExecSpBody E Cl f inh sl env' ss w'' out) ∨
        (∃ vs ws e, (args.mapM (evalOperand env)).exec E.I w1 = some (.ok (vs, w1)) ∧
          (∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w1 (.error e) ∧ out = .error e)) :=
  ExecSpBody.cons_call' D rfl hi

/-- Statements without calls, run alone, have a derivation with no slot havoc: it ends as the run
    does, with the bytes `Q` that every statement keeps (`KeptBy`) kept, or in the panic when a
    statement changes one it keeps. -/
theorem ExecSpBody.of_exec {E : SpEnv} (Cl : SpCallRel) (o : Oracle) {f : String} {inh : List Nat}
    {Q : Nat → Prop} :
    ∀ (sl : Bool) (is : List Stmt) (e : Env) (w : World) (e₂ : Env) (w₂ : World),
      (∀ s ∈ is, ∀ g args, s.inst ≠ .call g args) → (∀ s ∈ is, ∀ b, Q b → KeptBy E f inh s b) →
      (runBodyO o E.c e is).exec E.I w = some (.ok (e₂, w₂)) →
      ∃ out, ExecSpBody E Cl f inh sl e is w out ∧
        ((out = .ok (e₂, w₂) ∧ Kept Q w w₂) ∨ out = .error (.panic spillClobbered))
  | _, [], e, w, e₂, w₂, _, _, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, .nil, Or.inl ⟨rfl, Kept.refl _ _⟩⟩
  | sl, s :: is, e, w, e₂, w₂, hnc, hQ, h => by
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
    by_cases hk : Kept (KeptBy E f inh s) w w₃
    · obtain ⟨out, hout, hres⟩ := ExecSpBody.of_exec Cl o (sl && !s.slotWrite) is e₁ _ e₂ w₂
        (fun s' hs' => hnc s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' => hQ s' (List.mem_cons_of_mem _ hs')) h
      refine ⟨out, .step hnc' hx hk hy (Havoc.refl _ _ _) (fun _ => rfl) hout, ?_⟩
      rcases hres with ⟨ho, hk2⟩ | ho
      · exact Or.inl ⟨ho, (hk.mono (hQ s (List.mem_cons_self ..))).trans hk2⟩
      · exact Or.inr ho
    · exact ⟨_, .clobber hnc' hx hk, Or.inr rfl⟩

/-- Whether a slot havoc may follow the statements `ss` from `sl`: none of them writes below
    `64`. -/
def slAfter (sl : Bool) (ss : List Stmt) : Bool := sl && !ss.any Stmt.slotWrite

theorem slAfter_nil (sl : Bool) : slAfter sl [] = sl := by simp [slAfter]

theorem slAfter_cons (sl : Bool) (s : Stmt) (ss : List Stmt) :
    slAfter sl (s :: ss) = slAfter (sl && !s.slotWrite) ss := by
  simp only [slAfter, List.any_cons, Bool.not_or, Bool.and_assoc]

theorem slAfter_append (sl : Bool) (xs ys : List Stmt) :
    slAfter sl (xs ++ ys) = slAfter (slAfter sl xs) ys := by
  simp only [slAfter, List.any_append, Bool.not_or, Bool.and_assoc]

/-- A derivation that ends in `ok` followed by one from there. -/
theorem ExecSpBody.append_ok {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss₁ : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D₁ : ExecSpBody E Cl f inh sl env ss₁ w out₁) :
    ∀ (e₂ : Env) (w₂ : World) (ss₂ : List Stmt) (out : Except (Exit World) (Env × World)),
      out₁ = .ok (e₂, w₂) → ExecSpBody E Cl f inh (slAfter sl ss₁) e₂ ss₂ w₂ out →
      ExecSpBody E Cl f inh sl env (ss₁ ++ ss₂) w out :=
  match D₁ with
  | .nil => fun _ _ _ _ h D₂ => by cases h; rw [slAfter_nil] at D₂; exact D₂
  | .havoc hv h => fun _ _ _ _ ho D₂ => .havoc hv (ExecSpBody.append_ok h _ _ _ _ ho D₂)
  | .step hc hr hk hb hs hsl h => fun _ _ _ _ ho D₂ =>
    .step hc hr hk hb hs hsl (ExecSpBody.append_ok h _ _ _ _ ho (by rwa [slAfter_cons] at D₂))
  | .exit .. => fun _ _ _ _ h => by cases h
  | .clobber .. => fun _ _ _ _ h => by cases h
  | .call hi ha hws hdis hg hb hs hsl h => fun _ _ _ _ ho D₂ =>
    .call hi ha hws hdis hg hb hs hsl (ExecSpBody.append_ok h _ _ _ _ ho
      (by rwa [slAfter_cons, Stmt.slotWrite_call hi, Bool.not_false, Bool.and_true] at D₂))
  | .callExit .. => fun _ _ _ _ h => by cases h

/-- A derivation that ends in an exit ends the run of more statements. -/
theorem ExecSpBody.append_err {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss₁ : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D₁ : ExecSpBody E Cl f inh sl env ss₁ w out₁) :
    ∀ (ex : Exit World) (ss₂ : List Stmt), out₁ = .error ex →
      ExecSpBody E Cl f inh sl env (ss₁ ++ ss₂) w (.error ex) :=
  match D₁ with
  | .nil => fun _ _ h => by cases h
  | .havoc hv h => fun _ _ ho => .havoc hv (ExecSpBody.append_err h _ _ ho)
  | .step hc hr hk hb hs hsl h => fun _ _ ho =>
    .step hc hr hk hb hs hsl (ExecSpBody.append_err h _ _ ho)
  | .exit hc hr => fun _ _ ho => by cases ho; exact .exit hc hr
  | .clobber hc hr hk => fun _ _ ho => by cases ho; exact .clobber hc hr hk
  | .call hi ha hws hdis hg hb hs hsl h => fun _ _ ho =>
    .call hi ha hws hdis hg hb hs hsl (ExecSpBody.append_err h _ _ ho)
  | .callExit hi ha hws hdis hg => fun _ _ ho => by cases ho; exact .callExit hi ha hws hdis hg

/-- A derivation after a havoc (of the reserve where no slot havoc may come) is one after a front
    slot havoc where one may come, which the statement before it or its block's start takes. -/
theorem ExecSpBody.front {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w wi : World} {out : Except (Exit World) (Env × World)}
    (hv : SlotHavoc E f inh w wi) (hvr : sl = false → Havoc (E.Res f) inh w wi)
    (D : ExecSpBody E Cl f inh sl env ss wi out) :
    ∃ w₀, SlotHavoc E f inh w w₀ ∧ (sl = false → w₀ = w) ∧
      ExecSpBody E Cl f inh sl env ss w₀ out := by
  cases sl
  · exact ⟨w, Havoc.refl _ _ _, fun _ => rfl, .havoc (hvr rfl) D⟩
  · exact ⟨wi, hv, (fun h => nomatch h), D⟩

/-- A derivation over statements that ends `ok` takes a slot havoc at its end where one may follow
    its last statement. -/
theorem ExecSpBody.slot_end {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl f inh sl env ss w out) :
    ss ≠ [] → ∀ env' w₁ w₂, out = .ok (env', w₁) → SlotHavoc E f inh w₁ w₂ →
      (slAfter sl ss = false → w₂ = w₁) → ExecSpBody E Cl f inh sl env ss w (.ok (env', w₂)) :=
  match D with
  | .nil => fun h => absurd rfl h
  | .havoc hv h => fun hne env' w₁ w₂ ho hs hsl =>
    .havoc hv (ExecSpBody.slot_end h hne env' w₁ w₂ ho hs hsl)
  | .step (s := s) (ss := ss') hc hr hk hb hs hsl h => fun _ env' w₁ w₂ ho hs₂ hsl₂ => by
    rw [slAfter_cons] at hsl₂
    by_cases hn : ss' = []
    · subst hn
      obtain ⟨w₃, hv₃, ho'⟩ := ExecSpBody.nil_inv h
      rw [ho] at ho'
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho'
      obtain ⟨rfl, rfl⟩ := ho'
      by_cases hc' : (sl && !s.slotWrite) = true
      · exact .step hc hr hk hb ((hs.trans hv₃.slot).trans hs₂)
          (fun h' => by rw [hc'] at h'; cases h') .nil
      · obtain rfl := hsl₂ (by rw [slAfter_nil]; simpa using hc')
        exact .step hc hr hk hb hs hsl (ho ▸ h)
    · exact .step hc hr hk hb hs hsl (ExecSpBody.slot_end h hn env' w₁ w₂ ho hs₂ hsl₂)
  | .exit .. => fun _ _ _ _ ho => by cases ho
  | .clobber .. => fun _ _ _ _ ho => by cases ho
  | .call (ss := ss') hi ha hws hdis hg hb hs hsl h => fun _ env' w₁ w₂ ho hs₂ hsl₂ => by
    rw [slAfter_cons, Stmt.slotWrite_call hi, Bool.not_false, Bool.and_true] at hsl₂
    by_cases hn : ss' = []
    · subst hn
      obtain ⟨w₃, hv₃, ho'⟩ := ExecSpBody.nil_inv h
      rw [ho] at ho'
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho'
      obtain ⟨rfl, rfl⟩ := ho'
      by_cases hc' : sl = true
      · exact .call hi ha hws hdis hg hb ((hs.trans hv₃.slot).trans hs₂)
          (fun h' => by rw [hc'] at h'; cases h') .nil
      · obtain rfl := hsl₂ (by rw [slAfter_nil]; simpa using hc')
        exact .call hi ha hws hdis hg hb hs hsl (ho ▸ h)
    · exact .call hi ha hws hdis hg hb hs hsl (ExecSpBody.slot_end h hn env' w₁ w₂ ho hs₂ hsl₂)
  | .callExit .. => fun _ _ _ _ ho => by cases ho

/-- A slot havoc between a body's end and its block's terminator, a havoc of the reserve where the
    block is not `slotFree` (`c`): the body's end takes the latter. -/
theorem ExecSpBody.term_front {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl c : Bool} {env env₂ : Env} {ss : List Stmt} {w w₂ w₃ : World}
    (D : ExecSpBody E Cl f inh sl env ss w (.ok (env₂, w₂))) (hv : SlotHavoc E f inh w₂ w₃)
    (hvr : c = false → Havoc (E.Res f) inh w₂ w₃) :
    ∃ w₂', ExecSpBody E Cl f inh sl env ss w (.ok (env₂, w₂')) ∧ SlotHavoc E f inh w₂' w₃ ∧
      (c = false → w₃ = w₂') := by
  cases c
  · exact ⟨w₃, D.havoc_end _ _ _ rfl (hvr rfl), Havoc.refl _ _ _, fun _ => rfl⟩
  · exact ⟨w₂, D, hv, (fun h => nomatch h)⟩

/-- A derivation over pure statements and then more is a slot havoc (a havoc of the reserve where
    no slot havoc may follow a statement), the pure statements' run (which reads no world), and a
    derivation over the rest. -/
theorem ExecSpBody.pure_prefix {E : SpEnv} {Cl : SpCallRel} (o : Oracle) {f : String}
    {inh : List Nat} :
    ∀ (sl : Bool) (ks os : List Stmt) (env : Env) (w : World)
      (out : Except (Exit World) (Env × World)),
      (∀ s ∈ ks, s.inst.pure = true) → ExecSpBody E Cl f inh sl env (ks ++ os) w out →
      ∃ w1 env1, SlotHavoc E f inh w w1 ∧ (sl = false → Havoc (E.Res f) inh w w1) ∧
        (∀ w₂, (runBodyO o E.c env ks).exec E.I w₂ = some (.ok (env1, w₂))) ∧
        ExecSpBody E Cl f inh sl env1 os w1 out
  | _, [], os, env, w, out, _, D =>
    ⟨w, env, Havoc.refl _ _ _, fun _ => Havoc.refl _ _ _,
      fun w₂ => by simp [runBodyO, Fe.M.exec_pure], D⟩
  | sl, s :: ks, os, env, w, out, hp, D => by
    have hpure := hp s (List.mem_cons_self ..)
    have hnc : ∀ g args, s.inst ≠ .call g args := fun g args h => by
      rw [h] at hpure; simp [Inst.pure] at hpure
    have hsw := Stmt.slotWrite_pure hpure
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hnc
    have hrun : runInst E.c env s.inst = lift (pureVals env s.inst) := runInst_pure _ _ _ hpure
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, hs, hsl, D'⟩ | ⟨e, hr, -⟩ |
      ⟨vals, w', hr, hnk, -⟩
    · rw [hsw, Bool.not_false, Bool.and_true] at hsl D'
      rw [hrun] at hr
      cases hp' : pureVals env s.inst with
      | none => simp [hp', lift, stuck] at hr
      | some v =>
        simp only [hp', lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨-, hbw⟩ := bind_world hb
        obtain ⟨w3, env3, hv', hres', hrun', D''⟩ := ExecSpBody.pure_prefix o sl ks os env' _ out
          (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
        refine ⟨w3, env3, (hv.slot.trans hs).trans hv', fun h0 => ?_, fun w₂ => ?_, D''⟩
        · have h3 := hres' h0
          rw [hsl h0] at h3
          exact hv.trans h3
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

/-- The terminator of block `b`, its body ended in `env₂` at `w₂`, ends in `r`: after a slot havoc
    where the block is `slotFree`. -/
def TermSp (E : SpEnv) (fn : String) (inh : List Nat) (b : Block) (env₂ : Env) (w₂ : World)
    (r : Except (Exit World) (Next × World)) : Prop :=
  ∃ w₃, SlotHavoc E fn inh w₂ w₃ ∧ (b.slotFree = false → w₃ = w₂) ∧
    (runTerm env₂ b.term).exec E.I w₃ = some r

theorem TermSp.of_run {E : SpEnv} {fn : String} {inh : List Nat} {b : Block} {env₂ : Env}
    {w₂ : World} {r : Except (Exit World) (Next × World)}
    (h : (runTerm env₂ b.term).exec E.I w₂ = some r) : TermSp E fn inh b env₂ w₂ r :=
  ⟨w₂, Havoc.refl _ _ _, fun _ => rfl, h⟩

/-- One block of `f` from `s` at `w` ends in `r`: its phis, a slot havoc, its statements, its
    terminator. -/
def BlockStep (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (s : BState) (w : World)
    (r : Except (Exit World) (Next × World)) : Prop :=
  ∃ b env₁, f.block? s.2.2 = some b ∧ (enter s.1 s.2.1 b).exec E.I w = some (.ok (env₁, w)) ∧
    ∃ w₀, SlotHavoc E f.name inh w w₀ ∧
    ∃ out, ExecSpBody E Cl f.name inh true env₁ b.body w₀ out ∧
      match out with
      | .error e => r = .error e
      | .ok (env₂, w₂) => TermSp E f.name inh b env₂ w₂ r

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
  | .goto hb he hs₀ hbody hs₂ hsf ht h => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩ with hp |
      ⟨t, w₁, hpre, hRt, hw₁⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · obtain ⟨out, hout, hres, hint⟩ := SimSp.lift hs h t w₁ hRt hw₁
      exact ⟨out, hpre out hout, hres, hint⟩
  | .done hb he hs₀ hbody hs₂ hsf ht => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩ with hp |
      ⟨w₁, hp, hw₁, hint⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · exact ⟨_, hp, Or.inr ⟨rfl, hw₁⟩, fun _ _ h => by cases h; exact hint⟩
  | .termExit hb he hs₀ hbody hs₂ hsf ht => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩ with hp |
      ⟨e, hp, he⟩
    · exact ⟨_, hp, SpResV.panic _, fun _ _ h => by cases h⟩
    · exact ⟨_, hp, Or.inr he, fun _ _ h => by cases h⟩
  | .bodyExit hb he hs₀ hbody => fun s w hR hw => by
    rcases hs _ s hR inh _ w hw _ ⟨_, _, hb, he, _, hs₀, _, hbody, rfl⟩ with hp | ⟨e, hp, he⟩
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
    {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w' : World}
    {out' : Except (Exit World) (Env × World)} (D : ExecSpBody E Cl' f inh sl env ss w' out')
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ∀ w, WRel w' w → Inv ss env →
      ∃ out, ExecSpBody E Cl f inh sl env ss w out ∧
        SpResV (fun a' a => a' = a ∧ Inv [] a) out' out :=
  match D with
  | .nil => fun w hw hI => ⟨.ok (env, w), .nil, Or.inr ⟨⟨rfl, hI⟩, hw⟩⟩
  | .havoc hv h => fun w hw hI => by
    obtain ⟨w1, hv1, hw1⟩ := WRel.havoc hw hv
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h hm w1 hw1 hI
    exact ⟨out, .havoc hv1 hout, hres⟩
  | .step (s := s) (vals := vals) hc hr hk hb hs hsl h => fun w hw hI => by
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
    obtain ⟨w₃, hs₃, hsl₃, hw₃⟩ := WRel.slotHavoc id hw₂ hs hsl
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₃ (by rw [hfold]; exact hIn)
    exact ⟨out, .step hc hx (Kept.wrel hw hw₂ hk) (by rw [hfold]; exact hy) hs₃ hsl₃ hout, hres⟩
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
  | .call (args := args) (vs := vs) (vals := vals) (s := s) hi ha hws hdis hg hb hs hsl h =>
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
    obtain ⟨w₄, hs₄, hsl₄, hw₄⟩ := WRel.slotHavoc id hw₃ hs hsl
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₄ (by rw [hfold]; exact hIn)
    exact ⟨out, .call hi hx hws hdis hr (by rw [hfold]; exact hy) hs₄ hsl₄ hout, hres⟩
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
    {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w' : World}
    {out' : Except (Exit World) (Env × World)} (D : ExecSpBody E Cl' f inh sl env ss w' out')
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ∀ w, WRel w' w → EnvInt env →
      ∃ out, ExecSpBody E Cl f inh sl env ss w out ∧
        SpResV (fun a' a => a' = a ∧ EnvInt a) out' out :=
  ExecSpBody.refl_inv hcall (fun _ env => EnvInt env) (fun _ _ h => h)
    (fun _ _ _ vals he hv _ => fold_int _ _ he fun x hx => intVals_iff.mp hv _ (List.of_mem_zip hx).2)
    D hm

/-- A slot havoc before a block's terminator, of a world, is one of a related world. -/
theorem TermSp.wrel {E : SpEnv} {fn : String} {inh : List Nat} {b : Block} {env₂ : Env}
    {w₂' w₂ : World} (hw : WRel w₂' w₂) {r' : Except (Exit World) (Next × World)}
    (h : TermSp E fn inh b env₂ w₂' r') :
    ∃ w₃' w₃, SlotHavoc E fn inh w₂ w₃ ∧ (b.slotFree = false → w₃ = w₂) ∧ WRel w₃' w₃ ∧
      (runTerm env₂ b.term).exec E.I w₃' = some r' := by
  obtain ⟨w₃', hs, hsf, ht⟩ := h
  obtain ⟨w₃, hs₃, hsf₃, hw₃⟩ := WRel.slotHavoc id hw hs hsf
  exact ⟨w₃', w₃, hs₃, hsf₃, hw₃, ht⟩

/-- A function a step leaves alone is simulated by itself. -/
theorem SimSp.refl {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {f : Func}
    (hf : f.machine = true) : SimSp E Cl' Cl f f (fun s' s => s' = s ∧ EnvInt s.1) := by
  rintro ⟨env, prev, id⟩ s ⟨rfl, hint⟩ inh w' w hw r'
    ⟨b, env₁, hb, he, w₀', hs₀', out, hbody, hterm⟩
  have he_in := enter_world (w₂ := w) he
  have hint₁ := returns_enter_int hint prev b E.I w' env₁ w' he
  obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
  obtain ⟨out2, hbody2, hres⟩ :=
    ExecSpBody.refl hcall hbody (Func.machine_block hf hb) w₀ hw₀ hint₁
  rcases out with e | ⟨env₂, w₂⟩
  · simp only at hterm
    subst hterm
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hb he_in hs₀ hbody2)
    · rcases out2 with e2 | ⟨a, w2⟩
      · exact Or.inr ⟨e2, .bodyExit hb he_in hs₀ hbody2, hres⟩
      · exact hres.elim
  · simp only at hterm
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hb he_in hs₀ hbody2)
    rcases out2 with e2 | ⟨env₂', w₂'⟩
    · exact hres.elim
    obtain ⟨⟨rfl, hint₂⟩, hw₂⟩ := hres
    obtain ⟨w₃', w₃'', hs₂, hsf, hw₃', hterm⟩ := hterm.wrel hw₂
    have ht := Approx.runTerm env₂ b.term E.I _ w₃'' hw₃'
    rw [hterm] at ht
    rcases r' with e' | ⟨n', w₁'⟩
    · rcases hx : (runTerm env₂ b.term).exec E.I w₃'' with _ | (e3 | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht
        exact Or.inr ⟨e3, .termExit hb he_in hs₀ hbody2 hs₂ hsf hx, ht⟩
      · rw [hx] at ht; exact ht.elim
    · rcases hx : (runTerm env₂ b.term).exec E.I w₃'' with _ | (e3 | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht; exact ht.elim
      rw [hx] at ht
      obtain ⟨rfl, hw₃⟩ := ht
      obtain ⟨rfl, hn⟩ := runTerm_okQ env₂ b.term E.I w₃'' n' w₃ hx
      right
      cases n' with
      | goto e₃ d =>
        obtain rfl := hn e₃ d rfl
        exact ⟨(e₃, some id, d), w₃, fun out h => .goto hb he_in hs₀ hbody2 hs₂ hsf hx h,
          ⟨rfl, hint₂⟩, hw₃⟩
      | done vals =>
        have hn' := returns_runTerm hint₂ b.term E.I _ _ _ hx
        exact ⟨w₃, .done hb he_in hs₀ hbody2 hs₂ hsf hx, hw₃, hn'⟩

/-! ## The module of an environment does not matter to a function's body -/

mutual

theorem ExecSpBody.withM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody { E with m := M } Cl f inh sl env ss w out) :
    ExecSpBody E Cl f inh sl env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.withM h)
  | .step hc hr hk hb hs hsl h => .step hc hr hk hb hs hsl (ExecSpBody.withM h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb hs hsl h => .call hi ha hws hdis hg hb hs hsl (ExecSpBody.withM h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.withM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks { E with m := M } Cl f inh env prev id w out) :
    ExecSpBlocks E Cl f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb he hs₀ (ExecSpBody.withM hbody) hs₂ hsf ht (ExecSpBlocks.withM h)
  | .done hb he hs₀ hbody hs₂ hsf ht => .done hb he hs₀ (ExecSpBody.withM hbody) hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht =>
    .termExit hb he hs₀ (ExecSpBody.withM hbody) hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody => .bodyExit hb he hs₀ (ExecSpBody.withM hbody)

end

mutual

theorem ExecSpBody.ofM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) :
    ExecSpBody { E with m := M } Cl f inh sl env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.ofM h)
  | .step hc hr hk hb hs hsl h => .step hc hr hk hb hs hsl (ExecSpBody.ofM h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb hs hsl h => .call hi ha hws hdis hg hb hs hsl (ExecSpBody.ofM h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.ofM {E : SpEnv} {M : Module} {Cl : SpCallRel} {f : Func} {inh : List Nat}
    {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ExecSpBlocks { E with m := M } Cl f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb he hs₀ (ExecSpBody.ofM hbody) hs₂ hsf ht (ExecSpBlocks.ofM h)
  | .done hb he hs₀ hbody hs₂ hsf ht => .done hb he hs₀ (ExecSpBody.ofM hbody) hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht => .termExit hb he hs₀ (ExecSpBody.ofM hbody) hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody => .bodyExit hb he hs₀ (ExecSpBody.ofM hbody)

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

/-! ## Combinators for the kinds' simulations -/

/-- The oracle that returns `vals` from every call: a call of an `ExecSp` derivation that returns
    `vals` is its run, so a fact about every oracle's run of the statement holds of `vals`. -/
def constO (vals : List Val) : Oracle := fun _ _ => pure vals

theorem constO_intRet {vals : List Val} (h : IntVals vals) : (constO vals).IntRet :=
  fun _ _ _ => Returns.pure h

theorem _root_.Fe.Sonatina.Inst.mapOps_call {g : Operand → Operand} {i : Inst} {fn : String}
    {args : List Operand} (h : i.mapOps g = .call fn args) : ∃ a0, i = .call fn a0 ∧ args = a0.map g := by
  cases i <;> simp only [Inst.mapOps, reduceCtorEq, Inst.call.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

theorem _root_.Fe.Sonatina.Inst.mapOps_id (i : Inst) : i.mapOps id = i := by
  cases i <;> simp [Inst.mapOps]

theorem _root_.Fe.Sonatina.Stmt.mapOps_id (s : Stmt) : s.mapOps id = s := by
  simp [Stmt.mapOps, Inst.mapOps_id]

/-- Where a slot havoc may not follow a statement, it may not follow the statement read through an
    operand map that keeps immediates. -/
theorem sl_mapOps {g : Operand → Operand} (hg : ∀ b v, g (.imm b v) = .imm b v) (sl : Bool)
    (s : Stmt) : (sl && !s.slotWrite) = false → (sl && !(s.mapOps g).slotWrite) = false := by
  intro h
  cases hs : s.slotWrite
  · rw [hs] at h; simp only [Bool.not_false, Bool.and_true] at h; simp [h]
  · simp [Stmt.slotWrite_mapOps hg hs]

theorem sl_mapOps' {g : Operand → Operand} (hg : ∀ b v, g (.imm b v) = .imm b v) (sl : Bool)
    (s : Stmt) : (sl && !(s.mapOps g).slotWrite) = true → (sl && !s.slotWrite) = true := by
  intro h
  by_contra hne
  rw [sl_mapOps hg sl s (by simpa using hne)] at h
  cases h

/-- What a statement read through an operand map that keeps immediates keeps, the statement
    keeps. -/
theorem KeptBy.mapOps {g : Operand → Operand} (hg : ∀ b v, g (.imm b v) = .imm b v) {E : SpEnv}
    {f : String} {inh : List Nat} {s : Stmt} {b : Nat} (h : KeptBy E f inh (s.mapOps g) b) :
    KeptBy E f inh s b := by
  rcases h with h | h | ⟨hs, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨?_, h⟩)
    cases hx : s.slotWrite
    · rfl
    · rw [Stmt.slotWrite_mapOps hg hx] at hs; cases hs

/-- An output statement `s.mapOps g` against the input's `s`, whose operands it reads with the same
    values: the output's havocs before it move to the input, both run (a call by `CallLift`), the
    output's slot havoc after it is one of the input's, and the rest goes on from the results, of
    which every fact about every oracle's run of `s` holds.  The input may change a byte the output
    keeps (the slot words, where only the output writes below `64`): then it ends in the panic. -/
theorem ExecSpBody.step_map {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl)
    {fn : String} {inh : List Nat} {sl : Bool} {g : Operand → Operand}
    (hg : ∀ b v, g (.imm b v) = .imm b v) {s : Stmt} {os is : List Stmt}
    {e' e : Env} (hes : EnvSub e' e) (hint : EnvInt e) (hmach : s.inst.machine = true)
    (hmach' : (s.mapOps g).inst.machine = true)
    (hcong : ∀ a ∈ s.inst.args, opVal e (g a) = opVal e a) {Q : Env → Env → Prop}
    (hk : ∀ (vals : List Val) (w₂' w₂ : World) (out' : Except (Exit World) (Env × World)),
      IntVals vals → s.dsts.length = vals.length →
      (∀ P : List Val → Prop, (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e s)) → P vals) →
      (∀ P : List Val → Prop,
        (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e' (s.mapOps g))) → P vals) →
      WRel w₂' w₂ →
      ExecSpBody E Cl' fn inh (sl && !(s.mapOps g).slotWrite) ((s.dsts.zip vals).foldl bindStep e')
        os w₂' out' →
      ∃ out, ExecSpBody E Cl fn inh (sl && !(s.mapOps g).slotWrite)
        ((s.dsts.zip vals).foldl bindStep e) is w₂ out ∧ SpResV Q out' out)
    {w' w : World} (hw : WRel w' w) {out' : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl' fn inh sl e' (s.mapOps g :: os) w' out') :
    ∃ out, ExecSpBody E Cl fn inh sl e (s :: is) w out ∧ SpResV Q out' out := by
  by_cases hc : ∀ fn' args, s.inst ≠ .call fn' args
  · have hc' : ∀ fn' args, (s.mapOps g).inst ≠ .call fn' args := fun fn' args h => by
      obtain ⟨a0, h0, -⟩ := Inst.mapOps_call h
      exact hc _ _ h0
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hc'
    obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
    have h1 := (Approx.runInst hes (c' := E.c) (c := E.c) rfl _ hmach') E.I w1 w1i hw1
    have hrm : runInst E.c e (s.mapOps g).inst = runInst E.c e s.inst := runInst_mapOps E.c _ hcong
    rw [hrm] at h1
    rcases hcase with ⟨vals, w2, w2', env₂', hr', hk', hb', hs', hsl', D'⟩ | ⟨ex, hr', rfl⟩ |
      ⟨vals, w2, hr', hnk, rfl⟩
    · rw [hr'] at h1
      rcases hx : (runInst E.c e s.inst).exec E.I w1i with _ | (_ | ⟨vals₂, w2i⟩) <;>
        rw [hx] at h1
      · exact h1.elim
      · exact h1.elim
      obtain ⟨rfl, hw2⟩ := h1
      by_cases hki : Kept (KeptBy E fn inh s) w1i w2i
      swap
      · exact ⟨_, .havoc hvi (.clobber hc hx hki), SpResV.panic _⟩
      have hiv := returns_runInst hint E.c s.inst hmach E.I _ _ _ hx
      obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
      have hret : ∀ P : List Val → Prop,
          (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e s)) → P vals := fun P hP =>
        hP (constO vals) (constO_intRet hiv) E.I w1i vals w2i (by rw [runStmtO_inst hc]; exact hx)
      have hret' : ∀ P : List Val → Prop,
          (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e' (s.mapOps g))) → P vals :=
        fun P hP => hP (constO vals) (constO_intRet hiv) E.I w1 vals w2 (by
          rw [runStmtO_inst hc']; exact hr')
      obtain ⟨w3i, hs3, hsl3, hw3⟩ := WRel.slotHavoc (sl_mapOps hg sl s) hw2 hs' hsl'
      obtain ⟨out, hout, hres⟩ := hk vals w2' w3i out' hiv hl hret hret' hw3 D'
      exact ⟨out, .havoc hvi (.step hc hx hki (bind_exec_of hl) hs3 hsl3
        (hout.sl_mono (sl_mapOps' hg sl s))), hres⟩
    · rw [hr'] at h1
      rcases hx : (runInst E.c e s.inst).exec E.I w1i with _ | (ey | ⟨vals₂, w2i⟩) <;>
        rw [hx] at h1
      · exact h1.elim
      · exact ⟨_, .havoc hvi (.exit hc hx), Or.inr h1⟩
      · exact h1.elim
    · rw [hr'] at h1
      rcases hx : (runInst E.c e s.inst).exec E.I w1i with _ | (_ | ⟨vals₂, w2i⟩) <;>
        rw [hx] at h1
      · exact h1.elim
      · exact h1.elim
      exact ⟨_, .havoc hvi (.clobber hc hx
        (Kept.wrel_not hw1 h1.2 fun hk => hnk (hk.mono fun _ hb => KeptBy.mapOps hg hb))),
        SpResV.panic _⟩
  · push Not at hc
    obtain ⟨fn', args, hi⟩ := hc
    have hi' : (s.mapOps g).inst = .call fn' (args.map g) := by
      simp only [Stmt.mapOps, hi, Inst.mapOps]
    have hsw' : (sl && !(s.mapOps g).slotWrite) = sl := by
      rw [Stmt.slotWrite_call hi', Bool.not_false, Bool.and_true]
    have hcg : ∀ a ∈ args, opVal e (g a) = opVal e a := fun a ha =>
      hcong a (by rw [hi]; exact ha)
    have hmap : (args.map g).mapM (evalOperand e) = args.mapM (evalOperand e) :=
      mapM_map_eq fun a ha => (ev_congr (hcg a ha)).1
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_call D hi'
    obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
    have hargs : ∀ {vs : List Val}, ((args.map g).mapM (evalOperand e')).exec E.I w1 =
        some (.ok (vs, w1)) → (args.mapM (evalOperand e)).exec E.I w1i = some (.ok (vs, w1i)) ∧
          IntVals vs := fun ha => by
      have h1 := (Approx.mapM' (Approx.evalOperand hes) (args.map g)) E.I w1 w1i hw1
      rw [ha, hmap] at h1
      rcases hx : (args.mapM (evalOperand e)).exec E.I w1i with _ | (_ | ⟨vs₂, w₂⟩) <;>
        rw [hx] at h1
      · exact h1.elim
      · exact h1.elim
      obtain ⟨rfl, -⟩ := h1
      obtain rfl := QuietM.world (QuietM.mapM (QuietM.evalOperand e) args) hx
      exact ⟨rfl, returns_evalOperands hint args E.I _ _ _ hx⟩
    rcases hcase with ⟨vs, vals, ws, w2, w2', env₂', ha, hws, hdis, hg', hb', hs', hsl', D'⟩ |
      ⟨vs, ws, ex, ha, hws, hdis, hg', rfl⟩
    · obtain ⟨hxa, hvsi⟩ := hargs ha
      obtain ⟨r, hr, hres, hintr⟩ := hcall _ _ _ _ _ hg' _ hw1 hvsi
      rcases hres with rfl | hres
      · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
      rcases r with ex | ⟨vals₂, w2i⟩
      · exact hres.elim
      obtain ⟨rfl, hw2⟩ := hres
      have hiv := hintr _ _ rfl
      obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
      have hret : ∀ P : List Val → Prop,
          (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e s)) → P vals := fun P hP =>
        hP (constO vals) (constO_intRet hiv) E.I w1i vals w1i (by
          simp only [runStmtO, hi, Fe.M.exec_bind, hxa, constO, Fe.M.exec_pure])
      have hret' : ∀ P : List Val → Prop,
          (∀ o : Oracle, o.IntRet → Returns P (runStmtO o E.c e' (s.mapOps g))) → P vals :=
        fun P hP => hP (constO vals) (constO_intRet hiv) E.I w1 vals w1 (by
          simp only [runStmtO, hi', Fe.M.exec_bind, ha, constO, Fe.M.exec_pure])
      obtain ⟨w3i, hs3, hsl3, hw3⟩ := WRel.slotHavoc id hw2 hs' hsl'
      obtain ⟨out, hout, hres⟩ :=
        hk vals w2' w3i out' hiv hl hret hret' hw3 (by rw [hsw']; exact D')
      rw [hsw'] at hout
      exact ⟨out, .havoc hvi (.call hi hxa hws hdis hr (bind_exec_of hl) hs3 hsl3 hout), hres⟩
    · obtain ⟨hxa, hvsi⟩ := hargs ha
      obtain ⟨r, hr, hres, -⟩ := hcall _ _ _ _ _ hg' _ hw1 hvsi
      rcases hres with rfl | hres
      · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
      rcases r with ey | ⟨vals₂, w2i⟩
      · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), Or.inr hres⟩
      · exact hres.elim

/-- A derivation of a function depends on its name only through its reserve and its slots. -/
theorem ExecSpBody.rename {E : SpEnv} {Cl : SpCallRel} {fn fn' : String} (h : E.Res fn = E.Res fn')
    (hs : E.Slots fn = E.Slots fn') {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt}
    {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl env ss w out) : ExecSpBody E Cl fn' inh sl env ss w out :=
  match D with
  | .nil => .nil
  | .havoc hv h' => .havoc (h ▸ hv) (ExecSpBody.rename h hs h')
  | .step hc hr hk hb hs' hsl h' =>
    .step hc hr (by unfold KeptBy; rw [← h, ← hs]; exact hk) hb
      (by unfold SlotHavoc; rw [← h, ← hs]; exact hs') hsl (ExecSpBody.rename h hs h')
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr (by unfold KeptBy; rw [← h, ← hs]; exact hk)
  | .call hi ha hws hdis hg hb hs' hsl h' =>
    .call hi ha (by rw [← h, ← hs]; exact hws) hdis hg hb
      (by unfold SlotHavoc; rw [← h, ← hs]; exact hs') hsl (ExecSpBody.rename h hs h')
  | .callExit hi ha hws hdis hg => .callExit hi ha (by rw [← h, ← hs]; exact hws) hdis hg

/-- The input alone through a statement that is no call and leaves the world as it was. -/
theorem ExecSpBody.cons_quiet {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat}
    {sl : Bool} {s : Stmt} {is : List Stmt} {e : Env} {vals : List Val} {w : World}
    {out : Except (Exit World) (Env × World)} (hc : ∀ g args, s.inst ≠ .call g args)
    (hr : (runInst E.c e s.inst).exec E.I w = some (.ok (vals, w)))
    (hl : s.dsts.length = vals.length)
    (D : ExecSpBody E Cl fn inh (sl && !s.slotWrite) ((s.dsts.zip vals).foldl bindStep e) is w
      out) :
    ExecSpBody E Cl fn inh sl e (s :: is) w out :=
  .step hc hr (Kept.refl _ _) (bind_exec_of hl) (Havoc.refl _ _ _) (fun _ => rfl) D

/-- A derivation over `xs ++ ys`: one over `xs`, then, if it ends `ok`, one over `ys`. -/
theorem ExecSpBody.split' {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss0 : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl env ss0 w out) :
    ∀ (xs ys : List Stmt), ss0 = xs ++ ys →
      ∃ mid, ExecSpBody E Cl fn inh sl env xs w mid ∧
        match mid with
        | .error x => out = .error x
        | .ok (e₂, w₂) => ExecSpBody E Cl fn inh (slAfter sl xs) e₂ ys w₂ out :=
  match D with
  | .nil => fun xs ys h => by
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨_, .nil, by rw [slAfter_nil]; exact .nil⟩
  | .havoc hv h => fun xs ys hss => by
    cases xs with
    | nil => subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .havoc hv h⟩
    | cons x xs =>
      obtain ⟨mid, h1, h2⟩ := ExecSpBody.split' h (x :: xs) ys hss
      exact ⟨mid, .havoc hv h1, h2⟩
  | .step hc hr hk hb hs hsl h => fun xs ys hss => by
    cases xs with
    | nil => subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .step hc hr hk hb hs hsl h⟩
    | cons x xs =>
      rw [List.cons_append] at hss
      have hc' := List.cons.inj hss
      obtain rfl := hc'.1
      obtain ⟨mid, h1, h2⟩ := ExecSpBody.split' h xs ys hc'.2
      refine ⟨mid, .step hc hr hk hb hs hsl h1, ?_⟩
      rcases mid with x' | ⟨e₂, w₂⟩
      · exact h2
      · rw [slAfter_cons]; exact h2
  | .exit hc hr => fun xs ys hss => by
    cases xs with
    | nil => subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .exit hc hr⟩
    | cons x xs =>
      rw [List.cons_append] at hss
      obtain rfl := (List.cons.inj hss).1
      exact ⟨_, .exit hc hr, rfl⟩
  | .clobber hc hr hk => fun xs ys hss => by
    cases xs with
    | nil => subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .clobber hc hr hk⟩
    | cons x xs =>
      rw [List.cons_append] at hss
      obtain rfl := (List.cons.inj hss).1
      exact ⟨_, .clobber hc hr hk, rfl⟩
  | .call hi ha hws hdis hg hb hs hsl h => fun xs ys hss => by
    cases xs with
    | nil =>
      subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .call hi ha hws hdis hg hb hs hsl h⟩
    | cons x xs =>
      rw [List.cons_append] at hss
      have hc' := List.cons.inj hss
      obtain rfl := hc'.1
      obtain ⟨mid, h1, h2⟩ := ExecSpBody.split' h xs ys hc'.2
      refine ⟨mid, .call hi ha hws hdis hg hb hs hsl h1, ?_⟩
      rcases mid with x' | ⟨e₂, w₂⟩
      · exact h2
      · rw [slAfter_cons, Stmt.slotWrite_call hi, Bool.not_false, Bool.and_true]; exact h2
  | .callExit hi ha hws hdis hg => fun xs ys hss => by
    cases xs with
    | nil => subst hss; exact ⟨_, .nil, by rw [slAfter_nil]; exact .callExit hi ha hws hdis hg⟩
    | cons x xs =>
      rw [List.cons_append] at hss
      obtain rfl := (List.cons.inj hss).1
      exact ⟨_, .callExit hi ha hws hdis hg, rfl⟩

theorem ExecSpBody.split {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    {env : Env} {xs ys : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl env (xs ++ ys) w out) :
    ∃ mid, ExecSpBody E Cl fn inh sl env xs w mid ∧
      match mid with
      | .error x => out = .error x
      | .ok (e₂, w₂) => ExecSpBody E Cl fn inh (slAfter sl xs) e₂ ys w₂ out :=
  ExecSpBody.split' D xs ys rfl

/-- How a block ends from its body's outcome: an exit is the block's, else its terminator runs
    after a slot havoc where the block is `slotFree`. -/
def TermOut (E : SpEnv) (fn : String) (inh : List Nat) (b : Block) :
    Except (Exit World) (Env × World) → Except (Exit World) (Next × World) → Prop
  | .error x, r => r = .error x
  | .ok (env, w), r => TermSp E fn inh b env w r

/-- The input's run once its block `b` (`ib`)'s terminator runs from `env₂` at `w₃`, then on. -/
def AfterTerm (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (ib : Block)
    (env₂ : Env) (w₃ : World) (out : Except (Exit World) (List Val × World)) : Prop :=
  ∃ r, (runTerm env₂ ib.term).exec E.I w₃ = some r ∧
    match r with
    | .error x => out = .error x
    | .ok (.done v, w₄) => out = .ok (v, w₄)
    | .ok (.goto env₃ d, w₄) => ExecSpBlocks E Cl f inh env₃ (some b) d w₄ out

/-- The input's run once the body of its block `b` (`ib`) ends in `ob`: a slot havoc where the
    block is `slotFree`, the terminator, then on. -/
def AfterBody (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (ib : Block) :
    Except (Exit World) (Env × World) → Except (Exit World) (List Val × World) → Prop
  | .error x, out => out = .error x
  | .ok (env₂, w₂), out => ∃ w₃, SlotHavoc E f.name inh w₂ w₃ ∧ (ib.slotFree = false → w₃ = w₂) ∧
      AfterTerm E Cl f inh b ib env₂ w₃ out

/-- A block's entry, a slot havoc, a body derivation and what follows it are a run from the
    block's state. -/
theorem spFrom_of_body {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {b : Nat} {ib : Block} {e₁ : Env} {w w₀ : World}
    {ob : Except (Exit World) (Env × World)} {out : Except (Exit World) (List Val × World)}
    (hib : f.block? b = some ib) (he : (enter env prev ib).exec E.I w = some (.ok (e₁, w)))
    (hs₀ : SlotHavoc E f.name inh w w₀) (hbody : ExecSpBody E Cl f.name inh true e₁ ib.body w₀ ob)
    (ha : AfterBody E Cl f inh b ib ob out) : SpFrom E Cl f inh (env, prev, b) w out := by
  rcases ob with x | ⟨env₂, w₂⟩
  · cases ha; exact .bodyExit hib he hs₀ hbody
  · obtain ⟨w₃, hs₂, hsf, r, hr, hm⟩ := ha
    rcases r with x | ⟨n, w₄⟩
    · cases hm; exact .termExit hib he hs₀ hbody hs₂ hsf hr
    · obtain ⟨rfl, hn⟩ := runTerm_okQ env₂ ib.term E.I w₃ n w₄ hr
      cases n with
      | goto env₃ d =>
        obtain rfl := hn env₃ d rfl
        exact .goto hib he hs₀ hbody hs₂ hsf hr hm
      | done v =>
        cases hm
        exact .done hib he hs₀ hbody hs₂ hsf hr

/-- A block's outcome and what follows it are a run from the block's state. -/
theorem BlockStep.spFrom {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {s : BState}
    {w : World} {r : Except (Exit World) (Next × World)} (h : BlockStep E Cl f inh s w r)
    {out : Except (Exit World) (List Val × World)}
    (hn : match r with
      | .error x => out = .error x
      | .ok (.done v, w₁) => out = .ok (v, w₁)
      | .ok (.goto env d, w₁) => ExecSpBlocks E Cl f inh env (some s.2.2) d w₁ out) :
    SpFrom E Cl f inh s w out := by
  obtain ⟨b, e₁, hb, he, w₀, hs₀, ob, hbody, ht⟩ := h
  refine spFrom_of_body hb he hs₀ hbody ?_
  rcases ob with x | ⟨env₂, w₂⟩
  · simp only at ht; subst ht; exact hn
  · obtain ⟨w₃, hs₂, hsf, ht⟩ := ht
    exact ⟨w₃, hs₂, hsf, r, ht, by rcases r with x | ⟨_ | _, _⟩ <;> exact hn⟩

/-- The input from `s` at `w` reaches `t` at `w₁` through whole blocks. -/
inductive Reach (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) :
    BState → World → BState → World → Prop
  | refl (s : BState) (w : World) : Reach E Cl f inh s w s w
  | step {s : BState} {w : World} {env : Env} {d : Nat} {w₂ : World} {t : BState} {w₁ : World}
      (h : BlockStep E Cl f inh s w (.ok (.goto env d, w₂)))
      (hr : Reach E Cl f inh (env, some s.2.2, d) w₂ t w₁) : Reach E Cl f inh s w t w₁

theorem Reach.spFrom {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {s t : BState}
    {w w₁ : World} (h : Reach E Cl f inh s w t w₁) {out : Except (Exit World) (List Val × World)}
    (ht : SpFrom E Cl f inh t w₁ out) : SpFrom E Cl f inh s w out := by
  induction h with
  | refl => exact ht
  | step hb _ ih => exact hb.spFrom (ih ht)

theorem Reach.trans {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {s t u : BState}
    {w w₁ w₂ : World} (h₁ : Reach E Cl f inh s w t w₁) (h₂ : Reach E Cl f inh t w₁ u w₂) :
    Reach E Cl f inh s w u w₂ := by
  induction h₁ with
  | refl => exact h₂
  | step hb _ ih => exact .step hb (ih h₂)

theorem BlockStep.mono {E : SpEnv} {Cl Cl₂ : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl₂ i g a w r) {f : Func} {inh : List Nat} {s : BState}
    {w : World} {r : Except (Exit World) (Next × World)} (h : BlockStep E Cl f inh s w r) :
    BlockStep E Cl₂ f inh s w r :=
  let ⟨b, e₁, hb, he, w₀, hs₀, ob, hbody, ht⟩ := h
  ⟨b, e₁, hb, he, w₀, hs₀, ob, ExecSpBody.mono hCl hbody, ht⟩

theorem Reach.mono {E : SpEnv} {Cl Cl₂ : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl₂ i g a w r) {f : Func} {inh : List Nat} {s t : BState}
    {w w₁ : World} (h : Reach E Cl f inh s w t w₁) : Reach E Cl₂ f inh s w t w₁ := by
  induction h with
  | refl => exact .refl _ _
  | step hb _ ih => exact .step (hb.mono hCl) ih

/-- The states the input reaches once its block `b` (`ib`)'s terminator runs from `env₂` at `w₃`:
    through the terminator, then whole blocks. -/
def AfterTermR (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (ib : Block)
    (env₂ : Env) (w₃ : World) (t : BState) (w₁ : World) : Prop :=
  ∃ env₃ d w₄, (runTerm env₂ ib.term).exec E.I w₃ = some (.ok (.goto env₃ d, w₄)) ∧
    Reach E Cl f inh (env₃, some b, d) w₄ t w₁

/-- The states the input reaches once the body of its block `b` (`ib`) ends in `ob`: through a slot
    havoc where the block is `slotFree`, the terminator, then whole blocks. -/
def AfterBodyR (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (ib : Block) :
    Except (Exit World) (Env × World) → BState → World → Prop
  | .error _, _, _ => False
  | .ok (env₂, w₂), t, w₁ => ∃ w₃, SlotHavoc E f.name inh w₂ w₃ ∧ (ib.slotFree = false → w₃ = w₂) ∧
      AfterTermR E Cl f inh b ib env₂ w₃ t w₁

/-- A block's entry, a slot havoc, a body derivation and the states reached after it are reached
    from the block's state. -/
theorem reach_of_body {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {env : Env}
    {prev : Option Nat} {b : Nat} {ib : Block} {e₁ : Env} {w w₀ : World}
    {ob : Except (Exit World) (Env × World)} {t : BState} {w₁ : World}
    (hib : f.block? b = some ib) (he : (enter env prev ib).exec E.I w = some (.ok (e₁, w)))
    (hs₀ : SlotHavoc E f.name inh w w₀) (hbody : ExecSpBody E Cl f.name inh true e₁ ib.body w₀ ob)
    (ha : AfterBodyR E Cl f inh b ib ob t w₁) : Reach E Cl f inh (env, prev, b) w t w₁ := by
  rcases ob with x | ⟨env₂, w₂⟩
  · exact ha.elim
  · obtain ⟨w₃, hs₂, hsf, env₃, d, w₄, ht, hr⟩ := ha
    exact .step ⟨ib, e₁, hib, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩ hr

/-- The input's states after a body reach what its run after the body does. -/
theorem AfterBodyR.after {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {b : Nat}
    {ib : Block} {ob : Except (Exit World) (Env × World)} {t : BState} {w₁ : World}
    (ha : AfterBodyR E Cl f inh b ib ob t w₁) {out : Except (Exit World) (List Val × World)}
    (ht : SpFrom E Cl f inh t w₁ out) : AfterBody E Cl f inh b ib ob out := by
  rcases ob with x | ⟨env₂, w₂⟩
  · exact ha.elim
  · obtain ⟨w₃, hs₂, hsf, env₃, d, w₄, hx, hr⟩ := ha
    exact ⟨w₃, hs₂, hsf, _, hx, hr.spFrom ht⟩

/-- What the input's run gives for an output block's outcome `r'`, where `P` says how the run may
    end and `G` which states it may reach: the panic, an end like the block's, or a state `G`
    allows related to the block's next one. -/
def SimOut (R : BState → BState → Prop) (id' : Nat)
    (P : Except (Exit World) (List Val × World) → Prop) (G : BState → World → Prop)
    (r' : Except (Exit World) (Next × World)) : Prop :=
  P (.error (.panic spillClobbered)) ∨
    match r' with
    | .error e' => ∃ e, P (.error e) ∧ ExitRel e' e
    | .ok (.done v, w₁') => ∃ w₁, P (.ok (v, w₁)) ∧ WRel w₁' w₁ ∧ IntVals v
    | .ok (.goto env d, w₁') => ∃ t w₁, G t w₁ ∧ R (env, some id', d) t ∧ WRel w₁' w₁

theorem SimOut.mono {R : BState → BState → Prop} {id' : Nat}
    {P P' : Except (Exit World) (List Val × World) → Prop} {G G' : BState → World → Prop}
    {r' : Except (Exit World) (Next × World)} (h : SimOut R id' P G r')
    (hP : ∀ out, P out → P' out) (hG : ∀ t w₁, G t w₁ → G' t w₁) : SimOut R id' P' G' r' := by
  rcases h with h | h
  · exact Or.inl (hP _ h)
  right
  rcases r' with e' | ⟨n, w₁'⟩
  · obtain ⟨e, he, hx⟩ := h; exact ⟨e, hP _ he, hx⟩
  cases n with
  | done v => obtain ⟨w₁, h1, h2, h3⟩ := h; exact ⟨w₁, hP _ h1, h2, h3⟩
  | goto env d =>
    obtain ⟨t, w₁, h1, h2, h3⟩ := h
    exact ⟨t, w₁, hG _ _ h1, h2, h3⟩

/-- `SimStepSp` with the states the input reaches through whole blocks. -/
abbrev SimStepR (E : SpEnv) (Cl : SpCallRel) (f : Func) (R : BState → BState → Prop) (id' : Nat)
    (inh : List Nat) (s : BState) (w : World) (r' : Except (Exit World) (Next × World)) : Prop :=
  SimOut R id' (SpFrom E Cl f inh s w) (Reach E Cl f inh s w) r'

/-- `SimSp` where the input reaches the related state through whole blocks. -/
def SimSpR (E : SpEnv) (Cl' Cl : SpCallRel) (f' f : Func) (R : BState → BState → Prop) : Prop :=
  ∀ s' s, R s' s → ∀ inh w' w, WRel w' w → ∀ r', BlockStep E Cl' f' inh s' w' r' →
    SimStepR E Cl f R s'.2.2 inh s w r'

theorem SimSpR.simSp {E : SpEnv} {Cl' Cl : SpCallRel} {f' f : Func} {R : BState → BState → Prop}
    (h : SimSpR E Cl' Cl f' f R) : SimSp E Cl' Cl f' f R := fun s' s hR inh w' w hw r' hb =>
  (h s' s hR inh w' w hw r' hb).mono (fun _ h => h) fun _ _ hr _ ht => hr.spFrom ht

theorem SimSpR.mono {E : SpEnv} {Cl' Cl Cl₂ : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl₂ i g a w r) {f' f : Func} {R : BState → BState → Prop}
    (h : SimSpR E Cl' Cl f' f R) : SimSpR E Cl' Cl₂ f' f R := fun s' s hR inh w' w hw r' hb =>
  (h s' s hR inh w' w hw r' hb).mono (fun _ h => ExecSpBlocks.mono hCl h)
    fun _ _ h => h.mono hCl

/-- `FuncSimSp` where the input reaches the related states through whole blocks. -/
def FuncSimSpR (E : SpEnv) (Cl' Cl : SpCallRel) (f' f : Func) (R : BState → BState → Prop) :
    Prop :=
  f'.params = f.params ∧ SimSpR E Cl' Cl f' f R ∧
    ∀ entry', f'.blocks.head? = some entry' → ∃ entry, f.blocks.head? = some entry ∧
      ∀ args, IntVals args → ∀ I w w₁ env, (bind {} f.params args).exec I w = some (.ok (env, w₁)) →
        R (env, none, entry'.id) (env, none, entry.id)

theorem FuncSimSpR.funcSimSp {E : SpEnv} {Cl' Cl : SpCallRel} {f' f : Func}
    {R : BState → BState → Prop} (h : FuncSimSpR E Cl' Cl f' f R) : FuncSimSp E Cl' Cl f' f R :=
  ⟨h.1, h.2.1.simSp, h.2.2⟩

theorem FuncSimSpR.mono {E : SpEnv} {Cl' Cl Cl₂ : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl₂ i g a w r) {f' f : Func} {R : BState → BState → Prop}
    (h : FuncSimSpR E Cl' Cl f' f R) : FuncSimSpR E Cl' Cl₂ f' f R :=
  ⟨h.1, h.2.1.mono hCl, h.2.2⟩

/-- A block: the input's body derivation related to the output's, the output's slot havoc before
    its terminator one of the input's (the input block is `slotFree` where the output's is), and
    each outcome of the output's terminator from related end states matched by the input's
    terminator and what follows. -/
theorem SimOut.of_body {E : SpEnv} {Cl : SpCallRel} {f : Func} {R : BState → BState → Prop}
    {id' : Nat} {inh : List Nat} {b : Nat} {ib ob : Block} {e₁ : Env} {w : World}
    {P : Except (Exit World) (List Val × World) → Prop} {G : BState → World → Prop}
    (hP : ∀ ob' out, ExecSpBody E Cl f.name inh true e₁ ib.body w ob' →
      AfterBody E Cl f inh b ib ob' out → P out)
    (hG : ∀ ob' t w₁, ExecSpBody E Cl f.name inh true e₁ ib.body w ob' →
      AfterBodyR E Cl f inh b ib ob' t w₁ → G t w₁)
    {Q : Env → Env → Prop} {out' out : Except (Exit World) (Env × World)}
    (hbody : ExecSpBody E Cl f.name inh true e₁ ib.body w out) (hres : SpResV Q out' out)
    (hsf : ib.slotFree = false → ob.slotFree = false)
    {r' : Except (Exit World) (Next × World)} (hout' : TermOut E f.name inh ob out' r')
    (hterm : ∀ env₂' env₂ w₂' w₂ r', Q env₂' env₂ → WRel w₂' w₂ →
      (runTerm env₂' ob.term).exec E.I w₂' = some r' →
      SimOut R id' (AfterTerm E Cl f inh b ib env₂ w₂) (AfterTermR E Cl f inh b ib env₂ w₂) r') :
    SimOut R id' P G r' := by
  rcases hres with rfl | hres
  · exact Or.inl (hP _ _ hbody rfl)
  rcases out' with x' | ⟨env₂', w₂'⟩ <;> rcases out with x | ⟨env₂, w₂⟩
  · simp only [TermOut] at hout' hres
    subst hout'
    exact Or.inr ⟨x, hP _ _ hbody rfl, hres⟩
  · exact hres.elim
  · exact hres.elim
  · simp only [TermOut] at hout' hres
    obtain ⟨w₃', hs', hsf', ht'⟩ := hout'
    obtain ⟨w₃, hs₃, hsf₃, hw₃⟩ := WRel.slotHavoc hsf hres.2 hs' hsf'
    exact (hterm _ _ _ _ _ hres.1 hw₃ ht').mono (fun o h => hP _ _ hbody ⟨w₃, hs₃, hsf₃, h⟩)
      fun t w₁ h => hG _ _ _ hbody ⟨w₃, hs₃, hsf₃, h⟩

/-- The terminators: the output's approximated by the input's, each output target related to a
    state that the input reaches from its target, at the same world. -/
theorem SimOut.of_term {E : SpEnv} {Cl : SpCallRel} {f : Func} {R : BState → BState → Prop}
    {id' : Nat} {inh : List Nat} {b : Nat} {ib : Block} {env₂' env₂ : Env} {w₂' w₂ : World}
    (hw : WRel w₂' w₂) {t' : Term} {T : Nat → Nat → Prop}
    (happ : Approx (NextTgt (fun a c => a = env₂' ∧ c = env₂) T) (runTerm env₂' t')
      (runTerm env₂ ib.term))
    (hint : EnvInt env₂) {S : Next → Prop} (hS : Returns S (runTerm env₂ ib.term))
    (hgoto : ∀ d' d, T d' d → S (.goto env₂ d) → d ∈ ib.term.succs → ∀ w₃, ∃ t,
      Reach E Cl f inh (env₂, some b, d) w₃ t w₃ ∧ R (env₂', some id', d') t)
    {r' : Except (Exit World) (Next × World)} (hr' : (runTerm env₂' t').exec E.I w₂' = some r') :
    SimOut R id' (AfterTerm E Cl f inh b ib env₂ w₂) (AfterTermR E Cl f inh b ib env₂ w₂) r' := by
  have h := (Approx.strengthen (Approx.strengthen happ hS) (returns_runTerm hint ib.term)) E.I w₂'
    w₂ hw
  rw [hr'] at h
  rcases hx : (runTerm env₂ ib.term).exec E.I w₂ with _ | (ey | ⟨n, w₃⟩) <;> rw [hx] at h
  · rcases r' with _ | _ <;> exact h.elim
  · rcases r' with e' | _
    · exact Or.inr ⟨ey, ⟨_, hx, rfl⟩, h⟩
    · exact h.elim
  rcases r' with e' | ⟨n', w₃'⟩
  · exact h.elim
  obtain ⟨⟨⟨hn, hs⟩, hok⟩, hw₃⟩ := h
  right
  rcases n' with ⟨ea, d'⟩ | v' <;> rcases n with ⟨eb, d⟩ | v <;> simp only [NextTgt] at hn
  · obtain ⟨⟨rfl, rfl⟩, hT⟩ := hn
    obtain ⟨-, hd⟩ := hok
    obtain ⟨t, hpre, hR⟩ := hgoto d' d hT hs hd w₃
    exact ⟨t, w₃, ⟨_, _, _, hx, hpre⟩, hR, hw₃⟩
  · subst hn
    exact ⟨w₃, ⟨_, hx, rfl⟩, hw₃, hok⟩

/-- Entering a block against the input's, from an approximation of the two entries. -/
theorem enter_of_approx {S : Env → Env → Prop} {env' env : Env} {prev' prev : Option Nat}
    {ob ib : Block} (h : Approx S (enter env' prev' ob) (enter env prev ib)) {I : ExecutionEnv}
    {w' w : World} (hw : WRel w' w) {e₁' : Env}
    (he' : (enter env' prev' ob).exec I w' = some (.ok (e₁', w'))) :
    ∃ e₁, (enter env prev ib).exec I w = some (.ok (e₁, w)) ∧ S e₁' e₁ := by
  have h1 := h I w' w hw
  rw [he'] at h1
  rcases hx : (enter env prev ib).exec I w with _ | (_ | ⟨e₁, w₁⟩) <;> rw [hx] at h1
  · exact h1.elim
  · exact h1.elim
  obtain rfl := QuietM.world (QuietM.enter env prev ib) hx
  exact ⟨e₁, rfl, h1.1⟩

/-! ## Composing with a function that runs block for block -/

/-- How a block of `f₁` and the block of `f` it runs as end: alike, at the same world, a jump to
    states related by `R`. -/
def LockNext (R : BState → BState → Prop) (id₁ id : Nat) :
    Except (Exit World) (Next × World) → Except (Exit World) (Next × World) → Prop
  | .ok (.goto e₁ d₁, w₁), .ok (.goto e d, w) => w₁ = w ∧ R (e₁, some id₁, d₁) (e, some id, d)
  | .ok (.done v₁, w₁), .ok (.done v, w) => v₁ = v ∧ w₁ = w
  | .error x₁, .error x => x₁ = x
  | _, _ => False

/-- `R` relates states of `f₁` to states of `f` whose block runs as `f₁`'s does. -/
def Lock (E : SpEnv) (Cl : SpCallRel) (f₁ f : Func) (R : BState → BState → Prop) : Prop :=
  ∀ s₁ s, R s₁ s → ∀ inh w r₁, BlockStep E Cl f₁ inh s₁ w r₁ →
    ∃ r, BlockStep E Cl f inh s w r ∧ LockNext R s₁.2.2 s.2.2 r₁ r

/-- A run of `f₁` is a run of `f` from a related state. -/
theorem Lock.spFrom {E : SpEnv} {Cl : SpCallRel} {f₁ f : Func} {R : BState → BState → Prop}
    (hL : Lock E Cl f₁ f R) {inh : List Nat} {env₁ : Env} {prev₁ : Option Nat} {id₁ : Nat}
    {w : World} {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks E Cl f₁ inh env₁ prev₁ id₁ w out) :
    ∀ s, R (env₁, prev₁, id₁) s → SpFrom E Cl f inh s w out :=
  match D with
  | .goto hb he hs₀ hbody hs₂ hsf ht h => fun s hR => by
    obtain ⟨r, hr, hn⟩ := hL _ s hR inh w _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩
    rcases r with x | ⟨⟨e, d⟩ | v, w₂⟩ <;> simp only [LockNext] at hn
    obtain ⟨rfl, hR'⟩ := hn
    exact hr.spFrom (Lock.spFrom hL h _ hR')
  | .done hb he hs₀ hbody hs₂ hsf ht => fun s hR => by
    obtain ⟨r, hr, hn⟩ := hL _ s hR inh w _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩
    rcases r with x | ⟨⟨e, d⟩ | v, w₂⟩ <;> simp only [LockNext] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact hr.spFrom rfl
  | .termExit hb he hs₀ hbody hs₂ hsf ht => fun s hR => by
    obtain ⟨r, hr, hn⟩ := hL _ s hR inh w _ ⟨_, _, hb, he, _, hs₀, _, hbody, _, hs₂, hsf, ht⟩
    rcases r with x | ⟨⟨e, d⟩ | v, w₂⟩ <;> simp only [LockNext] at hn
    subst hn
    exact hr.spFrom rfl
  | .bodyExit hb he hs₀ hbody => fun s hR => by
    obtain ⟨r, hr, hn⟩ := hL _ s hR inh w _ ⟨_, _, hb, he, _, hs₀, _, hbody, rfl⟩
    rcases r with x | ⟨⟨e, d⟩ | v, w₂⟩ <;> simp only [LockNext] at hn
    subst hn
    exact hr.spFrom rfl

/-- What `f₁` reaches, `f` reaches from a related state, to a related state. -/
theorem Lock.reach {E : SpEnv} {Cl : SpCallRel} {f₁ f : Func} {R : BState → BState → Prop}
    (hL : Lock E Cl f₁ f R) {inh : List Nat} {s₁ t₁ : BState} {w w₁ : World}
    (h : Reach E Cl f₁ inh s₁ w t₁ w₁) : ∀ s, R s₁ s → ∃ t, Reach E Cl f inh s w t w₁ ∧ R t₁ t := by
  induction h with
  | refl => exact fun s hR => ⟨s, .refl _ _, hR⟩
  | step hb _ ih =>
    intro s hR
    obtain ⟨r, hr, hn⟩ := hL _ s hR inh _ _ hb
    rcases r with x | ⟨⟨e, d⟩ | v, w₂⟩ <;> simp only [LockNext] at hn
    obtain ⟨rfl, hR'⟩ := hn
    obtain ⟨t, ht, hRt⟩ := ih _ hR'
    exact ⟨t, .step hr ht, hRt⟩

/-- A simulation of `f₁` by `f'` and one of `f` by `f₁` that runs block for block compose. -/
theorem SimSpR.lock {E : SpEnv} {Cl' Cl : SpCallRel} {f' f₁ f : Func}
    {R₁ R₂ : BState → BState → Prop} (h₁ : SimSpR E Cl' Cl f' f₁ R₁) (h₂ : Lock E Cl f₁ f R₂) :
    SimSpR E Cl' Cl f' f (fun s' s => ∃ s₁, R₁ s' s₁ ∧ R₂ s₁ s) := by
  rintro s' s ⟨s₁, hR₁, hR₂⟩ inh w' w hw r' hb
  have hl : ∀ out, SpFrom E Cl f₁ inh s₁ w out → SpFrom E Cl f inh s w out :=
    fun _ h => h₂.spFrom h s hR₂
  rcases h₁ s' s₁ hR₁ inh w' w hw r' hb with hp | h
  · exact Or.inl (hl _ hp)
  right
  rcases r' with e' | ⟨n, w₁'⟩
  · obtain ⟨e, he, hx⟩ := h; exact ⟨e, hl _ he, hx⟩
  cases n with
  | done v => obtain ⟨w₁, h1, h2, h3⟩ := h; exact ⟨w₁, hl _ h1, h2, h3⟩
  | goto env d =>
    obtain ⟨t₁, w₁, hr, hRt, hw₁⟩ := h
    obtain ⟨t, hrt, hR₂t⟩ := h₂.reach hr s hR₂
    exact ⟨t, w₁, hrt, ⟨t₁, hRt, hR₂t⟩, hw₁⟩

/-- The composition from the entries. -/
theorem FuncSimSpR.lock {E : SpEnv} {Cl' Cl : SpCallRel} {f' f₁ f : Func}
    {R₁ R₂ : BState → BState → Prop} (h₁ : FuncSimSpR E Cl' Cl f' f₁ R₁) (h₂ : Lock E Cl f₁ f R₂)
    (hpar : f₁.params = f.params)
    (hent : ∀ e₁, f₁.blocks.head? = some e₁ → ∃ e, f.blocks.head? = some e ∧
      ∀ args, IntVals args → ∀ I w w₁ env, (bind {} f.params args).exec I w = some (.ok (env, w₁)) →
        R₂ (env, none, e₁.id) (env, none, e.id)) :
    FuncSimSpR E Cl' Cl f' f (fun s' s => ∃ s₁, R₁ s' s₁ ∧ R₂ s₁ s) := by
  obtain ⟨hp, hs, he⟩ := h₁
  refine ⟨hp.trans hpar, hs.lock h₂, fun e' he' => ?_⟩
  obtain ⟨e₁, he₁, hR₁⟩ := he e' he'
  obtain ⟨e, hee, hR₂⟩ := hent e₁ he₁
  exact ⟨e, hee, fun args hargs I w w₁ env hb =>
    ⟨_, hR₁ args hargs I w w₁ env (by rw [hpar]; exact hb), hR₂ args hargs I w w₁ env hb⟩⟩

/-- The calls of `Cl` that return integers if they return. -/
def SpCallRel.int (Cl : SpCallRel) : SpCallRel := fun inh g vs w r =>
  Cl inh g vs w r ∧ ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals

theorem CallLift.int {Cl' Cl : SpCallRel} (h : CallLift Cl' Cl) : CallLift Cl' (SpCallRel.int Cl) :=
  fun inh g vs w' r' hg w hw hv =>
    let ⟨r, hr, hres, hint⟩ := h inh g vs w' r' hg w hw hv
    ⟨r, ⟨hr, hint⟩, hres, hint⟩

/-- Statements of a block from point `k` on, whose calls return integers, keep an invariant that
    every oracle's run of each statement keeps. -/
theorem ExecSpBody.inv {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    {blk : Block}
    {Q : Nat → Env → Prop}
    (hQ : ∀ k e st, blk.body[k]? = some st → Q k e → ∀ o : Oracle, o.IntRet →
      Returns (fun vals => st.dsts.length = vals.length →
        Q (k + 1) ((st.dsts.zip vals).foldl bindStep e)) (runStmtO o E.c e st))
    {e : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E (SpCallRel.int Cl) fn inh sl e ss w out) :
    ∀ k, blk.body.drop k = ss → k ≤ blk.body.length → Q k e →
      ∀ e₂ w₂, out = .ok (e₂, w₂) → Q blk.body.length e₂ :=
  match D with
  | .nil => fun k hd hk hq _ _ ho => by
    cases ho
    have : k = blk.body.length := by have := List.drop_eq_nil_iff.mp hd; omega
    subst this; exact hq
  | .havoc _ h => ExecSpBody.inv hQ h
  | .step (s := s) (vals := vals) hc hr _ hb _ _ h => fun k hd _ hq => by
    obtain ⟨hlt, hsk, hdk⟩ := drop_cons_spec hd
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    exact ExecSpBody.inv hQ h (k + 1) hdk hlt (hfold ▸ hQ k _ s hsk hq (constO [])
      (constO_intRet rfl) E.I _ vals _ (by rw [runStmtO_inst hc]; exact hr) hl)
  | .call (s := s) (vals := vals) (w := w) hi ha _ _ hg hb _ _ h => fun k hd _ hq => by
    obtain ⟨hlt, hsk, hdk⟩ := drop_cons_spec hd
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    exact ExecSpBody.inv hQ h (k + 1) hdk hlt (hfold ▸ hQ k _ s hsk hq (constO vals)
      (constO_intRet (hg.2 _ _ rfl)) E.I w vals w
      (by simp only [runStmtO, hi, Fe.M.exec_bind, ha, constO, Fe.M.exec_pure]) hl)
  | .exit .. => fun _ _ _ _ _ _ ho => by cases ho
  | .clobber .. => fun _ _ _ _ _ _ ho => by cases ho
  | .callExit .. => fun _ _ _ _ _ _ ho => by cases ho

/-! ## Calls to functions claimed not to return -/

/-- Calls by `Cl` never return from a function the table `O` claims does not return. -/
def NoRetSp (O : Option (List Summary)) (Cl : SpCallRel) : Prop :=
  ∀ inh g vs w vals w', noRet O g = true → ¬ Cl inh g vs w (.ok (vals, w'))

theorem callsNoRet_call {O : Option (List Summary)} {s : Stmt} (h : callsNoRet O s = true) :
    ∃ g args, s.inst = .call g args ∧ noRet O g = true := by
  unfold callsNoRet at h
  split at h
  · next g args hi => exact ⟨g, args, hi, h⟩
  · cases h

/-- Statements with a call to a function claimed not to return do not end `ok`. -/
theorem ExecSpBody.noRet {E : SpEnv} {Cl : SpCallRel} {O : Option (List Summary)}
    (hnr : NoRetSp O Cl) {fn : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt}
    {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl env ss w out) :
    (∃ s ∈ ss, callsNoRet O s = true) → ∀ e₂ w₂, out ≠ .ok (e₂, w₂) :=
  match D with
  | .nil => fun ⟨_, hm, _⟩ => nomatch hm
  | .havoc _ h => ExecSpBody.noRet hnr h
  | .step (s := s) hc _ _ _ _ _ h => fun ⟨s', hs', hn⟩ => by
    rcases List.mem_cons.mp hs' with rfl | hm
    · obtain ⟨g, args, hi, -⟩ := callsNoRet_call hn
      exact absurd hi (hc g args)
    · exact ExecSpBody.noRet hnr h ⟨s', hm, hn⟩
  | .exit _ _ => fun _ _ _ h => by cases h
  | .clobber _ _ _ => fun _ _ _ h => by cases h
  | .call (s := s) hi _ _ _ hg _ _ _ h => fun ⟨s', hs', hn⟩ => by
    rcases List.mem_cons.mp hs' with rfl | hm
    · obtain ⟨g, args, hi', hng⟩ := callsNoRet_call hn
      rw [hi] at hi'
      cases hi'
      exact absurd hg (hnr _ _ _ _ _ _ hng)
    · exact ExecSpBody.noRet hnr h ⟨s', hm, hn⟩
  | .callExit _ _ _ _ _ => fun _ _ _ h => by cases h

/-- A terminator that is no `return` goes to one of its targets, in its environment. -/
theorem returns_runTerm_live (env : Env) (t : Term) :
    Returns (fun n => t.isRet = false → ∃ d, n = .goto env d ∧ d ∈ t.succs) (runTerm env t) := by
  cases t with
  | jump d => exact Returns.pure fun _ => ⟨d, rfl, List.mem_singleton_self _⟩
  | br c nz z =>
    unfold runTerm
    refine Returns.bind_any fun x => ?_
    rcases x with ⟨_, v⟩
    exact Returns.pure fun _ => ⟨_, rfl, by split <;> simp [Term.succs]⟩
  | brTable s d cases =>
    unfold runTerm
    refine Returns.bind_any fun x => ?_
    rcases x with ⟨_, v⟩
    dsimp only
    refine Returns.bind (Returns.mapM (P := fun p => p.2 ∈ cases.map (·.2)) fun cse hc => ?_)
      fun vals hvals => ?_
    · rcases cse with ⟨o, dest⟩
      exact Returns.bind_any fun _ => Returns.pure (List.mem_map_of_mem hc)
    · split
      · next dest hdest =>
        refine Returns.pure fun _ => ⟨dest, rfl, ?_⟩
        simp only [Term.succs, List.mem_append]
        revert hdest
        cases hf : (vals.find? (·.1 == v)).map (·.2) with
        | none =>
          intro hdest
          have h' : d = some dest := hdest
          exact Or.inl (by simp [h'])
        | some x =>
          intro hdest
          have h' : x = dest := Option.some.inj hdest
          subst h'
          obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
          exact Or.inr (hvals p (List.mem_of_find?_eq_some hp))
      · exact Returns.stuck _
  | ret vs => exact fun _ _ _ _ _ h => by simp [Term.isRet] at h
  | evmReturn a l => unfold runTerm; returns_auto
  | evmRevert a l => unfold runTerm; returns_auto
  | evmStop => unfold runTerm; returns_auto
  | evmInvalid => unfold runTerm; returns_auto
  | evmSelfDestruct a => unfold runTerm; returns_auto
  | unreachable => unfold runTerm; returns_auto

/-- A block of the live set of a function that passes `noRetOk`: cut by a call claimed not to
    return, or no `return`, with every target in the live set. -/
theorem noRetOk_block {O : Option (List Summary)} {f : Func} (hok : noRetOk O f = true) {id : Nat}
    (hid : ((liveSet O f).find? id).isSome = true) {b : Block} (hb : f.block? id = some b) :
    cut O b = true ∨
      (b.term.isRet = false ∧ ∀ s ∈ b.term.succs, ((liveSet O f).find? s).isSome = true) := by
  have hmem := List.mem_of_find?_eq_some hb
  have hbid : b.id = id := by simpa using List.find?_some hb
  unfold noRetOk at hok
  cases he : f.blocks.head? with
  | none => rw [List.head?_eq_none_iff] at he; rw [he] at hmem; cases hmem
  | some e =>
  rw [he] at hok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hok
  rcases hok.2 b hmem with (hr | hc) | ⟨hnr, hs⟩
  · rw [← hbid, hr] at hid; cases hid
  · exact Or.inl hc
  · exact Or.inr ⟨hnr, fun s hs' => hs s hs'⟩

/-- From a block of the live set of a function that passes `noRetOk`, no derivation returns. -/
theorem noRet_blocks {E : SpEnv} {Cl : SpCallRel} {O : Option (List Summary)} (hnr : NoRetSp O Cl)
    {f : Func} (hok : noRetOk O f = true) {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks E Cl f inh env prev id w out) :
    ((liveSet O f).find? id).isSome = true → ∀ vals w', out ≠ .ok (vals, w') :=
  match D with
  | .goto hb _ _ hbody _ _ ht h => fun hid => by
    rcases noRetOk_block hok hid hb with hc | ⟨hnr', hs⟩
    · exact fun _ _ _ => ExecSpBody.noRet hnr hbody (cut_call hc) _ _ rfl
    · obtain ⟨d, hd, hds⟩ := (returns_runTerm_live _ _) E.I _ _ _ ht hnr'
      cases hd
      exact noRet_blocks hnr hok h (hs _ hds)
  | .done hb _ _ hbody _ _ ht => fun hid => by
    rcases noRetOk_block hok hid hb with hc | ⟨hnr', -⟩
    · exact fun _ _ _ => ExecSpBody.noRet hnr hbody (cut_call hc) _ _ rfl
    · obtain ⟨d, hd, -⟩ := (returns_runTerm_live _ _) E.I _ _ _ ht hnr'
      cases hd
  | .termExit _ _ _ _ _ _ _ => fun _ _ _ h => by cases h
  | .bodyExit _ _ _ _ => fun _ _ _ h => by cases h

/-- The table holds of the runs of the module it is checked against: by induction on `ExecSp`, a
    function claimed not to return reaches no `return`, cutting paths at calls to claimed-noreturn
    functions (`noRetOk`), which do not return by the induction. -/
theorem noRetSp_execSp {O : Option (List Summary)} {E : SpEnv} (h : SummariesOk O E.m = true) :
    NoRetSp O (ExecSp E) := by
  intro inh g vs w vals w' hn hx
  refine ExecSp.induction (E := E)
    (P := fun _ g _ _ r => noRet O g = true → ∀ vals w', r ≠ .ok (vals, w'))
    (fun inh g vs w r hr => ?_) hx hn vals w' rfl
  intro hn
  obtain ⟨f, e, env, hf, he, -, hd⟩ := hr
  have hok : noRetOk O f = true := by
    have hfn : f.name = g := by simpa using List.find?_some hf
    have := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    rw [hfn, hn] at this
    simpa using this
  have hent : ((liveSet O f).find? e.id).isSome = true := by
    have := hok
    unfold noRetOk at this
    rw [he] at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  exact noRet_blocks (fun _ _ _ _ _ _ hng hP => hP hng _ _ rfl) hok hd hent

/-! ## A step -/

/-- A step kind whose accepted steps have, for each function of the output module, an input
    function of its name that simulates it, in any context with the section's symbols, for any calls
    of which the step's summary table holds. -/
def StepSp (k : StepKind) : Prop :=
  ∀ (syms : List String) (O : Option (List Summary)) (M : Module) (I : IdTab)
    (fs : List FuncStep), M.wf syms = true → checkStep k syms O M I fs = true →
    ∀ (E : SpEnv), E.c.Has syms → ∀ (name : String) (f' : Func),
      (stepOut M fs).func? name = some f' →
      ∃ f R, M.func? name = some f ∧
        ∀ Cl' Cl, CallLift Cl' Cl → NoRetSp O Cl → FuncSimSp E Cl' Cl f' f R

/-- A step kind whose check of each function gives a simulation, with the other functions
    simulated by themselves, is a `StepSp`. -/
theorem StepSp.of_func {k : StepKind}
    (h : ∀ (O : Option (List Summary)) (sig : Sigs) (syms : List String) (E : SpEnv) (f : Func)
      (ids : Option (List (List Nat))) (s : FuncSnap) (F : Schemas.StepFacts),
      E.c.Has syms → f.wf sig syms = true → checkFunc k O f ids s F = true →
      s.func.name = f.name →
      ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → NoRetSp O Cl → FuncSimSp E Cl' Cl s.func f R) :
    StepSp k := by
  intro syms O M I fs hM hc E hE name f' hf'
  rw [stepOut, Module.update_func?] at hf'
  cases hg : M.func? name with
  | none => rw [hg] at hf'; cases hf'
  | some g =>
    rw [hg] at hf'
    simp only [Option.map_some, Option.some.injEq] at hf'
    have hgw := Module.wf_func hM hg
    rcases stepOut_func hc hg with hr | ⟨s, hs, hr, hsn, _, _, hck⟩
    · rw [hr] at hf'
      simp only [Option.getD_none] at hf'
      subst hf'
      exact ⟨g, _, rfl, fun Cl' Cl hcl _ => FuncSimSp.refl hcl (Func.wf_machine hgw)⟩
    · rw [hr] at hf'
      simp only [Option.getD_some] at hf'
      subst hf'
      obtain ⟨R, hR⟩ := h O _ syms E g _ s.out s.facts hE hgw hck hsn
      exact ⟨g, R, rfl, hR⟩

/-! ## A record of steps -/

/-- `M'` is run by `M` in contexts with the symbols `syms`: a run of `M'` from a world is matched by
    one of `M` from it, which is the run's result or the panic. -/
def ExecLift (syms : List String) (M' M : Module) : Prop :=
  ∀ (E : SpEnv), E.c.Has syms → ∀ (inh : List Nat) (name : String) (args : List Val) (w : World)
    (r' : Except (Exit World) (List Val × World)), IntVals args →
    ExecSp { E with m := M' } inh name args w r' →
      ∃ r, ExecSp { E with m := M } inh name args w r ∧ SpResV Eq r' r

theorem SpResV.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a)
    (r : Except (Exit World) (α × World)) : SpResV R r r :=
  Or.inr (by
    rcases r with e | ⟨a, w⟩
    · exact ExitRel.refl e
    · exact ⟨hR a, WRel.refl w⟩)

theorem ExecLift.refl (syms : List String) (M : Module) : ExecLift syms M M :=
  fun _ _ _ _ _ _ r' _ h => ⟨r', h, SpResV.refl (fun _ => rfl) r'⟩

theorem ExecLift.trans {syms : List String} {M'' M' M : Module} (h₁ : ExecLift syms M'' M')
    (h₂ : ExecLift syms M' M) : ExecLift syms M'' M := fun E hE inh name args w r'' hargs h => by
  obtain ⟨r', hr', hres₁⟩ := h₁ E hE inh name args w r'' hargs h
  obtain ⟨r, hr, hres₂⟩ := h₂ E hE inh name args w r' hargs hr'
  exact ⟨r, hr, SpResV.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hres₁ hres₂⟩

/-- Runs of a machine module from related worlds: `ExecSp` lifts its calls to itself. -/
theorem callLift_execSp {E : SpEnv} (hm : E.m.machine = true) : CallLift (ExecSp E) (ExecSp E) :=
  fun _ _ _ _ _ h w hw hv =>
    ExecSp.lift (M' := E.m) (fun _ f' hf' => ⟨f', _, hf',
      fun _ _ hcl => FuncSimSp.refl hcl (Module.machine_func hm hf')⟩) h w hw hv

/-- Each function of `N`, its calls answered by `ExecSp` of the pass input `E.m`, is run by the pass
    input from a related world (C1's per-function premise, on `ExecSp`). -/
def CallsBy (E : SpEnv) (N : Module) : Prop :=
  ∀ inh name args w' r', SpRun { E with m := N } (ExecSp E) inh name args w' r' →
    ∀ w, WRel w' w → IntVals args →
      ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals

theorem CallsBy.refl {E : SpEnv} (hm : E.m.machine = true) : CallsBy E E.m :=
  fun _ _ _ _ _ h w hw hv => callLift_execSp hm _ _ _ _ _ (ExecSp.run h) w hw hv

/-- A step of a `StepSp` kind keeps `CallsBy`: its calls answered by the pass input, of which the
    summary table holds. -/
theorem CallsBy.step {k : StepKind} (hk : StepSp k) {syms : List String}
    {O : Option (List Summary)} {N : Module} {I : IdTab} {fs : List FuncStep}
    (hN : N.wf syms = true) (hc : checkStep k syms O N I fs = true) {E : SpEnv}
    (hE : E.c.Has syms) (hm : E.m.machine = true) (hnr : NoRetSp O (ExecSp E))
    (h : CallsBy E N) : CallsBy E (stepOut N fs) := by
  intro inh name args w' r' hr w hw hargs
  obtain ⟨f', -, -, hf', -, -, -⟩ := id hr
  obtain ⟨f, R, hf, hF⟩ := hk syms O N I fs hN hc { E with m := N } hE name f' hf'
  obtain ⟨r₁, hr₁, hres₁, -⟩ :=
    (hF _ _ (callLift_execSp hm) hnr).run (E := { E with m := N }) hf hf' hr w hw hargs
  obtain ⟨r, hr', hres, hint⟩ := h inh name args w r₁ hr₁ w (WRel.refl w) hargs
  exact ⟨r, hr', SpResV.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hres₁ hres, hint⟩

/-- C1 on `ExecSp`: a module whose functions, their calls answered by the pass input, are run by
    the pass input, is run by it. -/
theorem CallsBy.execLift {E : SpEnv} {N : Module} (hN : N.machine = true) (h : CallsBy E N)
    {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r' : Except (Exit World) (List Val × World)} (hargs : IntVals args)
    (hr : ExecSp { E with m := N } inh name args w r') :
    ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r := by
  obtain ⟨r, hr, hres, -⟩ := ExecSp.induction (E := { E with m := N })
    (P := fun inh name args w' r' => ∀ w, WRel w' w → IntVals args →
      ∃ r, ExecSp E inh name args w r ∧ SpResV Eq r' r ∧
        ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
    (fun inh name args w' r' hrun w hw hv => by
      obtain ⟨f, e, env, hf, he, hp, hd⟩ := hrun
      obtain ⟨r₁, hr₁, hres₁, -⟩ := (FuncSimSp.refl (E := { E with m := N })
        (Cl' := fun inh g vs w' r' => ∀ w, WRel w' w → IntVals vs →
          ∃ r, ExecSp E inh g vs w r ∧ SpResV Eq r' r ∧
            ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals) (Cl := ExecSp E)
        (fun _ _ _ _ _ hP w hw hv => hP w hw hv) (Module.machine_func hN hf)).run (M' := N) hf hf
        ⟨f, e, env, hf, he, hp, hd⟩ w hw hv
      obtain ⟨r, hr, hres, hint⟩ := h inh name args w r₁ hr₁ w (WRel.refl w) hv
      exact ⟨r, hr, SpResV.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hres₁ hres, hint⟩)
    hr w (WRel.refl w) hargs
  exact ⟨r, hr, hres⟩

/-- The steps of a pass, each of a kind with a `StepSp`, run the output by the input.  Within the
    pass every step answers calls by `ExecSp` of the pass input, of which the summary table holds
    (`noRetSp_execSp`); `CallsBy.execLift` closes the pass. -/
theorem validatePass_execLift {syms : List String} {p : Pass}
    (hk : ∀ st ∈ p.steps, StepSp st.kind) {MI MI' : Module × IdTab} (hM : MI.1.wf syms = true)
    (h : validatePass p syms MI = some MI') :
    MI'.1.wf syms = true ∧ ExecLift syms MI'.1 MI.1 := by
  unfold validatePass at h
  split at h
  case isFalse => cases h
  next hS =>
  have hMm := Module.wf_machine hM
  suffices H : ∀ (steps : List Step), (∀ st ∈ steps, StepSp st.kind) → ∀ N N',
      N.1.wf syms = true → (∀ E : SpEnv, E.c.Has syms → CallsBy { E with m := MI.1 } N.1) →
      steps.foldlM (validateStep p syms) N = some N' →
      N'.1.wf syms = true ∧ ∀ E : SpEnv, E.c.Has syms → CallsBy { E with m := MI.1 } N'.1 by
    obtain ⟨hw, hcb⟩ := H p.steps hk MI MI' hM (fun E _ => CallsBy.refl (E := { E with m := MI.1 }) hMm) h
    exact ⟨hw, fun E hE inh name args w r' hargs hr =>
      (hcb E hE).execLift (Module.wf_machine hw) hargs hr⟩
  intro steps
  induction steps with
  | nil =>
    intro _ N N' hN hcb h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, hcb⟩
  | cons st rest ih =>
    intro hks N N' hN hcb h
    simp only [List.foldlM_cons] at h
    unfold validateStep at h
    split at h
    · next hc =>
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      exact ih (fun s hs => hks s (List.mem_cons_of_mem _ hs)) _ N' (stepOut_wf hN hc)
        (fun E hE => CallsBy.step (E := { E with m := MI.1 }) (hks st (List.mem_cons_self ..)) hN hc hE hMm
          (noRetSp_execSp (E := { E with m := MI.1 }) hS) (hcb E hE)) h
    · simp at h

/-- A record that validates: the final machine IR is run by the lowered module in contexts with the
    section's symbols, given a `StepSp` for each step kind it uses. -/
theorem validate_execLift {allowed : List StepKind} {syms : List String} {r : MachineSteps}
    {final : Module} (hk : ∀ k ∈ allowed, StepSp k)
    (h : validateWith allowed syms r final = true) :
    ExecLift syms final (r.module final.structs) := by
  simp only [validateWith, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hkinds, hlm⟩, _⟩, hfold⟩ := h
  have hks : ∀ p ∈ r.passes, ∀ st ∈ p.steps, StepSp st.kind := fun p hp st hst =>
    hk _ (hkinds _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨st, hst, rfl⟩⟩))
  suffices H : ∀ (ps : List Pass), (∀ p ∈ ps, ∀ st ∈ p.steps, StepSp st.kind) → ∀ N N',
      N.1.wf syms = true → ps.foldlM (fun MI p => validatePass p syms MI) N = some N' →
      N'.1.wf syms = true ∧ ExecLift syms N'.1 N.1 by
    split at hfold
    · next MI hM =>
      obtain ⟨hm, hl⟩ := H r.passes hks _ MI hlm hM
      refine ExecLift.trans ?_ hl
      intro E _ inh name args w r' _ h
      exact ⟨r', ExecSp.congr_m (E := E) (fun n => sameFuncs_func? hfold n) h,
        SpResV.refl (fun _ => rfl) r'⟩
    · cases hfold
  intro ps
  induction ps with
  | nil =>
    intro _ N N' hN h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hN, ExecLift.refl _ _⟩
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
    {f : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)} (h : ExecSpBody E Cl f inh sl env ss w out)
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ExecSpBody { E with c := c' } Cl f inh sl env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.ctx hc h hm)
  | .step hc' hr hk hb hs hsl h =>
    .step hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr) hk hb hs hsl
      (ExecSpBody.ctx hc h fun s hs => hm s (List.mem_cons_of_mem _ hs))
  | .exit hc' hr =>
    .exit hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr)
  | .clobber hc' hr hk =>
    .clobber hc' (by rw [runInst_ctx hc env _ (hm _ (List.mem_cons_self ..))]; exact hr) hk
  | .call hi ha hws hdis hg hb hs hsl h =>
    .call hi ha hws hdis hg hb hs hsl
      (ExecSpBody.ctx hc h fun s hs => hm s (List.mem_cons_of_mem _ hs))
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis hg

theorem ExecSpBlocks.ctx {E : SpEnv} {c' : Ctx} (hc : c'.symbol = E.c.symbol) {Cl : SpCallRel}
    {f : Func} (hf : f.machine = true) {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ExecSpBlocks { E with c := c' } Cl f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb he hs₀ (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) hs₂ hsf ht
      (ExecSpBlocks.ctx hc hf h)
  | .done hb he hs₀ hbody hs₂ hsf ht =>
    .done hb he hs₀ (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht =>
    .termExit hb he hs₀ (ExecSpBody.ctx hc hbody (Func.machine_block hf hb)) hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody =>
    .bodyExit hb he hs₀ (ExecSpBody.ctx hc hbody (Func.machine_block hf hb))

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
