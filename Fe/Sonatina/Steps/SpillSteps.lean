import Fe.Sonatina.SpillExec
import Fe.Sonatina.Steps.Run
import Fe.Sonatina.Quiet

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

theorem ExecSpBody.havoc_end {E : SpEnv} {Cl : CallRel} {f : String} {inh : List Nat} {env : Env}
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
theorem ExecSpBlocks.havoc_front {E : SpEnv} {Cl : CallRel} {f : Func} {inh : List Nat}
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

/-! ## The schema -/

/-- The input's run from block state `s` at `w`. -/
abbrev SpFrom (E : SpEnv) (Cl : CallRel) (f : Func) (inh : List Nat) (s : BState) (w : World) :
    Except (Exit World) (List Val × World) → Prop :=
  ExecSpBlocks E Cl f inh s.1 s.2.1 s.2.2 w

/-- What one output block's outcome must be against the input's run from `s` at `w`: the input
    panics, or ends as the block does, or reaches a state related to the block's next one, from
    which any derivation is one from `s`. -/
def SimStepSp (E : SpEnv) (Cl : CallRel) (f : Func) (R : BState → BState → Prop) (id' : Nat)
    (inh : List Nat) (s : BState) (w : World) (r' : Except (Exit World) (Next × World)) : Prop :=
  SpFrom E Cl f inh s w (.error (.panic spillClobbered)) ∨
    match r' with
    | .error e' => ∃ e, SpFrom E Cl f inh s w (.error e) ∧ ExitRel e' e
    | .ok (.done v, w₁') => ∃ w₁, SpFrom E Cl f inh s w (.ok (v, w₁)) ∧ WRel w₁' w₁ ∧ IntVals v
    | .ok (.goto env d, w₁') => ∃ t w₁,
        (∀ out, SpFrom E Cl f inh t w₁ out → SpFrom E Cl f inh s w out) ∧
          R (env, some id', d) t ∧ WRel w₁' w₁

/-- One block of `f` from `s` at `w` ends in `r`: its phis, its statements, its terminator. -/
def BlockStep (E : SpEnv) (Cl : CallRel) (f : Func) (inh : List Nat) (s : BState) (w : World)
    (r : Except (Exit World) (Next × World)) : Prop :=
  ∃ b env₁, f.block? s.2.2 = some b ∧ (enter s.1 s.2.1 b).exec E.I w = some (.ok (env₁, w)) ∧
    ∃ out, ExecSpBody E Cl f.name inh env₁ b.body w out ∧
      match out with
      | .error e => r = .error e
      | .ok (env₂, w₂) => (runTerm env₂ b.term).exec E.I w₂ = some r

/-- `R` is a simulation of `f` by `f'`: from related states, one block of `f'` ends as the input's
    run does, or reaches a state related to one the input's run reaches. -/
def SimSp (E : SpEnv) (Cl' Cl : CallRel) (f' f : Func) (R : BState → BState → Prop) : Prop :=
  ∀ s' s, R s' s → ∀ inh w' w, WRel w' w → ∀ r', BlockStep E Cl' f' inh s' w' r' →
    SimStepSp E Cl f R s'.2.2 inh s w r'

/-- A run of the output from related states is matched by a run of the input, which returns
    integers if it returns. -/
theorem SimSp.lift {E : SpEnv} {Cl' Cl : CallRel} {f' f : Func} {R : BState → BState → Prop}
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
def CallLift (Cl' Cl : CallRel) : Prop :=
  ∀ inh g vs w' r', Cl' inh g vs w' r' → ∀ w, WRel w' w → IntVals vs →
    ∃ r, Cl inh g vs w r ∧ SpResV Eq r' r ∧ ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals

/-- Statements the step leaves alone, run from related worlds in an environment of integers. -/
theorem ExecSpBody.refl {E : SpEnv} {Cl' Cl : CallRel} (hcall : CallLift Cl' Cl) {f : String}
    {inh : List Nat} {env : Env} {ss : List Stmt} {w' : World}
    {out' : Except (Exit World) (Env × World)} (D : ExecSpBody E Cl' f inh env ss w' out')
    (hm : ∀ s ∈ ss, s.inst.machine = true) :
    ∀ w, WRel w' w → EnvInt env →
      ∃ out, ExecSpBody E Cl f inh env ss w out ∧ SpResV (fun a' a => a' = a ∧ EnvInt a) out' out :=
  match D with
  | .nil => fun w hw he => ⟨.ok (env, w), .nil, Or.inr ⟨⟨rfl, he⟩, hw⟩⟩
  | .havoc hv h => fun w hw he => by
    obtain ⟨w1, hv1, hw1⟩ := WRel.havoc hw hv
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl hcall h hm w1 hw1 he
    exact ⟨out, .havoc hv1 hout, hres⟩
  | .step (s := s) (vals := vals) hc hr hk hb h => fun w hw he => by
    have hmach := hm s (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl s.inst hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env s.inst).exec E.I w with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    have hvi := returns_runInst he E.c s.inst hmach E.I w vals w₂ hx
    have h2 := (Approx.bindVals env s.dsts vals) E.I _ w₂ hw₂
    rw [hb] at h2
    rcases hy : (bind env s.dsts vals).exec E.I w₂ with _ | (_ | ⟨env₃, w₃⟩)
    · rw [hy] at h2; exact h2.elim
    · rw [hy] at h2; exact h2.elim
    rw [hy] at h2
    obtain ⟨rfl, hw₃⟩ := h2
    have hei := returns_bind_int he hvi E.I _ _ _ hb
    obtain rfl := QuietM.world (QuietM.bindEnv env s.dsts vals) hy
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl hcall h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₃ hei
    exact ⟨out, .step hc hx (Kept.wrel hw hw₂ hk) hy hout, hres⟩
  | .exit hc hr => fun w hw he => by
    have hmach := hm _ (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl _ hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env _).exec E.I w with _ | (e | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1
      exact ⟨_, .exit hc hx, Or.inr h1⟩
    · rw [hx] at h1; exact h1.elim
  | .clobber hc hr hk => fun w hw he => by
    have hmach := hm _ (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := E.c) (c := E.c) rfl _ hmach) E.I _ w hw
    rw [hr] at h1
    rcases hx : (runInst E.c env _).exec E.I w with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    exact ⟨_, .clobber hc hx (Kept.wrel_not hw h1.2 hk), SpResV.panic _⟩
  | .call (args := args) (vs := vs) (vals := vals) (s := s) hi ha hws hdis hg hb h =>
    fun w hw he => by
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
    have h2 := (Approx.bindVals env s.dsts vals) E.I _ w₃ hw₃
    rw [hb] at h2
    rcases hy : (bind env s.dsts vals).exec E.I w₃ with _ | (_ | ⟨env₃, w₄⟩)
    · rw [hy] at h2; exact h2.elim
    · rw [hy] at h2; exact h2.elim
    rw [hy] at h2
    obtain ⟨rfl, hw₄⟩ := h2
    obtain rfl := QuietM.world (QuietM.bindEnv env s.dsts vals) hy
    have hei := returns_bind_int he (hint _ _ rfl) E.I _ _ _ hb
    obtain ⟨out, hout, hres⟩ := ExecSpBody.refl hcall h
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) _ hw₄ hei
    exact ⟨out, .call hi hx hws hdis hr hy hout, hres⟩
  | .callExit (args := args) hi ha hws hdis hg => fun w hw he => by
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

/-- A function a step leaves alone is simulated by itself. -/
theorem SimSp.refl {E : SpEnv} {Cl' Cl : CallRel} (hcall : CallLift Cl' Cl) {f : Func}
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

theorem ExecSpBody.withM {E : SpEnv} {M : Module} {Cl : CallRel} {f : String} {inh : List Nat}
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

theorem ExecSpBlocks.withM {E : SpEnv} {M : Module} {Cl : CallRel} {f : Func} {inh : List Nat}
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

/-! ## From functions to modules -/

/-- `R` simulates `f` by `f'` from the entry: the same parameters, the blocks simulated, and the
    entry blocks related when the parameters are bound to integers. -/
def FuncSimSp (E : SpEnv) (Cl' Cl : CallRel) (f' f : Func) (R : BState → BState → Prop) : Prop :=
  f'.params = f.params ∧ SimSp E Cl' Cl f' f R ∧
    ∀ entry', f'.blocks.head? = some entry' → ∃ entry, f.blocks.head? = some entry ∧
      ∀ args, IntVals args → ∀ I w w₁ env, (bind {} f.params args).exec I w = some (.ok (env, w₁)) →
        R (env, none, entry'.id) (env, none, entry.id)

/-- A function a step leaves alone. -/
theorem FuncSimSp.refl {E : SpEnv} {Cl' Cl : CallRel} (hcall : CallLift Cl' Cl) {f : Func}
    (hf : f.machine = true) : FuncSimSp E Cl' Cl f f (fun s' s => s' = s ∧ EnvInt s.1) :=
  ⟨rfl, SimSp.refl hcall hf, fun entry' he => ⟨entry', he, fun args hargs I w w₁ env hb =>
    ⟨rfl, returns_bind_int EnvInt.empty hargs I w env w₁ hb⟩⟩⟩

/-- The run of a function of the output module is matched, from a related world, by the run of
    the input's. -/
theorem FuncSimSp.run {E : SpEnv} {M' : Module} {Cl' Cl : CallRel} {f' f : Func}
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

end Fe.Sonatina
