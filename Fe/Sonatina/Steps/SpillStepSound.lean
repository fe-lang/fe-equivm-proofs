import Fe.Sonatina.Steps.SpillRename
import Fe.Sonatina.Steps.SpillCoalesce
import Fe.Sonatina.Steps.SpillEdgeSplit

/-!
# A step kind's plain soundness from its simulation against `ExecSp`

Each machine step kind is proved once, as a simulation against `ExecSp` (`StepSp`), and its
soundness for plain runs under an oracle (`StepSound`) follows by one theorem,
`stepSound_of_stepSp`.  A plain run is an `ExecSp` derivation with no reserve, nothing protected
and the oracle's graph as its calls (`embed_blocks`); a derivation of the input there is the
input's plain run, in worlds equal up to the memory's length (`proj_blocks`); the simulation runs
under the oracle with its calls' reserved panic code renamed (`SpillRename.lean`), where no
derivation ends in that panic (`noClob_blocks`), so its escape is never taken; the summary table
holds of the renamed oracle's calls (`noRetSp_oCl`).  The argument is per function
(`funcRef_of_funcSimSp`), so no function names are needed.

`coalesceCopies_stepSound` and `edgeSplit_stepSound` are the two kinds' instances here; the other
kinds' are beside their simulations (`SpillBranchCanon.lean`, `SpillCfgCleanup.lean`,
`SpillSchemas.lean`, `GvnRewriteSound.lean`, `AdceSound.lean`, `GvnPruneSound.lean`,
`SccpPruneSound.lean`, `LowerSwitchesSound.lean`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM Lean.Order

section plain

variable {m : Module} {c : Ctx} {I : ExecutionEnv}

theorem kept_plain (fn : String) (s : Stmt) (w w' : World) :
    Kept (KeptBy (plainEnv m c I) fn [] s) w w' := by
  rintro b (⟨x, hx, -⟩ | ⟨x, hx, -⟩ | ⟨-, x, hx, -⟩) <;> cases hx

/-- A havoc with no reserve changes no byte: the worlds are related. -/
theorem Havoc.nil_wrel {inh : List Nat} {w w' : World} (h : Havoc [] inh w w') : WRel w w' := by
  obtain ⟨hw, hb⟩ := h
  have hm : MemEq w.memory w'.memory := memEq_iff_getD.mpr fun i => by
    by_contra hne
    obtain ⟨⟨r, hr, -⟩, -⟩ := hb i (Ne.symm hne)
    cases hr
  rw [hw]
  exact ⟨rfl, rfl, hm, rfl, rfl, rfl⟩

/-- A call's run, from the decomposition of its statement. -/
theorem runStmtO_call {o : Oracle} {env : Env} {s : Stmt} {g : String} {args : List Operand}
    (hi : s.inst = .call g args) {w : World} {r : Except (Exit World) (List Val × World)}
    (h : (runStmtO o c env s).exec I w = some r) :
    ∃ vs, (args.mapM (evalOperand env)).exec I w = some (.ok (vs, w)) ∧ (o g vs).exec I w = some r := by
  unfold runStmtO at h
  rw [hi] at h
  simp only [Fe.M.exec_bind] at h
  rcases ha : (args.mapM (evalOperand env)).exec I w with _ | (e | ⟨vs, w₁⟩) <;> rw [ha] at h
  · cases h
  · obtain ⟨_, he⟩ := QuietM.mapM (QuietM.evalOperand env) args I w _ ha; cases he
  · obtain rfl := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) ha
    exact ⟨vs, rfl, h⟩

/-- A plain run of statements that ends is a derivation with no reserve, nothing protected and
    the oracle's graph as its calls. -/
theorem embed_body (o : Oracle) (fn : String) :
    ∀ (sl : Bool) (ss : List Stmt) (env : Env) (w : World) (r : Except (Exit World) (Env × World)),
      (runBodyO o c env ss).exec I w = some r →
        ExecSpBody (plainEnv m c I) (oCl o I) fn [] sl env ss w r
  | _, [], env, w, r, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq] at h
    subst h; exact .nil
  | sl, s :: ss, env, w, r, h => by
    simp only [runBodyO, Fe.M.exec_bind] at h
    rcases hs : (runStmtO o c env s).exec I w with _ | (e | ⟨vals, w₁⟩) <;> rw [hs] at h <;>
      dsimp only at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      by_cases hc : ∃ g args, s.inst = .call g args
      · obtain ⟨g, args, hi⟩ := hc
        obtain ⟨vs, ha, hg⟩ := runStmtO_call hi hs
        exact .callExit (ws := []) hi ha (fun x hx => by cases hx) (fun x hx => by cases hx) hg
      · have hnc : ∀ g args, s.inst ≠ .call g args := fun g args e => hc ⟨g, args, e⟩
        rw [runStmtO_inst hnc] at hs
        exact .exit hnc hs
    · rcases hb : (bind env s.dsts vals).exec I w₁ with _ | (e | ⟨env', w₂⟩) <;> rw [hb] at h <;>
        dsimp only at h
      · cases h
      · obtain ⟨_, he⟩ := QuietM.bindEnv env s.dsts vals I w₁ _ hb; cases he
      · have hw₂ := QuietM.world (QuietM.bindEnv env s.dsts vals) hb
        subst w₂
        by_cases hc : ∃ g args, s.inst = .call g args
        · obtain ⟨g, args, hi⟩ := hc
          obtain ⟨vs, ha, hg⟩ := runStmtO_call hi hs
          exact .call (ws := []) hi ha (fun x hx => by cases hx) (fun x hx => by cases hx) hg hb
            (Havoc.refl _ _ _) (fun _ => rfl) (embed_body o fn sl ss env' w₁ r h)
        · have hnc : ∀ g args, s.inst ≠ .call g args := fun g args e => hc ⟨g, args, e⟩
          rw [runStmtO_inst hnc] at hs
          exact .step hnc hs (kept_plain fn s w w₁) hb (Havoc.refl _ _ _) (fun _ => rfl)
            (embed_body o fn _ ss env' w₁ r h)

/-- One block's run that ends: its entry, its statements, its terminator. -/
theorem stepBlock_exec {o : Oracle} {f : Func} {env : Env} {prev : Option Nat} {id : Nat}
    {I' : ExecutionEnv} {w : World} {r : Except (Exit World) (Next × World)}
    (h : (stepBlock o c f env prev id).exec I' w = some r) :
    ∃ b env₁, f.block? id = some b ∧ (enter env prev b).exec I' w = some (.ok (env₁, w)) ∧
      ((∃ e, (runBodyO o c env₁ b.body).exec I' w = some (.error e) ∧ r = .error e) ∨
        ∃ env₂ w₂, (runBodyO o c env₁ b.body).exec I' w = some (.ok (env₂, w₂)) ∧
          (runTerm env₂ b.term).exec I' w₂ = some r) := by
  unfold stepBlock at h
  rcases hb : f.block? id with _ | b <;> rw [hb] at h
  · simp [stuck] at h
  simp only [Fe.M.exec_bind] at h
  rcases he : (enter env prev b).exec I' w with _ | (x | ⟨env₁, w₀⟩) <;> rw [he] at h <;>
    dsimp only at h
  · cases h
  · obtain ⟨_, hx⟩ := QuietM.enter env prev b I' w _ he; cases hx
  have hw₀ := QuietM.world (QuietM.enter env prev b) he
  subst w₀
  refine ⟨b, env₁, rfl, he, ?_⟩
  rcases hbody : (runBodyO o c env₁ b.body).exec I' w with _ | (x | ⟨env₂, w₂⟩) <;>
    rw [hbody] at h <;> dsimp only at h
  · cases h
  · exact Or.inl ⟨x, rfl, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨env₂, w₂, rfl, h⟩

/-- A plain block run that ends is a derivation with no reserve. -/
theorem embed_blocks (o : Oracle) (f : Func) :
    ∀ env prev id (I' : ExecutionEnv) w r, (runBlocksO o c f env prev id).exec I' w = some r →
      ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r := by
  refine runBlocksO.fixpoint_induct o c f
    (fun G => ∀ env prev id (I' : ExecutionEnv) w r, (G env prev id).exec I' w = some r →
      ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r) ?_ ?_
  · exact Fe.M.admissible_arrow (fun env (G : Option Nat → Nat → FeM (List Val)) =>
        ∀ prev id (I' : ExecutionEnv) w r, (G prev id).exec I' w = some r →
          ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r)
      fun env => Fe.M.admissible_arrow (fun prev (G : Nat → FeM (List Val)) =>
        ∀ id (I' : ExecutionEnv) w r, (G id).exec I' w = some r →
          ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r)
      fun prev => Fe.M.admissible_arrow (fun id (x : FeM (List Val)) =>
        ∀ (I' : ExecutionEnv) w r, x.exec I' w = some r →
          ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r)
      fun id => Fe.M.admissible_outcome
        (fun I' w res => ∀ r, res = some r →
          ExecSpBlocks (plainEnv m c I') (oCl o I') f [] env prev id w r)
        fun _ _ _ h => by cases h
  · intro G hG env prev id I' w r h
    simp only [Fe.M.exec_bind] at h
    rcases hs : (stepBlock o c f env prev id).exec I' w with _ | (e | ⟨n, w₁⟩) <;> rw [hs] at h <;>
      dsimp only at h
    · cases h
    · obtain ⟨b, env₁, hb, he, ⟨x, hbody, hx⟩ | ⟨env₂, w₂, hbody, ht⟩⟩ := stepBlock_exec hs
      · cases hx
        simp only [Option.some.injEq] at h; subst h
        exact .bodyExit hb he (Havoc.refl _ _ _) (embed_body o f.name _ _ _ _ _ hbody)
      · simp only [Option.some.injEq] at h; subst h
        exact .termExit hb he (Havoc.refl _ _ _) (embed_body o f.name _ _ _ _ _ hbody)
          (Havoc.refl _ _ _) (fun _ => rfl) ht
    · obtain ⟨b, env₁, hb, he, ⟨x, hbody, hx⟩ | ⟨env₂, w₂, hbody, ht⟩⟩ := stepBlock_exec hs
      · cases hx
      obtain ⟨rfl, hn⟩ := runTerm_okQ env₂ b.term I' w₂ n w₁ ht
      cases n with
      | goto env' d =>
        obtain rfl := hn env' d rfl
        exact .goto hb he (Havoc.refl _ _ _) (embed_body o f.name _ _ _ _ _ hbody)
          (Havoc.refl _ _ _) (fun _ => rfl) ht (hG env' (some id) d I' _ r h)
      | done vals =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at h; subst h
        exact .done hb he (Havoc.refl _ _ _) (embed_body o f.name _ _ _ _ _ hbody)
          (Havoc.refl _ _ _) (fun _ => rfl) ht

theorem envInt_bind {env env' : Env} {dsts : List (Nat × Ty)} {vals : List Val} (he : EnvInt env)
    (hv : IntVals vals) (hfold : env' = (dsts.zip vals).foldl bindStep env) : EnvInt env' := by
  rw [hfold]; exact fold_int _ _ he fun x hx => intVals_iff.mp hv _ (List.of_mem_zip hx).2

/-- A derivation with no reserve and the oracle's graph as its calls is, from a related world, the
    plain run of its statements. -/
theorem proj_body {o : Oracle} (hmono : o.Mono) (hoi : o.IntRet) {fn : String} {inh : List Nat}
    {sl : Bool} {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody (plainEnv m c I) (oCl o I) fn inh sl env ss w out) :
    inh = [] → (∀ s ∈ ss, s.inst.machine = true) → EnvInt env → ∀ wp, WRel w wp →
      ResRel Eq (some out) ((runBodyO o c env ss).exec I wp) :=
  match D with
  | .nil => fun _ _ _ wp hw => by
    simp only [runBodyO, Fe.M.exec_pure, ResRel]; exact ⟨trivial, hw⟩
  | .havoc hv h => fun hi hm he wp hw =>
    proj_body hmono hoi h hi hm he wp ((Havoc.nil_wrel (show Havoc [] _ _ _ from hv)).symm.trans hw)
  | .step (s := s) (vals := vals) hc hr _ hb hs _ h => fun hi hm he wp hw => by
    have hmach := hm s (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := c) (c := c) rfl s.inst hmach) I _ wp hw
    rw [show (runInst c env s.inst).exec I w = some (.ok (vals, _)) from hr] at h1
    rcases hx : (runInst c env s.inst).exec I wp with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    have hvi := returns_runInst he c s.inst hmach I wp vals w₂ hx
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    simp only [runBodyO, Fe.M.exec_bind, runStmtO_inst hc, hx, bind_exec_of hl]
    rw [← hfold]
    exact proj_body hmono hoi h hi (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs'))
      (envInt_bind he hvi hfold) w₂ ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs)).symm.trans hw₂)
  | .exit hc hr => fun _ hm he wp hw => by
    have hmach := hm _ (List.mem_cons_self ..)
    have h1 := (Approx.runInst (EnvSub.refl env) (c' := c) (c := c) rfl _ hmach) I _ wp hw
    rw [show (runInst c env _).exec I w = some (.error _) from hr] at h1
    rcases hx : (runInst c env _).exec I wp with _ | (e | ⟨vals₂, w₂⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1
      simp only [runBodyO, Fe.M.exec_bind, runStmtO_inst hc, hx, ResRel]
      exact h1
    · rw [hx] at h1; exact h1.elim
  | .clobber _ _ hk => fun hi _ _ _ _ => by subst hi; exact absurd (kept_plain fn _ _ _) hk
  | .call (args := args) (vs := vs) (vals := vals) (s := s) (g := g) hi ha _ _ hg hb hs' _ h =>
    fun hih hm he wp hw => by
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) I _ wp hw
    rw [show (args.mapM (evalOperand env)).exec I w = some (.ok (vs, w)) from ha] at h1
    rcases hx : (args.mapM (evalOperand env)).exec I wp with _ | (_ | ⟨vs₂, wp₁⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, -⟩ := h1
    have hwp₁ := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hx
    subst wp₁
    have hvi := returns_evalOperands he args I _ _ _ hx
    have h2 := hmono g vs hvi I w wp hw
    rw [show (o g vs).exec I w = some (.ok (vals, _)) from hg] at h2
    rcases hy : (o g vs).exec I wp with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hy] at h2; exact h2.elim
    · rw [hy] at h2; exact h2.elim
    rw [hy] at h2
    obtain ⟨rfl, hw₂⟩ := h2
    have hvr := hoi g vs hvi I wp vals w₂ hy
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    have hs : runStmtO o c env s = args.mapM (evalOperand env) >>= o g := by
      unfold runStmtO; rw [hi]
    simp only [runBodyO, Fe.M.exec_bind, hs, hx, hy, bind_exec_of hl]
    rw [← hfold]
    exact proj_body hmono hoi h hih (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs'))
      (envInt_bind he hvr hfold) w₂ ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs')).symm.trans hw₂)
  | .callExit (args := args) (vs := vs) (s := s) (g := g) hi ha _ _ hg => fun _ _ he wp hw => by
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) I _ wp hw
    rw [show (args.mapM (evalOperand env)).exec I w = some (.ok (vs, w)) from ha] at h1
    rcases hx : (args.mapM (evalOperand env)).exec I wp with _ | (_ | ⟨vs₂, wp₁⟩)
    · rw [hx] at h1; exact h1.elim
    · rw [hx] at h1; exact h1.elim
    rw [hx] at h1
    obtain ⟨rfl, -⟩ := h1
    have hwp₁ := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hx
    subst wp₁
    have hvi := returns_evalOperands he args I _ _ _ hx
    have h2 := hmono g vs hvi I w wp hw
    rw [show (o g vs).exec I w = some (.error _) from hg] at h2
    rcases hy : (o g vs).exec I wp with _ | (e | ⟨vals₂, w₂⟩)
    · rw [hy] at h2; exact h2.elim
    · rw [hy] at h2
      have hs : runStmtO o c env s = args.mapM (evalOperand env) >>= o g := by
        unfold runStmtO; rw [hi]
      simp only [runBodyO, Fe.M.exec_bind, hs, hx, hy, ResRel]
      exact h2
    · rw [hy] at h2; exact h2.elim

/-- A block derivation with no reserve and the oracle's graph as its calls is, from a related
    world, the plain block run. -/
theorem proj_blocks {o : Oracle} (hmono : o.Mono) (hoi : o.IntRet) {f : Func} (hf : f.machine = true)
    {inh : List Nat} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks (plainEnv m c I) (oCl o I) f inh env prev id w out) :
    inh = [] → EnvInt env → ∀ wp, WRel w wp →
      ResRel Eq (some out) ((runBlocksO o c f env prev id).exec I wp) :=
  match D with
  | .goto (b := b) (env₁ := env₁) (env₂ := env₂) (w₃ := w₂) (dest := dest) hb he hs₀ hbody hs₂ _
      ht h =>
    fun hi hint wp hw => by
    have he' : (enter env prev b).exec I wp = some (.ok (env₁, wp)) := enter_world he
    have hint₁ := returns_enter_int hint prev b I w env₁ w he
    have h2 := proj_body hmono hoi hbody hi (Func.machine_block hf hb) hint₁ wp
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₀)).symm.trans hw)
    rcases hx : (runBodyO o c env₁ b.body).exec I wp with _ | (_ | ⟨env₂', wp₂⟩)
    · rw [hx] at h2; exact h2.elim
    · rw [hx] at h2; exact h2.elim
    rw [hx] at h2
    obtain ⟨rfl, hw₂⟩ := h2
    have hint₂ := returns_runBodyO hoi c env₁ b.body hint₁ (Func.machine_block hf hb) I wp env₂ wp₂ hx
    have h3 := Approx.runTerm env₂ b.term I w₂ wp₂
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₂)).symm.trans hw₂)
    rw [show (runTerm env₂ b.term).exec I w₂ = some (.ok (.goto env₂ dest, w₂)) from ht] at h3
    rcases hy : (runTerm env₂ b.term).exec I wp₂ with _ | (_ | ⟨n, wp₃⟩)
    · rw [hy] at h3; exact h3.elim
    · rw [hy] at h3; exact h3.elim
    rw [hy] at h3
    obtain ⟨rfl, hw₃⟩ := h3
    rw [runBlocksO, Fe.M.exec_bind]
    simp only [stepBlock, hb, Fe.M.exec_bind, he', hx, hy]
    exact proj_blocks hmono hoi hf h hi hint₂ wp₃ hw₃
  | .done (b := b) (env₁ := env₁) (env₂ := env₂) (w₃ := w₂) (vals := vals) hb he hs₀ hbody hs₂ _
      ht =>
    fun hi hint wp hw => by
    have he' : (enter env prev b).exec I wp = some (.ok (env₁, wp)) := enter_world he
    have hint₁ := returns_enter_int hint prev b I w env₁ w he
    have h2 := proj_body hmono hoi hbody hi (Func.machine_block hf hb) hint₁ wp
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₀)).symm.trans hw)
    rcases hx : (runBodyO o c env₁ b.body).exec I wp with _ | (_ | ⟨env₂', wp₂⟩)
    · rw [hx] at h2; exact h2.elim
    · rw [hx] at h2; exact h2.elim
    rw [hx] at h2
    obtain ⟨rfl, hw₂⟩ := h2
    have h3 := Approx.runTerm env₂ b.term I w₂ wp₂
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₂)).symm.trans hw₂)
    rw [show (runTerm env₂ b.term).exec I w₂ = some (.ok (.done vals, w₂)) from ht] at h3
    rcases hy : (runTerm env₂ b.term).exec I wp₂ with _ | (_ | ⟨n, wp₃⟩)
    · rw [hy] at h3; exact h3.elim
    · rw [hy] at h3; exact h3.elim
    rw [hy] at h3
    obtain ⟨rfl, hw₃⟩ := h3
    rw [runBlocksO, Fe.M.exec_bind]
    simp only [stepBlock, hb, Fe.M.exec_bind, he', hx, hy, Fe.M.exec_pure, ResRel]
    exact ⟨trivial, hw₃⟩
  | .termExit (b := b) (env₁ := env₁) (env₂ := env₂) (w₃ := w₂) hb he hs₀ hbody hs₂ _ ht =>
    fun hi hint wp hw => by
    have he' : (enter env prev b).exec I wp = some (.ok (env₁, wp)) := enter_world he
    have hint₁ := returns_enter_int hint prev b I w env₁ w he
    have h2 := proj_body hmono hoi hbody hi (Func.machine_block hf hb) hint₁ wp
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₀)).symm.trans hw)
    rcases hx : (runBodyO o c env₁ b.body).exec I wp with _ | (_ | ⟨env₂', wp₂⟩)
    · rw [hx] at h2; exact h2.elim
    · rw [hx] at h2; exact h2.elim
    rw [hx] at h2
    obtain ⟨rfl, hw₂⟩ := h2
    have h3 := Approx.runTerm env₂ b.term I w₂ wp₂
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₂)).symm.trans hw₂)
    rw [show (runTerm env₂ b.term).exec I w₂ = some (.error _) from ht] at h3
    rcases hy : (runTerm env₂ b.term).exec I wp₂ with _ | (e | ⟨n, wp₃⟩)
    · rw [hy] at h3; exact h3.elim
    · rw [hy] at h3
      rw [runBlocksO, Fe.M.exec_bind]
      simp only [stepBlock, hb, Fe.M.exec_bind, he', hx, hy, ResRel]
      exact h3
    · rw [hy] at h3; exact h3.elim
  | .bodyExit (b := b) (env₁ := env₁) hb he hs₀ hbody => fun hi hint wp hw => by
    have he' : (enter env prev b).exec I wp = some (.ok (env₁, wp)) := enter_world he
    have hint₁ := returns_enter_int hint prev b I w env₁ w he
    have h2 := proj_body hmono hoi hbody hi (Func.machine_block hf hb) hint₁ wp
      ((Havoc.nil_wrel (show Havoc [] _ _ _ from hs₀)).symm.trans hw)
    rcases hx : (runBodyO o c env₁ b.body).exec I wp with _ | (e | ⟨env₂', wp₂⟩)
    · rw [hx] at h2; exact h2.elim
    · rw [hx] at h2
      rw [runBlocksO, Fe.M.exec_bind]
      simp only [stepBlock, hb, Fe.M.exec_bind, he', hx, ResRel]
      exact h2
    · rw [hx] at h2; exact h2.elim

/-- Under the renamed oracle, with no reserve, no statement ends in the reserved panic. -/
theorem noClob_body {o : Oracle} {fn : String} {inh : List Nat} {sl : Bool} {env : Env}
    {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody (plainEnv m c I) (oCl (renameOracle o) I) fn inh sl env ss w out) :
    inh = [] → out ≠ .error (.panic spillClobbered) :=
  match D with
  | .nil => fun _ h => by cases h
  | .havoc _ h => noClob_body h
  | .step _ _ _ _ _ _ h => noClob_body h
  | .exit _ hr => fun _ h => by
    cases h
    exact noPanic_runInst c env _ I w spillClobbered hr
  | .clobber _ _ hk => fun hi => by subst hi; exact absurd (kept_plain fn _ _ _) hk
  | .call _ _ _ _ _ _ _ _ h => noClob_body h
  | .callExit _ _ _ _ hg => fun _ h => by
    cases h
    exact renameOracle_ne o _ _ I w hg

/-- Under the renamed oracle, with no reserve, no block derivation ends in the reserved panic. -/
theorem noClob_blocks {o : Oracle} {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks (plainEnv m c I) (oCl (renameOracle o) I) f inh env prev id w out) :
    inh = [] → out ≠ .error (.panic spillClobbered) :=
  match D with
  | .goto _ _ _ _ _ _ _ h => noClob_blocks h
  | .done _ _ _ _ _ _ _ => fun _ h => by cases h
  | .termExit (env₂ := env₂) (w₃ := w₃) _ _ _ _ _ _ ht => fun _ h => by
    cases h
    exact noPanic_runTerm env₂ _ I w₃ spillClobbered ht
  | .bodyExit _ _ _ hbody => fun hi h => by
    cases h
    exact noClob_body hbody hi rfl

/-- The renamed oracle's graph lifts to itself. -/
theorem callLift_oCl {o : Oracle} (hmono : o.Mono) (hoi : o.IntRet) (I' : ExecutionEnv) :
    CallLift (oCl o I') (oCl o I') := by
  intro inh g vs w' r' hg w hw hv
  have h1 := hmono g vs hv I' w' w hw
  rw [show (o g vs).exec I' w' = some r' from hg] at h1
  rcases hx : (o g vs).exec I' w with _ | r
  · rw [hx] at h1; rcases r' with _ | _ <;> exact h1.elim
  rw [hx] at h1
  refine ⟨r, hx, Or.inr ?_, fun vals w₁ hr => hoi g vs hv I' w vals w₁ (hr ▸ hx)⟩
  rcases r' with e' | ⟨a', w₁'⟩ <;> rcases r with e | ⟨a, w₁⟩ <;> simp only [ResRel] at h1 ⊢ <;>
    exact h1

/-- The results related through the renaming: the output's, renamed, against the input's
    derivation, which is no reserved panic, against the input's plain run under the renamed
    oracle, which is the renaming of the plain run under `o`. -/
theorem resRel_unrename {r' r r₀ : Except (Exit World) (List Val × World)}
    (h₁ : SpResV Eq (renameRes r') r) (hnp : r ≠ .error (.panic spillClobbered))
    (h₂ : ResRel Eq (some r) (some (renameRes r₀))) : ResRel Eq (some r') (some r₀) := by
  rcases h₁ with h₁ | h₁
  · exact absurd h₁ hnp
  rcases r' with e' | ⟨a', w'⟩ <;> rcases r with e | ⟨a, w⟩ <;> rcases r₀ with e₀ | ⟨a₀, w₀⟩ <;>
    simp only [renameRes, ResRel] at h₁ h₂ ⊢
  · exact exitRel_rename.mp (ExitRel.trans h₁ h₂)
  · exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

end plain

/-- The renamed oracle never returns from a function the table claims does not return. -/
theorem noRetSp_oCl {O : Option (List Summary)} {o : Oracle} (hnr : NoRetHolds O o)
    (I' : ExecutionEnv) : NoRetSp O (oCl (renameOracle o) I') := by
  intro inh g vs w vals w' hn hg
  rw [oCl, renameOracle_exec] at hg
  rcases hx : (o g vs).exec I' w with _ | r <;> rw [hx] at hg
  · cases hg
  rcases r with e | ⟨a, w₁⟩
  · simp [renameRes] at hg
  · exact hnr g vs hn I' w a w₁ hx

/-- A function's simulation against `ExecSp` for every execution environment, every calls that lift
    and of which the table `O` holds, gives its plain soundness under any oracle that approximates
    itself, returns integers and never returns from a function the table claims does not return.  A
    plain run under the renamed oracle is a derivation (`embed_blocks`); the simulation gives the
    input's, which is no reserved panic (`noClob_blocks`) and is the input's plain run
    (`proj_blocks`); the renaming is undone (`runFuncO_unrename`). -/
theorem funcRef_of_funcSimSp {O : Option (List Summary)} {o : Oracle} (hmono : o.Mono)
    (hoi : o.IntRet) (hnr : NoRetHolds O o) {m : Module} {c : Ctx} {f' f : Func}
    (hfm : f.machine = true)
    (h : ∀ I, ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → NoRetSp O Cl →
      FuncSimSp (plainEnv m c I) Cl' Cl f' f R) :
    FuncRef o c (some f') (some f) := by
  intro args hargs I' w' w hw
  rcases hr' : (runFuncO o c (some f') args).exec I' w' with _ | r'
  · trivial
  obtain ⟨R, hF⟩ := h I'
  obtain ⟨hpar, hsim, hstart⟩ :=
    hF _ _ (callLift_oCl hmono.rename hoi.rename I') (noRetSp_oCl hnr I')
  have hrn := runFuncO_rename o c _ args I' w' r' hr'
  unfold runFuncO at hrn
  rcases he' : f'.blocks.head? with _ | e'
  · simp [he', stuck] at hrn
  simp only [he', Fe.M.exec_bind] at hrn
  rcases hb : (bind {} f'.params args).exec I' w' with _ | (x | ⟨env, w₁⟩) <;> rw [hb] at hrn <;>
    dsimp only at hrn
  · cases hrn
  · obtain ⟨_, hx⟩ := QuietM.bindEnv {} f'.params args I' w' _ hb; cases hx
  have hw₁ := QuietM.world (QuietM.bindEnv {} f'.params args) hb
  subst w₁
  have D := embed_blocks (m := m) (c := c) (renameOracle o) f' env none e'.id I' w' _ hrn
  obtain ⟨e, he, hR⟩ := hstart e' he'
  have hbw : (bind {} f.params args).exec I' w = some (.ok (env, w)) := by
    rw [← hpar]; exact (bind_world hb).2 w
  obtain ⟨out, hout, hres, -⟩ :=
    SimSp.lift hsim D (env, none, e.id) w (hR args hargs I' w w env hbw) hw
  have hnp : out ≠ .error (.panic spillClobbered) := noClob_blocks hout rfl
  have hint := returns_bind_int (fun _ _ h => by simp at h) hargs I' w env w hbw
  have hp := proj_blocks hmono.rename hoi.rename hfm hout rfl hint w (WRel.refl w)
  have hrun : (runFuncO (renameOracle o) c (some f) args).exec I' w =
      (runBlocksO (renameOracle o) c f env none e.id).exec I' w := by
    simp only [runFuncO, he, Fe.M.exec_bind, hbw]
  rw [← hrun] at hp
  rcases hx : (runFuncO (renameOracle o) c (some f) args).exec I' w with _ | r''
  · rw [hx] at hp; rcases out with _ | _ <;> exact hp.elim
  rw [hx] at hp
  obtain ⟨r₀, hr₀, rfl⟩ := runFuncO_unrename o c _ args I' w r'' hx
  rw [hr₀]
  exact resRel_unrename hres hnp hp

/-- A step kind with a simulation against `ExecSp` is sound for plain runs under any oracle. -/
theorem stepSound_of_stepSp {k : StepKind} (h : StepSp k) : StepSound k := by
  intro syms O M It fs hM hc o c hcs hmono hoi hnr name
  rcases hf' : (stepOut M fs).func? name with _ | f'
  · exact fun _ _ => Approx.stuck _
  obtain ⟨f, -, hf, -⟩ := h syms O M It fs hM hc (plainEnv M c default) hcs name f' hf'
  rw [hf]
  refine funcRef_of_funcSimSp (m := M) hmono hoi hnr
    (Module.machine_func (Module.wf_machine hM) hf) fun I => ?_
  obtain ⟨f₂, R, hf₂, hF⟩ := h syms O M It fs hM hc (plainEnv M c I) hcs name f' hf'
  obtain rfl : f = f₂ := Option.some.inj (hf.symm.trans hf₂)
  exact ⟨R, hF⟩

/-- `coalesce_copies` is sound for plain runs, from its simulation against `ExecSp`. -/
theorem coalesceCopies_stepSound : StepSound .coalesceCopies := stepSound_of_stepSp coalesceCopies_stepSp

/-- `edge_split` is sound for plain runs, from its simulation against `ExecSp`. -/
theorem edgeSplit_stepSound : StepSound .edgeSplit := stepSound_of_stepSp edgeSplit_stepSp

end Fe.Sonatina.Steps
