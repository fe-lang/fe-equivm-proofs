import Fe.Sonatina.Steps.ConstCallArgsCheck
import Fe.Sonatina.Steps.SpillStepSound

/-!
# Soundness of machine-stage `const_call_args`

Proves that a step accepted by `ConstCallArgs.checkStep roots syms M fs`:
1. Preserves module well-formedness (`stepOut_wf_constCallArgs`).
2. Preserves `ExecSp` runs for every function in `roots` (`constCallArgs_execLiftAt`), by mutual
   induction on `ExecSp`, reconstructing dropped constant arguments at every call to `callee`
   and tracking `SubOk sub env' env` inside `callee`.
3. Preserves plain `runFunc` semantics for every function in `roots` (`constCallArgs_modRefinesAt`),
   via the general bridge `ExecLiftAt.toModRefinesAt` (`embed_runFunc` + `noClob_execSp` +
   `proj_execSp`).
4. Composes across `validateWithRoots` (`validateWithRoots_execLiftAt`, `validateWithRoots_sound`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM Lean.Order
open Fe.Sonatina.Steps.ConstCallArgs

/-! ## Root-restricted `ExecLift` and `ModRefines` -/

/-- `ExecLift` restricted to entry names in `roots`. -/
def ExecLiftAt (roots syms : List String) (M' M : Module) : Prop :=
  ∀ (E : SpEnv), E.c.Has syms → ∀ (inh : List Nat) (name : String), name ∈ roots →
    ∀ (args : List Val) (w : World) (r' : Except (Exit World) (List Val × World)), IntVals args →
    ExecSp { E with m := M' } inh name args w r' →
      ∃ r, ExecSp { E with m := M } inh name args w r ∧ SpResV Eq r' r

theorem ExecLiftAt.refl (roots syms : List String) (M : Module) : ExecLiftAt roots syms M M :=
  fun _ _ _ _ _ _ _ r' _ h => ⟨r', h, SpResV.refl (fun _ => rfl) r'⟩

theorem ExecLiftAt.trans {roots syms : List String} {M'' M' M : Module}
    (h₁ : ExecLiftAt roots syms M'' M') (h₂ : ExecLiftAt roots syms M' M) :
    ExecLiftAt roots syms M'' M := fun E hE inh name hname args w r'' hargs h => by
  obtain ⟨r', hr', hres₁⟩ := h₁ E hE inh name hname args w r'' hargs h
  obtain ⟨r, hr, hres₂⟩ := h₂ E hE inh name hname args w r' hargs hr'
  exact ⟨r, hr, SpResV.trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) hres₁ hres₂⟩

theorem ExecLift.toAt {syms : List String} {M' M : Module} (roots : List String)
    (h : ExecLift syms M' M) : ExecLiftAt roots syms M' M :=
  fun E hE inh name _ args w r' hargs hr' => h E hE inh name args w r' hargs hr'

/-- `ModRefines` restricted to entry names in `roots`. -/
def ModRefinesAt (roots syms : List String) (M' M : Module) : Prop :=
  ∀ c : Ctx, c.Has syms → ∀ name, name ∈ roots → ∀ args, IntVals args →
    Approx Eq (runFunc M' c name args) (runFunc M c name args)

theorem ModRefinesAt.refl (roots syms : List String) {M : Module} (hM : M.machine = true) :
    ModRefinesAt roots syms M M :=
  fun c _ name _ args hargs => runFunc_mono hM c name args hargs

theorem ModRefinesAt.trans {roots syms : List String} {M'' M' M : Module}
    (h₁ : ModRefinesAt roots syms M'' M') (h₂ : ModRefinesAt roots syms M' M) :
    ModRefinesAt roots syms M'' M :=
  fun c hc name hname args ha => (h₁ c hc name hname args ha).trans_eq (h₂ c hc name hname args ha)

theorem ModRefines.toAt {syms : List String} {M' M : Module} (roots : List String)
    (h : ModRefines syms M' M) : ModRefinesAt roots syms M' M :=
  fun c hc name _ args ha => h c hc name args ha

/-! ## Bridge: `ExecLiftAt` implies `ModRefinesAt` on machine modules -/

private theorem admissible_exec_rel {α : Type}
    (Q : ExecutionEnv → World → Except (Exit World) (α × World) → Prop) :
    admissible (fun x : FeM α => ∀ I w r, x.exec I w = some r → Q I w r) := by
  have h := Fe.M.admissible_outcome (α := α)
    (fun I w o => ∀ r, o = some r → Q I w r) (fun _ _ _ hr => by cases hr)
  have e : (fun x : FeM α => ∀ I w r, x.exec I w = some r → Q I w r) =
      fun x => ∀ I w, (fun I w o => ∀ r, o = some r → Q I w r) I w (x.exec I w) := by
    funext x; apply propext
    exact ⟨fun hx I w r hr => hx I w r hr, fun hx I w r hr => hx I w r hr⟩
  rw [e]; exact h

private theorem resRel_trans_eq {α : Type} {a b c : Option (Except (Exit World) (α × World))}
    (h1 : ResRel Eq a b) (h2 : ResRel Eq b c) : ResRel Eq a c :=
  ResRel.trans (fun _ _ _ x y => x.trans y) h1 h2

/-- A terminating plain `runFunc` is an `ExecSp` derivation in `plainEnv`. -/
theorem embed_runFunc {M : Module} {c : Ctx} {I : ExecutionEnv} {name : String} {args : List Val}
    {w : World} {r : Except (Exit World) (List Val × World)}
    (h : (runFunc M c name args).exec I w = some r) :
    ExecSp (plainEnv M c I) [] name args w r := by
  rw [← runFuncG_none] at h
  have H :
      ∀ name args w r, (runFuncG Guard.none M c [] name args).exec I w = some r →
        ExecSp (plainEnv M c I) [] name args w r := by
    refine runFuncG.fixpoint_induct Guard.none M c
      (fun H => ∀ env stmts fn sl w r, (H [] [] env stmts).exec I w = some r →
        ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r)
      (fun F => ∀ name args w r, (F [] name args).exec I w = some r →
        ExecSp (plainEnv M c I) [] name args w r)
      (fun G => ∀ f env prev id w r, (G [] f env prev id).exec I w = some r →
        ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
      ?a1 ?a2 ?a3 ?s1 ?s2 ?s3
    case a1 =>
      exact admissible_apply (β := fun _ => List (List Nat) → Env → List Stmt → FeM Env)
        (fun _ H => ∀ env stmts fn sl w r, (H [] env stmts).exec I w = some r →
          ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r) []
        (admissible_apply (β := fun _ => Env → List Stmt → FeM Env)
          (fun _ H => ∀ env stmts fn sl w r, (H env stmts).exec I w = some r →
            ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r) []
          (Fe.M.admissible_arrow
            (fun env (H : List Stmt → FeM Env) => ∀ stmts fn sl w r, (H stmts).exec I w = some r →
              ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r)
            fun env => Fe.M.admissible_arrow
              (fun stmts (x : FeM Env) => ∀ fn sl w r, x.exec I w = some r →
                ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r)
              fun stmts => by
                have h := admissible_exec_rel
                  (fun I' w r => I' = I → ∀ fn sl,
                    ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r)
                have e : (fun x : FeM Env => ∀ fn sl w r, x.exec I w = some r →
                      ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r) =
                    (fun x : FeM Env => ∀ I' w r, x.exec I' w = some r →
                      I' = I → ∀ fn sl,
                        ExecSpBody (plainEnv M c I) (ExecSp (plainEnv M c I)) fn [] sl env stmts w r) := by
                  funext x; apply propext
                  exact ⟨fun hx _ w r hr hi fn sl => hi ▸ hx fn sl w r (hi ▸ hr),
                         fun hx fn sl w r hr => hx I w r hr rfl fn sl⟩
                rw [e]; exact h))
    case a2 =>
      exact admissible_apply (β := fun _ => String → List Val → FeM (List Val))
        (fun _ F => ∀ name args w r, (F name args).exec I w = some r →
          ExecSp (plainEnv M c I) [] name args w r) []
        (Fe.M.admissible_arrow
          (fun name (F : List Val → FeM (List Val)) => ∀ args w r, (F args).exec I w = some r →
            ExecSp (plainEnv M c I) [] name args w r)
          fun name => Fe.M.admissible_arrow
            (fun args (x : FeM (List Val)) => ∀ w r, x.exec I w = some r →
              ExecSp (plainEnv M c I) [] name args w r)
            fun args => by
              have h := admissible_exec_rel
                (fun I' w r => I' = I → ExecSp (plainEnv M c I) [] name args w r)
              have e : (fun x : FeM (List Val) => ∀ w r, x.exec I w = some r →
                    ExecSp (plainEnv M c I) [] name args w r) =
                  (fun x : FeM (List Val) => ∀ I' w r, x.exec I' w = some r →
                    I' = I → ExecSp (plainEnv M c I) [] name args w r) := by
                funext x; apply propext
                exact ⟨fun hx _ w r hr hi => hi ▸ hx w r (hi ▸ hr),
                       fun hx w r hr => hx I w r hr rfl⟩
              rw [e]; exact h)
    case a3 =>
      exact admissible_apply (β := fun _ => Func → Env → Option Nat → Nat → FeM (List Val))
        (fun _ G => ∀ f env prev id w r, (G f env prev id).exec I w = some r →
          ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r) []
        (Fe.M.admissible_arrow
          (fun f (G : Env → Option Nat → Nat → FeM (List Val)) => ∀ env prev id w r,
            (G env prev id).exec I w = some r →
            ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
          fun f => Fe.M.admissible_arrow
            (fun env (G : Option Nat → Nat → FeM (List Val)) => ∀ prev id w r,
              (G prev id).exec I w = some r →
              ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
            fun env => Fe.M.admissible_arrow
              (fun prev (G : Nat → FeM (List Val)) => ∀ id w r, (G id).exec I w = some r →
                ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
              fun prev => Fe.M.admissible_arrow
                (fun id (x : FeM (List Val)) => ∀ w r, x.exec I w = some r →
                  ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
                fun id => by
                  have h := admissible_exec_rel
                    (fun I' w r => I' = I →
                      ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r)
                  have e : (fun x : FeM (List Val) => ∀ w r, x.exec I w = some r →
                        ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r) =
                      (fun x : FeM (List Val) => ∀ I' w r, x.exec I' w = some r →
                        I' = I →
                          ExecSpBlocks (plainEnv M c I) (ExecSp (plainEnv M c I)) f [] env prev id w r) := by
                    funext x; apply propext
                    exact ⟨fun hx _ w r hr hi => hi ▸ hx w r (hi ▸ hr),
                           fun hx w r hr => hx I w r hr rfl⟩
                  rw [e]; exact h)
    case s1 =>
      intro H F ihH ihF env stmts fn sl w r hr
      cases stmts with
      | nil =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at hr
        subst hr; exact .nil
      | cons s rest =>
        simp only [List.nil_append, List.headD_nil, List.tail_nil, guarded] at hr
        by_cases hcal : ∃ g args, s.inst = .call g args
        · obtain ⟨g, args, hi⟩ := hcal
          rw [hi] at hr
          simp only [Fe.M.exec_bind] at hr
          rcases ha : (args.mapM (evalOperand env)).exec I w with _ | (e | ⟨vs, w₁⟩) <;>
            rw [ha] at hr <;> dsimp only at hr
          · cases hr
          · obtain ⟨_, he⟩ := QuietM.mapM (QuietM.evalOperand env) args I w _ ha; cases he
          · have hw1 : w₁ = w := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) ha
            rw [hw1] at ha hr
            rcases hg : (F [] g vs).exec I w with _ | (e | ⟨vals, w₂⟩) <;>
              rw [hg] at hr <;> dsimp only at hr
            · cases hr
            · cases hr
              exact .callExit (ws := []) hi ha (fun _ h => by cases h) (fun _ h => by cases h)
                (ihF g vs w (.error e) hg)
            · rcases hb : (bind env s.dsts vals).exec I w₂ with _ | (e | ⟨env', w₃⟩) <;>
                rw [hb] at hr <;> dsimp only at hr
              · cases hr
              · obtain ⟨_, he⟩ := QuietM.bindEnv env s.dsts vals I w₂ _ hb; cases he
              · have hw3 : w₃ = w₂ := QuietM.world (QuietM.bindEnv env s.dsts vals) hb
                rw [hw3] at hb hr
                exact .call (ws := []) hi ha (fun _ h => by cases h) (fun _ h => by cases h)
                  (ihF g vs w (.ok (vals, w₂)) hg) hb (Havoc.refl _ _ _) (fun _ => rfl)
                  (ihH env' rest fn sl w₂ r hr)
        · have hnc : ∀ g args, s.inst ≠ .call g args := fun g args e => hcal ⟨g, args, e⟩
          have hr' : (do let vals ← runInst c env s.inst; H [] [] (← bind env s.dsts vals) rest).exec I w =
              some r := by
            cases hi : s.inst with
            | call g args => exact absurd hi (hnc g args)
            | _ =>
              rw [hi] at hr
              simpa only [List.nil_append, List.headD_nil, List.tail_nil, guarded] using hr
          simp only [Fe.M.exec_bind] at hr'
          rcases hs : (runInst c env s.inst).exec I w with _ | (e | ⟨vals, w₁⟩) <;>
            rw [hs] at hr' <;> dsimp only at hr'
          · cases hr'
          · cases hr'; exact .exit hnc hs
          · rcases hb : (bind env s.dsts vals).exec I w₁ with _ | (e | ⟨env', w₂⟩) <;>
              rw [hb] at hr' <;> dsimp only at hr'
            · cases hr'
            · obtain ⟨_, he⟩ := QuietM.bindEnv env s.dsts vals I w₁ _ hb; cases he
            · have hw2 : w₂ = w₁ := QuietM.world (QuietM.bindEnv env s.dsts vals) hb
              rw [hw2] at hb hr'
              exact .step hnc hs (kept_plain fn s w w₁) hb
                (Havoc.refl _ _ _) (fun _ => rfl)
                (ihH env' rest fn (sl && !s.slotWrite) w₁ r hr')
    case s2 =>
      intro G ihG name args w r hr
      simp only [guarded] at hr
      rcases hf : M.func? name with _ | f <;> rw [hf] at hr
      · simp [stuck] at hr
      dsimp only at hr
      rcases he : f.blocks.head? with _ | entry <;> rw [he] at hr
      · simp [stuck] at hr
      simp only [Fe.M.exec_bind] at hr
      rcases hb : (bind {} f.params args).exec I w with _ | (e | ⟨env, w₁⟩) <;>
        rw [hb] at hr <;> dsimp only at hr
      · cases hr
      · obtain ⟨_, he'⟩ := QuietM.bindEnv {} f.params args I w _ hb; cases he'
      · have hw1 : w₁ = w := QuietM.world (QuietM.bindEnv {} f.params args) hb; rw [hw1] at hb hr
        exact ExecSp.run ⟨f, entry, env, hf, he, hb, ihG f env none entry.id w r hr⟩
    case s3 =>
      intro H G ihH ihG f env prev id w r hr
      dsimp only at hr
      rcases hb : f.block? id with _ | b <;> rw [hb] at hr
      · simp [stuck] at hr
      simp only [Fe.M.exec_bind, Guard.at, Guard.none, List.lookup, Option.bind_none, Option.getD_none] at hr
      rcases he : (enter env prev b).exec I w with _ | (e | ⟨env₁, w₀⟩) <;>
        rw [he] at hr <;> dsimp only at hr
      · cases hr
      · obtain ⟨_, he'⟩ := QuietM.enter env prev b I w _ he; cases he'
      · have hw0 : w₀ = w := QuietM.world (QuietM.enter env prev b) he; rw [hw0] at he hr
        rcases hbody : (H [] [] env₁ b.body).exec I w with _ | (e | ⟨env₂, w₂⟩) <;>
          rw [hbody] at hr <;> dsimp only at hr
        · cases hr
        · cases hr
          exact .bodyExit hb he (Havoc.refl _ _ _) (ihH env₁ b.body f.name true w (.error e) hbody)
        · have hr' : ((runTerm env₂ b.term >>= fun
              | .goto env d => G [] f env (some id) d
              | .done vals => pure vals).exec I w₂) = some r := by
            cases hbt : b.term with
            | jump _ => rw [hbt] at hr; simpa [runTerm] using hr
            | br _ _ _ => rw [hbt] at hr; simpa [runTerm, bind_assoc] using hr
            | brTable s d cs =>
              rw [hbt] at hr
              have hEq : (do
                  let x ← evalInt env₂ s
                  let vals ← cs.mapM fun p => do let y ← evalInt env₂ p.1; pure (y.2, p.2)
                  match (vals.find? (·.1 == x.2)).map (·.2) <|> d with
                  | some dest => G [] f env₂ (some id) dest
                  | none => stuck) =
                  (runTerm env₂ (.brTable s d cs) >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]
                congr 1; funext x
                congr 1; funext vals
                cases (vals.find? (·.1 == x.2)).map (·.2) <|> d with | some _ => rfl | none => rfl
              rw [← hEq]; exact hr
            | ret _ => rw [hbt] at hr; simpa [runTerm, bind_assoc] using hr
            | evmReturn a0 l0 =>
              rw [hbt] at hr
              have hEq : (do let a ← evalWord env₂ a0; let l ← evalWord env₂ l0; let e ← returnData a l; nomatch e) =
                  (runTerm env₂ (.evmReturn a0 l0) >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]
                congr 1
              rw [← hEq]; exact hr
            | evmRevert a0 l0 =>
              rw [hbt] at hr
              have hEq : (do let a ← evalWord env₂ a0; let l ← evalWord env₂ l0; let e ← revertData a l; nomatch e) =
                  (runTerm env₂ (.evmRevert a0 l0) >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]
                congr 1
              rw [← hEq]; exact hr
            | evmStop =>
              rw [hbt] at hr
              have hEq : (do let e ← stopCall; nomatch e) =
                  (runTerm env₂ .evmStop >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]; congr 1; funext e; exact nomatch e
              rw [← hEq]; exact hr
            | evmInvalid =>
              rw [hbt] at hr
              have hEq : (do let e ← trap; nomatch e) =
                  (runTerm env₂ .evmInvalid >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]; congr 1; funext e; exact nomatch e
              rw [← hEq]; exact hr
            | evmSelfDestruct a0 =>
              rw [hbt] at hr
              have hEq : (do let a ← evalWord env₂ a0; let e ← Fe.EVM.selfdestruct a; nomatch e) =
                  (runTerm env₂ (.evmSelfDestruct a0) >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]; congr 1; funext _; congr 1; funext e; exact nomatch e
              rw [← hEq]; exact hr
            | unreachable =>
              rw [hbt] at hr
              have hEq : (do let e ← trap; nomatch e) =
                  (runTerm env₂ .unreachable >>= fun
                    | .goto env d => G [] f env (some id) d
                    | .done vals => pure vals) := by
                simp only [runTerm, bind_assoc]; congr 1; funext e; exact nomatch e
              rw [← hEq]; exact hr
          clear hr; rename' hr' => hr
          rw [Fe.M.exec_bind] at hr
          rcases ht : (runTerm env₂ b.term).exec I w₂ with _ | (e | ⟨nxt, w₃⟩) <;>
            rw [ht] at hr <;> dsimp only at hr
          · cases hr
          · cases hr
            exact .termExit hb he (Havoc.refl _ _ _)
              (ihH env₁ b.body f.name true w (.ok (env₂, w₂)) hbody)
              (Havoc.refl _ _ _) (fun _ => rfl) ht
          · obtain ⟨hw3, hnxt⟩ := runTerm_okQ env₂ b.term I w₂ nxt w₃ ht
            rw [hw3] at ht hr
            cases nxt with
            | goto e2 d =>
              have he2 : e2 = env₂ := by
                by_cases hret : b.term.isRet = false
                · obtain ⟨_, hd, -⟩ := returns_runTerm_live env₂ b.term I w₂ (.goto e2 d) w₂ ht hret
                  cases hd; rfl
                · cases hbt : b.term <;> simp [Term.isRet, hbt] at hret
                  simp only [hbt, runTerm, Fe.M.exec_bind] at ht
                  rcases hm : (List.mapM (evalOperand env₂) _).exec I w₂ with _ | (_ | ⟨_, _⟩) <;>
                    rw [hm] at ht <;> simp [Fe.M.exec_pure] at ht
              subst e2
              exact .goto hb he (Havoc.refl _ _ _)
                (ihH env₁ b.body f.name true w (.ok (env₂, w₂)) hbody)
                (Havoc.refl _ _ _) (fun _ => rfl) ht (ihG f env₂ (some id) d w₂ r hr)
            | done vals =>
              simp only [Fe.M.exec_pure, Option.some.injEq] at hr
              subst hr
              exact .done hb he (Havoc.refl _ _ _)
                (ihH env₁ b.body f.name true w (.ok (env₂, w₂)) hbody)
                (Havoc.refl _ _ _) (fun _ => rfl) ht
  exact H name args w r h

private theorem noClob_body_rel {M : Module} {c : Ctx} {I : ExecutionEnv} {Cl : SpCallRel}
    (hCl : ∀ i g a w r, i = [] → Cl i g a w r → r ≠ .error (.panic spillClobbered))
    {fn : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody (plainEnv M c I) Cl fn inh sl env ss w out) :
    inh = [] → out ≠ .error (.panic spillClobbered) :=
  match D with
  | .nil => fun _ h => by cases h
  | .havoc _ h => noClob_body_rel hCl h
  | .step _ _ _ _ _ _ h => noClob_body_rel hCl h
  | .exit _ hr => fun _ h => by cases h; exact noPanic_runInst c env _ I w spillClobbered hr
  | .clobber _ _ hk => fun hi => by subst hi; exact absurd (kept_plain fn _ _ _) hk
  | .call _ _ _ _ _ _ _ _ h => noClob_body_rel hCl h
  | .callExit (ws := ws) _ _ hws _ hg => fun hi h => by
    subst hi
    have hws0 : ws = [] := by
      cases ws with
      | nil => rfl
      | cons x xs => exact absurd (hws x (List.mem_cons_self ..)) (by simp [plainEnv])
    cases h; exact hCl _ _ _ _ _ (by simp [hws0]) hg rfl

private theorem noClob_blocks_rel {M : Module} {c : Ctx} {I : ExecutionEnv} {Cl : SpCallRel}
    (hCl : ∀ i g a w r, i = [] → Cl i g a w r → r ≠ .error (.panic spillClobbered))
    {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks (plainEnv M c I) Cl f inh env prev id w out) :
    inh = [] → out ≠ .error (.panic spillClobbered) :=
  match D with
  | .goto _ _ _ _ _ _ _ h => noClob_blocks_rel hCl h
  | .done _ _ _ _ _ _ _ => fun _ h => by cases h
  | .termExit (env₂ := env₂) (w₃ := w₃) _ _ _ _ _ _ ht => fun _ h => by
    cases h; exact noPanic_runTerm env₂ _ I w₃ spillClobbered ht
  | .bodyExit _ _ _ hbody => fun hi h => by cases h; exact noClob_body_rel hCl hbody hi rfl

/-- No `ExecSp` derivation in `plainEnv` with `inh = []` ends in `spillClobbered`. -/
theorem noClob_execSp {M : Module} {c : Ctx} {I : ExecutionEnv} {inh : List Nat} {name : String}
    {args : List Val} {w : World} {r : Except (Exit World) (List Val × World)}
    (D : ExecSp (plainEnv M c I) inh name args w r) (hi : inh = []) :
    r ≠ .error (.panic spillClobbered) :=
  ExecSp.induction (P := fun inh _ _ _ r => inh = [] → r ≠ .error (.panic spillClobbered))
    (fun _ _ _ _ _ hrun hi => by
      obtain ⟨_, _, _, _, _, _, hbl⟩ := hrun
      exact noClob_blocks_rel (fun _ _ _ _ _ hi' h => h hi') hbl hi)
    D hi

private theorem proj_body_rel {M : Module} {c : Ctx} {I : ExecutionEnv} {Cl : SpCallRel}
    (hMm : M.machine = true)
    (hCl : ∀ i g a w r, i = [] → Cl i g a w r → IntVals a →
      ResRel Eq (some r) ((runFunc M c g a).exec I w))
    {fn : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w' : World}
    {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody (plainEnv M c I) Cl fn inh sl env ss w' out) :
    inh = [] → EnvInt env → (∀ s ∈ ss, s.inst.machine = true) →
    ∀ w, WRel w' w → ResRel Eq (some out) ((runBodyO (runFunc M c) c env ss).exec I w) :=
  match D with
  | .nil => fun _ _ _ w hw => by
    simp only [runBodyO, Fe.M.exec_pure, ResRel]
    exact ⟨trivial, hw⟩
  | .havoc hv D' => fun hi hint hm w hw =>
    proj_body_rel hMm hCl D' hi hint hm w ((Havoc.nil_wrel hv).symm.trans hw)
  | .step (s := s) (vals := vals) (env' := env') hc hr _ hb hs _ D' => fun hi hint hm w hw => by
    have hsm := hm s (List.mem_cons_self ..)
    have h1 := Approx.runInst (c' := c) (c := c) (EnvSub.refl env) rfl s.inst hsm I _ w hw
    dsimp only [plainEnv] at hr; rw [hr] at h1
    rcases hx : (runInst c env s.inst).exec I w with _ | (e | ⟨vals₁, w₁⟩) <;> rw [hx] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨hveq, hw₁⟩ := h1
    rw [← hveq] at hx
    obtain ⟨hl, heq, -⟩ := bind_ok_spec hb
    have hiv := returns_runInst hint c s.inst hsm I w vals w₁ hx
    have hbi : (bind env s.dsts vals).exec I w₁ = some (.ok (env', w₁)) := by
      rw [heq]; exact bind_exec_of hl
    have hst : (runStmtO (runFunc M c) c env s).exec I w = some (.ok (vals, w₁)) := by
      rw [runStmtO_inst hc]; exact hx
    simp only [runBodyO, Fe.M.exec_bind, hst, hbi]
    exact proj_body_rel hMm hCl D' hi (envInt_bind hint hiv heq)
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) w₁ ((Havoc.nil_wrel hs).symm.trans hw₁)
  | .exit (s := s) hc hr => fun _ _ hm w hw => by
    have hsm := hm s (List.mem_cons_self ..)
    have h1 := Approx.runInst (c' := c) (c := c) (EnvSub.refl env) rfl s.inst hsm I _ w hw
    dsimp only [plainEnv] at hr; rw [hr] at h1
    rcases hx : (runInst c env s.inst).exec I w with _ | (e | ⟨vals₁, w₁⟩) <;> rw [hx] at h1
    · exact h1.elim
    · have hst : (runStmtO (runFunc M c) c env s).exec I w = some (.error e) := by
        rw [runStmtO_inst hc]; exact hx
      simp only [runBodyO, Fe.M.exec_bind, hst, ResRel]
      exact h1
    · exact h1.elim
  | .clobber _ _ hk => fun hi => by subst hi; exact absurd (kept_plain fn _ _ _) hk
  | .call (s := s) (g := g) (args := args) (vs := vs) (ws := ws) (vals := vals) (env' := env') hi ha hws _ hg hb hs _ D' =>
      fun hinh hint hm w hw => by
    have hws0 : ws = [] := by
      cases ws with
      | nil => rfl
      | cons x xs => exact absurd (hws x (List.mem_cons_self ..)) (by simp [plainEnv])
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) I _ w hw
    dsimp only [plainEnv] at ha; rw [ha] at h1
    rcases hxa : (args.mapM (evalOperand env)).exec I w with _ | (e | ⟨vs₁, w₁⟩) <;>
      rw [hxa] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨hvseq, -⟩ := h1
    rw [← hvseq] at hxa
    have hw1 : w₁ = w := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hxa
    rw [hw1] at hxa
    have hvsi := returns_evalOperands hint args I w vs w hxa
    have hg1 := hCl (inh ++ ws) g vs _ _ (by simp [hinh, hws0]) hg hvsi
    have hg2 := runFunc_mono hMm c g vs hvsi I _ w hw
    rcases hg' : (runFunc M c g vs).exec I _ with _ | (e' | ⟨vals', w₁'⟩)
    · rw [hg'] at hg1; exact hg1.elim
    · rw [hg'] at hg1; exact hg1.elim
    rw [hg'] at hg1 hg2
    obtain ⟨hveq1, hw₁'⟩ := hg1
    rcases hgw : (runFunc M c g vs).exec I w with _ | (e | ⟨vals₂, w₂⟩) <;> rw [hgw] at hg2
    · exact hg2.elim
    · exact hg2.elim
    obtain ⟨hveq2, hw₂⟩ := hg2
    rw [← hveq2, ← hveq1] at hgw
    have hiv := runFunc_intRet hMm c g vs hvsi I w vals w₂ hgw
    obtain ⟨hl, heq, -⟩ := bind_ok_spec hb
    have hbi : (bind env s.dsts vals).exec I w₂ = some (.ok (env', w₂)) := by
      rw [heq]; exact bind_exec_of hl
    have hst : (runStmtO (runFunc M c) c env s).exec I w = some (.ok (vals, w₂)) := by
      simp only [runStmtO, hi, Fe.M.exec_bind, hxa, hgw]
    simp only [runBodyO, Fe.M.exec_bind, hst, hbi]
    exact proj_body_rel hMm hCl D' hinh (envInt_bind hint hiv heq)
      (fun s' hs' => hm s' (List.mem_cons_of_mem _ hs')) w₂
      ((Havoc.nil_wrel hs).symm.trans (hw₁'.trans hw₂))
  | .callExit (s := s) (g := g) (args := args) (ws := ws) hi ha hws _ hg =>
      fun hinh hint _ w hw => by
    subst hinh
    have hws0 : ws = [] := by
      cases ws with
      | nil => rfl
      | cons x xs => exact absurd (hws x (List.mem_cons_self ..)) (by simp [plainEnv])
    have h1 := (Approx.mapM' (Approx.evalOperand (EnvSub.refl env)) args) I _ w hw
    dsimp only [plainEnv] at ha; rw [ha] at h1
    rcases hxa : (args.mapM (evalOperand env)).exec I w with _ | (e | ⟨vs₁, w₁⟩) <;>
      rw [hxa] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨hvseq, -⟩ := h1
    subst hvseq
    have hw1 : w₁ = w := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hxa
    rw [hw1] at hxa
    have hvsi := returns_evalOperands hint args I w _ w hxa
    have hg1 := hCl ([] ++ ws) g _ _ _ (by simp [hws0]) hg hvsi
    have hg2 := runFunc_mono hMm c g _ hvsi I _ w hw
    rcases hg' : (runFunc M c g _).exec I _ with _ | (e' | ⟨vals', w₁'⟩)
    · rw [hg'] at hg1; exact hg1.elim
    · rw [hg'] at hg1 hg2
      rcases hgw : (runFunc M c g _).exec I w with _ | (e | ⟨vals₂, w₂⟩) <;> rw [hgw] at hg2
      · exact hg2.elim
      · have hst : (runStmtO (runFunc M c) c env s).exec I w = some (.error e) := by
          simp only [runStmtO, hi, Fe.M.exec_bind, hxa, hgw]
        simp only [runBodyO, Fe.M.exec_bind, hst, ResRel]
        exact ExitRel.trans hg1 hg2
      · exact hg2.elim
    · rw [hg'] at hg1; exact hg1.elim

private theorem proj_blocks_rel {M : Module} {c : Ctx} {I : ExecutionEnv} {Cl : SpCallRel}
    (hMm : M.machine = true)
    (hCl : ∀ i g a w r, i = [] → Cl i g a w r → IntVals a →
      ResRel Eq (some r) ((runFunc M c g a).exec I w))
    {f : Func} (hf : f.machine = true) {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w' : World} {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks (plainEnv M c I) Cl f inh env prev id w' out) :
    inh = [] → EnvInt env →
    ∀ w, WRel w' w → ResRel Eq (some out) ((runBlocksO (runFunc M c) c f env prev id).exec I w) :=
  match D with
  | .goto (b := b) (env₁ := env₁) (env₂ := env₂) (dest := dest) hb he hs₀ hbody hs₂ _ ht D' => fun hi hint w hw => by
    have hbm : ∀ s ∈ b.body, s.inst.machine = true := fun s hs =>
      List.all_eq_true.mp (List.all_eq_true.mp hf _ (List.mem_of_find?_eq_some hb)) s hs
    have h1 := Approx.enter env prev b I _ _ hw
    dsimp only [plainEnv] at he; rw [he] at h1
    rcases hew : (enter env prev b).exec I w with _ | (e | ⟨env₁', w₀⟩) <;> rw [hew] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨rfl, -⟩ := h1
    have hw0 : w₀ = w := QuietM.world (QuietM.enter env prev b) hew; rw [hw0] at hew
    have hint₁ := returns_enter_int hint prev b I w _ _ hew
    have hbd := proj_body_rel hMm hCl hbody hi hint₁ hbm w ((Havoc.nil_wrel hs₀).symm.trans hw)
    rcases hbw : (runBodyO (runFunc M c) c env₁ b.body).exec I w with _ | (e | ⟨env₂', w₂⟩) <;>
      rw [hbw] at hbd
    · exact hbd.elim
    · exact hbd.elim
    obtain ⟨rfl, hw₂⟩ := hbd
    have hint₂ := returns_runBodyO (runFunc_intRet hMm c) c env₁ b.body hint₁ hbm I w _ _ hbw
    have hw₃ := (Havoc.nil_wrel hs₂).symm.trans hw₂
    have ht1 := Approx.runTerm env₂ b.term I _ _ hw₃
    dsimp only [plainEnv] at ht; rw [ht] at ht1
    rcases htw : (runTerm env₂ b.term).exec I w₂ with _ | (e | ⟨nxt, w₃i⟩) <;> rw [htw] at ht1
    · exact ht1.elim
    · exact ht1.elim
    obtain ⟨rfl, hw₃'⟩ := ht1
    rw [runBlocksO]
    have hsb : (stepBlock (runFunc M c) c f env prev id).exec I w = some (.ok (.goto env₂ dest, w₃i)) := by
      unfold stepBlock; rw [hb]; dsimp only; rw [Fe.M.exec_bind, hew]; dsimp only; rw [Fe.M.exec_bind, hbw]; dsimp only; exact htw
    rw [Fe.M.exec_bind, hsb]; dsimp only
    exact proj_blocks_rel hMm hCl hf D' hi hint₂ w₃i hw₃'
  | .done (b := b) (env₁ := env₁) (env₂ := env₂) (vals := vals) hb he hs₀ hbody hs₂ _ ht => fun hi hint w hw => by
    have hbm : ∀ s ∈ b.body, s.inst.machine = true := fun s hs =>
      List.all_eq_true.mp (List.all_eq_true.mp hf _ (List.mem_of_find?_eq_some hb)) s hs
    have h1 := Approx.enter env prev b I _ _ hw
    dsimp only [plainEnv] at he; rw [he] at h1
    rcases hew : (enter env prev b).exec I w with _ | (e | ⟨env₁', w₀⟩) <;> rw [hew] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨rfl, -⟩ := h1
    have hw0 : w₀ = w := QuietM.world (QuietM.enter env prev b) hew; rw [hw0] at hew
    have hint₁ := returns_enter_int hint prev b I w _ _ hew
    have hbd := proj_body_rel hMm hCl hbody hi hint₁ hbm w ((Havoc.nil_wrel hs₀).symm.trans hw)
    rcases hbw : (runBodyO (runFunc M c) c env₁ b.body).exec I w with _ | (e | ⟨env₂', w₂⟩) <;>
      rw [hbw] at hbd
    · exact hbd.elim
    · exact hbd.elim
    obtain ⟨rfl, hw₂⟩ := hbd
    have hw₃ := (Havoc.nil_wrel hs₂).symm.trans hw₂
    have ht1 := Approx.runTerm env₂ b.term I _ _ hw₃
    dsimp only [plainEnv] at ht; rw [ht] at ht1
    rcases htw : (runTerm env₂ b.term).exec I w₂ with _ | (e | ⟨nxt, w₃i⟩) <;> rw [htw] at ht1
    · exact ht1.elim
    · exact ht1.elim
    obtain ⟨rfl, hw₃'⟩ := ht1
    rw [runBlocksO]
    have hsb : (stepBlock (runFunc M c) c f env prev id).exec I w = some (.ok (.done vals, w₃i)) := by
      unfold stepBlock; rw [hb]; dsimp only; rw [Fe.M.exec_bind, hew]; dsimp only; rw [Fe.M.exec_bind, hbw]; dsimp only; exact htw
    rw [Fe.M.exec_bind, hsb]; dsimp only; rw [Fe.M.exec_pure]
    exact ⟨rfl, hw₃'⟩
  | .termExit (b := b) (env₁ := env₁) (env₂ := env₂) hb he hs₀ hbody hs₂ _ ht => fun hi hint w hw => by
    have hbm : ∀ s ∈ b.body, s.inst.machine = true := fun s hs =>
      List.all_eq_true.mp (List.all_eq_true.mp hf _ (List.mem_of_find?_eq_some hb)) s hs
    have h1 := Approx.enter env prev b I _ _ hw
    dsimp only [plainEnv] at he; rw [he] at h1
    rcases hew : (enter env prev b).exec I w with _ | (e | ⟨env₁', w₀⟩) <;> rw [hew] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨rfl, -⟩ := h1
    have hw0 : w₀ = w := QuietM.world (QuietM.enter env prev b) hew; rw [hw0] at hew
    have hint₁ := returns_enter_int hint prev b I w _ _ hew
    have hbd := proj_body_rel hMm hCl hbody hi hint₁ hbm w ((Havoc.nil_wrel hs₀).symm.trans hw)
    rcases hbw : (runBodyO (runFunc M c) c env₁ b.body).exec I w with _ | (e | ⟨env₂', w₂⟩) <;>
      rw [hbw] at hbd
    · exact hbd.elim
    · exact hbd.elim
    obtain ⟨rfl, hw₂⟩ := hbd
    have hw₃ := (Havoc.nil_wrel hs₂).symm.trans hw₂
    have ht1 := Approx.runTerm env₂ b.term I _ _ hw₃
    dsimp only [plainEnv] at ht; rw [ht] at ht1
    rcases htw : (runTerm env₂ b.term).exec I w₂ with _ | (e | ⟨nxt, w₃i⟩) <;> rw [htw] at ht1
    · exact ht1.elim
    · rw [runBlocksO]
      have hsb : (stepBlock (runFunc M c) c f env prev id).exec I w = some (.error e) := by
        unfold stepBlock; rw [hb]; dsimp only; rw [Fe.M.exec_bind, hew]; dsimp only; rw [Fe.M.exec_bind, hbw]; dsimp only; exact htw
      rw [Fe.M.exec_bind, hsb]; exact ht1
    · exact ht1.elim
  | .bodyExit (b := b) (env₁ := env₁) hb he hs₀ hbody => fun hi hint w hw => by
    have hbm : ∀ s ∈ b.body, s.inst.machine = true := fun s hs =>
      List.all_eq_true.mp (List.all_eq_true.mp hf _ (List.mem_of_find?_eq_some hb)) s hs
    have h1 := Approx.enter env prev b I _ _ hw
    dsimp only [plainEnv] at he; rw [he] at h1
    rcases hew : (enter env prev b).exec I w with _ | (e | ⟨env₁', w₀⟩) <;> rw [hew] at h1
    · exact h1.elim
    · exact h1.elim
    obtain ⟨rfl, -⟩ := h1
    have hw0 : w₀ = w := QuietM.world (QuietM.enter env prev b) hew; rw [hw0] at hew
    have hint₁ := returns_enter_int hint prev b I w _ _ hew
    have hbd := proj_body_rel hMm hCl hbody hi hint₁ hbm w ((Havoc.nil_wrel hs₀).symm.trans hw)
    rcases hbw : (runBodyO (runFunc M c) c env₁ b.body).exec I w with _ | (e | ⟨env₂', w₂⟩) <;>
      rw [hbw] at hbd
    · exact hbd.elim
    · rw [runBlocksO]
      have hsb : (stepBlock (runFunc M c) c f env prev id).exec I w = some (.error e) := by
        unfold stepBlock; rw [hb]; dsimp only; rw [Fe.M.exec_bind, hew]; dsimp only; rw [Fe.M.exec_bind, hbw]
      rw [Fe.M.exec_bind, hsb]; exact hbd
    · exact hbd.elim

/-- An `ExecSp` derivation in `plainEnv` of a machine module projects to `runFunc`. -/
theorem proj_execSp {M : Module} (hMm : M.machine = true) {c : Ctx} {I : ExecutionEnv}
    {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)}
    (D : ExecSp (plainEnv M c I) inh name args w r) (hi : inh = []) (hargs : IntVals args) :
    ResRel Eq (some r) ((runFunc M c name args).exec I w) :=
  ExecSp.induction
    (P := fun inh name args w r => inh = [] → IntVals args →
      ResRel Eq (some r) ((runFunc M c name args).exec I w))
    (fun _ name args w r hrun hi hargs => by
      obtain ⟨f, entry, env, hf, he, hb, hbl⟩ := hrun
      have hint := returns_bind_int EnvInt.empty hargs I w env w hb
      have h1 := proj_blocks_rel hMm (fun _ _ _ _ _ hi' h ha => h hi' ha)
        (Module.machine_func hMm hf) hbl hi hint w (WRel.refl w)
      have h2 := runFuncO_approx hMm c name args hargs I w w (WRel.refl w)
      have hrf : (runFuncO (runFunc M c) c (M.func? name) args).exec I w =
          (runBlocksO (runFunc M c) c f env none entry.id).exec I w := by
        have hf' : M.func? name = some f := hf
        have hb' : (bind {} f.params args).exec I w = some (.ok (env, w)) := hb
        unfold runFuncO; rw [hf']; dsimp only; rw [he]; dsimp only
        rw [Fe.M.exec_bind, hb']
      rw [hrf] at h2
      exact resRel_trans_eq h1 h2)
    D hi hargs

/-- On machine modules, `ExecLiftAt` implies `ModRefinesAt`. -/
theorem ExecLiftAt.toModRefinesAt {roots syms : List String} {M' M : Module}
    (hM' : M'.machine = true) (hM : M.machine = true) (hl : ExecLiftAt roots syms M' M) :
    ModRefinesAt roots syms M' M := by
  intro c hc name hname args hargs I w' w hw
  rcases hr' : (runFunc M' c name args).exec I w' with _ | r'
  · trivial
  have hm := runFunc_mono hM' c name args hargs I w' w hw
  rw [hr'] at hm
  rcases hr'' : (runFunc M' c name args).exec I w with _ | r''
  · rw [hr''] at hm; cases r' <;> exact hm.elim
  rw [hr''] at hm
  have hemp := embed_runFunc hr''
  obtain ⟨r, hr, hsp⟩ := hl (plainEnv M' c I) hc [] name hname args w r'' hargs hemp
  have hnc := noClob_execSp hr rfl
  have hrel : ResRel Eq (some r'') (some r) := by
    rcases hsp with hsp | hsp
    · exact absurd hsp hnc
    · rcases r'' with e'' | ⟨a'', w''⟩ <;> rcases r with e | ⟨a, w₁⟩ <;>
        simp only [ResRel] at hsp ⊢ <;> exact hsp
  have hproj := proj_execSp hM hr rfl hargs
  exact resRel_trans_eq (resRel_trans_eq hm hrel) hproj

/-! ## `dropAt` / `expandAt` / `buildSub` / `xform` helpers -/

private def dropAtFrom {α : Type} (idx : Nat) (idxs : List Nat) : List α → List α
  | [] => []
  | x :: xs => if idxs.contains idx then dropAtFrom (idx + 1) idxs xs else x :: dropAtFrom (idx + 1) idxs xs

private theorem dropAtFrom_eq_zipIdx {α : Type} (idxs : List Nat) :
    ∀ (idx : Nat) (xs : List α),
      dropAtFrom idx idxs xs =
        (xs.zipIdx idx).filterMap fun (x, i) => if idxs.contains i then none else some x
  | _, [] => rfl
  | idx, x :: xs => by
    simp only [dropAtFrom, List.zipIdx_cons, List.filterMap_cons]
    split <;> simp [dropAtFrom_eq_zipIdx idxs (idx + 1) xs]

private theorem dropAt_eq_dropAtFrom {α : Type} (idxs : List Nat) (xs : List α) :
    dropAt idxs xs = dropAtFrom 0 idxs xs :=
  (dropAtFrom_eq_zipIdx idxs 0 xs).symm

private theorem dropAtFrom_length_lt {α : Type} (idxs : List Nat) :
    ∀ (idx : Nat) (xs : List α), (∃ k, k < xs.length ∧ idxs.contains (idx + k) = true) →
      (dropAtFrom idx idxs xs).length < xs.length
  | _, [], ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | idx, x :: xs, ⟨k, hk, hmem⟩ => by
    simp only [dropAtFrom]
    by_cases h0 : idxs.contains idx = true
    · simp only [h0, ↓reduceIte, List.length_cons]
      have hle : ∀ (j : Nat) (ys : List α), (dropAtFrom j idxs ys).length ≤ ys.length := by
        intro j ys; induction ys generalizing j with
        | nil => exact Nat.le_refl 0
        | cons _ _ ih =>
          simp only [dropAtFrom]
          split
          · exact Nat.le_trans (ih _) (Nat.le_succ _)
          · exact Nat.succ_le_succ (ih _)
      exact Nat.lt_succ_of_le (hle (idx + 1) xs)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases k with
      | zero =>
        rw [Nat.add_zero] at hmem
        exact absurd hmem h0
      | succ k' =>
        have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
        have hm' : idxs.contains ((idx + 1) + k') = true := by
          rwa [show (idx + 1) + k' = idx + (k' + 1) by omega]
        exact Nat.succ_lt_succ (dropAtFrom_length_lt idxs (idx + 1) xs ⟨k', hk', hm'⟩)

/-- Reconstruct original argument list for `callee` from dropped arguments `args'`. -/
def expandAt (idx : Nat) (ca : List (Nat × Nat)) : List (Nat × Ty) → List Val → List Val
  | [], _ => []
  | (_, ty) :: ps, args' =>
    match ca.lookup idx, ty with
    | some imm, .int bits => .int bits imm :: expandAt (idx + 1) ca ps args'
    | _, _ =>
      match args' with
      | v :: vs => v :: expandAt (idx + 1) ca ps vs
      | [] => []

private theorem lookup_isSome_iff_contains_fst {α : Type} [BEq α] [LawfulBEq α] {β : Type}
    (l : List (α × β)) (k : α) : (l.lookup k).isSome = (l.map (·.1)).contains k := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.lookup, List.map_cons, List.contains_cons]
    cases h : (k == p.1) with
    | true => simp
    | false =>
      have h' : (p.1 == k) = false := by
        cases h2 : (p.1 == k) with
        | false => rfl
        | true =>
          rw [beq_iff_eq] at h2; subst h2; simp at h
      simp [ih]

private theorem strictlyInc_lt : ∀ {a : Nat} {l : List Nat}, strictlyInc (a :: l) = true →
    ∀ x ∈ l, a < x
  | _, [], _, _, hx => nomatch hx
  | a, b :: rest, h, x, hx => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (strictlyInc_lt h.2 x hx')

private theorem strictlyInc_nodup : ∀ {l : List Nat}, strictlyInc l = true → l.Nodup
  | [], _ => .nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hlt := strictlyInc_lt h
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hlt a hm), strictlyInc_nodup h.2⟩

private theorem lookup_of_mem_nodup {α : Type} [BEq α] [LawfulBEq α] {β : Type} :
    ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {k v}, (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, hm => nomatch hm
  | (a, b) :: rest, hnd, k, v, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    rcases List.mem_cons.mp hm with h | hm'
    · cases h; simp
    · cases hk : (k == a) with
      | true =>
        rw [beq_iff_eq] at hk; subst hk
        exact absurd (List.mem_map.mpr ⟨(k, v), hm', rfl⟩) hnd.1
      | false => exact lookup_of_mem_nodup hnd.2 hm'

private theorem mem_of_lookup_some {α : Type} [BEq α] [LawfulBEq α] {β : Type} :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h; cases h; rw [beq_iff_eq] at hk; subst hk; exact List.mem_cons_self ..
    | false =>
      rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_some h)


private theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    rcases h1 : f x with _ | y
    · simp [h1] at h
    rcases h2 : List.mapM (m := Option) f xs with _ | ys'
    · simp [h1, h2] at h
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [mapM_option_length h2]

private theorem mapM_option_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} (h : xs.mapM f = some ys) (k : Nat) (hk : k < xs.length),
      f xs[k] = some (ys[k]'(by have := mapM_option_length h; omega))
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | x :: xs, ys, h, k, hk => by
    simp only [List.mapM_cons] at h
    rcases h1 : f x with _ | y
    · simp [h1] at h
    rcases h2 : List.mapM (m := Option) f xs with _ | ys'
    · simp [h1, h2] at h
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    cases k with
    | zero => simpa using h1
    | succ k' => exact mapM_option_getElem h2 k' (Nat.lt_of_succ_lt_succ hk)

private theorem buildSub_spec {params : List (Nat × Ty)} :
    ∀ {ca : List (Nat × Nat)} {sub : List (Nat × Operand)}, buildSub params ca = some sub →
      (∀ i imm, (i, imm) ∈ ca → ∃ v bits, params[i]? = some (v, .int bits) ∧ imm < 2 ^ bits ∧
        (v, Operand.imm bits imm) ∈ sub) ∧
      (∀ v o, (v, o) ∈ sub → ∃ i bits imm, (i, imm) ∈ ca ∧ params[i]? = some (v, .int bits) ∧
        imm < 2 ^ bits ∧ o = .imm bits imm)
  | [], sub, hb => by
    simp only [buildSub, List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
    subst hb
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | (i, imm) :: rest, sub, hb => by
    unfold buildSub at hb
    rw [List.mapM_cons] at hb
    cases hp : params[i]? with
    | none => simp [hp] at hb
    | some p =>
      rcases p with ⟨v, ty⟩
      cases ty with
      | int bits =>
        by_cases hlt : imm < 2 ^ bits
        · simp only [hp, hlt, ↓reduceIte] at hb
          cases hrest : buildSub params rest with
          | none => unfold buildSub at hrest; simp [hrest] at hb
          | some sub' =>
            unfold buildSub at hrest
            simp only [hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at hb
            subst hb
            obtain ⟨ih1, ih2⟩ := buildSub_spec (ca := rest) (sub := sub') hrest
            refine ⟨fun i' imm' hm => ?_, fun v' o' hm => ?_⟩
            · rcases List.mem_cons.mp hm with h | hm'
              · cases h; exact ⟨v, bits, hp, hlt, List.mem_cons_self ..⟩
              · obtain ⟨v₁, b₁, hp₁, hlt₁, hmem₁⟩ := ih1 i' imm' hm'
                exact ⟨v₁, b₁, hp₁, hlt₁, List.mem_cons_of_mem _ hmem₁⟩
            · rcases List.mem_cons.mp hm with h | hm'
              · cases h; exact ⟨i, bits, imm, List.mem_cons_self .., hp, hlt, rfl⟩
              · obtain ⟨i₁, b₁, imm₁, hc₁, hp₁, hlt₁, ho₁⟩ := ih2 v' o' hm'
                exact ⟨i₁, b₁, imm₁, List.mem_cons_of_mem _ hc₁, hp₁, hlt₁, ho₁⟩
        · simp [hp, hlt] at hb
      | _ => simp [hp] at hb

private theorem substOp_imm (sub : List (Nat × Operand)) (b v : Nat) :
    substOp sub (.imm b v) = .imm b v := rfl

private theorem expandAt_length (ca : List (Nat × Nat)) :
    ∀ (idx : Nat) (params : List (Nat × Ty)) (args' : List Val),
      args'.length = (dropAtFrom idx (ca.map (·.1)) params).length →
      (∀ k imm, ca.lookup (idx + k) = some imm → ∃ v bits, params[k]? = some (v, .int bits)) →
      (expandAt idx ca params args').length = params.length
  | _, [], _, _, _ => rfl
  | idx, (v, ty) :: ps, args', hlen, hty => by
    simp only [expandAt]
    simp only [dropAtFrom] at hlen
    have hct := lookup_isSome_iff_contains_fst ca idx
    rcases hlu : ca.lookup idx with _ | imm
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = false := by simpa using hct.symm
      rw [hc] at hlen; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      cases args' with
      | nil => cases hlen
      | cons a rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen ⊢
        exact expandAt_length ca (idx + 1) ps rest hlen fun k imm' hk =>
          hty (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega])
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = true := by simpa using hct.symm
      rw [hc] at hlen; simp only [↓reduceIte] at hlen
      obtain ⟨_, bits, hp0⟩ := hty 0 imm (by simpa using hlu)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp0
      obtain ⟨_, rfl⟩ := hp0
      simp only [List.length_cons, Nat.succ.injEq]
      exact expandAt_length ca (idx + 1) ps args' hlen fun k imm' hk =>
        hty (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega])

private theorem expandAt_intVals (ca : List (Nat × Nat)) :
    ∀ (idx : Nat) (params : List (Nat × Ty)) (args' : List Val),
      IntVals args' → IntVals (expandAt idx ca params args')
  | _, [], _, _ => by simp [expandAt, IntVals]
  | idx, (_, ty) :: ps, args', hargs => by
    simp only [expandAt]
    cases ca.lookup idx with
    | some imm =>
      cases ty with
      | int bits =>
        simp only [IntVals, List.all_cons, Val.isInt, Bool.true_and]
        exact expandAt_intVals ca (idx + 1) ps args' hargs
      | _ =>
        cases args' with
        | nil => simp [IntVals]
        | cons a rest =>
          simp only [IntVals, List.all_cons, Bool.and_eq_true] at hargs ⊢
          exact ⟨hargs.1, expandAt_intVals ca (idx + 1) ps rest hargs.2⟩
    | none =>
      cases args' with
      | nil => simp [IntVals]
      | cons a rest =>
        simp only [IntVals, List.all_cons, Bool.and_eq_true] at hargs ⊢
        exact ⟨hargs.1, expandAt_intVals ca (idx + 1) ps rest hargs.2⟩

private theorem expandAt_bind_rel (ca : List (Nat × Nat)) :
    ∀ (idx : Nat) (params : List (Nat × Ty)) (args' : List Val) (env' env : Env),
      EnvSub env' env →
      (∀ p ∈ params, env'[p.1]? = none) →
      (params.map (·.1)).Nodup →
      args'.length = (dropAtFrom idx (ca.map (·.1)) params).length →
      (∀ k imm, ca.lookup (idx + k) = some imm →
        ∃ v bits, params[k]? = some (v, .int bits) ∧ imm < 2 ^ bits) →
      EnvSub (((dropAtFrom idx (ca.map (·.1)) params).zip args').foldl bindStep env')
             ((params.zip (expandAt idx ca params args')).foldl bindStep env) ∧
      (∀ k v bits imm, ca.lookup (idx + k) = some imm → params[k]? = some (v, .int bits) →
        ((params.zip (expandAt idx ca params args')).foldl bindStep env)[v]? = some (.int bits imm))
  | _, [], _, env', env, hsub, _, _, _, _ =>
    ⟨hsub, fun _ _ _ _ _ hp => by simp at hp⟩
  | idx, (v, ty) :: ps, args', env', env, hsub, hfresh, hnd, hlen, hty => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hct := lookup_isSome_iff_contains_fst ca idx
    simp only [dropAtFrom] at hlen ⊢
    simp only [expandAt]
    rcases hlu : ca.lookup idx with _ | imm
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = false := by simpa using hct.symm
      rw [hc] at hlen ⊢; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen ⊢
      cases args' with
      | nil => cases hlen
      | cons a rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.foldl_cons]
        have hsub1 : EnvSub (bindStep env' ((v, ty), a)) (bindStep env ((v, ty), a)) := by
          intro x vx hx
          simp only [bindStep, Std.TreeMap.getElem?_insert] at hx ⊢
          split at hx <;> split <;> first | exact hx | exact hsub x vx hx | contradiction
        have hfresh1 : ∀ p ∈ ps, (bindStep env' ((v, ty), a))[p.1]? = none := by
          intro p hp
          have hne : v ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          simp only [bindStep, Std.TreeMap.getElem?_insert]
          split
          · next hcmp => exact absurd (Nat.compare_eq_eq.mp hcmp) hne
          · exact hfresh p (List.mem_cons_of_mem _ hp)
        obtain ⟨ih1, ih2⟩ := expandAt_bind_rel ca (idx + 1) ps rest
          (bindStep env' ((v, ty), a)) (bindStep env ((v, ty), a)) hsub1 hfresh1 hnd.2 hlen
          (fun k imm' hk => hty (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega]))
        refine ⟨ih1, fun k v' bits imm' hk hp => ?_⟩
        cases k with
        | zero => simp at hk; rw [hlu] at hk; cases hk
        | succ k' =>
          exact ih2 k' v' bits imm' (by rwa [show (idx + 1) + k' = idx + (k' + 1) by omega]) hp
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = true := by simpa using hct.symm
      rw [hc] at hlen ⊢; simp only [↓reduceIte] at hlen ⊢
      obtain ⟨_, bits, hp0, hlt0⟩ := hty 0 imm (by simpa using hlu)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp0
      obtain ⟨_, rfl⟩ := hp0
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hsub1 : EnvSub env' (bindStep env ((v, .int bits), .int bits imm)) := by
        intro x vx hx
        simp only [bindStep, Std.TreeMap.getElem?_insert]
        split
        · next hcmp =>
          have heq := Nat.compare_eq_eq.mp hcmp; subst heq
          have hnone := hfresh (v, .int bits) (List.mem_cons_self ..)
          rw [hnone] at hx; cases hx
        · exact hsub x vx hx
      have hfresh1 : ∀ p ∈ ps, env'[p.1]? = none := fun p hp =>
        hfresh p (List.mem_cons_of_mem _ hp)
      obtain ⟨ih1, ih2⟩ := expandAt_bind_rel ca (idx + 1) ps args'
        env' (bindStep env ((v, .int bits), .int bits imm)) hsub1 hfresh1 hnd.2 hlen
        (fun k imm' hk => hty (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega]))
      refine ⟨ih1, fun k v' b' imm' hk hp => ?_⟩
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hk
        rw [hlu] at hk; injection hk with himm; subst himm
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, Ty.int.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rw [fold_get_not]
        · simp [bindStep, Val.as, Ty.bits, Nat.mod_eq_of_lt hlt0]
        · intro hx
          obtain ⟨⟨⟨xk, _⟩, _⟩, hmem, hxk⟩ := List.mem_map.mp hx
          have hmem' := List.of_mem_zip hmem
          dsimp only at hxk; subst hxk
          exact hnd.1 (List.mem_map.mpr ⟨(xk, _), hmem'.1, rfl⟩)
      | succ k' =>
        exact ih2 k' v' b' imm' (by rwa [show (idx + 1) + k' = idx + (k' + 1) by omega]) hp

/-! ## Module well-formedness preservation -/

private theorem xformStmt_call_callee_ne {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {s s' : Stmt} {args : List Operand}
    (hca : ca ≠ []) (hb : ∀ i imm, (i, imm) ∈ ca → i < params.length)
    (hi : s.inst = .call callee args) (hx : xformStmt callee params ca sub s = some s') :
    s' ≠ s := by
  unfold xformStmt at hx
  rw [hi] at hx
  simp only [beq_self_eq_true, ↓reduceIte] at hx
  split at hx
  · next hcm =>
    cases hx
    intro heq
    have hargEq : dropAt (ca.map (·.1)) (args.map (substOp sub)) = args := by
      have := congrArg Stmt.inst heq
      rw [hi] at this
      exact (Inst.call.inj this).2
    simp only [callArgsMatch, Bool.and_eq_true, beq_iff_eq] at hcm
    cases ca with
    | nil => exact hca rfl
    | cons p rest =>
      have hlt : p.1 < (args.map (substOp sub)).length := by
        rw [List.length_map, hcm.1]; exact hb p.1 p.2 (List.mem_cons_self ..)
      have hmem : (List.map (·.1) (p :: rest)).contains (0 + p.1) = true := by simp
      have hlen := dropAtFrom_length_lt (List.map (·.1) (p :: rest)) 0 (args.map (substOp sub))
        ⟨p.1, hlt, hmem⟩
      rw [← dropAt_eq_dropAtFrom, hargEq, List.length_map] at hlen
      exact Nat.lt_irrefl _ hlen
  · cases hx

private theorem inst_wf_congr_sig {sig₁ sig₂ : Sigs} {syms : List String} {n : Nat} {i : Inst}
    (h : ∀ g, (∃ args, i = .call g args) → sig₁ g = sig₂ g) :
    i.wf sig₁ syms n = i.wf sig₂ syms n := by
  cases i with
  | call g args =>
    simp only [Inst.wf]
    rw [h g ⟨args, rfl⟩]
  | evm op args => cases op <;> simp [Inst.wf]
  | _ => rfl

private theorem list_all_congr_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem func_wf_congr_sig {sig₁ sig₂ : Sigs} {syms : List String} {f : Func}
    (h : ∀ b ∈ f.blocks, ∀ s ∈ b.body, ∀ g args, s.inst = .call g args → sig₁ g = sig₂ g) :
    f.wf sig₁ syms = f.wf sig₂ syms := by
  unfold Func.wf
  congr 1
  refine list_all_congr_eq fun b hb => ?_
  congr 2
  refine list_all_congr_eq fun s hs => ?_
  exact inst_wf_congr_sig fun g ⟨args, hi⟩ => h b hb s hs g args hi

private theorem xformFunc_sig_ne {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {g g' : Func}
    (hne : g.name ≠ callee) (hx : xformFunc callee params ca sub g = some g') :
    g'.name = g.name ∧ g'.params = g.params ∧ g'.rets = g.rets := by
  unfold xformFunc at hx
  have hne' : (g.name == callee) = false := beq_false_of_ne hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte] at hx
  rcases hbl : List.mapM (m := Option) (xformBlock callee params ca []) g.blocks with _ | bs'
  · simp [hbl] at hx
  simp only [hbl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
  subst hx; exact ⟨rfl, rfl, rfl⟩

private theorem find?_map_funcStep {fs : List FuncStep} {name : String}
    (hnm : ∀ s ∈ fs, s.out.func.name = s.func) :
    (fs.map (·.out.func)).find? (·.name == name) = (fs.find? (·.func == name)).map (·.out.func) := by
  induction fs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.find?_cons]
    have h1 := hnm s (List.mem_cons_self ..)
    rw [h1]
    cases (s.func == name) with
    | true => rfl
    | false => exact ih fun s' hs' => hnm s' (List.mem_cons_of_mem _ hs')

/-- A `const_call_args` step accepted by `ConstCallArgs.checkStep` preserves `Module.wf`. -/
theorem stepOut_wf_constCallArgs {roots syms : List String} {M : Module} {fs : List FuncStep}
    (hM : M.wf syms = true) (hc : ConstCallArgs.checkStep roots syms M fs = true) :
    (stepOut M fs).wf syms = true := by
  unfold ConstCallArgs.checkStep at hc
  split at hc
  · next hemp =>
    have hnil : fs = [] := List.isEmpty_iff.mp hemp
    subst hnil
    have : stepOut M [] = M := by
      unfold stepOut Module.update; simp
    rwa [this]
  · rcases hcs : findCalleeStep fs with _ | cs <;> rw [hcs] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    next hnotroot hoca hinc hnd hfsOk =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnotroot hoca hinc hnd hfsOk
    rcases hfc : M.func? cs.func with _ | fCallee <;> rw [hfc] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    next hndp =>
    rcases hsub : buildSub fCallee.params cs.facts.constArgs with _ | sub <;> rw [hsub] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    next hdefs =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨hfsWf, hAll⟩ := hc
    have hnm : ∀ s ∈ fs, s.out.func.name = s.func := fun s hs => by
      have h1 := List.all_eq_true.mp hfsOk s hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.1.1
    have hcaNe : cs.facts.constArgs ≠ [] := by
      simp only [onlyConstArgs, Bool.and_eq_true, Bool.not_eq_true'] at hoca
      intro h; simp [h] at hoca
    have hcaLt : ∀ i imm, (i, imm) ∈ cs.facts.constArgs → i < fCallee.params.length := fun i imm hm => by
      obtain ⟨v, bits, hp, _, _⟩ := (buildSub_spec hsub).1 i imm hm
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp; cases hp
    have hsigNe : ∀ h, h ≠ cs.func → (stepOut M fs).sig h = M.sig h := by
      intro h hne
      unfold Module.sig stepOut
      rw [Module.update_func?]
      rcases hm : M.func? h with _ | g
      · rfl
      simp only [Option.map_some]
      have hgMem := List.mem_of_find?_eq_some hm
      have hgName : g.name = h := by simpa using List.find?_some hm
      have hgAll := hAll g hgMem
      rcases hxg : xformFunc cs.func fCallee.params cs.facts.constArgs sub g with _ | g' <;>
        rw [hxg] at hgAll
      · cases hgAll
      rw [find?_map_funcStep hnm]
      rcases hfind : fs.find? (·.func == g.name) with _ | s <;> rw [hfind] at hgAll ⊢
      · rfl
      · simp only [decide_eq_true_eq] at hgAll
        obtain ⟨_, hp', hr'⟩ := xformFunc_sig_ne (hgName.symm ▸ hne) hxg
        simp only [Option.map_some, Option.getD_some, hgAll, hp', hr']
    unfold Module.wf
    rw [List.all_eq_true]
    intro f' hf'
    unfold stepOut Module.update at hf'
    obtain ⟨g, hgMem, rfl⟩ := List.mem_map.mp hf'
    rw [find?_map_funcStep hnm]
    have hgAll := hAll g hgMem
    rcases hxg : xformFunc cs.func fCallee.params cs.facts.constArgs sub g with _ | g' <;>
      rw [hxg] at hgAll
    · cases hgAll
    rcases hfind : fs.find? (·.func == g.name) with _ | s <;> rw [hfind] at hgAll ⊢
    · simp only [Option.map_none, Option.getD_none]
      simp only [decide_eq_true_eq] at hgAll
      have hgWf : g.wf M.sig syms = true := List.all_eq_true.mp hM g hgMem
      rw [← hgWf]
      apply func_wf_congr_sig
      intro b hb s hs callee' args hi
      apply hsigNe
      intro heq; subst heq
      unfold xformFunc at hxg; dsimp only at hxg
      rcases hbm : List.mapM (m := Option)
          (xformBlock cs.func fCallee.params cs.facts.constArgs (if g.name == cs.func then sub else []))
          g.blocks with _ | bs'
      · rw [hbm] at hxg; cases hxg
      rw [hbm] at hxg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxg
      subst hxg
      have hbsEq : bs' = g.blocks := congrArg Func.blocks hgAll
      subst hbsEq
      obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hb
      have hblk := mapM_option_getElem hbm k hk
      unfold xformBlock at hblk; dsimp only at hblk
      rcases hsm : List.mapM (m := Option)
          (xformStmt cs.func fCallee.params cs.facts.constArgs (if g.name == cs.func then sub else []))
          g.blocks[k].body with _ | ss'
      · rw [hsm] at hblk; cases hblk
      rw [hsm] at hblk
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hblk
      have hssEq : ss' = g.blocks[k].body := congrArg Block.body hblk
      subst hssEq
      rw [hbk] at hsm
      obtain ⟨j, hj, hsj⟩ := List.getElem_of_mem hs
      have hst := mapM_option_getElem hsm j hj
      exact xformStmt_call_callee_ne hcaNe hcaLt hi (by rw [← hsj]; exact hst) rfl
    · dsimp only [Option.map_some, Option.getD_some]
      have hsMem := List.mem_of_find?_eq_some hfind
      have h1 := hfsWf s hsMem
      have h2 := h1.2
      unfold FuncSnap.wf at h2
      simp only [Bool.and_eq_true] at h2
      exact h2.1

/-! ## Soundness of `ConstCallArgs.checkStep` on `ExecSp` -/

/-- Environment invariant relating transformed `env'` and original `env` under `sub`. -/
private def SubOk (sub : List (Nat × Operand)) (env' env : Env) : Prop :=
  EnvSub env' env ∧ EnvInt env ∧ ∀ v o, sub.lookup v = some o → opVal env o = env[v]?

private theorem subOk_opVal {sub : List (Nat × Operand)} {env' env : Env}
    (h : SubOk sub env' env) (o : Operand) : opVal env (substOp sub o) = opVal env o := by
  cases o with
  | imm b v => rfl
  | var x =>
    simp only [substOp]
    cases hlu : sub.lookup x with
    | none => rfl
    | some o' => exact h.2.2 x o' hlu

private theorem subOk_bind {sub : List (Nat × Operand)} {env' env : Env}
    (hsubImm : ∀ v o, (v, o) ∈ sub → ∃ b imm, o = .imm b imm)
    (h : SubOk sub env' env) {dsts : List (Nat × Ty)} {vals : List Val}
    (_hlen : dsts.length = vals.length) (hiv : IntVals vals)
    (hdisj : ∀ d ∈ dsts, ∀ v o, (v, o) ∈ sub → d.1 ≠ v) :
    SubOk sub ((dsts.zip vals).foldl bindStep env') ((dsts.zip vals).foldl bindStep env) := by
  refine ⟨EnvSub.fold h.1 _, envInt_bind h.2.1 hiv rfl, fun v o hlu => ?_⟩
  have hmem := mem_of_lookup_some hlu
  obtain ⟨b, imm, rfl⟩ := hsubImm v o hmem
  have hnot : v ∉ (dsts.zip vals).map (·.1.1) := by
    intro hm
    obtain ⟨⟨d, _⟩, hzm, hdv⟩ := List.mem_map.mp hm
    exact hdisj d (List.of_mem_zip hzm).1 v (.imm b imm) hmem hdv
  rw [fold_get_not _ _ _ hnot]
  exact h.2.2 v (.imm b imm) hlu

private theorem xformBlock_slotFree {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {b b' : Block}
    (hx : xformBlock callee params ca sub b = some b') (hf : b.slotFree = false) :
    b'.slotFree = false := by
  unfold xformBlock at hx
  rcases hbm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
  · simp [hbm] at hx
  simp only [hbm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
  subst hx
  simp only [Block.slotFree, Term.memFree_mapOps, Bool.and_eq_false_iff, Bool.not_eq_false'] at hf ⊢
  rcases hf with hany | hmf
  · left
    rw [List.any_eq_true] at hany ⊢
    obtain ⟨s, hsMem, hsw⟩ := hany
    obtain ⟨k, hk, hsk⟩ := List.getElem_of_mem hsMem
    have hst := mapM_option_getElem hbm k hk
    have hmem' : body'[k]'(by have := mapM_option_length hbm; omega) ∈ body' := List.getElem_mem _
    refine ⟨_, hmem', ?_⟩
    rw [hsk] at hst
    have hsEq : body'[k]'(by have := mapM_option_length hbm; omega) = s.mapOps (substOp sub) := by
      unfold xformStmt at hst
      cases hi : s.inst with
      | call g args =>
        rw [hi] at hst; dsimp only at hst
        cases hgc : (g == callee) with
        | true =>
          have hswf : s.slotWrite = false := Stmt.slotWrite_call hi
          rw [hswf] at hsw; cases hsw
        | false =>
          rw [hgc] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
          exact (Option.some.inj hst).symm
      | _ =>
        rw [hi] at hst; dsimp only at hst
        exact (Option.some.inj hst).symm
    rw [hsEq]
    exact Stmt.slotWrite_mapOps (substOp_imm sub) hsw
  · exact Or.inr hmf

private theorem xformFunc_blocks_mapM {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {ownSub : List (Nat × Operand)} {g g' : Func}
    (hx : xformFunc callee params ca ownSub g = some g') :
    g.blocks.mapM (xformBlock callee params ca (if g.name == callee then ownSub else [])) =
      some g'.blocks := by
  unfold xformFunc at hx
  dsimp only at hx
  rcases hbm : List.mapM (m := Option)
      (xformBlock callee params ca (if g.name == callee then ownSub else [])) g.blocks with _ | bs'
  · rw [hbm] at hx; simp at hx
  · rw [hbm] at hx; simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hx
    subst hx; rfl

private theorem mapM_option_find?_block {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {bs bs' : List Block}
    (hbm : bs.mapM (xformBlock callee params ca sub) = some bs') {id : Nat} {b' : Block}
    (hf' : bs'.find? (·.id == id) = some b') :
    ∃ b ∈ bs, bs.find? (·.id == id) = some b ∧ xformBlock callee params ca sub b = some b' := by
  induction bs generalizing bs' with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hbm
    subst hbm; simp at hf'
  | cons b rest ih =>
    simp only [List.mapM_cons] at hbm
    rcases hxb : xformBlock callee params ca sub b with _ | b1
    · simp [hxb] at hbm
    rcases hxr : List.mapM (m := Option) (xformBlock callee params ca sub) rest with _ | rest1
    · simp [hxb, hxr] at hbm
    simp only [hxb, hxr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hbm
    subst hbm
    have hid : b1.id = b.id := by
      unfold xformBlock at hxb
      rcases hb' : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | _
      · simp [hb'] at hxb
      simp only [hb', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxb
      subst hxb; rfl
    simp only [List.find?_cons, hid] at hf' ⊢
    cases hbid : (b.id == id) with
    | true =>
      rw [hbid] at hf'; cases hf'
      exact ⟨b, List.mem_cons_self .., rfl, hxb⟩
    | false =>
      rw [hbid] at hf'
      obtain ⟨b0, hb0Mem, hb0f, hxb0⟩ := ih hxr hf'
      exact ⟨b0, List.mem_cons_of_mem _ hb0Mem, hb0f, hxb0⟩

private theorem evalOperand_of_opVal {env : Env} {o : Operand} {v : Val}
    (h : opVal env o = some v) (I : ExecutionEnv) (w : World) :
    (evalOperand env o).exec I w = some (.ok (v, w)) := by
  cases o with
  | imm b val =>
    simp only [opVal, Option.some.injEq] at h; subst h; simp [evalOperand, Fe.M.exec_pure]
  | var x =>
    simp only [opVal] at h; simp [evalOperand, h, Fe.M.exec_pure]

private theorem opVal_of_evalOperand {env : Env} {o : Operand} {v : Val} {I : ExecutionEnv}
    {w w₁ : World} (h : (evalOperand env o).exec I w = some (.ok (v, w₁))) :
    opVal env o = some v ∧ w₁ = w := by
  cases o with
  | imm b val =>
    simp only [evalOperand, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by simp [opVal, h.1], h.2.symm⟩
  | var x =>
    simp only [evalOperand] at h
    cases hx : env[x]? with
    | none => rw [hx] at h; simp [stuck] at h
    | some vx =>
      rw [hx] at h
      simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨by simp [opVal, hx, h.1], h.2.symm⟩

private theorem eval_args_expandAt {sub : List (Nat × Operand)} {ca : List (Nat × Nat)}
    {env' env : Env} {I : ExecutionEnv} {w' w : World}
    (hsubOk : SubOk sub env' env) :
    ∀ (idx : Nat) (params : List (Nat × Ty)) (args : List Operand) (vs' : List Val),
      args.length = params.length →
      (∀ k imm, ca.lookup (idx + k) = some imm →
        ∃ v bits a, params[k]? = some (v, .int bits) ∧ args[k]? = some a ∧
          substOp sub a = .imm bits imm) →
      ((dropAtFrom idx (ca.map (·.1)) (args.map (substOp sub))).mapM (evalOperand env')).exec I w' =
        some (.ok (vs', w')) →
      (args.mapM (evalOperand env)).exec I w = some (.ok (expandAt idx ca params vs', w)) ∧
        IntVals (expandAt idx ca params vs')
  | _, [], [], vs', _, _, ha' => by
    simp only [List.map_nil, dropAtFrom, List.mapM_nil, Fe.M.exec_pure, Option.some.injEq,
      Except.ok.injEq, Prod.mk.injEq] at ha'
    simp [expandAt, Fe.M.exec_pure, IntVals]
  | _, [], _ :: _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, hlen, _, _ => by cases hlen
  | idx, (v, ty) :: ps, a :: rest, vs', hlen, hmatch, ha' => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, dropAtFrom] at ha'
    simp only [expandAt]
    have hct := lookup_isSome_iff_contains_fst ca idx
    rcases hlu : ca.lookup idx with _ | imm
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = false := by simpa using hct.symm
      rw [hc] at ha'; simp only [Bool.false_eq_true, ↓reduceIte, List.mapM_cons, Fe.M.exec_bind] at ha'
      rcases he1 : (evalOperand env' (substOp sub a)).exec I w' with _ | (e | ⟨v1, w1'⟩) <;>
        rw [he1] at ha' <;> dsimp only at ha'
      · cases ha'
      · obtain ⟨_, he⟩ := QuietM.evalOperand env' (substOp sub a) I w' _ he1; cases he
      · obtain ⟨hop', hw1'⟩ := opVal_of_evalOperand he1
        subst w1'
        rcases her : ((dropAtFrom (idx + 1) (ca.map (·.1)) (rest.map (substOp sub))).mapM
            (evalOperand env')).exec I w' with _ | (e | ⟨vs1', w2'⟩) <;>
          rw [her] at ha' <;> dsimp only at ha'
        · cases ha'
        · obtain ⟨_, he⟩ := QuietM.mapM (QuietM.evalOperand env') _ I w' _ her; cases he
        · simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at ha'
          obtain ⟨rfl, hw2'⟩ := ha'
          rw [hw2'] at her
          have hop : opVal env a = some v1 := by
            rw [← subOk_opVal hsubOk a]
            cases ho : substOp sub a with
            | imm b val =>
              rw [ho] at hop'; exact hop'
            | var x =>
              rw [ho] at hop'; simp only [opVal] at hop' ⊢
              exact hsubOk.1 x v1 hop'
          have hv1Int : v1.isInt = true := by
            cases a with
            | imm b val => simp [opVal] at hop; subst hop; rfl
            | var x => simp [opVal] at hop; exact hsubOk.2.1 x v1 hop
          obtain ⟨ihRun, ihInt⟩ := eval_args_expandAt hsubOk (idx + 1) ps rest vs1' hlen
            (fun k imm' hk => hmatch (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega]))
            her
          refine ⟨?_, ?_⟩
          · rw [List.mapM_cons, Fe.M.exec_bind, evalOperand_of_opVal hop I w]
            dsimp only
            rw [Fe.M.exec_bind, ihRun]
            simp [Fe.M.exec_pure]
          · simp only [IntVals, List.all_cons, hv1Int, Bool.true_and]
            exact ihInt
    · rw [hlu] at hct
      have hc : (ca.map (·.1)).contains idx = true := by simpa using hct.symm
      rw [hc] at ha'; simp only [↓reduceIte] at ha'
      obtain ⟨v0, bits, a0, hp0, ha0, hsub0⟩ := hmatch 0 imm (by simpa using hlu)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp0 ha0
      obtain ⟨rfl, rfl⟩ := hp0
      subst ha0
      have hop : opVal env a = some (.int bits imm) := by
        rw [← subOk_opVal hsubOk a, hsub0]; rfl
      obtain ⟨ihRun, ihInt⟩ := eval_args_expandAt hsubOk (idx + 1) ps rest vs' hlen
        (fun k imm' hk => hmatch (k + 1) imm' (by rwa [show idx + (k + 1) = (idx + 1) + k by omega]))
        ha'
      refine ⟨?_, ?_⟩
      · rw [List.mapM_cons, Fe.M.exec_bind, evalOperand_of_opVal hop I w]
        dsimp only
        rw [Fe.M.exec_bind, ihRun]
        simp [Fe.M.exec_pure]
      · simp only [IntVals, List.all_cons, Val.isInt, Bool.true_and]
        exact ihInt

private theorem enter_xformBlock {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {b b' : Block}
    {env' env env₁' : Env} {prev : Option Nat} {I : ExecutionEnv} {w' w : World}
    (hsubImm : ∀ v o, (v, o) ∈ sub → ∃ bits imm, o = .imm bits imm)
    (hdisj : ∀ φ ∈ b.phis, ∀ v o, (v, o) ∈ sub → φ.dst ≠ v)
    (hsubOk : SubOk sub env' env)
    (hxb : xformBlock callee params ca sub b = some b')
    (he' : (enter env' prev b').exec I w' = some (.ok (env₁', w'))) :
    ∃ env₁, (enter env prev b).exec I w = some (.ok (env₁, w)) ∧ SubOk sub env₁' env₁ := by
  unfold xformBlock at hxb
  rcases hbm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
  · simp [hbm] at hxb
  simp only [hbm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxb
  subst hxb
  rw [enter_eq] at he' ⊢
  unfold Steps.lift at he' ⊢
  rcases ho' : enterOpt env' prev
      ⟨b.id, b.phis.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) },
        body', b.term.mapOps (substOp sub)⟩ with _ | e1' <;> rw [ho'] at he'
  · simp [stuck] at he'
  simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at he'
  obtain ⟨rfl, -⟩ := he'
  unfold enterOpt at ho' ⊢
  have hphiVals : ∀ (ps : List Phi) (vs : List Val),
      (ps.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }).mapM
        (fun phi => prev >>= inc phi >>= opVal env') = some vs →
      ps.mapM (fun phi => prev >>= inc phi >>= opVal env) = some vs ∧ IntVals vs := by
    intro ps
    induction ps with
    | nil =>
      intro vs h; simp at h; subst h; exact ⟨rfl, by simp [IntVals]⟩
    | cons φ rest ih =>
      intro vs h
      simp only [List.map_cons, List.mapM_cons] at h ⊢
      have hinc : (prev >>= inc { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }) =
          (prev >>= inc φ).map (substOp sub) := by
        cases prev with
        | none => rfl
        | some q =>
          simp only [Option.bind_eq_bind, Option.bind_some, inc]
          rw [List.find?_map]
          have hcomp : ((fun x : Operand × Nat => x.2 == q) ∘ fun (o, p) => (substOp sub o, p)) =
              (fun x => x.2 == q) := rfl
          rw [hcomp]
          cases φ.incoming.find? (·.2 == q) <;> rfl
      rcases h1 : (prev >>= inc { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) } >>= opVal env') with _ | v1
      · rw [h1] at h; cases h
      rcases h2 : List.mapM (m := Option) (fun phi => prev >>= inc phi >>= opVal env')
          (rest.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }) with _ | vs1
      · rw [h1, h2] at h; cases h
      rw [h1, h2] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      rw [hinc] at h1
      rcases hpi : (prev >>= inc φ) with _ | o <;> rw [hpi] at h1
      · cases h1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h1
      have hop : opVal env o = some v1 := by
        rw [← subOk_opVal hsubOk o]
        cases ho : substOp sub o with
        | imm b val => rw [ho] at h1; exact h1
        | var x => rw [ho] at h1; exact hsubOk.1 x v1 h1
      have hv1Int : v1.isInt = true := by
        cases o with
        | imm b val => simp [opVal] at hop; subst hop; rfl
        | var x => simp [opVal] at hop; exact hsubOk.2.1 x v1 hop
      obtain ⟨ihr, ihi⟩ := ih vs1 h2
      refine ⟨?_, ?_⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, hop]
        have ihr' : List.mapM (fun phi => (prev.bind (inc phi)).bind (opVal env)) rest = some vs1 := ihr
        rw [ihr']; rfl
      · simp only [IntVals, List.all_cons, hv1Int, Bool.true_and]; exact ihi
  rcases hpm : List.mapM (m := Option) (fun phi => prev >>= inc phi >>= opVal env')
      (b.phis.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }) with _ | vs
  · rw [hpm] at ho'; cases ho'
  rw [hpm] at ho'
  simp only [Option.bind_eq_bind, Option.bind_some] at ho'
  obtain ⟨hm, hiv⟩ := hphiVals b.phis vs hpm
  rw [hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hdsts : (b.phis.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }).map
      (fun φ => (φ.dst, φ.ty)) = b.phis.map (fun φ => (φ.dst, φ.ty)) := by
    rw [List.map_map]; rfl
  rw [hdsts] at ho'
  split at ho'
  · next hlenB =>
    cases ho'
    have hlen : (b.phis.map (fun φ => (φ.dst, φ.ty))).length = vs.length := by simpa using hlenB
    simp only [hlenB, ↓reduceIte, Fe.M.exec_pure]
    exact ⟨_, rfl, subOk_bind hsubImm hsubOk hlen hiv fun d hd v o hvo => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hdisj φ hφ v o hvo⟩
  · cases ho'

private theorem inst_machine_mapOps (g : Operand → Operand) {i : Inst}
    (h : i.machine = true) : (i.mapOps g).machine = true := by
  cases i <;> simp_all [Inst.mapOps, Inst.machine]

/-- Body simulation for `xformBlock` under a call relation `Cl'` lifting to `Cl` with `expandAt`
    on calls to `callee`. -/
private theorem xform_execSpBody {E : SpEnv} {Cl' Cl : SpCallRel}
    {callee : String} {params : List (Nat × Ty)} {ca : List (Nat × Nat)}
    {sub : List (Nat × Operand)}
    (hcaNd : (ca.map (·.1)).Nodup)
    (hsubImm : ∀ v o, (v, o) ∈ sub → ∃ bits imm, o = .imm bits imm)
    (hcall : ∀ inh g vs' w' r', Cl' inh g vs' w' r' → ∀ w, WRel w' w → IntVals vs' →
      let vs := if g == callee then expandAt 0 ca params vs' else vs'
      ∃ r, Cl inh g vs w r ∧ SpResV Eq r' r ∧ ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
    {fn : String} {inh : List Nat} :
    ∀ {ss ss' : List Stmt},
      ss.mapM (xformStmt callee params ca sub) = some ss' →
      (∀ s ∈ ss, s.inst.machine = true) →
      (∀ s ∈ ss, ∀ d ∈ s.dsts, ∀ v o, (v, o) ∈ sub → d.1 ≠ v) →
      ∀ {sl : Bool} {env' env : Env} {w' w : World} {out' : Except (Exit World) (Env × World)},
        SubOk sub env' env → WRel w' w →
        ExecSpBody E Cl' fn inh sl env' ss' w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl env ss w out ∧ SpResV (SubOk sub) out' out
  | [], [], _, _, _, sl, env', env, w', w, out', hsubOk, hw, D => by
    obtain ⟨w₁', hv, rfl⟩ := ExecSpBody.nil_inv D
    obtain ⟨w₁, hvi, hw₁⟩ := WRel.havoc hw hv
    exact ⟨.ok (env, w₁), .havoc hvi .nil, Or.inr ⟨hsubOk, hw₁⟩⟩
  | [], _ :: _, hsm, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [List.mapM_nil] at hsm
  | s :: rest, [], hsm, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [List.mapM_cons] at hsm
    rcases h1 : xformStmt callee params ca sub s with _ | _
    · simp [h1] at hsm
    rcases h2 : List.mapM (m := Option) (xformStmt callee params ca sub) rest with _ | _
    · simp [h1, h2] at hsm
    simp [h1, h2] at hsm
  | s :: rest, s' :: rest', hsm, hmach, hdisj, sl, env', env, w', w, out', hsubOk, hw, D => by
    simp only [List.mapM_cons] at hsm
    rcases hxs : xformStmt callee params ca sub s with _ | s1
    · simp [hxs] at hsm
    rcases hxr : List.mapM (m := Option) (xformStmt callee params ca sub) rest with _ | r1
    · simp [hxs, hxr] at hsm
    simp only [hxs, hxr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      List.cons.injEq] at hsm
    obtain ⟨rfl, rfl⟩ := hsm
    have hsm1 := hmach s (List.mem_cons_self ..)
    have hsmRest : ∀ x ∈ rest, x.inst.machine = true := fun x hx =>
      hmach x (List.mem_cons_of_mem _ hx)
    have hdisj1 : ∀ d ∈ s.dsts, ∀ v o, (v, o) ∈ sub → d.1 ≠ v :=
      hdisj s (List.mem_cons_self ..)
    have hdisjRest : ∀ x ∈ rest, ∀ d ∈ x.dsts, ∀ v o, (v, o) ∈ sub → d.1 ≠ v := fun x hx =>
      hdisj x (List.mem_cons_of_mem _ hx)
    by_cases hcal : ∃ args, s.inst = .call callee args
    · obtain ⟨args, hi⟩ := hcal
      unfold xformStmt at hxs
      rw [hi] at hxs
      simp only [beq_self_eq_true, ↓reduceIte] at hxs
      split at hxs
      · next hcm =>
        cases hxs
        have hi' : ({ s with inst := .call callee (dropAt (ca.map (·.1)) (args.map (substOp sub))) } : Stmt).inst =
            .call callee (dropAt (ca.map (·.1)) (args.map (substOp sub))) := rfl
        have hsw' : (sl && !({ s with inst := .call callee (dropAt (ca.map (·.1)) (args.map (substOp sub))) } : Stmt).slotWrite) = sl := by
          rw [Stmt.slotWrite_call hi', Bool.not_false, Bool.and_true]
        obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_call D hi'
        obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
        have hcmP := hcm
        simp only [callArgsMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcmP
        have hmatch : ∀ k imm, ca.lookup (0 + k) = some imm →
            ∃ v bits a, params[k]? = some (v, .int bits) ∧ args[k]? = some a ∧
              substOp sub a = .imm bits imm := fun k imm hlu => by
          simp only [Nat.zero_add] at hlu
          have hmem := mem_of_lookup_some hlu
          have h1 := hcmP.2 (k, imm) hmem
          rcases hp : params[k]? with _ | ⟨v, ty⟩ <;> rw [hp] at h1
          · cases h1
          cases ty with
          | int bits =>
            rcases ha : args[k]? with _ | a <;> rw [ha] at h1
            · cases h1
            simp only [beq_iff_eq] at h1
            exact ⟨v, bits, a, rfl, rfl, h1⟩
          | _ => cases h1
        have hEnvInt' : EnvInt env' := fun k v hk => hsubOk.2.1 k v (hsubOk.1 k v hk)
        rcases hcase with ⟨vs', vals, ws, w2, w2', env₂', ha', hws, hdis, hg', hb', hs', hsl', D'⟩ |
          ⟨vs', ws, ex, ha', hws, hdis, hg', rfl⟩
        · rw [dropAt_eq_dropAtFrom] at ha'
          have hvs'Int : IntVals vs' :=
            returns_evalOperands hEnvInt'
              (dropAtFrom 0 (ca.map (·.1)) (args.map (substOp sub))) E.I w1 _ _ ha'
          obtain ⟨hxa, _⟩ := eval_args_expandAt hsubOk 0 params args vs' hcmP.1 hmatch ha'
          obtain ⟨r, hr, hres, hintr⟩ := hcall _ callee vs' w1 _ hg' w1i hw1 hvs'Int
          simp only [beq_self_eq_true, ↓reduceIte] at hr
          rcases hres with rfl | hres
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
          rcases r with ex | ⟨vals₂, w2i⟩
          · exact hres.elim
          obtain ⟨rfl, hw2⟩ := hres
          have hiv := hintr _ _ rfl
          obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
          obtain ⟨w3i, hs3, hsl3, hw3⟩ := WRel.slotHavoc id hw2 hs' hsl'
          have hsubOk2 := subOk_bind hsubImm hsubOk hl hiv hdisj1
          obtain ⟨out, hout, hresOut⟩ :=
            xform_execSpBody hcaNd hsubImm hcall hxr hsmRest hdisjRest hsubOk2 hw3 D'
          exact ⟨out, .havoc hvi (.call hi hxa hws hdis hr (bind_exec_of hl) hs3 hsl3 hout), hresOut⟩
        · rw [dropAt_eq_dropAtFrom] at ha'
          have hvs'Int : IntVals vs' :=
            returns_evalOperands hEnvInt'
              (dropAtFrom 0 (ca.map (·.1)) (args.map (substOp sub))) E.I w1 _ _ ha'
          obtain ⟨hxa, _⟩ := eval_args_expandAt hsubOk 0 params args vs' hcmP.1 hmatch ha'
          obtain ⟨r, hr, hres, -⟩ := hcall _ callee vs' w1 _ hg' w1i hw1 hvs'Int
          simp only [beq_self_eq_true, ↓reduceIte] at hr
          rcases hres with rfl | hres
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
          rcases r with ey | ⟨vals₂, w2i⟩
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), Or.inr hres⟩
          · exact hres.elim
      · cases hxs
    · have hs'Eq : s1 = s.mapOps (substOp sub) := by
        unfold xformStmt at hxs
        cases hi : s.inst with
        | call g args =>
          rw [hi] at hxs
          dsimp only at hxs
          have hne : (g == callee) = false := by
            apply beq_false_of_ne; intro heq; subst heq; exact hcal ⟨args, hi⟩
          rw [hne] at hxs; simp at hxs; exact hxs.symm
        | _ => rw [hi] at hxs; simp at hxs; exact hxs.symm
      subst hs'Eq
      have hmach' : (s.mapOps (substOp sub)).inst.machine = true :=
        inst_machine_mapOps (substOp sub) hsm1
      by_cases hcallAny : ∃ g args, s.inst = .call g args
      · obtain ⟨g, args, hi⟩ := hcallAny
        have hne : g ≠ callee := fun heq => hcal ⟨args, heq ▸ hi⟩
        have hneB : (g == callee) = false := beq_false_of_ne hne
        have hi' : (s.mapOps (substOp sub)).inst = .call g (args.map (substOp sub)) := by
          simp only [Stmt.mapOps, hi, Inst.mapOps]
        have hsw' : (sl && !(s.mapOps (substOp sub)).slotWrite) = sl := by
          rw [Stmt.slotWrite_call hi', Bool.not_false, Bool.and_true]
        have hcg : ∀ a ∈ args, opVal env (substOp sub a) = opVal env a := fun a _ =>
          subOk_opVal hsubOk a
        have hmap : (args.map (substOp sub)).mapM (evalOperand env) = args.mapM (evalOperand env) :=
          mapM_map_eq fun a ha => (ev_congr (hcg a ha)).1
        obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_call D hi'
        obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
        have hargs : ∀ {vs : List Val}, ((args.map (substOp sub)).mapM (evalOperand env')).exec E.I w1 =
            some (.ok (vs, w1)) → (args.mapM (evalOperand env)).exec E.I w1i = some (.ok (vs, w1i)) ∧
              IntVals vs := fun ha => by
          have h1 := (Approx.mapM' (Approx.evalOperand hsubOk.1) (args.map (substOp sub))) E.I w1 w1i hw1
          rw [ha, hmap] at h1
          rcases hx : (args.mapM (evalOperand env)).exec E.I w1i with _ | (_ | ⟨vs₂, w₂⟩) <;>
            rw [hx] at h1
          · exact h1.elim
          · exact h1.elim
          obtain ⟨rfl, -⟩ := h1
          obtain rfl := QuietM.world (QuietM.mapM (QuietM.evalOperand env) args) hx
          exact ⟨rfl, returns_evalOperands hsubOk.2.1 args E.I _ _ _ hx⟩
        rcases hcase with ⟨vs, vals, ws, w2, w2', env₂', ha, hws, hdis, hg', hb', hs', hsl', D'⟩ |
          ⟨vs, ws, ex, ha, hws, hdis, hg', rfl⟩
        · obtain ⟨hxa, hvsi⟩ := hargs ha
          obtain ⟨r, hr, hres, hintr⟩ := hcall _ g vs w1 _ hg' w1i hw1 hvsi
          rw [hneB] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          rcases hres with rfl | hres
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
          rcases r with ex | ⟨vals₂, w2i⟩
          · exact hres.elim
          obtain ⟨rfl, hw2⟩ := hres
          have hiv := hintr _ _ rfl
          obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
          obtain ⟨w3i, hs3, hsl3, hw3⟩ := WRel.slotHavoc id hw2 hs' hsl'
          have hsubOk2 := subOk_bind hsubImm hsubOk hl hiv hdisj1
          obtain ⟨out, hout, hresOut⟩ :=
            xform_execSpBody hcaNd hsubImm hcall hxr hsmRest hdisjRest hsubOk2 hw3 D'
          exact ⟨out, .havoc hvi (.call hi hxa hws hdis hr (bind_exec_of hl) hs3 hsl3 hout), hresOut⟩
        · obtain ⟨hxa, hvsi⟩ := hargs ha
          obtain ⟨r, hr, hres, -⟩ := hcall _ g vs w1 _ hg' w1i hw1 hvsi
          rw [hneB] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          rcases hres with rfl | hres
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), SpResV.panic _⟩
          rcases r with ey | ⟨vals₂, w2i⟩
          · exact ⟨_, .havoc hvi (.callExit hi hxa hws hdis hr), Or.inr hres⟩
          · exact hres.elim
      · have hnc : ∀ g args, s.inst ≠ .call g args := fun g args hi => hcallAny ⟨g, args, hi⟩
        have hnc' : ∀ g args, (s.mapOps (substOp sub)).inst ≠ .call g args := fun g args h => by
          obtain ⟨a0, h0, -⟩ := Inst.mapOps_call h; exact hnc _ _ h0
        obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hnc'
        obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
        have h1 := (Approx.runInst hsubOk.1 (c' := E.c) (c := E.c) rfl _ hmach') E.I w1 w1i hw1
        have hrm : runInst E.c env (s.mapOps (substOp sub)).inst = runInst E.c env s.inst :=
          runInst_mapOps E.c _ fun a _ => subOk_opVal hsubOk a
        rw [hrm] at h1
        rcases hcase with ⟨vals, w2, w2', env₂', hr', hk', hb', hs', hsl', D'⟩ | ⟨ex, hr', rfl⟩ |
          ⟨vals, w2, hr', hnk, rfl⟩
        · rw [hr'] at h1
          rcases hx : (runInst E.c env s.inst).exec E.I w1i with _ | (_ | ⟨vals₂, w2i⟩) <;>
            rw [hx] at h1
          · exact h1.elim
          · exact h1.elim
          obtain ⟨rfl, hw2⟩ := h1
          by_cases hki : Kept (KeptBy E fn inh s) w1i w2i
          swap
          · exact ⟨_, .havoc hvi (.clobber hnc hx hki), SpResV.panic _⟩
          have hiv := returns_runInst hsubOk.2.1 E.c s.inst hsm1 E.I _ _ _ hx
          obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
          obtain ⟨w3i, hs3, hsl3, hw3⟩ := WRel.slotHavoc (sl_mapOps (substOp_imm sub) sl s) hw2 hs' hsl'
          have hsubOk2 := subOk_bind hsubImm hsubOk hl hiv hdisj1
          obtain ⟨out, hout, hresOut⟩ :=
            xform_execSpBody hcaNd hsubImm hcall hxr hsmRest hdisjRest hsubOk2 hw3 D'
          exact ⟨out, .havoc hvi (.step hnc hx hki (bind_exec_of hl) hs3 hsl3
            (hout.sl_mono (sl_mapOps' (substOp_imm sub) sl s))), hresOut⟩
        · rw [hr'] at h1
          rcases hx : (runInst E.c env s.inst).exec E.I w1i with _ | (ey | ⟨vals₂, w2i⟩) <;>
            rw [hx] at h1
          · exact h1.elim
          · exact ⟨_, .havoc hvi (.exit hnc hx), Or.inr h1⟩
          · exact h1.elim
        · rw [hr'] at h1
          rcases hx : (runInst E.c env s.inst).exec E.I w1i with _ | (_ | ⟨vals₂, w2i⟩) <;>
            rw [hx] at h1
          · exact h1.elim
          · exact h1.elim
          exact ⟨_, .havoc hvi (.clobber hnc hx
            (Kept.wrel_not hw1 h1.2 fun hk => hnk (hk.mono fun _ hb =>
              KeptBy.mapOps (substOp_imm sub) hb))), SpResV.panic _⟩

private theorem approx_runTerm_sub {env' env : Env} (h : EnvSub env' env) (t : Term) :
    Approx (fun n' n => match n', n with
      | .goto e' d', .goto e d => e' = env' ∧ e = env ∧ d' = d
      | .done vs', .done vs => vs' = vs
      | _, _ => False) (runTerm env' t) (runTerm env t) := by
  cases t with
  | jump d => exact Approx.pure ⟨rfl, rfl, rfl⟩
  | br cond nz z =>
    unfold runTerm
    refine Approx.bind (Approx.evalInt h cond) fun a b hab => ?_
    subst hab; rcases a with ⟨_, v⟩
    exact Approx.pure ⟨rfl, rfl, rfl⟩
  | brTable s d cases =>
    unfold runTerm
    refine Approx.bind (Approx.evalInt h s) fun a b hab => ?_
    subst hab; rcases a with ⟨_, v⟩
    dsimp only
    refine Approx.bind (Approx.mapM' (fun cse => Approx.bind (Approx.evalInt h cse.1)
      fun x y hxy => by subst hxy; exact Approx.pure rfl) cases) fun l1 l2 hl => ?_
    subst hl
    cases l1.find? (·.1 == v) with
    | some p => exact Approx.pure ⟨rfl, rfl, rfl⟩
    | none =>
      cases d with
      | some d0 => exact Approx.pure ⟨rfl, rfl, rfl⟩
      | none => exact Approx.stuck _
  | ret vals =>
    unfold runTerm
    exact Approx.bind (Approx.mapM' (Approx.evalOperand h) vals) fun vs1 vs2 hvs =>
      by subst hvs; exact Approx.pure rfl
  | evmReturn a l => unfold runTerm; approx_auto
  | evmRevert a l => unfold runTerm; approx_auto
  | evmStop => unfold runTerm; approx_auto
  | evmInvalid => unfold runTerm; approx_auto
  | evmSelfDestruct a => unfold runTerm; approx_auto
  | unreachable => unfold runTerm; approx_auto

/-- Block simulation for `xformFunc`. -/
private theorem xform_execSpBlocks {E : SpEnv} {Cl' Cl : SpCallRel}
    {callee : String} {params : List (Nat × Ty)} {ca : List (Nat × Nat)}
    {sub : List (Nat × Operand)} {g g' : Func}
    (hcaNd : (ca.map (·.1)).Nodup)
    (hsubImm : ∀ v o, (v, o) ∈ sub → ∃ bits imm, o = .imm bits imm)
    (hgMach : g.machine = true)
    (hbm : g.blocks.mapM (xformBlock callee params ca sub) = some g'.blocks)
    (hnm : g'.name = g.name)
    (hdisjPhi : ∀ b ∈ g.blocks, ∀ φ ∈ b.phis, ∀ v o, (v, o) ∈ sub → φ.dst ≠ v)
    (hdisjDst : ∀ b ∈ g.blocks, ∀ s ∈ b.body, ∀ d ∈ s.dsts, ∀ v o, (v, o) ∈ sub → d.1 ≠ v)
    (hcall : ∀ inh fn vs' w' r', Cl' inh fn vs' w' r' → ∀ w, WRel w' w → IntVals vs' →
      let vs := if fn == callee then expandAt 0 ca params vs' else vs'
      ∃ r, Cl inh fn vs w r ∧ SpResV Eq r' r ∧ ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
    {inh : List Nat} {env' : Env} {prev : Option Nat} {id : Nat} {w' : World}
    {out' : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks E Cl' g' inh env' prev id w' out') :
    ∀ {env : Env} {w : World}, SubOk sub env' env → WRel w' w →
      ∃ out, ExecSpBlocks E Cl g inh env prev id w out ∧ SpResV Eq out' out :=
  match D with
  | .goto hb' he' hs₀' hbody' hs₂' hsf' ht' D' => fun hsubOk hw => by
    obtain ⟨b, hbMem, hb, hxb⟩ := mapM_option_find?_block hbm hb'
    obtain ⟨env₁, he, hsubOk₁⟩ := enter_xformBlock hsubImm (hdisjPhi b hbMem) hsubOk hxb he'
    have hxbCopy := hxb
    unfold xformBlock at hxbCopy
    rcases hsm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
    · simp [hsm] at hxbCopy
    simp only [hsm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxbCopy
    subst hxbCopy
    have hbmach : ∀ s ∈ b.body, s.inst.machine = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hgMach b hbMem)
    rw [hnm] at hs₀' hs₂' hbody'
    obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
    obtain ⟨outB, hbody, hresB⟩ :=
      xform_execSpBody hcaNd hsubImm hcall hsm hbmach (hdisjDst b hbMem) hsubOk₁ hw₀ hbody'
    rcases hresB with rfl | hresB
    · exact ⟨_, .bodyExit hb he hs₀ hbody, SpResV.panic _⟩
    rcases outB with ex | ⟨env₂, w₂⟩
    · exact hresB.elim
    obtain ⟨hsubOk₂, hw₂⟩ := hresB
    obtain ⟨w₃, hs₂, hsf, hw₃⟩ := WRel.slotHavoc (xformBlock_slotFree hxb) hw₂ hs₂' hsf'
    have htm := approx_runTerm_sub hsubOk₂.1 (b.term.mapOps (substOp sub)) E.I _ w₃ hw₃
    rw [runTerm_mapOps b.term (fun a _ => subOk_opVal hsubOk₂ a), ht'] at htm
    rcases htw : (runTerm env₂ b.term).exec E.I w₃ with _ | (_ | ⟨nxt, w₃i⟩) <;> rw [htw] at htm
    · exact htm.elim
    · exact htm.elim
    obtain ⟨hnxt, hw₃'⟩ := htm
    obtain ⟨hw3Eq, _⟩ := runTerm_okQ env₂ b.term E.I w₃ nxt w₃i htw
    subst w₃i
    cases nxt with
    | done _ => exact hnxt.elim
    | goto e2 d2 =>
      obtain ⟨_, rfl, rfl⟩ := hnxt
      obtain ⟨out, hout, hres⟩ :=
        xform_execSpBlocks hcaNd hsubImm hgMach hbm hnm hdisjPhi hdisjDst hcall D' hsubOk₂ hw₃'
      exact ⟨out, .goto hb he hs₀ hbody hs₂ hsf htw hout, hres⟩
  | .done hb' he' hs₀' hbody' hs₂' hsf' ht' => fun hsubOk hw => by
    obtain ⟨b, hbMem, hb, hxb⟩ := mapM_option_find?_block hbm hb'
    obtain ⟨env₁, he, hsubOk₁⟩ := enter_xformBlock hsubImm (hdisjPhi b hbMem) hsubOk hxb he'
    have hxbCopy := hxb
    unfold xformBlock at hxbCopy
    rcases hsm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
    · simp [hsm] at hxbCopy
    simp only [hsm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxbCopy
    subst hxbCopy
    have hbmach : ∀ s ∈ b.body, s.inst.machine = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hgMach b hbMem)
    rw [hnm] at hs₀' hs₂' hbody'
    obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
    obtain ⟨outB, hbody, hresB⟩ :=
      xform_execSpBody hcaNd hsubImm hcall hsm hbmach (hdisjDst b hbMem) hsubOk₁ hw₀ hbody'
    rcases hresB with rfl | hresB
    · exact ⟨_, .bodyExit hb he hs₀ hbody, SpResV.panic _⟩
    rcases outB with ex | ⟨env₂, w₂⟩
    · exact hresB.elim
    obtain ⟨hsubOk₂, hw₂⟩ := hresB
    obtain ⟨w₃, hs₂, hsf, hw₃⟩ := WRel.slotHavoc (xformBlock_slotFree hxb) hw₂ hs₂' hsf'
    have htm := approx_runTerm_sub hsubOk₂.1 (b.term.mapOps (substOp sub)) E.I _ w₃ hw₃
    rw [runTerm_mapOps b.term (fun a _ => subOk_opVal hsubOk₂ a), ht'] at htm
    rcases htw : (runTerm env₂ b.term).exec E.I w₃ with _ | (_ | ⟨nxt, w₃i⟩) <;> rw [htw] at htm
    · exact htm.elim
    · exact htm.elim
    obtain ⟨hnxt, hw₃'⟩ := htm
    obtain ⟨hw3Eq, _⟩ := runTerm_okQ env₂ b.term E.I w₃ nxt w₃i htw
    subst w₃i
    cases nxt with
    | goto _ _ => exact hnxt.elim
    | done vals =>
      subst hnxt
      exact ⟨.ok (_, w₃), .done hb he hs₀ hbody hs₂ hsf htw, Or.inr ⟨rfl, hw₃'⟩⟩
  | .termExit hb' he' hs₀' hbody' hs₂' hsf' ht' => fun hsubOk hw => by
    obtain ⟨b, hbMem, hb, hxb⟩ := mapM_option_find?_block hbm hb'
    obtain ⟨env₁, he, hsubOk₁⟩ := enter_xformBlock hsubImm (hdisjPhi b hbMem) hsubOk hxb he'
    have hxbCopy := hxb
    unfold xformBlock at hxbCopy
    rcases hsm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
    · simp [hsm] at hxbCopy
    simp only [hsm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxbCopy
    subst hxbCopy
    have hbmach : ∀ s ∈ b.body, s.inst.machine = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hgMach b hbMem)
    rw [hnm] at hs₀' hs₂' hbody'
    obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
    obtain ⟨outB, hbody, hresB⟩ :=
      xform_execSpBody hcaNd hsubImm hcall hsm hbmach (hdisjDst b hbMem) hsubOk₁ hw₀ hbody'
    rcases hresB with rfl | hresB
    · exact ⟨_, .bodyExit hb he hs₀ hbody, SpResV.panic _⟩
    rcases outB with ex | ⟨env₂, w₂⟩
    · exact hresB.elim
    obtain ⟨hsubOk₂, hw₂⟩ := hresB
    obtain ⟨w₃, hs₂, hsf, hw₃⟩ := WRel.slotHavoc (xformBlock_slotFree hxb) hw₂ hs₂' hsf'
    have htm := approx_runTerm_sub hsubOk₂.1 (b.term.mapOps (substOp sub)) E.I _ w₃ hw₃
    rw [runTerm_mapOps b.term (fun a _ => subOk_opVal hsubOk₂ a), ht'] at htm
    rcases htw : (runTerm env₂ b.term).exec E.I w₃ with _ | (ey | ⟨nxt, w₃i⟩) <;> rw [htw] at htm
    · exact htm.elim
    · exact ⟨.error ey, .termExit hb he hs₀ hbody hs₂ hsf htw, Or.inr htm⟩
    · exact htm.elim
  | .bodyExit hb' he' hs₀' hbody' => fun hsubOk hw => by
    obtain ⟨b, hbMem, hb, hxb⟩ := mapM_option_find?_block hbm hb'
    obtain ⟨env₁, he, hsubOk₁⟩ := enter_xformBlock hsubImm (hdisjPhi b hbMem) hsubOk hxb he'
    have hxbCopy := hxb
    unfold xformBlock at hxbCopy
    rcases hsm : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | body'
    · simp [hsm] at hxbCopy
    simp only [hsm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxbCopy
    subst hxbCopy
    have hbmach : ∀ s ∈ b.body, s.inst.machine = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hgMach b hbMem)
    rw [hnm] at hs₀' hbody'
    obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
    obtain ⟨outB, hbody, hresB⟩ :=
      xform_execSpBody hcaNd hsubImm hcall hsm hbmach (hdisjDst b hbMem) hsubOk₁ hw₀ hbody'
    rcases hresB with rfl | hresB
    · exact ⟨_, .bodyExit hb he hs₀ hbody, SpResV.panic _⟩
    rcases outB with ey | ⟨env₂, w₂⟩
    · exact ⟨.error ey, .bodyExit hb he hs₀ hbody, Or.inr hresB⟩
    · exact hresB.elim

private theorem xformBlock_head_id {callee : String} {params : List (Nat × Ty)}
    {ca : List (Nat × Nat)} {sub : List (Nat × Operand)} {bs bs' : List Block}
    (hbm : bs.mapM (xformBlock callee params ca sub) = some bs') {e' : Block}
    (he' : bs'.head? = some e') :
    ∃ e, bs.head? = some e ∧ e.id = e'.id := by
  cases bs with
  | nil => simp at hbm; subst hbm; simp at he'
  | cons b rest =>
    simp only [List.mapM_cons] at hbm
    rcases hxb : xformBlock callee params ca sub b with _ | b1
    · simp [hxb] at hbm
    rcases hxr : List.mapM (m := Option) (xformBlock callee params ca sub) rest with _ | r1
    · simp [hxb, hxr] at hbm
    simp only [hxb, hxr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hbm
    subst hbm
    simp only [List.head?_cons, Option.some.injEq] at he'
    subst he'
    unfold xformBlock at hxb
    rcases hbd : List.mapM (m := Option) (xformStmt callee params ca sub) b.body with _ | _
    · simp [hbd] at hxb
    simp only [hbd, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxb
    subst hxb
    exact ⟨b, rfl, rfl⟩

private theorem execSpBody_intRet {E : SpEnv} {fn : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E
      (fun _ _ args _ r => IntVals args → ∀ vs w₁, r = .ok (vs, w₁) → IntVals vs)
      fn inh sl env ss w out) :
    EnvInt env → (∀ s ∈ ss, s.inst.machine = true) →
    ∀ env' w', out = .ok (env', w') → EnvInt env' :=
  match D with
  | .nil => fun hi _ _ _ h => by cases h; exact hi
  | .havoc _ D' => fun hi hm _ _ h => execSpBody_intRet D' hi hm _ _ h
  | .step _ hr _ hb _ _ D' => fun hi hm _ _ h => by
    have hiv := returns_runInst hi E.c _ (hm _ (List.mem_cons_self ..)) E.I _ _ _ hr
    obtain ⟨_, heq, -⟩ := bind_ok_spec hb
    exact execSpBody_intRet D' (envInt_bind hi hiv heq)
      (fun s hs => hm s (List.mem_cons_of_mem _ hs)) _ _ h
  | .exit _ _ => fun _ _ _ _ h => by cases h
  | .clobber _ _ _ => fun _ _ _ _ h => by cases h
  | .call _ ha _ _ hg hb _ _ D' => fun hi hm _ _ h => by
    have hvsi := returns_evalOperands hi _ E.I _ _ _ ha
    have hiv := hg hvsi _ _ rfl
    obtain ⟨_, heq, -⟩ := bind_ok_spec hb
    exact execSpBody_intRet D' (envInt_bind hi hiv heq)
      (fun s hs => hm s (List.mem_cons_of_mem _ hs)) _ _ h
  | .callExit _ _ _ _ _ => fun _ _ _ _ h => by cases h

private theorem execSpBlocks_intRet {E : SpEnv} {f : Func} (hfm : f.machine = true)
    {inh : List Nat} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (D : ExecSpBlocks E
      (fun _ _ args _ r => IntVals args → ∀ vs w₁, r = .ok (vs, w₁) → IntVals vs)
      f inh env prev id w out) :
    EnvInt env → ∀ vs w₁, out = .ok (vs, w₁) → IntVals vs :=
  match D with
  | .goto hb' he' _ hbody _ _ _ D' => fun hi vs w₁ h => by
    have hbm := List.all_eq_true.mp (List.all_eq_true.mp hfm _ (List.mem_of_find?_eq_some hb'))
    have hi₁ := returns_enter_int hi _ _ E.I _ _ _ he'
    have hi₂ := execSpBody_intRet hbody hi₁ hbm _ _ rfl
    exact execSpBlocks_intRet hfm D' hi₂ vs w₁ h
  | .done hb' he' _ hbody _ _ ht => fun hi vs w₁ h => by
    cases h
    have hbm := List.all_eq_true.mp (List.all_eq_true.mp hfm _ (List.mem_of_find?_eq_some hb'))
    have hi₁ := returns_enter_int hi _ _ E.I _ _ _ he'
    have hi₂ := execSpBody_intRet hbody hi₁ hbm _ _ rfl
    exact returns_runTerm hi₂ _ E.I _ _ _ ht
  | .termExit _ _ _ _ _ _ _ => fun _ _ _ h => by cases h
  | .bodyExit _ _ _ _ => fun _ _ _ h => by cases h

/-- `ExecSp` of a machine module returns integers on integer arguments. -/
private theorem execSp_intRet {E : SpEnv} (hMm : E.m.machine = true) :
    ∀ {inh name args w r}, ExecSp E inh name args w r → IntVals args →
      ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals := by
  intro inh name args w r hD
  refine ExecSp.induction
    (P := fun _ _ args _ r => IntVals args → ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
    (fun _ name args w r hrun hargs vals w₁ hr => by
      obtain ⟨f, _, env, hf, _, hb, hbl⟩ := hrun
      have hfm := Module.machine_func hMm hf
      have hint := returns_bind_int EnvInt.empty hargs E.I w env w hb
      exact execSpBlocks_intRet hfm hbl hint vals w₁ hr) hD

/-- Machine-stage `const_call_args` soundness on `ExecSp` for all functions in `roots`. -/
theorem constCallArgs_execLiftAt {roots syms : List String} {M : Module} {fs : List FuncStep}
    (hM : M.wf syms = true) (hc : ConstCallArgs.checkStep roots syms M fs = true) :
    ExecLiftAt roots syms (stepOut M fs) M := by
  unfold ConstCallArgs.checkStep at hc
  split at hc
  · next hemp =>
    have hnil : fs = [] := List.isEmpty_iff.mp hemp
    subst hnil
    have : stepOut M [] = M := by unfold stepOut Module.update; simp
    rw [this]; exact ExecLiftAt.refl roots syms M
  · rcases hcs : findCalleeStep fs with _ | cs <;> rw [hcs] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    split at hc; · cases hc
    next hnotroot hoca hinc hnd hfsOk =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnotroot hoca hinc hnd hfsOk
    rcases hfc : M.func? cs.func with _ | fCallee <;> rw [hfc] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    next hndp =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at hndp
    rcases hsub : buildSub fCallee.params cs.facts.constArgs with _ | sub <;> rw [hsub] at hc
    · cases hc
    dsimp only at hc
    split at hc; · cases hc
    next hdefs =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hdefs
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨_, hAll⟩ := hc
    have hnm : ∀ s ∈ fs, s.out.func.name = s.func := fun s hs => by
      have h1 := List.all_eq_true.mp hfsOk s hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.1.1
    have hcaNd : (cs.facts.constArgs.map (·.1)).Nodup := strictlyInc_nodup hinc
    have hsubImm : ∀ v o, (v, o) ∈ sub → ∃ bits imm, o = .imm bits imm := fun v o hm => by
      obtain ⟨_, bits, imm, _, _, _, ho⟩ := (buildSub_spec hsub).2 v o hm
      exact ⟨bits, imm, ho⟩
    have hMm : M.machine = true := Module.wf_machine hM
    have hFuncXform : ∀ name f', (stepOut M fs).func? name = some f' →
        ∃ f, M.func? name = some f ∧
          xformFunc cs.func fCallee.params cs.facts.constArgs sub f = some f' := by
      intro name f' hf'
      unfold stepOut at hf'
      rw [Module.update_func?] at hf'
      rcases hf : M.func? name with _ | f <;> rw [hf] at hf'
      · cases hf'
      simp only [Option.map_some, Option.some.injEq] at hf'
      rw [find?_map_funcStep hnm] at hf'
      have hfMem := List.mem_of_find?_eq_some hf
      have hfAll := hAll f hfMem
      rcases hxg : xformFunc cs.func fCallee.params cs.facts.constArgs sub f with _ | g' <;>
        rw [hxg] at hfAll
      · cases hfAll
      rcases hfind : fs.find? (·.func == f.name) with _ | s <;> rw [hfind] at hfAll hf'
      · simp only [Option.map_none, Option.getD_none] at hf'
        simp only [decide_eq_true_eq] at hfAll
        subst hf'; rw [hfAll] at hxg; exact ⟨f, rfl, hxg⟩
      · simp only [Option.map_some, Option.getD_some] at hf'
        simp only [decide_eq_true_eq] at hfAll
        subst hf'; rw [← hfAll] at hxg; exact ⟨f, rfl, hxg⟩
    have hdefsNot : ∀ v o, (v, o) ∈ sub → v ∉ bodyDefIds fCallee := fun v o hm => by
      have h1 := hdefs (v, o) hm
      simpa [List.contains_iff_mem] using h1
    have hdisjPhiCallee : ∀ b ∈ fCallee.blocks, ∀ φ ∈ b.phis, ∀ v o, (v, o) ∈ sub → φ.dst ≠ v := by
      intro b hb φ hφ v o hm heq
      apply hdefsNot v o hm
      unfold bodyDefIds
      exact List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, heq⟩)⟩
    have hdisjDstCallee : ∀ b ∈ fCallee.blocks, ∀ s ∈ b.body, ∀ d ∈ s.dsts,
        ∀ v o, (v, o) ∈ sub → d.1 ≠ v := by
      intro b hb s hs d hd v o hm heq
      apply hdefsNot v o hm
      unfold bodyDefIds
      exact List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨d, hd, heq⟩⟩)⟩
    have hfcName : fCallee.name = cs.func := by simpa using List.find?_some hfc
    intro E _ inh name hname args' w' r' hargs' hD
    have hInd := ExecSp.induction (E := { E with m := stepOut M fs })
      (P := fun inh fn args' w' r' => ∀ w, WRel w' w → IntVals args' →
        let args := if fn == cs.func then expandAt 0 cs.facts.constArgs fCallee.params args' else args'
        ∃ r, ExecSp { E with m := M } inh fn args w r ∧ SpResV Eq r' r ∧
          ∀ vals w₁, r = .ok (vals, w₁) → IntVals vals)
      (fun inh fn args' w' r' hrun w hw hargs' => by
        obtain ⟨f', e', env', hf', he', hb', hbl'⟩ := hrun
        obtain ⟨f, hf, hxf⟩ := hFuncXform fn f' hf'
        have hfName : f.name = fn := by simpa using List.find?_some hf
        have hbm := xformFunc_blocks_mapM hxf
        obtain ⟨e, he, hid⟩ := xformBlock_head_id hbm he'
        have hf'Name : f'.name = f.name := by
          unfold xformFunc at hxf; dsimp only at hxf
          rcases hbl0 : List.mapM (m := Option)
              (xformBlock cs.func fCallee.params cs.facts.constArgs (if f.name == cs.func then sub else []))
              f.blocks with _ | _
          · rw [hbl0] at hxf; cases hxf
          rw [hbl0] at hxf
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxf
          subst hxf; rfl
        have hfm := Module.machine_func hMm hf
        by_cases hfn : fn = cs.func
        · subst hfn
          have hfEq : f = fCallee := Option.some.inj (hf.symm.trans hfc)
          subst f
          have hfnB : (fCallee.name == cs.func) = true := beq_iff_eq.mpr hfcName
          simp only [hfnB, ↓reduceIte] at hbm
          have hparams' : f'.params = dropAt (cs.facts.constArgs.map (·.1)) fCallee.params := by
            unfold xformFunc at hxf; dsimp only at hxf
            simp only [hfnB, ↓reduceIte] at hxf
            rcases hbl0 : List.mapM (m := Option)
                (xformBlock cs.func fCallee.params cs.facts.constArgs sub) fCallee.blocks with _ | _
            · rw [hbl0] at hxf; cases hxf
            rw [hbl0] at hxf
            simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxf
            subst hxf; rfl
          obtain ⟨hlen', rfl, -⟩ := bind_ok_spec hb'
          rw [hparams', dropAt_eq_dropAtFrom] at hlen'
          have hty : ∀ k imm, cs.facts.constArgs.lookup (0 + k) = some imm →
              ∃ v bits, fCallee.params[k]? = some (v, .int bits) ∧ imm < 2 ^ bits := fun k imm hlu => by
            simp only [Nat.zero_add] at hlu
            obtain ⟨v, bits, hp, hlt, _⟩ := (buildSub_spec hsub).1 k imm (mem_of_lookup_some hlu)
            exact ⟨v, bits, hp, hlt⟩
          have hexLen := expandAt_length cs.facts.constArgs 0 fCallee.params args' hlen'.symm
            (fun k imm hlu => let ⟨v, bits, hp, _⟩ := hty k imm hlu; ⟨v, bits, hp⟩)
          have hexInt := expandAt_intVals cs.facts.constArgs 0 fCallee.params args' hargs'
          have hbind : (bind {} fCallee.params (expandAt 0 cs.facts.constArgs fCallee.params args')).exec E.I w =
              some (.ok ((fCallee.params.zip (expandAt 0 cs.facts.constArgs fCallee.params args')).foldl bindStep {}, w)) :=
            bind_exec_of hexLen.symm
          obtain ⟨hEnvSub, hEnvVals⟩ := expandAt_bind_rel cs.facts.constArgs 0 fCallee.params args'
            {} {} (EnvSub.refl _) (fun _ _ => by simp) hndp hlen'.symm hty
          have hSubOk : SubOk sub
              (((dropAtFrom 0 (cs.facts.constArgs.map (·.1)) fCallee.params).zip args').foldl bindStep {})
              ((fCallee.params.zip (expandAt 0 cs.facts.constArgs fCallee.params args')).foldl bindStep {}) := by
            refine ⟨hEnvSub, envInt_bind EnvInt.empty hexInt rfl, fun v o hlu => ?_⟩
            obtain ⟨i, bits, imm, hcaMem, hp, _, rfl⟩ := (buildSub_spec hsub).2 v o (mem_of_lookup_some hlu)
            have hluCa := lookup_of_mem_nodup hcaNd hcaMem
            rw [hEnvVals i v bits imm (by simpa using hluCa) hp]
            rfl
          have hcallIH : ∀ inh' g vs' w₁' r₁',
              (∀ w₁, WRel w₁' w₁ → IntVals vs' →
                let vs := if g == cs.func then expandAt 0 cs.facts.constArgs fCallee.params vs' else vs'
                ∃ r, ExecSp { E with m := M } inh' g vs w₁ r ∧ SpResV Eq r₁' r ∧
                  ∀ vals w₂, r = .ok (vals, w₂) → IntVals vals) →
              ∀ w₁, WRel w₁' w₁ → IntVals vs' →
                let vs := if g == cs.func then expandAt 0 cs.facts.constArgs fCallee.params vs' else vs'
                ∃ r, ExecSp { E with m := M } inh' g vs w₁ r ∧ SpResV Eq r₁' r ∧
                  ∀ vals w₂, r = .ok (vals, w₂) → IntVals vals :=
            fun _ _ _ _ _ hP w₁ hw₁ hv => hP w₁ hw₁ hv
          have hbl'E := ExecSpBlocks.withM hbl'
          rw [← hid, hparams', dropAt_eq_dropAtFrom] at hbl'E
          obtain ⟨out, hout, hres⟩ :=
            xform_execSpBlocks hcaNd hsubImm hfm hbm hf'Name hdisjPhiCallee hdisjDstCallee hcallIH
              hbl'E hSubOk hw
          have hexRun : ExecSp { E with m := M } inh cs.func
              (expandAt 0 cs.facts.constArgs fCallee.params args') w out :=
            ExecSp.run ⟨fCallee, e, _, hf, he, hbind, ExecSpBlocks.ofM (M := M) hout⟩
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨out, hexRun, hres, execSp_intRet hMm hexRun hexInt⟩
        · have hfnB : (f.name == cs.func) = false := beq_false_of_ne (hfName.symm ▸ hfn)
          have hfnB' : (fn == cs.func) = false := beq_false_of_ne hfn
          simp only [hfnB, Bool.false_eq_true, ↓reduceIte] at hbm
          have hparams' : f'.params = f.params := by
            unfold xformFunc at hxf; dsimp only at hxf
            simp only [hfnB, Bool.false_eq_true, ↓reduceIte] at hxf
            rcases hbl0 : List.mapM (m := Option)
                (xformBlock cs.func fCallee.params cs.facts.constArgs []) f.blocks with _ | _
            · rw [hbl0] at hxf; cases hxf
            rw [hbl0] at hxf
            simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hxf
            subst hxf; rfl
          have hbind : (bind {} f.params args').exec E.I w = some (.ok (env', w)) := by
            rw [← hparams']; exact (bind_world hb').2 w
          have hSubOk : SubOk [] env' env' :=
            ⟨EnvSub.refl _, returns_bind_int EnvInt.empty hargs' E.I w env' w hbind,
             fun _ _ h => by simp at h⟩
          have hcallIH : ∀ inh' g vs' w₁' r₁',
              (∀ w₁, WRel w₁' w₁ → IntVals vs' →
                let vs := if g == cs.func then expandAt 0 cs.facts.constArgs fCallee.params vs' else vs'
                ∃ r, ExecSp { E with m := M } inh' g vs w₁ r ∧ SpResV Eq r₁' r ∧
                  ∀ vals w₂, r = .ok (vals, w₂) → IntVals vals) →
              ∀ w₁, WRel w₁' w₁ → IntVals vs' →
                let vs := if g == cs.func then expandAt 0 cs.facts.constArgs fCallee.params vs' else vs'
                ∃ r, ExecSp { E with m := M } inh' g vs w₁ r ∧ SpResV Eq r₁' r ∧
                  ∀ vals w₂, r = .ok (vals, w₂) → IntVals vals :=
            fun _ _ _ _ _ hP w₁ hw₁ hv => hP w₁ hw₁ hv
          have hbl'E := ExecSpBlocks.withM hbl'
          rw [← hid] at hbl'E
          obtain ⟨out, hout, hres⟩ :=
            xform_execSpBlocks (sub := []) hcaNd (fun _ _ h => nomatch h) hfm hbm hf'Name
              (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ _ h => nomatch h) hcallIH
              hbl'E hSubOk hw
          have hexRun : ExecSp { E with m := M } inh fn args' w out :=
            ExecSp.run ⟨f, e, env', hf, he, hbind, ExecSpBlocks.ofM (M := M) hout⟩
          simp only [hfnB', Bool.false_eq_true, ↓reduceIte]
          exact ⟨out, hexRun, hres, execSp_intRet hMm hexRun hargs'⟩)
      hD w' (WRel.refl w') hargs'
    have hne : name ≠ cs.func := fun heq => by
      rw [heq] at hname
      have hct : roots.contains cs.func = true := List.contains_iff_mem.mpr hname
      rw [hct] at hnotroot; exact hnotroot rfl
    have hneB : (name == cs.func) = false := beq_false_of_ne hne
    simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hInd
    obtain ⟨r, hr, hres, -⟩ := hInd
    exact ⟨r, hr, hres⟩

/-- Machine-stage `const_call_args` soundness on `runFunc` for all functions in `roots`. -/
theorem constCallArgs_modRefinesAt {roots syms : List String} {M : Module} {fs : List FuncStep}
    (hM : M.wf syms = true) (hc : ConstCallArgs.checkStep roots syms M fs = true) :
    ModRefinesAt roots syms (stepOut M fs) M :=
  (constCallArgs_execLiftAt hM hc).toModRefinesAt
    (Module.wf_machine (stepOut_wf_constCallArgs hM hc)) (Module.wf_machine hM)

/-! ## Root-preserving pass and record soundness -/

/-- One pass validated by `validatePassRoots` preserves well-formedness and `ExecLiftAt`. -/
theorem validatePassRoots_execLiftAt {roots syms : List String} {p : Pass}
    (hk : ∀ st ∈ p.steps, st.kind = .constCallArgs ∨ StepSp st.kind)
    {MI MI' : Module × IdTab} (hM : MI.1.wf syms = true)
    (h : validatePassRoots roots p syms MI = some MI') :
    MI'.1.wf syms = true ∧ ExecLiftAt roots syms MI'.1 MI.1 := by
  unfold validatePassRoots at h
  split at h
  · suffices H : ∀ (steps : List Step) (N N' : Module × IdTab),
        N.1.wf syms = true →
        steps.foldlM (fun mi st =>
          if ConstCallArgs.checkStep roots syms mi.1 st.funcs then
            some (stepOut mi.1 st.funcs, stepIds mi.2 st.funcs)
          else none) N = some N' →
        N'.1.wf syms = true ∧ ExecLiftAt roots syms N'.1 N.1 by
      exact H p.steps MI MI' hM h
    intro steps
    induction steps with
    | nil =>
      intro N N' hN h; simp at h; subst h; exact ⟨hN, ExecLiftAt.refl _ _ _⟩
    | cons st rest ih =>
      intro N N' hN h
      simp only [List.foldlM_cons] at h
      cases hc : ConstCallArgs.checkStep roots syms N.1 st.funcs <;> simp [hc] at h
      have hwf1 := stepOut_wf_constCallArgs hN hc
      have hlift1 := constCallArgs_execLiftAt hN hc
      obtain ⟨hwf', hlift'⟩ := ih _ N' hwf1 h
      exact ⟨hwf', hlift'.trans hlift1⟩
  · have hsp : ∀ st ∈ p.steps, StepSp st.kind := by
      intro st hst
      rcases hk st hst with hcca | hsp
      · exact StepSp.of_func fun _ _ _ _ _ _ _ _ _ _ hc _ => by rw [hcca] at hc; simp [checkFunc] at hc
      · exact hsp
    obtain ⟨hwf, hl⟩ := validatePass_execLift hsp hM h
    exact ⟨hwf, ExecLift.toAt roots hl⟩

/-- A record validated by `validateWithRoots` preserves well-formedness and `ExecLiftAt`. -/
theorem validateWithRoots_execLiftAt {roots : List String} {allowed : List StepKind}
    {syms : List String} {r : MachineSteps} {final : Module}
    (hk : ∀ k ∈ allowed, k = .constCallArgs ∨ StepSp k)
    (h : validateWithRoots roots allowed syms r final = true) :
    (r.module final.structs).wf syms = true ∧ final.wf syms = true ∧
      ExecLiftAt roots syms final (r.module final.structs) := by
  simp only [validateWithRoots, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hkinds, hlm⟩, _⟩, hfold⟩ := h
  have hks : ∀ p ∈ r.passes, ∀ st ∈ p.steps, st.kind = .constCallArgs ∨ StepSp st.kind :=
    fun p hp st hst => hk _ (hkinds _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨st, hst, rfl⟩⟩))
  suffices H : ∀ (ps : List Pass),
      (∀ p ∈ ps, ∀ st ∈ p.steps, st.kind = .constCallArgs ∨ StepSp st.kind) → ∀ N N',
      N.1.wf syms = true → ps.foldlM (fun MI p => validatePassRoots roots p syms MI) N = some N' →
      N'.1.wf syms = true ∧ ExecLiftAt roots syms N'.1 N.1 by
    split at hfold
    · next MI hM =>
      obtain ⟨hm, hl⟩ := H r.passes hks _ MI hlm hM
      have hfm := sameFuncs_wf hfold hm
      refine ⟨hlm, hfm, ExecLiftAt.trans ?_ hl⟩
      intro E _ inh name _ args w r' _ hr'
      exact ⟨r', ExecSp.congr_m (E := E) (fun n => sameFuncs_func? hfold n) hr',
        SpResV.refl (fun _ => rfl) r'⟩
    · cases hfold
  intro ps
  induction ps with
  | nil =>
    intro _ N N' hN h; simp at h; subst h; exact ⟨hN, ExecLiftAt.refl _ _ _⟩
  | cons p rest ih =>
    intro hks N N' hN h
    simp only [List.foldlM_cons] at h
    rcases hp : validatePassRoots roots p syms N with _ | N₁
    · rw [hp] at h; cases h
    rw [hp] at h
    obtain ⟨hm₁, hr₁⟩ := validatePassRoots_execLiftAt
      (fun st hst => hks p (List.mem_cons_self ..) st hst) hN hp
    obtain ⟨hm', hr'⟩ := ih (fun q hq => hks q (List.mem_cons_of_mem _ hq)) N₁ N' hm₁ h
    exact ⟨hm', hr'.trans hr₁⟩

/-- A record validated by `validateWithRoots` refines the lowered module at every function in
    `roots` (`ModRefinesAt`). -/
theorem validateWithRoots_sound {roots : List String} {allowed : List StepKind}
    {syms : List String} {r : MachineSteps} {final : Module}
    (hk : ∀ k ∈ allowed, k = .constCallArgs ∨ StepSp k)
    (h : validateWithRoots roots allowed syms r final = true) :
    (r.module final.structs).wf syms = true ∧ final.wf syms = true ∧
      ModRefinesAt roots syms final (r.module final.structs) := by
  obtain ⟨hlm, hfm, hl⟩ := validateWithRoots_execLiftAt hk h
  exact ⟨hlm, hfm, hl.toModRefinesAt (Module.wf_machine hfm) (Module.wf_machine hlm)⟩

end Fe.Sonatina.Steps
