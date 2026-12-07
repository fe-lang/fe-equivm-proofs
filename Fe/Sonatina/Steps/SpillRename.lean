import Fe.Sonatina.Steps.SpillSteps
import Fe.Sonatina.Spill

/-!
# The reserved panic code renamed out of a plain oracle

`ExecSp` ends a run that changes a protected spill word in the panic `spillClobbered` (`2 ^ 256`,
a code no Fe panic has), and a simulation against `ExecSp` (`SimSp`) may answer an output block
with an input run that ends in that panic (`SimStepSp`'s first disjunct, and `CallLift`'s, through
the calls).  That escape is sound where it is meant to be used: for the spill route the panic is
the instrumented run's guard firing, and link S-3 matches it by H's `ub`.

`stepSound_of_stepSp` reads a `SimSp` as a simulation of plain runs under an arbitrary oracle `o`
(`StepSound`), and such an oracle may itself end a call in that very code.  There the escape is
unsound: a simulation may answer an output that returns with an input that ends in the panic, and
no `FuncRef` allows that (`escape_breaks_funcRef`: an oracle, two functions, a simulation that
uses the escape, and no `FuncRef`).

So the plain runs are moved, for the simulation only, to the oracle `renameOracle o`, which ends
in `panic (c + 1)` where `o` ends in `panic c` with `c ≥ spillClobbered`, and as `o` otherwise
(`renameCode`, `renameExit`).  Under it no call ends in the reserved code, no statement of the
machine IR panics at all (`noPanic_runInst`), and with no reserve no statement clobbers, so the
escape cannot be taken.  The renaming is injective (`renameExit_inj`) and keeps `ExitRel` both
ways (`exitRel_rename`); `runFuncO_rename` and `runFuncO_unrename` move runs to the renamed oracle
and back.  This file is not a trick to be removed: without it `StepSound` does not follow from
`StepSp`.
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM Lean.Order

/-! ## The renaming -/

/-- The renamed panic code: `spillClobbered` and every code above it moved up by one, the others
    kept. -/
def renameCode (c : Nat) : Nat := if spillClobbered ≤ c then c + 1 else c

theorem renameCode_inj {a b : Nat} (h : renameCode a = renameCode b) : a = b := by
  unfold renameCode at h; split at h <;> split at h <;> omega

theorem renameCode_ne (c : Nat) : renameCode c ≠ spillClobbered := by
  unfold renameCode; split <;> omega

/-- An exit with its panic code renamed; every other exit as it is. -/
def renameExit : Exit World → Exit World
  | .panic c => .panic (renameCode c)
  | e => e

theorem renameExit_inj {e₁ e₂ : Exit World} (h : renameExit e₁ = renameExit e₂) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [renameExit, reduceCtorEq, Exit.panic.injEq] at h ⊢ <;>
    first | exact h | exact renameCode_inj h

theorem renameExit_ne (e : Exit World) : renameExit e ≠ .panic spillClobbered := by
  cases e <;> simp only [renameExit, ne_eq, reduceCtorEq, Exit.panic.injEq, not_false_eq_true]
  exact renameCode_ne _

/-- An exit that is no panic is its own renaming. -/
theorem renameExit_of_ne {e : Exit World} (h : ∀ c, e ≠ .panic c) : renameExit e = e := by
  cases e <;> simp_all [renameExit]

/-- The renaming keeps `ExitRel`, both ways. -/
theorem exitRel_rename {e' e : Exit World} : ExitRel (renameExit e') (renameExit e) ↔ ExitRel e' e := by
  cases e' <;> cases e <;> simp only [renameExit, ExitRel, reduceCtorEq, Exit.panic.injEq,
    Exit.revert.injEq]
  exact ⟨renameCode_inj, fun h => h ▸ rfl⟩

/-- A result with its exit renamed. -/
def renameRes {α : Type} : Except (Exit World) α → Except (Exit World) α
  | .error e => .error (renameExit e)
  | .ok a => .ok a

theorem renameRes_inj {α : Type} {r₁ r₂ : Except (Exit World) α} (h : renameRes r₁ = renameRes r₂) :
    r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp only [renameRes, reduceCtorEq, Except.error.injEq,
    Except.ok.injEq] at h ⊢
  · exact renameExit_inj h
  · exact h

/-- `o` with its calls' panic codes renamed. -/
def renameOracle (o : Oracle) : Oracle := fun g vs I w => ((o g vs).exec I w).map renameRes

theorem renameOracle_exec (o : Oracle) (g : String) (vs : List Val) (I : ExecutionEnv) (w : World) :
    (renameOracle o g vs).exec I w = ((o g vs).exec I w).map renameRes := rfl

theorem renameOracle_ne (o : Oracle) (g : String) (vs : List Val) (I : ExecutionEnv) (w : World) :
    (renameOracle o g vs).exec I w ≠ some (.error (.panic spillClobbered)) := by
  rw [renameOracle_exec]
  rcases (o g vs).exec I w with _ | (e | p)
  · simp
  · simp only [Option.map_some, renameRes, ne_eq, Option.some.injEq, Except.error.injEq]
    exact renameExit_ne e
  · simp [renameRes]

theorem Oracle.Mono.rename {o : Oracle} (h : o.Mono) : (renameOracle o).Mono := by
  intro g vs hv I w' w hw
  have h1 := h g vs hv I w' w hw
  rw [renameOracle_exec, renameOracle_exec]
  revert h1
  rcases (o g vs).exec I w' with _ | (e' | ⟨a', w₁'⟩) <;>
    rcases (o g vs).exec I w with _ | (e | ⟨a, w₁⟩) <;>
    simp only [ResRel, Option.map_some, Option.map_none, renameRes, imp_self]
  exact exitRel_rename.mpr

theorem Oracle.IntRet.rename {o : Oracle} (h : o.IntRet) : (renameOracle o).IntRet := by
  intro g vs hv I w a w' hx
  rw [renameOracle_exec] at hx
  rcases hr : (o g vs).exec I w with _ | (e | ⟨b, w₁⟩) <;> rw [hr] at hx <;>
    simp only [Option.map_some, Option.map_none, renameRes, reduceCtorEq, Option.some.injEq,
      Except.ok.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact h g vs hv I w a w' hr

/-! ## Runs under the renamed oracle -/

/-- A run with the exec of `x'` the renaming of `x`'s. -/
def RenEq {α : Type} (x' x : FeM α) : Prop := ∀ I w, x'.exec I w = (x.exec I w).map renameRes

theorem RenEq.of_noPanic {α : Type} {x : FeM α} (h : NoPanic x) : RenEq x x := by
  intro I w
  rcases hx : x.exec I w with _ | (e | p)
  · rfl
  · simp only [Option.map_some, renameRes]
    rw [renameExit_of_ne fun c he => h I w c (by rw [hx, he])]
  · rfl

theorem RenEq.bind {α β : Type} {x' x : FeM α} {k' k : α → FeM β} (hx : RenEq x' x)
    (hk : ∀ a, RenEq (k' a) (k a)) : RenEq (x' >>= k') (x >>= k) := by
  intro I w
  rw [Fe.M.exec_bind, Fe.M.exec_bind, hx I w]
  rcases x.exec I w with _ | (e | ⟨a, w₁⟩)
  · rfl
  · rfl
  · exact hk a I w₁

theorem noPanic_runTerm (env : Env) (t : Term) : NoPanic (runTerm env t) := by
  cases t <;> unfold runTerm <;> simp only [stuck] <;> no_panic
  all_goals first
    | exact noPanic_evalInt _ _
    | exact noPanic_evalWord _ _
    | exact noPanic_evalOperand _ _
    | exact noPanic_returnData _ _
    | exact noPanic_revertData _ _
    | exact noPanic_stopCall
    | exact noPanic_trap
    | exact noPanic_selfdestruct _

theorem renEq_runStmtO (o : Oracle) (c : Ctx) (env : Env) (s : Stmt) :
    RenEq (runStmtO (renameOracle o) c env s) (runStmtO o c env s) := by
  unfold runStmtO
  split
  · exact RenEq.bind (RenEq.of_noPanic (NoPanic.mapM (noPanic_evalOperand env) _)) fun vs I w =>
      renameOracle_exec o _ vs I w
  · exact RenEq.of_noPanic (noPanic_runInst c env _)

theorem renEq_runBodyO (o : Oracle) (c : Ctx) :
    ∀ (env : Env) (ss : List Stmt), RenEq (runBodyO (renameOracle o) c env ss) (runBodyO o c env ss)
  | env, [] => RenEq.of_noPanic (NoPanic.pure env)
  | env, s :: ss => RenEq.bind (renEq_runStmtO o c env s) fun vals =>
      RenEq.bind (RenEq.of_noPanic (noPanic_bind env s.dsts vals)) fun env' =>
        renEq_runBodyO o c env' ss

theorem renEq_stepBlock (o : Oracle) (c : Ctx) (f : Func) (env : Env) (prev : Option Nat) (id : Nat) :
    RenEq (stepBlock (renameOracle o) c f env prev id) (stepBlock o c f env prev id) := by
  unfold stepBlock
  split
  · exact RenEq.bind (RenEq.of_noPanic (noPanic_enter env prev _)) fun e =>
      RenEq.bind (renEq_runBodyO o c e _) fun e' => RenEq.of_noPanic (noPanic_runTerm e' _)
  · exact RenEq.of_noPanic (by simp only [stuck]; exact NoPanic.diverge)

/-- A block run under `o` that ends ends, renamed, under the renamed oracle. -/
theorem runBlocksO_rename (o : Oracle) (c : Ctx) (f : Func) :
    ∀ env prev id I w r, (runBlocksO o c f env prev id).exec I w = some r →
      (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r) := by
  refine runBlocksO.fixpoint_induct o c f
    (fun G => ∀ env prev id I w r, (G env prev id).exec I w = some r →
      (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r)) ?_ ?_
  · exact Fe.M.admissible_arrow (fun env (G : Option Nat → Nat → FeM (List Val)) =>
        ∀ prev id I w r, (G prev id).exec I w = some r →
          (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r))
      fun env => Fe.M.admissible_arrow (fun prev (G : Nat → FeM (List Val)) =>
        ∀ id I w r, (G id).exec I w = some r →
          (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r))
      fun prev => Fe.M.admissible_arrow (fun id (x : FeM (List Val)) =>
        ∀ I w r, x.exec I w = some r →
          (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r))
      fun id => Fe.M.admissible_outcome
        (fun I w res => ∀ r, res = some r →
          (runBlocksO (renameOracle o) c f env prev id).exec I w = some (renameRes r))
        fun _ _ _ h => by cases h
  · intro G hG env prev id I w r h
    rw [runBlocksO, Fe.M.exec_bind, renEq_stepBlock o c f env prev id I w]
    rw [Fe.M.exec_bind] at h
    rcases hs : (stepBlock o c f env prev id).exec I w with _ | (e | ⟨n, w₁⟩) <;> rw [hs] at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_some, renameRes]
      cases n with
      | goto env' d => exact hG env' (some id) d I w₁ r h
      | done vals =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at h ⊢
        subst h; rfl

/-- A block run under the renamed oracle that ends ends under `o`, its result the one renamed. -/
theorem runBlocksO_unrename (o : Oracle) (c : Ctx) (f : Func) :
    ∀ env prev id I w r, (runBlocksO (renameOracle o) c f env prev id).exec I w = some r →
      ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r := by
  refine runBlocksO.fixpoint_induct (renameOracle o) c f
    (fun G => ∀ env prev id I w r, (G env prev id).exec I w = some r →
      ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r) ?_ ?_
  · exact Fe.M.admissible_arrow (fun env (G : Option Nat → Nat → FeM (List Val)) =>
        ∀ prev id I w r, (G prev id).exec I w = some r →
          ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r)
      fun env => Fe.M.admissible_arrow (fun prev (G : Nat → FeM (List Val)) =>
        ∀ id I w r, (G id).exec I w = some r →
          ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r)
      fun prev => Fe.M.admissible_arrow (fun id (x : FeM (List Val)) =>
        ∀ I w r, x.exec I w = some r →
          ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r)
      fun id => Fe.M.admissible_outcome
        (fun I w res => ∀ r, res = some r →
          ∃ r₀, (runBlocksO o c f env prev id).exec I w = some r₀ ∧ renameRes r₀ = r)
        fun _ _ _ h => by cases h
  · intro G hG env prev id I w r h
    rw [runBlocksO, Fe.M.exec_bind]
    rw [Fe.M.exec_bind, renEq_stepBlock o c f env prev id I w] at h
    rcases hs : (stepBlock o c f env prev id).exec I w with _ | (e | ⟨n, w₁⟩) <;> rw [hs] at h
    · cases h
    · simp only [Option.map_some, renameRes, Option.some.injEq] at h
      exact ⟨_, rfl, h⟩
    · simp only [Option.map_some, renameRes] at h
      cases n with
      | goto env' d => exact hG env' (some id) d I w₁ r h
      | done vals =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at h ⊢
        exact ⟨_, rfl, h⟩

/-- A function run under `o` that ends ends, renamed, under the renamed oracle. -/
theorem runFuncO_rename (o : Oracle) (c : Ctx) (f : Option Func) (args : List Val) (I : ExecutionEnv)
    (w : World) (r : Except (Exit World) (List Val × World))
    (h : (runFuncO o c f args).exec I w = some r) :
    (runFuncO (renameOracle o) c f args).exec I w = some (renameRes r) := by
  unfold runFuncO at h ⊢
  rcases f with _ | f
  · simp [stuck] at h
  rcases he : f.blocks.head? with _ | e
  · simp [he, stuck] at h
  simp only [he, Fe.M.exec_bind] at h ⊢
  rcases hb : (bind {} f.params args).exec I w with _ | (x | ⟨env, w₁⟩) <;> rw [hb] at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h
    simp only [renameRes]
    rw [renameExit_of_ne fun c hc => noPanic_bind {} f.params args I w c (by rw [hb, hc])]
  · exact runBlocksO_rename o c f env none e.id I w₁ r h

/-- A function run under the renamed oracle that ends ends under `o`, its result the one
    renamed. -/
theorem runFuncO_unrename (o : Oracle) (c : Ctx) (f : Option Func) (args : List Val)
    (I : ExecutionEnv) (w : World) (r : Except (Exit World) (List Val × World))
    (h : (runFuncO (renameOracle o) c f args).exec I w = some r) :
    ∃ r₀, (runFuncO o c f args).exec I w = some r₀ ∧ renameRes r₀ = r := by
  unfold runFuncO at h ⊢
  rcases f with _ | f
  · simp [stuck] at h
  rcases he : f.blocks.head? with _ | e
  · simp [he, stuck] at h
  simp only [he, Fe.M.exec_bind] at h ⊢
  rcases hb : (bind {} f.params args).exec I w with _ | (x | ⟨env, w₁⟩) <;> rw [hb] at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨_, rfl, ?_⟩
    simp only [renameRes]
    rw [renameExit_of_ne fun c hc => noPanic_bind {} f.params args I w c (by rw [hb, hc])]
  · exact runBlocksO_unrename o c f env none e.id I w₁ r h

/-! ## Why: the escape against an arbitrary oracle -/

/-- The calls of a plain run under oracle `o`, as a call relation: the oracle's graph. -/
def oCl (o : Oracle) (I : ExecutionEnv) : SpCallRel := fun _ g vs w r => (o g vs).exec I w = some r

/-- The environment of a plain run: no reserve, no footprints, no fixed slots. -/
def plainEnv (m : Module) (c : Ctx) (I : ExecutionEnv) : SpEnv :=
  ⟨m, c, I, fun _ => [], fun _ => [], fun _ => []⟩

/-- The oracle of the counterexample: `h` ends in the reserved code, every other call returns `0`. -/
def escO : Oracle := fun g _ => if g = "h" then Fe.M.panic spillClobbered else pure [.int 256 0]

/-- One block that calls `g` and returns its result. -/
def escF (g : String) : Func :=
  ⟨"f", [], [.int 256], [⟨0, [], [⟨[(1, .int 256)], .call g []⟩], .ret [.var 1]⟩]⟩

/-- The block of `escF g`. -/
theorem escF_block (g : String) {id : Nat} {b : Block} (hb : (escF g).block? id = some b) :
    id = 0 ∧ b = ⟨0, [], [⟨[(1, .int 256)], .call g []⟩], .ret [.var 1]⟩ := by
  simp only [escF, Func.block?, List.find?_cons, List.find?_nil] at hb
  split at hb
  · next h0 =>
    simp only [beq_iff_eq] at h0
    exact ⟨h0.symm, (Option.some.inj hb).symm⟩
  · cases hb

theorem escF_enter (g : String) (env : Env) (prev : Option Nat) (I : ExecutionEnv) (w : World) :
    (Fe.Sonatina.enter env prev ⟨0, [], [⟨[(1, .int 256)], .call g []⟩], .ret [.var 1]⟩).exec I w =
      some (.ok (env, w)) := by
  simp [Fe.Sonatina.enter, Fe.Sonatina.bind, Fe.M.exec_pure]

/-- The run of `escF g` under `escO` from the world `w`. -/
theorem escF_run (g : String) (c : Ctx) (I : ExecutionEnv) (w : World) :
    (runFuncO escO c (some (escF g)) []).exec I w =
      if g = "h" then some (.error (.panic spillClobbered))
      else some (.ok ([.int 256 0], w)) := by
  have hb : (runBlocksO escO c (escF g) {} none 0).exec I w =
      if g = "h" then some (.error (.panic spillClobbered))
      else some (.ok ([.int 256 0], w)) := by
    rw [runBlocksO]
    by_cases hg : g = "h"
    · subst hg
      simp [stepBlock, escF, Func.block?, runBodyO, runStmtO, escO, Fe.Sonatina.enter,
        Fe.Sonatina.bind]
    · simp [stepBlock, escF, Func.block?, runBodyO, runStmtO, escO, hg, Fe.Sonatina.enter,
        Fe.Sonatina.bind, Fe.M.exec_pure, runTerm, evalOperand, Val.as, Ty.bits]
  simp only [runFuncO]
  simp only [escF, List.head?_cons, Fe.Sonatina.bind, List.length_nil, beq_self_eq_true,
    ite_true, List.zip_nil_left, List.foldl_nil]
  exact hb

/-- With `o` itself, the escape breaks a plain simulation: the output (calling `g`) returns where
    the input (calling `h`) ends in the reserved panic, a `SimSp` (with the oracle's graph as both
    call relations) holds by the escape alone, and no `FuncRef` holds. -/
theorem escape_breaks_funcRef (m : Module) (c : Ctx) :
    (∀ I, SimSp (plainEnv m c I) (oCl escO I) (oCl escO I) (escF "g") (escF "h") (fun s' s => s' = s)) ∧
      ¬ FuncRef escO c (some (escF "g")) (some (escF "h")) := by
  refine ⟨fun I => ?_, fun hF => ?_⟩
  · rintro ⟨env, prev, id⟩ s rfl inh w' w hw r' ⟨b, env₁, hb, -, -, -, -⟩
    obtain ⟨rfl, -⟩ := escF_block "g" hb
    left
    refine .bodyExit (b := ⟨0, [], [⟨[(1, .int 256)], .call "h" []⟩], .ret [.var 1]⟩)
      (by simp [escF, Func.block?]) (escF_enter "h" env prev I w) (Havoc.refl _ _ _)
      (.callExit (vs := []) (ws := []) rfl ?_ (fun x hx => by cases hx) (fun x hx => by cases hx) ?_)
    · simp [Fe.M.exec_pure]
    · show (escO "h" []).exec I w = some (.error (.panic spillClobbered))
      simp [escO, Fe.M.exec_panic]
  · let w : World := { accounts := default, logs := default }
    have h1 := hF [] (by simp [IntVals]) (default : ExecutionEnv) w w (WRel.refl w)
    rw [escF_run, escF_run] at h1
    simp [ResRel] at h1

end Fe.Sonatina.Steps
