import Fe.Sonatina.Cfg.Sem
import Fe.Sonatina.Steps.Oracle

/-!
# The machine IR as an instance, and adequacy (`s3/slice2/SHARED.md` §1.6)

`mSyn` reads the machine IR's syntax; `MLang c I` is its semantics at the context `c` and the
execution environment `I`: a statement that is not a call runs `runInst`, a terminator `runTerm`,
each as the relation "its run from this world ends so" (a run that does not end, `stuck`
included, relates to nothing).  No outcome excuses (`Excuse := False`).  `orel o I` is the oracle
`o` as a call relation.

Adequacy: a run of `runBodyO`/`runBlocksO`/`runFuncO` that ends is a derivation of the oracle-form
relation with the same outcome (`runBodyO_gen`, `runBlocksO_gen`, `runFuncO_gen`), and a derivation
is such a run (`gen_runBodyO`, `gen_runBlocksO`, `gen_runFuncO`).  The direction from the
functional runner is fixpoint induction over `runBlocksO`, with the predicate "a run that ends is
a derivation", admissible because a diverging run satisfies it (`Fe.M.admissible_outcome`).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.Steps Lean.Order

/-- The machine IR's control-flow syntax. -/
def mSyn : Syn Func Block Stmt Term where
  name := Func.name
  params := Func.params
  blocks := Func.blocks
  bid := Block.id
  phis := Block.phis
  body := Block.body
  term := Block.term
  dsts := Stmt.dsts
  call? := fun s => match s.inst with
    | .call g as => some (g, as)
    | _ => none
  succs := Term.succs
  jumpTo := fun t k => match t with
    | .jump d => k d
    | _ => false
  termRel := termRel

theorem mSyn_block? (f : Func) (id : Nat) : mSyn.block? f id = f.block? id := rfl

/-- The machine IR's binding, as an option: `bind` (`Interp.lean`) is it, lifted. -/
def mBind (env : Env) (dsts : List (Nat × Ty)) (vals : List Val) : Option Env :=
  if dsts.length == vals.length then some ((dsts.zip vals).foldl bindStep env) else none

theorem bind_eq_lift (env : Env) (dsts : List (Nat × Ty)) (vals : List Val) :
    Fe.Sonatina.bind env dsts vals = lift (mBind env dsts vals) := by
  unfold Fe.Sonatina.bind mBind
  split
  · rw [foldl_bindStep (fun e x => by rcases x with ⟨⟨_, _⟩, _⟩; rfl)]; rfl
  · rfl

/-- A statement's run, as the relation's result. -/
def mSRes : Except (Exit World) (List Val × World) → SRes Val World (Exit World)
  | .ok (vs, w) => .ok vs w
  | .error e => .halt e

/-- A terminator's run, as the relation's result. -/
def mTRes : Except (Exit World) (Steps.Next × World) → TRes Val World (Exit World)
  | .ok (.goto _ d, w) => .goto d w
  | .ok (.done vs, w) => .ret vs w
  | .error e => .halt e

/-- A function's run, as the relation's result. -/
def mFOut : Except (Exit World) (List Val × World) → FOut Val World (Exit World)
  | .ok (vs, w) => .ret vs w
  | .error e => .halt e

/-- A run of statements, as the relation's result. -/
def mBOut : Except (Exit World) (Env × World) → BOut Val World (Exit World)
  | .ok (env, w) => .cont env w
  | .error e => .halt e

/-- The machine IR's semantics at context `c` and execution environment `I`. -/
abbrev MLang (c : Ctx) (I : ExecutionEnv) : Lang mSyn where
  V := Val
  St := World
  H := Exit World
  evalOp := opVal
  bindV := mBind
  stmt := fun env w s r => ∃ x, (runInst c env s.inst).exec I w = some x ∧ mSRes x = r
  term := fun env w t r => ∃ x, (runTerm env t).exec I w = some x ∧ mTRes x = r
  Excuse := fun _ => False

/-- An oracle as a call relation. -/
def orel (o : Oracle) (c : Ctx) (I : ExecutionEnv) : CallRel (MLang c I) :=
  fun g vs w r => ∃ x, (o g vs).exec I w = some x ∧ mFOut x = r

theorem MLang_enter (c : Ctx) (I : ExecutionEnv) (env : Env) (prev : Option Nat) (b : Block) :
    (MLang c I).enter env prev b = enterOpt env prev b := rfl

/-- A terminator that goes on keeps its environment. -/
def GotoEnv (env : Env) : Steps.Next → Prop
  | .goto env' _ => env' = env
  | .done _ => True

theorem returns_runTerm_env (env : Env) (t : Term) : Returns (GotoEnv env) (runTerm env t) := by
  cases t with
  | jump d => exact Returns.pure rfl
  | br c nz z =>
    unfold runTerm
    exact Returns.bind_any fun x => by rcases x with ⟨_, v⟩; exact Returns.pure rfl
  | brTable s d cases =>
    unfold runTerm
    refine Returns.bind_any fun x => ?_
    rcases x with ⟨_, v⟩
    refine Returns.bind_any fun vals => ?_
    split
    · exact Returns.pure rfl
    · exact Returns.stuck _
  | ret vs =>
    unfold runTerm
    exact Returns.bind_any fun _ => Returns.pure trivial
  | evmReturn a l => unfold runTerm; returns_auto
  | evmRevert a l => unfold runTerm; returns_auto
  | evmStop => unfold runTerm; returns_auto
  | evmInvalid => unfold runTerm; returns_auto
  | evmSelfDestruct a => unfold runTerm; returns_auto
  | unreachable => unfold runTerm; returns_auto

theorem runTerm_goto_env {env env' : Env} {t : Term} {I : ExecutionEnv} {w w' : World} {d : Nat}
    (h : (runTerm env t).exec I w = some (.ok (.goto env' d, w'))) : env' = env :=
  returns_runTerm_env env t I w _ w' h

/-- How a block's run ends, as the relation's next state, from block `id`. -/
def mNext (c : Ctx) (I : ExecutionEnv) (id : Nat) :
    Except (Exit World) (Steps.Next × World) → Next (MLang c I)
  | .ok (.goto env d, w) => .next (env, some id, d, w)
  | .ok (.done vs, w) => .done (.ret vs w)
  | .error e => .done (.halt e)

variable {o : Oracle} {c : Ctx} {I : ExecutionEnv}

/-- A statement as `runBodyO` runs it: a call by the oracle, anything else by `runInst`. -/
theorem runStmtO_call {env : Env} {s : Stmt} {g : String} {as : List Operand}
    (hs : s.inst = .call g as) :
    runStmtO o c env s = (lift (as.mapM (opVal env)) >>= o g) := by
  unfold runStmtO
  rw [hs]
  dsimp only
  rw [mapM_eq_lift (evalOperand_eq env)]

theorem runStmtO_inst {env : Env} {s : Stmt} (hs : mSyn.call? s = none) :
    runStmtO o c env s = runInst c env s.inst := by
  unfold runStmtO
  split
  · next g as heq => simp [mSyn, heq] at hs
  · rfl

/-! ## From the runner to the relation -/

theorem runBodyO_gen :
    ∀ (body : List Stmt) (env : Env) (w : World) (x : Except (Exit World) (Env × World)),
      (runBodyO o c env body).exec I w = some x →
      ExecBodyO (MLang c I) (orel o c I) env body w (mBOut x)
  | [], env, w, x, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq] at h
    subst h; exact .nil
  | s :: rest, env, w, x, h => by
    simp only [runBodyO, Fe.M.exec_bind] at h
    cases hc : mSyn.call? s with
    | none =>
      rw [runStmtO_inst hc] at h
      rcases hi : (runInst c env s.inst).exec I w with _ | (e | ⟨vs, w₁⟩) <;> rw [hi] at h
      · cases h
      · cases h
        exact .halt ⟨_, hi, rfl⟩
      · dsimp only at h
        rw [bind_eq_lift] at h
        cases hb : mBind env s.dsts vs with
        | none => rw [hb] at h; simp [lift, stuck] at h
        | some env' =>
          rw [hb] at h
          simp only [lift, Fe.M.exec_pure] at h
          exact .step ⟨_, hi, rfl⟩ hb (runBodyO_gen rest env' w₁ x h)
    | some p =>
      obtain ⟨g, as⟩ := p
      have hs : s.inst = .call g as := by
        simp only [mSyn] at hc
        split at hc
        · next g' as' heq => cases hc; exact heq
        · cases hc
      rw [runStmtO_call hs, lift_bind] at h
      cases ha : as.mapM (opVal env) with
      | none => rw [ha] at h; simp [stuck] at h
      | some vs =>
        rw [ha] at h
        dsimp only at h
        rcases ho : (o g vs).exec I w with _ | (e | ⟨rs, w₁⟩) <;> rw [ho] at h
        · cases h
        · cases h
          exact .callHalt hc ha ⟨_, ho, rfl⟩
        · dsimp only at h
          rw [bind_eq_lift] at h
          cases hb : mBind env s.dsts rs with
          | none => rw [hb] at h; simp [lift, stuck] at h
          | some env' =>
            rw [hb] at h
            simp only [lift, Fe.M.exec_pure] at h
            exact .call hc ha ⟨_, ho, rfl⟩ hb (runBodyO_gen rest env' w₁ x h)

/-- One block as `stepBlock` runs it is one block of the relation. -/
theorem stepBlock_gen {f : Func} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {x : Except (Exit World) (Steps.Next × World)}
    (h : (stepBlock o c f env prev id).exec I w = some x) :
    OneBlock (MLang c I) (orel o c I) f (env, prev, id, w) (mNext c I id x) := by
  unfold stepBlock at h
  cases hb : f.block? id with
  | none => rw [hb] at h; simp [stuck] at h
  | some b =>
    rw [hb] at h
    dsimp only at h
    rw [enter_eq, lift_bind] at h
    cases he : enterOpt env prev b with
    | none => rw [he] at h; simp [stuck] at h
    | some env₁ =>
      rw [he] at h
      dsimp only at h
      rw [Fe.M.exec_bind] at h
      rcases hbody : (runBodyO o c env₁ b.body).exec I w with _ | (e | ⟨env₂, w₂⟩) <;>
        rw [hbody] at h
      · cases h
      · cases h
        exact .bodyHalt hb he (runBodyO_gen _ _ _ _ hbody)
      · dsimp only at h
        have hB := runBodyO_gen _ _ _ _ hbody
        rcases x with e | ⟨n, w₃⟩
        · exact .halt hb he hB ⟨_, h, rfl⟩
        · cases n with
          | goto env' d =>
            have := runTerm_goto_env h
            subst this
            exact .goto hb he hB ⟨_, h, rfl⟩
          | done vs => exact .ret hb he hB ⟨_, h, rfl⟩

theorem runBlocksO_gen (f : Func) :
    ∀ (env : Env) (prev : Option Nat) (id : Nat) (w : World) (x : Except (Exit World) (List Val × World)),
      (runBlocksO o c f env prev id).exec I w = some x →
      ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x) := by
  refine runBlocksO.fixpoint_induct o c f
    (fun G => ∀ env prev id w x, (G env prev id).exec I w = some x →
      ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x)) ?_ ?_
  · let D (env : Env) (prev : Option Nat) (id : Nat) (y : FeM (List Val)) : Prop :=
      ∀ w x, y.exec I w = some x →
        ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x)
    exact Fe.M.admissible_arrow (fun env (G : Option Nat → Nat → FeM (List Val)) =>
        ∀ prev id, D env prev id (G prev id)) fun env =>
      Fe.M.admissible_arrow (fun prev (G : Nat → FeM (List Val)) => ∀ id, D env prev id (G id))
        fun prev => Fe.M.admissible_arrow (fun id (y : FeM (List Val)) => D env prev id y) fun id => by
        have := Fe.M.admissible_outcome (ρ := ExecutionEnv) (α := List Val)
          (fun I' w r => I' = I → ∀ x, r = some x →
            ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x))
          (fun _ _ _ _ h => by cases h)
        have e : (fun y : FeM (List Val) => ∀ w x, y.exec I w = some x →
              ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x)) =
            fun y => ∀ I' w, (fun I' w r => I' = I → ∀ x, r = some x →
              ExecBlocksO (MLang c I) (orel o c I) f (env, prev, id, w) (mFOut x)) I' w
              (y.exec I' w) := by
          funext y
          apply propext
          exact ⟨fun hy I' w hI x hx => hI ▸ hy w x (hI ▸ hx), fun hy w x hx => hy I w rfl x hx⟩
        rw [e]; exact this
  · intro G hG env prev id w x h
    simp only [Fe.M.exec_bind] at h
    rcases hs : (stepBlock o c f env prev id).exec I w with _ | (e | ⟨n, w₁⟩) <;> rw [hs] at h
    · cases h
    · cases h
      exact .done (stepBlock_gen hs)
    · cases n with
      | goto env' d =>
        exact .next (stepBlock_gen hs) (hG env' (some id) d w₁ x h)
      | done vs =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at h
        subst h
        exact .done (stepBlock_gen hs)

theorem runFuncO_gen {f : Func} {args : List Val} {w : World}
    {x : Except (Exit World) (List Val × World)}
    (h : (runFuncO o c (some f) args).exec I w = some x) :
    ExecFuncO (MLang c I) (orel o c I) f args w (mFOut x) := by
  unfold runFuncO at h
  dsimp only at h
  cases he : f.blocks.head? with
  | none => rw [he] at h; simp [stuck] at h
  | some e =>
    rw [he] at h
    dsimp only at h
    rw [bind_eq_lift, lift_bind] at h
    cases hb : mBind {} f.params args with
    | none => rw [hb] at h; simp [stuck] at h
    | some env =>
      rw [hb] at h
      exact ⟨e, env, he, hb, runBlocksO_gen f env none e.id w x h⟩

/-! ## From the relation to the runner -/

theorem mSRes_ok {x : Except (Exit World) (List Val × World)} {vs : List Val} {w : World}
    (h : mSRes x = .ok vs w) : x = .ok (vs, w) := by
  rcases x with e | ⟨vs', w'⟩ <;> simp only [mSRes, reduceCtorEq, SRes.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem mSRes_halt {x : Except (Exit World) (List Val × World)} {e : Exit World}
    (h : mSRes x = .halt e) : x = .error e := by
  rcases x with e' | ⟨vs', w'⟩ <;> simp only [mSRes, reduceCtorEq, SRes.halt.injEq] at h
  rw [h]

theorem mFOut_ret {x : Except (Exit World) (List Val × World)} {vs : List Val} {w : World}
    (h : mFOut x = .ret vs w) : x = .ok (vs, w) := by
  rcases x with e | ⟨vs', w'⟩ <;> simp only [mFOut, reduceCtorEq, FOut.ret.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem mFOut_halt {x : Except (Exit World) (List Val × World)} {e : Exit World}
    (h : mFOut x = .halt e) : x = .error e := by
  rcases x with e' | ⟨vs', w'⟩ <;> simp only [mFOut, reduceCtorEq, FOut.halt.injEq] at h
  rw [h]

/-- A statement the relation runs is no call: `runInst` of a call is `stuck`. -/
theorem stmt_noCall {env : Env} {w : World} {s : Stmt} {r : SRes Val World (Exit World)}
    (h : (MLang c I).stmt env w s r) : mSyn.call? s = none := by
  obtain ⟨x, hx, -⟩ := h
  cases hc : mSyn.call? s with
  | none => rfl
  | some p =>
    simp only [mSyn] at hc
    split at hc
    · next g as heq => rw [heq] at hx; simp [runInst, stuck] at hx
    · cases hc

theorem call_inst {s : Stmt} {g : String} {as : List Operand} (h : mSyn.call? s = some (g, as)) :
    s.inst = .call g as := by
  simp only [mSyn] at h
  split at h
  · next g' as' heq => cases h; exact heq
  · cases h

theorem gen_runBodyO {env : (MLang c I).Env} {body : List Stmt} {w : (MLang c I).St}
    {bo : (MLang c I).BO} (h : ExecBodyO (MLang c I) (orel o c I) env body w bo) :
    ∃ x, (runBodyO o c env body).exec I w = some x ∧ mBOut x = bo := by
  induction h with
  | nil => exact ⟨_, rfl, rfl⟩
  | step hs hb _ ih =>
    obtain ⟨x, hx, hm⟩ := hs
    obtain ⟨y, hy, hym⟩ := ih
    refine ⟨y, ?_, hym⟩
    simp only [runBodyO, Fe.M.exec_bind]
    rw [runStmtO_inst (stmt_noCall ⟨x, hx, hm⟩), hx, mSRes_ok hm]
    dsimp only
    have hb' : mBind _ (Stmt.dsts _) _ = some _ := hb
    rw [bind_eq_lift, hb']
    simpa only [lift, Fe.M.exec_bind, Fe.M.exec_pure] using hy
  | halt hs =>
    obtain ⟨x, hx, hm⟩ := hs
    refine ⟨.error _, ?_, rfl⟩
    simp only [runBodyO, Fe.M.exec_bind]
    rw [runStmtO_inst (stmt_noCall ⟨x, hx, hm⟩), hx, mSRes_halt hm]
  | call hs ha hc hb _ ih =>
    obtain ⟨x, hx, hm⟩ := hc
    obtain ⟨y, hy, hym⟩ := ih
    refine ⟨y, ?_, hym⟩
    simp only [runBodyO, Fe.M.exec_bind]
    rw [runStmtO_call (call_inst hs), lift_bind, ha]
    dsimp only
    rw [hx, mFOut_ret hm]
    dsimp only
    have hb' : mBind _ (Stmt.dsts _) _ = some _ := hb
    rw [bind_eq_lift, hb']
    simpa only [lift, Fe.M.exec_bind, Fe.M.exec_pure] using hy
  | callHalt hs ha hc =>
    obtain ⟨x, hx, hm⟩ := hc
    refine ⟨.error _, ?_, rfl⟩
    simp only [runBodyO, Fe.M.exec_bind]
    rw [runStmtO_call (call_inst hs), lift_bind, ha]
    dsimp only
    rw [hx, mFOut_halt hm]

theorem gen_stepBlock {f : Func} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {n : Next (MLang c I)} (h : OneBlock (MLang c I) (orel o c I) f (env, prev, id, w) n) :
    ∃ x, (stepBlock o c f env prev id).exec I w = some x ∧ mNext c I id x = n := by
  have key : ∀ {b : Block} {env₁ env₂ : Env} {w₂ : World}, f.block? id = some b →
      enterOpt env prev b = some env₁ →
      ExecBodyO (MLang c I) (orel o c I) env₁ b.body w (.cont env₂ w₂) →
      (stepBlock o c f env prev id).exec I w = (runTerm env₂ b.term).exec I w₂ := by
    intro b env₁ env₂ w₂ hb he hbody
    obtain ⟨y, hy, hym⟩ := gen_runBodyO hbody
    rcases y with e | ⟨e₂, w₂'⟩ <;> simp only [mBOut, reduceCtorEq, BOut.cont.injEq] at hym
    obtain ⟨rfl, rfl⟩ := hym
    unfold stepBlock
    rw [hb]
    dsimp only
    rw [enter_eq, lift_bind, he]
    dsimp only
    rw [Fe.M.exec_bind, hy]
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨y, hy, hym⟩ := ht
    have hs := (key hb he hbody).trans hy
    rcases y with e | ⟨n, w₃⟩
    · simp [mTRes] at hym
    · cases n with
      | goto env' d =>
        cases runTerm_goto_env hy
        simp only [mTRes, TRes.goto.injEq] at hym
        obtain ⟨rfl, rfl⟩ := hym
        exact ⟨_, hs, rfl⟩
      | done vs => simp [mTRes] at hym
  | ret hb he hbody ht =>
    obtain ⟨y, hy, hym⟩ := ht
    have hs := (key hb he hbody).trans hy
    rcases y with e | ⟨n, w₃⟩
    · simp [mTRes] at hym
    · cases n with
      | goto env' d => simp [mTRes] at hym
      | done vs' =>
        simp only [mTRes, TRes.ret.injEq] at hym
        obtain ⟨rfl, rfl⟩ := hym
        exact ⟨_, hs, rfl⟩
  | halt hb he hbody ht =>
    obtain ⟨y, hy, hym⟩ := ht
    have hs := (key hb he hbody).trans hy
    rcases y with e | ⟨n, w₃⟩
    · simp only [mTRes, TRes.halt.injEq] at hym
      subst hym
      exact ⟨_, hs, rfl⟩
    · cases n <;> simp [mTRes] at hym
  | bodyHalt hb he hbody =>
    obtain ⟨y, hy, hym⟩ := gen_runBodyO hbody
    rcases y with e | ⟨e₂, w₂⟩ <;> simp only [mBOut, reduceCtorEq, BOut.halt.injEq] at hym
    subst hym
    refine ⟨.error e, ?_, rfl⟩
    have hb' : f.block? id = some _ := hb
    have he' : enterOpt env prev _ = some _ := he
    unfold stepBlock
    rw [hb']
    dsimp only
    rw [enter_eq, lift_bind, he']
    dsimp only
    have hy' : (runBodyO o c _ (Block.body _)).exec I w = some _ := hy
    rw [Fe.M.exec_bind, hy']

theorem gen_runBlocksO {f : Func} {s : (MLang c I).BState} {out : FOut Val World (Exit World)}
    (h : ExecBlocksO (MLang c I) (orel o c I) f s out) :
    ∃ x, (runBlocksO o c f s.1 s.2.1 s.2.2.1).exec I s.2.2.2 = some x ∧ mFOut x = out := by
  induction h with
  | next h₁ _ ih =>
    obtain ⟨x, hx, hn⟩ := gen_stepBlock h₁
    obtain ⟨y, hy, hym⟩ := ih
    refine ⟨y, ?_, hym⟩
    rcases x with e | ⟨n, w₁⟩
    · simp [mNext] at hn
    · cases n with
      | goto env d =>
        simp only [mNext, Next.next.injEq] at hn
        subst hn
        rw [runBlocksO.eq_1 o c f, Fe.M.exec_bind, hx]
        exact hy
      | done vs => simp [mNext] at hn
  | done h₁ =>
    obtain ⟨x, hx, hn⟩ := gen_stepBlock h₁
    rcases x with e | ⟨n, w₁⟩
    · simp only [mNext, Next.done.injEq] at hn
      subst hn
      refine ⟨.error e, ?_, rfl⟩
      rw [runBlocksO.eq_1 o c f, Fe.M.exec_bind, hx]
    · cases n with
      | goto env d => simp [mNext] at hn
      | done vs =>
        simp only [mNext, Next.done.injEq] at hn
        subst hn
        refine ⟨.ok (vs, w₁), ?_, rfl⟩
        rw [runBlocksO.eq_1 o c f, Fe.M.exec_bind, hx]
        rfl

theorem gen_runFuncO {f : Func} {args : List Val} {w : World} {out : FOut Val World (Exit World)}
    (h : ExecFuncO (MLang c I) (orel o c I) f args w out) :
    ∃ x, (runFuncO o c (some f) args).exec I w = some x ∧ mFOut x = out := by
  obtain ⟨e, env, he, hb, hr⟩ := h
  obtain ⟨x, hx, hm⟩ := gen_runBlocksO hr
  refine ⟨x, ?_, hm⟩
  unfold runFuncO
  dsimp only
  have he' : f.blocks.head? = some e := he
  rw [he']
  dsimp only
  rw [bind_eq_lift, lift_bind]
  have hb' : mBind {} f.params args = some env := hb
  rw [hb']
  exact hx

end Fe.Sonatina.Cfg
