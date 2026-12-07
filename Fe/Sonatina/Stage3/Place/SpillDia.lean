import Fe.Sonatina.Stage3.Place.SpillDefs

/-!
# A diamond's template against `ExecSp`

`dyn evm_mload_bytes` and the heap base clamp lower to a diamond: block `mb` ends in a `br`, an arm
(or the join itself) is next, and the join's body starts with the rest of the template.  A run of
`ExecSp` may change the reserve between any two of its statements, in any of the blocks.  The
machine statements of the template are `LowRO` ones around at most one that reads or writes the
memory of a live block (`DiaShape`), so the havocs move to the front of the template and to its
end, as for one block (`ExecSpBody.sandwich`): the template runs exactly (`diaRun`) at the world
the statement that reads memory runs at.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## Statements that keep the world -/

/-- Statements whose run leaves the world as it was. -/
def WKeepStmt (c : Ctx) (I : ExecutionEnv) (s : Stmt) : Prop :=
  ∀ env w vals w', (runInst c env s.inst).exec I w = some (.ok (vals, w')) → w' = w

theorem LowRO.wkeep {c : Ctx} {I : ExecutionEnv} {s : Stmt} (h : LowRO s) : WKeepStmt c I s :=
  fun env w vals w' hr => (h.run env).2.2 w vals w' hr

/-- A template whose statements keep the world, in the shape `sandwich` takes. -/
def KeepShape (c : Ctx) (I : ExecutionEnv) (pre : List Stmt) : Prop :=
  TemplShape c I pre ∧ ∀ s ∈ pre, WKeepStmt c I s

theorem runBodyO_wkeep (o : Oracle) (c : Ctx) (I : ExecutionEnv) :
    ∀ (ks : List Stmt) (env env₂ : Env) (w w₂ : World), (∀ s ∈ ks, WKeepStmt c I s) →
      (∀ s ∈ ks, ∀ g args, s.inst ≠ .call g args) →
      (runBodyO o c env ks).exec I w = some (.ok (env₂, w₂)) → w₂ = w
  | [], env, env₂, w, w₂, _, _, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | s :: ks, env, env₂, w, w₂, hp, hnc, h => by
    have hnc' := hnc s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hnc', Fe.M.exec_bind] at h
    rcases hx : (runInst c env s.inst).exec I w with _ | (_ | ⟨vals, w₁⟩)
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
    rw [hx] at h
    dsimp only at h
    obtain rfl := hp s (List.mem_cons_self ..) env w vals w₁ hx
    rcases hy : (bind env s.dsts vals).exec I w₁ with _ | (_ | ⟨e₁, w₃⟩)
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
    rw [hy] at h
    dsimp only at h
    obtain ⟨rfl, -⟩ := bind_world hy
    exact runBodyO_wkeep o c I ks e₁ env₂ w₃ w₂ (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hnc s' (List.mem_cons_of_mem _ hs')) h

/-! ## A block's template -/

/-- The statements `pre` of a block, in the shape `sandwich` takes, then the rest: the block's
    statements from `pre` on are a run of the rest from the world the havocs of `pre` end in, or the
    run ends in an exit, or a statement of `pre` changes the reserve. -/
theorem btail_sandwich {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} (o : Oracle)
    (hR : ∀ r ∈ E.Res f.name, 0x60 ≤ r.1) (hSl : E.Slots f.name = []) {sl : Bool} {mb : Nat}
    {mblk : Block} {pre rest : List Stmt}
    {env : Env} {w : World} {out : Except (Exit World) (List Val × World)} {n : Nat}
    (hsh : TemplShape E.c E.I pre) (hT : BTail E Cl f inh sl mb mblk (pre ++ rest) env w out n) :
    ∃ w₁, Havoc (E.Res f.name) inh w w₁ ∧
      ((∃ env₂ w₂ w₃, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          Havoc (E.Res f.name) inh w₂ w₃ ∧
          BTail E Cl f inh (slAfter sl pre) mb mblk rest env₂ w₃ out n) ∨
        (∃ e, (runBodyO o E.c env pre).exec E.I w₁ = some (.error e) ∧ out = .error e) ∨
        (∃ env₂ w₂, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res f.name) b) w₁ w₂ ∧
          out = .error (.panic spillClobbered))) := by
  rcases hT with ⟨e, D, rfl⟩ | ⟨env₂, w₂, w₂', D, hs₂, hsf, hterm⟩
  · obtain ⟨w₁, hv, hcase⟩ := ExecSpBody.sandwich o hR hSl hsh D
    refine ⟨w₁, hv, ?_⟩
    rcases hcase with ⟨env₃, w₃, w₄, hrun, hv', D'⟩ | ⟨e', hrun, he'⟩ | ⟨env₃, w₃, hrun, hnk, he'⟩
    · exact Or.inl ⟨env₃, w₃, w₄, hrun, hv', Or.inl ⟨e, D', rfl⟩⟩
    · exact Or.inr (Or.inl ⟨e', hrun, by rw [Except.error.inj he']⟩)
    · exact Or.inr (Or.inr ⟨env₃, w₃, hrun, hnk, by rw [Except.error.inj he']⟩)
  · obtain ⟨w₁, hv, hcase⟩ := ExecSpBody.sandwich o hR hSl hsh D
    refine ⟨w₁, hv, ?_⟩
    rcases hcase with ⟨env₃, w₃, w₄, hrun, hv', D'⟩ | ⟨e', hrun, he'⟩ | ⟨env₃, w₃, hrun, hnk, he'⟩
    · exact Or.inl ⟨env₃, w₃, w₄, hrun, hv', Or.inr ⟨env₂, w₂, w₂', D', hs₂, hsf, hterm⟩⟩
    · cases he'
    · cases he'

/-- `btail_sandwich` for a template whose statements keep the memory: no statement changes the
    reserve. -/
theorem btail_sandwichK {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} (o : Oracle)
    (hR : ∀ r ∈ E.Res f.name, 0x60 ≤ r.1) (hSl : E.Slots f.name = []) {sl : Bool} {mb : Nat}
    {mblk : Block} {pre rest : List Stmt}
    {env : Env} {w : World} {out : Except (Exit World) (List Val × World)} {n : Nat}
    (hsh : KeepShape E.c E.I pre) (hnc : ∀ s ∈ pre, ∀ g args, s.inst ≠ .call g args)
    (hT : BTail E Cl f inh sl mb mblk (pre ++ rest) env w out n) :
    ∃ w₁, Havoc (E.Res f.name) inh w w₁ ∧
      ((∃ env₂ w₂ w₃, (runBodyO o E.c env pre).exec E.I w₁ = some (.ok (env₂, w₂)) ∧
          Havoc (E.Res f.name) inh w₂ w₃ ∧
          BTail E Cl f inh (slAfter sl pre) mb mblk rest env₂ w₃ out n) ∨
        (∃ e, (runBodyO o E.c env pre).exec E.I w₁ = some (.error e) ∧ out = .error e)) := by
  obtain ⟨w₁, hv, hcase⟩ := btail_sandwich o hR hSl hsh.1 hT
  refine ⟨w₁, hv, ?_⟩
  rcases hcase with h | h | ⟨env₂, w₂, hrun, hnk, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (by
      rw [runBodyO_wkeep o E.c E.I pre env env₂ w₁ w₂ hsh.2 hnc hrun]
      exact Kept.refl _ _) hnk

/-! ## The run of a diamond -/

theorem evalInt_indep {env : Env} {o : Operand} {I : ExecutionEnv} {w w₁ : World} {p : Nat × Nat}
    (h : (evalInt env o).exec I w = some (.ok (p, w₁))) :
    w₁ = w ∧ ∀ w', (evalInt env o).exec I w' = some (.ok (p, w')) := by
  rw [evalInt_eq] at h ⊢
  cases hv : intVal env o with
  | none => rw [hv] at h; simp [lift, stuck] at h
  | some q =>
    rw [hv] at h
    simp only [lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩

theorem runTerm_br_inv {env : Env} {cv : Operand} {t₁ t₂ : Nat} {I : ExecutionEnv} {w : World}
    {r : Except (Exit World) (Next × World)} (h : (runTerm env (.br cv t₁ t₂)).exec I w = some r) :
    ∃ p, (evalInt env cv).exec I w = some (.ok (p, w)) ∧
      r = .ok (.goto env (if p.2 != 0 then t₁ else t₂), w) := by
  simp only [runTerm] at h
  rcases exec_bind_some h with ⟨e, h1, rfl⟩ | ⟨p, w₁, h1, h2⟩
  · exact absurd h1 (by
      intro h1
      obtain ⟨a, ha⟩ := QuietM.evalInt env cv I w _ h1
      cases ha)
  · have hw : w₁ = w := QuietM.world (QuietM.evalInt env cv) h1
    subst hw
    simp only [Fe.M.exec_pure, Option.some.injEq] at h2
    exact ⟨p, h1, h2.symm⟩

theorem runTerm_jump_inv {env : Env} {d : Nat} {I : ExecutionEnv} {w : World}
    {r : Except (Exit World) (Next × World)} (h : (runTerm env (.jump d)).exec I w = some r) :
    r = .ok (.goto env d, w) := by
  simp only [runTerm, Fe.M.exec_pure, Option.some.injEq] at h
  exact h.symm

theorem runBodyO_lowRO_world (o : Oracle) (c : Ctx) (I : ExecutionEnv) :
    ∀ (ks : List Stmt) (env env₂ : Env) (w w₂ : World), (∀ s ∈ ks, LowRO s) →
      (runBodyO o c env ks).exec I w = some (.ok (env₂, w₂)) → w₂ = w
  | [], env, env₂, w, w₂, _, h => by
    simp only [runBodyO, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | s :: ks, env, env₂, w, w₂, hp, h => by
    have hs := hp s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind] at h
    rcases hx : (runInst c env s.inst).exec I w with _ | (_ | ⟨vals, w₁⟩)
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
    rw [hx] at h
    dsimp only at h
    obtain rfl := (hs.run (c := c) (I := I) env).2.2 w vals w₁ hx
    rcases hy : (bind env s.dsts vals).exec I w₁ with _ | (_ | ⟨e₁, w₃⟩)
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
    rw [hy] at h
    dsimp only at h
    obtain ⟨rfl, -⟩ := bind_world hy
    exact runBodyO_lowRO_world o c I ks e₁ env₂ w₃ w₂ (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) h

theorem runBodyO_lowRO_noErr (o : Oracle) (c : Ctx) (I : ExecutionEnv) :
    ∀ (ks : List Stmt) (env : Env) (w : World) (e : Exit World), (∀ s ∈ ks, LowRO s) →
      (runBodyO o c env ks).exec I w ≠ some (.error e)
  | [], env, w, e, _, h => by
    simp only [runBodyO, Fe.M.exec_pure] at h; cases h
  | s :: ks, env, w, e, hp, h => by
    have hs := hp s (List.mem_cons_self ..)
    simp only [runBodyO, runStmtO_inst hs.noCall, Fe.M.exec_bind] at h
    rcases hx : (runInst c env s.inst).exec I w with _ | (e' | ⟨vals, w₁⟩)
    · rw [hx] at h; cases h
    · exact (hs.run (c := c) (I := I) env).1 w e' hx
    rw [hx] at h
    dsimp only at h
    obtain rfl := (hs.run (c := c) (I := I) env).2.2 w vals w₁ hx
    rcases hy : (bind env s.dsts vals).exec I w₁ with _ | (e' | ⟨e₁, w₃⟩)
    · rw [hy] at h; cases h
    · exact absurd hy (by
        intro hy
        obtain ⟨a, ha⟩ := QuietM.bindEnv env s.dsts vals I w₁ _ hy
        cases ha)
    rw [hy] at h
    dsimp only at h
    obtain ⟨rfl, -⟩ := bind_world hy
    exact runBodyO_lowRO_noErr o c I ks e₁ w₃ e (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) h

theorem TemplShape.noCall {c : Ctx} {I : ExecutionEnv} {pre : List Stmt} (h : TemplShape c I pre) :
    ∀ s ∈ pre, ∀ g args, s.inst ≠ .call g args := by
  rcases h with hall | ⟨pre₁, m, pre₂, rfl, h1, h2, hnc, -⟩
  · exact fun s hs => (hall s hs).noCall
  · intro s hs
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs
    · exact (h1 s hs).noCall
    · exact hnc
    · exact (h2 s hs).noCall

/-- The machine statements of a diamond's blocks: the first block's are `LowRO`, the arms' keep the
    memory, and either the arms' are `LowRO` and the join's start is a template, or the join's
    start is `LowRO`. -/
def DiaShape (c : Ctx) (I : ExecutionEnv) (mf : Func) (ms : List Stmt) (t₁ t₂ jn : Nat)
    (pre₂ : List Stmt) : Prop :=
  (∀ s ∈ ms, LowRO s) ∧
  (∀ a, (a = t₁ ∨ a = t₂) → a ≠ jn → ∀ ab, mf.block? a = some ab → KeepShape c I ab.body) ∧
  (((∀ a, (a = t₁ ∨ a = t₂) → a ≠ jn → ∀ ab, mf.block? a = some ab → ∀ s ∈ ab.body, LowRO s) ∧
      TemplShape c I pre₂) ∨ ∀ s ∈ pre₂, LowRO s)

/-- The run of a diamond up to the join's statements `pre₂`. -/
def diaPre (cM : Ctx) (O : Oracle) (mf : Func) (mb : Nat) (ms : List Stmt) (cv : Operand)
    (t₁ t₂ jn : Nat) (jb : Block) (envM : Env) : FeM Env :=
  runBodyO O cM envM ms >>= fun env₁ => evalInt env₁ cv >>= fun p =>
    (if (if p.2 != 0 then t₁ else t₂) = jn then pure (env₁, mb)
     else match mf.block? (if p.2 != 0 then t₁ else t₂) with
       | some ab => runBodyO O cM env₁ ab.body >>= fun e => pure (e, if p.2 != 0 then t₁ else t₂)
       | none => stuck) >>= fun q => Fe.Sonatina.enter q.1 (some q.2) jb

theorem diaRun_eq (cM : Ctx) (O : Oracle) (mf : Func) (mb : Nat) (ms : List Stmt) (cv : Operand)
    (t₁ t₂ jn : Nat) (jb : Block) (pre₂ : List Stmt) (envM : Env) :
    diaRun cM O mf mb ms cv t₁ t₂ jn jb pre₂ envM =
      diaPre cM O mf mb ms cv t₁ t₂ jn jb envM >>= fun e => runBodyO O cM e pre₂ := by
  simp only [diaRun, diaPre, bind_assoc]
  rfl

/-- The run up to the join, when the branch goes to the join. -/
theorem diaPre_join {cM : Ctx} {O : Oracle} {mf : Func} {mb : Nat} {ms : List Stmt} {cv : Operand}
    {t₁ t₂ jn : Nat} {jb : Block} {env env₁ env₃ : Env} {p : Nat × Nat} {I : ExecutionEnv}
    {W : World} (hms : (runBodyO O cM env ms).exec I W = some (.ok (env₁, W)))
    (hev : (evalInt env₁ cv).exec I W = some (.ok (p, W)))
    (hd : (if p.2 != 0 then t₁ else t₂) = jn)
    (hen : (Fe.Sonatina.enter env₁ (some mb) jb).exec I W = some (.ok (env₃, W))) :
    (diaPre cM O mf mb ms cv t₁ t₂ jn jb env).exec I W = some (.ok (env₃, W)) := by
  unfold diaPre
  rw [exec_bind_ok hms, exec_bind_ok hev]
  simp only [hd, ite_true, pure_bind]
  exact hen

/-- The run up to the join, when the branch goes to an arm. -/
theorem diaPre_arm {cM : Ctx} {O : Oracle} {mf : Func} {mb : Nat} {ms : List Stmt} {cv : Operand}
    {t₁ t₂ jn : Nat} {jb ab : Block} {env env₁ env₂ env₃ : Env} {p : Nat × Nat}
    {I : ExecutionEnv} {W : World} (hms : (runBodyO O cM env ms).exec I W = some (.ok (env₁, W)))
    (hev : (evalInt env₁ cv).exec I W = some (.ok (p, W)))
    (hd : (if p.2 != 0 then t₁ else t₂) ≠ jn)
    (hab : mf.block? (if p.2 != 0 then t₁ else t₂) = some ab)
    (harm : (runBodyO O cM env₁ ab.body).exec I W = some (.ok (env₂, W)))
    (hen : (Fe.Sonatina.enter env₂ (some (if p.2 != 0 then t₁ else t₂)) jb).exec I W =
      some (.ok (env₃, W))) :
    (diaPre cM O mf mb ms cv t₁ t₂ jn jb env).exec I W = some (.ok (env₃, W)) := by
  unfold diaPre
  rw [exec_bind_ok hms, exec_bind_ok hev]
  rw [if_neg hd]
  rw [hab]
  dsimp only
  have h1 : ((do let e ← runBodyO O cM env₁ ab.body
                 pure (e, if (p.2 != 0) = true then t₁ else t₂) : FeM (Env × Nat)).exec I W =
      some (.ok ((env₂, if (p.2 != 0) = true then t₁ else t₂), W))) := by
    rw [exec_bind_ok harm]
    simp only [Fe.M.exec_pure]
  rw [exec_bind_ok h1]
  exact hen

/-- The run of a diamond that takes an arm whose statements end in an exit. -/
theorem diaRun_arm_error {cM : Ctx} {O : Oracle} {mf : Func} {mb : Nat} {ms : List Stmt}
    {cv : Operand} {t₁ t₂ jn : Nat} {jb ab : Block} {pre₂ : List Stmt} {env env₁ : Env}
    {p : Nat × Nat} {I : ExecutionEnv} {W : World} {e : Exit World}
    (hms : (runBodyO O cM env ms).exec I W = some (.ok (env₁, W)))
    (hev : (evalInt env₁ cv).exec I W = some (.ok (p, W)))
    (hd : (if p.2 != 0 then t₁ else t₂) ≠ jn)
    (hab : mf.block? (if p.2 != 0 then t₁ else t₂) = some ab)
    (harm : (runBodyO O cM env₁ ab.body).exec I W = some (.error e)) :
    (diaRun cM O mf mb ms cv t₁ t₂ jn jb pre₂ env).exec I W = some (.error e) := by
  unfold diaRun
  rw [exec_bind_ok hms, exec_bind_ok hev, if_neg hd, hab]
  dsimp only
  simp only [bind_assoc]
  exact exec_bind_error harm

theorem BTail.mono {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {sl : Bool} {mb : Nat}
    {mblk : Block} {ms : List Stmt} {env : Env} {w : World}
    {out : Except (Exit World) (List Val × World)}
    {n n' : Nat} (h : BTail E Cl f inh sl mb mblk ms env w out n) (hn : n ≤ n') :
    BTail E Cl f inh sl mb mblk ms env w out n' := by
  rcases h with h | ⟨env₂, w₂, w₃, D, hs₂, hsf, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨env₂, w₂, w₃, D, hs₂, hsf, ?_⟩
    rcases h with h | h | ⟨dest, m, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨dest, m, h1, h2, by omega⟩)

/-- The first part of a diamond: the first block's statements, the branch, and the arm (if the
    branch takes one) end in the join's block, entered from the world they start in; the join's body
    from there is still to be run. -/
theorem dia_front {E : SpEnv} {Cl : SpCallRel} {mf : Func} {inh : List Nat} (o : Oracle)
    (hR : ∀ r ∈ E.Res mf.name, 0x60 ≤ r.1) (hSl : E.Slots mf.name = []) {sl : Bool}
    {mb : Nat} {mblk : Block} {ms : List Stmt} {cv : Operand} {t₁ t₂ jn : Nat} {jb : Block}
    {pre₂ ms' : List Stmt} {env : Env} {w : World} {out : Except (Exit World) (List Val × World)}
    {n : Nat} (hterm : mblk.term = .br cv t₁ t₂) (hjb : mf.block? jn = some jb)
    (hjbody : jb.body = pre₂ ++ ms')
    (harms : ∀ a, (a = t₁ ∨ a = t₂) → a ≠ jn →
      ∃ ab, mf.block? a = some ab ∧ ab.phis = [] ∧ ab.term = .jump jn)
    (hsh : DiaShape E.c E.I mf ms t₁ t₂ jn pre₂)
    (hT : BTail E Cl mf inh sl mb mblk ms env w out n) :
    (∃ Wp env₃ wj N, Havoc (E.Res mf.name) inh w Wp ∧
        (diaPre E.c o mf mb ms cv t₁ t₂ jn jb env).exec E.I Wp = some (.ok (env₃, Wp)) ∧
        ((∀ a, (a = t₁ ∨ a = t₂) → a ≠ jn → ∀ ab, mf.block? a = some ab → ∀ s ∈ ab.body, LowRO s) →
          ∀ W', LowEq Wp W' → (diaPre E.c o mf mb ms cv t₁ t₂ jn jb env).exec E.I W' =
            some (.ok (env₃, W'))) ∧
        Havoc (E.Res mf.name) inh Wp wj ∧
        BTail E Cl mf inh true jn jb (pre₂ ++ ms') env₃ wj out N ∧ N ≤ n) ∨
    (∃ Wp e, Havoc (E.Res mf.name) inh w Wp ∧
        (diaRun E.c o mf mb ms cv t₁ t₂ jn jb pre₂ env).exec E.I Wp = some (.error e) ∧
        out = .error e) := by
  obtain ⟨hmsLow, harmsK, hjoin⟩ := hsh
  -- The first block's statements.
  have hT0 : BTail E Cl mf inh sl mb mblk (ms ++ []) env w out n := by
    rw [List.append_nil]; exact hT
  obtain ⟨Wa, hva, hc0⟩ := btail_sandwich o hR hSl (Or.inl hmsLow) hT0
  rcases hc0 with ⟨env₁, w₂, w₃, hrun0, hv3, hT1⟩ | ⟨e, hrun0, -⟩ | ⟨env₁, w₂, hrun0, hnk, -⟩
  swap
  · exact absurd hrun0 (runBodyO_lowRO_noErr o E.c E.I ms env Wa e hmsLow)
  swap
  · exact absurd (by rw [runBodyO_lowRO_world o E.c E.I ms env env₁ Wa w₂ hmsLow hrun0]
                     exact Kept.refl _ _) hnk
  have hw2 : w₂ = Wa := runBodyO_lowRO_world o E.c E.I ms env env₁ Wa w₂ hmsLow hrun0
  rw [hw2] at hv3 hrun0
  -- The branch.
  rcases hT1 with ⟨e, D, -⟩ | ⟨env₂, w₄, w5, D, hs₂, -, hterm'⟩
  · obtain ⟨w1', hv1', ho'⟩ := ExecSpBody.nil_inv D
    cases ho'
  obtain ⟨w5', hv5, ho⟩ := ExecSpBody.nil_inv D
  simp only [Except.ok.injEq, Prod.mk.injEq] at ho
  obtain ⟨henv, hw4⟩ := ho
  rw [henv] at hterm'
  rw [hw4] at hs₂
  have hv5 := hv5.trans (SlotHavoc.res hSl hs₂)
  rcases hterm' with ⟨vals, hd, -⟩ | ⟨e, hd, -⟩ | ⟨dest, m, hgo, hh, hm⟩
  · rw [hterm] at hd; obtain ⟨p, -, hp⟩ := runTerm_br_inv hd; cases hp
  · rw [hterm] at hd; obtain ⟨p, -, hp⟩ := runTerm_br_inv hd; cases hp
  rw [hterm] at hgo
  obtain ⟨p, hev, hpe⟩ := runTerm_br_inv hgo
  simp only [Except.ok.injEq, Prod.mk.injEq, Next.goto.injEq] at hpe
  obtain ⟨⟨-, hdest⟩, -⟩ := hpe
  subst hdest
  -- The chain of havocs, and what the first block's statements run to.
  have hch : Havoc (E.Res mf.name) inh Wa w5 := hv3.trans hv5
  have hmsEnv : ∀ W', LowEq Wa W' → (runBodyO o E.c env ms).exec E.I W' = some (.ok (env₁, W')) :=
    fun W' hle => runBodyO_lowRO o E.c E.I ms env env₁ Wa W' hmsLow hle hrun0
  have hevAll : ∀ W', (evalInt env₁ cv).exec E.I W' = some (.ok (p, W')) :=
    (evalInt_indep hev).2
  -- Where the branch goes.
  have hdest : (if p.2 != 0 then t₁ else t₂) = t₁ ∨ (if p.2 != 0 then t₁ else t₂) = t₂ := by
    split <;> simp
  by_cases hdj : (if p.2 != 0 then t₁ else t₂) = jn
  · -- To the join.
    rw [hdj] at hh
    obtain ⟨b', env₃, w₀, hb', hen, hs₀, hbt⟩ := hh.btail
    have hbj : b' = jb := Option.some.inj (hb'.symm.trans hjb)
    rw [hbj, hjbody] at hbt
    rw [hbj] at hen
    have hen' := fun W' => enter_world (w₂ := W') hen
    refine Or.inl ⟨Wa, env₃, w₀, m, hva, ?_, ?_, hch.trans (SlotHavoc.res hSl hs₀), hbt,
      by omega⟩
    · exact diaPre_join (hmsEnv Wa (LowEq.refl _)) (hevAll Wa) hdj (hen' Wa)
    · exact fun _ W' hle => diaPre_join (hmsEnv W' hle) (hevAll W') hdj (hen' W')
  · -- To an arm.
    obtain ⟨ab, hab, hphis, habterm⟩ := harms _ hdest hdj
    obtain ⟨b', env₃, w₀, hb', hen, hs₀, hbt⟩ := hh.btail
    have hbab : b' = ab := Option.some.inj (hb'.symm.trans hab)
    rw [hbab] at hbt hen
    rw [enter_nil hphis] at hen
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hen
    obtain ⟨rfl, -⟩ := hen
    have hK := harmsK _ hdest hdj ab hab
    have hbt' : BTail E Cl mf inh true (if p.2 != 0 then t₁ else t₂) ab (ab.body ++ []) env₁ w₀ out
        m := by
      rw [List.append_nil]; exact hbt
    obtain ⟨wA, hvA, hcA⟩ := btail_sandwichK o hR hSl hK (TemplShape.noCall hK.1) hbt'
    have hchA : Havoc (E.Res mf.name) inh Wa wA := (hch.trans (SlotHavoc.res hSl hs₀)).trans hvA
    have hleA : LowEq Wa wA := Havoc.lowEq hR hchA
    rcases hcA with ⟨env₄, w₆, w₇, hrunA, hv7, hT2⟩ | ⟨e, hrunA, he⟩
    · have hw6 : w₆ = wA := runBodyO_wkeep o E.c E.I ab.body env₁ env₄ wA w₆ hK.2
        (TemplShape.noCall hK.1) hrunA
      rw [hw6] at hrunA hv7
      rcases hT2 with ⟨e, D2, -⟩ | ⟨env₅, w₈, w₉, D2, hs₂', -, hterm2⟩
      · obtain ⟨w1', hv1', ho'⟩ := ExecSpBody.nil_inv D2
        cases ho'
      obtain ⟨w₉', hv9, ho2⟩ := ExecSpBody.nil_inv D2
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho2
      obtain ⟨henv2, hw8⟩ := ho2
      rw [henv2] at hterm2
      rw [hw8] at hs₂'
      have hv9 := hv9.trans (SlotHavoc.res hSl hs₂')
      rcases hterm2 with ⟨vals, hd, -⟩ | ⟨e, hd, -⟩ | ⟨dest', m', hgo2, hh2, hm2⟩
      · rw [habterm] at hd; cases runTerm_jump_inv hd
      · rw [habterm] at hd; cases runTerm_jump_inv hd
      rw [habterm] at hgo2
      have hj2 := runTerm_jump_inv hgo2
      simp only [Except.ok.injEq, Prod.mk.injEq, Next.goto.injEq] at hj2
      rw [hj2.1.2] at hh2
      obtain ⟨b'', env₆, w₀', hb'', hen2, hs₀', hbt2⟩ := hh2.btail
      have hbj : b'' = jb := Option.some.inj (hb''.symm.trans hjb)
      rw [hbj, hjbody] at hbt2
      rw [hbj] at hen2
      refine Or.inl ⟨wA, env₆, w₀', m', hva.trans hchA, ?_, ?_,
        (hv7.trans hv9).trans (SlotHavoc.res hSl hs₀'), hbt2, by omega⟩
      · exact diaPre_arm (hmsEnv wA hleA) (hevAll wA) hdj hab hrunA (enter_world hen2)
      · intro harmLow W' hle
        have harmW : (runBodyO o E.c env₁ ab.body).exec E.I W' = some (.ok (env₄, W')) :=
          runBodyO_lowRO o E.c E.I ab.body env₁ env₄ wA W' (harmLow _ hdest hdj ab hab) hle hrunA
        exact diaPre_arm (hmsEnv W' (hleA.trans hle)) (hevAll W') hdj hab harmW (enter_world hen2)
    · exact Or.inr ⟨wA, e, hva.trans hchA,
        diaRun_arm_error (hmsEnv wA hleA) (hevAll wA) hdj hab hrunA, he⟩

/-- A diamond's template: the havocs inside it move to its ends.  Its machine run (`diaRun`), at
    a world a havoc from the first block's, ends in the statement's result and the join's rest,
    after a havoc; or ends in an exit, or a statement of it changes the reserve. -/
theorem dia_sp {E : SpEnv} {Cl : SpCallRel} {mf : Func} {inh : List Nat} (o : Oracle)
    (hR : ∀ r ∈ E.Res mf.name, 0x60 ≤ r.1) (hSl : E.Slots mf.name = []) {sl : Bool}
    {mb : Nat} {mblk : Block} {ms : List Stmt} {cv : Operand} {t₁ t₂ jn : Nat} {jb : Block}
    {pre₂ ms' : List Stmt} {env : Env} {w : World} {out : Except (Exit World) (List Val × World)}
    {n : Nat} (hterm : mblk.term = .br cv t₁ t₂) (hjb : mf.block? jn = some jb)
    (hjbody : jb.body = pre₂ ++ ms')
    (harms : ∀ a, (a = t₁ ∨ a = t₂) → a ≠ jn →
      ∃ ab, mf.block? a = some ab ∧ ab.phis = [] ∧ ab.term = .jump jn)
    (hsh : DiaShape E.c E.I mf ms t₁ t₂ jn pre₂)
    (hT : BTail E Cl mf inh sl mb mblk ms env w out n) :
    ∃ W, Havoc (E.Res mf.name) inh w W ∧
      ((∃ env₂ w₂ w₃, (diaRun E.c o mf mb ms cv t₁ t₂ jn jb pre₂ env).exec E.I W =
          some (.ok (env₂, w₂)) ∧ Havoc (E.Res mf.name) inh w₂ w₃ ∧
          BTail E Cl mf inh (slAfter true pre₂) jn jb ms' env₂ w₃ out n) ∨
        (∃ e, (diaRun E.c o mf mb ms cv t₁ t₂ jn jb pre₂ env).exec E.I W = some (.error e) ∧
          out = .error e) ∨
        (∃ env₂ w₂, (diaRun E.c o mf mb ms cv t₁ t₂ jn jb pre₂ env).exec E.I W =
            some (.ok (env₂, w₂)) ∧
          ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res mf.name) b) W w₂ ∧
          out = .error (.panic spillClobbered))) := by
  rcases dia_front o hR hSl hterm hjb hjbody harms hsh hT with
    ⟨Wp, env₃, wj, N, hvp, hpre, hall, hvj, hbt, hN⟩ | ⟨Wp, e, hvp, hrun, he⟩
  swap
  · exact ⟨Wp, hvp, Or.inr (Or.inl ⟨e, hrun, he⟩)⟩
  obtain ⟨-, -, hjoin⟩ := hsh
  rcases hjoin with ⟨harmLow, hT₂⟩ | hLow
  · -- The join's start is the template.
    obtain ⟨Wj, hvJ, hcJ⟩ := btail_sandwich o hR hSl hT₂ hbt
    have hpreJ := hall harmLow Wj (Havoc.lowEq hR (hvj.trans hvJ))
    refine ⟨Wj, hvp.trans (hvj.trans hvJ), ?_⟩
    rcases hcJ with ⟨env₄, w₂, w₃, hrun, hv₃, hT₃⟩ | ⟨e, hrun, he⟩ | ⟨env₄, w₂, hrun, hnk, he⟩
    · exact Or.inl ⟨env₄, w₂, w₃, by rw [diaRun_eq, exec_bind_ok hpreJ]; exact hrun, hv₃,
        hT₃.mono hN⟩
    · exact Or.inr (Or.inl ⟨e, by rw [diaRun_eq, exec_bind_ok hpreJ]; exact hrun, he⟩)
    · exact Or.inr (Or.inr ⟨env₄, w₂, by rw [diaRun_eq, exec_bind_ok hpreJ]; exact hrun, hnk, he⟩)
  · -- The join's start is `LowRO`: the arm's world is the diamond's.
    obtain ⟨Wj, hvJ, hcJ⟩ := btail_sandwich o hR hSl (Or.inl hLow) hbt
    have hleW : LowEq Wp Wj := Havoc.lowEq hR (hvj.trans hvJ)
    refine ⟨Wp, hvp, ?_⟩
    rcases hcJ with ⟨env₄, w₂, w₃, hrun, hv₃, hT₃⟩ | ⟨e, hrun, he⟩ | ⟨env₄, w₂, hrun, hnk, he⟩
    · have hw2 : w₂ = Wj := runBodyO_lowRO_world o E.c E.I pre₂ env₃ env₄ Wj w₂ hLow hrun
      rw [hw2] at hrun hv₃
      have hrunP : (runBodyO o E.c env₃ pre₂).exec E.I Wp = some (.ok (env₄, Wp)) :=
        runBodyO_lowRO o E.c E.I pre₂ env₃ env₄ Wj Wp hLow hleW.symm hrun
      exact Or.inl ⟨env₄, Wp, w₃, by rw [diaRun_eq, exec_bind_ok hpre]; exact hrunP,
        hvj.trans (hvJ.trans hv₃), hT₃.mono hN⟩
    · exact absurd hrun (runBodyO_lowRO_noErr o E.c E.I pre₂ env₃ Wj e hLow)
    · rw [runBodyO_lowRO_world o E.c E.I pre₂ env₃ env₄ Wj w₂ hLow hrun] at hnk
      exact absurd (Kept.refl _ _) hnk

/-! ## A call, and statements below `0x60` -/

/-- A derivation whose first statement is a call: after a havoc, the callee's run, and the rest. -/
theorem btail_call {E : SpEnv} {Cl : SpCallRel} {f : Func} {inh : List Nat} {sl : Bool} {mb : Nat}
    {mblk : Block} {s : Stmt} {ms' : List Stmt} {g : String} {args : List Operand} {env : Env}
    {w : World} {out : Except (Exit World) (List Val × World)} {n : Nat}
    (hSl : E.Slots f.name = [])
    (hi : s.inst = .call g args) (hT : BTail E Cl f inh sl mb mblk (s :: ms') env w out n) :
    ∃ w₁, Havoc (E.Res f.name) inh w w₁ ∧
      ((∃ vs vals ws w' w'' env', (args.mapM (evalOperand env)).exec E.I w₁ = some (.ok (vs, w₁)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f.name, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w₁ (.ok (vals, w')) ∧
          (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')) ∧
          Havoc (E.Res f.name) inh w' w'' ∧ BTail E Cl f inh sl mb mblk ms' env' w'' out n) ∨
        (∃ vs ws e, (args.mapM (evalOperand env)).exec E.I w₁ = some (.ok (vs, w₁)) ∧
          (∀ x ∈ ws, ∃ r ∈ E.Res f.name, r.1 ≤ x ∧ x + 32 ≤ r.2) ∧
          (∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1) ∧
          Cl (inh ++ ws) g vs w₁ (.error e) ∧ out = .error e)) := by
  have hres : ∀ {ws : List Nat}, (∀ x ∈ ws, (∃ r ∈ E.Res f.name, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨
      x ∈ E.Slots f.name) → ∀ x ∈ ws, ∃ r ∈ E.Res f.name, r.1 ≤ x ∧ x + 32 ≤ r.2 :=
    fun hws x hx => (hws x hx).resolve_right (by rw [hSl]; exact List.not_mem_nil)
  rcases hT with ⟨e, D, rfl⟩ | ⟨env₂, w₂, w₃, D, hs₂, hsf, hterm⟩
  · obtain ⟨w₁, hv, hcase⟩ := ExecSpBody.cons_call D hi
    refine ⟨w₁, hv, ?_⟩
    rcases hcase with ⟨vs, vals, ws, w', w'', env', ha, hws, hdis, hg, hb, hs, -, D'⟩ |
      ⟨vs, ws, e', ha, hws, hdis, hg, he'⟩
    · exact Or.inl ⟨vs, vals, ws, w', w'', env', ha, hres hws, hdis, hg, hb,
        SlotHavoc.res hSl hs, Or.inl ⟨e, D', rfl⟩⟩
    · exact Or.inr ⟨vs, ws, e', ha, hres hws, hdis, hg, by rw [Except.error.inj he']⟩
  · obtain ⟨w₁, hv, hcase⟩ := ExecSpBody.cons_call D hi
    refine ⟨w₁, hv, ?_⟩
    rcases hcase with ⟨vs, vals, ws, w', w'', env', ha, hws, hdis, hg, hb, hs, -, D'⟩ |
      ⟨vs, ws, e', ha, hws, hdis, hg, he'⟩
    · exact Or.inl ⟨vs, vals, ws, w', w'', env', ha, hres hws, hdis, hg, hb,
        SlotHavoc.res hSl hs, Or.inr ⟨env₂, w₂, w₃, D', hs₂, hsf, hterm⟩⟩
    · cases he'

/-- Statements below `0x60` do not end in an exit. -/
theorem ExecSpBody.low_noErr {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat}
    (hR : ∀ r ∈ E.Res f, 0x60 ≤ r.1) (hSl : E.Slots f = []) (hinh : ∀ x ∈ inh, 0x60 ≤ x) :
    ∀ (sl : Bool) (ks : List Stmt) (env : Env) (w : World) (e : Exit World),
      (∀ s ∈ ks, LowStmt s) → ExecSpBody E Cl f inh sl env ks w (.error e) → False
  | _, [], env, w, e, _, D => by
    obtain ⟨w1, hv, ho⟩ := ExecSpBody.nil_inv D
    cases ho
  | _, s :: ks, env, w, e, hp, D => by
    have hs := hp s (List.mem_cons_self ..)
    obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hs.noCall
    rcases hcase with ⟨vals, w', w'', env', hr, hk, hb, -, -, D'⟩ | ⟨e', hr, he⟩ |
      ⟨vals, w', hr, hnk, he⟩
    · exact ExecSpBody.low_noErr hR hSl hinh _ ks env' w'' e
        (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')) D'
    · exact hs.noErr env w1 e' hr
    · replace hnk := KeptBy.res hSl hnk
      apply hnk
      intro b hb
      have hb60 : 0x60 ≤ b := by
        rcases hb with ⟨y, hy, h1, h2⟩ | ⟨r, hr', h1, h2⟩
        · have := hinh y hy; omega
        · have := hR r hr'; omega
      exact hs.kept env hr b hb60 |>.symm ▸ rfl

end Fe.Sonatina.Stage3.Place
