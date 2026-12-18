import Fe.Sonatina.Link2.Rel
import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.EventsCheck

/-!
# Instrumented `ExecFuncM` for Delegating Checked Callees from Special Bodies (M5b)

`ExecBodyM`, `ExecBlocksM`, and `ExecFuncM` mirror `Fe.Sonatina.H.ExecBody`/`ExecBlocks`/`ExecFunc`
with an extra `(hm : M callee vs st out)` witness on `.call` and `.callHalt` nodes.
In `FuncSim.funcSim_all`, strengthening the mutual induction motives to carry `ExecFuncM` with
`M := FuncMotive` supplies `CalleeOk` on every checked callee called from a special body
(`SolSlot::write`, `SolWord::set`, `SolString::store`, `SolString::load`), with zero changes
to `Fe/Sonatina/H/Sem.lean` or any audited statement.
-/

namespace Fe.Link2

open Fe.EVM Fe.Sonatina.H

mutual

inductive ExecBodyM (P : HSection) (I : Ethereum.ExecutionEnv)
    (M : String → List Val → State → FOut → Prop) :
    HEnv → List HStmt → State → BOut → Prop
  | nil {env : HEnv} {st : State} : ExecBodyM P I M env [] st (.cont env st)
  | step {env env' : HEnv} {s : HStmt} {rest : List HStmt} {st st' : State}
      {vals : List Val} {o : BOut}
      (hi : stepInst P.ctx I env st s.inst = .ok vals st')
      (hb : bindVals P.module.structs env s.dsts vals = some env')
      (hr : ExecBodyM P I M env' rest st' o) :
      ExecBodyM P I M env (s :: rest) st o
  | exit {env : HEnv} {s : HStmt} {rest : List HStmt} {st : State} {e : Fe.Exit World}
      (hi : stepInst P.ctx I env st s.inst = .exit e) :
      ExecBodyM P I M env (s :: rest) st (.halt (.ends (.error e)))
  | ub {env : HEnv} {s : HStmt} {rest : List HStmt} {st : State}
      (hi : stepInst P.ctx I env st s.inst = .ub) :
      ExecBodyM P I M env (s :: rest) st (.halt .ub)
  | alloca {env env' : HEnv} {s : HStmt} {rest : List HStmt} {st : State} {ty : Fe.Sonatina.Ty}
      {n addr : Nat} {fresh : List UInt8} {o : BOut}
      (hs : s.inst = .base (.alloca ty))
      (hn : sizeOf P.module.structs sizeFuel ty = some n)
      (ha : AddrOk addr n) (hf : fresh.length = n)
      (hb : bindVals P.module.structs env s.dsts [.ptr st.blocks.size 0] = some env')
      (hr : ExecBodyM P I M env' rest (st.alloc .alloca n addr fresh) o) :
      ExecBodyM P I M env (s :: rest) st o
  | objAlloc {env env' : HEnv} {s : HStmt} {rest : List HStmt} {st : State} {ty : Fe.Sonatina.Ty}
      {n addr : Nat} {fresh : List UInt8} {o : BOut}
      (hs : s.inst = .objAlloc ty)
      (hn : sizeOf P.module.structs sizeFuel ty = some n)
      (ha : AddrOk addr n) (hf : fresh.length = n)
      (hb : bindVals P.module.structs env s.dsts [.ptr st.blocks.size 0] = some env')
      (hr : ExecBodyM P I M env' rest (st.allocObj n addr fresh) o) :
      ExecBodyM P I M env (s :: rest) st o
  | malloc {env env' : HEnv} {s : HStmt} {rest : List HStmt} {st : State} {a : Fe.Sonatina.Operand}
      {v : Val} {addr : Nat} {fresh : List UInt8} {o : BOut}
      (hs : s.inst = .base (.malloc a)) (hv : evalOp env a = some v) (hsc : v.isScalar = true)
      (hbud : st.heapReq + align32 (st.word v) < heapBudget)
      (ha : AddrOk addr (st.word v)) (hf : fresh.length = st.word v)
      (hb : bindVals P.module.structs env s.dsts [.ptr st.blocks.size 0] = some env')
      (hr : ExecBodyM P I M env' rest
        { st.alloc .malloc (st.word v) addr fresh with
          heapReq := st.heapReq + align32 (st.word v) } o) :
      ExecBodyM P I M env (s :: rest) st o
  | exhausted {env : HEnv} {s : HStmt} {rest : List HStmt} {st : State} {a : Fe.Sonatina.Operand} {v : Val}
      (hs : s.inst = .base (.malloc a)) (hv : evalOp env a = some v) (hsc : v.isScalar = true)
      (hbud : heapBudget ≤ st.heapReq + align32 (st.word v)) :
      ExecBodyM P I M env (s :: rest) st (.halt .exhausted)
  | call {env env' : HEnv} {s : HStmt} {rest : List HStmt} {st st' : State}
      {callee : String} {as : List Fe.Sonatina.Operand} {args vals : List Val} {o : BOut}
      (hs : s.inst = .base (.call callee as))
      (ha : as.mapM (evalOp env) = some args)
      (hm : M callee args st (.ret vals st'))
      (hc : ExecFuncM P I M callee args st (.ret vals st'))
      (hb : bindVals P.module.structs env s.dsts vals = some env')
      (hr : ExecBodyM P I M env' rest st' o) :
      ExecBodyM P I M env (s :: rest) st o
  | callHalt {env : HEnv} {s : HStmt} {rest : List HStmt} {st : State}
      {callee : String} {as : List Fe.Sonatina.Operand} {args : List Val} {o : Outcome}
      (hs : s.inst = .base (.call callee as))
      (ha : as.mapM (evalOp env) = some args)
      (hm : M callee args st (.halt o))
      (hc : ExecFuncM P I M callee args st (.halt o)) :
      ExecBodyM P I M env (s :: rest) st (.halt o)

inductive ExecBlocksM (P : HSection) (I : Ethereum.ExecutionEnv)
    (M : String → List Val → State → FOut → Prop) :
    HFunc → HEnv → Option Nat → Nat → State → FOut → Prop
  | goto {f : HFunc} {env env₁ env₂ : HEnv} {prev : Option Nat} {id dst : Nat}
      {st st₁ : State} {b : HBlock} {o : FOut}
      (hb : f.block? id = some b) (he : enter P.module.structs env prev b = some env₁)
      (hbody : ExecBodyM P I M env₁ b.body st (.cont env₂ st₁))
      (ht : stepTerm I env₂ st₁ b.term = .goto dst)
      (hr : ExecBlocksM P I M f env₂ (some id) dst st₁ o) :
      ExecBlocksM P I M f env prev id st o
  | ret {f : HFunc} {env env₁ env₂ : HEnv} {prev : Option Nat} {id : Nat}
      {st st₁ : State} {b : HBlock} {vals : List Val}
      (hb : f.block? id = some b) (he : enter P.module.structs env prev b = some env₁)
      (hbody : ExecBodyM P I M env₁ b.body st (.cont env₂ st₁))
      (ht : stepTerm I env₂ st₁ b.term = .ret vals) :
      ExecBlocksM P I M f env prev id st (.ret vals st₁)
  | halt {f : HFunc} {env env₁ env₂ : HEnv} {prev : Option Nat} {id : Nat}
      {st st₁ : State} {b : HBlock} {o : Outcome}
      (hb : f.block? id = some b) (he : enter P.module.structs env prev b = some env₁)
      (hbody : ExecBodyM P I M env₁ b.body st (.cont env₂ st₁))
      (ht : stepTerm I env₂ st₁ b.term = .halt o) :
      ExecBlocksM P I M f env prev id st (.halt o)
  | bodyHalt {f : HFunc} {env env₁ : HEnv} {prev : Option Nat} {id : Nat}
      {st : State} {b : HBlock} {o : Outcome}
      (hb : f.block? id = some b) (he : enter P.module.structs env prev b = some env₁)
      (hbody : ExecBodyM P I M env₁ b.body st (.halt o)) :
      ExecBlocksM P I M f env prev id st (.halt o)

inductive ExecFuncM (P : HSection) (I : Ethereum.ExecutionEnv)
    (M : String → List Val → State → FOut → Prop) :
    String → List Val → State → FOut → Prop
  | mk {name : String} {args : List Val} {st : State} {f : HFunc} {e : HBlock} {env : HEnv}
      {o : FOut}
      (hf : P.module.func? name = some f) (he : f.blocks.head? = some e)
      (hp : bindVals P.module.structs {} f.params args = some env)
      (hr : ExecBlocksM P I M f env none e.id st o) :
      ExecFuncM P I M name args st o

end

/-- Forget the `M` annotations on an `ExecFuncM` derivation, recovering a plain `ExecFunc`. -/
theorem ExecFuncM.toExecFunc {P : HSection} {I : Ethereum.ExecutionEnv}
    {M : String → List Val → State → FOut → Prop}
    {name : String} {args : List Val} {st : State} {o : FOut}
    (h : ExecFuncM P I M name args st o) : ExecFunc P I name args st o :=
  ExecFuncM.rec
    (motive_1 := fun env stmts st o _ => ExecBody P I env stmts st o)
    (motive_2 := fun f env prev id st o _ => ExecBlocks P I f env prev id st o)
    (motive_3 := fun name args st o _ => ExecFunc P I name args st o)
    (fun {_ _} => .nil)
    (fun hi hb _ ih => .step hi hb ih)
    (fun hi => .exit hi)
    (fun hi => .ub hi)
    (fun hs hn ha hf hb _ ih => .alloca hs hn ha hf hb ih)
    (fun hs hn ha hf hb _ ih => .objAlloc hs hn ha hf hb ih)
    (fun hs hv hsc hbud ha hf hb _ ih => .malloc hs hv hsc hbud ha hf hb ih)
    (fun hs hv hsc hbud => .exhausted hs hv hsc hbud)
    (fun hs ha _ _ hb _ ihc ihr => .call hs ha ihc hb ihr)
    (fun hs ha _ _ ihc => .callHalt hs ha ihc)
    (fun hb he _ ht _ ihb ihr => .goto hb he ihb ht ihr)
    (fun hb he _ ht ihb => .ret hb he ihb ht)
    (fun hb he _ ht ihb => .halt hb he ihb ht)
    (fun hb he _ ihb => .bodyHalt hb he ihb)
    (fun hf he hp _ ihr => .mk hf he hp ihr)
    h

/-- Function simulation obligation for a checked callee `r ∈ fns` carried by `ExecFuncM`. -/
def CalleeOk (B : Budgets) (P : Fe.IR.Program) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : Ethereum.ExecutionEnv)
    (r : FnRec) (fid : Fe.IR.FuncId) (vs : List Val) (hs : State) (o : FOut) : Prop :=
  ∀ (G : W) (s : Fe.Sem.InterpState) (w : World) (args : Array Fe.Sem.Value)
    (effects : Array (Nat × Fe.Sem.Ref)) (rest : List Fe.Sem.Frame),
    (budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < heapBudget) →
    ArgsRelB G s r args effects vs → (!B.isEmpty = true → ErasedCapsRel P r args) →
    StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest →
        ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
          OutMatches out e)

/-- Following empty jump blocks on `ExecBlocksM` reaches `ret []` in the same state. -/
theorem reachesEmptyRetM {S : HSection} {I : Ethereum.ExecutionEnv}
    {M : String → List Val → State → FOut → Prop}
    {f : HFunc} {fuel : Nat} {id : Nat} {env : HEnv} {prev : Option Nat} {st : State} {o : FOut}
    (hreach : Fe.Link2.Events.reachesEmptyRet f fuel id = true)
    (hrun : ExecBlocksM S I M f env prev id st o) :
    o = .ret [] st := by
  induction fuel generalizing id env prev with
  | zero => simp [Fe.Link2.Events.reachesEmptyRet] at hreach
  | succ k ih =>
    unfold Fe.Link2.Events.reachesEmptyRet at hreach
    cases hblk : f.block? id with
    | none => simp [hblk] at hreach
    | some blk =>
      rw [hblk] at hreach
      cases hphis : blk.phis with
      | cons _ _ => simp [hphis] at hreach
      | nil =>
        cases hbody : blk.body with
        | cons _ _ => simp [hphis, hbody] at hreach
        | nil =>
          simp only [hphis, hbody, List.isEmpty_nil] at hreach
          cases hterm : blk.term with
          | base bt =>
            cases bt with
            | ret rs =>
              cases rs with
              | cons _ _ => simp [hterm] at hreach
              | nil =>
                cases hrun with
                | goto hb he hbM ht _ =>
                  rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
                | halt hb he hbM ht =>
                  rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
                | bodyHalt hb he hbM =>
                  rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM
                | ret hb he hbM ht =>
                  rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
                  subst ht; rfl
            | jump dest =>
              rw [hterm] at hreach
              cases hrun with
              | ret hb he hbM ht =>
                rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
              | halt hb he hbM ht =>
                rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
              | bodyHalt hb he hbM =>
                rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM
              | goto hb he hbM ht hr =>
                rw [hblk] at hb; cases hb; rw [hbody] at hbM; cases hbM; rw [hterm] at ht; simp [stepTerm] at ht
                subst ht
                exact ih hreach hr
            | _ => simp [hterm] at hreach
          | _ => simp [hterm] at hreach

/-- Lifting an `ExitsWith` of a callee body across a `.call` statement. -/
theorem steps_call_body_exits {P : Fe.IR.Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : Ethereum.ExecutionEnv}
    {fr : Fe.Sem.Frame} {blk : Fe.IR.Block} {sid : Nat} {vRes : Fe.IR.ValueId} {site : String}
    {callee : Fe.IR.FuncId} {args : Array Fe.IR.Operand} {argv : Array Fe.Sem.Value}
    {rest : List Fe.Sem.Frame} {s : Fe.Sem.InterpState} {w : World} {e : Fe.Exit World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : Fe.Sem.InterpM Fe.EVM.Env World (Array Fe.Sem.Value)))
    (hbody : (Fe.Link2.Events.bodyOf P callee).isSome = true)
    (hexit : ExitsWith P host I callee argv #[] ({ fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest) s w e) :
    ∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e := by
  have hfn' : ∃ fn owner proj dimpl res body, P.funcs[callee]? = some fn ∧
      fn.kind = .body owner proj dimpl res body := by
    unfold Fe.Link2.Events.bodyOf nBodyOf at hbody
    cases hfn : P.funcs[callee]? with
    | none => simp [hfn] at hbody
    | some fn =>
      rw [hfn] at hbody
      cases hfk : fn.kind <;> simp [hfk] at hbody
      exact ⟨fn, _, _, _, _, _, rfl, hfk⟩
  obtain ⟨fn, owner, proj, dimpl, res, body, hfn, hfk⟩ := hfn'
  have hstep1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [Fe.Sem.execStatement, Fe.Sem.statementWork, hfn, hfk, Fe.Sem.expectSome_some, pure_bind, hargs]
    rfl
  rcases hexit with hentExit | ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hstepE⟩
  · refine ⟨_, s, w, .single hstep1, ?_⟩
    unfold StepExits
    simp only [Fe.Sem.step, hat.block, Fe.Sem.expectSome_some, pure_bind, Fe.Sem.stepWork, map_eq_pure_bind,
      bind_assoc, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
      Fe.M.exec_bind, hentExit]
  · have hstep2 : StepTo P host I
        ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
        ⟨fr₀ :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s₀ w₀ := by
      unfold StepTo; unfold EnterOk at hent
      simp only [Fe.Sem.step, hat.block, Fe.Sem.expectSome_some, pure_bind, Fe.Sem.stepWork, map_eq_pure_bind,
        bind_assoc, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
        Fe.M.exec_bind, Fe.M.exec_pure, hent]
    exact ⟨m, s', w', .step hstep1 (.step hstep2 hsteps), hstepE⟩

/-- Parking a frame with empty borrows/sessions onto a `QuietB` stack stays `QuietB`. -/
theorem quietB_park_simple {fr : Fe.Sem.Frame} {blk : Fe.IR.Block} {st : Fe.IR.Statement}
    {rest : List Fe.Sem.Frame} {v : Fe.IR.ValueId}
    (hat : AtStmt fr blk st) (hb : fr.borrows = #[]) (hs : fr.sessions = #[]) (hq : QuietB rest) :
    QuietB ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨rfl, ?_, by simp [hat.block]⟩
    cases fr
    simp_all [Fe.Sem.frameCopies, Fe.Sem.workCopies, Fe.Sem.sessionsCopies]
  · exact hq c hc

/-- A cell-free `ValRel` does not depend on `W.frozen`, `W.req0`, or `W.spent`. -/
theorem ValRel.cellFree_frozen {G G' : W} {s : Fe.Sem.InterpState}
    (hh : G'.heap = G.heap) (hwr : G'.written = G.written) (c : Class) :
    c.cellFree = true → ∀ {x : Fe.Sem.Value} {h : Option Val}, ValRel G s c x h → ValRel G' s c x h := by
  refine Class.rec
    (motive_1 := fun c => c.cellFree = true → ∀ {x : Fe.Sem.Value} {h : Option Val}, ValRel G s c x h → ValRel G' s c x h)
    (motive_2 := fun cs => Fields.cellFree cs = true → ∀ (xs : List Fe.Sem.Value) (hs_ : List Val),
      FieldsRel G s cs xs hs_ → FieldsRel G' s cs xs hs_)
    (motive_3 := fun vs => Variants.cellFree vs = true → ∀ (tag : Nat) (xs : List Fe.Sem.Value) (hs_ : List Val),
      VariantsRel G s vs tag xs hs_ → VariantsRel G' s vs tag xs hs_)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c
  case enum =>
    intro vs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs_ =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih hc tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil => intro _ _ _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ hc tag xs hs_ hr
    simp only [Variants.cellFree, Bool.and_eq_true] at hc
    cases tag with
    | zero => exact ih₁ hc.1 xs hs_ hr
    | succ k => exact ih₂ hc.2 k xs hs_ hr
  case agg =>
    intro cs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with | agg hs_ => exact ih hc _ _ hr | _ => exact hr
      | _ => cases v <;> exact hr
  case snap => intro _ _ hc; simp [Class.cellFree] at hc
  case obj => intro _ _ hc; simp [Class.cellFree] at hc
  case memWord =>
    intro _ x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | int n => cases v <;> exact hr
      | ptr n => cases v with | ptr blk o => simp only [ValRel, hh]; exact hr | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro _ x h hr
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | agg xs => cases v with
        | agg hs_ =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, h1, h2, hh ▸ h3, h4, h5, h6, h7, h8, h9, h10,
            fun i hi => by obtain ⟨lo, hi', hm, hlo, hhi⟩ := h11 i hi; exact ⟨lo, hi', hwr ▸ hm, hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil => intro _ xs hs_ hr; cases xs <;> cases hs_ <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ hc xs hs_ hr
    simp only [Fields.cellFree, Bool.and_eq_true] at hc
    cases xs <;> cases hs_
    case cons.cons => exact ⟨ih₁ hc.1 hr.1, ih₂ hc.2 _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none =>
      cases x with
      | ref r =>
        cases r with
        | host _ _ l => cases l <;> exact hr
        | _ => exact hr
      | _ => exact hr
    | some v =>
      cases x with
      | ref r =>
        cases r with
        | host _ _ l => cases l <;> cases v <;> exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr

/-- Entering a callee with arbitrary `frozen'` preserves `StRel`. -/
theorem StRel.forCallFrozen {G : W} {s : Fe.Sem.InterpState} {w : World} {st : State}
    (frozen' : List Nat) (h : StRel G s w st) : StRel (G.forCall frozen' st.heapReq) s w st :=
  { world := h.world
    objs :=
      { inj := h.objs.inj
        cellFree := h.objs.cellFree
        tyMatch := h.objs.tyMatch
        frags := h.objs.frags
        block := h.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
          refine ⟨x, hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld,
              ValRel.cellFree_frozen (G := G) (G' := G.forCall frozen' st.heapReq) rfl rfl _ (h.objs.cellFree e he) hvr⟩ }
    heap := ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes, h.heap.size, h.heap.memGe, h.heap.memLt⟩
    writtenLt := h.writtenLt
    objWritten := h.objWritten
    req := by simp [W.forCall]
    sum := h.sum }

/-- Restoring caller world `G` after a callee returns in `G_out` (with arbitrary `frozen`) preserves `StRel`. -/
theorem StRel.afterCallFrozen {G G_out : W} {s s' : Fe.Sem.InterpState} {w w' : World} {st st' : State}
    (h : StRel G s w st) (h_out : StRel G_out s' w' st') (hreq0 : G_out.req0 = st.heapReq) :
    StRel (G.afterCall G_out) s' w' st' :=
  { world := h_out.world
    objs :=
      { inj := h_out.objs.inj
        cellFree := h_out.objs.cellFree
        tyMatch := h_out.objs.tyMatch
        frags := h_out.objs.frags
        block := h_out.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h_out.objs.cell e he
          refine ⟨x, hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld,
              ValRel.cellFree_frozen (G := G_out) (G' := G.afterCall G_out) rfl rfl _ (h_out.objs.cellFree e he) hvr⟩ }
    heap := ⟨h_out.heap.block, h_out.heap.inj, h_out.heap.disj, h_out.heap.inMem, h_out.heap.bytes, h_out.heap.size, h_out.heap.memGe, h_out.heap.memLt⟩
    writtenLt := h_out.writtenLt
    objWritten := h_out.objWritten
    req := by
      have h1 := h_out.req
      have h2 := h.req
      simp only [W.afterCall]
      omega
    sum := h_out.sum }

/-- `G ≤ G.afterCall G_out` whenever `G.forCall frozen' req0' ≤ G_out`. -/
theorem W.le_afterCall {G G_out : W} {frozen' : List Nat} {req0' : Nat}
    (h : G.forCall frozen' req0' ≤ G_out) : G ≤ G.afterCall G_out :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, rfl, Nat.le_add_right _ _, h.2.2.2.2.2.2⟩

end Fe.Link2
