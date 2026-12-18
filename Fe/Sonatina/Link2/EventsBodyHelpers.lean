import Fe.Sonatina.Link2.EventsEncode4
import Fe.Sonatina.Link2.EventsLog

/-!
# Link 2 M4: `Event::emit` Helper Proofs

Modular soundness proofs for the `Event::emit` sub-components:
- N-IR step lemmas (`steps_makeView_capTarget`, `steps_call_proj_yield`, `steps_end_session`,
  `steps_drop_root0_call`, `step_call_builtin_ok`, `step_call_builtin_exit`)
- `enterEventEmit` (entry of `Event::emit` with `param 0` event struct, `param 1` erased `&mut Evm`
  capability, and `1 + k` local-slot roots)
- `asTopicStruct1_sound` (`<Address as TopicValue>::as_topic`)
- `memBufferSpanRef_sound` (`MemBuffer::span#ref` projection session)
- `logK_sound` (`<Evm as Log>::log0..log4` for both `I.perm = true` and `I.perm = false`)
- `reachesEmptyRet_exec` (trailing U empty-jump return chain)
-/

namespace Fe.Link2.Events

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HModule HSection HFunc HBlock HStmt HInst HTerm HEnv FOut BOut IRes TRes
  ExecFunc ExecBlocks ExecBody stepInst stepTerm bindVals evalOp MByte heapBudget)
open Fe.Link2

/-! ## Section 1: N-IR Step & Entry Helpers -/

private theorem fout_ret_inj {a c : List Fe.Sonatina.H.Val} {b d : Fe.Sonatina.H.State}
    (h : FOut.ret a b = FOut.ret c d) : a = c ∧ b = d := by
  cases h; exact ⟨rfl, rfl⟩

private theorem placeBase_eq_capTarget {pb : PlaceBase} {v : ValueId}
    (h : (pb == PlaceBase.capabilityTarget v) = true) : pb = PlaceBase.capabilityTarget v := by
  cases pb with
  | capabilityTarget w =>
    have hw : (w == v) = true := h
    rw [beq_iff_eq.mp hw]
  | _ => cases h

private theorem step_beq_field {s : Fe.IR.Step} {idx : Nat}
    (h : (s == Fe.IR.Step.field idx) = true) : s = .field idx := by
  cases s with
  | field j =>
    have hj : (j == idx) = true := h
    rw [beq_iff_eq.mp hj]
  | variantField _ _ => cases h
  | index _ => cases h
  | entry _ => cases h

private theorem stepArray_eq_field {steps : Array Fe.IR.Step} {idx : Nat}
    (h : (steps == #[.field idx]) = true) : steps = #[.field idx] := by
  rcases steps with ⟨l⟩
  rcases l with _ | ⟨s0, _ | _⟩
  · cases h
  · have hs0 : (s0 == Fe.IR.Step.field idx) = true := by
      simpa [BEq.beq, Array.isEqv, Array.isEqvAux] using h
    rw [step_beq_field hs0]
  · cases h

private theorem builtin_beq_eq {a b : Builtin} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem frame_setVal_work_succ (fr : Frame) (w : List Item) (v : ValueId) (val : Value) :
    ({ fr with work := w }.setVal v val).succ = (fr.setVal v val).succ := rfl

private theorem frame_work_succ (fr : Frame) (w : List Item) :
    { fr with work := w }.succ = fr.succ := rfl

theorem steps_makeView_capTarget {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v car : ValueId}
    {ty innerTy : TypeId} {ck : Fe.IR.CapabilityKind} {cinfo : Fe.IR.TypeInfo}
    {acc : Fe.IR.ViewAccess} {c : Nat} {vi : Fe.IR.ValueInfo}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.capabilityTarget car, #[], ty⟩ acc)⟩)
    (hvi : fr.body.values[car]? = some vi)
    (hcinfo : P.types[vi.ty]? = some cinfo)
    (hck : cinfo.kind = .capability ck innerTy)
    (hcar : fr.env[car]? = some (some (.ref (.cell c []))))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  have hcarTy : (fr.valueTy car : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) innerTy [] (.borrow v ty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hcarTy, selectAccess,
      typeInfo, hcinfo, hck, expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) innerTy [] (.borrow v ty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, wholeRef,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := [.define v (.ref (.cell c []))] }) (by simpa using hv),
      next_eq (fr := ({ fr with work := [.define v (.ref (.cell c []))] }).setVal v (.ref (.cell c [])))
        hat.flags hat.block hat.stmt,
      frame_setVal_work_succ, StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

theorem steps_call_proj_yield {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {vRes : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {fr0 caller' : Frame} {rest : List Frame} {s s0 s1 : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hbody : (nBodyOf P callee).isSome = true)
    (hent : EnterOk P host I callee argv #[] s w fr0 s0 w)
    (hsteps : Steps P host I ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w
      ⟨caller' :: rest⟩ s1 w) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨caller' :: rest⟩ s1 w := by
  unfold nBodyOf at hbody
  cases hfn' : P.funcs[callee]? with
  | none => simp [hfn'] at hbody
  | some fn =>
  rw [hfn'] at hbody
  cases hfk : fn.kind with
  | intrinsic _ _ _ _ => simp [hfk] at hbody
  | body ow pr dr res b =>
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, hargs, hfn', hfk, expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
      ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    have hE := hent; unfold EnterOk at hE
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hE]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 hsteps)

theorem steps_end_session {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr suspended : Frame} {blk : Block} {sid : Nat} {acc : ValueId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .«end» acc⟩)
    (hsess : fr.sessions = #[(acc, suspended, #[])])
    (hslide : Steps P host I
      ⟨suspended :: { fr with sessions := #[], pending := some ⟨.slide, #[]⟩ } :: rest⟩ s w
      ⟨{ fr with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s w) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨{ fr with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s w := by
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨suspended :: { fr with sessions := #[], pending := some ⟨.slide, #[]⟩ } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    have hfilt : (#[(acc, suspended, (#[] : Array Fe.Sem.LaneCopy))]).filter (·.1 != acc) = #[] := by
      simp [Array.filter]
    simp only [execStatement, statementWork, hsess, Array.find?_singleton, beq_self_eq_true,
      ↓reduceIte, hfilt]
    rfl
  exact .step hs1 hslide

theorem steps_drop_root0_call {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {ty : TypeId} {ti : Fe.IR.TypeInfo}
    {d : Fe.IR.Drops} {dr : Fe.IR.StatementDrops} {pt : Fe.IR.DropPart}
    {rt : Fe.IR.RootInfo} {name : Option String} {c : Nat} {gDrop : FuncId} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.place ⟨.root 0, #[], ty⟩)⟩)
    (hd : fr.body.drops = some d)
    (hdr : d.drops.find? (·.statement == sid) = some dr)
    (hpts : dr.parts.toList = [pt])
    (hptFl : pt.flags = #[]) (hptPth : pt.path = #[])
    (hrt : fr.body.roots[0]? = some rt) (hrtKind : rt.kind = .localSlot name)
    (hrc : fr.roots[0]? = some (some (.cell c [])))
    (hti : P.types[ty]? = some ti) (hglue : ti.dropGlue = true) (himpl : ti.dropImpl = some gDrop)
    (hcell : s.cells[c]? = some (some val))
    (hpend : fr.pending = none)
    (hbodyD : (nBodyOf P gDrop).isSome = true)
    (hdrop : ∀ r', ReturnsTo P (specHost regionLen creations) I gDrop #[val] #[] r' s w unitValue s w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  let pl : Fe.IR.Place := ⟨.root 0, #[], ty⟩
  have hnotOwn : (fr.body.roots[0]?.map (·.kind) == some (.paramPlace 0)) = false := by
    simp only [hrt, Option.map_some, hrtKind]; rfl
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat]
    simp only [execStatement, statementWork, hd, hdr, hpts, expectSome_some, map_pure, pure_bind, pl,
      hnotOwn, Bool.false_and, Array.isEmpty_empty, Bool.true_and,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hallNil : (#[] : Array Nat).allM (fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]?) =
      (pure true : InterpM Fe.EVM.Env World Bool) := by
    simp [Array.allM]
  have hs2 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      hptFl, hptPth, Array.toList_empty, Array.isEmpty_empty, Bool.false_and,
      hallNil, List.map_nil, List.length_nil, List.range_zero, List.zip_nil_left,
      List.filterMapM_nil, partTy, ↓reduceIte,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      List.cons_append, List.nil_append]
    rfl
  have hs3 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs4 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, typeInfo, hti, hglue, himpl,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, readForDrop, placeBase, pl,
      hrt, hrc, List.nil_append,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, List.cons_append]
    rfl
  have hgetS : (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run s = pure (s, s) := rfl
  have hs5 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, readCell, afterDropRead,
      StateT.run_bind, StateT.run_pure, StateT.run_map, hgetS,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_map,
      Fe.M.exec_bind, Fe.M.exec_map,
      hcell, Value.get, List.cons_append, List.nil_append]
    rfl
  let callerPend : Frame := { fr with work := [.dropped, .dropParts (.place pl) ty [] false, .finish], pending := some ⟨.item, #[]⟩ }
  obtain ⟨frD0, sD0, wD0, frDR, hentD, hstepsD, hretD⟩ := hdrop (callerPend :: rest)
  have hfuncD : ∃ fnD, P.funcs[gDrop]? = some fnD ∧ ∃ ow pr dr res bD, fnD.kind = .body ow pr dr res bD := by
    unfold nBodyOf at hbodyD
    cases hfD : P.funcs[gDrop]? with
    | none => simp [hfD] at hbodyD
    | some fnD =>
      rw [hfD] at hbodyD
      cases hkD : fnD.kind with
      | intrinsic _ _ _ _ => simp [hkD] at hbodyD
      | body ow pr dr res bD => exact ⟨fnD, rfl, ow, pr, dr, res, bD, hkD⟩
  obtain ⟨fnD, hfD, owD, prD, drD, resD, bD, hkD⟩ := hfuncD
  have hs6 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨frD0 :: callerPend :: rest⟩ sD0 wD0 := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfD, hkD]
    have hE := hentD; unfold EnterOk at hE
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hE]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hfrPend : { callerPend with pending := none, work := [.dropParts (.place pl) ty [] false, .finish] } =
      { fr with work := [.dropParts (.place pl) ty [] false, .finish] } := by
    cases fr; simp only [callerPend] at *; subst hpend; rfl
  have hs7 : StepTo P (specHost regionLen creations) I
      ⟨frDR :: callerPend :: rest⟩ s w
      ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
    unfold StepTo
    obtain ⟨hwR, hsesR, hborR, hflR, blkR, retR, hblkR, hstR, htermR, hrvR⟩ := hretD
    simp only [Sem.step, hblkR, hstR, hwR, expectSome_some, pure_bind,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    have hfl' := hflR s
    rw [hfl']
    simp only [Fe.M.exec_pure, execTerminator, htermR]
    cases retR with
    | none =>
      simp only [hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        callerPend, deliver, List.nil_append, pure_bind,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      exact congrArg (fun x => some (Except.ok (Except.ok (Sum.inl (Machine.mk (x :: rest)), s), w))) hfrPend
    | some op =>
      simp only [RetVal] at hrvR
      simp only [Frame.value, hrvR, hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, callerPend, deliver, List.nil_append, pure_bind,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      exact congrArg (fun x => some (Except.ok (Except.ok (Sum.inl (Machine.mk (x :: rest)), s), w))) hfrPend
  have hs8 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    rfl
  have hs9 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.finish] } :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt, frame_work_succ,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (Steps.trans hstepsD (.step hs7 (.step hs8 (.step hs9 (.refl _ _ _))))))))))

/-- Calling a body function that exits propagates `ExitsWith` to the caller. -/
theorem steps_call_body_exit {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {vRes : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hbody : (nBodyOf P callee).isSome = true)
    (hexit : ExitsWith P host I callee argv #[] ({ fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest) s w e) :
    ∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e := by
  unfold nBodyOf at hbody
  cases hfn' : P.funcs[callee]? with
  | none => simp [hfn'] at hbody
  | some fn =>
  rw [hfn'] at hbody
  cases hfk : fn.kind with
  | intrinsic _ _ _ _ => simp [hfk] at hbody
  | body ow pr dr res b =>
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, hargs, hfn', hfk, expectSome_some, pure_bind]
    rfl
  rcases hexit with hentErr | ⟨fr0, s0, w0, m, s', w', hent, hsteps, hex⟩
  · refine ⟨⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩, s, w, .single hs1, ?_⟩
    unfold StepExits
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hentErr]
  · have hs2 : StepTo P host I ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
        ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w0 := by
      unfold StepTo
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
      have hE := hent; unfold EnterOk at hE
      simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
      rw [hE]
      simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      rfl
    exact ⟨m, s', w', .step hs1 (.step hs2 hsteps), hex⟩

/-- 1-step intrinsic call that succeeds with `(val, s', w')`. -/
theorem step_call_log_ok {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {fn : Fe.IR.Func} {bi : Builtin} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId}
    {val : Value} {rest : List Frame} {s s' : InterpState} {w w' : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hfn : P.funcs[callee]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin bi) ps res ta)
    (hbi : bi = .Log0 ∨ bi = .Log1 ∨ bi = .Log2 ∨ bi = .Log3 ∨ bi = .Log4)
    (hsc : ∃ ps', ((scalarArgs P host false ps argv).run s).run = pure (.ok ((ps', argv), s)))
    (hint : (((intrinsic P host (.builtin bi) ps res ta argv).run s).run).exec I w = some (.ok (.ok (val, s'), w')))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s' w' := by
  obtain ⟨ps', hsc⟩ := hsc
  unfold StepTo; rw [step_atStmt P host hat]
  rcases hbi with rfl | rfl | rfl | rfl | rfl <;> (
    simp only [execStatement, statementWork, hargs, hfn, hfk, expectSome_some, pure_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    rw [hsc]
    simp only [Fe.M.exec_pure, Fe.M.exec_bind]
    rw [hint]
    simp only [define_eq (fr := fr) hv, next_eq (fr := fr.setVal v val) hat.flags hat.block hat.stmt,
      Fe.M.exec_bind,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl)

/-- 1-step `Log0..Log4` intrinsic call that exits with `e`. -/
theorem step_call_log_exit {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {fn : Fe.IR.Func} {bi : Builtin} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId}
    {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hfn : P.funcs[callee]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin bi) ps res ta)
    (hbi : bi = .Log0 ∨ bi = .Log1 ∨ bi = .Log2 ∨ bi = .Log3 ∨ bi = .Log4)
    (hsc : ∃ ps', ((scalarArgs P host false ps argv).run s).run = pure (.ok ((ps', argv), s)))
    (hint : (((intrinsic P host (.builtin bi) ps res ta argv).run s).run).exec I w = some (.error e)) :
    StepExits P host I ⟨fr :: rest⟩ s w e := by
  obtain ⟨ps', hsc⟩ := hsc
  unfold StepExits
  rw [step_atStmt P host hat]
  rcases hbi with rfl | rfl | rfl | rfl | rfl <;> (
    simp only [execStatement, statementWork, hargs, hfn, hfk, expectSome_some, pure_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    rw [hsc]
    simp only [Fe.M.exec_pure, Fe.M.exec_bind]
    rw [hint])

/-! ## Section 2: Pushing `localSlot` Roots & `enterEventEmit` -/

def pushLocalSlots (s : InterpState) : List RootInfo → InterpState
  | [] => s
  | r :: rs => pushLocalSlots { s with cells := s.cells.push none, tys := s.tys.push r.ty } rs

theorem pushLocalSlots_size (s : InterpState) (rs : List RootInfo) :
    (pushLocalSlots s rs).cells.size = s.cells.size + rs.length := by
  induction rs generalizing s with
  | nil => simp [pushLocalSlots]
  | cons r rs ih => simp [pushLocalSlots, ih]; omega

theorem pushLocalSlots_get?_lt (s : InterpState) (rs : List RootInfo) {i : Nat} (hi : i < s.cells.size) :
    (pushLocalSlots s rs).cells[i]? = s.cells[i]? := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [pushLocalSlots]
    rw [ih { s with cells := s.cells.push none, tys := s.tys.push r.ty } (by simp; omega)]
    simp [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

theorem pushLocalSlots_get?_new (s : InterpState) (rs : List RootInfo) {j : Nat} (hj : j < rs.length) :
    (pushLocalSlots s rs).cells[s.cells.size + j]? = some none := by
  induction rs generalizing s j with
  | nil => cases hj
  | cons r rs ih =>
    simp only [pushLocalSlots]
    cases j with
    | zero =>
      rw [Nat.add_zero, pushLocalSlots_get?_lt _ rs (by simp)]
      simp
    | succ j' =>
      have h1 : s.cells.size + (j' + 1) = (s.cells.push none).size + j' := by simp; omega
      rw [h1]
      exact ih _ (by simp at hj; omega)

theorem pushLocalSlots_keep (s : InterpState) (rs : List RootInfo) :
    CellsKeep s.cells.size s (pushLocalSlots s rs) := by
  refine ⟨by rw [pushLocalSlots_size]; omega, fun i hi _ => pushLocalSlots_get?_lt s rs hi,
    fun _ heo _ => by simp at heo, fun i hi x hx => ⟨x, by rw [pushLocalSlots_get?_lt s rs hi]; exact hx⟩⟩

private theorem mapM_localSlots_list {P : Program} {_host : Fe.Host.Host Fe.EVM.Env World}
    {effects : Array (Nat × Ref)} (s : InterpState) (rs : List RootInfo)
    (hloc : rs.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true) :
    ((rs.mapM fun root => (match root.kind with
      | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell root.ty none
      | .provider binding =>
        match binding.source with
        | .usesParam _ | .contractField _ =>
          some <$> expectSome s!"no effect" ((effects.find? (·.1 == binding.provider)).map (·.2))
        | .rootProvider =>
          match effects.find? (·.1 == binding.provider) with
          | some (_, r) => pure (some r)
          | none => do
              let ev ← emptyValue P (P.types.size + 1) root.ty
              some <$> (Ref.cell · []) <$> newCell root.ty (some ev)
      | .temporary _ | .capabilityRepresentation _ => pure none : InterpM Fe.EVM.Env World (Option Ref))).run s).run =
      pure (.ok ((List.range rs.length).map (fun j => some (.cell (s.cells.size + j) [])), pushLocalSlots s rs)) := by
  induction rs generalizing s with
  | nil => simp [pushLocalSlots]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hloc
    obtain ⟨hr, hrs⟩ := hloc
    cases hk : r.kind with
    | localSlot name =>
      have hnc : ((newCell r.ty none : InterpM Fe.EVM.Env World Nat).run s).run =
          pure (.ok (s.cells.size, { s with cells := s.cells.push none, tys := s.tys.push r.ty })) := rfl
      have hih := ih { s with cells := s.cells.push none, tys := s.tys.push r.ty } hrs
      simp only [List.mapM_cons, hk, StateT.run_bind, ExceptT.run_bind, StateT.run_map, ExceptT.run_map,
        hnc, Except.map, pure_bind, map_pure, hih]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        pushLocalSlots, Array.size_push]
      have h0 : s.cells.size = s.cells.size + 0 := (Nat.add_zero _).symm
      have h1 : List.map (fun j => some (Ref.cell (s.cells.size + 1 + j) [])) (List.range rs.length) =
          List.map ((fun j => some (Ref.cell (s.cells.size + j) [])) ∘ Nat.succ) (List.range rs.length) := by
        apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
      rw [h1, ← h0]; rfl
    | _ => rw [hk] at hr; cases hr

/-- Materialize a `PlainErasedArg` into a capability type: produces a `plainRef` and pushes at most 1 cell. -/
theorem materialize_plainErased {P : Program} {ty : TypeId} {arg : Value} {s : InterpState}
    (hty : P.types[ty]?.isSome = true) (hcap : capTy P ty = true) (hpe : PlainErasedArg arg) :
    ∃ (ref : Ref) (s' : InterpState),
      plainRef ref = true ∧
      CellsKeep s.cells.size s s' ∧
      ((materialize P ty arg : InterpM Fe.EVM.Env World Value).run s).run = pure (.ok (.ref ref, s')) := by
  unfold capTy at hcap
  cases hti : P.types[ty]? with
  | none => simp [hti] at hty
  | some ti =>
    rw [hti] at hcap
    cases htk : ti.kind with
    | capability ck target =>
      have hrefl : CellsKeep s.cells.size s s :=
        ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ h _ => by simp at h, fun _ _ x hx => ⟨x, hx⟩⟩
      have hnonRef : ∀ v : Value, (¬∃ r, v = .ref r) →
          ((materialize P ty v : InterpM Fe.EVM.Env World Value).run s).run =
            pure (.ok (.ref (.cell s.cells.size []), { s with cells := s.cells.push (some v), tys := s.tys.push target })) := by
        intro v hnr
        have hnc : ∀ w : Value, ((newCell target (some w) : InterpM Fe.EVM.Env World Nat).run s).run =
            pure (.ok (s.cells.size, { s with cells := s.cells.push (some w), tys := s.tys.push target })) := fun _ => rfl
        cases v with
        | ref r => exact False.elim (hnr ⟨r, rfl⟩)
        | _ =>
          simp only [materialize, typeInfo, hti, htk, expectSome_some, pure_bind]
          rfl
      cases arg with
      | ref r =>
        have hpr := hpe r rfl
        refine ⟨r, s, hpr, hrefl, ?_⟩
        simp [materialize, typeInfo, hti, htk, expectSome_some]
      | _ =>
        exact ⟨.cell s.cells.size [], { s with cells := s.cells.push (some _), tys := s.tys.push target },
          rfl, cellsKeep_push s (Nat.le_refl _) {} _ _, hnonRef _ (by rintro ⟨_, h⟩; cases h)⟩
    | _ => simp [htk] at hcap

/-- Entering `Event::emit` (`param 0 -> value 0` non-cap, `param 1 -> value 1` erased cap, all roots `localSlot`). -/
theorem enterEventEmit {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 arg1 : Value} {effects : Array (Nat × Ref)}
    {s : InterpState} {w : World} {in0 in1 : Fe.IR.Input} {vi0 vi1 : ValueInfo}
    (hfn : bodyOf P fid = some b)
    (hent0 : b.entry = 0) (hp : b.paramCount = 2) (hvsz : 2 ≤ b.values.size)
    (hins : b.inputs = #[in0, in1])
    (hi0 : (match in0.input with | .param 0 _ false => true | _ => false) = true) (ht0 : in0.target = .value 0)
    (hi1 : (match in1.input with | .param 1 _ false => true | _ => false) = true) (ht1 : in1.target = .value 1)
    (hvi0 : b.values[0]? = some vi0) (hvi1 : b.values[1]? = some vi1)
    (hty0 : P.types[vi0.ty]?.isSome = true) (hnc0 : capTy P vi0.ty = false)
    (hty1 : P.types[vi1.ty]?.isSome = true) (hc1 : capTy P vi1.ty = true)
    (hloc : b.roots.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true)
    (hfl : NoFlags b)
    (hpe1 : PlainErasedArg arg1) :
    ∃ (ref1 : Ref) (s1 : InterpState),
      plainRef ref1 = true ∧
      CellsKeep s.cells.size s s1 ∧
      (∀ r < b.roots.size, s1.cells[s.cells.size + r]? = some none) ∧
      let rootsArr : Array (Option Ref) := ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
      let fr0 : Frame :=
        (({ func := fid, body := b, block := 0, stmt := 0,
            env := Array.replicate b.values.size none, roots := rootsArr,
            borrows := #[], pending := none, sessions := #[],
            flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 v0).setVal 1 (.ref ref1)
      EnterOk P host I fid #[v0, arg1] effects s w fr0 s1 w := by
  have hnb := hfn; unfold bodyOf nBodyOf at hnb
  cases hfunc : P.funcs[fid]? with
  | none => simp [hfunc] at hnb
  | some func =>
    rw [hfunc] at hnb
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hnb
    | body owner proj dimpl res body' =>
      simp [hfk] at hnb; subst body'
      have hlocL : b.roots.toList.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true := by
        simpa [Array.all_eq_true, List.all_eq_true] using hloc
      let sR := pushLocalSlots s b.roots.toList
      have hsR_keep : CellsKeep s.cells.size s sR := pushLocalSlots_keep s b.roots.toList
      obtain ⟨ref1, s1, hpr1, hs1_keep, hmat1⟩ :=
        materialize_plainErased (P := P) (ty := vi1.ty) (arg := arg1) (s := sR) hty1 hc1 hpe1
      have hs1_sz : sR.cells.size = s.cells.size + b.roots.size := by
        simpa [sR] using pushLocalSlots_size s b.roots.toList
      have hkeepAll : CellsKeep s.cells.size s s1 := by
        refine ⟨by have := hs1_keep.1; omega, fun i hi hcond => ?_, fun _ heo _ => by simp at heo, fun i hi x hx => ?_⟩
        · rw [hs1_keep.2.1 i (by omega) hcond, hsR_keep.2.1 i hi hcond]
        · obtain ⟨x1, hx1⟩ := hsR_keep.2.2.2 i hi x hx
          exact hs1_keep.2.2.2 i (by omega) x1 hx1
      have hrootsNone : ∀ r < b.roots.size, s1.cells[s.cells.size + r]? = some none := by
        intro r hr
        have hlt : s.cells.size + r < sR.cells.size := by omega
        rw [hs1_keep.2.1 (s.cells.size + r) hlt (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
        exact pushLocalSlots_get?_new s b.roots.toList (by simpa using hr)
      refine ⟨ref1, s1, hpr1, hkeepAll, hrootsNone, ?_⟩
      let rootsArr : Array (Option Ref) := ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
      let fr0 : Frame :=
        (({ func := fid, body := b, block := 0, stmt := 0,
            env := Array.replicate b.values.size none, roots := rootsArr,
            borrows := #[], pending := none, sessions := #[],
            flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 v0).setVal 1 (.ref ref1)
      change EnterOk P host I fid #[v0, arg1] effects s w fr0 s1 w
      have hsz2 : (#[v0, arg1] : Array Value).size = 2 := rfl
      have ha0 : (#[v0, arg1] : Array Value)[0]? = some v0 := rfl
      have ha1 : (#[v0, arg1] : Array Value)[1]? = some arg1 := rfl
      unfold EnterOk enter
      simp only [hfunc, hfk, hp, hsz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        expectSome_some, pure_bind]
      have hmapAny : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
          (∀ rt : RootInfo, ∀ nm, rt.kind = .localSlot nm → f rt = some <$> (Ref.cell · []) <$> newCell rt.ty none) →
          ((b.roots.mapM f).run s).run = pure (.ok (rootsArr, sR)) := by
        intro f hf
        rw [Array.mapM_eq_mapM_toList, StateT.run_map, ExceptT.run_map]
        have heqF : ∀ (rl : List RootInfo),
            rl.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true →
            rl.mapM f = rl.mapM (fun root => (match root.kind with
              | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell root.ty none
              | .provider binding =>
                match binding.source with
                | .usesParam _ | .contractField _ =>
                  some <$> expectSome s!"no effect" ((effects.find? (·.1 == binding.provider)).map (·.2))
                | .rootProvider =>
                  match effects.find? (·.1 == binding.provider) with
                  | some (_, r) => pure (some r)
                  | none => do
                    let ev ← emptyValue P (P.types.size + 1) root.ty
                    some <$> (Ref.cell · []) <$> newCell root.ty (some ev)
              | .temporary _ | .capabilityRepresentation _ => pure none : InterpM Fe.EVM.Env World (Option Ref))) := by
          intro rl; induction rl with
          | nil => intro _; rfl
          | cons rt rts ih =>
            intro hrl; simp only [List.all_cons, Bool.and_eq_true] at hrl
            cases hk : rt.kind with
            | localSlot nm => simp [List.mapM_cons, hk, hf rt nm hk, ih hrl.2]
            | _ => rw [hk] at hrl; cases hrl.1
        rw [heqF b.roots.toList hlocL, mapM_localSlots_list (P := P) (_host := host) (effects := effects) s b.roots.toList hlocL]
        simp [rootsArr, sR, Except.map]
      let frInit : Frame :=
        { func := fid, body := b, block := 0, stmt := 0,
          env := Array.replicate b.values.size none, roots := rootsArr,
          borrows := #[], pending := none, sessions := #[],
          flags := (b.drops.map (·.flags)).getD #[] }
      have hflInit : (({ func := fid, body := b, block := 0, stmt := 0, env := Array.replicate b.values.size none, roots := rootsArr, borrows := #[], pending := none, sessions := #[], flags := (b.drops.map (·.flags)).getD #[] } : Frame).applyFlags (.blockStart 0) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) hfl _
      have hmat0 : (materialize P vi0.ty v0 : InterpM Fe.EVM.Env World Value) = pure v0 :=
        materialize_nonCap hty0 hnc0
      have hdef0 : (frInit.define 0 v0 : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 v0) :=
        define_eq (fr := frInit) (by show 0 < (Array.replicate b.values.size (none : Option Value)).size; simp; omega)
      have hdef1 : ((frInit.setVal 0 v0).define 1 (.ref ref1) : InterpM Fe.EVM.Env World Frame) =
          pure ((frInit.setVal 0 v0).setVal 1 (.ref ref1)) :=
        define_eq (fr := frInit.setVal 0 v0) (by show 1 < ((Array.replicate b.values.size (none : Option Value)).setIfInBounds 0 (some v0)).size; simp; omega)
      have hi0k : ∃ sp0, in0.input = .param 0 sp0 false := by
        cases h : in0.input with
        | param idx sp sc =>
          rw [h] at hi0
          cases idx with
          | zero => cases sc with | false => exact ⟨sp, rfl⟩ | true => cases hi0
          | succ _ => cases hi0
        | effect _ => rw [h] at hi0; cases hi0
      have hi1k : ∃ sp1, in1.input = .param 1 sp1 false := by
        cases h : in1.input with
        | param idx sp sc =>
          rw [h] at hi1
          cases idx with
          | zero => cases hi1
          | succ n =>
            cases n with
            | zero => cases sc with | false => exact ⟨sp, rfl⟩ | true => cases hi1
            | succ _ => cases hi1
        | effect _ => rw [h] at hi1; cases hi1
      obtain ⟨sp0, hsp0⟩ := hi0k
      obtain ⟨sp1, hsp1⟩ := hi1k
      simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      rw [hmapAny _ (fun rt nm hk => by simp [hk])]
      simp only [Fe.M.exec_pure, hent0, hflInit, StateT.run_pure, ExceptT.run_pure, pure_bind, hins]
      rw [← Array.foldlM_toList]
      have hfrInitB : frInit.body = b := rfl
      simp only [List.foldlM_cons, List.foldlM_nil,
        ht0, ht1, hsp0, hsp1, Frame.valueTy, hfrInitB, hvi0, expectSome_some, map_pure, pure_bind,
        ha0, ha1]
      rcases v0 with _ | _ | _ | _ | _ | _ | r0 | _
      all_goals try (rcases r0 with _ | ⟨sp0', _, _⟩ | _)
      all_goals try cases sp0'
      all_goals (
        simp only [hmat0, pure_bind, hdef0, Frame.setVal_body, hfrInitB, hvi1, expectSome_some, map_pure]
        rcases arg1 with _ | _ | _ | _ | _ | _ | r1 | _
        all_goals try (rcases r1 with _ | ⟨sp1', _, _⟩ | _)
        all_goals try cases sp1'
        all_goals (
          simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
          rw [hmat1]
          simp only [Fe.M.exec_pure, hdef1, StateT.run_pure, ExceptT.run_pure]
          rfl))

private theorem isCapViewStruct_elim {P : Program} {ty : TypeId} {n : Nat}
    (h : isCapViewStruct P ty n = true) :
    ∃ ci sty si fts, P.types[ty]? = some ci ∧ ci.kind = .capability .view sty ∧
      P.types[sty]? = some si ∧ fieldTys si = some fts ∧ fts.size = n := by
  unfold isCapViewStruct at h
  cases hci : P.types[ty]? with
  | none => simp [hci] at h
  | some ci =>
    rw [hci] at h; dsimp only at h
    cases hck : ci.kind with
    | capability ck sty =>
      rw [hck] at h
      cases ck with
      | view =>
        dsimp only at h
        cases hsi : P.types[sty]? with
        | none => simp [hsi] at h
        | some si =>
          rw [hsi] at h; dsimp only at h
          cases hsk : si.kind with
          | «struct» fs =>
            rw [hsk] at h; simp only [beq_iff_eq] at h
            exact ⟨ci, sty, si, fs.map (·.ty), by simp, hck, hsi, by simp [fieldTys, hsk], by simp [h]⟩
          | tuple fs =>
            rw [hsk] at h; simp only [beq_iff_eq] at h
            exact ⟨ci, sty, si, fs, by simp, hck, hsi, by simp [fieldTys, hsk], h⟩
          | _ => rw [hsk] at h; simp at h
      | _ => simp at h
    | _ => rw [hck] at h; simp at h

/-! ## Section 3: `asTopicStruct1_sound` -/

theorem asTopicStruct1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {word c : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World}
    (hok : asTopicStruct1Ok P S.module gU gN = true)
    (hc : s.cells[c]? = some (some (.agg #[.int word])))
    (hrun : ExecFunc S I gU [.agg [.int 256 word]] st o) :
    o = .ret [.int 256 word] st ∧
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w (.int word) s w := by
  unfold asTopicStruct1Ok at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 b1 body hu hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hrest⟩ := hok
  cases hvi0 : body.values[0]? with
  | none => simp [hvi0] at hcap0
  | some vi0 =>
    rw [hvi0] at hcap0
    obtain ⟨ci0, sty0, si0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := isCapViewStruct_elim hcap0
    have hft0 : ∃ ft0, fts0[0]? = some ft0 := ⟨fts0[0]'(by omega), by rw [Array.getElem?_eq_getElem (by omega)]⟩
    obtain ⟨ft0, hft0⟩ := hft0
    split at hrest; swap; · cases hrest
    rename_i vP a0 vP' blk hbd ht1 h0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨ha0, hvP'⟩, _⟩, hnb⟩ := hrest
    subst a0; subst vP'
    split at hnb; swap; · cases hnb
    rename_i sid0 v1 pl m0 nr hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
    obtain ⟨⟨⟨hv1lt, hplB⟩, hplP⟩, hnr⟩ := hnb
    -- U side
    obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
    have he0 := bindVals_empty_one hbind; subst he0
    obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbd] at hbo
    have hstEx : stepInst S.ctx I (Std.TreeMap.insert (∅ : HEnv) v0 (.agg [.int 256 word])) st
        (.extractConst (.var v0) 0) = .ok [.int 256 word] st := by
      simp [stepInst, evalOp]
    obtain ⟨env1, hbv1, hbo1⟩ := hbody_inst_ok hbo hstEx
    have he1 := bindVals_one_insert hbv1; subst he1
    have hboEq := hbody_nil_eq hbo1; subst hboEq
    dsimp only at hcont
    have hretU : o = .ret [.int 256 word] st := by
      rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
      · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
      · rw [ht1] at ht'
        simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
        rw [← ht'] at ho; exact ho
      · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
    -- N side
    refine ⟨hretU, fun rest => ?_⟩
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
      exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      exact hsb.1.1.1.1.1.1
    have hv0lt : 0 < body.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
    have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell c [])) hbN hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c [], rfl⟩)
    let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c []))
    have hstmts : blk.statements = #[⟨sid0, .define v1 (.load pl m0)⟩] := by
      have := congrArg Array.mk hss; simpa using this
    have hplEq : pl = ⟨.capabilityTarget 0, #[.field 0], pl.ty⟩ := by
      cases pl; dsimp only at hplB hplP ⊢
      rw [placeBase_eq_capTarget hplB, stepArray_eq_field hplP]
    have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.load ⟨.capabilityTarget 0, #[.field 0], pl.ty⟩ m0)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, h0],
       by simp only [fr0, frame0, hstmts]; show some (Statement.mk sid0 (.define v1 (.load pl m0))) = _; rw [hplEq], rfl⟩
    have hst0 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I)
      (c := c) (fields := #[.int word]) (fv := .int word) (rest := rest) (s := s) (w := w) hat0
      (by simp only [fr0, frame0]; rw [setVal_env_self _ (by simp [hv0lt])])
      (by simp [fr0, frame0, hvi0]) hci0 hck0 hc hsi0 hfts0 hft0 rfl (by simp [fr0, frame0, hv1lt])
    let fr1 := (fr0.setVal v1 (.int word)).succ
    refine ⟨fr0, s, w, fr1, hent0, hst0, ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
      by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], htm,
      by simp only [RetVal, hnr]; dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hv1lt])]⟩

/-! ## Section 4: `memBufferSpanRef_sound` -/

private theorem yield_step {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr caller : Frame} {blk nb1 : Block} {yv : Fe.IR.Operand}
    {val : Value} {resV : ValueId} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hflC : NoFlags caller.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = [])
    (htm : blk.terminator = .yield yv ⟨1, #[]⟩)
    (hyv : fr.env[yv.value]? = some (some val))
    (hnb1 : fr.body.blocks[1]? = some nb1) (hp1 : nb1.params = #[])
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hblkC : ∃ blkC stC, caller.body.blocks[caller.block]? = some blkC ∧ blkC.statements[caller.stmt]? = some stC) :
    let suspended : Frame := { fr with block := 1, stmt := 0, work := [] }
    let caller' : Frame :=
      ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV val).succ
    StepTo P host I ⟨fr :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s w := by
  intro suspended caller'
  obtain ⟨blkC, stC, hblkC, hstC⟩ := hblkC
  have hflB := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) hfl (.beforeTerminator fr.block)
  have hflS := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := suspended) hfl (.blockStart 1)
  have hjump : (jump fr ⟨1, #[]⟩ : InterpM Fe.EVM.Env World Frame) = pure suspended := by
    simp [jump, hnb1, hp1, hflS, suspended]
  let c1 : Frame := { caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }
  have hdef : (c1.define resV val : InterpM Fe.EVM.Env World Frame) = pure (c1.setVal resV val) :=
    define_eq (fr := c1) hresV
  have hnxt : ((c1.setVal resV val).next : InterpM Fe.EVM.Env World Frame) = pure (c1.setVal resV val).succ :=
    next_eq (fr := c1.setVal resV val) hflC hblkC hstC
  unfold StepTo
  simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind,
    StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hflB,
    StateT.run_pure, ExceptT.run_pure,
    execTerminator, htm, Frame.value, hyv, hpend, hnoSess, Bool.false_eq_true, ↓reduceIte,
    hjump]
  dsimp only [c1] at hdef hnxt
  simp only [hdef, pure_bind, hnxt, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  rfl

private theorem return_slide_steps {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr cEnd : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hflC : NoFlags cEnd.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = []) (hses : fr.sessions = #[]) (hbor : fr.borrows = #[])
    (htm : blk.terminator = .return none)
    (hpend : cEnd.pending = some ⟨.slide, #[]⟩)
    (hblkC : ∃ blkC stC, cEnd.body.blocks[cEnd.block]? = some blkC ∧ blkC.statements[cEnd.stmt]? = some stC) :
    Steps P host I ⟨fr :: cEnd :: rest⟩ s w ⟨{ cEnd with pending := none, work := [] }.succ :: rest⟩ s w := by
  obtain ⟨blkC, stC, hblkC, hstC⟩ := hblkC
  have hflB := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) hfl (.beforeTerminator fr.block)
  have hs1 : StepTo P host I ⟨fr :: cEnd :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind,
      hflB,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      execTerminator, htm, hses, hbor, Array.isEmpty_empty, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hpend]
  have hs2 : StepTo P host I ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [.finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hblkC, expectSome_some, pure_bind, stepWork,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs3 : StepTo P host I ⟨{ cEnd with pending := none, work := [.finish] } :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [] }.succ :: rest⟩ s w := by
    unfold StepTo
    have hnxt := next_eq (ρ := Fe.EVM.Env) (σ := World) (fr := { cEnd with pending := none, work := [.finish] }) hflC hblkC hstC
    simp only [Sem.step, hblkC, expectSome_some, pure_bind, stepWork, hnxt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

/-- `core::ptr::MemBuffer::span#ref` projection session soundness. -/
theorem memBufferSpanRef_sound_quiet {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {c0 addr len cap : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : memBufferSpanRefOk P gN = true)
    (hc0 : s.cells[c0]? = some (some (.agg #[.ptr addr, .int len, .int cap])))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      frameCopies suspended = #[] ∧
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  unfold memBufferSpanRefOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hbody⟩ := hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hbody
  | some body =>
    rw [hbN] at hbody; dsimp only at hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hblks⟩ := hbody
    cases hvi0 : body.values[0]? with
    | none => simp [hvi0] at hcap0
    | some vi0 =>
      rw [hvi0] at hcap0
      obtain ⟨ci0, sty0, si0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := isCapViewStruct_elim hcap0
      have hft0 : ∃ ft0, fts0[0]? = some ft0 := ⟨fts0[0]'(by omega), by rw [Array.getElem?_eq_getElem (by omega)]⟩
      have hft1 : ∃ ft1, fts0[1]? = some ft1 := ⟨fts0[1]'(by omega), by rw [Array.getElem?_eq_getElem (by omega)]⟩
      obtain ⟨ft0, hft0⟩ := hft0
      obtain ⟨ft1, hft1⟩ := hft1
      cases h0 : body.blocks[0]? with
      | none => simp [h0] at hblks
      | some nb0 =>
      cases h1 : body.blocks[1]? with
      | none => simp [h0, h1] at hblks
      | some nb1 =>
        rw [h0, h1] at hblks; dsimp only at hblks
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
        obtain ⟨⟨_, hp1⟩, hnb0⟩ := hblks
        split at hnb0; swap; · cases hnb0
        rename_i sid0 vPtr pl0 m0 sid1 vLen pl1 m1 sid2 vSl sp2 frpRefN argsSl effsSl yv resT hss0 htm0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hnb0
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPtrlt, hvLenlt⟩, hvSllt⟩, hvPtrn0⟩, hvLenn0⟩, hvLennPtr⟩, hvSln0⟩,
          hpl0B⟩, hpl0P⟩, hpl1B⟩, hpl1P⟩, hcaSl⟩, hyv⟩, hresB⟩, hresA⟩, hfrpOk⟩, hnb1⟩ := hnb0
        obtain ⟨a0, a1, rfl, rfl, ha0, ha1⟩ := callArgsIs_2 hcaSl
        have hnb1Ex : ∃ sidE, nb1.statements.toList = [⟨sidE, .«end» vSl⟩] ∧ nb1.terminator = .return none := by
          cases hss1 : nb1.statements.toList with
          | nil => simp [hss1] at hnb1
          | cons s0 sr =>
            cases sr with
            | cons _ _ => simp [hss1] at hnb1
            | nil =>
              rcases s0 with ⟨sidE, kE⟩
              cases kE with
              | «end» vEnd =>
                cases htm1 : nb1.terminator with
                | «return» r1 =>
                  cases r1 with
                  | none => simp [hss1, htm1] at hnb1; subst vEnd; exact ⟨sidE, rfl, rfl⟩
                  | some _ => simp [hss1, htm1] at hnb1
                | _ => simp [hss1, htm1] at hnb1
              | _ => simp [hss1] at hnb1
        obtain ⟨sidE, hss1, htm1⟩ := hnb1Ex
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
          exact hsb.1.1.1.1.1.1
        have hv0lt : 0 < body.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
        have hent0 := enterSimpleBody1 (P := P) (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .ref (.cell c0 [])) hbN hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c0 [], rfl⟩)
        let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c0 []))
        have hstmts0 : nb0.statements =
            #[⟨sid0, .define vPtr (.load pl0 m0)⟩,
              ⟨sid1, .define vLen (.load pl1 m1)⟩,
              ⟨sid2, .define vSl (.call sp2 frpRefN #[a0, a1] #[])⟩] := by
          have := congrArg Array.mk hss0; simpa using this
        have hstmts1 : nb1.statements = #[⟨sidE, .«end» vSl⟩] := by
          have := congrArg Array.mk hss1; simpa using this
        have hpl0Eq : pl0 = ⟨.capabilityTarget 0, #[.field 0], pl0.ty⟩ := by
          cases pl0; dsimp only at hpl0B hpl0P ⊢; rw [placeBase_eq_capTarget hpl0B, stepArray_eq_field hpl0P]
        have hpl1Eq : pl1 = ⟨.capabilityTarget 0, #[.field 1], pl1.ty⟩ := by
          cases pl1; dsimp only at hpl1B hpl1P ⊢; rw [placeBase_eq_capTarget hpl1B, stepArray_eq_field hpl1P]
        -- Step 0: load field 0 -> .ptr addr
        have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vPtr (.load ⟨.capabilityTarget 0, #[.field 0], pl0.ty⟩ m0)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0],
           by simp only [fr0, frame0, hstmts0]; show some (Statement.mk sid0 (.define vPtr (.load pl0 m0))) = _; rw [hpl0Eq], rfl⟩
        have hst0 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I)
          (c := c0) (fields := #[.ptr addr, .int len, .int cap]) (fv := .ptr addr)
          (rest := caller :: rest) (s := s) (w := w) hat0
          (by simp only [fr0, frame0]; rw [setVal_env_self _ (by simp [hv0lt])])
          (by simp [fr0, frame0, hvi0]) hci0 hck0 hc0 hsi0 hfts0 hft0 rfl (by simp [fr0, frame0, hvPtrlt])
        let fr1 := (fr0.setVal vPtr (.ptr addr)).succ
        -- Step 1: load field 1 -> .int len
        have hat1 : AtStmt fr1 nb0 ⟨sid1, .define vLen (.load ⟨.capabilityTarget 0, #[.field 1], pl1.ty⟩ m1)⟩ :=
          ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0],
           by simp only [fr1, fr0, frame0, hstmts0]; show some (Statement.mk sid1 (.define vLen (.load pl1 m1))) = _; rw [hpl1Eq], rfl⟩
        have hst1 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I)
          (c := c0) (fields := #[.ptr addr, .int len, .int cap]) (fv := .int len)
          (rest := caller :: rest) (s := s) (w := w) hat1
          (by simp only [fr1, succ_env]; rw [setVal_env_ne _ hvPtrn0]; simp only [fr0, frame0]; rw [setVal_env_self _ (by simp [hv0lt])])
          (by simp [fr1, fr0, frame0, hvi0]) hci0 hck0 hc0 hsi0 hfts0 hft1 rfl (by simp [fr1, fr0, frame0, hvLenlt])
        let fr2 := (fr1.setVal vLen (.int len)).succ
        -- Step 2: projection call to MemSlice::from_raw_parts#ref
        have hat2 : AtStmt fr2 nb0 ⟨sid2, .define vSl (.call sp2 frpRefN #[a0, a1] #[])⟩ :=
          ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts0], rfl⟩
        have hargs2 : (#[a0, a1] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
            (pure #[.ptr addr, .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hvp : fr2.env[vPtr]? = some (some (.ptr addr)) := by
            simp only [fr2, succ_env]; rw [setVal_env_ne _ hvLennPtr]
            simp only [fr1, succ_env]; rw [setVal_env_self _ (by simp [fr0, frame0, hvPtrlt])]
          have hvl : fr2.env[vLen]? = some (some (.int len)) := by
            simp only [fr2, succ_env]; rw [setVal_env_self _ (by simp [fr1, fr0, frame0, hvLenlt])]
          simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1, hvp, hvl, pure_bind, map_pure]
        have hfrpBodySome : (nBodyOf P frpRefN).isSome = true := by
          unfold memSliceFromRawPartsRefOk Fe.Link2.fromRawPartsNOk at hfrpOk
          cases hbn : nBodyOf P frpRefN with
          | none => simp [hbn] at hfrpOk
          | some _ => simp
        obtain ⟨rt, suspFrp, hsuspFrpCop, ⟨frFrp0, hentFrp, hstepsFrp⟩, hslideFrp⟩ :=
          Fe.Link2.fromRawPartsN_sound_quiet (P := P) (regionLen := regionLen) (creations := creations) (I := I)
            (caller := { fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ }) (resV := vSl)
            (addr := addr) (len := len) (s := s) (w := w) (rest := caller :: rest)
            hfrpOk rfl (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0, hvSllt]) hfl
            ⟨nb0, ⟨sid2, .define vSl (.call sp2 frpRefN #[a0, a1] #[])⟩, by simp [fr2, fr1, fr0, frame0, hentb, h0],
             by simp [fr2, fr1, fr0, frame0, hstmts0]⟩
        have hst2 := steps_call_proj_yield hat2 hargs2 hfrpBodySome hentFrp hstepsFrp
        let fr3 : Frame := ({ fr2 with pending := none, sessions := #[(vSl, suspFrp, #[])] }.setVal vSl (.ref (.cell s.cells.size []))).succ
        have hfr3Eq : ({ { fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ } with
            pending := none, sessions := ({ fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ }).sessions.push (vSl, suspFrp, #[]) }.setVal vSl (.ref (.cell s.cells.size []))).succ = fr3 := by
          rfl
        rw [hfr3Eq] at hst2
        -- Step 3: yield vSl -> jump nb1
        have hresTEq : resT = ⟨1, #[]⟩ := by cases resT; simp only [Successor.mk.injEq]; exact ⟨hresB, hresA⟩
        have hyield := yield_step (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr3) (caller := caller) (blk := nb0) (nb1 := nb1) (yv := yv)
          (val := .ref (.cell s.cells.size [])) (resV := resV) (rest := rest)
          (s := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push rt.ty }) (w := w)
          hfl hflC (by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0]) (by simp [fr3, fr2, fr1, fr0, frame0, hstmts0])
          rfl (by rw [htm0, hresTEq])
          (by rw [hyv]; simp only [fr3, succ_env]; rw [setVal_env_self _ (by simp [fr2, fr1, fr0, frame0, hvSllt])])
          h1 hp1 hpend hnoSess hresV hblkC
        refine ⟨rt, { fr3 with block := 1, stmt := 0, work := [] }, by simp [frameCopies, workCopies, sessionsCopies, fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, hsuspFrpCop],
          ⟨fr0, hent0, Steps.trans hst0 (Steps.trans hst1 (Steps.trans hst2 (.single hyield)))⟩, ?_⟩
        intro cEnd sE wE restE hpEnd hflE hblkE
        let suspSpan : Frame := { fr3 with block := 1, stmt := 0, work := [] }
        have hatEnd : AtStmt suspSpan nb1 ⟨sidE, .«end» vSl⟩ :=
          ⟨hfl, by simp [suspSpan, fr3, fr2, fr1, fr0, frame0, h1], by simp [suspSpan, hstmts1], rfl⟩
        have hstEnd := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
          hatEnd (by simp [suspSpan, fr3, Frame.setVal])
          (hslideFrp { suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } sE wE (cEnd :: restE) rfl hfl
            ⟨nb1, ⟨sidE, .«end» vSl⟩, by simp [suspSpan, fr3, fr2, fr1, fr0, frame0, h1], by simp [suspSpan, hstmts1]⟩)
        let suspDone : Frame := { suspSpan with sessions := #[], pending := none, work := [] }.succ
        have hretSlide := return_slide_steps (P := P) (host := specHost regionLen creations) (I := I)
          (fr := suspDone) (cEnd := cEnd) (blk := nb1) (rest := restE) (s := sE) (w := wE)
          hfl hflE (by simp [suspDone, suspSpan, fr3, fr2, fr1, fr0, frame0, h1])
          (by simp [suspDone, suspSpan, hstmts1]) rfl rfl (by simp [suspDone, suspSpan, fr3, fr2, fr1, fr0, frame0, Frame.setVal])
          htm1 hpEnd hblkE
        exact Steps.trans hstEnd hretSlide

theorem memBufferSpanRef_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {c0 addr len cap : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : memBufferSpanRefOk P gN = true)
    (hc0 : s.cells[c0]? = some (some (.agg #[.ptr addr, .int len, .int cap])))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  obtain ⟨rt, susp, _, h1, h2⟩ := memBufferSpanRef_sound_quiet hok hc0 hpend hnoSess hresV hflC hblkC
  exact ⟨rt, susp, h1, h2⟩

/-! ## Section 5: `logK_sound` (`evm_log0..log4` for both `I.perm = true` and `I.perm = false`) -/

private theorem scalarArgs_nonRef {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    (ps : Array TypeId) (args : Array Value) (s : InterpState)
    (hsz : ps.size = args.size)
    (hty : ∀ i < ps.size, P.types[ps[i]!]?.isSome = true)
    (hnonRef : ∀ i < args.size, ¬∃ r, args[i]! = .ref r) :
    ((scalarArgs P host false ps args).run s).run = pure (.ok ((ps.map (unwrapViewTy P), args), s)) := by
  unfold scalarArgs
  have hmem : ∀ x ∈ (ps.zip args).toList, P.types[x.1]?.isSome = true ∧ ¬∃ r, x.2 = .ref r := by
    intro x hx
    rw [Array.toList_zip, List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [List.length_zip, Array.length_toList, hsz, min_self] at hi
    simp only [List.getElem_zip, Array.getElem_toList]
    exact ⟨by simpa [hi, hsz] using hty i (by omega), by simpa [hi] using hnonRef i hi⟩
  have hzip : ∀ (f : TypeId × Value → InterpM Fe.EVM.Env World (TypeId × Value)) (l : List (TypeId × Value)),
      (∀ x ∈ l, f x = pure (unwrapViewTy P x.1, x.2)) →
      l.mapM f = pure (l.map fun x => (unwrapViewTy P x.1, x.2)) := by
    intro f l; induction l with
    | nil => intro _; rfl
    | cons pa rest ih =>
      intro hm
      simp only [List.mapM_cons, hm pa List.mem_cons_self, ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)),
        pure_bind, List.map_cons]
  rw [Array.mapM_eq_mapM_toList]
  rw [hzip _ (ps.zip args).toList (fun x hx => by
    obtain ⟨hpa1, hpa2⟩ := hmem x hx
    rcases x with ⟨param, arg⟩
    dsimp only at hpa1 hpa2 ⊢
    cases hti : P.types[param]? with
    | none => simp [hti] at hpa1
    | some ti =>
      cases htk : ti.kind with
      | capability ck target =>
        cases hv : arg with
        | ref r => exact False.elim (hpa2 ⟨r, hv⟩)
        | _ => simp [typeInfo, hti, htk, expectSome_some, unwrapViewTy]
      | _ => simp [typeInfo, hti, htk, expectSome_some, unwrapViewTy])]
  simp only [map_pure, pure_bind, StateT.run_pure, ExceptT.run_pure]
  congr 1; congr 1; congr 1; congr 1
  · apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map, Array.toList_zip,
        List.getElem_zip, Array.getElem_toList]
  · apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map, Array.toList_zip,
        List.getElem_zip, Array.getElem_toList]

private theorem toWord_ptr_ok {P : Program} {ty : TypeId} {addr : Nat}
    (hptr : isPtrTy P ty = true) :
    (toWord P ty (.ptr addr) : InterpM Fe.EVM.Env World Nat) = pure addr := by
  unfold isPtrTy at hptr
  cases hti : P.types[ty]? with
  | none => simp [hti] at hptr
  | some ti =>
    rw [hti] at hptr
    cases htk : ti.kind with
    | ptr _ =>
      rw [toWord, peelScalar]
      simp only [typeInfo, hti, expectSome_some, pure_bind]
      simp [oneField, Value.single?]
    | _ => simp [htk] at hptr

private theorem toWord_int256_ok {P : Program} {ty : TypeId} {n : Nat}
    (hint : Fe.Link2.Events.isIntTy P ty 256 false = true) (hlt : n < 2 ^ 256) :
    (toWord P ty (.int n) : InterpM Fe.EVM.Env World Nat) = pure n := by
  unfold Fe.Link2.Events.isIntTy Fe.Link2.isIntTy at hint
  cases hti : P.types[ty]? with
  | none => simp [hti] at hint
  | some ti =>
    rw [hti] at hint
    cases htk : ti.kind with
    | int w sgn =>
      simp only [htk, beq_iff_eq] at hint
      obtain ⟨rfl, rfl⟩ := hint
      have hmod : ((n : Int) % (wordMod : Int)).toNat = n := by
        have hw : (wordMod : Int) = (2 ^ 256 : Nat) := rfl
        rw [hw, Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hlt)]
        exact Int.toNat_natCast n
      rw [toWord, peelScalar]
      simp only [typeInfo, hti, expectSome_some, pure_bind]
      simp [oneField, Value.single?, hmod]
    | _ => simp [htk] at hint

/-- Enter `simpleBody P b (k + 2) [0, 1]` with `evmRef` (plainRef), `sliceRef` (plainRef), and `k` uint256 topics. -/
private theorem enterLogK {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {gN : FuncId} {b : Body} {k : Nat} {evmRef sliceRef : Ref} {topics : List Nat}
    {s : InterpState} {w : World}
    (hfn : bodyOf P gN = some b)
    (hsb : simpleBody P b (k + 2) [0, 1] = true)
    (htlen : topics.length = k)
    (_hevm : plainRef evmRef = true) (_hslice : plainRef sliceRef = true) :
    let args : Array Value := #[.ref evmRef, .ref sliceRef] ++ (topics.map (fun t : Nat => Value.int (Int.ofNat t))).toArray
    let envFin : Array (Option Value) :=
      (List.range (k + 2)).foldl (fun env i => env.setIfInBounds i (some args[i]!)) (Array.replicate b.values.size none)
    let fr0 : Frame :=
      { func := gN, body := b, block := 0, stmt := 0, env := envFin,
        roots := #[], borrows := #[], pending := none, sessions := #[],
        flags := (b.drops.map (·.flags)).getD #[] }
    EnterOk P host I gN args #[] s w fr0 s w := by
  intro args envFin fr0
  have hnb := hfn; unfold bodyOf nBodyOf at hnb
  cases hfunc : P.funcs[gN]? with
  | none => simp [hfunc] at hnb
  | some func =>
    rw [hfunc] at hnb
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hnb
    | body owner proj dimpl res body' =>
      simp [hfk] at hnb; subst body'
      unfold simpleBody at hsb
      simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq] at hsb
      obtain ⟨⟨⟨⟨⟨⟨hent0, hpc⟩, hrtE⟩, hinsz⟩, hnf⟩, hvsz⟩, hallIn⟩ := hsb
      have hfl := simpleNoFlags_noFlags hnf
      have hargsz : args.size = k + 2 := by simp [args, htlen]
      let frInit : Frame :=
        { func := gN, body := b, block := 0, stmt := 0,
          env := Array.replicate b.values.size none, roots := #[],
          borrows := #[], pending := none, sessions := #[],
          flags := (b.drops.map (·.flags)).getD #[] }
      have hfoldStep : ∀ (f : Frame → Fe.IR.Input → InterpM Fe.EVM.Env World Frame),
          (∀ m < k + 2, ∀ (fr : Frame) (inp : Fe.IR.Input),
            fr.body = b → fr.env.size = b.values.size → b.inputs[m]? = some inp →
            f fr inp = pure (fr.setVal m args[m]!)) →
          b.inputs.foldlM f frInit = pure { frInit with env := envFin } := by
        intro f hf
        rw [← Array.foldlM_toList]
        have hlen : b.inputs.toList.length = k + 2 := by simpa using hinsz
        have hgen : ∀ (n : Nat), n ≤ k + 2 → ∀ (fr : Frame), fr.body = b → fr.roots = #[] → fr.env.size = b.values.size →
            (b.inputs.toList.take n).foldlM f fr =
            pure { fr with env := (List.range n).foldl (fun env i => env.setIfInBounds i (some args[i]!)) fr.env } := by
          intro n hn
          induction n with
          | zero => intro fr _ _ _; cases fr; rfl
          | succ m ih =>
            intro fr hfb hfrt hfsz
            have hm : m < b.inputs.toList.length := by omega
            rw [List.take_succ_eq_append_getElem hm, List.foldlM_append, ih (by omega) fr hfb hfrt hfsz]
            simp only [pure_bind, List.foldlM_cons, List.foldlM_nil, List.range_succ, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            have hfoldSz : ∀ (l : List Nat) (a : Array (Option Value)),
                (l.foldl (fun env i => env.setIfInBounds i (some args[i]!)) a).size = a.size := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons _ _ ihl => intro a; simp [ihl]
            have hget : b.inputs[m]? = some b.inputs.toList[m] := by
              have hmlt : m < b.inputs.size := by omega
              rw [Array.getElem?_eq_getElem hmlt]; rfl
            have hszM : ({ fr with env := (List.range m).foldl (fun env i => env.setIfInBounds i (some args[i]!)) fr.env } : Frame).env.size = b.values.size := by
              simpa [hfoldSz] using hfsz
            rw [hf m (by omega) { fr with env := (List.range m).foldl (fun env i => env.setIfInBounds i (some args[i]!)) fr.env } _ hfb hszM hget]
            simp [Frame.setVal, hfrt, hfb, hrtE]
        have htake : b.inputs.toList.take (k + 2) = b.inputs.toList := by rw [← hlen, List.take_length]
        rw [← htake]
        exact hgen (k + 2) (Nat.le_refl _) frInit rfl rfl (by show (Array.replicate b.values.size (none : Option Value)).size = _; simp)
      have hflInit : (b.drops.map (·.flags)).getD #[] = frInit.flags := rfl
      have hflApp : (frInit.applyFlags (DropPoint.blockStart 0) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq hfl _
      unfold EnterOk enter
      simp only [hfunc, hfk, hpc, hargsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        expectSome_some, hrtE, Array.mapM_empty, pure_bind, hent0, hflInit]
      change (((frInit.applyFlags (DropPoint.blockStart 0) >>= fun fr => b.inputs.foldlM _ fr).run s).run.exec I w) = _
      rw [hflApp, pure_bind, hfoldStep]
      · simp [fr0, frInit, envFin]
      · intro m hm fr inp hfb hfsz hi
        have hmi := (List.all_eq_true.mp hallIn) m (List.mem_range.mpr hm)
        rw [hi] at hmi
        cases hvi : b.values[m]? with
        | none => simp [hvi] at hmi
        | some vi =>
          rw [hvi] at hmi; dsimp only at hmi
          simp only [Bool.and_eq_true] at hmi
          obtain ⟨⟨⟨⟨hinp, htgt'⟩, _⟩, hty⟩, hcapm⟩ := hmi
          have htgt : inp.target = .value m := by
            cases ht : inp.target with
            | value v =>
              rw [ht] at htgt'
              have hv : (v == m) = true := htgt'
              exact congrArg InputTarget.value (beq_iff_eq.mp hv)
            | root _ => rw [ht] at htgt'; cases htgt'
          have hsp : ∃ sp, inp.input = .param m sp false := by
            cases h : inp.input with
            | param idx sp sc =>
              rw [h] at hinp
              cases sp <;> cases sc <;> simp at hinp
              exact ⟨.memory, by rw [hinp]⟩
            | effect _ => rw [h] at hinp; cases hinp
          obtain ⟨sp, hsp⟩ := hsp
          have hargm : args[m]? = some args[m]! := by
            have hmlt : m < args.size := by rw [hargsz]; exact hm
            rw [Array.getElem?_eq_getElem hmlt, getElem!_pos args m hmlt]
          have hmatm : (materialize P vi.ty args[m]! : InterpM Fe.EVM.Env World Value) = pure args[m]! := by
            by_cases hm0 : m = 0
            · subst hm0
              have hc : capTy P vi.ty = true := by
                simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hcapm
                simpa [capTy, isCapTy] using hcapm
              have ha0 : args[0]! = .ref evmRef := by simp [args]
              rw [ha0]; unfold capTy at hc
              cases hti : P.types[vi.ty]? with
              | none => simp [hti] at hty
              | some ti =>
                rw [hti] at hc; cases htk : ti.kind <;> simp [htk] at hc
                simp [materialize, typeInfo, hti, htk, expectSome_some]
            · by_cases hm1 : m = 1
              · subst hm1
                have hc : capTy P vi.ty = true := by
                  simp only [List.contains_cons, beq_self_eq_true] at hcapm
                  simpa [capTy, isCapTy] using hcapm
                have ha1 : args[1]! = .ref sliceRef := by simp [args]
                rw [ha1]; unfold capTy at hc
                cases hti : P.types[vi.ty]? with
                | none => simp [hti] at hty
                | some ti =>
                  rw [hti] at hc; cases htk : ti.kind <;> simp [htk] at hc
                  simp [materialize, typeInfo, hti, htk, expectSome_some]
              · have hc : capTy P vi.ty = false := by
                  have hnc : ([0, 1] : List Nat).contains m = false := by
                    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                    omega
                  simp only [hnc, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hcapm
                  simpa [capTy, isCapTy] using hcapm
                exact materialize_nonCap hty hc
          have hmlt : m < fr.env.size := by rw [hfsz]; exact Nat.lt_of_lt_of_le hm hvsz
          have hdefM : (fr.define m args[m]! : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal m args[m]!) :=
            define_eq (fr := fr) hmlt
          simp only [htgt, hsp, Frame.valueTy, hfb, hvi, expectSome_some, map_pure, hargm, pure_bind]
          generalize hv : args[m]! = am at hmatm hdefM ⊢
          rcases am with _ | _ | _ | _ | _ | _ | rm | _
          all_goals try (rcases rm with _ | ⟨spm', _, _⟩ | _)
          all_goals try cases spm'
          all_goals (simp only [hmatm, pure_bind, hdefM])

private theorem foldl_range_env_size (args : Array Value) (n : Nat) (a : Array (Option Value)) :
    ((List.range n).foldl (fun env i => env.setIfInBounds i (some args[i]!)) a).size = a.size := by
  induction n with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp [ih]

private theorem foldl_range_env_get? (args : Array Value) (n : Nat) (a : Array (Option Value))
    {j : Nat} (hj : j < n) (hja : j < a.size) :
    ((List.range n).foldl (fun env i => env.setIfInBounds i (some args[i]!)) a)[j]? = some (some args[j]!) := by
  induction n with
  | zero => cases hj
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_setIfInBounds]
    by_cases hjm : m = j
    · subst hjm; simp [foldl_range_env_size, hja]
    · simp only [hjm, ↓reduceIte]
      exact ih (by omega)

private theorem hbody_evm_exit {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {op : Fe.Sonatina.EvmOp} {args : List Fe.Sonatina.Operand}
    {rest : List HStmt} {st : Fe.Sonatina.H.State} {bo : BOut} {x : Exit World}
    (hb : ExecBody S I env (⟨dsts, .base (.evm op args)⟩ :: rest) st bo)
    (hstep : stepInst S.ctx I env st (.base (.evm op args)) = .exit x) :
    bo = .halt (.ends (.error x)) := by
  cases hb with
  | step hst' _ _ => rw [hstep] at hst'; cases hst'
  | exit hst' => rw [hstep] at hst'; injection hst' with h'; subst h'; rfl
  | ub hst' => rw [hstep] at hst'; cases hst'
  | _ => simp_all

/-- U-side execution of `<Evm as Log>::logK` for both `I.perm = true` and `I.perm = false`. -/
private theorem logK_u_exec {S : HSection} {I : ExecutionEnv}
    {k : Nat} {gU ptrU lenU : String} {vSlice : Nat × Fe.Sonatina.Ty} {topicParams : List (Nat × Fe.Sonatina.Ty)}
    {b1 : HBlock} {vPtr vLen : Nat} {b slBlk : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {topics : List Nat}
    (hu : uSingleBlock? S.module gU = some (vSlice :: topicParams, b1))
    (htparLen : topicParams.length = k)
    (htlen : topics.length = k)
    (hbd1 : b1.body = [⟨[(vPtr, .int 256)], .base (.call ptrU [.var vSlice.1])⟩,
      ⟨[(vLen, .int 256)], .base (.call lenU [.var vSlice.1])⟩,
      ⟨[], .base (.evm (.log k) (.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)))⟩])
    (ht1 : b1.term = .base (.ret []))
    (hptrU : Fe.Link2.sliceFieldLoadUOk S.module ptrU 0 = true)
    (hlenU : Fe.Link2.sliceFieldLoadUOk S.module lenU 1 = true)
    (hobjSl : ObjBlock st slBlk 64)
    (hwr0 : (st.cellsAt slBlk 0 32).all MByte.written = true)
    (hld0 : st.load slBlk 0 (.int 256) = some (.ptr b 0))
    (hwr1 : (st.cellsAt slBlk 32 32).all MByte.written = true)
    (hld1 : st.load slBlk 32 (.int 256) = some (.int 256 32))
    (hrun : ExecFunc S I gU (.ptr slBlk 0 :: topics.map (.int 256)) st o) :
    (∀ st', Fe.Sonatina.H.evmH I st (.log k) (.ptr b 0 :: .int 256 32 :: topics.map (.int 256)) = .ok [] st' →
      o = .ret [] st') ∧
    (Fe.Sonatina.H.evmH I st (.log k) (.ptr b 0 :: .int 256 32 :: topics.map (.int 256)) = .exit .static →
      o = .halt (.ends (.error .static))) := by
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  have hnd' : (vSlice.1 :: topicParams.map (·.1) ++ [vPtr, vLen]).Nodup := by
    simpa [hbd1] using hnd
  have hne_Ptr_Sl : vPtr ≠ vSlice.1 := by
    intro heq
    have hmem : vSlice.1 ∈ topicParams.map (·.1) ++ [vPtr, vLen] := by simp [heq]
    exact (List.nodup_cons.mp hnd').1 hmem
  have hbindLookup : env0[vSlice.1]? = some (.ptr slBlk 0) ∧
      (topicParams.map (fun p => Fe.Sonatina.Operand.var p.1)).mapM (evalOp env0) = some (topics.map (.int 256)) := by
    have hnd0 : (vSlice.1 :: topicParams.map (·.1)).Nodup := hnd'.sublist (List.sublist_append_left _ _)
    have hbindGen : ∀ (ps : List (Nat × Fe.Sonatina.Ty)) (vs : List Fe.Sonatina.H.Val) (e0 e1 : HEnv),
        (ps.map (·.1)).Nodup → bindVals S.module.structs e0 ps vs = some e1 →
        ∀ p ∈ ps, ∀ (j : Nat), ps[j]? = some p → ∃ v, vs[j]? = some v ∧ e1[p.1]? = some v := by
      intro ps vs e0 e1 hndp hbv
      unfold bindVals at hbv
      split at hbv; swap; · cases hbv
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      injection hbv with he1; subst he1
      have hlenEq : ps.length = vs.length := hcond.1
      clear hcond
      suffices ∀ (ps : List (Nat × Fe.Sonatina.Ty)) (vs : List Fe.Sonatina.H.Val) (e0 : HEnv),
          ps.length = vs.length → (ps.map (·.1)).Nodup →
          ∀ (j : Nat) p, ps[j]? = some p → ∃ v, vs[j]? = some v ∧
            ((ps.zip vs).foldl (fun env ((v, _), x) => env.insert v x) e0)[p.1]? = some v by
        intro p _ j hjp; exact this ps vs e0 hlenEq hndp j p hjp
      intro ps'; induction ps' with
      | nil => intro _ _ _ _ j p hjp; cases hjp
      | cons hd tl ih =>
        intro vs' e0' hlen' hnd' j p hjp
        cases vs' with
        | nil => cases hlen'
        | cons vhd vtl =>
          simp only [List.map_cons, List.nodup_cons] at hnd'
          simp only [List.zip_cons_cons, List.foldl_cons]
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hjp; subst hjp
            refine ⟨vhd, rfl, ?_⟩
            have hnot : ∀ (l : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e : HEnv),
                (∀ q ∈ l, q.1.1 ≠ hd.1) →
                (l.foldl (fun env ((v, _), x) => env.insert v x) e)[hd.1]? = e[hd.1]? := by
              intro l; induction l with
              | nil => intro _ _; rfl
              | cons q qs ihl =>
                intro e hq; simp only [List.foldl_cons]
                rw [ihl _ (fun r hr => hq r (List.mem_cons_of_mem _ hr))]
                exact insert_ne (hq q List.mem_cons_self)
            rw [hnot _ _ (fun q hq heq => hnd'.1 (List.mem_map.mpr ⟨q.1, (List.of_mem_zip hq).1, heq⟩))]
            exact Std.TreeMap.getElem?_insert_self
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hjp
            exact ih vtl _ (by simp at hlen'; exact hlen') hnd'.2 j' p hjp
    obtain ⟨v0', hv0', hl0'⟩ := hbindGen (vSlice :: topicParams) (.ptr slBlk 0 :: topics.map (.int 256)) ∅ env0 hnd0 hbind vSlice List.mem_cons_self 0 rfl
    injection hv0' with hv0'Eq; subst hv0'Eq
    refine ⟨hl0', ?_⟩
    have htp : ∀ (j : Nat) (hj : j < topicParams.length),
        ∃ t, topics[j]? = some t ∧ env0[(topicParams[j]'hj).1]? = some (.int 256 t) := by
      intro j hj
      have hjp : (vSlice :: topicParams)[j + 1]? = some (topicParams[j]'hj) := by simp [List.getElem?_eq_getElem hj]
      obtain ⟨vj, hvj, hlj⟩ := hbindGen (vSlice :: topicParams) (.ptr slBlk 0 :: topics.map (.int 256)) ∅ env0 hnd0 hbind
        (topicParams[j]'hj) (List.mem_cons_of_mem _ (List.getElem_mem hj)) (j + 1) hjp
      simp only [List.getElem?_cons_succ, List.getElem?_map] at hvj
      cases htj : topics[j]? with
      | none => rw [htj] at hvj; cases hvj
      | some t => rw [htj] at hvj; injection hvj with hvjEq; subst hvjEq; exact ⟨t, rfl, hlj⟩
    have hmapM : ∀ (n : Nat) (hn : n ≤ topicParams.length),
        ((topicParams.take n).map (fun p => Fe.Sonatina.Operand.var p.1)).mapM (evalOp env0) =
        some ((topics.take n).map (.int 256)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ihm =>
        have hm : m < topicParams.length := by omega
        have htm : m < topics.length := by rw [htlen, ← htparLen]; omega
        rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem htm,
            List.map_append, List.map_singleton, List.map_append, List.map_singleton,
            List.mapM_append, ihm (by omega)]
        obtain ⟨t, htEq, hlm⟩ := htp m hm
        have htGet : topics[m]'htm = t := Option.some.inj (by rw [← List.getElem?_eq_getElem htm, htEq])
        simp [evalOp, hlm, htGet]
    have hfull := hmapM topicParams.length (Nat.le_refl _)
    rw [List.take_length, htparLen, ← htlen, List.take_length] at hfull
    exact hfull
  obtain ⟨hlSl0, hlTopics0⟩ := hbindLookup
  obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbd1] at hbo
  have hargsP_U : ([.var vSlice.1] : List Fe.Sonatina.Operand).mapM (evalOp env0) = some [.ptr slBlk 0] := by
    simp [evalOp, hlSl0]
  rcases hbody_call_step hbo hargsP_U with
    ⟨valsP, stP, env1, hcallP, hbv1, hbo1⟩ | ⟨outP, hcallP, _⟩
  swap
  · have hret := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobjSl hwr0 hld0 rfl hcallP; cases hret
  have hoP := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobjSl hwr0 hld0 rfl hcallP
  obtain ⟨hvalsP, hstP⟩ := fout_ret_inj hoP; subst hvalsP; rw [hstP] at hbo1
  have he1 := bindVals_one_insert hbv1; subst he1
  have hargsL_U : ([.var vSlice.1] : List Fe.Sonatina.Operand).mapM (evalOp (env0.insert vPtr (.ptr b 0))) = some [.ptr slBlk 0] := by
    simp [evalOp, insert_ne hne_Ptr_Sl, hlSl0]
  rcases hbody_call_step hbo1 hargsL_U with
    ⟨valsL, stL, env2, hcallL, hbv2, hbo2⟩ | ⟨outL, hcallL, _⟩
  swap
  · have hret := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobjSl hwr1 hld1 rfl hcallL; cases hret
  have hoL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobjSl hwr1 hld1 rfl hcallL
  obtain ⟨hvalsL, hstL⟩ := fout_ret_inj hoL; subst hvalsL; rw [hstL] at hbo2
  have he2 := bindVals_one_insert hbv2; subst he2
  have hne_Len_Ptr : vLen ≠ vPtr := by
    have hsub := hnd'.sublist (List.sublist_append_right _ _)
    simp only [List.nodup_cons, List.mem_singleton] at hsub; exact Ne.symm hsub.1
  have hne_Ptr_Topics : ∀ p ∈ topicParams, vPtr ≠ p.1 := by
    intro p hp heq
    have hsub : (topicParams.map (·.1) ++ [vPtr, vLen]).Nodup := (List.nodup_cons.mp hnd').2
    exact (List.nodup_append.mp hsub).2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) vPtr (by simp) heq.symm
  have hne_Len_Topics : ∀ p ∈ topicParams, vLen ≠ p.1 := by
    intro p hp heq
    have hsub : (topicParams.map (·.1) ++ [vPtr, vLen]).Nodup := (List.nodup_cons.mp hnd').2
    exact (List.nodup_append.mp hsub).2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) vLen (by simp) heq.symm
  let env2 : HEnv := (env0.insert vPtr (.ptr b 0)).insert vLen (.int 256 32)
  have hmapTop2 : (topicParams.map (fun p => Fe.Sonatina.Operand.var p.1)).mapM (evalOp env2) =
      some (topics.map (.int 256)) := by
    rw [← hlTopics0]
    suffices ∀ (ps : List (Nat × Fe.Sonatina.Ty)), (∀ p ∈ ps, vPtr ≠ p.1 ∧ vLen ≠ p.1) →
        (ps.map (fun p => Fe.Sonatina.Operand.var p.1)).mapM (evalOp env2) =
        (ps.map (fun p => Fe.Sonatina.Operand.var p.1)).mapM (evalOp env0) from
      this topicParams (fun p hp => ⟨hne_Ptr_Topics p hp, hne_Len_Topics p hp⟩)
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨h1, h2⟩ := hps p List.mem_cons_self
      simp only [List.map_cons, List.mapM_cons, evalOp, env2, insert_ne h2, insert_ne h1,
        ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
  have hevmArgsEval : ((.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)) : List Fe.Sonatina.Operand).mapM
      (evalOp env2) = some (.ptr b 0 :: .int 256 32 :: topics.map (.int 256)) := by
    simp only [List.mapM_cons, evalOp, env2, Std.TreeMap.getElem?_insert_self, insert_ne hne_Len_Ptr, hmapTop2,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  constructor
  · intro st' hevmOk
    have hstLog : stepInst S.ctx I env2 st (.base (.evm (.log k) (.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)))) =
        .ok [] st' := by simp [stepInst, hevmArgsEval, hevmOk, Fe.Sonatina.H.Val.isScalar]
    obtain ⟨env3, hbv3, hbo3⟩ := hbody_inst_ok hbo2 hstLog
    have he3 : env3 = env2 := by simp [bindVals] at hbv3; exact hbv3.symm
    subst he3
    have hboEq := hbody_nil_eq hbo3; subst hboEq; dsimp only at hcont
    rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
    · rw [ht1] at ht'; simp [stepTerm] at ht'
    · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'; rw [← ht'] at ho; exact ho
    · rw [ht1] at ht'; simp [stepTerm] at ht'
  · intro hevmSt
    have hstLog : stepInst S.ctx I env2 st (.base (.evm (.log k) (.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)))) =
        .exit .static := by simp [stepInst, hevmArgsEval, hevmSt, Fe.Sonatina.H.Val.isScalar]
    have hboHalt : bo = .halt (.ends (.error .static)) :=
      hbody_evm_exit hbo2 hstLog
    subst hboHalt; exact hcont

/-- N-side execution of `<Evm as Log>::logK` for both `I.perm = true` and `I.perm = false`. -/
private theorem logK_n_exec {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {k : Nat} {gN ptrN lenN logN : FuncId} {body : Body} {blk : Block}
    {sid0 sid1 sid2 sid3 : Nat} {np nl nl256 nlog : ValueId}
    {sp0 sp1 sp3 : String} {ap0 al0 sc : Fe.IR.Operand} {toTy : TypeId} {logArgs : Array Fe.IR.Operand}
    {fnLog : Fe.IR.Func} {logBi : Builtin} {psLog : Array TypeId} {resLog : TypeId} {taLog : Array TypeId}
    {s : InterpState} {w : World} {cSlice addr : Nat} {evmRef : Ref} {topics : List Nat}
    (hbN : bodyOf P gN = some body)
    (hsb : simpleBody P body (k + 2) [0, 1] = true)
    (h0 : body.blocks[0]? = some blk)
    (hstmts : blk.statements = #[⟨sid0, .define np (.call sp0 ptrN #[ap0] #[])⟩,
      ⟨sid1, .define nl (.call sp1 lenN #[al0] #[])⟩,
      ⟨sid2, .define nl256 (.scalarCast sc toTy)⟩,
      ⟨sid3, .define nlog (.call sp3 logN logArgs #[])⟩])
    (htm : blk.terminator = .return none)
    (hnplt : np < body.values.size) (hnllt : nl < body.values.size)
    (hnl256lt : nl256 < body.values.size) (hnloglt : nlog < body.values.size)
    (hnpge : k + 2 ≤ np) (hnlge : k + 2 ≤ nl) (hnl256ge : k + 2 ≤ nl256)
    (hnlne : nl ≠ np) (hnl256ne : nl256 ≠ np)
    (hap0 : ap0.value = 1) (hal0 : al0.value = 1) (hsc : sc.value = nl)
    (htoTy : Fe.Link2.Events.isIntTy P toTy 256 false = true)
    (hnlTy : (match body.values[nl]? with | some vi => Fe.Link2.Events.isIntTy P vi.ty 256 false | none => false) = true)
    (hfnLog : P.funcs[logN]? = some fnLog)
    (hfkLog : fnLog.kind = .intrinsic (.builtin logBi) psLog resLog taLog)
    (hbiEq : logBi = .Log0 ∨ logBi = .Log1 ∨ logBi = .Log2 ∨ logBi = .Log3 ∨ logBi = .Log4)
    (hpsSz : psLog.size = k + 2)
    (hpsAll : psLog.all (fun p => P.types[p]?.isSome) = true)
    (hps0Ptr : isPtrTy P (unwrapViewTy P psLog[0]!) = true)
    (hpsInts : (List.range (k + 1)).all (fun j => Fe.Link2.Events.isIntTy P (unwrapViewTy P psLog[j + 1]!) 256 false) = true)
    (hlogArgs : logArgs.toList.map (·.value) = np :: nl256 :: (List.range k).map (· + 2))
    (hptrN : Fe.Link2.sliceFieldLoadNOk P ptrN 0 = true)
    (hlenN : Fe.Link2.sliceFieldLoadNOk P lenN 1 = true)
    (hcSlice : s.cells[cSlice]? = some (some (.agg #[.ptr addr, .int 32])))
    (hevm : plainRef evmRef = true)
    (htlen : topics.length = k)
    (htlt : ∀ t ∈ topics, t < 2 ^ 256) :
    let argsN : Array Value := #[.ref evmRef, .ref (.cell cSlice [])] ++ (topics.map (fun t : Nat => Value.int (Int.ofNat t))).toArray
    (∀ w', ((specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 32)).exec I w = some (.ok ((), w')) →
      ∀ rest, ReturnsTo P (specHost regionLen creations) I gN argsN #[] rest s w unitValue s w') ∧
    (((specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 32)).exec I w = some (.error .static) →
      ∀ rest, ExitsWith P (specHost regionLen creations) I gN argsN #[] rest s w .static) := by
  intro argsN
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hvsz : k + 2 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
    exact hsb.1.2
  have hptrBodySome : (nBodyOf P ptrN).isSome = true := by
    unfold Fe.Link2.sliceFieldLoadNOk at hptrN
    cases hbn : nBodyOf P ptrN with | none => simp [hbn] at hptrN | some _ => simp
  have hlenBodySome : (nBodyOf P lenN).isSome = true := by
    unfold Fe.Link2.sliceFieldLoadNOk at hlenN
    cases hbn : nBodyOf P lenN with | none => simp [hbn] at hlenN | some _ => simp
  let envInit : Array (Option Value) :=
    (List.range (k + 2)).foldl (fun env i => env.setIfInBounds i (some argsN[i]!)) (Array.replicate body.values.size none)
  let fr0 : Frame :=
    { func := gN, body := body, block := 0, stmt := 0, env := envInit,
      roots := #[], borrows := #[], pending := none, sessions := #[],
      flags := (body.drops.map (·.flags)).getD #[] }
  let fr1 := (fr0.setVal np (.ptr addr)).succ
  let fr2 := (fr1.setVal nl (.int 32)).succ
  let fr3 := (fr2.setVal nl256 (.int 32)).succ
  have hfr0_sz : fr0.env.size = body.values.size := by simp [fr0, envInit, foldl_range_env_size]
  have hfr0_get : ∀ j < k + 2, fr0.env[j]? = some (some argsN[j]!) := fun j hj => by
    simp only [fr0, envInit]
    exact foldl_range_env_get? argsN (k + 2) (Array.replicate body.values.size none) hj (by simp; omega)
  have hprefixN : ∀ rest,
      EnterOk P (specHost regionLen creations) I gN argsN #[] s w fr0 s w ∧
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3 :: rest⟩ s w := by
    intro rest
    have hent0 := enterLogK (host := specHost regionLen creations) (I := I)
      (sliceRef := .cell cSlice []) (s := s) (w := w) hbN hsb htlen hevm rfl
    have hat0 : AtStmt fr0 blk ⟨sid0, .define np (.call sp0 ptrN #[ap0] #[])⟩ :=
      ⟨hfl, by simp [fr0, h0], by simp [fr0, hstmts], rfl⟩
    have hargs0 : (#[ap0] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
        (pure #[.ref (.cell cSlice [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      have h1 : fr0.env[1]? = some (some (.ref (.cell cSlice []))) := by simpa [argsN] using hfr0_get 1 (by omega)
      simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, hap0, h1, pure_bind, map_pure]
    have hst0 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (w := w) (rest := rest) hat0 hargs0 hptrBodySome (by rw [hfr0_sz]; exact hnplt) rfl
      (Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I) (w := w) hptrN hcSlice rfl _)
    have hat1 : AtStmt fr1 blk ⟨sid1, .define nl (.call sp1 lenN #[al0] #[])⟩ :=
      ⟨hfl, by simp [fr1, fr0, h0], by simp [fr1, fr0, hstmts], rfl⟩
    have hargs1 : (#[al0] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
        (pure #[.ref (.cell cSlice [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      have h1 : fr1.env[1]? = some (some (.ref (.cell cSlice []))) := by
        simp only [fr1, succ_env]; rw [setVal_env_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by omega : 1 < k + 2) hnpge))]; simpa [argsN] using hfr0_get 1 (by omega)
      simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, hal0, h1, pure_bind, map_pure]
    have hst1 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (w := w) (rest := rest) hat1 hargs1 hlenBodySome (by simp [fr1, Frame.setVal, hfr0_sz, hnllt]) rfl
      (Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I) (w := w) hlenN hcSlice rfl _)
    have hat2 : AtStmt fr2 blk ⟨sid2, .define nl256 (.scalarCast sc toTy)⟩ :=
      ⟨hfl, by simp [fr2, fr1, fr0, h0], by simp [fr2, fr1, fr0, hstmts], rfl⟩
    cases hvinl : body.values[nl]? with
    | none => simp [hvinl] at hnlTy
    | some vinl =>
      rw [hvinl] at hnlTy
      have hwrap32 : (Fe.Sem.IntTy.mk 256 false).wrap 32 = 32 := by
        simp [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern]
      have hst2 := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I)
        (rest := rest) (s := s) (w := w) (srcTy := vinl.ty) (bits1 := 256) (sg1 := false) (bits2 := 256) (sg2 := false) (a := 32) hat2
        (by rw [hsc]; simp only [fr2, succ_env]; rw [setVal_env_self _ (by simp [fr1, Frame.setVal, hfr0_sz, hnllt])])
        (by rw [hsc]; simp [fr2, fr1, fr0, hvinl]) hnlTy htoTy (by simp [fr2, fr1, Frame.setVal, hfr0_sz, hnl256lt])
      rw [hwrap32] at hst2
      exact ⟨hent0, Steps.trans hst0 (Steps.trans hst1 (.single hst2))⟩
  let logArgVals : Array Value := #[.ptr addr, .int 32] ++ (topics.map (fun t : Nat => Value.int (Int.ofNat t))).toArray
  have hlogArgVals_sz : logArgVals.size = k + 2 := by simp [logArgVals, htlen]
  have hargs3 : logArgs.mapM (fun o => fr3.value o.value) =
      (pure logArgVals : InterpM Fe.EVM.Env World (Array Value)) := by
    have hnp3 : fr3.env[np]? = some (some (.ptr addr)) := by
      simp only [fr3, succ_env]; rw [setVal_env_ne _ hnl256ne]
      simp only [fr2, succ_env]; rw [setVal_env_ne _ hnlne]
      simp only [fr1, succ_env]; rw [setVal_env_self _ (by rw [hfr0_sz]; exact hnplt)]
    have hnl3 : fr3.env[nl256]? = some (some (.int 32)) := by
      simp only [fr3, succ_env]; rw [setVal_env_self _ (by simp [fr2, fr1, Frame.setVal, hfr0_sz, hnl256lt])]
    have htop3 : ∀ j (hj : j < k), fr3.env[j + 2]? = some (some (.int (Int.ofNat (topics[j]'(by omega))))) := by
      intro j hj
      have hj2 : j + 2 < k + 2 := by omega
      simp only [fr3, succ_env]; rw [setVal_env_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj2 hnl256ge))]
      simp only [fr2, succ_env]; rw [setVal_env_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj2 hnlge))]
      simp only [fr1, succ_env]; rw [setVal_env_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj2 hnpge))]
      rw [hfr0_get (j + 2) hj2]
      have hget : argsN[j + 2]! = .int (Int.ofNat (topics[j]'(by omega))) := by
        have hlt : j + 2 < argsN.size := by simp [argsN, htlen]; omega
        rw [getElem!_pos argsN (j + 2) hlt]
        dsimp only [argsN]
        rw [Array.getElem_append_right (by simp)]
        simp
      rw [hget]
    have hlist : logArgs.toList.mapM (fun o => fr3.value o.value) =
        (pure (.ptr addr :: .int 32 :: topics.map (fun t : Nat => Value.int (Int.ofNat t))) : InterpM Fe.EVM.Env World (List Value)) := by
      rcases hl : logArgs.toList with _ | ⟨o0, _ | ⟨o1, oRest⟩⟩
      · rw [hl] at hlogArgs; cases hlogArgs
      · rw [hl] at hlogArgs; cases hlogArgs
      · rw [hl] at hlogArgs; simp only [List.map_cons, List.cons.injEq] at hlogArgs
        obtain ⟨ho0, ho1, hoRest⟩ := hlogArgs
        simp only [List.mapM_cons, Frame.value, ho0, ho1, hnp3, hnl3, pure_bind]
        have hlenOs : oRest.length = k := by
          have := congrArg List.length hoRest; simp at this; exact this
        have htake : ∀ (n : Nat) (hn : n ≤ k),
            (oRest.take n).mapM (fun o => fr3.value o.value) =
            (pure ((topics.take n).map (fun t : Nat => Value.int (Int.ofNat t))) : InterpM Fe.EVM.Env World (List Value)) := by
          intro n hn; induction n with
          | zero => simp
          | succ m ihm =>
            have hm : m < oRest.length := by omega
            have htm : m < topics.length := by omega
            rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem htm,
                List.map_append, List.map_singleton, List.mapM_append, ihm (by omega)]
            have hvm : (oRest[m]'hm).value = m + 2 := by
              have hget := congrArg (·[m]?) hoRest
              have hmk : m < ((List.range k).map (· + 2)).length := by simp; omega
              rw [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hmk] at hget
              simpa using hget
            simp [List.mapM_cons, List.mapM_nil, Frame.value, hvm, htop3 m (by omega)]
        have hf := htake k (Nat.le_refl _)
        have hf' : oRest.mapM (fun o => fr3.value o.value) = (pure (topics.map (fun t : Nat => Value.int (Int.ofNat t))) : InterpM Fe.EVM.Env World (List Value)) := by
          have h1 : oRest.take k = oRest := by rw [← hlenOs, List.take_length]
          have h2 : topics.take k = topics := by rw [← htlen, List.take_length]
          rwa [h1, h2] at hf
        simp only [Frame.value] at hf'
        rw [hf']; simp
    rw [Array.mapM_eq_mapM_toList, hlist]
    simp [logArgVals]
  have hscLog : ((scalarArgs P (specHost regionLen creations) false psLog logArgVals).run s).run =
      pure (.ok ((psLog.map (unwrapViewTy P), logArgVals), s)) := by
    apply scalarArgs_nonRef psLog logArgVals s (by omega)
    · intro i hi
      have := (Array.all_eq_true.mp hpsAll) i hi
      rw [getElem!_pos psLog i hi]; exact this
    · intro i hi
      rw [getElem!_pos logArgVals i hi]
      cases i with
      | zero =>
        have h0' : logArgVals[0]'hi = .ptr addr := by simp [logArgVals]
        rw [h0']; rintro ⟨_, h⟩; cases h
      | succ i' =>
        cases i' with
        | zero =>
          have h1' : logArgVals[1]'hi = .int 32 := by simp [logArgVals]
          rw [h1']; rintro ⟨_, h⟩; cases h
        | succ j =>
          have hj : j < topics.length := by omega
          have hget : logArgVals[j + 2]'hi = .int (Int.ofNat (topics[j]'hj)) := by
            dsimp only [logArgVals]; rw [Array.getElem_append_right (by simp)]; simp
          rw [hget]; rintro ⟨_, h⟩; cases h
  have hword0 : (toWord P (unwrapViewTy P psLog[0]!) (.ptr addr) : InterpM Fe.EVM.Env World Nat) = pure addr :=
    toWord_ptr_ok hps0Ptr
  have hword1 : (toWord P (unwrapViewTy P psLog[1]!) (.int 32) : InterpM Fe.EVM.Env World Nat) = pure 32 := by
    have h1 := (List.all_eq_true.mp hpsInts) 0 (List.mem_range.mpr (by omega))
    exact toWord_int256_ok h1 lt_2_256_of_32
  have hwordTopics : ((List.range (logArgVals.size - 2)).toArray.mapM fun j => do
      toWord P (← expectSome "builtin parameter" (psLog.map (unwrapViewTy P))[j + 2]?)
        (← expectSome "builtin argument" logArgVals[j + 2]?)) =
      (pure topics.toArray : InterpM Fe.EVM.Env World (Array Nat)) := by
    have hsz2 : logArgVals.size - 2 = k := by omega
    rw [hsz2, Array.mapM_eq_mapM_toList]
    have htoL : (List.range k).toArray.toList = List.range k := rfl
    rw [htoL]
    suffices ∀ (n : Nat) (hn : n ≤ k),
        (List.range n).mapM (fun j => do
          toWord P (← expectSome "builtin parameter" (psLog.map (unwrapViewTy P))[j + 2]?)
            (← expectSome "builtin argument" logArgVals[j + 2]?)) =
        (pure (topics.take n) : InterpM Fe.EVM.Env World (List Nat)) by
      rw [this k (Nat.le_refl _), ← htlen, List.take_length]; rfl
    intro n hn; induction n with
    | zero => simp
    | succ m ihm =>
      have hm : m < k := by omega
      have htm : m < topics.length := by omega
      rw [List.range_succ, List.mapM_append, ihm (by omega), List.take_succ_eq_append_getElem htm]
      have hp_m : (psLog.map (unwrapViewTy P))[m + 2]? = some (unwrapViewTy P psLog[m + 2]!) := by
        rw [Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some, getElem!_pos psLog (m + 2) (by omega)]
      have ha_m : logArgVals[m + 2]? = some (.int (Int.ofNat (topics[m]'htm))) := by
        rw [Array.getElem?_eq_getElem (by omega)]
        congr 1; dsimp only [logArgVals]; rw [Array.getElem_append_right (by simp)]; simp
      have hint_m : Fe.Link2.Events.isIntTy P (unwrapViewTy P psLog[m + 2]!) 256 false = true := by
        have := (List.all_eq_true.mp hpsInts) (m + 1) (List.mem_range.mpr (by omega))
        simpa [Nat.add_assoc] using this
      have htw_m := toWord_int256_ok hint_m (htlt _ (List.getElem_mem htm))
      have hstep : (fun j => do
          let a ← expectSome "builtin parameter" (psLog.map (unwrapViewTy P))[j + 2]?
          let b ← expectSome "builtin argument" logArgVals[j + 2]?
          toWord P a b) m = (pure (topics[m]'htm) : InterpM Fe.EVM.Env World Nat) := by
        simp only [hp_m, ha_m, expectSome_some, pure_bind]; exact htw_m
      simp only [List.mapM_cons, List.mapM_nil, hstep, pure_bind]
  have hintEval : ∀ (w'res : Option (Except (Exit World) (Unit × World))),
      ((specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 32)).exec I w = w'res →
      (((intrinsic P (specHost regionLen creations) (.builtin logBi) psLog resLog taLog logArgVals).run s).run).exec I w =
        match w'res with
        | some (.ok ((), w')) => some (.ok (.ok (unitValue, s), w'))
        | some (.error ex) => some (.error ex)
        | none => none := by
    intro w'res hlogExec
    have hp0 : (psLog.map (unwrapViewTy P))[0]? = some (unwrapViewTy P psLog[0]!) := by
      rw [Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some, getElem!_pos psLog 0 (by omega)]
    have hp1 : (psLog.map (unwrapViewTy P))[1]? = some (unwrapViewTy P psLog[1]!) := by
      rw [Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some, getElem!_pos psLog 1 (by omega)]
    have ha0 : logArgVals[0]? = some (.ptr addr) := by simp [logArgVals]
    have ha1 : logArgVals[1]? = some (.int 32) := by simp [logArgVals]
    have hor0 : ((psLog.map (unwrapViewTy P))[0]? <|> some resLog) = some (unwrapViewTy P psLog[0]!) := by
      rw [hp0]; rfl
    have hmemR : (((liftHost ((specHost regionLen creations).memRead addr 32) : InterpM Fe.EVM.Env World ByteArray).run s).run).exec I w =
        some (.ok (.ok (w.memory.readWithPadding addr 32, s), w)) := rfl
    rcases hbiEq with rfl | rfl | rfl | rfl | rfl <;> (
      unfold intrinsic
      simp only [hpsSz, hlogArgVals_sz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      rw [hscLog]
      simp only [Fe.M.exec_pure, hor0, expectSome_some, pure_bind, StateT.run_pure, ExceptT.run_pure]
      simp only [hwordTopics, hp0, hp1, ha0, ha1, expectSome_some, pure_bind, hword0, hword1,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_bind]
      rw [hmemR]
      dsimp only
      rw [Fe.M.exec_bind]
      have hlogL : (((liftHost ((specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 32)) : InterpM Fe.EVM.Env World Unit).run s).run).exec I w =
          Option.map (fun r => match r with | .error f => .error f | .ok (u, w') => .ok (.ok (u, s), w')) w'res := by
        change (((fun a => Except.ok (a, s)) <$> (specHost regionLen creations).log topics.toArray (w.memory.readWithPadding addr 32)).exec I w) = _
        rw [Fe.M.exec_map, hlogExec]
        clear hlogExec
        cases w'res with
        | none => rfl
        | some r => cases r with | error _ => rfl | ok _ => rfl
      rw [hlogL]
      clear hlogExec hlogL
      cases w'res with
      | none => rfl
      | some r => cases r with
        | error ex => rfl
        | ok p => cases p with | mk u w' => cases u; rfl)
  constructor
  · intro w' hspecOk rest
    obtain ⟨hent0, hpre⟩ := hprefixN rest
    have hat3 : AtStmt fr3 blk ⟨sid3, .define nlog (.call sp3 logN logArgs #[])⟩ :=
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, h0], by simp [fr3, fr2, fr1, fr0, hstmts], rfl⟩
    have hst3 := step_call_log_ok (rest := rest) hat3 hargs3 hfnLog hfkLog hbiEq ⟨_, hscLog⟩ (hintEval _ hspecOk)
      (by simp [fr3, fr2, fr1, Frame.setVal, hfr0_sz, hnloglt])
    let fr4 := (fr3.setVal nlog unitValue).succ
    refine ⟨fr0, s, w, fr4, hent0, Steps.trans hpre (.single hst3), ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
      by simp [fr4, fr3, fr2, fr1, fr0, h0], by simp [fr4, fr3, fr2, fr1, fr0, hstmts], htm, rfl⟩
  · intro hspecSt rest
    obtain ⟨hent0, hpre⟩ := hprefixN rest
    have hat3 : AtStmt fr3 blk ⟨sid3, .define nlog (.call sp3 logN logArgs #[])⟩ :=
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, h0], by simp [fr3, fr2, fr1, fr0, hstmts], rfl⟩
    have hex3 := step_call_log_exit (rest := rest) hat3 hargs3 hfnLog hfkLog hbiEq ⟨_, hscLog⟩ (hintEval _ hspecSt)
    exact .inr ⟨fr0, s, w, ⟨fr3 :: rest⟩, s, w, hent0, hpre, hex3⟩

/-- Soundness of `<Evm as Log>::logK` (`k ∈ {0, 1, 2, 3, 4}`), handling BOTH `I.perm = true` (returns `unitValue`/`[]`
    and pushes the identical `LogEntry` preserving `StRel`) AND `I.perm = false` (exits `.static` on both U and N). -/
theorem logK_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {k : Nat} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {b slBlk cSlice : Nat} {e : HeapEntry} {evmRef : Ref} {topics : List Nat}
    (hok : logKOk P S.module k gU gN = true)
    (hrel : StRel G s w st)
    (heG : e ∈ G.heap) (hbe : e.block = b) (helen : e.len = 32)
    (hwr : ∀ j < 32, Written G b j)
    (hobjSl : ObjBlock st slBlk 64)
    (hwr0 : (st.cellsAt slBlk 0 32).all MByte.written = true)
    (hld0 : st.load slBlk 0 (.int 256) = some (.ptr b 0))
    (hwr1 : (st.cellsAt slBlk 32 32).all MByte.written = true)
    (hld1 : st.load slBlk 32 (.int 256) = some (.int 256 32))
    (hcSlice : s.cells[cSlice]? = some (some (.agg #[.ptr e.addr, .int 32])))
    (hevm : plainRef evmRef = true)
    (htlen : topics.length = k)
    (htlt : ∀ t ∈ topics, t < 2 ^ 256)
    (hrun : ExecFunc S I gU (.ptr slBlk 0 :: topics.map (.int 256)) st o) :
    let argsN : Array Value := #[.ref evmRef, .ref (.cell cSlice [])] ++ (topics.map (fun t : Nat => Value.int (Int.ofNat t))).toArray
    (I.perm = true →
      let bs := w.memory.readWithPadding e.addr 32
      let logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, bs⟩
      let w' : World := { w with logs := w.logs.push logEntry }
      let st' : Fe.Sonatina.H.State := { st with world := { st.world with logs := st.world.logs.push logEntry } }
      o = .ret [] st' ∧ StRel G s w' st' ∧
      ∀ rest, ReturnsTo P (specHost regionLen creations) I gN argsN #[] rest s w unitValue s w') ∧
    (I.perm = false →
      o = .halt (.ends (.error .static)) ∧
      ∀ rest, ExitsWith P (specHost regionLen creations) I gN argsN #[] rest s w .static) := by
  intro argsN
  unfold logKOk at hok
  cases hbi : logBuiltinOf k with
  | none => simp [hbi] at hok
  | some logBi =>
    have hk4 : k ≤ 4 := by
      unfold logBuiltinOf at hbi
      match k with | 0 | 1 | 2 | 3 | 4 => omega | n + 5 => cases hbi
    have hbiEq : logBi = .Log0 ∨ logBi = .Log1 ∨ logBi = .Log2 ∨ logBi = .Log3 ∨ logBi = .Log4 := by
      unfold logBuiltinOf at hbi
      match k with
      | 0 => cases hbi; exact .inl rfl
      | 1 => cases hbi; exact .inr (.inl rfl)
      | 2 => cases hbi; exact .inr (.inr (.inl rfl))
      | 3 => cases hbi; exact .inr (.inr (.inr (.inl rfl)))
      | 4 => cases hbi; exact .inr (.inr (.inr (.inr rfl)))
      | n + 5 => cases hbi
    cases hu : uSingleBlock? S.module gU with
    | none => simp [hbi, hu] at hok
    | some uPair =>
    cases hbN : bodyOf P gN with
    | none => simp [hbi, hu, hbN] at hok
    | some body =>
      rw [hbi, hu, hbN] at hok
      rcases uPair with ⟨uParams, b1⟩
      cases uParams with
      | nil => cases hok
      | cons vSlice topicParams =>
        dsimp only at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨_, htparLen⟩, _⟩, hsb⟩, _⟩, hrest⟩ := hok
        split at hrest; swap; · cases hrest
        rename_i vPtr ptrU aS0 vLen lenU aS1 k' evmArgs blk hbd1 ht1 h0
        simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
        obtain ⟨⟨⟨⟨⟨haS0, haS1⟩, hk'⟩, hevmArgs⟩, _⟩, hnb⟩ := hrest
        subst haS0; subst haS1; rcases hk'.symm with rfl; subst hevmArgs
        split at hnb; swap; · cases hnb
        rename_i sid0 np sp0 ptrN argsP effsP sid1 nl sp1 lenN argsL effsL sid2 nl256 sc toTy sid3 nlog sp3 logN logArgs logEffs hss htm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hnb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnplt, hnllt⟩, hnl256lt⟩, hnloglt⟩, hnpge⟩, hnlge⟩, hnl256ge⟩, hnlne⟩, hnl256ne⟩,
          hcaP⟩, hcaL⟩, hlogEffs⟩, hsc⟩, htoTy⟩, hnlTy⟩, hlogFn⟩, hlogArgs⟩, hptrOk⟩, hlenOk⟩ := hnb
        obtain ⟨ap0, rfl, rfl, hap0⟩ := callArgsIs_1 hcaP
        obtain ⟨al0, rfl, rfl, hal0⟩ := callArgsIs_1 hcaL
        subst hlogEffs
        have hstmts : blk.statements =
            #[⟨sid0, .define np (.call sp0 ptrN #[ap0] #[])⟩,
              ⟨sid1, .define nl (.call sp1 lenN #[al0] #[])⟩,
              ⟨sid2, .define nl256 (.scalarCast sc toTy)⟩,
              ⟨sid3, .define nlog (.call sp3 logN logArgs #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hptrU : Fe.Link2.sliceFieldLoadUOk S.module ptrU 0 = true := (Bool.and_eq_true _ _).mp hptrOk |>.1
        have hptrN : Fe.Link2.sliceFieldLoadNOk P ptrN 0 = true := (Bool.and_eq_true _ _).mp hptrOk |>.2
        have hlenU : Fe.Link2.sliceFieldLoadUOk S.module lenU 1 = true := (Bool.and_eq_true _ _).mp hlenOk |>.1
        have hlenN : Fe.Link2.sliceFieldLoadNOk P lenN 1 = true := (Bool.and_eq_true _ _).mp hlenOk |>.2
        cases hfnLog : P.funcs[logN]? with
        | none => simp [hfnLog] at hlogFn
        | some fnLog =>
          rw [hfnLog] at hlogFn; dsimp only at hlogFn
          cases hfkLog : fnLog.kind with
          | body _ _ _ _ _ => simp [hfkLog] at hlogFn
          | intrinsic ikLog psLog resLog taLog =>
            rw [hfkLog] at hlogFn
            cases ikLog with
            | builtin biLog =>
              dsimp only at hlogFn
              simp only [Bool.and_eq_true, beq_iff_eq] at hlogFn
              obtain ⟨⟨⟨⟨hbiLog, hpsSz⟩, hpsAll⟩, hps0Ptr⟩, hpsInts⟩ := hlogFn
              have hbiEq' := builtin_beq_eq hbiLog; subst biLog
              obtain ⟨hUok, hUst⟩ := logK_u_exec hu htparLen htlen hbd1 ht1 hptrU hlenU hobjSl hwr0 hld0 hwr1 hld1 hrun
              obtain ⟨hNok, hNst⟩ := logK_n_exec (regionLen := regionLen) (creations := creations) (I := I) (w := w)
                hbN hsb h0 hstmts htm hnplt hnllt hnl256lt hnloglt hnpge hnlge hnl256ge hnlne hnl256ne
                hap0 hal0 hsc htoTy hnlTy hfnLog hfkLog hbiEq hpsSz hpsAll hps0Ptr hpsInts hlogArgs
                hptrN hlenN hcSlice hevm htlen htlt
              constructor
              · intro hperm
                have ⟨hevmOk, hspecOk, hrel'⟩ :=
                  StRel.logRange (regionLen := regionLen) (creations := creations)
                    hrel heG (off := 0) (n := 32) (by omega) lt_2_256_of_32 (by simp [hbe]; exact hwr) hk4 htlen hperm
                rw [hbe] at hevmOk; rw [Nat.add_zero] at hevmOk hspecOk hrel'
                exact ⟨hUok _ hevmOk, hrel', hNok _ hspecOk⟩
              · intro hperm
                have ⟨hevmSt, hspecSt⟩ :=
                  StRel.logRange_static (w := w) (st := st) (I := I) (regionLen := regionLen) (creations := creations)
                    (p := .ptr b 0) (n := 32) (k := k) (topics := topics) (bs := w.memory.readWithPadding e.addr 32)
                    hk4 htlen hperm
                exact ⟨hUst hevmSt, hNst hspecSt⟩
            | _ => simp at hlogFn

/-! ## Section 6: `reachesEmptyRet_exec` -/

theorem reachesEmptyRet_exec {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {env : HEnv} {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut} :
    ∀ {fuel bid : Nat}, reachesEmptyRet f fuel bid = true →
      ExecBlocks S I f env prev bid st o → o = .ret [] st
  | 0, _, h, _ => by cases h
  | fuel + 1, bid, h, hex => by
    unfold reachesEmptyRet at h
    cases hb : f.block? bid with
    | none => simp [hb] at h
    | some b =>
      rw [hb] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hne
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hne
        obtain ⟨hph, hbd⟩ := hne
        obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb (List.isEmpty_iff.mp hph) hex
        rw [List.isEmpty_iff.mp hbd] at hbo
        have hboEq := hbody_nil_eq hbo; subst hboEq; dsimp only at hcont
        cases ht : b.term with
        | base bt =>
          cases bt with
          | ret rvs =>
            cases rvs with
            | nil =>
              rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
              · rw [ht] at ht'; simp [stepTerm] at ht'
              · rw [ht] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'; rw [← ht'] at ho; exact ho
              · rw [ht] at ht'; simp [stepTerm] at ht'
            | cons _ _ => simp [ht] at h
          | jump nxt =>
            rw [ht] at h
            rcases hcont with ⟨d, ht', hnx⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
            · rw [ht] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'
              exact reachesEmptyRet_exec h hnx
            · rw [ht] at ht'; simp [stepTerm] at ht'
            · rw [ht] at ht'; simp [stepTerm] at ht'
          | _ => simp [ht] at h
        | _ => simp [ht] at h

end Fe.Link2.Events
