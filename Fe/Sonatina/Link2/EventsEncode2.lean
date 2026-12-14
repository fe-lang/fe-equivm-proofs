import Fe.Sonatina.Link2.EventsEncode
import Fe.Sonatina.Link2.MappingSlotBody

/-!
# Link 2 M4: ABI Frame, Scalar/Tuple Encoders, and `encode_abi_payload` Soundness

Continuation of `Fe.Sonatina.Link2.EventsEncode`:
- Section 0: Reusable N-IR & H-IR step helpers.
- Section 1: `AbiFrame` helpers (`from_raw_parts`, `slice`, `tail`, `store_word`).
- Section 2: Static scalar & 1-tuple encoders (`scalarEncode`, `encodeFieldStatic`, `tupleEncode1`).
- Section 3: Payload size (`dynamic_payload_size`, `payload_size`, `abi_payload_size`),
  `allocation_len`, `encode_alloc`, and `encode_abi_payload`.
-/

namespace Fe.Link2.Events

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina.H Fe.Link2

/-! ## Section 0: Reusable N-IR & H-IR helpers -/

theorem isCapViewStruct_spec {P : Program} {ty : TypeId} {n : Nat}
    (h : isCapViewStruct P ty n = true) :
    ∃ cinfo sty sinfo fts,
      P.types[ty]? = some cinfo ∧
      cinfo.kind = .capability .view sty ∧
      P.types[sty]? = some sinfo ∧
      fieldTys sinfo = some fts ∧
      fts.size = n := by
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
          | struct fs =>
            rw [hsk] at h; simp only [beq_iff_eq] at h
            exact ⟨ci, sty, si, fs.map (·.ty), rfl, hck, hsi, by simp [fieldTys, hsk], by simp [h]⟩
          | tuple ts =>
            rw [hsk] at h; simp only [beq_iff_eq] at h
            exact ⟨ci, sty, si, ts, rfl, hck, hsi, by simp [fieldTys, hsk], h⟩
          | _ => rw [hsk] at h; cases h
      | _ => cases h
    | _ => rw [hck] at h; cases h

theorem isCapTy_spec {P : Program} {ty : TypeId} (h : isCapTy P ty = true) :
    ∃ cinfo ck sty, P.types[ty]? = some cinfo ∧ cinfo.kind = .capability ck sty := by
  unfold isCapTy at h
  cases hci : P.types[ty]? with
  | none => simp [hci] at h
  | some ci =>
    rw [hci] at h; dsimp only at h
    cases hck : ci.kind with
    | capability ck sty => exact ⟨ci, ck, sty, rfl, hck⟩
    | _ => rw [hck] at h; cases h

theorem isNarrowUnsignedOrBoolN_spec {P : Program} {ty : TypeId}
    (h : isNarrowUnsignedOrBoolN P ty = true) :
    ∃ ti, P.types[ty]? = some ti ∧
      (ti.kind = .bool ∨ ∃ bits, 0 < bits ∧ bits ≤ 256 ∧ ti.kind = .int bits false) := by
  unfold isNarrowUnsignedOrBoolN at h
  cases hti : P.types[ty]? with
  | none => simp [hti] at h
  | some ti =>
    rw [hti] at h; dsimp only at h
    cases hk : ti.kind with
    | bool => exact ⟨ti, rfl, .inl hk⟩
    | int bits sg =>
      rw [hk] at h
      cases sg with
      | false =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨ti, rfl, .inr ⟨bits, h.1, h.2, hk⟩⟩
      | true => cases h
    | _ => rw [hk] at h; cases h

theorem place_cap_field_eq {pl : Fe.IR.Place} {car k : Nat}
    (hB : (pl.base == .capabilityTarget car) = true)
    (hP : (pl.path == #[.field k]) = true) :
    pl = ⟨.capabilityTarget car, #[.field k], pl.ty⟩ := by
  cases pl with | mk b p t =>
  dsimp only at hB hP
  have hbE : b = .capabilityTarget car := by
    cases b with | capabilityTarget j => exact congrArg _ (beq_iff_eq.mp hB) | _ => cases hB
  have hpE : p = #[.field k] := by
    cases hpL : p.toList with
    | nil => rw [← Array.toArray_toList (xs := p), hpL] at hP; cases hP
    | cons s0 rest =>
      cases rest with
      | nil =>
        rw [← Array.toArray_toList (xs := p), hpL] at hP
        cases s0 with
        | field j =>
          have hj : j = k := by
            have h1 : (instBEqStep.beq (.field j) (.field k)) = true := by
              simpa [BEq.beq, Array.isEqv, Array.isEqvAux] using hP
            simpa [instBEqStep.beq] using h1
          subst hj
          exact array_eq_singleton (by simp [← Array.length_toList, hpL])
            (by rw [← Array.getElem?_toList, hpL]; rfl)
        | index _ | variantField _ _ | entry _ =>
          simp [BEq.beq, Array.isEqv, Array.isEqvAux, instBEqStep.beq] at hP
      | cons _ _ => rw [← Array.toArray_toList (xs := p), hpL] at hP; cases hP
  rw [hbE, hpE]

theorem bindVals_empty_three {structs : List (String × List Fe.Sonatina.Ty)} {env' : HEnv}
    {v0 v1 v2 : Nat} {t0 t1 t2 : Fe.Sonatina.Ty} {x0 x1 x2 : Fe.Sonatina.H.Val}
    (h : bindVals structs ({} : HEnv) [(v0, t0), (v1, t1), (v2, t2)] [x0, x1, x2] = some env') :
    env' = ((({} : HEnv).insert v0 x0).insert v1 x1).insert v2 x2 := by
  unfold bindVals at h; split at h
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
    exact h.symm
  · cases h

theorem nodupAll_dst_ne_param {f : HFunc} {params : List (Nat × Fe.Sonatina.Ty)}
    {bid : Nat} {blk : HBlock} {s : HStmt} {d : Nat × Fe.Sonatina.Ty} {p : Nat × Fe.Sonatina.Ty}
    (hnd : (params.map (·.1) ++ f.blocks.flatMap (fun b => b.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup)
    (hblk : f.block? bid = some blk) (hs : s ∈ blk.body) (hd : d ∈ s.dsts) (hp : p ∈ params) :
    d.1 ≠ p.1 := by
  have hmem : blk ∈ f.blocks := by unfold HFunc.block? at hblk; exact List.mem_of_find?_eq_some hblk
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro heq
  exact hdisj d.1 (List.mem_map.mpr ⟨p, hp, heq.symm⟩) d.1
    (List.mem_flatMap.mpr ⟨blk, hmem, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩) rfl

theorem nodupAll_block_nodup {f : HFunc} {params : List (Nat × Fe.Sonatina.Ty)}
    {bid : Nat} {blk : HBlock}
    (hnd : (params.map (·.1) ++ f.blocks.flatMap (fun b => b.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup)
    (hblk : f.block? bid = some blk) :
    (blk.body.flatMap (fun s => s.dsts.map (·.1))).Nodup := by
  have hmem : blk ∈ f.blocks := by unfold HFunc.block? at hblk; exact List.mem_of_find?_eq_some hblk
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  have h2 := (List.nodup_append.mp hnd).2.1
  rw [hl, List.flatMap_append, List.flatMap_cons] at h2
  exact ((List.nodup_append.mp h2).2.1 |> List.nodup_append.mp).1

theorem hbody_aggMake_step {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {v : Nat} {t ty : Fe.Sonatina.Ty} {args : List AggArg} {vals : List Fe.Sonatina.H.Val}
    {rest : List HStmt} {st : Fe.Sonatina.H.State} {o : BOut}
    (hargs : args.mapM (evalAggArg S.ctx env) = some vals)
    (hbo : ExecBody S I env (⟨[(v, t)], .aggMake ty args⟩ :: rest) st o) :
    ExecBody S I (env.insert v (.agg vals)) rest st o := by
  cases hbo with
  | step hi hbv hrest =>
    dsimp only [stepInst] at hi
    rw [hargs] at hi; dsimp only at hi
    split at hi
    · cases hi; have he := bindVals_one_insert hbv; subst he; exact hrest
    · split at hi
      · cases hi; have he := bindVals_one_insert hbv; subst he; exact hrest
      · cases hi
  | exit hi =>
    dsimp only [stepInst] at hi; rw [hargs] at hi; dsimp only at hi
    split at hi; · cases hi
    · split at hi <;> cases hi
  | ub hi =>
    dsimp only [stepInst] at hi; rw [hargs] at hi; dsimp only at hi
    split at hi; · cases hi
    · split at hi <;> cases hi
  | alloca hs _ _ _ _ _ => cases hs
  | objAlloc hs _ _ _ _ _ => cases hs
  | malloc hs _ _ _ _ _ _ _ => cases hs
  | exhausted hs _ _ _ => cases hs
  | call hs _ _ _ _ => cases hs
  | callHalt hs _ _ => cases hs

theorem nodupAll_dst_ne_param' {f : HFunc} {params : List (Nat × Fe.Sonatina.Ty)}
    {bid : Nat} {blk : HBlock} {v p : Nat}
    (hnd : (params.map (·.1) ++ f.blocks.flatMap (fun b => b.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup)
    (hblk : f.block? bid = some blk)
    (hv : v ∈ blk.body.flatMap (fun s => s.dsts.map (·.1)))
    (hp : p ∈ params.map (·.1)) :
    v ≠ p := by
  have hmem : blk ∈ f.blocks := by unfold HFunc.block? at hblk; exact List.mem_of_find?_eq_some hblk
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro heq; subst heq
  exact hdisj v hp v (List.mem_flatMap.mpr ⟨blk, hmem, hv⟩) rfl

theorem setIfInBounds_getElem?_ne {α : Type} {xs : Array α} {i j : Nat} {v : α} (h : j ≠ i) :
    (xs.setIfInBounds i v)[j]? = xs[j]? := by
  simp [Ne.symm h]

theorem sconstInt?_evalExpr {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {fr : Frame}
    {c : SConst} {k : Nat} (hk : k < 2 ^ 256) (h : sconstInt? P c = some k) :
    (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (.int k, fr) := by
  have his : Fe.Link2.sconstIntIs P c k = true := by
    unfold sconstInt? at h
    unfold Fe.Link2.sconstIntIs
    cases c with
    | value cv =>
      cases cv with
      | int ty lit =>
        dsimp only at h
        split at h; swap; · cases h
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hcond.1, by omega⟩
      | _ => cases h
    | ref _ _ ov =>
      cases ov with
      | none => cases h
      | some cv =>
        cases cv with
        | int ty lit =>
          dsimp only at h
          split at h; swap; · cases h
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hcond.1, by omega⟩
        | _ => cases h
    | _ => cases h
  exact evalExpr_sconstInt hk his

theorem setVal_env_ne (fr : Frame) {v i : ValueId} {val : Value} (h : v ≠ i) :
    (fr.setVal v val).env[i]? = fr.env[i]? := by
  simp [Frame.setVal, h]

theorem setVal_env_self (fr : Frame) {v : ValueId} {val : Value} (h : v < fr.env.size) :
    (fr.setVal v val).env[v]? = some (some val) := by
  simp [Frame.setVal, h]

@[simp] theorem setVal_body (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).body = fr.body := rfl
@[simp] theorem setVal_block (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).block = fr.block := rfl
@[simp] theorem setVal_stmt (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).stmt = fr.stmt := rfl
@[simp] theorem setVal_work (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).work = fr.work := rfl
@[simp] theorem setVal_env_size (fr : Frame) (v : ValueId) (val : Value) : (fr.setVal v val).env.size = fr.env.size := by
  simp [Frame.setVal]
@[simp] theorem succ_body (fr : Frame) : fr.succ.body = fr.body := rfl
@[simp] theorem succ_block (fr : Frame) : fr.succ.block = fr.block := rfl
@[simp] theorem succ_stmt (fr : Frame) : fr.succ.stmt = fr.stmt + 1 := rfl
@[simp] theorem succ_work (fr : Frame) : fr.succ.work = [] := rfl
@[simp] theorem succ_env_size (fr : Frame) : fr.succ.env.size = fr.env.size := rfl
@[simp] theorem goto_body (fr : Frame) (b : BlockId) : (fr.goto b).body = fr.body := rfl
@[simp] theorem goto_block (fr : Frame) (b : BlockId) : (fr.goto b).block = b := rfl
@[simp] theorem goto_stmt (fr : Frame) (b : BlockId) : (fr.goto b).stmt = 0 := rfl
@[simp] theorem goto_work (fr : Frame) (b : BlockId) : (fr.goto b).work = [] := rfl
@[simp] theorem goto_env_size (fr : Frame) (b : BlockId) : (fr.goto b).env.size = fr.env.size := rfl
theorem succ_env (fr : Frame) : fr.succ.env = fr.env := rfl
theorem goto_env (fr : Frame) (b : BlockId) : (fr.goto b).env = fr.env := rfl

theorem steps_store_rootK {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {rk : Nat} {ty : TypeId} {op : Fe.IR.Operand}
    {rinfo : RootInfo} {c : Nat} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.root rk, #[], ty⟩ op⟩)
    (hrinfo : fr.body.roots[rk]? = some rinfo)
    (hroot : fr.roots[rk]? = some (some (.cell c [])))
    (hval : fr.env[op.value]? = some (some val))
    (hc : c < s.cells.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.store ty val)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, Frame.value, hval, placeBase, hrinfo, hroot,
      expectSome_some, pure_bind, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.store ty val)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ { s with cells := s.cells.set! c (some val) } w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      storeRef, StateT.run_map, StateT.run_bind, writeCell_run hc, pure_bind,
      InterpState.setCell, Array.set!_eq_setIfInBounds]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩ { s with cells := s.cells.set! c (some val) } w
      ⟨fr.succ :: rest⟩ { s with cells := s.cells.set! c (some val) } w :=
    stepTo_finish P host I hat.flags hat.block hat.stmt rfl
  exact .step h1 (.step h2 (.single h3))

theorem steps_load_rootK {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {rk : Nat} {v : ValueId} {ty : TypeId} {m : ReadMode}
    {rinfo : RootInfo} {c : Nat} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.root rk, #[], ty⟩ m)⟩)
    (hrinfo : fr.body.roots[rk]? = some rinfo)
    (hroot : fr.roots[rk]? = some (some (.cell c [])))
    (hc : s.cells[c]? = some (some val))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.load v ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hrinfo, hroot, expectSome_some, pure_bind, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rinfo.ty [] (.load v ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v val] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, StateT.run_map, StateT.run_bind, readCell_run hc (by rfl : val.get [] = .ok val), pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v val] } :: rest⟩ s w
      ⟨(fr.setVal v val).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_makeView_rootK {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {rk : Nat} {v : ValueId} {ty : TypeId} {acc : Fe.IR.ViewAccess}
    {rt : RootInfo} {c : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.root rk, #[], ty⟩ acc)⟩)
    (hrt : fr.body.roots[rk]? = some rt)
    (hroot : fr.roots[rk]? = some (some (.cell c [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.borrow v ty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hrt, hroot, expectSome_some, pure_bind, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.borrow v ty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, wholeRef,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v (.ref (.cell c []))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_load_capField_gen {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier : ValueId} {idx : Nat} {fty capTy sty : TypeId} {m : ReadMode}
    {c : Nat} {cinfo sinfo : TypeInfo} {ck : CapabilityKind} {fts : Array TypeId} {ft : TypeId}
    {fields : Array Value} {fv : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.capabilityTarget carrier, #[.field idx], fty⟩ m)⟩)
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c []))))
    (hcarTy : fr.body.values[carrier]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability ck sty)
    (hc : s.cells[c]? = some (some (.agg fields)))
    (hsinfo : P.types[sty]? = some sinfo) (hfts : fieldTys sinfo = some fts)
    (hft : fts[idx]? = some ft) (hfv : fields[idx]? = some fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure capTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[carrier]? with
    | none => simp [h] at hcarTy
    | some vi => simp [h] at hcarTy; subst hcarTy; simp [expectSome_some]
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.load v fty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hcinfo, hck, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.load v fty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
    have hget : (Value.agg fields).get [.field idx] = .ok fv := by simp [Value.get, hfv]
    have hstTy : (stepTy P sty (.field idx) : InterpM Fe.EVM.Env World TypeId) = pure ft :=
      stepTy_field hsinfo (by rw [hfts]; simp [hft])
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hsinfo, pinRef, afterPlace, loadRef, List.nil_append,
      StateT.run_map, StateT.run_bind, readCell_run hc hget, pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
      ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_borrow_capField_ref {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier : ValueId} {idx : Nat} {bty capTy sty : TypeId}
    {prov : Option AddressSpace} {c : Nat} {cinfo sinfo : TypeInfo} {ck : CapabilityKind}
    {fts : Array TypeId} {ft : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.borrow ⟨.capabilityTarget carrier, #[.field idx], bty⟩ .ref prov)⟩)
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c []))))
    (hcarTy : fr.body.values[carrier]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability ck sty)
    (hsinfo : P.types[sty]? = some sinfo) (hfts : fieldTys sinfo = some fts)
    (hft : fts[idx]? = some ft) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c [.field idx]))).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure capTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[carrier]? with
    | none => simp [h] at hcarTy
    | some vi => simp [h] at hcarTy; subst hcarTy; simp [expectSome_some]
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.borrow v bty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hcinfo, hck, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) sty [.field idx] (.borrow v bty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell c [.field idx]))] } :: rest⟩ s w := by
    have hstTy : (stepTy P sty (.field idx) : InterpM Fe.EVM.Env World TypeId) = pure ft :=
      stepTy_field hsinfo (by rw [hfts]; simp [hft])
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hsinfo, pinRef, afterPlace, List.nil_append, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      wholeRef]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v (.ref (.cell c [.field idx]))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (.cell c [.field idx]))).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem steps_load_capEmpty {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier : ValueId} {fty capTy sty : TypeId} {m : ReadMode}
    {c : Nat} {path : List CellStep} {cinfo : TypeInfo} {ck : CapabilityKind}
    {cv fv : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.capabilityTarget carrier, #[], fty⟩ m)⟩)
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c path))))
    (hcarTy : fr.body.values[carrier]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability ck sty)
    (hc : s.cells[c]? = some (some cv)) (hget : cv.get path = .ok fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure capTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[carrier]? with
    | none => simp [h] at hcarTy
    | some vi => simp [h] at hcarTy; subst hcarTy; simp [expectSome_some]
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c path) sty [] (.load v fty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hcinfo, hck, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c path) sty [] (.load v fty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      loadRef, StateT.run_map, StateT.run_bind, readCell_run hc hget, pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
      ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

theorem step_end_empty {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {access : ValueId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .end access⟩)
    (hsess : fr.sessions = #[]) (hbor : fr.borrows = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hnx : (fr.next : InterpM Fe.EVM.Env World Frame) = pure fr.succ :=
    next_eq (fr := fr) hat.flags hat.block hat.stmt
  simp only [execStatement, statementWork, hsess, hbor, Array.find?_empty, hnx, pure_bind]
  rfl

theorem step_define_sub_wrapping {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {lhs rhs : Fe.IR.Operand}
    {a b : Nat} {ty : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.sub .wrapping) lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int b)))
    (hty : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (htk : Fe.Link2.isIntTy P ty 256 false = true)
    (hle : b ≤ a) (halt : a < 2 ^ 256)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a - b : Nat))).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy lhs.value : InterpM Fe.EVM.Env World TypeId) = pure ty := by
    unfold Frame.valueTy
    cases h : fr.body.values[lhs.value]? with
    | none => simp [h] at hty
    | some vi => simp [h] at hty; subst hty; simp [expectSome_some]
  have hiti : (intTyOf P ty : InterpM Fe.EVM.Env World Sem.IntTy) = pure ⟨256, false⟩ := by
    unfold Fe.Link2.isIntTy at htk
    cases h : P.types[ty]? with
    | none => simp [h] at htk
    | some ti =>
      rw [h] at htk; simp only [beq_iff_eq] at htk
      cases ti; dsimp only at htk; subst htk
      simp [intTyOf, intTy?, h, expectSome_some]
  have hwrap : (Sem.IntTy.mk 256 false).wrap ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) := by
    simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
      Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    omega
  have har : (Sem.IntTy.mk 256 false).arith (.sub .wrapping) a b = .ok ((a - b : Nat) : Int) := by
    simp [Sem.IntTy.arith, hwrap]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hvt, pure_bind,
    binaryValue, hiti, har, liftOp, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.int (a - b : Nat))) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_add_wrapping {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {lhs rhs : Fe.IR.Operand}
    {a b : Nat} {ty : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .wrapping) lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int b)))
    (hty : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (htk : Fe.Link2.isIntTy P ty 256 false = true)
    (hlt : a + b < 2 ^ 256)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a + b : Nat))).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy lhs.value : InterpM Fe.EVM.Env World TypeId) = pure ty := by
    unfold Frame.valueTy
    cases h : fr.body.values[lhs.value]? with
    | none => simp [h] at hty
    | some vi => simp [h] at hty; subst hty; simp [expectSome_some]
  have hiti : (intTyOf P ty : InterpM Fe.EVM.Env World Sem.IntTy) = pure ⟨256, false⟩ := by
    unfold Fe.Link2.isIntTy at htk
    cases h : P.types[ty]? with
    | none => simp [h] at htk
    | some ti =>
      rw [h] at htk; simp only [beq_iff_eq] at htk
      cases ti; dsimp only at htk; subst htk
      simp [intTyOf, intTy?, h, expectSome_some]
  have hwrap : (Sem.IntTy.mk 256 false).wrap ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) := by
    simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
      Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    omega
  have har : (Sem.IntTy.mk 256 false).arith (.add .wrapping) a b = .ok ((a + b : Nat) : Int) := by
    simp [Sem.IntTy.arith, hwrap]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hvt, pure_bind,
    binaryValue, hiti, har, liftOp, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.int (a + b : Nat))) hat.flags hat.block hat.stmt]
  rfl

theorem step_define_scalarCast_bool {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand}
    {srcTy dstTy : TypeId} {ti1 ti2 : TypeInfo} {bv : Bool}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.scalarCast op dstTy)⟩)
    (hval : fr.env[op.value]? = some (some (.bool bv)))
    (hsrc : fr.body.values[op.value]?.map (·.ty) = some srcTy)
    (hti1 : P.types[srcTy]? = some ti1) (hk1 : ti1.kind = .bool)
    (hti2 : P.types[dstTy]? = some ti2) (hk2 : ti2.kind = .int 256 false)
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int (if bv then 1 else 0 : Nat))).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P _ hat]
  have hvt : (fr.valueTy op.value : InterpM Fe.EVM.Env World TypeId) = pure srcTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[op.value]? with
    | none => simp [h] at hsrc
    | some vi => simp [h] at hsrc; subst hsrc; simp [expectSome_some]
  have hcastP : Fold.castP P srcTy dstTy (.bool bv) = some (.int (if bv then 1 else 0 : Nat)) := by
    cases bv <;> simp [Fold.castP, Fold.castWrapP, hti1, hti2, hk1, hk2, oneField, fieldTys]
  have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
  simp only [execStatement, statementWork, evalExpr, Frame.value, hval, hvt, pure_bind,
    hcast, define_eq hv,
    next_eq (fr := fr.setVal v (.int (if bv then 1 else 0 : Nat))) hat.flags hat.block hat.stmt]
  rfl

/-- Values that static-word ABI encoders (`scalarEncodeOk`) can encode to a single 256-bit word. -/
inductive ScalarEncVal : Fe.Sonatina.H.Val → Value → Nat → Prop where
  | u256 {w : Nat} (hw : w < 2 ^ 256) :
      ScalarEncVal (.int 256 w) (.int w) w
  | uint {bits w : Nat} (hb1 : 1 < bits) (hb : bits ≤ 256) (hw : w < 2 ^ bits) :
      ScalarEncVal (.int bits w) (.int w) w
  | bool (bv : Bool) :
      ScalarEncVal (.int 1 (if bv then 1 else 0)) (.bool bv) (if bv then 1 else 0)
  | struct1 {w : Nat} (hw : w < 2 ^ 256) :
      ScalarEncVal (.agg [.int 256 w]) (.agg #[.int w]) w

theorem ScalarEncVal.lt {vU : Fe.Sonatina.H.Val} {vN : Value} {word : Nat}
    (h : ScalarEncVal vU vN word) : word < 2 ^ 256 := by
  cases h with
  | u256 hw => exact hw
  | uint _ hb hw => exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hb)
  | bool bv => cases bv <;> decide
  | struct1 hw => exact hw

theorem isWordOrStruct1U_size_hType {U : HModule} {ty : Fe.Sonatina.Ty}
    (h : isWordOrStruct1U U ty = true) :
    Fe.Sonatina.H.sizeOf U.structs Fe.Sonatina.H.sizeFuel ty = some 32 ∧
    Fe.Sonatina.H.Ty.hType U.structs Fe.Sonatina.H.sizeFuel ty = true := by
  unfold isWordOrStruct1U at h
  cases ty with
  | int bits =>
    simp only [decide_eq_true_eq] at h
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, h]
  | struct s =>
    simp only [beq_iff_eq] at h
    unfold Fe.Sonatina.H.sizeFuel
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.widths, h]
  | _ => cases h

theorem gepOffset_field0_struct1 {U : HModule} {word : Fe.Sonatina.H.Val → Nat}
    {s : String} {elemTy : Fe.Sonatina.Ty}
    (hlk : U.structs.lookup s = some [elemTy])
    (helem : isWordOrStruct1U U elemTy = true)
    (hw0 : word (.int 256 0) = 0) :
    Fe.Sonatina.H.gepOffset U.structs word (.ptr (.struct s)) [.int 256 0, .int 256 0] = some 0 := by
  have hszS : Fe.Sonatina.H.sizeOf U.structs Fe.Sonatina.H.sizeFuel (.struct s) = some 32 := by
    unfold isWordOrStruct1U at helem
    unfold Fe.Sonatina.H.sizeFuel
    cases elemTy with
    | int bits =>
      simp [Fe.Sonatina.H.sizeOf, hlk]
    | struct s' =>
      simp only [beq_iff_eq] at helem
      simp [Fe.Sonatina.H.sizeOf, hlk, helem]
    | _ => cases helem
  simp [Fe.Sonatina.H.gepOffset, hszS, hlk, hw0]

theorem tempTuple1_store_load {U : HModule} {st : Fe.Sonatina.H.State} {objBlk : Nat}
    {vF : Fe.Sonatina.H.Val} {vN : Value} {word : Nat} {elemTy : Fe.Sonatina.Ty}
    (hobj : ObjBlock st objBlk 32)
    (hsc : ScalarEncVal vF vN word)
    (helem : isWordOrStruct1U U elemTy = true)
    (hmatch : match vF, elemTy with
      | .int b1 _, .int b2 => b1 = b2
      | .agg [.int 256 _], .struct _ => True
      | _, _ => False) :
    let v : Fe.Sonatina.H.Val := .agg [vF]
    let st' : Fe.Sonatina.H.State := st.write (.at objBlk 0) v.cells
    ObjBlock st' objBlk 32 ∧
    (st'.cellsAt objBlk 0 32).all MByte.written = true ∧
    st'.loadTy U.structs objBlk Fe.Sonatina.H.sizeFuel 0 elemTy = some (vF, 32) := by
  intro v st'
  obtain ⟨blk, hblk, hkind, hblksz, hbytes, haddr⟩ := hobj
  have hcells_eq : v.cells = vF.cells := by
    simp [v, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
  have hcells_len : vF.cells.length = 32 := by
    cases hsc with
    | u256 _ => exact Fe.Sonatina.H.cells_length _ rfl
    | uint _ _ _ => exact Fe.Sonatina.H.cells_length _ rfl
    | bool _ => exact Fe.Sonatina.H.cells_length _ rfl
    | struct1 _ =>
      have : (Fe.Sonatina.H.Val.agg [.int 256 word]).cells = (Fe.Sonatina.H.Val.int 256 word).cells := by
        simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
      rw [this]; exact Fe.Sonatina.H.cells_length _ rfl
  have hblk' : ∃ blk', st'.blocks[objBlk]? = some blk' ∧
      blk'.kind = .obj ∧ blk'.size = 32 ∧ blk'.bytes.size = 32 := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  obtain ⟨blk', hblk'eq, hkind', hsz', hbytes'⟩ := hblk'
  have hobj' : ObjBlock st' objBlk 32 := ⟨blk', hblk'eq, hkind', hsz', hbytes', haddr⟩
  have hget_cell : ∀ i < 32, blk'.bytes.getD i (.byte 0) = vF.cells.getD i (.byte 0) := by
    intro i hi
    have hblt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hszle : 0 + v.cells.length ≤ st.blocks[objBlk].bytes.size := by
      have heq : st.blocks[objBlk] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
      rw [heq, hbytes, hcells_eq, hcells_len]
    have hcell := Fe.Sonatina.H.cell_write st objBlk 0 v.cells objBlk i hblt hszle
    have hcell' : blk'.bytes.getD i (.byte 0) = vF.cells.getD i (.byte 0) := by
      have hlen32 : 0 + v.cells.length = 32 := by rw [Nat.zero_add, hcells_eq, hcells_len]
      simp only [Fe.Sonatina.H.State.cell, Nat.zero_le, true_and, ↓reduceIte, Nat.sub_zero] at hcell
      change (st'.blocks[objBlk]?.map (fun b => b.bytes.getD i (.byte 0))).getD (.byte 0) = _ at hcell
      rw [hblk'eq] at hcell
      simp only [Option.map_some, Option.getD_some, hcells_eq] at hcell
      rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hcell'
  have hcellsAt : st'.cellsAt objBlk 0 32 = vF.cells := by
    unfold Fe.Sonatina.H.State.cellsAt
    rw [hblk'eq]
    apply List.ext_getElem
    · simp [hcells_len]
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hget_cell i hi, List.getD_eq_getElem _ _ (by (try dsimp only [ValueId] at *); omega)]
  have hwr : (st'.cellsAt objBlk 0 32).all MByte.written = true := by
    rw [hcellsAt]
    have haux : ∀ n, ((Fe.Sonatina.H.Val.int n word).cells).all MByte.written = true := fun n => by
      simp [Fe.Sonatina.H.Val.cells, MByte.written]
    cases hsc with
    | u256 _ => exact haux 256
    | uint _ _ _ => exact haux _
    | bool _ => exact haux 1
    | struct1 _ =>
      have : (Fe.Sonatina.H.Val.agg [.int 256 word]).cells = (Fe.Sonatina.H.Val.int 256 word).cells := by
        simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
      rw [this]; exact haux 256
  have hloadInt : ∀ bits (hb : bits ≤ 256) (hw : word < 2 ^ bits),
      vF.cells = (Fe.Sonatina.H.Val.int bits word).cells →
      st'.load objBlk 0 (.int bits) = some (.int bits word) := by
    intro bits hb hw hce
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcellsAt, hce]
    have hlt256 : word < 2 ^ 256 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hb)
    have hmap : ((Fe.Sonatina.H.Val.int bits word).cells).mapM (fun c : MByte => c.val? st'.addrOf) =
        some (Fe.Sonatina.H.wordBytes word).toList := by
      have := Fe.Sonatina.H.cells_val st' (.int bits word) rfl
      simpa [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] using this
    rw [hmap]
    have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int bits word).cells = none := by
      have hlen : (Fe.Sonatina.H.Val.int bits word).cells.length = 32 := Fe.Sonatina.H.cells_length _ rfl
      cases hcs : (Fe.Sonatina.H.Val.int bits word).cells with
      | nil => rw [hcs] at hlen; cases hlen
      | cons c rest =>
        have hc0 : c ∈ (Fe.Sonatina.H.Val.int bits word).cells := hcs ▸ List.mem_cons_self
        simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc0
        obtain ⟨x, _, rfl⟩ := hc0
        simp [Fe.Sonatina.H.fragsOf]
    rw [hfrags]
    have hwb : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes word).toList.toArray⟩).toNat = word := by
      have hba : (⟨(Fe.Sonatina.H.wordBytes word).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes word := by
        rw [Reasoning.Theory.byteArray_toList_eq, Array.toArray_toList]
      rw [hba, Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray,
        UInt256.toNat_ofNat_of_lt hlt256]
    simp only [hwb, hw, ↓reduceIte]
  refine ⟨hobj', hwr, ?_⟩
  cases hsc with
  | u256 hw =>
    cases elemTy with
    | int b2 =>
      dsimp only at hmatch; subst hmatch
      have hl := hloadInt 256 (by omega) hw rfl
      simp [Fe.Sonatina.H.State.loadTy, hl]
    | _ => exact False.elim hmatch
  | uint _ hb hw =>
    cases elemTy with
    | int b2 =>
      dsimp only at hmatch; subst hmatch
      have hl := hloadInt _ hb hw rfl
      simp [Fe.Sonatina.H.State.loadTy, hl]
    | _ => exact False.elim hmatch
  | bool bv =>
    cases elemTy with
    | int b2 =>
      dsimp only at hmatch; subst hmatch
      have hw1 : (if bv then 1 else 0) < 2 ^ 1 := by cases bv <;> decide
      have hl := hloadInt 1 (by omega) hw1 rfl
      simp [Fe.Sonatina.H.State.loadTy, hl]
    | _ => exact False.elim hmatch
  | struct1 hw =>
    cases elemTy with
    | struct s =>
      unfold isWordOrStruct1U at helem; simp only [beq_iff_eq] at helem
      have hce : (Fe.Sonatina.H.Val.agg [.int 256 word]).cells = (Fe.Sonatina.H.Val.int 256 word).cells := by
        simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
      have hl := hloadInt 256 (by omega) hw hce
      simp [Fe.Sonatina.H.State.loadTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.Ty.fieldTys, helem, hl]
    | _ => exact False.elim hmatch

/-! ## Section 1: `AbiFrame` soundness -/

/-- `core::abi::AbiFrame::from_raw_parts`: wraps `(ptr, len)` into `{ ptr, len }` on U and N. -/
theorem abiFrameFromRawParts_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {ptrU : Fe.Sonatina.H.Val} {addrN len : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiFrameFromRawPartsOk P S.module gU gN = true)
    (hrun : ExecFunc S I gU [ptrU, .int 256 len] st o) :
    o = .ret [.agg [ptrU, .int 256 len]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr addrN, .int len] #[] rest s w
      (.agg #[.ptr addrN, .int len]) s w := by
  unfold abiFrameFromRawPartsOk at hok
  split at hok; swap; · cases hok
  rename_i v0 v1 b1 body hu hbN
  have hps : ([(v0, Fe.Sonatina.Ty.int 256), (v1, Fe.Sonatina.Ty.int 256)] : List (Nat × Fe.Sonatina.Ty)) =
      [(v0, .int 256), (v1, .int 256)] := rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vF sn1 sn2 a0 a1 vF' blk hbd1 ht1 h0
  ·
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨ha0, ha1⟩, hvF'⟩, _⟩, hnb⟩ := hrest
    subst a0; subst a1; subst vF'
    split at hnb; swap; · cases hnb
    rename_i sid0 v2 f0 sid1 v3 f1 sid2 v4 mty fields nr hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv2lt, hv3lt⟩, hv4lt⟩, hv2ne1⟩, hv3ne2⟩, hf0⟩, hf1⟩, hmf⟩, hnr⟩ := hnb
    obtain ⟨mf0, mf1, rfl, hmf0, hmf1⟩ := argVals_eq_2 hmf
    -- U side
    have hretU : o = .ret [.agg [ptrU, .int 256 len]] st := by
      obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
      rw [hps] at hnd hbind
      have hv01 : v0 ≠ v1 := by
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons] at hnd
        exact fun h => hnd.1 (Or.inl h)
      have he0 := bindVals_empty_two hbind; subst he0
      let env0' : HEnv := (({} : HEnv).insert v0 ptrU).insert v1 (.int 256 len)
      obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
      rw [hbd1] at hbo
      have hl0 : env0'[v0]? = some ptrU := by
        rw [insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
      have hl1 : env0'[v1]? = some (.int 256 len) := Std.TreeMap.getElem?_insert_self
      have hargs1 : ([AggArg.op (.var v0), AggArg.op (.var v1)] : List AggArg).mapM (evalAggArg S.ctx env0') =
          some [ptrU, .int 256 len] := by
        simp [evalAggArg, evalOp, hl0, hl1]
      have hbo1 := hbody_aggMake_step hargs1 hbo
      have hboEq := hbody_nil_eq hbo1; subst hboEq
      dsimp only at hcont
      rcases hcont with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨out, ht, _⟩
      · rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · rw [ht1] at ht
        simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
          List.mapM_cons, List.mapM_nil, Option.pure_def] at ht
        rcases ht with ⟨rfl, rfl⟩; exact ho
      · rw [ht1] at ht; simp [stepTerm, evalOp] at ht
    refine ⟨hretU, ?_⟩
    -- N side
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
      exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
    have hvlt : 2 ≤ body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
    have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ptr addrN) (v1 := .int len) hbN hsb (fun _ _ h => by simp at h)
    let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr addrN)).setVal 1 (.int len)
    have hstmts : blk.statements =
        #[⟨sid0, .define v2 (.forward f0)⟩,
          ⟨sid1, .define v3 (.forward f1)⟩,
          ⟨sid2, .define v4 (.aggregateMake mty #[mf0, mf1])⟩] := by
      have := congrArg Array.mk hss; simpa using this
    have hat0 : AtStmt fr0 blk ⟨sid0, .define v2 (.forward f0)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
    have hfr0_0 : fr0.env[f0.value]? = some (some (.ptr addrN)) := by
      rw [hf0]; simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
    have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat0 hfr0_0 (by simp [fr0, Frame.setVal, frame0, hv2lt])
    let fr1 := (fr0.setVal v2 (.ptr addrN)).succ
    have hat1 : AtStmt fr1 blk ⟨sid1, .define v3 (.forward f1)⟩ :=
      ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, h0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
    have hfr1_1 : fr1.env[f1.value]? = some (some (.int len)) := by
      rw [hf1]
      simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, show 1 < body.values.size by omega,
        (by (try dsimp only [ValueId] at *); omega : v2 ≠ 1)]
    have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat1 hfr1_1 (by simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv3lt])
    let fr2 := (fr1.setVal v3 (.int len)).succ
    have hat2 : AtStmt fr2 blk ⟨sid2, .define v4 (.aggregateMake mty #[mf0, mf1])⟩ :=
      ⟨hfl, by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, h0],
       by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], rfl⟩
    have hfr2_v2 : fr2.env[v2]? = some (some (.ptr addrN)) := by
      simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv2lt,
        (by (try dsimp only [ValueId] at *); omega : v3 ≠ v2)]
    have hfr2_v3 : fr2.env[v3]? = some (some (.int len)) := by
      simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv3lt]
    have haggVals : (#[mf0, mf1] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
        (pure #[.ptr addrN, .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hmf0, hmf1, hfr2_v2, hfr2_v3]
    have hst2 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat2 haggVals (by simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv4lt])
    let fr3 := (fr2.setVal v4 (.agg #[.ptr addrN, .int len])).succ
    refine ⟨fr0, s, w, fr3, hent0, .step hst0 (.step hst1 (.step hst2 (.refl _ _ _))), ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
      by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hentb, h0],
      by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hstmts],
      htm, by simp [RetVal, hnr, fr3, Frame.succ, Frame.setVal, fr2, fr1, fr0, frame0, hv4lt]⟩

/-- `core::abi::AbiFrame::slice`: slices `[off, off + slen)` when `off + slen ≤ flen` (no OOB). -/
theorem abiFrameSlice_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {b baseOff flen off slen addrN cFrame : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiFrameSliceOk P S.module gU gN = true)
    (hfit : off + slen ≤ flen) (hflen : flen < 2 ^ 256)
    (hboff : baseOff + off < 2 ^ 256) (haddr : addrN + off < 2 ^ 256)
    (hc : s.cells[cFrame]? = some (some (.agg #[.ptr addrN, .int flen])))
    (hrun : ExecFunc S I gU [.agg [.ptr b baseOff, .int 256 flen], .int 256 off, .int 256 slen] st o) :
    o = .ret [.agg [.ptr b (baseOff + off), .int 256 slen]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cFrame []), .int off, .int slen] #[] rest s w
      (.agg #[.ptr (addrN + off), .int slen]) s w := by
  unfold abiFrameSliceOk at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 v1 v2 b1 body fU hu hbN hfU
  have hps : ([(v0, Fe.Sonatina.Ty.struct sn0), (v1, Fe.Sonatina.Ty.int 256), (v2, Fe.Sonatina.Ty.int 256)] : List (Nat × Fe.Sonatina.Ty)) =
      [(v0, .struct sn0), (v1, .int 256), (v2, .int 256)] := rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hrest⟩ := hok
  cases hvi0 : body.values[0]? with
  | none => simp [hvi0] at hcap0
  | some vi0 =>
    rw [hvi0] at hcap0; dsimp only at hcap0
    obtain ⟨cinfo0, sty0, sinfo0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := isCapViewStruct_spec hcap0
    split at hrest; swap; · cases hrest
    rename_i vLen a0 vC1 a1 vLen' vC1' bOob1 bCk2 hbd1 ht1
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨ha0, ha1⟩, hvLen'⟩, hvC1'⟩, hblk1⟩ := hrest
    subst a0; subst a1; subst vLen'; subst vC1'
    cases hbo1 : fU.block? bOob1 with
    | none => simp [hbo1] at hblk1
    | some bo1 =>
      cases hbc2 : fU.block? bCk2 with
      | none => simp [hbo1, hbc2] at hblk1
      | some bc2 =>
        rw [hbo1, hbc2] at hblk1; dsimp only at hblk1
        simp only [Bool.and_eq_true] at hblk1
        obtain ⟨⟨⟨_, _⟩, hph2⟩, hrest2⟩ := hblk1
        split at hrest2; swap; · cases hrest2
        rename_i vLen2 a0' vRem vLen2' a1' vC2 a2 vRem' vC2' bOob2 bJ2 hbd2 ht2
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest2
        obtain ⟨⟨⟨⟨⟨⟨ha0', hvLen2'⟩, ha1'⟩, hvRem'⟩, ha2⟩, hvC2'⟩, hblk2⟩ := hrest2
        subst a0'; subst vLen2'; subst a1'; subst vRem'; subst a2; subst vC2'
        cases hbo2 : fU.block? bOob2 with
        | none => simp [hbo2] at hblk2
        | some bo2 =>
          cases hbj2 : fU.block? bJ2 with
          | none => simp [hbo2, hbj2] at hblk2
          | some bj2 =>
            rw [hbo2, hbj2] at hblk2; dsimp only at hblk2
            simp only [Bool.and_eq_true] at hblk2
            obtain ⟨⟨⟨⟨_, _⟩, hphJ2⟩, hbdJ2⟩, htj2⟩ := hblk2
            split at htj2; swap; · cases htj2
            rename_i bWork htJ2
            cases hbw : fU.block? bWork with
            | none => simp [hbw] at htj2
            | some bw =>
              rw [hbw] at htj2; dsimp only at htj2
              simp only [Bool.and_eq_true] at htj2
              obtain ⟨hphW, hrestW⟩ := htj2
              split at hrestW; swap; · cases hrestW
              rename_i vPtr a0'' vPtr2 poU vPtr' a1'' vF snF1 snF2 vPtr2' a2' vF' hbdW htW
              simp only [Bool.and_eq_true, beq_iff_eq] at hrestW
              obtain ⟨⟨⟨⟨⟨⟨ha0'', hvPtr'⟩, ha1''⟩, hvPtr2'⟩, ha2'⟩, hvF'⟩, hNblks⟩ := hrestW
              subst a0''; subst vPtr'; subst a1''; subst vPtr2'; subst a2'; subst vF'
              cases hnb0 : body.blocks[0]? with
              | none => simp [hnb0] at hNblks
              | some nb0 =>
                cases hnb4 : body.blocks[4]? with
                | none => simp [hnb0, hnb4] at hNblks
                | some nb4 =>
                  cases hnb2 : body.blocks[2]? with
                  | none => simp [hnb0, hnb4, hnb2] at hNblks
                  | some nb2 =>
                    cases hnb3 : body.blocks[3]? with
                    | none => simp [hnb0, hnb4, hnb2, hnb3] at hNblks
                    | some nb3 =>
                      rw [hnb0, hnb4, hnb2, hnb3] at hNblks; dsimp only at hNblks
                      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hNblks
                      obtain ⟨⟨⟨⟨⟨⟨⟨hpar0, hpar4⟩, hpar2⟩, hpar3⟩, hok0⟩, hok4⟩, hok2⟩, hok3⟩ := hNblks
                      -- Unpack nb3 first to get poN and hpoOk
                      split at hok3; swap; · cases hok3
                      rename_i sid30 np plp m30 sid31 np2 sp31 poN argsP effsP sid32 nf2 fwLen sid33 nf mty3 mFields nr3 hss3 htm3
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok3
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnplt, hnp2lt⟩, hnf2lt⟩, hnfl3⟩, hnp0⟩, hnp1⟩, hnp2⟩, hnp2ne2⟩, hnf2np2⟩, hplpB⟩, hplpP⟩, hcaP⟩, hfwLen⟩, hmf3⟩, hnr3⟩, hpoOk⟩ := hok3
                      obtain ⟨ap0, ap1, rfl, rfl, hap0, hap1⟩ := callArgsIs_2 hcaP
                      obtain ⟨mf30, mf31, rfl, hmf30, hmf31⟩ := argVals_eq_2 hmf3
                      -- U execution via uSingleBlock_exec + uSingleBlock_nodupAll
                      have hUandPo :
                          o = .ret [.agg [.ptr b (baseOff + off), .int 256 slen]] st ∧
                          (∀ restPo, ReturnsTo P (specHost regionLen creations) I poN
                            #[.ptr addrN, .int off] #[] restPo s w (.ptr (addrN + off)) s w) := by
                        obtain ⟨fU', env0, hfU', _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
                        rw [hfU] at hfU'; cases hfU'
                        have hndAll := uSingleBlock_nodupAll hu hfU
                        rw [hps] at hndAll hbind
                        have hndP : [v0, v1, v2].Nodup := by
                          simpa using (List.nodup_append.mp hndAll).1
                        have hv01 : v0 ≠ v1 := by simp at hndP; exact hndP.1.1
                        have hv02 : v0 ≠ v2 := by simp at hndP; exact hndP.1.2
                        have hv12 : v1 ≠ v2 := by simp at hndP; exact hndP.2
                        have he0 := bindVals_empty_three hbind; subst he0
                        let env0' : HEnv := ((({} : HEnv).insert v0 (.agg [.ptr b baseOff, .int 256 flen])).insert v1 (.int 256 off)).insert v2 (.int 256 slen)
                        have dne : ∀ {bid blk v p}, fU.block? bid = some blk →
                            v ∈ blk.body.flatMap (fun s => s.dsts.map (·.1)) → p ∈ [v0, v1, v2] → v ≠ p :=
                          fun hbl hv hp => nodupAll_dst_ne_param' hndAll hbl hv (by simpa using hp)
                        have hvLen_ne1 : vLen ≠ v1 := dne hb1 (by simp [hbd1]) (by simp)
                        have hvLen_ne0 : vLen ≠ v0 := dne hb1 (by simp [hbd1]) (by simp)
                        have hvLen_ne2 : vLen ≠ v2 := dne hb1 (by simp [hbd1]) (by simp)
                        have hvC1_ne0 : vC1 ≠ v0 := dne hb1 (by simp [hbd1]) (by simp)
                        have hvC1_ne1 : vC1 ≠ v1 := dne hb1 (by simp [hbd1]) (by simp)
                        have hvC1_ne2 : vC1 ≠ v2 := dne hb1 (by simp [hbd1]) (by simp)
                        obtain ⟨bo1, hbo1', hcont1⟩ := hblocks_step_body hb1 hph1 hblks
                        rw [hbd1] at hbo1'
                        have hl0 : env0'[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                          rw [insert_ne hv02.symm, insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
                        have hl1 : env0'[v1]? = some (.int 256 off) := by
                          rw [insert_ne hv12.symm, Std.TreeMap.getElem?_insert_self]
                        have hl2 : env0'[v2]? = some (.int 256 slen) := Std.TreeMap.getElem?_insert_self
                        have hst1a : stepInst S.ctx I env0' st (.extractConst (.var v0) 1) =
                            .ok [.int 256 flen] st := by simp [stepInst, evalOp, hl0]
                        obtain ⟨env1a, hbv1a, hbo1a⟩ := hbody_inst_ok hbo1' hst1a
                        have he1a := bindVals_one_insert hbv1a; subst he1a
                        have hst1b : stepInst S.ctx I (env0'.insert vLen (.int 256 flen)) st
                            (.base (.cmp .gt (.var v1) (.var vLen))) = .ok [.int 1 0] st := by
                          have hl1a : (env0'.insert vLen (.int 256 flen))[v1]? = some (.int 256 off) := by
                            rw [insert_ne hvLen_ne1, hl1]
                          have hng : ¬(flen < off) := by omega
                          simp [stepInst, evalOp, hl1a,
                            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.CmpOp.eval, hng]
                        obtain ⟨env1b, hbv1b, hbo1b⟩ := hbody_inst_ok hbo1a hst1b
                        have he1b := bindVals_one_insert hbv1b; subst he1b
                        have hbo1Eq := hbody_nil_eq hbo1b; subst hbo1Eq
                        dsimp only at hcont1
                        rcases hcont1 with ⟨d1, ht1', hblks2⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
                        swap; · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                        swap; · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                        rw [ht1] at ht1'
                        simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
                          Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar,
                          ↓reduceIte, TRes.goto.injEq] at ht1'
                        subst ht1'
                        -- bc2: extract v0 1 -> vLen2; sub vLen2 v1 -> vRem; cmp gt v2 vRem -> vC2 (= 0); br -> bJ2
                        let env1 := (env0'.insert vLen (.int 256 flen)).insert vC1 (.int 1 0)
                        have hvLen2_ne0 : vLen2 ≠ v0 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvLen2_ne1 : vLen2 ≠ v1 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvLen2_ne2 : vLen2 ≠ v2 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvRem_ne0 : vRem ≠ v0 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvRem_ne1 : vRem ≠ v1 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvRem_ne2 : vRem ≠ v2 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvC2_ne0 : vC2 ≠ v0 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvC2_ne1 : vC2 ≠ v1 := dne hbc2 (by simp [hbd2]) (by simp)
                        have hvC2_ne2 : vC2 ≠ v2 := dne hbc2 (by simp [hbd2]) (by simp)
                        obtain ⟨bo2, hbo2', hcont2⟩ := hblocks_step_body hbc2 (List.isEmpty_iff.mp hph2) hblks2
                        rw [hbd2] at hbo2'
                        have hl0_1 : env1[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                          rw [insert_ne hvC1_ne0, insert_ne hvLen_ne0, hl0]
                        have hl1_1 : env1[v1]? = some (.int 256 off) := by
                          rw [insert_ne hvC1_ne1, insert_ne hvLen_ne1, hl1]
                        have hl2_1 : env1[v2]? = some (.int 256 slen) := by
                          rw [insert_ne hvC1_ne2, insert_ne hvLen_ne2, hl2]
                        have hst2a : stepInst S.ctx I env1 st (.extractConst (.var v0) 1) =
                            .ok [.int 256 flen] st := by simp [stepInst, evalOp, hl0_1]
                        obtain ⟨env2a, hbv2a, hbo2a⟩ := hbody_inst_ok hbo2' hst2a
                        have he2a := bindVals_one_insert hbv2a; subst he2a
                        have hst2b : stepInst S.ctx I (env1.insert vLen2 (.int 256 flen)) st
                            (.base (.bin .sub (.var vLen2) (.var v1))) = .ok [.int 256 (flen - off)] st := by
                          have hl1_2a : (env1.insert vLen2 (.int 256 flen))[v1]? = some (.int 256 off) := by
                            rw [insert_ne hvLen2_ne1, hl1_1]
                          have hsubEq : Fe.Sonatina.wrap 256 ((flen : Int) - (off : Int)) = flen - off := by
                            unfold Fe.Sonatina.wrap; omega
                          simp [stepInst, evalOp, hl1_2a, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
                            Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, hsubEq]
                        obtain ⟨env2b, hbv2b, hbo2b⟩ := hbody_inst_ok hbo2a hst2b
                        have he2b := bindVals_one_insert hbv2b; subst he2b
                        have hst2c : stepInst S.ctx I ((env1.insert vLen2 (.int 256 flen)).insert vRem (.int 256 (flen - off))) st
                            (.base (.cmp .gt (.var v2) (.var vRem))) = .ok [.int 1 0] st := by
                          have hl2_2b : ((env1.insert vLen2 (.int 256 flen)).insert vRem (.int 256 (flen - off)))[v2]? =
                              some (.int 256 slen) := by
                            rw [insert_ne hvRem_ne2, insert_ne hvLen2_ne2, hl2_1]
                          have hng : ¬(flen - off < slen) := by omega
                          simp [stepInst, evalOp, hl2_2b,
                            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.CmpOp.eval, hng]
                        obtain ⟨env2c, hbv2c, hbo2c⟩ := hbody_inst_ok hbo2b hst2c
                        have he2c := bindVals_one_insert hbv2c; subst he2c
                        have hbo2Eq := hbody_nil_eq hbo2c; subst hbo2Eq
                        dsimp only at hcont2
                        rcases hcont2 with ⟨d2, ht2', hblksJ⟩ | ⟨_, ht2', _⟩ | ⟨_, ht2', _⟩
                        swap; · rw [ht2] at ht2'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht2'
                        swap; · rw [ht2] at ht2'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht2'
                        rw [ht2] at ht2'
                        simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
                          Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar,
                          ↓reduceIte, TRes.goto.injEq] at ht2'
                        subst ht2'
                        -- bj2: empty body, jump bWork
                        let env2 := ((env1.insert vLen2 (.int 256 flen)).insert vRem (.int 256 (flen - off))).insert vC2 (.int 1 0)
                        obtain ⟨boJ, hboJ, hcontJ⟩ := hblocks_step_body hbj2 (List.isEmpty_iff.mp hphJ2) hblksJ
                        rw [List.isEmpty_iff.mp hbdJ2] at hboJ
                        have hboJEq := hbody_nil_eq hboJ; subst hboJEq
                        dsimp only at hcontJ
                        rcases hcontJ with ⟨dJ, htJ', hblksW⟩ | ⟨_, htJ', _⟩ | ⟨_, htJ', _⟩
                        swap; · rw [htJ2] at htJ'; simp [stepTerm] at htJ'
                        swap; · rw [htJ2] at htJ'; simp [stepTerm] at htJ'
                        rw [htJ2] at htJ'; simp only [stepTerm, TRes.goto.injEq] at htJ'; subst htJ'
                        -- bw: extract v0 0 -> vPtr; call poU [vPtr, v1] -> vPtr2; aggMake [vPtr2, v2] -> vF; ret [vF]
                        have hvPtr_ne1 : vPtr ≠ v1 := dne hbw (by simp [hbdW]) (by simp)
                        have hvPtr_ne2 : vPtr ≠ v2 := dne hbw (by simp [hbdW]) (by simp)
                        have hvPtr2_ne2 : vPtr2 ≠ v2 := dne hbw (by simp [hbdW]) (by simp)
                        obtain ⟨boW, hboW, hcontW⟩ := hblocks_step_body hbw (List.isEmpty_iff.mp hphW) hblksW
                        rw [hbdW] at hboW
                        have hl0_2 : env2[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                          rw [insert_ne hvC2_ne0, insert_ne hvRem_ne0, insert_ne hvLen2_ne0, hl0_1]
                        have hl1_2 : env2[v1]? = some (.int 256 off) := by
                          rw [insert_ne hvC2_ne1, insert_ne hvRem_ne1, insert_ne hvLen2_ne1, hl1_1]
                        have hl2_2 : env2[v2]? = some (.int 256 slen) := by
                          rw [insert_ne hvC2_ne2, insert_ne hvRem_ne2, insert_ne hvLen2_ne2, hl2_1]
                        have hstWa : stepInst S.ctx I env2 st (.extractConst (.var v0) 0) =
                            .ok [.ptr b baseOff] st := by simp [stepInst, evalOp, hl0_2]
                        obtain ⟨envWa, hbvWa, hboWa⟩ := hbody_inst_ok hboW hstWa
                        have heWa := bindVals_one_insert hbvWa; subst heWa
                        have hl1_Wa : (env2.insert vPtr (.ptr b baseOff))[v1]? = some (.int 256 off) := by
                          rw [insert_ne hvPtr_ne1, hl1_2]
                        have hargsPo : ([.var vPtr, .var v1] : List Fe.Sonatina.Operand).mapM
                            (evalOp (env2.insert vPtr (.ptr b baseOff))) = some [.ptr b baseOff, .int 256 off] := by
                          simp [evalOp, hl1_Wa]
                        rcases hbody_call_step hboWa hargsPo with
                          ⟨valsPo, stPo, envWb, hcallPo, hbvWb, hboWb⟩ | ⟨outPo, hcallPo, _⟩
                        swap
                        · have ⟨hret, _⟩ := ptrOffset_sound (regionLen := regionLen) (creations := creations) (s := s) (w := w) (rest := [])
                            hpoOk (by omega) (by omega : addrN < 2 ^ 256) hcallPo
                          cases hret
                        have hpoRes := fun restPo =>
                          ptrOffset_sound (regionLen := regionLen) (creations := creations) (s := s) (w := w) (rest := restPo)
                            hpoOk (by omega) (by omega : addrN < 2 ^ 256) hcallPo
                        obtain ⟨hoPo, _⟩ := hpoRes []
                        rw [Nat.mod_eq_of_lt hboff] at hoPo
                        cases hoPo
                        have heWb := bindVals_one_insert hbvWb; subst heWb
                        have hl2_Wb : ((env2.insert vPtr (.ptr b baseOff)).insert vPtr2 (.ptr b (baseOff + off)))[v2]? =
                            some (.int 256 slen) := by
                          rw [insert_ne hvPtr2_ne2, insert_ne hvPtr_ne2, hl2_2]
                        have hargsWc : ([AggArg.op (.var vPtr2), AggArg.op (.var v2)] : List AggArg).mapM
                            (evalAggArg S.ctx ((env2.insert vPtr (.ptr b baseOff)).insert vPtr2 (.ptr b (baseOff + off)))) =
                            some [.ptr b (baseOff + off), .int 256 slen] := by
                          simp [evalAggArg, evalOp, hl2_Wb]
                        have hboWc := hbody_aggMake_step hargsWc hboWb
                        have hboWEq := hbody_nil_eq hboWc; subst hboWEq
                        dsimp only at hcontW
                        rcases hcontW with ⟨_, htW', _⟩ | ⟨vals, htW', ho⟩ | ⟨_, htW', _⟩
                        · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                        · rw [htW] at htW'
                          simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
                            List.mapM_cons, List.mapM_nil, Option.pure_def] at htW'
                          exact ⟨by rcases htW' with ⟨rfl, rfl⟩; exact ho, fun restPo => by have h := (hpoRes restPo).2; rwa [Nat.mod_eq_of_lt haddr] at h⟩
                        · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                      obtain ⟨hretU, hpoN⟩ := hUandPo
                      refine ⟨hretU, ?_⟩
                      -- N side: nb0 -> nb4 -> nb2 -> nb3
                      have hfl : NoFlags body := by
                        unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
                        exact simpleNoFlags_noFlags hsb.1.1.2
                      have hentb : body.entry = 0 := by
                        unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
                        exact hsb.1.1.1.1.1.1
                      have hvlt : 3 ≤ body.values.size := by
                        unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
                      have hft0 : ∃ ft0, fts0[0]? = some ft0 :=
                        ⟨fts0[0]'(by (try dsimp only [ValueId] at *); omega), Array.getElem?_eq_getElem (by (try dsimp only [ValueId] at *); omega)⟩
                      have hft1 : ∃ ft1, fts0[1]? = some ft1 :=
                        ⟨fts0[1]'(by (try dsimp only [ValueId] at *); omega), Array.getElem?_eq_getElem (by (try dsimp only [ValueId] at *); omega)⟩
                      obtain ⟨ft0, hft0⟩ := hft0
                      obtain ⟨ft1, hft1⟩ := hft1
                      have hent0 := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
                        (s := s) (w := w) (v0 := .ref (.cell cFrame [])) (v1 := .int off) (v2 := .int slen)
                        hbN hsb (fun i _ hc => by simp at hc; subst hc; exact ⟨.cell cFrame [], rfl⟩)
                      let fr0 := (((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cFrame []))).setVal 1 (.int off)).setVal 2 (.int slen)
                      -- nb0
                      split at hok0; swap; · cases hok0
                      rename_i sid00 vf0 fw0 sid01 vl0 pl0 m01 sid02 vc0 l0 r0 cnd0 t0 e0 hss0 htm0
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok0
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvf0lt, hvl0lt⟩, hvc0lt⟩, hvf0n0⟩, hvf0n1⟩, hvf0n2⟩, hvl0n0⟩, hvl0n1⟩, hvl0n2⟩, hvl0nf0⟩, hvc0n0⟩, hvc0n1⟩, hvc0n2⟩, hfw0⟩, hpl0B⟩, hpl0P⟩, hl0⟩, hr0⟩, hcnd0⟩, he0b⟩, he0e⟩, hty0⟩ := hok0
                      cases hvf0Ty : body.values[vf0]? with
                      | none => simp [hvf0Ty] at hty0
                      | some viF0 =>
                        cases hvl0Ty : body.values[vl0]? with
                        | none => simp [hvf0Ty, hvl0Ty] at hty0
                        | some viL0 =>
                          rw [hvf0Ty, hvl0Ty] at hty0; dsimp only at hty0
                          simp only [Bool.and_eq_true] at hty0
                          have hpl0Eq : pl0 = ⟨.capabilityTarget 0, #[.field 1], pl0.ty⟩ := place_cap_field_eq hpl0B hpl0P
                          have hstmts0 : nb0.statements =
                              #[⟨sid00, .define vf0 (.forward fw0)⟩,
                                ⟨sid01, .define vl0 (.load pl0 m01)⟩,
                                ⟨sid02, .define vc0 (.binary (.comp .gt) l0 r0)⟩] := by
                            have := congrArg Array.mk hss0; simpa using this
                          have hat00 : AtStmt fr0 nb0 ⟨sid00, .define vf0 (.forward fw0)⟩ :=
                            ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0, hstmts0], rfl⟩
                          have hst00 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                            (s := s) (w := w) (val := .int off) hat00 (by rw [hfw0]; simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega])
                            (by simp [fr0, Frame.setVal, frame0, hvf0lt])
                          let fr01 := (fr0.setVal vf0 (.int off)).succ
                          have hat01 : AtStmt fr01 nb0 ⟨sid01, .define vl0 (.load ⟨.capabilityTarget 0, #[.field 1], pl0.ty⟩ m01)⟩ := by
                            rw [← hpl0Eq]; exact ⟨hfl, by simp [fr01, Frame.succ, fr0, frame0, hentb, hnb0],
                              by simp [fr01, Frame.succ, fr0, frame0, hstmts0], rfl⟩
                          have hst01 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                            (s := s) (w := w) hat01
                            (by simp [fr01, Frame.succ, Frame.setVal, fr0, frame0, show 0 < body.values.size by omega,
                                  (by (try dsimp only [ValueId] at *); omega : vf0 ≠ 0)])
                            (by simp [fr01, Frame.succ, fr0, frame0, hvi0]) hci0 hck0 hc hsi0 hfts0 hft1 rfl
                            (by simp [fr01, Frame.succ, Frame.setVal, fr0, frame0, hvl0lt])
                          let fr02 := (fr01.setVal vl0 (.int flen)).succ
                          have hat02 : AtStmt fr02 nb0 ⟨sid02, .define vc0 (.binary (.comp .gt) l0 r0)⟩ :=
                            ⟨hfl, by simp [fr02, Frame.succ, fr01, fr0, frame0, hentb, hnb0],
                             by simp [fr02, Frame.succ, fr01, fr0, frame0, hstmts0], rfl⟩
                          have hst02 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                            (s := s) (w := w) (a := off) (b := flen) (ty := viF0.ty) (bits := 256) (sg := false) hat02
                            (by rw [hl0]; simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvf0lt,
                                  (by (try dsimp only [ValueId] at *); omega : vl0 ≠ vf0)])
                            (by rw [hr0]; simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvl0lt])
                            (by rw [hl0]; simp [fr02, Frame.succ, fr01, fr0, frame0, hvf0Ty]) hty0.1
                            (by simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvc0lt])
                          have hcmp0_false : decide ((off : Int) > (flen : Int)) = false := by
                            simp [decide_eq_false_iff_not]; omega
                          rw [hcmp0_false] at hst02
                          let fr03 := (fr02.setVal vc0 (.bool false)).succ
                          have hbr0 : StepTo P (specHost regionLen creations) I ⟨fr03 :: rest⟩ s w
                              ⟨(fr03.goto 4) :: rest⟩ s w := by
                            have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr03) (blk := nb0) (blkT := nb4) (cond := cnd0) (thenT := t0) (elseT := e0) (bVal := false)
                              (rest := rest) (s := s) (w := w) hfl
                              (by simp [fr03, fr02, fr01, fr0, frame0, hentb, hnb0])
                              (by simp [fr03, fr02, fr01, fr0, frame0, hstmts0])
                              rfl htm0
                              (by rw [hcnd0]; simp [fr03, Frame.setVal, fr02, fr01, fr0, frame0, hvc0lt])
                              (by simp [Array.isEmpty_iff.mp he0e])
                              (by simp [fr03, fr02, fr01, fr0, frame0, he0b, hnb4])
                              hpar4
                            simpa [he0b] using h
                          -- nb4
                          let fr40 := fr03.goto 4
                          split at hok4; swap; · cases hok4
                          rename_i sid40 vf2 fw2 sid41 vl1 pl1 m41 sid42 vf1 fw1 sid43 vsub ls rs sid44 vc1 l1 r1 cnd1 t1 e1 hss4 htm4
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok4
                          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvf2lt, hvl1lt⟩, hvf1lt⟩, hvsublt⟩, hvc1lt⟩, hvf2n0⟩, hvf2n1⟩, hvf2n2⟩, hvl1n0⟩, hvl1n1⟩, hvl1n2⟩, hvl1nf2⟩, hvf1n0⟩, hvf1n1⟩, hvf1n2⟩, hvf1nf2⟩, hvf1nl1⟩, hvsubn0⟩, hvsubn1⟩, hvsubn2⟩, hvsubnf2⟩, hvc1n0⟩, hvc1n1⟩, hvc1n2⟩, hfw2⟩, hpl1B⟩, hpl1P⟩, hfw1⟩, hls⟩, hrs⟩, hl1'⟩, hr1'⟩, hcnd1⟩, he1b⟩, he1e⟩, hty4⟩ := hok4
                          cases hvf2Ty : body.values[vf2]? with
                          | none => simp [hvf2Ty] at hty4
                          | some viF2 =>
                            cases hvl1Ty : body.values[vl1]? with
                            | none => simp [hvf2Ty, hvl1Ty] at hty4
                            | some viL1 =>
                              cases hvsubTy : body.values[vsub]? with
                              | none => simp [hvf2Ty, hvl1Ty, hvsubTy] at hty4
                              | some viSub =>
                                rw [hvf2Ty, hvl1Ty, hvsubTy] at hty4; dsimp only at hty4
                                simp only [Bool.and_eq_true] at hty4
                                have hpl1Eq : pl1 = ⟨.capabilityTarget 0, #[.field 1], pl1.ty⟩ := place_cap_field_eq hpl1B hpl1P
                                have hstmts4 : nb4.statements =
                                    #[⟨sid40, .define vf2 (.forward fw2)⟩,
                                      ⟨sid41, .define vl1 (.load pl1 m41)⟩,
                                      ⟨sid42, .define vf1 (.forward fw1)⟩,
                                      ⟨sid43, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
                                      ⟨sid44, .define vc1 (.binary (.comp .gt) l1 r1)⟩] := by
                                  have := congrArg Array.mk hss4; simpa using this
                                have hfr40_0 : fr40.env[0]? = some (some (.ref (.cell cFrame []))) := by
                                  dsimp only [fr40, fr03, fr02, fr01]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvc0n0, succ_env, setVal_env_ne _ hvl0n0,
                                    succ_env, setVal_env_ne _ hvf0n0]
                                  simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
                                have hfr40_1 : fr40.env[1]? = some (some (.int off)) := by
                                  dsimp only [fr40, fr03, fr02, fr01]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvc0n1, succ_env, setVal_env_ne _ hvl0n1,
                                    succ_env, setVal_env_ne _ hvf0n1]
                                  simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
                                have hfr40_2 : fr40.env[2]? = some (some (.int slen)) := by
                                  dsimp only [fr40, fr03, fr02, fr01]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvc0n2, succ_env, setVal_env_ne _ hvl0n2,
                                    succ_env, setVal_env_ne _ hvf0n2]
                                  simp [fr0, Frame.setVal, frame0, show 2 < body.values.size by omega]
                                have hfr40_sz : fr40.env.size = body.values.size := by
                                  simp [fr40, fr03, fr02, fr01, fr0, frame0]
                                have hat40 : AtStmt fr40 nb4 ⟨sid40, .define vf2 (.forward fw2)⟩ :=
                                  ⟨hfl, by simp [fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb4],
                                   by simp [fr40, Frame.goto, hstmts4], rfl⟩
                                have hst40 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) hat40 (by rw [hfw2]; exact hfr40_2) (by (try dsimp only [ValueId] at *); omega)
                                let fr41 := (fr40.setVal vf2 (.int slen)).succ
                                have hat41 : AtStmt fr41 nb4 ⟨sid41, .define vl1 (.load ⟨.capabilityTarget 0, #[.field 1], pl1.ty⟩ m41)⟩ := by
                                  rw [← hpl1Eq]; exact ⟨hfl, by simp [fr41, Frame.succ, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb4],
                                    by simp [fr41, Frame.succ, fr40, Frame.goto, hstmts4], rfl⟩
                                have hst41 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) hat41
                                  (by simp [fr41, Frame.succ, Frame.setVal, (by (try dsimp only [ValueId] at *); omega : vf2 ≠ 0), hfr40_0])
                                  (by simp [fr41, Frame.succ, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hvi0])
                                  hci0 hck0 hc hsi0 hfts0 hft1 rfl (by simp [fr41, Frame.succ, Frame.setVal, hfr40_sz, hvl1lt])
                                let fr42 := (fr41.setVal vl1 (.int flen)).succ
                                have hat42 : AtStmt fr42 nb4 ⟨sid42, .define vf1 (.forward fw1)⟩ :=
                                  ⟨hfl, by simp [fr42, Frame.succ, fr41, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb4],
                                   by simp [fr42, Frame.succ, fr41, fr40, Frame.goto, hstmts4], rfl⟩
                                have hst42 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) (val := .int off) hat42
                                  (by rw [hfw1]; simp [fr42, Frame.succ, Frame.setVal, fr41,
                                        (by (try dsimp only [ValueId] at *); omega : vl1 ≠ 1),
                                        (by (try dsimp only [ValueId] at *); omega : vf2 ≠ 1), hfr40_1])
                                  (by simp [fr42, Frame.succ, Frame.setVal, fr41, hfr40_sz, hvf1lt])
                                let fr43 := (fr42.setVal vf1 (.int off)).succ
                                have hat43 : AtStmt fr43 nb4 ⟨sid43, .define vsub (.binary (.sub .wrapping) ls rs)⟩ :=
                                  ⟨hfl, by simp [fr43, Frame.succ, fr42, fr41, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb4],
                                   by simp [fr43, Frame.succ, fr42, fr41, fr40, Frame.goto, hstmts4], rfl⟩
                                have hst43 := step_define_sub_wrapping (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) (a := flen) (b := off) (ty := viL1.ty) hat43
                                  (by rw [hls]; simp [fr43, Frame.succ, Frame.setVal, fr42, fr41, hfr40_sz, hvl1lt,
                                        (by (try dsimp only [ValueId] at *); omega : vf1 ≠ vl1)])
                                  (by rw [hrs]; simp [fr43, Frame.succ, Frame.setVal, fr42, fr41, hfr40_sz, hvf1lt])
                                  (by rw [hls]; simp [fr43, Frame.succ, fr42, fr41, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hvl1Ty])
                                  hty4.1.2 (by (try dsimp only [ValueId] at *); omega) hflen (by simp [fr43, Frame.succ, Frame.setVal, fr42, fr41, hfr40_sz, hvsublt])
                                let fr44 := (fr43.setVal vsub (.int (flen - off : Nat))).succ
                                have hat44 : AtStmt fr44 nb4 ⟨sid44, .define vc1 (.binary (.comp .gt) l1 r1)⟩ :=
                                  ⟨hfl, by simp [fr44, Frame.succ, fr43, fr42, fr41, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb4],
                                   by simp [fr44, Frame.succ, fr43, fr42, fr41, fr40, Frame.goto, hstmts4], rfl⟩
                                have hst44 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) (a := slen) (b := (flen - off : Nat)) (ty := viF2.ty) (bits := 256) (sg := false) hat44
                                  (by rw [hl1']; simp [fr44, Frame.succ, Frame.setVal, fr43, fr42, fr41, hfr40_sz, hvf2lt,
                                        (by (try dsimp only [ValueId] at *); omega : vsub ≠ vf2),
                                        (by (try dsimp only [ValueId] at *); omega : vf1 ≠ vf2),
                                        (by (try dsimp only [ValueId] at *); omega : vl1 ≠ vf2)])
                                  (by rw [hr1']; simp [fr44, Frame.succ, Frame.setVal, fr43, fr42, fr41, hfr40_sz, hvsublt])
                                  (by rw [hl1']; simp [fr44, Frame.succ, fr43, fr42, fr41, fr40, Frame.goto, fr03, fr02, fr01, fr0, frame0, hvf2Ty])
                                  hty4.1.1 (by simp [fr44, Frame.succ, Frame.setVal, fr43, fr42, fr41, hfr40_sz, hvc1lt])
                                have hcmp1_false : decide ((slen : Int) > ((flen - off : Nat) : Int)) = false := by
                                  simp [decide_eq_false_iff_not]; omega
                                rw [hcmp1_false] at hst44
                                let fr45 := (fr44.setVal vc1 (.bool false)).succ
                                have hbr4 : StepTo P (specHost regionLen creations) I ⟨fr45 :: rest⟩ s w
                                    ⟨(fr45.goto 2) :: rest⟩ s w := by
                                  have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := fr45) (blk := nb4) (blkT := nb2) (cond := cnd1) (thenT := t1) (elseT := e1) (bVal := false)
                                    (rest := rest) (s := s) (w := w) hfl
                                    (by simp [fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb4])
                                    (by simp [fr45, fr44, fr43, fr42, fr41, fr40, hstmts4])
                                    rfl htm4
                                    (by rw [hcnd1]; simp [fr45, fr44, fr43, fr42, fr41, Frame.setVal, hfr40_sz, hvc1lt])
                                    (by simp [Array.isEmpty_iff.mp he1e])
                                    (by simp [fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, he1b, hnb2])
                                    hpar2
                                  simpa [he1b] using h
                                -- nb2
                                let fr20 := fr45.goto 2
                                split at hok2; swap; · cases hok2
                                rename_i sid20 vu1 sid21 vu2 fu gt2 hss2 htm2
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok2
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvu1lt, hvu2lt⟩, hvu1n0⟩, hvu1n1⟩, hvu1n2⟩, hvu2n0⟩, hvu2n1⟩, hvu2n2⟩, hfu⟩, hgt2b⟩, hgt2e⟩ := hok2
                                have hstmts2 : nb2.statements =
                                    #[⟨sid20, .define vu1 (.const (.value .unit))⟩,
                                      ⟨sid21, .define vu2 (.forward fu)⟩] := by
                                  have := congrArg Array.mk hss2; simpa using this
                                have hfr20_sz : fr20.env.size = body.values.size := by
                                  simp [fr20, fr45, fr44, fr43, fr42, fr41, hfr40_sz]
                                have hat20 : AtStmt fr20 nb2 ⟨sid20, .define vu1 (.const (.value .unit))⟩ :=
                                  ⟨hfl, by simp [fr20, Frame.goto, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb2],
                                   by simp [fr20, Frame.goto, hstmts2], rfl⟩
                                have hst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) hat20 (evalExpr_sconstUnit rfl) (by (try dsimp only [ValueId] at *); omega)
                                let fr21 := (fr20.setVal vu1 unitValue).succ
                                have hat21 : AtStmt fr21 nb2 ⟨sid21, .define vu2 (.forward fu)⟩ :=
                                  ⟨hfl, by simp [fr21, Frame.succ, fr20, Frame.goto, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb2],
                                   by simp [fr21, Frame.succ, fr20, Frame.goto, hstmts2], rfl⟩
                                have hst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) (val := unitValue) hat21
                                  (by rw [hfu]; simp [fr21, Frame.succ, Frame.setVal, hfr20_sz, hvu1lt])
                                  (by simp [fr21, Frame.succ, Frame.setVal, hfr20_sz, hvu2lt])
                                let fr22 := (fr21.setVal vu2 unitValue).succ
                                have hgt2' : StepTo P (specHost regionLen creations) I ⟨fr22 :: rest⟩ s w
                                    ⟨(fr22.goto 3) :: rest⟩ s w := by
                                  have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                                    cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                                  exact step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := fr22) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                                    (by simp [fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb2])
                                    (by simp [fr22, Frame.succ, fr21, fr20, Frame.goto, hstmts2])
                                    rfl (by rw [htm2, hgt2Eq])
                                    (by simp [fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3])
                                    hpar3
                                -- nb3
                                let fr30 := fr22.goto 3
                                have hfr30_sz : fr30.env.size = body.values.size := by
                                  simp [fr30, fr22, fr21, hfr20_sz]
                                have hfr30_0 : fr30.env[0]? = some (some (.ref (.cell cFrame []))) := by
                                  dsimp only [fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvu2n0, succ_env, setVal_env_ne _ hvu1n0,
                                    goto_env, succ_env, setVal_env_ne _ hvc1n0, succ_env, setVal_env_ne _ hvsubn0,
                                    succ_env, setVal_env_ne _ hvf1n0, succ_env, setVal_env_ne _ hvl1n0,
                                    succ_env, setVal_env_ne _ hvf2n0]; exact hfr40_0
                                have hfr30_1 : fr30.env[1]? = some (some (.int off)) := by
                                  dsimp only [fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvu2n1, succ_env, setVal_env_ne _ hvu1n1,
                                    goto_env, succ_env, setVal_env_ne _ hvc1n1, succ_env, setVal_env_ne _ hvsubn1,
                                    succ_env, setVal_env_ne _ hvf1n1, succ_env, setVal_env_ne _ hvl1n1,
                                    succ_env, setVal_env_ne _ hvf2n1]; exact hfr40_1
                                have hfr30_2 : fr30.env[2]? = some (some (.int slen)) := by
                                  dsimp only [fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41]
                                  rw [goto_env, succ_env, setVal_env_ne _ hvu2n2, succ_env, setVal_env_ne _ hvu1n2,
                                    goto_env, succ_env, setVal_env_ne _ hvc1n2, succ_env, setVal_env_ne _ hvsubn2,
                                    succ_env, setVal_env_ne _ hvf1n2, succ_env, setVal_env_ne _ hvl1n2,
                                    succ_env, setVal_env_ne _ hvf2n2]; exact hfr40_2
                                have hplpEq : plp = ⟨.capabilityTarget 0, #[.field 0], plp.ty⟩ := place_cap_field_eq hplpB hplpP
                                have hstmts3 : nb3.statements =
                                    #[⟨sid30, .define np (.load plp m30)⟩,
                                      ⟨sid31, .define np2 (.call sp31 poN #[ap0, ap1] #[])⟩,
                                      ⟨sid32, .define nf2 (.forward fwLen)⟩,
                                      ⟨sid33, .define nf (.aggregateMake mty3 #[mf30, mf31])⟩] := by
                                  have := congrArg Array.mk hss3; simpa using this
                                have hat30 : AtStmt fr30 nb3 ⟨sid30, .define np (.load ⟨.capabilityTarget 0, #[.field 0], plp.ty⟩ m30)⟩ := by
                                  rw [← hplpEq]; exact ⟨hfl, by simp [fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3],
                                    by simp [fr30, Frame.goto, hstmts3], rfl⟩
                                have hst30 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) hat30 hfr30_0
                                  (by simp [fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hvi0])
                                  hci0 hck0 hc hsi0 hfts0 hft0 rfl (by (try dsimp only [ValueId] at *); omega)
                                let fr31 := (fr30.setVal np (.ptr addrN)).succ
                                have hat31 : AtStmt fr31 nb3 ⟨sid31, .define np2 (.call sp31 poN #[ap0, ap1] #[])⟩ :=
                                  ⟨hfl, by simp [fr31, Frame.succ, fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3],
                                   by simp [fr31, Frame.succ, fr30, Frame.goto, hstmts3], rfl⟩
                                have hargs31 : (#[ap0, ap1] : Array Fe.IR.Operand).mapM (fun o => fr31.value o.value) =
                                    (pure #[.ptr addrN, .int off] : InterpM Fe.EVM.Env World (Array Value)) := by
                                  simp [Frame.value, hap0, hap1, fr31, Frame.succ, Frame.setVal, hfr30_sz, hnplt,
                                    (by (try dsimp only [ValueId] at *); omega : np ≠ 1), hfr30_1]
                                have hpoBodySome : (nBodyOf P poN).isSome = true := by
                                  unfold ptrOffsetOk bodyOf at hpoOk
                                  cases h : nBodyOf P poN <;> simp [h] at hpoOk ⊢
                                have hst31 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                                  (rest := rest) (s := s) (w := w) hat31 hargs31 hpoBodySome
                                  (by simp [fr31, hfr30_sz, hnp2lt]) rfl
                                  (hpoN ({ fr31 with work := [], pending := some ⟨.define np2, #[]⟩ } :: rest))
                                let fr32 := (fr31.setVal np2 (.ptr (addrN + off))).succ
                                have hat32 : AtStmt fr32 nb3 ⟨sid32, .define nf2 (.forward fwLen)⟩ :=
                                  ⟨hfl, by simp [fr32, fr31, fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3],
                                   by simp [fr32, Frame.succ, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                                have hst32 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) (val := .int slen) hat32
                                  (by rw [hfwLen]; simp [fr32, Frame.succ, Frame.setVal, fr31,
                                        (by (try dsimp only [ValueId] at *); omega : np2 ≠ 2),
                                        (by (try dsimp only [ValueId] at *); omega : np ≠ 2), hfr30_2])
                                  (by simp [fr32, Frame.succ, Frame.setVal, fr31, hfr30_sz, hnf2lt])
                                let fr33 := (fr32.setVal nf2 (.int slen)).succ
                                have hat33 : AtStmt fr33 nb3 ⟨sid33, .define nf (.aggregateMake mty3 #[mf30, mf31])⟩ :=
                                  ⟨hfl, by simp [fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3],
                                   by simp [fr33, Frame.succ, fr32, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                                have hagg33 : (#[mf30, mf31] : Array Fe.IR.Operand).mapM (fun o => fr33.value o.value) =
                                    (pure #[.ptr (addrN + off), .int slen] : InterpM Fe.EVM.Env World (Array Value)) := by
                                  simp [Frame.value, hmf30, hmf31, fr33, Frame.succ, Frame.setVal, fr32, fr31, hfr30_sz,
                                    hnf2lt, hnp2lt, (by (try dsimp only [ValueId] at *); omega : nf2 ≠ np2)]
                                have hst33 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s) (w := w) hat33 hagg33 (by simp [fr33, Frame.succ, Frame.setVal, fr32, fr31, hfr30_sz, hnfl3])
                                let fr34 := (fr33.setVal nf (.agg #[.ptr (addrN + off), .int slen])).succ
                                refine ⟨fr0, s, w, fr34, hent0,
                                  .step hst00 (Steps.trans hst01 (.step hst02 (.step hbr0
                                    (.step hst40 (Steps.trans hst41 (.step hst42 (.step hst43 (.step hst44 (.step hbr4
                                      (.step hst20 (.step hst21 (.step hgt2'
                                        (Steps.trans hst30 (Steps.trans hst31 (.step hst32 (.step hst33 (.refl _ _ _))))))))))))))))), ?_⟩
                                refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, nb3, some nr3,
                                  by simp [fr34, fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr45, fr44, fr43, fr42, fr41, fr40, fr03, fr02, fr01, fr0, frame0, hnb3],
                                  by simp [fr34, Frame.succ, fr33, fr32, fr31, fr30, Frame.goto, hstmts3],
                                  htm3, by simp [RetVal, hnr3, fr34, Frame.succ, Frame.setVal, fr33, fr32, fr31, hfr30_sz, hnfl3]⟩

/-- `core::abi::AbiFrame::tail`: returns `{ ptr_offset(ptr, off), len - off }` when `off ≤ flen`. -/
theorem abiFrameTail_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {b baseOff flen off addrN cFrame : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiFrameTailOk P S.module gU gN = true)
    (hle : off ≤ flen) (hflen : flen < 2 ^ 256)
    (hboff : baseOff + off < 2 ^ 256) (haddr : addrN + off < 2 ^ 256)
    (hc : s.cells[cFrame]? = some (some (.agg #[.ptr addrN, .int flen])))
    (hrun : ExecFunc S I gU [.agg [.ptr b baseOff, .int 256 flen], .int 256 off] st o) :
    o = .ret [.agg [.ptr b (baseOff + off), .int 256 (flen - off)]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cFrame []), .int off] #[] rest s w
      (.agg #[.ptr (addrN + off), .int (flen - off : Nat)]) s w := by
  unfold abiFrameTailOk at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 v1 b1 body fU hu hbN hfU
  have hps : ([(v0, Fe.Sonatina.Ty.struct sn0), (v1, Fe.Sonatina.Ty.int 256)] : List (Nat × Fe.Sonatina.Ty)) =
      [(v0, .struct sn0), (v1, .int 256)] := rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hrest⟩ := hok
  cases hvi0 : body.values[0]? with
  | none => simp [hvi0] at hcap0
  | some vi0 =>
    rw [hvi0] at hcap0; dsimp only at hcap0
    obtain ⟨cinfo0, sty0, sinfo0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := isCapViewStruct_spec hcap0
    split at hrest; swap; · cases hrest
    rename_i vLen a0 vC1 a1 vLen' vC1' bOob bJ hbd1 ht1
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨ha0, ha1⟩, hvLen'⟩, hvC1'⟩, hblk1⟩ := hrest
    subst a0; subst a1; subst vLen'; subst vC1'
    cases hbo : fU.block? bOob with
    | none => simp [hbo] at hblk1
    | some bo =>
      cases hbj : fU.block? bJ with
      | none => simp [hbo, hbj] at hblk1
      | some bj =>
        rw [hbo, hbj] at hblk1; dsimp only at hblk1
        simp only [Bool.and_eq_true] at hblk1
        obtain ⟨⟨⟨⟨_, _⟩, hphJ⟩, hbdJ⟩, htJ⟩ := hblk1
        split at htJ; swap; · cases htJ
        rename_i bWork htJeq
        cases hbw : fU.block? bWork with
        | none => simp [hbw] at htJ
        | some bw =>
          rw [hbw] at htJ; dsimp only at htJ
          simp only [Bool.and_eq_true] at htJ
          obtain ⟨hphW, hrestW⟩ := htJ
          split at hrestW; swap; · cases hrestW
          rename_i vPtr a0' vPtr2 poU vPtr' a1' vLen2 a0'' vRem vLen2' a1'' vF snF1 snF2 vPtr2' vRem' vF' hbdW htW
          simp only [Bool.and_eq_true, beq_iff_eq] at hrestW
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0', hvPtr'⟩, ha1'⟩, ha0''⟩, hvLen2'⟩, ha1''⟩, hvPtr2'⟩, hvRem'⟩, hvF'⟩, hNblks⟩ := hrestW
          subst a0'; subst vPtr'; subst a1'; subst a0''; subst vLen2'; subst a1''; subst vPtr2'; subst vRem'; subst vF'
          cases hnb0 : body.blocks[0]? with
          | none => simp [hnb0] at hNblks
          | some nb0 =>
            cases hnb2 : body.blocks[2]? with
            | none => simp [hnb0, hnb2] at hNblks
            | some nb2 =>
              cases hnb3 : body.blocks[3]? with
              | none => simp [hnb0, hnb2, hnb3] at hNblks
              | some nb3 =>
                rw [hnb0, hnb2, hnb3] at hNblks; dsimp only at hNblks
                simp only [Bool.and_eq_true, Array.isEmpty_iff] at hNblks
                obtain ⟨⟨⟨⟨⟨hpar0, hpar2⟩, hpar3⟩, hok0⟩, hok2⟩, hok3⟩ := hNblks
                -- Unpack nb3 first to get poN and hpoOk
                split at hok3; swap; · cases hok3
                rename_i sid30 np plp0 m30 sid31 np2 sp31 poN argsP effsP sid32 nl plp1 m32 sid33 noff fO sid34 nrem lS rS sid35 nf mty3 mFields nr3 hss3 htm3
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok3
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnplt, hnp2lt⟩, hnllt⟩, hnofflt⟩, hnremlt⟩, hnfl3⟩, hnp0⟩, hnp1⟩, hnp20⟩, hnp21⟩, hnl1⟩, hnlnp2⟩, hnoffnp2⟩, hnoffnl⟩, hnremnp2⟩, hplp0B⟩, hplp0P⟩, hplp1B⟩, hplp1P⟩, hcaP⟩, hfO⟩, hlS⟩, hrS⟩, hmf3⟩, hnr3⟩, hnlTy⟩, hpoOk⟩ := hok3
                obtain ⟨ap0, ap1, rfl, rfl, hap0, hap1⟩ := callArgsIs_2 hcaP
                obtain ⟨mf30, mf31, rfl, hmf30, hmf31⟩ := argVals_eq_2 hmf3
                -- U side
                have hUandPo :
                    o = .ret [.agg [.ptr b (baseOff + off), .int 256 (flen - off)]] st ∧
                    (∀ restPo, ReturnsTo P (specHost regionLen creations) I poN
                      #[.ptr addrN, .int off] #[] restPo s w (.ptr (addrN + off)) s w) := by
                  obtain ⟨fU', env0, hfU', _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
                  rw [hfU] at hfU'; cases hfU'
                  have hndAll := uSingleBlock_nodupAll hu hfU
                  rw [hps] at hndAll hbind
                  have hndP : [v0, v1].Nodup := by simpa using (List.nodup_append.mp hndAll).1
                  have hv01 : v0 ≠ v1 := by simp at hndP; exact hndP
                  have he0 := bindVals_empty_two hbind; subst he0
                  let env0' : HEnv := (({} : HEnv).insert v0 (.agg [.ptr b baseOff, .int 256 flen])).insert v1 (.int 256 off)
                  have dne : ∀ {bid blk v p}, fU.block? bid = some blk →
                      v ∈ blk.body.flatMap (fun s => s.dsts.map (·.1)) → p ∈ [v0, v1] → v ≠ p :=
                    fun hbl hv hp => nodupAll_dst_ne_param' hndAll hbl hv (by simpa using hp)
                  have hvLen_ne0 : vLen ≠ v0 := dne hb1 (by simp [hbd1]) (by simp)
                  have hvLen_ne1 : vLen ≠ v1 := dne hb1 (by simp [hbd1]) (by simp)
                  have hvC1_ne0 : vC1 ≠ v0 := dne hb1 (by simp [hbd1]) (by simp)
                  have hvC1_ne1 : vC1 ≠ v1 := dne hb1 (by simp [hbd1]) (by simp)
                  obtain ⟨bo1, hbo1', hcont1⟩ := hblocks_step_body hb1 hph1 hblks
                  rw [hbd1] at hbo1'
                  have hl0 : env0'[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                    rw [insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
                  have hl1 : env0'[v1]? = some (.int 256 off) := Std.TreeMap.getElem?_insert_self
                  have hst1a : stepInst S.ctx I env0' st (.extractConst (.var v0) 1) =
                      .ok [.int 256 flen] st := by simp [stepInst, evalOp, hl0]
                  obtain ⟨env1a, hbv1a, hbo1a⟩ := hbody_inst_ok hbo1' hst1a
                  have he1a := bindVals_one_insert hbv1a; subst he1a
                  have hst1b : stepInst S.ctx I (env0'.insert vLen (.int 256 flen)) st
                      (.base (.cmp .gt (.var v1) (.var vLen))) = .ok [.int 1 0] st := by
                    have hl1a : (env0'.insert vLen (.int 256 flen))[v1]? = some (.int 256 off) := by
                      rw [insert_ne hvLen_ne1, hl1]
                    have hng : ¬(flen < off) := by omega
                    simp [stepInst, evalOp, hl1a,
                      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.CmpOp.eval, hng]
                  obtain ⟨env1b, hbv1b, hbo1b⟩ := hbody_inst_ok hbo1a hst1b
                  have he1b := bindVals_one_insert hbv1b; subst he1b
                  have hbo1Eq := hbody_nil_eq hbo1b; subst hbo1Eq
                  dsimp only at hcont1
                  rcases hcont1 with ⟨d1, ht1', hblksJ⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
                  swap; · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                  swap; · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                  rw [ht1] at ht1'
                  simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
                    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar,
                    ↓reduceIte, TRes.goto.injEq] at ht1'
                  subst ht1'
                  -- bj: empty, jump bWork
                  let env1 := (env0'.insert vLen (.int 256 flen)).insert vC1 (.int 1 0)
                  obtain ⟨boJ, hboJ, hcontJ⟩ := hblocks_step_body hbj (List.isEmpty_iff.mp hphJ) hblksJ
                  rw [List.isEmpty_iff.mp hbdJ] at hboJ
                  have hboJEq := hbody_nil_eq hboJ; subst hboJEq
                  dsimp only at hcontJ
                  rcases hcontJ with ⟨dJ, htJ', hblksW⟩ | ⟨_, htJ', _⟩ | ⟨_, htJ', _⟩
                  swap; · rw [htJeq] at htJ'; simp [stepTerm] at htJ'
                  swap; · rw [htJeq] at htJ'; simp [stepTerm] at htJ'
                  rw [htJeq] at htJ'; simp only [stepTerm, TRes.goto.injEq] at htJ'; subst htJ'
                  -- bw: extract v0 0 -> vPtr; call poU [vPtr, v1] -> vPtr2; extract v0 1 -> vLen2; sub vLen2 v1 -> vRem; aggMake [vPtr2, vRem] -> vF; ret [vF]
                  have hndW := nodupAll_block_nodup hndAll hbw
                  rw [hbdW] at hndW
                  have hvPtr2_ne_vLen2 : vLen2 ≠ vPtr2 := by
                    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndW
                    exact fun h => hndW.2.1 (Or.inl h.symm)
                  have hvPtr2_ne_vRem : vRem ≠ vPtr2 := by
                    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndW
                    exact fun h => hndW.2.1 (Or.inr (Or.inl h.symm))
                  have hvPtr_ne0 : vPtr ≠ v0 := dne hbw (by simp [hbdW]) (by simp)
                  have hvPtr_ne1 : vPtr ≠ v1 := dne hbw (by simp [hbdW]) (by simp)
                  have hvPtr2_ne0 : vPtr2 ≠ v0 := dne hbw (by simp [hbdW]) (by simp)
                  have hvPtr2_ne1 : vPtr2 ≠ v1 := dne hbw (by simp [hbdW]) (by simp)
                  have hvLen2_ne1 : vLen2 ≠ v1 := dne hbw (by simp [hbdW]) (by simp)
                  obtain ⟨boW, hboW, hcontW⟩ := hblocks_step_body hbw (List.isEmpty_iff.mp hphW) hblksW
                  rw [hbdW] at hboW
                  have hl0_1 : env1[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                    rw [insert_ne hvC1_ne0, insert_ne hvLen_ne0, hl0]
                  have hl1_1 : env1[v1]? = some (.int 256 off) := by
                    rw [insert_ne hvC1_ne1, insert_ne hvLen_ne1, hl1]
                  have hstWa : stepInst S.ctx I env1 st (.extractConst (.var v0) 0) =
                      .ok [.ptr b baseOff] st := by simp [stepInst, evalOp, hl0_1]
                  obtain ⟨envWa, hbvWa, hboWa⟩ := hbody_inst_ok hboW hstWa
                  have heWa := bindVals_one_insert hbvWa; subst heWa
                  have hl1_Wa : (env1.insert vPtr (.ptr b baseOff))[v1]? = some (.int 256 off) := by
                    rw [insert_ne hvPtr_ne1, hl1_1]
                  have hargsPo : ([.var vPtr, .var v1] : List Fe.Sonatina.Operand).mapM
                      (evalOp (env1.insert vPtr (.ptr b baseOff))) = some [.ptr b baseOff, .int 256 off] := by
                    simp [evalOp, hl1_Wa]
                  rcases hbody_call_step hboWa hargsPo with
                    ⟨valsPo, stPo, envWb, hcallPo, hbvWb, hboWb⟩ | ⟨outPo, hcallPo, _⟩
                  swap
                  · have ⟨hret, _⟩ := ptrOffset_sound (regionLen := regionLen) (creations := creations) (s := s) (w := w) (rest := [])
                      hpoOk (by omega) (by omega : addrN < 2 ^ 256) hcallPo
                    cases hret
                  have hpoRes := fun restPo =>
                    ptrOffset_sound (regionLen := regionLen) (creations := creations) (s := s) (w := w) (rest := restPo)
                      hpoOk (by omega) (by omega : addrN < 2 ^ 256) hcallPo
                  obtain ⟨hoPo, _⟩ := hpoRes []
                  rw [Nat.mod_eq_of_lt hboff] at hoPo
                  cases hoPo
                  have heWb := bindVals_one_insert hbvWb; subst heWb
                  let envWb' := (env1.insert vPtr (.ptr b baseOff)).insert vPtr2 (.ptr b (baseOff + off))
                  have hl0_Wb : envWb'[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                    rw [insert_ne hvPtr2_ne0, insert_ne hvPtr_ne0, hl0_1]
                  have hstWc : stepInst S.ctx I envWb' st (.extractConst (.var v0) 1) =
                      .ok [.int 256 flen] st := by simp [stepInst, evalOp, hl0_Wb]
                  obtain ⟨envWc, hbvWc, hboWc⟩ := hbody_inst_ok hboWb hstWc
                  have heWc := bindVals_one_insert hbvWc; subst heWc
                  have hl1_Wc : (envWb'.insert vLen2 (.int 256 flen))[v1]? = some (.int 256 off) := by
                    rw [insert_ne hvLen2_ne1, insert_ne hvPtr2_ne1, insert_ne hvPtr_ne1, hl1_1]
                  have hstWd : stepInst S.ctx I (envWb'.insert vLen2 (.int 256 flen)) st
                      (.base (.bin .sub (.var vLen2) (.var v1))) = .ok [.int 256 (flen - off)] st := by
                    have hsubEq : Fe.Sonatina.wrap 256 ((flen : Int) - (off : Int)) = flen - off := by
                      unfold Fe.Sonatina.wrap; omega
                    simp [stepInst, evalOp, hl1_Wc, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
                      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, hsubEq]
                  obtain ⟨envWd, hbvWd, hboWd⟩ := hbody_inst_ok hboWc hstWd
                  have heWd := bindVals_one_insert hbvWd; subst heWd
                  have hlPtr2_Wd : ((envWb'.insert vLen2 (.int 256 flen)).insert vRem (.int 256 (flen - off)))[vPtr2]? =
                      some (.ptr b (baseOff + off)) := by
                    rw [insert_ne hvPtr2_ne_vRem, insert_ne hvPtr2_ne_vLen2, Std.TreeMap.getElem?_insert_self]
                  have hargsWe : ([AggArg.op (.var vPtr2), AggArg.op (.var vRem)] : List AggArg).mapM
                      (evalAggArg S.ctx ((envWb'.insert vLen2 (.int 256 flen)).insert vRem (.int 256 (flen - off)))) =
                      some [.ptr b (baseOff + off), .int 256 (flen - off)] := by
                    simp [evalAggArg, evalOp, hlPtr2_Wd]
                  have hboWe := hbody_aggMake_step hargsWe hboWd
                  have hboWEq := hbody_nil_eq hboWe; subst hboWEq
                  dsimp only at hcontW
                  rcases hcontW with ⟨_, htW', _⟩ | ⟨vals, htW', ho⟩ | ⟨_, htW', _⟩
                  · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                  · rw [htW] at htW'
                    simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self,
                      List.mapM_cons, List.mapM_nil, Option.pure_def] at htW'
                    exact ⟨by rcases htW' with ⟨rfl, rfl⟩; exact ho, fun restPo => by have h := (hpoRes restPo).2; rwa [Nat.mod_eq_of_lt haddr] at h⟩
                  · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                obtain ⟨hretU, hpoN⟩ := hUandPo
                refine ⟨hretU, ?_⟩
                -- N side: nb0 -> nb2 -> nb3
                have hfl : NoFlags body := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
                  exact simpleNoFlags_noFlags hsb.1.1.2
                have hentb : body.entry = 0 := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
                  exact hsb.1.1.1.1.1.1
                have hvlt : 2 ≤ body.values.size := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
                have hft0 : ∃ ft0, fts0[0]? = some ft0 :=
                  ⟨fts0[0]'(by (try dsimp only [ValueId] at *); omega), Array.getElem?_eq_getElem (by (try dsimp only [ValueId] at *); omega)⟩
                have hft1 : ∃ ft1, fts0[1]? = some ft1 :=
                  ⟨fts0[1]'(by (try dsimp only [ValueId] at *); omega), Array.getElem?_eq_getElem (by (try dsimp only [ValueId] at *); omega)⟩
                obtain ⟨ft0, hft0⟩ := hft0
                obtain ⟨ft1, hft1⟩ := hft1
                have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
                  (s := s) (w := w) (v0 := .ref (.cell cFrame [])) (v1 := .int off)
                  hbN hsb (fun i _ hc => by simp at hc; subst hc; exact ⟨.cell cFrame [], rfl⟩)
                let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cFrame []))).setVal 1 (.int off)
                -- nb0
                split at hok0; swap; · cases hok0
                rename_i sid00 vf0 fw0 sid01 vl0 pl0 m01 sid02 vc0 l0 r0 cnd0 t0 e0 hss0 htm0
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok0
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvf0lt, hvl0lt⟩, hvc0lt⟩, hvf0n0⟩, hvf0n1⟩, hvl0n0⟩, hvl0n1⟩, hvl0nf0⟩, hvc0n0⟩, hvc0n1⟩, hfw0⟩, hpl0B⟩, hpl0P⟩, hl0⟩, hr0⟩, hcnd0⟩, he0b⟩, he0e⟩, hty0⟩ := hok0
                cases hvf0Ty : body.values[vf0]? with
                | none => simp [hvf0Ty] at hty0
                | some viF0 =>
                  cases hvl0Ty : body.values[vl0]? with
                  | none => simp [hvf0Ty, hvl0Ty] at hty0
                  | some viL0 =>
                    rw [hvf0Ty, hvl0Ty] at hty0; dsimp only at hty0
                    simp only [Bool.and_eq_true] at hty0
                    have hpl0Eq := place_cap_field_eq hpl0B hpl0P
                    have hplp0Eq := place_cap_field_eq hplp0B hplp0P
                    have hplp1Eq := place_cap_field_eq hplp1B hplp1P
                    have hstmts0 : nb0.statements =
                        #[⟨sid00, .define vf0 (.forward fw0)⟩,
                          ⟨sid01, .define vl0 (.load pl0 m01)⟩,
                          ⟨sid02, .define vc0 (.binary (.comp .gt) l0 r0)⟩] := by
                      have := congrArg Array.mk hss0; simpa using this
                    have hat00 : AtStmt fr0 nb0 ⟨sid00, .define vf0 (.forward fw0)⟩ :=
                      ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0, hstmts0], rfl⟩
                    have hst00 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) (val := .int off) hat00 (by rw [hfw0]; simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega])
                      (by simp [fr0, Frame.setVal, frame0, hvf0lt])
                    let fr01 := (fr0.setVal vf0 (.int off)).succ
                    have hat01 : AtStmt fr01 nb0 ⟨sid01, .define vl0 (.load ⟨.capabilityTarget 0, #[.field 1], pl0.ty⟩ m01)⟩ := by
                      rw [← hpl0Eq]; exact ⟨hfl, by simp [fr01, Frame.succ, fr0, frame0, hentb, hnb0],
                        by simp [fr01, Frame.succ, fr0, frame0, hstmts0], rfl⟩
                    have hst01 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) hat01
                      (by simp [fr01, Frame.succ, Frame.setVal, fr0, frame0, show 0 < body.values.size by omega,
                            (by (try dsimp only [ValueId] at *); omega : vf0 ≠ 0)])
                      (by simp [fr01, Frame.succ, fr0, frame0, hvi0]) hci0 hck0 hc hsi0 hfts0 hft1 rfl
                      (by simp [fr01, Frame.succ, Frame.setVal, fr0, frame0, hvl0lt])
                    let fr02 := (fr01.setVal vl0 (.int flen)).succ
                    have hat02 : AtStmt fr02 nb0 ⟨sid02, .define vc0 (.binary (.comp .gt) l0 r0)⟩ :=
                      ⟨hfl, by simp [fr02, Frame.succ, fr01, fr0, frame0, hentb, hnb0],
                       by simp [fr02, Frame.succ, fr01, fr0, frame0, hstmts0], rfl⟩
                    have hst02 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) (a := off) (b := flen) (ty := viF0.ty) (bits := 256) (sg := false) hat02
                      (by rw [hl0]; simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvf0lt,
                            (by (try dsimp only [ValueId] at *); omega : vl0 ≠ vf0)])
                      (by rw [hr0]; simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvl0lt])
                      (by rw [hl0]; simp [fr02, Frame.succ, fr01, fr0, frame0, hvf0Ty]) hty0.1
                      (by simp [fr02, Frame.succ, Frame.setVal, fr01, fr0, frame0, hvc0lt])
                    have hcmp0_false : decide ((off : Int) > (flen : Int)) = false := by
                      simp [decide_eq_false_iff_not]; omega
                    rw [hcmp0_false] at hst02
                    let fr03 := (fr02.setVal vc0 (.bool false)).succ
                    have hbr0 : StepTo P (specHost regionLen creations) I ⟨fr03 :: rest⟩ s w
                        ⟨(fr03.goto 2) :: rest⟩ s w := by
                      have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr03) (blk := nb0) (blkT := nb2) (cond := cnd0) (thenT := t0) (elseT := e0) (bVal := false)
                        (rest := rest) (s := s) (w := w) hfl
                        (by simp [fr03, Frame.succ, fr02, fr01, fr0, frame0, hentb, hnb0])
                        (by simp [fr03, Frame.succ, fr02, fr01, fr0, frame0, hstmts0])
                        rfl htm0
                        (by rw [hcnd0]; simp [fr03, Frame.succ, Frame.setVal, fr02, fr01, fr0, frame0, hvc0lt])
                        (by simp [Array.isEmpty_iff.mp he0e])
                        (by simp [fr03, fr02, fr01, fr0, frame0, he0b, hnb2])
                        hpar2
                      simpa [he0b] using h
                    -- nb2
                    let fr20 := fr03.goto 2
                    split at hok2; swap; · cases hok2
                    rename_i sid20 vu1 sid21 vu2 fu gt2 hss2 htm2
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok2
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hvu1lt, hvu2lt⟩, hvu1n0⟩, hvu1n1⟩, hvu2n0⟩, hvu2n1⟩, hfu⟩, hgt2b⟩, hgt2e⟩ := hok2
                    have hstmts2 : nb2.statements =
                        #[⟨sid20, .define vu1 (.const (.value .unit))⟩,
                          ⟨sid21, .define vu2 (.forward fu)⟩] := by
                      have := congrArg Array.mk hss2; simpa using this
                    have hfr20_sz : fr20.env.size = body.values.size := by
                      simp [fr20, fr03, fr02, fr01, fr0, frame0]
                    have hat20 : AtStmt fr20 nb2 ⟨sid20, .define vu1 (.const (.value .unit))⟩ :=
                      ⟨hfl, by simp [fr20, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb2],
                       by simp [fr20, Frame.goto, hstmts2], rfl⟩
                    have hst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) hat20 (evalExpr_sconstUnit rfl) (by (try dsimp only [ValueId] at *); omega)
                    let fr21 := (fr20.setVal vu1 unitValue).succ
                    have hat21 : AtStmt fr21 nb2 ⟨sid21, .define vu2 (.forward fu)⟩ :=
                      ⟨hfl, by simp [fr21, Frame.succ, fr20, Frame.goto, fr03, fr02, fr01, fr0, frame0, hnb2],
                       by simp [fr21, Frame.succ, fr20, Frame.goto, hstmts2], rfl⟩
                    have hst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) (val := unitValue) hat21
                      (by rw [hfu]; simp [fr21, Frame.succ, Frame.setVal, hfr20_sz, hvu1lt])
                      (by simp [fr21, Frame.succ, Frame.setVal, hfr20_sz, hvu2lt])
                    let fr22 := (fr21.setVal vu2 unitValue).succ
                    have hgt2' : StepTo P (specHost regionLen creations) I ⟨fr22 :: rest⟩ s w
                        ⟨(fr22.goto 3) :: rest⟩ s w := by
                      have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                        cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                      exact step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr22) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                        (by simp [fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb2])
                        (by simp [fr22, Frame.succ, fr21, fr20, Frame.goto, hstmts2])
                        rfl (by rw [htm2, hgt2Eq])
                        (by simp [fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3])
                        hpar3
                    -- nb3
                    let fr30 := fr22.goto 3
                    have hfr30_sz : fr30.env.size = body.values.size := by
                      simp [fr30, fr22, fr21, hfr20_sz]
                    have hfr30_0 : fr30.env[0]? = some (some (.ref (.cell cFrame []))) := by
                      dsimp only [fr30, fr22, fr21, fr20, fr03, fr02, fr01]
                      rw [goto_env, succ_env, setVal_env_ne _ hvu2n0, succ_env, setVal_env_ne _ hvu1n0,
                        goto_env, succ_env, setVal_env_ne _ hvc0n0, succ_env, setVal_env_ne _ hvl0n0,
                        succ_env, setVal_env_ne _ hvf0n0]
                      simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
                    have hfr30_1 : fr30.env[1]? = some (some (.int off)) := by
                      dsimp only [fr30, fr22, fr21, fr20, fr03, fr02, fr01]
                      rw [goto_env, succ_env, setVal_env_ne _ hvu2n1, succ_env, setVal_env_ne _ hvu1n1,
                        goto_env, succ_env, setVal_env_ne _ hvc0n1, succ_env, setVal_env_ne _ hvl0n1,
                        succ_env, setVal_env_ne _ hvf0n1]
                      simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
                    have hstmts3 : nb3.statements =
                        #[⟨sid30, .define np (.load plp0 m30)⟩,
                          ⟨sid31, .define np2 (.call sp31 poN #[ap0, ap1] #[])⟩,
                          ⟨sid32, .define nl (.load plp1 m32)⟩,
                          ⟨sid33, .define noff (.forward fO)⟩,
                          ⟨sid34, .define nrem (.binary (.sub .wrapping) lS rS)⟩,
                          ⟨sid35, .define nf (.aggregateMake mty3 #[mf30, mf31])⟩] := by
                      have := congrArg Array.mk hss3; simpa using this
                    cases hviNl : body.values[nl]? with
                    | none => simp [hviNl] at hnlTy
                    | some viNl =>
                      rw [hviNl] at hnlTy; dsimp only at hnlTy
                      have hat30 : AtStmt fr30 nb3 ⟨sid30, .define np (.load ⟨.capabilityTarget 0, #[.field 0], plp0.ty⟩ m30)⟩ := by
                        rw [← hplp0Eq]; exact ⟨hfl, by simp [fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                          by simp [fr30, Frame.goto, hstmts3], rfl⟩
                      have hst30 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) hat30 hfr30_0
                        (by simp [fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hvi0])
                        hci0 hck0 hc hsi0 hfts0 hft0 rfl (by (try dsimp only [ValueId] at *); omega)
                      let fr31 := (fr30.setVal np (.ptr addrN)).succ
                      have hat31 : AtStmt fr31 nb3 ⟨sid31, .define np2 (.call sp31 poN #[ap0, ap1] #[])⟩ :=
                        ⟨hfl, by simp [fr31, Frame.succ, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                         by simp [fr31, Frame.succ, fr30, Frame.goto, hstmts3], rfl⟩
                      have hargs31 : (#[ap0, ap1] : Array Fe.IR.Operand).mapM (fun o => fr31.value o.value) =
                          (pure #[.ptr addrN, .int off] : InterpM Fe.EVM.Env World (Array Value)) := by
                        simp [Frame.value, hap0, hap1, fr31, Frame.succ, Frame.setVal, hfr30_sz, hnplt,
                          (by (try dsimp only [ValueId] at *); omega : np ≠ 1), hfr30_1]
                      have hpoBodySome : (nBodyOf P poN).isSome = true := by
                        unfold ptrOffsetOk bodyOf at hpoOk
                        cases h : nBodyOf P poN <;> simp [h] at hpoOk ⊢
                      have hst31 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                        (rest := rest) (s := s) (w := w) hat31 hargs31 hpoBodySome
                        (by simp [fr31, hfr30_sz, hnp2lt]) rfl
                        (hpoN ({ fr31 with work := [], pending := some ⟨.define np2, #[]⟩ } :: rest))
                      let fr32 := (fr31.setVal np2 (.ptr (addrN + off))).succ
                      have hat32 : AtStmt fr32 nb3 ⟨sid32, .define nl (.load ⟨.capabilityTarget 0, #[.field 1], plp1.ty⟩ m32)⟩ := by
                        rw [← hplp1Eq]; exact ⟨hfl, by simp [fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                          by simp [fr32, Frame.succ, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                      have hst32 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) hat32
                        (by simp [fr32, Frame.succ, Frame.setVal, fr31,
                              (by (try dsimp only [ValueId] at *); omega : np2 ≠ 0),
                              (by (try dsimp only [ValueId] at *); omega : np ≠ 0), hfr30_0])
                        (by simp [fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hvi0])
                        hci0 hck0 hc hsi0 hfts0 hft1 rfl (by simp [fr32, Frame.succ, Frame.setVal, fr31, hfr30_sz, hnllt])
                      let fr33 := (fr32.setVal nl (.int flen)).succ
                      have hat33 : AtStmt fr33 nb3 ⟨sid33, .define noff (.forward fO)⟩ :=
                        ⟨hfl, by simp [fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                         by simp [fr33, Frame.succ, fr32, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                      have hst33 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) (val := .int off) hat33
                        (by rw [hfO]; simp [fr33, Frame.succ, Frame.setVal, fr32, fr31,
                              (by (try dsimp only [ValueId] at *); omega : nl ≠ 1),
                              (by (try dsimp only [ValueId] at *); omega : np2 ≠ 1),
                              (by (try dsimp only [ValueId] at *); omega : np ≠ 1), hfr30_1])
                        (by simp [fr33, Frame.succ, Frame.setVal, fr32, fr31, hfr30_sz, hnofflt])
                      let fr34 := (fr33.setVal noff (.int off)).succ
                      have hat34 : AtStmt fr34 nb3 ⟨sid34, .define nrem (.binary (.sub .wrapping) lS rS)⟩ :=
                        ⟨hfl, by simp [fr34, fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                         by simp [fr34, Frame.succ, fr33, fr32, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                      have hst34 := step_define_sub_wrapping (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) (a := flen) (b := off) (ty := viNl.ty) hat34
                        (by rw [hlS]; simp [fr34, Frame.succ, Frame.setVal, fr33, fr32, fr31, hfr30_sz, hnllt,
                              (by (try dsimp only [ValueId] at *); omega : noff ≠ nl)])
                        (by rw [hrS]; simp [fr34, Frame.succ, Frame.setVal, fr33, fr32, fr31, hfr30_sz, hnofflt])
                        (by rw [hlS]; simp [fr34, fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hviNl])
                        hnlTy hle hflen (by simp [fr34, Frame.succ, Frame.setVal, fr33, fr32, fr31, hfr30_sz, hnremlt])
                      let fr35 := (fr34.setVal nrem (.int (flen - off : Nat))).succ
                      have hat35 : AtStmt fr35 nb3 ⟨sid35, .define nf (.aggregateMake mty3 #[mf30, mf31])⟩ :=
                        ⟨hfl, by simp [fr35, fr34, fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                         by simp [fr35, Frame.succ, fr34, fr33, fr32, fr31, fr30, Frame.goto, hstmts3], rfl⟩
                      have hagg35 : (#[mf30, mf31] : Array Fe.IR.Operand).mapM (fun o => fr35.value o.value) =
                          (pure #[.ptr (addrN + off), .int (flen - off : Nat)] : InterpM Fe.EVM.Env World (Array Value)) := by
                        simp [Frame.value, hmf30, hmf31, fr35, Frame.succ, Frame.setVal, fr34, fr33, fr32, fr31, hfr30_sz,
                          hnremlt, hnp2lt,
                          (by (try dsimp only [ValueId] at *); omega : nrem ≠ np2),
                          (by (try dsimp only [ValueId] at *); omega : noff ≠ np2),
                          (by (try dsimp only [ValueId] at *); omega : nl ≠ np2)]
                      have hst35 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) hat35 hagg35 (by simp [fr35, Frame.succ, Frame.setVal, fr34, fr33, fr32, fr31, hfr30_sz, hnfl3])
                      let fr36 := (fr35.setVal nf (.agg #[.ptr (addrN + off), .int (flen - off : Nat)])).succ
                      refine ⟨fr0, s, w, fr36, hent0,
                        .step hst00 (Steps.trans hst01 (.step hst02 (.step hbr0
                          (.step hst20 (.step hst21 (.step hgt2'
                            (Steps.trans hst30 (Steps.trans hst31 (Steps.trans hst32
                              (.step hst33 (.step hst34 (.step hst35 (.refl _ _ _))))))))))))), ?_⟩
                      refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, nb3, some nr3,
                        by simp [fr36, fr35, fr34, fr33, fr32, fr31, fr30, fr22, fr21, fr20, fr03, fr02, fr01, fr0, frame0, hnb3],
                        by simp [fr36, Frame.succ, fr35, fr34, fr33, fr32, fr31, fr30, Frame.goto, hstmts3],
                        htm3, by simp [RetVal, hnr3, fr36, Frame.succ, Frame.setVal, fr35, fr34, fr33, fr32, fr31, hfr30_sz, hnfl3]⟩

/-- `core::abi::AbiFrame::store_word`: slices `[off, off + 32)` and writes `val` to `(b, baseOff + off)`. -/
theorem abiFrameStoreWord_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {b baseOff flen off val cFrame : Nat} {rest : List Frame}
    (hok : abiFrameStoreWordOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfitFrame : off + 32 ≤ flen) (hflen : flen < 2 ^ 256)
    (hfitHeap : baseOff + off + 32 ≤ e.len) (hval : val < 2 ^ 256)
    (hc : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + baseOff), .int flen])))
    (hrun : ExecFunc S I gU [.agg [.ptr b baseOff, .int 256 flen], .int 256 off, .int 256 val] st o) :
    let G' : W := { G with written := (b, baseOff + off, baseOff + off + 32) :: G.written }
    let st' : Fe.Sonatina.H.State := st.write (Fe.Sonatina.H.Range.at b (baseOff + off)) (Fe.Sonatina.H.Val.int 256 val).cells
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + baseOff + off) 32 }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' b (baseOff + off + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cFrame []), .int off, .int val] #[] rest s w unitValue s w' := by
  unfold abiFrameStoreWordOk at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 v1 v2 b1 body hu hbN
  have hps : ([(v0, Fe.Sonatina.Ty.struct sn0), (v1, Fe.Sonatina.Ty.int 256), (v2, Fe.Sonatina.Ty.int 256)] : List (Nat × Fe.Sonatina.Ty)) =
      [(v0, .struct sn0), (v1, .int 256), (v2, .int 256)] := rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vSl snSl sliceU a0 a1 vPtr vSl' swU vPtr' a2 blk hbd1 ht1 h0
  ·
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨⟨⟨ha0, ha1⟩, hvSl'⟩, hvPtr'⟩, ha2⟩, _⟩, hnb⟩ := hrest
    subst a0; subst a1; subst vSl'; subst vPtr'; subst a2
    split at hnb; swap; · cases hnb
    rename_i sid0 v32 c32 sid1 v4 sp1 sliceN args4 effs4 sid2 v5 nf sid3 v6 pv pvPath sid4 v7 sp4 swN args7 effs7 hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv32lt, hv4lt⟩, hv5lt⟩, hv6lt⟩, hv7lt⟩, hv32n0⟩, hv32n1⟩, hv32n2⟩, hv4n2⟩, hv5n2⟩, hv6n2⟩, hc32⟩, hca4⟩, hnf⟩, hpv⟩, hpvP⟩, hca7⟩, hslOk⟩, hswOk⟩ := hnb
    obtain ⟨a40, a41, a42, rfl, rfl, ha40, ha41, ha42⟩ := callArgsIs_3 hca4
    obtain ⟨a70, a71, rfl, rfl, ha70, ha71⟩ := callArgsIs_2 hca7
    have hpvPEq := projFieldIs_eq hpvP
    have hms := StRel.mstoreWord hrel he hb (o := baseOff + off) (val := val) hfitHeap hval
    obtain ⟨_, _, haddrLt, _, _, _⟩ := hms
    have haddrLt' : e.addr + (baseOff + off) < 2 ^ 256 := haddrLt
    have hboff : baseOff + off < 2 ^ 256 := by omega
    have haddr : (e.addr + baseOff) + off < 2 ^ 256 := by omega
    -- U side
    obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
    rw [hps] at hnd hbind
    have hv01 : v0 ≠ v1 := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.1 (Or.inl h)
    have hv02 : v0 ≠ v2 := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.1 (Or.inr (Or.inl h))
    have hv12 : v1 ≠ v2 := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.2.1 (Or.inl h)
    have hvSl_ne2 : vSl ≠ v2 := by
      simp only [hbd1, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.2.2.1 (Or.inl h.symm)
    have hvPtr_ne2 : vPtr ≠ v2 := by
      simp only [hbd1, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.2.2.1 (Or.inr (Or.inl h.symm))
    have he0 := bindVals_empty_three hbind; subst he0
    let env0' : HEnv := ((({} : HEnv).insert v0 (.agg [.ptr b baseOff, .int 256 flen])).insert v1 (.int 256 off)).insert v2 (.int 256 val)
    obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbd1] at hbo
    have hargsSl : ([.var v0, .var v1, .imm 256 32] : List Fe.Sonatina.Operand).mapM (evalOp env0') =
        some [.agg [.ptr b baseOff, .int 256 flen], .int 256 off, .int 256 32] := by
      have hl0 : env0'[v0]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
        rw [insert_ne hv02.symm, insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
      have hl1 : env0'[v1]? = some (.int 256 off) := by
        rw [insert_ne hv12.symm, Std.TreeMap.getElem?_insert_self]
      simp [evalOp, hl0, hl1]
    rcases hbody_call_step hbo hargsSl with
      ⟨valsSl, stSl, env1, hcallSl, hbv1, hbo1⟩ | ⟨outSl, hcallSl, _⟩
    swap
    · have ⟨hret, _⟩ := abiFrameSlice_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := [])
        hslOk hfitFrame hflen hboff haddr hc hcallSl
      cases hret
    have hslRes := fun restSl =>
      abiFrameSlice_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := restSl)
        hslOk hfitFrame hflen hboff haddr hc hcallSl
    obtain ⟨hoSl, _⟩ := hslRes []
    cases hoSl
    have he1 := bindVals_one_insert hbv1; subst he1
    have hstExt : stepInst S.ctx I (env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32])) st
        (.extractConst (.var vSl) 0) = .ok [.ptr b (baseOff + off)] st := by
      simp [stepInst, evalOp]
    obtain ⟨env2, hbv2, hbo2⟩ := hbody_inst_ok hbo1 hstExt
    have he2 := bindVals_one_insert hbv2; subst he2
    have hl2_2 : ((env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32])).insert vPtr (.ptr b (baseOff + off)))[v2]? =
        some (.int 256 val) := by
      rw [insert_ne hvPtr_ne2, insert_ne hvSl_ne2, Std.TreeMap.getElem?_insert_self]
    have hargsSw : ([.var vPtr, .var v2] : List Fe.Sonatina.Operand).mapM
        (evalOp ((env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32])).insert vPtr (.ptr b (baseOff + off)))) =
        some [.ptr b (baseOff + off), .int 256 val] := by
      simp [evalOp, hl2_2]
    rcases hbody_call_step hbo2 hargsSw with
      ⟨valsSw, stSw, env3, hcallSw, hbv3, hbo3⟩ | ⟨outSw, hcallSw, _⟩
    swap
    · have ⟨hret, _⟩ := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := [])
        hswOk hrel he hb hfitHeap hval hcallSw
      cases hret
    have hswRes := fun restSw =>
      abiStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := restSw)
        hswOk hrel he hb hfitHeap hval hcallSw
    obtain ⟨hoSw, hGle, hrel', hwr', _⟩ := hswRes []
    cases hoSw
    have he3 := bindVals_nil_keep hbv3; subst he3
    have hboEq := hbody_nil_eq hbo3; subst hboEq
    dsimp only at hcont
    have hretU : o = .ret [] (st.write (Fe.Sonatina.H.Range.at b (baseOff + off)) (Fe.Sonatina.H.Val.int 256 val).cells) := by
      rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
      · rw [ht1] at ht'; simp [stepTerm] at ht'
      · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'
        rcases ht' with ⟨rfl, rfl⟩; exact ho
      · rw [ht1] at ht'; simp [stepTerm] at ht'
    have hwEq : e.addr + (baseOff + off) = e.addr + baseOff + off := by omega
    refine ⟨hretU, hGle, by simpa [hwEq] using hrel', fun j hj => hwr' (baseOff + off + j) (by omega) (by omega), ?_⟩
    -- N side
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
      exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      exact hsb.1.1.1.1.1.1
    have hvlt : 3 ≤ body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
    have hent0 := enterSimpleBody3 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cFrame [])) (v1 := .int off) (v2 := .int val)
      hbN hsb (fun i _ hc => by simp at hc; subst hc; exact ⟨.cell cFrame [], rfl⟩)
    let fr0 := (((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cFrame []))).setVal 1 (.int off)).setVal 2 (.int val)
    have hstmts : blk.statements =
        #[⟨sid0, .define v32 (.const c32)⟩,
          ⟨sid1, .define v4 (.call sp1 sliceN #[a40, a41, a42] #[])⟩,
          ⟨sid2, .define v5 (.forward nf)⟩,
          ⟨sid3, .define v6 (.projectValue pv pvPath)⟩,
          ⟨sid4, .define v7 (.call sp4 swN #[a70, a71] #[])⟩] := by
      have := congrArg Array.mk hss; simpa using this
    have hat0 : AtStmt fr0 blk ⟨sid0, .define v32 (.const c32)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
    have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc32) (by simp [fr0, Frame.setVal, frame0, hv32lt])
    let fr1 := (fr0.setVal v32 (.int 32)).succ
    have hat1 : AtStmt fr1 blk ⟨sid1, .define v4 (.call sp1 sliceN #[a40, a41, a42] #[])⟩ :=
      ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, h0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
    have hargs1 : (#[a40, a41, a42] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
        (pure #[.ref (.cell cFrame []), .int off, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, ha40, ha41, ha42, fr1, Frame.succ, Frame.setVal, fr0, frame0,
        show 0 < body.values.size by omega, show 1 < body.values.size by omega, hv32lt,
        (by (try dsimp only [ValueId] at *); omega : v32 ≠ 0),
        (by (try dsimp only [ValueId] at *); omega : v32 ≠ 1)]
    have hslBodySome : (nBodyOf P sliceN).isSome = true := by
      unfold abiFrameSliceOk bodyOf at hslOk
      cases h : nBodyOf P sliceN <;> simp [h] at hslOk ⊢
    have hst1 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat1 hargs1 hslBodySome
      (by simp [fr1, fr0, frame0, hv4lt]) rfl
      ((hslRes ({ fr1 with work := [], pending := some ⟨.define v4, #[]⟩ } :: rest)).2)
    let fr2 := (fr1.setVal v4 (.agg #[.ptr (e.addr + baseOff + off), .int 32])).succ
    have hat2 : AtStmt fr2 blk ⟨sid2, .define v5 (.forward nf)⟩ :=
      ⟨hfl, by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, h0],
       by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], rfl⟩
    have hst2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (val := .agg #[.ptr (e.addr + baseOff + off), .int 32]) hat2
      (by rw [hnf]; simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv4lt])
      (by simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv5lt])
    let fr3 := (fr2.setVal v5 (.agg #[.ptr (e.addr + baseOff + off), .int 32])).succ
    have hat3 : AtStmt fr3 blk ⟨sid3, .define v6 (.projectValue pv #[.field 0])⟩ := by
      rw [← hpvPEq]; exact ⟨hfl, by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hentb, h0],
        by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hstmts], rfl⟩
    have hst3 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (fields := #[.ptr (e.addr + baseOff + off), .int 32]) (fv := .ptr (e.addr + baseOff + off))
      hat3 (by rw [hpv]; simp [fr3, Frame.succ, Frame.setVal, fr2, fr1, fr0, frame0, hv5lt])
      rfl (by simp [fr3, Frame.succ, Frame.setVal, fr2, fr1, fr0, frame0, hv6lt])
    let fr4 := (fr3.setVal v6 (.ptr (e.addr + baseOff + off))).succ
    have hat4 : AtStmt fr4 blk ⟨sid4, .define v7 (.call sp4 swN #[a70, a71] #[])⟩ :=
      ⟨hfl, by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hentb, h0],
       by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
    have hargs4 : (#[a70, a71] : Array Fe.IR.Operand).mapM (fun o => fr4.value o.value) =
        (pure #[.ptr (e.addr + baseOff + off), .int val] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, ha70, ha71, fr4, Frame.succ, Frame.setVal, fr3, fr2, fr1, fr0, frame0,
        hv6lt, show 2 < body.values.size by omega,
        (by (try dsimp only [ValueId] at *); omega : v6 ≠ 2),
        (by (try dsimp only [ValueId] at *); omega : v5 ≠ 2),
        (by (try dsimp only [ValueId] at *); omega : v4 ≠ 2),
        (by (try dsimp only [ValueId] at *); omega : v32 ≠ 2)]
    have hswBodySome : (nBodyOf P swN).isSome = true := by
      unfold abiStoreWordOk bodyOf at hswOk
      cases h : nBodyOf P swN <;> simp [h] at hswOk ⊢
    have hswCall := (hswRes ({ fr4 with work := [], pending := some ⟨.define v7, #[]⟩ } :: rest)).2.2.2.2
    rw [hwEq] at hswCall
    have hst4 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat4 hargs4 hswBodySome
      (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hv7lt]) rfl hswCall
    let fr5 := (fr4.setVal v7 unitValue).succ
    refine ⟨fr0, s, w, fr5, hent0,
      .step hst0 (Steps.trans hst1 (.step hst2 (.step hst3 (Steps.trans hst4 (.refl _ _ _))))), ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
      by simp [fr5, Frame.succ, fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
      by simp [fr5, Frame.succ, fr4, fr3, fr2, fr1, fr0, frame0, hstmts], htm, rfl⟩

end Fe.Link2.Events
