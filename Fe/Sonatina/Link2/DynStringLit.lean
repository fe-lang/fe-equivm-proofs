import Fe.Sonatina.Link2.DynStringMem
import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.SendValue
import Fe.Sonatina.Link2.Inv

/-!
# Soundness for `DynString` literals and `DynString` drop in Link 2 (M5b)

Two statement-level extensions used by `__WETH9_init` (and any contract using `DynString`
literals or local `DynString` slots):

1. **`dynStringDropOk` / `dynStringDrop_sound`**: 0-instruction `.drop (.place ⟨.root k, #[], ty⟩)`
   for a promoted local slot holding a `DynString` whose `dropImpl` is `<DynString as Drop>::drop`
   (projects field 0, calls `core::ptr::dealloc<u8>` → `core::ptr::cast` + `Builtin.Free`, then
   field-wise drops fields with `dropGlue = false`). Pure no-op on `(s, w)`.
2. **`dynStringLitStmtOk` / `HeadDynLit` / `dynStringLit_start` / `HeadDynLit.step`**:
   multi-instruction `.define v (.const (.value (.bytes ty hex)))` for `info.dynString = true`,
   matching `evm_malloc encSize`, `ptr_to_int`, `agg.make`, `mstore len`, and big-endian 32-byte
   payload word stores (`add` + `mstore`) against `Fe.Sem.dynStringLiteral`.
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection HModule HFunc HBlock BOut stepInst evalOp bindVals align32 heapBudget)
open Fe.Link2
open Fe.Link2.Events (bodyOf simpleBody)
open Fe.Link2.SendValue (dropSingleOk steps_drop_root_call)

/-! ## Part 1: `DynString` Drop (`<core::abi::DynString as core::ops::Drop>::drop`) -/

/-- Check a 0-instruction `.drop t` elaborated to no part (`parts = #[]`). -/
def dropEmptyPartsOk (b : Body) (a : Abs) (id : Nat) (t : DropTarget) : Bool :=
  ((b.drops.bind fun ds => ds.drops.find? (·.statement == id)).any fun d => d.parts.isEmpty) &&
  match t with
  | .value v => (a.cls v).isSome && decide (v < b.values.size)
  | .place _ => true

/-- Check a 0-instruction `.drop`: either an empty-parts drop or a promoted local slot holding a `DynString`/`Bytes`. -/
def dynStringDropOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) : Option Abs :=
  match st.kind with
  | .drop t =>
    if dropEmptyPartsOk b a st.id t then some a
    else match t with
      | .place ⟨.root k, pth, ty⟩ =>
        if pth.isEmpty && dropSingleOk b st.id && ssaSlot b r k then
          match a.slots.slots.lookup k, b.roots[k]?, P.types[ty]? with
          | some (_, .dynString), some rt, some ti =>
            match rt.kind, ti.dropImpl with
            | .localSlot _, some gDrop =>
              if isDynBytesLike P ti && ti.dropGlue && dynStringDropImplNOk P gDrop ty then some a else none
            | _, _ => none
          | _, _, _ => none
        else none
      | _ => none
  | _ => none

private theorem array_eq_of_toList_singleton {α : Type} {xs : Array α} {x : α} (h : xs.toList = [x]) :
    xs = #[x] := by
  cases xs; simp at h; subst h; rfl

private theorem array_toList_map_val_singleton {args : Array Fe.IR.Operand} {v : ValueId}
    (h : args.toList.map (·.value) = [v]) :
    ∃ m, args = #[⟨v, m⟩] := by
  cases hl : args.toList with
  | nil => simp [hl] at h
  | cons a as =>
    cases as with
    | cons _ _ => simp [hl] at h
    | nil =>
      simp only [hl, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      cases a with
      | mk val m =>
        simp only at h; subst h
        exact ⟨m, array_eq_of_toList_singleton hl⟩

private theorem bodyOf_isSome_nBodyOf {P : Program} {g : FuncId} {b : Body} (h : bodyOf P g = some b) :
    (nBodyOf P g).isSome = true := by
  change nBodyOf P g = some b at h
  rw [h]; rfl

private theorem castPtrNOk_body {P : Program} {gCast : FuncId} (h : castPtrNOk P gCast = true) :
    (nBodyOf P gCast).isSome = true := by
  unfold castPtrNOk at h
  cases hb : bodyOf P gCast with
  | none => simp [hb] at h
  | some b => exact bodyOf_isSome_nBodyOf hb

private theorem deallocNOk_body {P : Program} {gN : FuncId} (h : deallocNOk P gN = true) :
    (nBodyOf P gN).isSome = true := by
  unfold deallocNOk at h
  cases hb : bodyOf P gN with
  | none => simp [hb] at h
  | some b => exact bodyOf_isSome_nBodyOf hb

theorem dynStringDropImplNOk_body {P : Program} {gDrop : FuncId} {dsTy : TypeId}
    (h : dynStringDropImplNOk P gDrop dsTy = true) :
    (nBodyOf P gDrop).isSome = true := by
  unfold dynStringDropImplNOk at h; unfold nBodyOf
  cases hfn : P.funcs[gDrop]? with
  | none => simp [hfn] at h
  | some fn =>
    cases hfk : fn.kind with
    | intrinsic _ _ _ _ => simp [hfn, hfk] at h
    | body _ _ _ _ _ => simp [hfk]

private theorem castPtrN_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN : FuncId} {x : Value} {s : InterpState} {w : World}
    (hok : castPtrNOk P gN = true) (rest : List Frame) :
    ReturnsTo P (specHost regionLen creations) I gN #[x] #[] rest s w x s w := by
  unfold castPtrNOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some b =>
    rw [hbN] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      rename_i sid1 v1 f0 sid2 v2 f1 nr hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨hv1lt, hv2lt⟩, hf0⟩, hf1⟩, hnr⟩ := hst
      obtain ⟨hnf, hent0, hvalLe⟩ := SendValue.simpleBody_props hsb
      have hent := Events.enterSimpleBody1 (host := specHost regionLen creations) (I := I) (capIdxs := [])
        hbN hsb (fun _ _ h => by simp at h) (v0 := x) (s := s) (w := w)
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 x
      have hfr0_b : fr0.body = b := rfl
      have hfr0_blk : fr0.block = 0 := hent0
      have hfr0_st : fr0.stmt = 0 := rfl
      have hfr0_w : fr0.work = [] := rfl
      have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, frame0, Frame.setVal]
      have h0lt : 0 < b.values.size := by omega
      have hfr0_e0 : fr0.env[0]? = some (some x) := by
        simp [fr0, frame0, Frame.setVal, h0lt]
      have hst0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.forward f0)⟩ := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hst1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.forward f1)⟩ := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hst2 : blk0.statements[2]? = none := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hblk_fr0 : fr0.body.blocks[fr0.block]? = some blk0 := by rw [hfr0_b, hfr0_blk]; exact h0
      have hstep0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
          ⟨(fr0.setVal v1 x).succ :: rest⟩ s w := by
        unfold StepTo
        rw [step_atStmt P (specHost regionLen creations) ⟨hnf, hblk_fr0, hst0, hfr0_w⟩]
        simp only [execStatement, statementWork, evalExpr, Frame.value, hf0, hfr0_e0,
          pure_bind, define_eq (hfr0_sz ▸ hv1lt),
          next_eq (fr := fr0.setVal v1 x) hnf hblk_fr0 hst0]
        rfl
      let fr1 := (fr0.setVal v1 x).succ
      have hfr1_e1 : fr1.env[v1]? = some (some x) := by
        simp only [fr1, Frame.succ, Frame.setVal, Array.getElem?_setIfInBounds, hfr0_sz, hv1lt, ↓reduceIte]
      have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, Frame.setVal, hfr0_sz]
      have hblk_fr1 : fr1.body.blocks[fr1.block]? = some blk0 := hblk_fr0
      have hst1' : blk0.statements[fr1.stmt]? = some ⟨sid2, .define v2 (.forward f1)⟩ := hst1
      have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
          ⟨(fr1.setVal v2 x).succ :: rest⟩ s w := by
        unfold StepTo
        rw [step_atStmt P (specHost regionLen creations) ⟨hnf, hblk_fr1, hst1', rfl⟩]
        simp only [execStatement, statementWork, evalExpr, Frame.value, hf1, hfr1_e1,
          pure_bind, define_eq (hfr1_sz ▸ hv2lt),
          next_eq (fr := fr1.setVal v2 x) hnf hblk_fr1 hst1']
        rfl
      let fr2 := (fr1.setVal v2 x).succ
      have hfr2_e2 : fr2.env[v2]? = some (some x) := by
        simp only [fr2, Frame.succ, Frame.setVal, Array.getElem?_setIfInBounds, hfr1_sz, hv2lt, ↓reduceIte]
      refine ⟨fr0, s, w, fr2, hent, .step hstep0 (.single hstep1), ?_⟩
      exact ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hnf _]; rfl, blk0, some nr, hblk_fr1, hst2, ht0, by
        simpa [RetVal, hnr] using hfr2_e2⟩

private theorem deallocN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {ptrVal : Value} {s : InterpState} {w : World}
    (hnOk : deallocNOk P gN = true)
    (hnr : ∀ r, ptrVal ≠ .ref r) :
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[ptrVal] #[] rest s w unitValue s w := by
  intro rest
  unfold deallocNOk at hnOk
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      rename_i sid1 v1 sp1 gCast args1 effs1 sid2 v2 sp2 gRaw args2 effs2 hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hv10⟩, hv20⟩, hv21⟩, ha1⟩, he1⟩, ha2⟩, he2⟩, hcastOk⟩, hrawOk⟩ := hst
      obtain ⟨m1, rfl⟩ := array_toList_map_val_singleton ha1
      obtain ⟨m2, rfl⟩ := array_toList_map_val_singleton ha2
      obtain ⟨hnf, hent0, hvalLe⟩ := SendValue.simpleBody_props hsb
      have hent := Events.enterSimpleBody1 (host := specHost regionLen creations) (I := I) (capIdxs := [])
        hbN hsb (fun _ _ h => by simp at h) (v0 := ptrVal) (s := s) (w := w)
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 ptrVal
      have hfr0_b : fr0.body = b := rfl
      have hfr0_blk : fr0.block = 0 := hent0
      have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, frame0, Frame.setVal]
      have h0lt : 0 < b.values.size := by omega
      have hfr0_e0 : fr0.env[0]? = some (some ptrVal) := by
        simp [fr0, frame0, Frame.setVal, h0lt]
      have hst0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gCast #[⟨0, m1⟩] effs1)⟩ := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hst1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.call sp2 gRaw #[⟨v1, m2⟩] effs2)⟩ := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hst2 : blk0.statements[2]? = none := by
        rw [← Array.getElem?_toList, hs0]; rfl
      have hblk_fr0 : fr0.body.blocks[fr0.block]? = some blk0 := by rw [hfr0_b, hfr0_blk]; exact h0
      have hargs1 : (#[⟨0, m1⟩] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
          (pure #[ptrVal] : InterpM Fe.EVM.Env World (Array Value)) := by
        have htl : (#[⟨0, m1⟩] : Array Fe.IR.Operand).toList = [⟨0, m1⟩] := rfl
        rw [Array.mapM_eq_mapM_toList, htl]
        simp only [List.mapM_cons, List.mapM_nil, Frame.value, hfr0_e0, pure_bind, map_pure]
      have hstep0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
        (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
        (hat := ⟨hnf, hblk_fr0, he1 ▸ hst0, rfl⟩)
        hargs1 (castPtrNOk_body hcastOk) (hfr0_sz ▸ hv1lt) rfl
        (castPtrN_sound hcastOk _)
      let fr1 := (fr0.setVal v1 ptrVal).succ
      have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, Frame.setVal, hfr0_sz]
      have hfr1_env1 : fr1.env[v1]? = some (some ptrVal) := by
        simp only [fr1, Frame.succ, Frame.setVal, Array.getElem?_setIfInBounds, hfr0_sz, hv1lt, ↓reduceIte]
      have hblk_fr1 : fr1.body.blocks[fr1.block]? = some blk0 := hblk_fr0
      have hst1' : blk0.statements[fr1.stmt]? = some ⟨sid2, .define v2 (.call sp2 gRaw #[⟨v1, m2⟩] #[])⟩ := by
        simpa [fr1, fr0, frame0, Frame.succ, Frame.setVal, he2] using hst1
      unfold deallocRawNOk at hrawOk
      cases hfnR : P.funcs[gRaw]? with
      | none => simp [hfnR] at hrawOk
      | some fnR =>
        rw [hfnR] at hrawOk; dsimp only at hrawOk
        cases hfkR : fnR.kind with
        | body _ _ _ _ _ => rw [hfkR] at hrawOk; cases hrawOk
        | intrinsic ikR paramsR resR tyArgsR =>
          rw [hfkR] at hrawOk
          cases ikR with
          | numeric _ => cases hrawOk
          | bitcast => cases hrawOk
          | contractMetadata _ => cases hrawOk
          | builtin bnR =>
            cases bnR with
            | Free =>
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hrawOk
              obtain ⟨hpRsz, ⟨pTy0, hpTy0⟩⟩ := hrawOk
              cases hp0R : paramsR[0]? with
              | none => rw [hp0R] at hpTy0; cases hpTy0
              | some pt0 =>
                rw [hp0R] at hpTy0
                have hpRL : paramsR.toList = [pt0] := by
                  cases hl : paramsR.toList with
                  | nil =>
                    have hsz0 : paramsR.size = 0 := by rw [← Array.length_toList, hl]; rfl
                    omega
                  | cons x xs =>
                    cases xs with
                    | cons _ _ =>
                      have hsz2 : paramsR.size ≥ 2 := by rw [← Array.length_toList, hl]; simp
                      omega
                    | nil =>
                      have hx : paramsR[0]? = some x := by rw [← Array.getElem?_toList, hl]; rfl
                      rw [hp0R] at hx; cases hx; rfl
                have hargs2 : (#[⟨v1, m2⟩] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
                    (pure #[ptrVal] : InterpM Fe.EVM.Env World (Array Value)) := by
                  have htl : (#[⟨v1, m2⟩] : Array Fe.IR.Operand).toList = [⟨v1, m2⟩] := rfl
                  rw [Array.mapM_eq_mapM_toList, htl]
                  simp only [List.mapM_cons, List.mapM_nil, Frame.value, hfr1_env1, pure_bind, map_pure]
                have hsc : ∃ pt0', (scalarArgs P (specHost regionLen creations) false paramsR #[ptrVal] :
                    InterpM Fe.EVM.Env World (Array TypeId × Array Value)) = pure (#[pt0'], #[ptrVal]) := by
                  have hzip : (paramsR.zip #[ptrVal]).toList = [(pt0, ptrVal)] := by
                    rw [Array.toList_zip, hpRL]; rfl
                  cases htkp : pTy0.kind with
                  | capability _ tgt =>
                    refine ⟨tgt, ?_⟩
                    unfold scalarArgs
                    rw [Array.mapM_eq_mapM_toList, hzip]
                    cases hptr : ptrVal with
                    | ref r => exact absurd hptr (hnr r)
                    | _ => simp [Fold.typeInfo_eq hpTy0, htkp]
                  | _ =>
                    refine ⟨pt0, ?_⟩
                    unfold scalarArgs
                    rw [Array.mapM_eq_mapM_toList, hzip]
                    simp [Fold.typeInfo_eq hpTy0, htkp]
                obtain ⟨pt0', hsc⟩ := hsc
                have hintF : ((intrinsic P (specHost regionLen creations) (.builtin .Free) paramsR resR tyArgsR #[ptrVal]).run s).run.exec I w =
                    some (.ok (.ok (unitValue, s), w)) := by
                  unfold intrinsic
                  rw [hsc]
                  simp [hpRsz, expectSome_some, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                have hstep1 := step_call_builtin_define (host := specHost regionLen creations) (I := I)
                  (fr := fr1) (blk := blk0) (rest := rest)
                  (hat := ⟨hnf, hblk_fr1, hst1', rfl⟩)
                  hargs2 hfnR hfkR (by decide) hsc hintF (hfr1_sz ▸ hv2lt)
                let fr2 := (fr1.setVal v2 unitValue).succ
                refine ⟨fr0, s, w, fr2, hent, Steps.trans hstep0 (.single hstep1), ?_⟩
                exact ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hnf _]; rfl, blk0, none, hblk_fr1, hst2, ht0, rfl⟩

            | _ => cases hrawOk
theorem dynStringDropImplN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gDrop : FuncId} {dsTy : TypeId} {ptrVal lenVal encVal : Value}
    {s : InterpState} {w : World}
    (hnOk : dynStringDropImplNOk P gDrop dsTy = true)
    (hnr : ∀ r, ptrVal ≠ .ref r) :
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gDrop
      #[.agg #[ptrVal, lenVal, encVal]] #[] rest s w unitValue s w := by
  intro rest
  let dsVal : Value := .agg #[ptrVal, lenVal, encVal]
  unfold dynStringDropImplNOk at hnOk
  cases hfn : P.funcs[gDrop]? with
  | none => simp [hfn] at hnOk
  | some fn =>
    rw [hfn] at hnOk; dsimp only at hnOk
    cases hfk : fn.kind with
    | intrinsic _ _ _ _ => rw [hfk] at hnOk; cases hnOk
    | body owner proj dropImpl resTy b =>
      rw [hfk] at hnOk
      cases dropImpl with
      | false => cases hnOk
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq] at hnOk
        obtain ⟨⟨⟨⟨⟨⟨⟨hent0, hpc⟩, hrtE⟩, hinSz⟩, hv0lt⟩, hdrops⟩, hin0⟩, hblk0⟩ := hnOk
        cases hd : b.drops with
        | none => rw [hd] at hdrops; cases hdrops
        | some d =>
          rw [hd] at hdrops; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdrops
          obtain ⟨hdFl, hdUp⟩ := hdrops
          have hnf : NoFlags b := by unfold NoFlags; simp [hd, hdUp]
          cases hi0 : b.inputs[0]? with
          | none => rw [hi0] at hin0; cases hin0
          | some inp =>
            rw [hi0] at hin0
            cases hv0i : b.values[0]? with
            | none => rw [hv0i] at hin0; cases hin0
            | some vi0 =>
              rw [hv0i] at hin0; dsimp only at hin0
              simp only [Bool.and_eq_true, beq_iff_eq] at hin0
              obtain ⟨⟨⟨⟨hinP, hinT⟩, hvi0Ty⟩, hvi0Def⟩, htiCheck⟩ := hin0
              cases hti : P.types[dsTy]? with
              | none => rw [hti] at htiCheck; cases htiCheck
              | some ti =>
                rw [hti] at htiCheck; dsimp only at htiCheck
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at htiCheck
                obtain ⟨⟨_, hncap⟩, hftsCheck⟩ := htiCheck
                cases hfts : Fe.Sem.fieldTys ti with
                | none => rw [hfts] at hftsCheck; cases hftsCheck
                | some fts =>
                  rw [hfts] at hftsCheck
                  simp only [Bool.and_eq_true, beq_iff_eq] at hftsCheck
                  obtain ⟨hftsSz, hftsM⟩ := hftsCheck
                  cases h0 : b.blocks[0]? with
                  | none => rw [h0] at hblk0; cases hblk0
                  | some blk0 =>
                    rw [h0] at hblk0; dsimp only at hblk0
                    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
                    obtain ⟨_, hst⟩ := hblk0
                    split at hst; swap; · cases hst
                    rename_i sid1 v1 op0 pth0 sid2 v2 sp2 gDealloc args1 effs1 sidD vd hs0 ht0
                    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hst
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hv10⟩, hv20⟩, hv21⟩, hop0⟩, hpth0⟩, ha1⟩, he1⟩, hvd⟩, hdeallocOk⟩, hdrOk⟩ := hst
                    subst hvd
                    obtain ⟨m1, rfl⟩ := array_toList_map_val_singleton ha1
                    have hpth0Eq : pth0 = #[.field 0] := by
                      cases hl : pth0.toList with
                      | nil => simp [hl] at hpth0
                      | cons x xs =>
                        cases xs with
                        | cons _ _ => simp [hl] at hpth0
                        | nil =>
                          cases x with
                          | field k =>
                            have hk0 : k = 0 := by
                              cases k with
                              | zero => rfl
                              | succ _ => rw [hl] at hpth0; cases hpth0
                            subst hk0; exact array_eq_of_toList_singleton hl
                          | _ => rw [hl] at hpth0; cases hpth0
                    subst hpth0Eq
                    have hinL : b.inputs.toList = [inp] := by
                      cases hl : b.inputs.toList with
                      | nil =>
                        have hsz0 : b.inputs.size = 0 := by rw [← Array.length_toList, hl]; rfl
                        omega
                      | cons x xs =>
                        cases xs with
                        | cons _ _ =>
                          have hsz2 : b.inputs.size ≥ 2 := by rw [← Array.length_toList, hl]; simp
                          omega
                        | nil =>
                          have hx : b.inputs[0]? = some x := by rw [← Array.getElem?_toList, hl]; rfl
                          rw [hi0] at hx; cases hx; rfl
                    have hmat0 : ((materialize P vi0.ty dsVal : InterpM Fe.EVM.Env World Value).run s).run.exec I w =
                        some (.ok (.ok (dsVal, s), w)) := by
                      rw [hvi0Ty]
                      unfold capTy at hncap
                      rw [hti] at hncap
                      cases htk : ti.kind with
                      | capability _ _ => simp [htk] at hncap
                      | _ =>
                        simp only [materialize, Fold.typeInfo_eq hti, htk, pure_bind, StateT.run_pure,
                          ExceptT.run_pure, Fe.M.exec_pure]
                    let fr0 : Frame :=
                      { func := gDrop, body := b, block := 0, stmt := 0,
                        env := (Array.replicate b.values.size none).setIfInBounds 0 (some dsVal),
                        roots := #[], flags := #[], borrows := #[], sessions := #[], work := [], pending := none }
                    have hent : EnterOk P (specHost regionLen creations) I gDrop #[dsVal] #[] s w fr0 s w := by
                      unfold EnterOk
                      cases hi_in : inp.input with
                      | param idx sc sp =>
                        rw [hi_in] at hinP
                        have hidx : idx = 0 := by cases idx with | zero => rfl | succ _ => simp at hinP
                        subst hidx
                        let frInit : Frame :=
                          { func := gDrop, body := b, block := 0, stmt := 0,
                            env := Array.replicate b.values.size none, roots := #[], flags := #[],
                            borrows := #[], sessions := #[], work := [], pending := none }
                        have hdef0 : (frInit.define 0 dsVal : InterpM Fe.EVM.Env World Frame) = pure fr0 := by
                          have hzip0 : (#[] : Array (Option Ref)).zip b.roots = #[] := by
                            apply Array.ext <;> simp [hrtE]
                          have hmap0 : ∀ (f : (Option Ref × Fe.IR.RootInfo) → Option Ref), (#[] : Array _).map f = #[] :=
                            fun _ => by simp
                          simp [frInit, Frame.define, Array.setIfInBounds, show 0 < b.values.size by omega, hzip0, hmap0, fr0]
                        have hargs0 : (#[dsVal] : Array Value)[0]? = some dsVal := rfl
                        have hfl0 : (b.drops.map (·.flags)).getD #[] = #[] := by simp [hd, hdFl]
                        have hfrInit :
                            ({ func := gDrop, body := b, block := b.entry, stmt := 0,
                               env := Array.replicate b.values.size none,
                               roots := #[],
                               flags := (b.drops.map (·.flags)).getD #[],
                               borrows := #[], sessions := #[], work := [], pending := none } : Frame) = frInit := by
                          simp [frInit, hent0, hfl0]
                        have hflEq : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
                          applyFlags_eq (fr := frInit) hnf _
                        have hinA : b.inputs = #[inp] := array_eq_of_toList_singleton hinL
                        have hinTEq : inp.target = .value 0 := by
                          cases ht : inp.target with
                          | value k =>
                            cases k with
                            | zero => rfl
                            | succ _ => rw [ht] at hinT; cases hinT
                          | root _ => rw [ht] at hinT; cases hinT
                        have hsz1 : (1 != (#[dsVal] : Array Value).size) = false := rfl
                        have hval0 : frInit.body.values[0]? = some vi0 := hv0i
                        simp only [enter, hfn, hfk, hpc, hsz1, Bool.false_eq_true, ↓reduceIte,
                          hrtE, Array.mapM_empty, pure_bind, hfrInit, hflEq,
                          hinA, ← Array.foldlM_toList, List.toList_toArray, List.foldlM_cons, List.foldlM_nil,
                          hi_in, hargs0, expectSome_some, hinTEq, Frame.valueTy, hval0, map_pure]
                        dsimp only [dsVal] at hmat0 hdef0 ⊢
                        simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hmat0, hdef0,
                          StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                      | effect _ => simp [hi_in] at hinP
                    have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0]
                    have hfr0_env0 : fr0.env[0]? = some (some dsVal) := by
                      simp only [fr0, Array.getElem?_setIfInBounds, Array.size_replicate, show 0 < b.values.size by omega,
                        ↓reduceIte]
                    have hst0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.projectValue op0 #[.field 0])⟩ := by
                      rw [← Array.getElem?_toList, hs0]; rfl
                    have hst1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.call sp2 gDealloc #[⟨v1, m1⟩] effs1)⟩ := by
                      rw [← Array.getElem?_toList, hs0]; rfl
                    have hst2 : blk0.statements[2]? = some ⟨sidD, .drop (.value 0)⟩ := by
                      rw [← Array.getElem?_toList, hs0]; rfl
                    have hst3 : blk0.statements[3]? = none := by
                      rw [← Array.getElem?_toList, hs0]; rfl
                    -- Step 0: projectValue op0 #[.field 0]
                    have hstep0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
                        ⟨(fr0.setVal v1 ptrVal).succ :: rest⟩ s w :=
                      step_define_projField (P := P) (host := specHost regionLen creations) (I := I)
                        ⟨hnf, h0, hst0, rfl⟩ (by rw [hop0]; exact hfr0_env0) rfl (hfr0_sz ▸ hv1lt)
                    let fr1 := (fr0.setVal v1 ptrVal).succ
                    have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, Frame.setVal, hfr0_sz]
                    have hfr1_env1 : fr1.env[v1]? = some (some ptrVal) := by
                      simp only [fr1, Frame.succ, Frame.setVal, Array.getElem?_setIfInBounds, hfr0_sz, hv1lt, ↓reduceIte]
                    have hfr1_env0 : fr1.env[0]? = some (some dsVal) := by
                      have hne : (0 : Nat) ≠ v1 := Ne.symm hv10
                      simp only [fr1, Frame.succ, Frame.setVal, Events.setIfInBounds_getElem?_ne hne, hfr0_env0]
                    -- Step 1: call gDealloc
                    have hargs1 : (#[⟨v1, m1⟩] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
                        (pure #[ptrVal] : InterpM Fe.EVM.Env World (Array Value)) := by
                      have htl : (#[⟨v1, m1⟩] : Array Fe.IR.Operand).toList = [⟨v1, m1⟩] := rfl
                      rw [Array.mapM_eq_mapM_toList, htl]
                      simp only [List.mapM_cons, List.mapM_nil, Frame.value, hfr1_env1, pure_bind, map_pure]
                    have hstep1 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                      (fr := fr1) (blk := blk0) (rest := rest) (s := s) (w := w)
                      (hat := ⟨hnf, h0, he1 ▸ hst1, rfl⟩)
                      hargs1 (deallocNOk_body hdeallocOk) (hfr1_sz ▸ hv2lt) rfl
                      (deallocN_sound hdeallocOk hnr _)
                    let fr2 := (fr1.setVal v2 unitValue).succ
                    have hfr2_env0 : fr2.env[0]? = some (some dsVal) := by
                      have hne : (0 : Nat) ≠ v2 := Ne.symm hv20
                      simp only [fr2, Frame.succ, Frame.setVal, Events.setIfInBounds_getElem?_ne hne, hfr1_env0]
                    -- Step 2: field-wise drop (.value 0)
                    unfold dropSingleOkDS at hdrOk
                    rw [hd] at hdrOk; dsimp only at hdrOk
                    cases hdr : d.drops.find? (·.statement == sidD) with
                    | none => rw [hdr] at hdrOk; cases hdrOk
                    | some dr =>
                      rw [hdr] at hdrOk; dsimp only at hdrOk
                      cases hpts : dr.parts.toList with
                      | nil => rw [hpts] at hdrOk; cases hdrOk
                      | cons pt restP =>
                        cases restP with
                        | cons _ _ => rw [hpts] at hdrOk; cases hdrOk
                        | nil =>
                          simp only [hpts, Bool.and_eq_true, Array.isEmpty_iff] at hdrOk
                          obtain ⟨hptFl, hptPth⟩ := hdrOk
                          have hfr2_p : fr2.pending = none := rfl
                          have hfr2_f : fr2.func = gDrop := rfl
                          have hfr2_b : fr2.body = b := rfl
                          have hfr2_blk : fr2.block = 0 := rfl
                          have hfr2_blk0 : fr2.body.blocks[fr2.block]? = some blk0 := h0
                          have hsd1 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w
                              ⟨{ fr2 with work := [.dropParts (.value dsVal) dsTy [pt] true, .finish] } :: rest⟩ s w := by
                            unfold StepTo
                            rw [step_atStmt P (specHost regionLen creations) (AtStmt.mk (fr := fr2) hnf h0 hst2 rfl)]
                            have hdef' : (some vi0.definition == some (ValueDef.entryParam 0)) = true := by
                              simpa using hvi0Def
                            have hfr2_hd : fr2.body.drops = some d := hd
                            have hfr2_v0 : fr2.body.values[0]? = some vi0 := hv0i
                            have hfr2_fn : P.funcs[fr2.func]? = some fn := hfn
                            simp [execStatement, statementWork, hfr2_hd, hdr, hfr2_v0, hvi0Ty, hfr2_env0, hpts,
                              Frame.valueTy, Frame.value, hdef', hfr2_fn]
                            cases fn; simp only at hfk; subst hfk; rfl
                          have hflAll : (pt.flags.allM (fun flag => expectSome s!"no drop flag {flag}" fr2.flags[flag]?) :
                              InterpM Fe.EVM.Env World Bool) = pure true := by rw [hptFl]; simp
                          have hsd2 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr2 with work := [.dropParts (.value dsVal) dsTy [pt] true, .finish] } :: rest⟩ s w
                              ⟨{ fr2 with work := [.dropPart ⟨.value dsVal, [], dsTy, [], true⟩, .dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w := by
                            unfold StepTo
                            simp only [Sem.step, hfr2_p, hfr2_blk0, expectSome_some, pure_bind, stepWork,
                              hflAll, hptPth, partTy, Array.toList_empty, List.map_nil, List.length_nil, List.range_zero,
                              List.zip_nil_left, List.filterMapM_nil,
                              StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                            rfl
                          have hsd3 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr2 with work := [.dropPart ⟨.value dsVal, [], dsTy, [], true⟩, .dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w
                              ⟨{ fr2 with work := [.destroy (.value dsVal) [] dsTy true, .dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w := by
                            unfold StepTo
                            simp only [Sem.step, hfr2_p, hfr2_blk0, expectSome_some, pure_bind, stepWork,
                              StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
                              StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                            rfl
                          have hsd4 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr2 with work := [.destroy (.value dsVal) [] dsTy true, .dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w
                              ⟨{ fr2 with work := ((List.range fts.size).zip fts.toList).map (fun p =>
                                  Item.destroy (.value dsVal) ([.field p.1]) p.2 false) ++ [.dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w := by
                            unfold StepTo
                            cases hdi : ti.dropImpl <;> cases htk : ti.kind with
                            | struct _ | tuple _ | closure _ =>
                              simp [Sem.step, hfr2_p, hfr2_blk0, stepWork, Fold.typeInfo_eq hti, hfts, htk]
                            | _ => simp [Fe.Sem.fieldTys, htk] at hfts
                          have hng : ∀ p ∈ (List.range fts.size).zip fts.toList,
                              ∃ fti, P.types[p.2]? = some fti ∧ fti.dropGlue = false := by
                            intro p hp
                            have hmem : p.2 ∈ fts.toList := (List.of_mem_zip hp).2
                            have hall := Array.all_eq_true.mp hftsM
                            rw [List.mem_iff_getElem] at hmem
                            obtain ⟨i, hi, hp2⟩ := hmem
                            have hi' : i < fts.size := by simpa using hi
                            have hfi := hall i hi'
                            cases hfti : P.types[fts[i]]? with
                            | none => simp [hfti] at hfi
                            | some fti =>
                              rw [hfti] at hfi; simp only [Bool.not_eq_true'] at hfi
                              exact ⟨fti, by rw [← hp2]; simpa using hfti, hfi⟩
                          have hdestF : ∀ (xs : List (Nat × TypeId)) (items : List Item),
                              (∀ p ∈ xs, ∃ fti, P.types[p.2]? = some fti ∧ fti.dropGlue = false) →
                              Steps P (specHost regionLen creations) I
                                ⟨{ fr2 with work := xs.map (fun p => Item.destroy (.value dsVal) [.field p.1] p.2 false) ++ items } :: rest⟩ s w
                                ⟨{ fr2 with work := items } :: rest⟩ s w := by
                            intro xs items
                            induction xs with
                            | nil => intro _; exact .refl _ _ _
                            | cons x tl ih =>
                              intro hx
                              obtain ⟨fti, hfti, hgl⟩ := hx x List.mem_cons_self
                              have hst : StepTo P (specHost regionLen creations) I
                                  ⟨{ fr2 with work := Item.destroy (.value dsVal) [.field x.1] x.2 false ::
                                      (tl.map (fun p => Item.destroy (.value dsVal) [.field p.1] p.2 false) ++ items) } :: rest⟩ s w
                                  ⟨{ fr2 with work := tl.map (fun p => Item.destroy (.value dsVal) [.field p.1] p.2 false) ++ items } :: rest⟩ s w := by
                                unfold StepTo
                                simp only [Sem.step, hfr2_p, hfr2_blk0, expectSome_some, pure_bind, stepWork,
                                  Fold.typeInfo_eq hfti, hgl, Bool.not_false, Bool.and_self, ↓reduceIte,
                                  StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
                                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                                rfl
                              exact .step hst (ih fun p hp => hx p (List.mem_cons_of_mem _ hp))
                          have hsd5 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr2 with work := [.dropParts (.value dsVal) dsTy [] true, .finish] } :: rest⟩ s w
                              ⟨{ fr2 with work := [.finish] } :: rest⟩ s w := by
                            unfold StepTo
                            simp only [Sem.step, hfr2_p, hfr2_blk0, expectSome_some, pure_bind, stepWork,
                              StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
                              StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                            rfl
                          have hsd6 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr2 with work := [.finish] } :: rest⟩ s w
                              ⟨fr2.succ :: rest⟩ s w :=
                            stepTo_finish P (specHost regionLen creations) I
                              (fr := { fr2 with work := [.finish] }) hnf h0 hst2 rfl
                          have hstep2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr2.succ :: rest⟩ s w :=
                            .step hsd1 (.step hsd2 (.step hsd3 (.step hsd4
                              (Steps.trans (hdestF _ _ hng) (.step hsd5 (.single hsd6))))))
                          refine ⟨fr0, s, w, fr2.succ, hent,
                            Steps.trans (.single hstep0) (Steps.trans hstep1 hstep2), ?_⟩
                          exact ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hnf _]; rfl, blk0, none, h0, hst3, ht0, rfl⟩

private def dropOwnB (P : Program) (fr : Frame) (t : DropTarget) : Bool :=
  (match t with
    | .value v => fr.body.values[v]?.map (·.definition) == some (.entryParam 0)
    | .place place => place.path.isEmpty && match place.base with
      | .root root => fr.body.roots[root]?.map (·.kind) == some (.paramPlace 0)
      | _ => false) &&
  match P.funcs[fr.func]? with
  | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl
  | _ => false

private theorem steps_dropEmptyParts {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {id' : Nat} {t : DropTarget} {ds : Drops} {d : StatementDrops}
    (h : AtStmt fr blk ⟨id', .drop t⟩) (hds : fr.body.drops = some ds)
    (hd : ds.drops.find? (·.statement == id') = some d) (hp : d.parts = #[])
    (ht : ∀ v, t = .value v → (∃ x, fr.env[v]? = some (some x)) ∧ ∃ i, fr.body.values[v]? = some i) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  have go : ∀ src ty fw, StepTo P host I ⟨fr :: rest⟩ s w
        ⟨{ fr with work := [.dropParts src ty [] fw, .finish] } :: rest⟩ s w →
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := fun src ty fw h1 =>
    .step (m₁ := ⟨{ fr with work := [.dropParts src ty [] fw, .finish] } :: rest⟩) (s₁ := s) (w₁ := w) h1
      (.step (m₁ := ⟨{ fr with work := [.finish] } :: rest⟩) (s₁ := s) (w₁ := w) (by
        unfold StepTo
        simp only [Sem.step, h.block, expectSome_some, pure_bind, stepWork]
        rfl)
        (.single (stepTo_finish P host I (fr := { fr with work := _ }) h.flags h.block h.stmt rfl)))
  cases t with
  | value v =>
    obtain ⟨⟨x, hx⟩, i, hi⟩ := ht v rfl
    refine go (.value x) i.ty (dropOwnB P fr (.value v)) ?_
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hds, hd, hp, expectSome_some, map_pure, pure_bind, Frame.value, hx,
      Frame.valueTy, hi, dropOwnB]
    rfl
  | place p =>
    refine go (.place p) p.ty (dropOwnB P fr (.place p)) ?_
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hds, hd, hp, expectSome_some, map_pure, pure_bind,
      dropOwnB]
    rfl

/-- Soundness for 0-instruction `.drop` (empty-parts drop or promoted local `DynString`/`Bytes` slot). -/
theorem dynStringDrop_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : dynStringDropOk P b r a st = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨sid, sk⟩ := st
  unfold dynStringDropOk at hok
  cases sk with
  | drop target =>
    dsimp only at hok
    by_cases hempty : dropEmptyPartsOk b a sid target = true
    · simp only [hempty, ↓reduceIte] at hok
      cases hok
      unfold dropEmptyPartsOk at hempty
      simp only [Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff, Array.isEmpty_iff] at hempty
      obtain ⟨⟨d, ⟨ds, hds, hd⟩, hp⟩, htOk⟩ := hempty
      have hst : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w :=
        steps_dropEmptyParts hat (hinv.body ▸ hds) hd hp (fun v htv => by
          subst htv
          simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at htOk
          obtain ⟨⟨c, hc⟩, hvlt⟩ := htOk
          obtain ⟨x, hx, -⟩ := hinv.vals v c hc
          exact ⟨⟨x, hx⟩, by rw [hinv.body]; exact ⟨b.values[v], Array.getElem?_eq_getElem hvlt⟩⟩)
      exact ⟨G, s, w, fr.succ, W.le_refl G, CellsKeep.refl base s G, hst, rfl, rfl, Inv.succ hinv, hrel⟩
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hok
    cases target with
    | place pl =>
      obtain ⟨pbase, pth, ty⟩ := pl
      cases pbase with
      | root k =>
        dsimp only at hok
        split at hok; swap; · cases hok
        rename_i hcond
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hcond
        obtain ⟨⟨hpth, hdrOk⟩, hssa⟩ := hcond
        subst hpth
        cases hlu : a.slots.slots.lookup k with
        | none => rw [hlu] at hok; cases hok
        | some oc =>
          obtain ⟨o, cls⟩ := oc
          rw [hlu] at hok
          cases cls <;> try (simp at hok; done)
          cases hrt : b.roots[k]? with
          | none => rw [hrt] at hok; cases hok
          | some rt =>
            rw [hrt] at hok
            cases hti : P.types[ty]? with
            | none => rw [hti] at hok; cases hok
            | some ti =>
              rw [hti] at hok; dsimp only at hok
              cases hrtk : rt.kind <;> try (simp [hrtk] at hok; done)
              rename_i rname
              cases himpl : ti.dropImpl with
              | none => rw [hrtk, himpl] at hok; cases hok
              | some gDrop =>
                rw [hrtk, himpl] at hok; dsimp only at hok
                split at hok; swap; · cases hok
                rename_i hdsOk
                cases hok
                simp only [Bool.and_eq_true] at hdsOk
                obtain ⟨⟨_, hglue⟩, hdropImplOk⟩ := hdsOk
                obtain ⟨cid, hfrRoot, -, -, -, hslot⟩ := hinv.roots.slots k hssa
                obtain ⟨-, y, hcell, hvr⟩ := hslot o .dynString hlu
                have hyDs : ∃ p len enc, y = .agg #[.ptr p, .int len, .int enc] := by
                  cases y with
                  | agg xs =>
                    cases hev : evalOp env o with
                    | none => rw [hev] at hvr; simp [ValRel] at hvr
                    | some hv =>
                      cases hv with
                      | agg hs' =>
                        rw [hev] at hvr
                        obtain ⟨p, len, enc, _, _, _, _, _, hxs, _⟩ := hvr
                        exact ⟨p, len, enc, congrArg Value.agg hxs⟩
                      | _ => rw [hev] at hvr; simp [ValRel] at hvr
                  | ref r =>
                    cases hev : evalOp env o with
                    | none => rw [hev] at hvr; cases r <;> simp [ValRel] at hvr
                    | some hv => rw [hev] at hvr; cases r <;> cases hv <;> simp [ValRel] at hvr
                  | _ =>
                    cases hev : evalOp env o with
                    | none => rw [hev] at hvr; simp [ValRel] at hvr
                    | some hv => rw [hev] at hvr; cases hv <;> simp [ValRel] at hvr
                obtain ⟨p, len, enc, rfl⟩ := hyDs
                have hsteps := steps_drop_root_call (regionLen := regionLen) (creations := creations) (I := I)
                  (w := w) (rest := rest)
                  (hat := hat) (hd := hinv.body ▸ hdrOk)
                  (hrt := hinv.body ▸ hrt) (hrtKind := hrtk)
                  (hrc := hfrRoot) (hti := hti) (hglue := hglue) (himpl := himpl)
                  (hcell := hcell) (hpend := hinv.pending)
                  (hbodyD := dynStringDropImplNOk_body hdropImplOk)
                  (hdrop := dynStringDropImplN_sound (w := w) hdropImplOk (fun r hr => by cases hr))
                exact ⟨G, s, w, fr.succ, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, hinv.succ, hrel⟩
      | _ => simp at hok
    | _ => simp at hok
  | _ => simp at hok

/-! ## Part 2: `DynString` Literal Allocation (`const (.value (.bytes ty hex))`) -/

/-- Check that a U type is a 3-word struct `{i256, i256, i256}` in `structs`. -/
def isTripleI256StructS (structs : List (String × List Fe.Sonatina.Ty)) : Fe.Sonatina.Ty → Bool
  | .struct name => structs.lookup name == some [.int 256, .int 256, .int 256]
  | _ => false

/-- Match the exact remaining payload word stores `[add vPtr off; mstore vOff word]*` for a `DynString`
    literal, requiring every defined `vOff` to be fresh wrt `dU`, `vPtr`, and `vAgg`. -/
def matchLitWordStoresS (vPtr vAgg : Nat) (dU : List Nat) (off : Nat) :
    List Nat → List HStmt → Bool
  | [], [] => true
  | w :: ws,
    ⟨[(vOff, .int 256)], .base (.bin .add (.var vPtr') (.imm 256 off'))⟩ ::
    ⟨[], .base (.mstore (.var vOff') (.imm 256 w') (.int 256))⟩ :: rest =>
    vPtr' == vPtr && off' == off && vOff' == vOff && w' == w &&
    !dU.contains vOff && vOff != vPtr && vOff != vAgg &&
    matchLitWordStoresS vPtr vAgg dU (off + 32) ws rest
  | _, _ => false

/-- Check a multi-instruction `DynString` literal statement `.define v (.const (.value (.bytes ty hex)))`. -/
def dynStringLitStmtOk (B : Budgets) (budget : Nat) (structs : List (String × List Fe.Sonatina.Ty))
    (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  if B.isEmpty then none
  else
    match st.kind with
    | .define v (.const (.value (.bytes ty hex))) =>
      match P.types[ty]?, hexBytes? hex with
      | some ti, some bs =>
        match ti.dynString, ti.kind with
        | true, .struct _ =>
          let len := bs.length
          let encSize := 32 + roundUpWords len
          let words := bytesToBeWords bs
          match seg with
          | ⟨[(vRaw, .ptr (.int 8))], .base (.malloc (.imm 256 sz0))⟩ ::
            ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var vRaw') (.int 256))⟩ ::
            ⟨[(vAgg, aggTy)], .aggMake aggTy' [.op (.var vPtr1), .op (.imm 256 len1), .op (.imm 256 sz1)]⟩ ::
            ⟨[], .base (.mstore (.var vPtr2) (.imm 256 len2) (.int 256))⟩ :: rest =>
            if v < b.values.size && encSize < 2 ^ 256 &&
               a.spent + align32 encSize ≤ budget &&
               sz0 == encSize && vRaw' == vRaw && isTripleI256StructS structs aggTy && aggTy' == aggTy &&
               vPtr1 == vPtr && vPtr2 == vPtr && len1 == len && len2 == len && sz1 == encSize &&
               r.val v == some (.var vAgg) &&
               !a.dU.contains vRaw && !a.dU.contains vPtr && !a.dU.contains vAgg &&
               vPtr != vRaw && vAgg != vPtr &&
               matchLitWordStoresS vPtr vAgg a.dU 32 words rest then
              some { a with dN := (v, .dynString) :: a.dN, dU := vAgg :: a.dU, spent := a.spent + align32 encSize }
            else none
          | _ => none
        | _, _ => none
      | _, _ => none
    | _ => none

/-- Total aligned heap budget needed for all `DynString` literal statements in `r`. -/
def dynStringLitBudget (P : Program) (r : FnRec) : Nat :=
  match r.func?.bind (bodyOf P) with
  | some body =>
    body.blocks.foldl (fun acc blk =>
      blk.statements.foldl (fun acc' st =>
        match st.kind with
        | .define _ (.const (.value (.bytes ty hex))) =>
          match P.types[ty]?, hexBytes? hex with
          | some ti, some bs =>
            if ti.dynString then acc' + align32 (32 + roundUpWords bs.length) else acc'
          | _, _ => acc'
        | _ => acc') acc) 0
  | none => 0

/-! ### Pure byte / `hexBytes` / `packWordLeft` / `bytesToBeWords` memory equality lemmas -/

private theorem roundUpWords_eq_div (n : Nat) : roundUpWords n = ((n + 31) / 32) * 32 := by
  unfold roundUpWords
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, ↓reduceIte]; omega

private theorem hexPairs_spec : ∀ (ds bs : List Nat),
    hexPairs ds = some bs → (∀ d ∈ ds, d < 16) →
    ds.length % 2 = 0 ∧ Fe.Sem.hexBytes.pairs ds = bs ∧ (∀ b ∈ bs, b < 256) := by
  intro ds
  induction ds using hexPairs.induct with
  | case1 =>
    intro bs h _; simp [hexPairs] at h; subst h; exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | case2 hi lo rest ih =>
    intro bs h hd
    simp only [hexPairs, Option.map_eq_some_iff] at h
    obtain ⟨tl, htl, rfl⟩ := h
    obtain ⟨heven, hp, hlt⟩ := ih tl htl fun d hd' => hd d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
    have hhi := hd hi List.mem_cons_self
    have hlo := hd lo (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨by simp; omega, by simp [Fe.Sem.hexBytes.pairs, hp], fun b hb => ?_⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · omega
    · exact hlt b hmem
  | case3 _ =>
    intro bs h _; simp [hexPairs] at h

private theorem hexBytes?_spec {hex : String} {bs : List Nat}
    (h : hexBytes? hex = some bs) :
    (∀ b ∈ bs, b < 256) ∧
    (Fe.Sem.hexBytes hex : InterpM Fe.EVM.Env World (List Nat)) = pure bs := by
  unfold hexBytes? at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨ds, hm, hp⟩ := h
  have hdig : ∀ c d, hexDigit? c = some d → d < 16 := by
    intro c d hd
    unfold hexDigit? at hd
    split at hd
    · rename_i hc
      have h1 : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨UInt32.le_iff_toNat_le.mp hc.1, UInt32.le_iff_toNat_le.mp hc.2⟩
      have h0 : ('0' : Char).toNat = 48 := rfl
      have h9 : ('9' : Char).toNat = 57 := rfl
      cases hd; omega
    · split at hd
      · rename_i hc
        have h1 : 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'f'.toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def] at hc
          exact ⟨UInt32.le_iff_toNat_le.mp hc.1, UInt32.le_iff_toNat_le.mp hc.2⟩
        have ha : ('a' : Char).toNat = 97 := rfl
        have hf : ('f' : Char).toNat = 102 := rfl
        cases hd; omega
      · cases hd
  have hdLt : ∀ d ∈ ds, d < 16 := by
    have go : ∀ (cs : List Char) (rs : List Nat), cs.mapM hexDigit? = some rs → ∀ d ∈ rs, d < 16 := by
      intro cs
      induction cs with
      | nil => intro rs hr d hd; simp at hr; subst hr; cases hd
      | cons c tl ih =>
        intro rs hr d hd
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
        obtain ⟨d0, hd0, rs', hrs', rfl⟩ := hr
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hmem
        · exact hdig c d hd0
        · exact ih rs' hrs' d hmem
    exact go hex.toList ds hm
  obtain ⟨heven, hpairsEq, hbsLt⟩ := hexPairs_spec ds bs hp hdLt
  refine ⟨hbsLt, ?_⟩
  unfold Fe.Sem.hexBytes
  have hmapEq : (hex.toList.mapM fun c =>
      if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none) = some ds := hm
  simp only [hmapEq, expectSome_some, pure_bind, heven, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hpairsEq]

private theorem foldl_be_nat_lt : ∀ (l : List Nat) (acc : Nat),
    (∀ b ∈ l, b < 256) → l.foldl (fun a b => a * 256 + b) acc < (acc + 1) * 256 ^ l.length := by
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons b tl ih =>
    intro acc hl
    simp only [List.foldl_cons, List.length_cons]
    have hb : b < 256 := hl b List.mem_cons_self
    have h1 := ih (acc * 256 + b) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h2 : (acc * 256 + b + 1) * 256 ^ tl.length ≤ (acc + 1) * 256 ^ (tl.length + 1) := by
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      have hle : acc * 256 + b + 1 ≤ (acc + 1) * 256 := by omega
      exact Nat.mul_le_mul_right (256 ^ tl.length) hle
    exact Nat.lt_of_lt_of_le h1 h2

private theorem foldl_be_nat_eq_shift (l : List Nat) (acc : Nat) :
    l.foldl (fun a b => a * 256 + b) acc = acc * 256 ^ l.length + l.foldl (fun a b => a * 256 + b) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 256 + b), ih b, Nat.pow_succ]
    ring

private theorem foldl_be_nat_byte : ∀ (l : List Nat) (j : Nat),
    (∀ b ∈ l, b < 256) → j < l.length →
    (l.foldl (fun a b => a * 256 + b) 0 / 256 ^ (l.length - 1 - j)) % 256 = l[j]! := by
  intro l
  induction l with
  | nil => intro j _ hj; simp at hj
  | cons b tl ih =>
    intro j hl hj
    have hb : b < 256 := hl b List.mem_cons_self
    have htl : ∀ x ∈ tl, x < 256 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have htlLt : tl.foldl (fun a x => a * 256 + x) 0 < 256 ^ tl.length := by
      have := foldl_be_nat_lt tl 0 htl; simpa using this
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [foldl_be_nat_eq_shift tl b]
    cases j with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem!_cons_zero]
      have hpos : 0 < 256 ^ tl.length := Nat.pow_pos (by omega)
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt htlLt, Nat.zero_add,
        Nat.mod_eq_of_lt hb]
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; omega
      simp only [Nat.add_sub_cancel, List.getElem!_cons_succ]
      have hsub : tl.length - (j' + 1) = tl.length - 1 - j' := by omega
      rw [hsub]
      have hsplit : 256 ^ tl.length = 256 ^ (tl.length - 1 - j') * 256 ^ (j' + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 256 ^ (tl.length - 1 - j') := Nat.pow_pos (by omega)
      have hdiv : (b * 256 ^ tl.length + tl.foldl (fun a x => a * 256 + x) 0) / 256 ^ (tl.length - 1 - j') =
          b * 256 ^ (j' + 1) + tl.foldl (fun a x => a * 256 + x) 0 / 256 ^ (tl.length - 1 - j') := by
        rw [hsplit, show b * (256 ^ (tl.length - 1 - j') * 256 ^ (j' + 1)) =
          (b * 256 ^ (j' + 1)) * 256 ^ (tl.length - 1 - j') by ring,
          Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
      rw [hdiv, show (256 : Nat) ^ (j' + 1) = 256 ^ j' * 256 by rw [Nat.pow_succ],
        show b * (256 ^ j' * 256) = (b * 256 ^ j') * 256 by ring,
        Nat.add_comm, Nat.add_mul_mod_self_right]
      exact ih j' htl hj'

private theorem packWordLeft_lt {bs : List Nat} (hlen : bs.length ≤ 32) (hbs : ∀ b ∈ bs, b < 256) :
    packWordLeft bs < 2 ^ 256 := by
  unfold packWordLeft
  let pad := bs ++ List.replicate (32 - bs.length) 0
  have hpadLen : pad.length = 32 := by simp [pad]; omega
  have hpadLt : ∀ b ∈ pad, b < 256 := by
    intro b hb; simp only [pad, List.mem_append, List.mem_replicate] at hb
    rcases hb with h1 | ⟨_, rfl⟩
    · exact hbs b h1
    · omega
  have h := foldl_be_nat_lt pad 0 hpadLt
  rw [hpadLen] at h
  have hp : (1 : Nat) * 256 ^ 32 = 2 ^ 256 := by norm_num
  omega

private theorem packWordLeft_byte {bs : List Nat} (hlen : bs.length ≤ 32) (hbs : ∀ b ∈ bs, b < 256)
    (j : Nat) (hj : j < 32) :
    (packWordLeft bs / 256 ^ (31 - j)) % 256 = bs.getD j 0 := by
  unfold packWordLeft
  let pad := bs ++ List.replicate (32 - bs.length) 0
  have hpadLen : pad.length = 32 := by simp [pad]; omega
  have hpadLt : ∀ b ∈ pad, b < 256 := by
    intro b hb; simp only [pad, List.mem_append, List.mem_replicate] at hb
    rcases hb with h1 | ⟨_, rfl⟩
    · exact hbs b h1
    · omega
  have h := foldl_be_nat_byte pad j hpadLt (by omega)
  rw [hpadLen] at h
  have h31 : 32 - 1 - j = 31 - j := by omega
  rw [h31] at h
  rw [h]
  have hjLt : j < pad.length := by omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  by_cases hjb : j < bs.length
  · rw [List.getElem_append_left hjb]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    have hnone : bs[j]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, hnone]

private theorem natBytes_get!_eq (v n j : Nat) (hj : j < n) :
    (Fe.Sem.natBytes v n).get! j = ((v / 256 ^ (n - 1 - j)) % 256).toUInt8 := by
  unfold Fe.Sem.natBytes
  change (ByteArray.mk ((List.range n).reverse.map fun i => UInt8.ofNat (v / 256 ^ i % 256)).toArray).data[j]! = _
  rw [getElem!_pos _ j (by simp [hj])]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]

private theorem bytesToBeWordsAux_length : ∀ (fuel : Nat) (bs : List Nat),
    bs.length ≤ fuel → (bytesToBeWordsAux fuel bs).length = (bs.length + 31) / 32 := by
  intro fuel
  induction fuel with
  | zero =>
    intro bs hlen
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro bs hlen
    cases bs with
    | nil => rfl
    | cons b tl =>
      simp only [bytesToBeWordsAux, List.length_cons]
      have hlen1 : tl.length + 1 ≤ k + 1 := by simpa using hlen
      have hdrop : ((b :: tl).drop 32).length ≤ k := by
        rw [List.length_drop, List.length_cons]; omega
      rw [ih ((b :: tl).drop 32) hdrop, List.length_drop, List.length_cons]
      by_cases hlt : tl.length < 31
      · have h1 : tl.length + 1 - 32 = 0 := by omega
        have h2 : (tl.length + 1 + 31) / 32 = 1 := by omega
        rw [h1, h2]
      · have h1 : tl.length + 1 - 32 = tl.length - 31 := by omega
        rw [h1]; omega

private theorem bytesToBeWords_length (bs : List Nat) :
    (bytesToBeWords bs).length = (bs.length + 31) / 32 :=
  bytesToBeWordsAux_length bs.length bs (Nat.le_refl _)

private theorem bytesToBeWordsAux_lt : ∀ (fuel : Nat) (bs : List Nat),
    (∀ b ∈ bs, b < 256) → ∀ w ∈ bytesToBeWordsAux fuel bs, w < 2 ^ 256 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hw; cases hw
  | succ k ih =>
    intro bs hbs w hw
    cases bs with
    | nil => cases hw
    | cons b tl =>
      simp only [bytesToBeWordsAux, List.mem_cons] at hw
      rcases hw with rfl | htl
      · exact packWordLeft_lt (by simp) fun x hx => hbs x (List.mem_of_mem_take hx)
      · exact ih ((b :: tl).drop 32) (fun x hx => hbs x (List.mem_of_mem_drop hx)) w htl

private theorem bytesToBeWords_lt (bs : List Nat) (hbs : ∀ b ∈ bs, b < 256) :
    ∀ w ∈ bytesToBeWords bs, w < 2 ^ 256 :=
  bytesToBeWordsAux_lt bs.length bs hbs

/-- Opaque wrapper for writing a 32-byte big-endian word to memory, preventing `whnf` from unfolding `natBytes _ 32`. -/
private def writeWord (w : Nat) (m : ByteArray) (base : Nat) : ByteArray :=
  (Fe.Sem.natBytes w 32).write 0 m base 32

private theorem writeWord_size (w : Nat) (m : ByteArray) (base : Nat) (hfit : base + 32 ≤ m.size) :
    (writeWord w m base).size = m.size := by
  unfold writeWord
  have hnb := natBytes_size w 32
  have h := byteArray_write_size (Fe.Sem.natBytes w 32) m base (by rw [hnb]; omega) (by rw [hnb]; exact hfit)
  rwa [hnb] at h

private theorem writeWord_eq (w : Nat) (m : ByteArray) (base : Nat) :
    writeWord w m base = (Fe.Sem.natBytes w 32).write 0 m base 32 := rfl

attribute [irreducible] writeWord

private theorem writeWord_get!_outside (w : Nat) (m : ByteArray) (base i : Nat)
    (hfit : base + 32 ≤ m.size) (hout : i < base ∨ base + 32 ≤ i) :
    (writeWord w m base).get! i = m.get! i := by
  have h1sz := writeWord_size w m base hfit
  by_cases him : i < m.size
  · rw [writeWord_eq]
    have hnb := natBytes_size w 32
    have hget := byteArray_write_get! (Fe.Sem.natBytes w 32) m base i (by rw [hnb]; omega) (by rw [hnb]; omega) him
    rw [hnb] at hget
    have hcond : ¬ (base ≤ i ∧ i < base + 32) := by omega
    rw [hget]; simp [hcond]
  · have hne1 : ¬ (i < (writeWord w m base).data.size) := by
      change ¬ (i < (writeWord w m base).size); rw [h1sz]; exact him
    have hne2 : ¬ (i < m.data.size) := him
    change (writeWord w m base).data[i]! = m.data[i]!
    rw [getElem!_neg (writeWord w m base).data i hne1, getElem!_neg m.data i hne2]

private theorem writeWord_get!_inside (w : Nat) (m : ByteArray) (base j : Nat)
    (hfit : base + 32 ≤ m.size) (hj : j < 32) :
    (writeWord w m base).get! (base + j) = ((w / 256 ^ (31 - j)) % 256).toUInt8 := by
  rw [writeWord_eq]
  have hnb := natBytes_size w 32
  have hget := byteArray_write_get! (Fe.Sem.natBytes w 32) m base (base + j)
    (by rw [hnb]; omega) (by rw [hnb]; omega) (by omega)
  rw [hnb] at hget
  have hcond : base ≤ base + j ∧ base + j < base + 32 := by omega
  rw [hget]; simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [natBytes_get!_eq w 32 j hj]

/-- Folding 32-byte big-endian word stores over `bytesToBeWords` writes the exact bytes of `bs`
    (zero-padded to `roundUpWords bs.length`). -/
private def foldMstoreWords (m : ByteArray) (base : Nat) : List Nat → ByteArray
  | [] => m
  | w :: ws => foldMstoreWords (writeWord w m base) (base + 32) ws

private theorem foldMstoreWords_size (m : ByteArray) (base : Nat) (ws : List Nat)
    (hfit : base + ws.length * 32 ≤ m.size) :
    (foldMstoreWords m base ws).size = m.size := by
  induction ws generalizing m base with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hfit
    simp only [foldMstoreWords]
    have h1 := writeWord_size w m base (by omega)
    have hfit' : base + 32 + ws.length * 32 ≤ (writeWord w m base).size := by rw [h1]; omega
    rw [ih (writeWord w m base) (base + 32) hfit', h1]

private theorem foldMstoreWords_get!_outside (m : ByteArray) (base : Nat) (ws : List Nat) (i : Nat)
    (hfit : base + ws.length * 32 ≤ m.size)
    (hout : i < base ∨ base + ws.length * 32 ≤ i) :
    (foldMstoreWords m base ws).get! i = m.get! i := by
  induction ws generalizing m base with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hfit hout
    simp only [foldMstoreWords]
    have h1sz := writeWord_size w m base (by omega)
    have hfit' : base + 32 + ws.length * 32 ≤ (writeWord w m base).size := by rw [h1sz]; omega
    rw [ih (writeWord w m base) (base + 32) hfit' (by omega)]
    exact writeWord_get!_outside w m base i (by omega) (by omega)

private theorem foldMstoreWords_get!_inside_aux : ∀ (fuel : Nat) (m : ByteArray) (base : Nat)
    (bs : List Nat) (j : Nat),
    bs.length ≤ fuel → (∀ b ∈ bs, b < 256) →
    base + (bytesToBeWordsAux fuel bs).length * 32 ≤ m.size →
    j < (bytesToBeWordsAux fuel bs).length * 32 →
    (foldMstoreWords m base (bytesToBeWordsAux fuel bs)).get! (base + j) = (bs.getD j 0).toUInt8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m base bs j hfl _ _ hj
    cases bs with
    | nil => simp [bytesToBeWordsAux] at hj
    | cons _ _ => simp at hfl
  | succ k ih =>
    intro m base bs j hfl hbs hfit hj
    cases bs with
    | nil => simp [bytesToBeWordsAux] at hj
    | cons b tl =>
      simp only [bytesToBeWordsAux, List.length_cons] at hfit hj ⊢
      simp only [foldMstoreWords]
      have h1sz := writeWord_size (packWordLeft ((b :: tl).take 32)) m base (by omega)
      have hfit' : base + 32 + (bytesToBeWordsAux k ((b :: tl).drop 32)).length * 32 ≤
          (writeWord (packWordLeft ((b :: tl).take 32)) m base).size := by
        rw [h1sz]; omega
      by_cases hj32 : j < 32
      · rw [foldMstoreWords_get!_outside _ (base + 32) _ (base + j) hfit' (by omega)]
        rw [writeWord_get!_inside _ m base j (by omega) hj32]
        rw [packWordLeft_byte (by simp) (fun x hx => hbs x (List.mem_of_mem_take hx)) j hj32]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj32, ↓reduceIte]
      · have hrew : base + j = (base + 32) + (j - 32) := by omega
        rw [hrew]
        have hlen1 : tl.length + 1 ≤ k + 1 := by simpa using hfl
        have hdropLe : ((b :: tl).drop 32).length ≤ k := by rw [List.length_drop, List.length_cons]; omega
        have hsub := ih (writeWord (packWordLeft ((b :: tl).take 32)) m base)
          (base + 32) ((b :: tl).drop 32) (j - 32) hdropLe
          (fun x hx => hbs x (List.mem_of_mem_drop hx)) hfit' (by omega)
        rw [hsub]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 32 + (j - 32) = j by omega]

/-- Writing the length word + `bytesToBeWords bs` into the zero-initialized allocation `m0 ++ 0^encSize`
    produces the exact same `ByteArray` as `Fe.Sem.dynStringLiteral`. -/
private theorem dynStringLit_mem_eq (m0 : ByteArray) (bs : List Nat) (hbs : ∀ b ∈ bs, b < 256) :
    let encSize := 32 + roundUpWords bs.length
    let m1 : ByteArray := m0 ++ ⟨Array.replicate encSize 0⟩
    let m2 : ByteArray := writeWord bs.length m1 m0.size
    let mU : ByteArray := foldMstoreWords m2 (m0.size + 32) (bytesToBeWords bs)
    let mN : ByteArray :=
      if bs.isEmpty then m2
      else (⟨(bs.map (·.toUInt8)).toArray⟩ : ByteArray).write 0 m2 (m0.size + 32) bs.length
    mU = mN := by
  intro encSize m1 m2 mU mN
  have hm1_sz : m1.size = m0.size + encSize := by
    change (m0 ++ ⟨Array.replicate encSize 0⟩).data.size = m0.data.size + encSize
    rw [ByteArray.data_append, Array.size_append, Array.size_replicate]
  have hm2_sz : m2.size = m0.size + encSize := by
    have henc : 32 ≤ encSize := by omega
    exact (writeWord_size bs.length m1 m0.size (by rw [hm1_sz]; omega)).trans hm1_sz
  have hws_len : (bytesToBeWords bs).length * 32 = roundUpWords bs.length := by
    rw [bytesToBeWords_length, roundUpWords_eq_div]
  have hmU_sz : mU.size = m0.size + encSize := by
    have hfitU : m0.size + 32 + (bytesToBeWords bs).length * 32 ≤ m2.size := by
      rw [hm2_sz, hws_len]; omega
    exact (foldMstoreWords_size m2 (m0.size + 32) (bytesToBeWords bs) hfitU).trans hm2_sz
  cases hbsE : bs.isEmpty with
  | true =>
    have hnil : bs = [] := List.isEmpty_iff.mp hbsE
    subst hnil
    rfl
  | false =>
    have hba_sz : (⟨(bs.map (·.toUInt8)).toArray⟩ : ByteArray).size = bs.length := by
      change (bs.map (·.toUInt8)).toArray.size = bs.length; simp
    have hle_rw : bs.length ≤ roundUpWords bs.length := by
      rw [roundUpWords_eq_div]; omega
    have hbsNe : bs.length ≠ 0 := by
      intro h0; have : bs = [] := List.eq_nil_of_length_eq_zero h0; subst this; simp at hbsE
    have hmN_sz : mN.size = m0.size + encSize := by
      simp only [mN, hbsE, Bool.false_eq_true, ↓reduceIte]
      have hfitN : m0.size + 32 + bs.length ≤ m2.size := by rw [hm2_sz]; simp only [encSize]; omega
      have h := byteArray_write_size (⟨(bs.map (·.toUInt8)).toArray⟩ : ByteArray) m2 (m0.size + 32)
        (by rw [hba_sz]; exact hbsNe) (by rw [hba_sz]; exact hfitN)
      rw [hba_sz] at h; rw [h, hm2_sz]
    apply Fe.EVM.bytes_ext
    apply List.ext_getElem
    · rw [← Fe.EVM.bsize, ← Fe.EVM.bsize, hmU_sz, hmN_sz]
    · intro i hi1 hi2
      have hi : i < m0.size + encSize := by rw [← Fe.EVM.bsize, hmU_sz] at hi1; exact hi1
      have h1 : mU.data.toList[i] = mU.get! i := by
        have hlt : i < mU.data.size := by change i < mU.size; omega
        change mU.data[i]'hlt = mU.data[i]!
        exact (getElem!_pos mU.data i hlt).symm
      have h2 : mN.data.toList[i] = mN.get! i := by
        have hlt : i < mN.data.size := by change i < mN.size; omega
        change mN.data[i]'hlt = mN.data[i]!
        exact (getElem!_pos mN.data i hlt).symm
      rw [h1, h2]
      simp only [mN, hbsE, Bool.false_eq_true, ↓reduceIte]
      have hgetN := byteArray_write_get! (⟨(bs.map (·.toUInt8)).toArray⟩ : ByteArray) m2 (m0.size + 32) i
        (by rw [hba_sz]; exact hbsNe) (by rw [hba_sz, hm2_sz]; simp only [encSize]; omega) (by omega)
      rw [hba_sz] at hgetN
      rw [hgetN]
      by_cases hlt : i < m0.size + 32
      · rw [foldMstoreWords_get!_outside m2 (m0.size + 32) (bytesToBeWords bs) i
          (by rw [hm2_sz, hws_len]; omega) (Or.inl hlt)]
        have : ¬ (m0.size + 32 ≤ i ∧ i < m0.size + 32 + bs.length) := by omega
        simp [this]
      · have hge : m0.size + 32 ≤ i := by omega
        have hj : i - (m0.size + 32) < (bytesToBeWords bs).length * 32 := by
          rw [hws_len]; simp only [encSize] at hi; omega
        have hrew : i = (m0.size + 32) + (i - (m0.size + 32)) := by omega
        have hUval : mU.get! i = (bs.getD (i - (m0.size + 32)) 0).toUInt8 := by
          have hfitAux : m0.size + 32 + (bytesToBeWordsAux bs.length bs).length * 32 ≤ m2.size := by
            change m0.size + 32 + (bytesToBeWords bs).length * 32 ≤ m2.size
            rw [hm2_sz, hws_len]; omega
          have h := foldMstoreWords_get!_inside_aux bs.length m2 (m0.size + 32) bs (i - (m0.size + 32))
            (Nat.le_refl _) hbs hfitAux hj
          simpa [mU, bytesToBeWords, ← hrew] using h
        rw [hUval]
        by_cases hin : i < m0.size + 32 + bs.length
        · have hc : m0.size + 32 ≤ i ∧ i < m0.size + 32 + bs.length := ⟨hge, hin⟩
          simp only [hc, and_self, ↓reduceIte]
          have hk : i - (m0.size + 32) < bs.length := by omega
          change (bs.getD (i - (m0.size + 32)) 0).toUInt8 =
            (bs.map (·.toUInt8)).toArray[i - (m0.size + 32)]!
          rw [getElem!_pos (bs.map (·.toUInt8)).toArray (i - (m0.size + 32)) (by simp [hk])]
          simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk, Option.getD_some]
        · have hc : ¬ (m0.size + 32 ≤ i ∧ i < m0.size + 32 + bs.length) := by omega
          simp only [hc, ↓reduceIte]
          have hge_bs : bs.length ≤ i - (m0.size + 32) := by omega
          have hgetD0 : bs.getD (i - (m0.size + 32)) 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge_bs]
          rw [hgetD0]
          have hm2get := writeWord_get!_outside bs.length m1 m0.size i
            (by rw [hm1_sz]; simp only [encSize]; omega) (by omega)
          change (0 : Nat).toUInt8 = (writeWord bs.length m1 m0.size).get! i
          rw [hm2get]
          change (0 : Nat).toUInt8 = m1.data[i]!
          have hi1' : i < m1.data.size := by change i < m1.size; omega
          rw [getElem!_pos m1.data i hi1']
          have hgetM1 : m1.data[i]'hi1' = (0 : UInt8) := by
            have hda : m1.data = m0.data ++ Array.replicate encSize (0 : UInt8) := ByteArray.data_append
            have hi2' : i < (m0.data ++ Array.replicate encSize (0 : UInt8)).size := by rw [← hda]; exact hi1'
            have hge0 : m0.data.size ≤ i := by change m0.size ≤ i; omega
            have heq : m1.data[i]'hi1' = (m0.data ++ Array.replicate encSize (0 : UInt8))[i]'hi2' := by
              revert hi1' hi2'; rw [hda]; intros; rfl
            rw [heq, Array.getElem_append_right hge0, Array.getElem_replicate]
          rw [hgetM1]; rfl

/-! ### `HeadDynLit`: multi-instruction execution of a `DynString` literal -/

/-- Remaining stage of a `DynString` literal after `evm_malloc encSize`. -/
inductive DynLitStage where
  | ptrToInt (vRaw vPtr vAgg : Nat) (aggTy : Fe.Sonatina.Ty) (words : List Nat) (wordInsts : List HStmt)
  | aggMake (vPtr vAgg : Nat) (aggTy : Fe.Sonatina.Ty) (words : List Nat) (wordInsts : List HStmt)
  | mstoreLen (vPtr vAgg : Nat) (words : List Nat) (wordInsts : List HStmt)
  | addWord (vPtr vAgg : Nat) (off : Nat) (w : Nat) (vOff : Nat) (remWords : List Nat) (remInsts : List HStmt)
  | mstoreWord (vPtr vAgg : Nat) (off : Nat) (w : Nat) (vOff : Nat) (remWords : List Nat) (remInsts : List HStmt)

/-- Remaining instructions of a `DynString` literal statement after `evm_malloc`. -/
structure HeadDynLit where
  v : ValueId
  ty : TypeId
  hex : String
  bytes : List Nat
  exitAbs : Abs
  stage : DynLitStage

/-- Remaining H instructions carried by `dl`. -/
def HeadDynLit.remInsts (dl : HeadDynLit) : List HStmt :=
  let len := dl.bytes.length
  let encSize := 32 + roundUpWords len
  match dl.stage with
  | .ptrToInt vRaw vPtr vAgg aggTy _ wordInsts =>
    ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var vRaw) (.int 256))⟩ ::
    ⟨[(vAgg, aggTy)], .aggMake aggTy [.op (.var vPtr), .op (.imm 256 len), .op (.imm 256 encSize)]⟩ ::
    ⟨[], .base (.mstore (.var vPtr) (.imm 256 len) (.int 256))⟩ :: wordInsts
  | .aggMake vPtr vAgg aggTy _ wordInsts =>
    ⟨[(vAgg, aggTy)], .aggMake aggTy [.op (.var vPtr), .op (.imm 256 len), .op (.imm 256 encSize)]⟩ ::
    ⟨[], .base (.mstore (.var vPtr) (.imm 256 len) (.int 256))⟩ :: wordInsts
  | .mstoreLen vPtr _ _ wordInsts =>
    ⟨[], .base (.mstore (.var vPtr) (.imm 256 len) (.int 256))⟩ :: wordInsts
  | .addWord vPtr _ off _ vOff _ remInsts =>
    ⟨[(vOff, .int 256)], .base (.bin .add (.var vPtr) (.imm 256 off))⟩ :: remInsts
  | .mstoreWord _ _ _ w vOff _ remInsts =>
    ⟨[], .base (.mstore (.var vOff) (.imm 256 w) (.int 256))⟩ :: remInsts

/-- Invariant carried between instructions of a `DynString` literal.
    `w` is the pre-statement spec world (N has not stepped yet); `wCur` is the tracked world
    matching `hs` via `StRel G s wCur hs`. -/
def HeadDynLit.Valid (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (base : Nat)
    (G : W) (s : InterpState) (w : World) (hs : Fe.Sonatina.H.State)
    (fr : Frame) (env : HEnv) (blk : Block) (dl : HeadDynLit) : Prop :=
  ∃ (stId : Nat) (ti : Fe.IR.TypeInfo) (fs : Array Fe.IR.FieldInfo)
    (a0 : Abs) (G0 : W) (env0 : HEnv) (e : HeapEntry) (wCur : World),
    blk.statements[fr.stmt]? = some ⟨stId, .define dl.v (.const (.value (.bytes dl.ty dl.hex)))⟩ ∧
    AtStmt fr blk ⟨stId, .define dl.v (.const (.value (.bytes dl.ty dl.hex)))⟩ ∧
    P.types[dl.ty]? = some ti ∧ ti.dynString = true ∧ ti.kind = .struct fs ∧
    hexBytes? dl.hex = some dl.bytes ∧
    dl.v < b.values.size ∧
    32 + roundUpWords dl.bytes.length < 2 ^ 256 ∧
    Inv G0 s base P b r fr env0 a0 ∧
    G0 ≤ G ∧ G.objs = G0.objs ∧
    StRel G s wCur hs ∧
    e ∈ G.heap ∧ e.addr = w.memory.size ∧ e.len = 32 + roundUpWords dl.bytes.length ∧
    w.memory.size + e.len < UInt256.size ∧
    G.spent ≤ dl.exitAbs.spent ∧
    (∀ k ∈ a0.dU, env[k]? = env0[k]?) ∧
    match dl.stage with
    | .ptrToInt vRaw vPtr vAgg aggTy words wordInsts =>
      words = bytesToBeWords dl.bytes ∧
      isTripleI256StructS structs aggTy = true ∧
      r.val dl.v = some (.var vAgg) ∧
      !a0.dU.contains vPtr ∧ !a0.dU.contains vAgg ∧ vAgg ≠ vPtr ∧
      matchLitWordStoresS vPtr vAgg a0.dU 32 words wordInsts = true ∧
      env[vRaw]? = some (.ptr e.block 0) ∧
      wCur = { w with memory := w.memory ++ ⟨Array.replicate e.len 0⟩ } ∧
      dl.exitAbs = { a0 with dN := (dl.v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }
    | .aggMake vPtr vAgg aggTy words wordInsts =>
      words = bytesToBeWords dl.bytes ∧
      isTripleI256StructS structs aggTy = true ∧
      r.val dl.v = some (.var vAgg) ∧
      !a0.dU.contains vAgg ∧ vAgg ≠ vPtr ∧
      matchLitWordStoresS vPtr vAgg a0.dU 32 words wordInsts = true ∧
      env[vPtr]? = some (.ptr e.block 0) ∧
      wCur = { w with memory := w.memory ++ ⟨Array.replicate e.len 0⟩ } ∧
      dl.exitAbs = { a0 with dN := (dl.v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }
    | .mstoreLen vPtr vAgg words wordInsts =>
      words = bytesToBeWords dl.bytes ∧
      r.val dl.v = some (.var vAgg) ∧
      matchLitWordStoresS vPtr vAgg a0.dU 32 words wordInsts = true ∧
      env[vPtr]? = some (.ptr e.block 0) ∧
      env[vAgg]? = some (.agg [.ptr e.block 0, .int 256 dl.bytes.length, .int 256 e.len]) ∧
      wCur = { w with memory := w.memory ++ ⟨Array.replicate e.len 0⟩ } ∧
      dl.exitAbs = { a0 with dN := (dl.v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }
    | .addWord vPtr vAgg off wk vOff remWords remInsts =>
      r.val dl.v = some (.var vAgg) ∧
      32 ≤ off ∧ off + 32 + remWords.length * 32 = e.len ∧
      (∀ i < off, Written G e.block i) ∧
      wk < 2 ^ 256 ∧ (∀ w' ∈ remWords, w' < 2 ^ 256) ∧
      !a0.dU.contains vOff ∧ vOff ≠ vPtr ∧ vOff ≠ vAgg ∧
      (match remInsts with
       | ⟨[], .base (.mstore (.var vOff') (.imm 256 wk') (.int 256))⟩ :: rest =>
         vOff' = vOff ∧ wk' = wk ∧ matchLitWordStoresS vPtr vAgg a0.dU (off + 32) remWords rest = true
       | _ => False) ∧
      env[vPtr]? = some (.ptr e.block 0) ∧
      env[vAgg]? = some (.agg [.ptr e.block 0, .int 256 dl.bytes.length, .int 256 e.len]) ∧
      foldMstoreWords wCur.memory (w.memory.size + off) (wk :: remWords) =
        foldMstoreWords (writeWord dl.bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
          (w.memory.size + 32) (bytesToBeWords dl.bytes) ∧
      { wCur with memory := w.memory } = w ∧
      dl.exitAbs = { a0 with dN := (dl.v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }
    | .mstoreWord vPtr vAgg off wk vOff remWords remInsts =>
      r.val dl.v = some (.var vAgg) ∧
      32 ≤ off ∧ off + 32 + remWords.length * 32 = e.len ∧
      (∀ i < off, Written G e.block i) ∧
      wk < 2 ^ 256 ∧ (∀ w' ∈ remWords, w' < 2 ^ 256) ∧
      matchLitWordStoresS vPtr vAgg a0.dU (off + 32) remWords remInsts = true ∧
      env[vPtr]? = some (.ptr e.block 0) ∧
      env[vOff]? = some (.ptr e.block off) ∧
      env[vAgg]? = some (.agg [.ptr e.block 0, .int 256 dl.bytes.length, .int 256 e.len]) ∧
      foldMstoreWords wCur.memory (w.memory.size + off) (wk :: remWords) =
        foldMstoreWords (writeWord dl.bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
          (w.memory.size + 32) (bytesToBeWords dl.bytes) ∧
      { wCur with memory := w.memory } = w ∧
      dl.exitAbs = { a0 with dN := (dl.v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }

/-- Outcome of stepping one instruction of `HeadDynLit`. -/
inductive DynLitStep (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (blk : Block) (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame) (exitAbs : Abs) :
    List HStmt → BOut → Prop where
  | cont (dl' : HeadDynLit) (G' : W) (env' : HEnv) (hs' : Fe.Sonatina.H.State)
      (hG : G ≤ G') (hObjs : G'.objs = G.objs) (hval : dl'.Valid structs P b r base G' s w hs' fr env' blk)
      (hexit : dl'.exitAbs = exitAbs) :
      DynLitStep structs P regionLen creations I base b r blk rest G s w fr exitAbs dl'.remInsts (.cont env' hs')
  | done (hsim : Sim P (specHost regionLen creations) I base b r rest G s w fr exitAbs 1 o) :
      DynLitStep structs P regionLen creations I base b r blk rest G s w fr exitAbs [] o

private theorem uint256_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 256) :
    (UInt256.ofNat n).toNat = n := by
  change n % UInt256.size = n
  exact Nat.mod_eq_of_lt h

/-- Finish the `DynString` literal N step once all `encSize` bytes have been written to `e.block`. -/
private theorem finish_dynStringLit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {base : Nat} {b : Body} {r : FnRec} {blk : Block} {rest : List Frame}
    {G0 G G' : W} {s : InterpState} {w w' : World} {hs' : Fe.Sonatina.H.State}
    {fr : Frame} {env0 env' : HEnv} {a0 exitAbs : Abs}
    {sid : Nat} {v : ValueId} {ty : TypeId} {hex : String} {bytes : List Nat}
    {ti : Fe.IR.TypeInfo} {fs : Array Fe.IR.FieldInfo} {e : HeapEntry} {vAgg : Nat}
    (hat : AtStmt fr blk ⟨sid, .define v (.const (.value (.bytes ty hex)))⟩)
    (hti : P.types[ty]? = some ti) (hds : ti.dynString = true) (hkind : ti.kind = .struct fs)
    (hhex : hexBytes? hex = some bytes) (hvlt : v < b.values.size)
    (hencLt : 32 + roundUpWords bytes.length < 2 ^ 256)
    (hinv0 : Inv G0 s base P b r fr env0 a0)
    (hG0 : G0 ≤ G) (hGG' : G ≤ G') (hObjs0 : G.objs = G0.objs) (hObjs : G'.objs = G.objs)
    (hrel' : StRel G' s w' hs')
    (he : e ∈ G'.heap) (heAddr : e.addr = w.memory.size)
    (heLen : e.len = 32 + roundUpWords bytes.length)
    (hmemLt : w.memory.size + e.len < UInt256.size)
    (hwrAll : ∀ i < e.len, Written G' e.block i)
    (hspent : G'.spent ≤ exitAbs.spent)
    (hag : ∀ k ∈ a0.dU, env'[k]? = env0[k]?)
    (hrv : r.val v = some (.var vAgg))
    (henvAgg : env'[vAgg]? = some (.agg [.ptr e.block 0, .int 256 bytes.length, .int 256 e.len]))
    (hw'mem : w'.memory =
      foldMstoreWords (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
        (w.memory.size + 32) (bytesToBeWords bytes))
    (hw'other : { w' with memory := w.memory } = w)
    (hexit : exitAbs = { a0 with dN := (v, .dynString) :: a0.dN, dU := vAgg :: a0.dU, spent := a0.spent + align32 e.len }) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr exitAbs 1 (.cont env' hs') := by
  obtain ⟨hbsLt, hhexM⟩ := hexBytes?_spec hhex
  have hmemEq := dynStringLit_mem_eq w.memory bytes hbsLt
  have hlenLt : bytes.length < 2 ^ 256 := by rw [roundUpWords_eq_div] at hencLt; omega
  have hencLt' : e.len < 2 ^ 256 := heLen ▸ hencLt
  have hwmLt : w.memory.size < 2 ^ 256 := by unfold UInt256.size at hmemLt; omega
  have hwm32Lt : w.memory.size + 32 < 2 ^ 256 := by unfold UInt256.size at hmemLt; omega
  have hszMod : (e.len % Fe.Sem.wordMod) = e.len := Nat.mod_eq_of_lt (by unfold Fe.Sem.wordMod; exact hencLt')
  have hlenMod : (bytes.length % Fe.Sem.wordMod) = bytes.length := Nat.mod_eq_of_lt (by unfold Fe.Sem.wordMod; exact hlenLt)
  have hptrMod : (w.memory.size % Fe.Sem.wordMod) = w.memory.size := Nat.mod_eq_of_lt (by unfold Fe.Sem.wordMod; exact hwmLt)
  have hallocExec : ((specHost regionLen creations).alloc e.len).exec I w =
      some (.ok (w.memory.size, { w with memory := w.memory ++ ⟨Array.replicate e.len 0⟩ })) := by
    change (do return (← Fe.EVM.alloc (.ofNat e.len)).toNat).exec I w = _
    have hof := uint256_ofNat_toNat_lt hencLt'
    have hofM := uint256_ofNat_toNat_lt hwmLt
    simp only [Fe.EVM.alloc, hof, hmemLt, ↓reduceIte, hofM,
      Fe.M.exec_bind, Fe.M.exec_get, Fe.M.exec_set, Fe.M.exec_pure]
  let m1 : ByteArray := w.memory ++ ⟨Array.replicate e.len 0⟩
  let w1 : World := { w with memory := m1 }
  let m2 : ByteArray := writeWord bytes.length m1 w.memory.size
  let w2 : World := { w with memory := m2 }
  have hmw1 : ((specHost regionLen creations).memWrite w.memory.size (Fe.Sem.natBytes bytes.length 32)).exec I w1 =
      some (.ok ((), w2)) := by
    change (Fe.EVM.mstoreBytes (.ofNat w.memory.size) (Fe.Sem.natBytes bytes.length 32)).exec I w1 = _
    have hofM := uint256_ofNat_toNat_lt hwmLt
    simp only [Fe.EVM.mstoreBytes, hofM, natBytes_size, Fe.M.exec_modify, w1, w2, m1, m2, writeWord_eq]
  have hwEqOfMem : ∀ m : ByteArray, m = w'.memory → ({ w with memory := m } : World) = w' := by
    intro m hm
    cases w; cases w'
    simp only at hw'other hm ⊢
    cases hw'other
    subst hm; rfl
  have hw'Eq :
      (if bytes.isEmpty then w2
       else { w with memory := (⟨(bytes.map (·.toUInt8)).toArray⟩ : ByteArray).write 0 m2 (w.memory.size + 32) bytes.length }) = w' := by
    have hmEq : (if bytes.isEmpty then m2
        else (⟨(bytes.map (·.toUInt8)).toArray⟩ : ByteArray).write 0 m2 (w.memory.size + 32) bytes.length) = w'.memory := by
      rw [hw'mem]
      change (if bytes.isEmpty then writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size
        else (⟨(bytes.map (·.toUInt8)).toArray⟩ : ByteArray).write 0 (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size) (w.memory.size + 32) bytes.length) = _
      rw [heLen]
      exact hmemEq.symm
    cases hbe : bytes.isEmpty with
    | true =>
      simp only [hbe, ↓reduceIte] at hmEq ⊢
      exact hwEqOfMem m2 hmEq
    | false =>
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hmEq ⊢
      exact hwEqOfMem _ hmEq
  let valN : Value := .agg #[.ptr w.memory.size, .int bytes.length, .int e.len]
  have hstep : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v valN).succ :: rest⟩ s w' := by
    unfold StepTo
    rw [step_atStmt P (specHost regionLen creations) hat]
    have hliftExec : ∀ {α : Type} (m : Fe.M Fe.EVM.Env World α) (s0 : InterpState) (w0 : World) (a : α) (w1' : World),
        m.exec I w0 = some (.ok (a, w1')) →
        ((liftHost m : InterpM Fe.EVM.Env World α).run s0).run.exec I w0 = some (.ok (.ok (a, s0), w1')) := by
      intro _ m s0 w0 a w1' hm
      change ((fun x => Except.ok (x, s0)) <$> m).exec I w0 = _
      simp only [Fe.M.exec_map, hm]
    have hdsLit : ((Fe.Sem.dynStringLiteral (specHost regionLen creations) bytes).run s).run.exec I w =
        some (.ok (.ok (valN, s), w')) := by
      unfold Fe.Sem.dynStringLiteral
      have hszEq : 32 + (bytes.length + 31) / 32 * 32 = e.len := by
        rw [heLen, roundUpWords_eq_div]
      rw [hszEq]
      have hl1 := hliftExec _ s w _ _ hallocExec
      have hl2 : ((liftHost ((specHost regionLen creations).memWrite w.memory.size (Fe.Sem.natBytes bytes.length 32)) :
          InterpM Fe.EVM.Env World Unit).run s).run.exec I { w with memory := w.memory ++ ⟨Array.replicate e.len 0⟩ } =
          some (.ok (.ok ((), s), w2)) :=
        hliftExec _ s w1 _ _ hmw1
      simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hl1, hptrMod, hl2]
      have hlenModI : (bytes.length : Int) % (wordMod : Int) = bytes.length := by
        unfold wordMod at *; omega
      have hszModI : (e.len : Int) % (wordMod : Int) = e.len := by
        unfold wordMod at *; omega
      cases hbe : bytes.isEmpty with
      | true =>
        simp only [hbe, ↓reduceIte] at hw'Eq
        simp only [Bool.not_true, hw'Eq, hlenModI, hszModI]
        rfl
      | false =>
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hw'Eq
        have hbaSz : (⟨(bytes.map (·.toUInt8)).toArray⟩ : ByteArray).size = bytes.length := by
          change (bytes.map (·.toUInt8)).toArray.size = bytes.length; simp
        have hof32 := uint256_ofNat_toNat_lt hwm32Lt
        have hmw2 : ((specHost regionLen creations).memWrite (w.memory.size + 32)
            ⟨(bytes.map (·.toUInt8)).toArray⟩).exec I w2 =
            some (.ok ((), w')) := by
          rw [← hw'Eq]
          change (Fe.EVM.mstoreBytes (.ofNat (w.memory.size + 32)) ⟨(bytes.map (·.toUInt8)).toArray⟩).exec I w2 = _
          simp only [Fe.EVM.mstoreBytes, hof32, hbaSz, Fe.M.exec_modify, w2]
        have hl3 := hliftExec _ s w2 _ _ hmw2
        simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hl3]
        simp only [hlenModI, hszModI, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        rfl
    have heval : ((evalExpr P (specHost regionLen creations) fr (.const (.value (.bytes ty hex)))).run s).run.exec I w =
        some (.ok (.ok ((valN, fr), s), w')) := by
      simp only [evalExpr, Fe.Sem.constValue, Fold.typeInfo_eq hti, hhexM, hkind, hds,
        pure_bind, ↓reduceIte, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hdsLit]
      rfl
    simp only [execStatement, statementWork, go_map, go_bind, Fe.M.exec_bind,
      heval, define_eq (hinv0.envSize ▸ hvlt),
      next_eq (fr := fr.setVal v valN) hat.flags hat.block hat.stmt,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hObjsAll : G'.objs = G0.objs := hObjs.trans hObjs0
  have hckFull : CellsKeep s.cells.size s s G0 G' :=
    ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, hObjsAll ▸ he, rfl⟩, fun _ _ y hy => ⟨y, hy⟩⟩
  have hckBase : CellsKeep base s s G G' :=
    ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, hObjs ▸ he, rfl⟩, fun _ _ y hy => ⟨y, hy⟩⟩
  have hinvMono : Inv G' s base P b r fr env0 { a0 with spent := exitAbs.spent } := by
    have hsp' : G'.spent ≤ ({ a0 with spent := exitAbs.spent } : Abs).spent := hspent
    have h0' : Inv G0 s base P b r fr env0 { a0 with spent := exitAbs.spent } :=
      ⟨hinv0.work, hinv0.pending, hinv0.borrows, hinv0.sessions, hinv0.vals, hinv0.rho,
        hinv0.roots, hinv0.varsIn, hinv0.body, hinv0.flags, hinv0.envSize, hinv0.baseLe,
        hinv0.written, by rw [hexit]; exact Nat.le_trans hinv0.spent (Nat.le_add_right _ _),
        hinv0.extIn, hinv0.extSnaps, hinv0.tags⟩
    exact h0'.mono (W.le_trans hG0 hGG') hckFull hsp'
  have hvr : ValRel G' s .dynString valN ((r.val v).bind (evalOp env')) := by
    rw [hrv]; simp only [Option.bind_some, evalOp, henvAgg, ValRel, valN]
    refine ⟨w.memory.size, bytes.length, e.len, e.block, 0, bytes.length, e.len, e,
      rfl, rfl, he, rfl, by rw [heAddr, Nat.add_zero], rfl, rfl, by rw [heLen, roundUpWords_eq_div],
      by omega, hencLt', fun i hi => by simpa using hwrAll i hi⟩
  have hinv' : Inv G' s base P b r (fr.setVal v valN).succ env' exitAbs := by
    have := hinvMono.setVal (env' := env') (dU' := vAgg :: a0.dU) (v := v) (x := valN) (c := .dynString)
      hag (fun k hk => List.mem_cons_of_mem _ hk) hvlt hvr
      (fun k hk => by rw [hrv] at hk; cases hk; exact List.mem_cons_self)
    simpa [hexit] using this
  exact ⟨G', s, w', (fr.setVal v valN).succ, hGG', hckBase, .single hstep, rfl, rfl, hinv', hrel'⟩

/-- Unpack `dynStringLitStmtOk` cleanly without dependent-match friction. -/
private theorem dynStringLitStmtOk_spec {B : Budgets} {budget : Nat}
    {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {b : Body} {r : FnRec}
    {a a' : Abs} {st : Statement} {i : HStmt} {tail : List HStmt}
    (hok : dynStringLitStmtOk B budget structs P b r a st (i :: tail) = some a') :
    ∃ v ty hex ti fs bs vRaw vPtr vAgg aggTy wordInsts,
      st.kind = .define v (.const (.value (.bytes ty hex))) ∧
      P.types[ty]? = some ti ∧ ti.dynString = true ∧ ti.kind = .struct fs ∧
      hexBytes? hex = some bs ∧
      let len := bs.length
      let encSize := 32 + roundUpWords len
      i = ⟨[(vRaw, .ptr (.int 8))], .base (.malloc (.imm 256 encSize))⟩ ∧
      tail =
        ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var vRaw) (.int 256))⟩ ::
        ⟨[(vAgg, aggTy)], .aggMake aggTy [.op (.var vPtr), .op (.imm 256 len), .op (.imm 256 encSize)]⟩ ::
        ⟨[], .base (.mstore (.var vPtr) (.imm 256 len) (.int 256))⟩ :: wordInsts ∧
      v < b.values.size ∧ encSize < 2 ^ 256 ∧ a.spent + align32 encSize ≤ budget ∧
      isTripleI256StructS structs aggTy = true ∧ r.val v = some (.var vAgg) ∧
      !a.dU.contains vRaw ∧ !a.dU.contains vPtr ∧ !a.dU.contains vAgg ∧
      vPtr ≠ vRaw ∧ vAgg ≠ vPtr ∧
      matchLitWordStoresS vPtr vAgg a.dU 32 (bytesToBeWords bs) wordInsts = true ∧
      a' = { a with dN := (v, .dynString) :: a.dN, dU := vAgg :: a.dU, spent := a.spent + align32 encSize } := by
  unfold dynStringLitStmtOk at hok
  split at hok; · cases hok
  cases hsk : st.kind <;> rw [hsk] at hok <;> try cases hok
  rename_i v e
  cases e <;> try cases hok
  rename_i c
  cases c <;> try cases hok
  rename_i cv
  cases cv <;> try cases hok
  rename_i ty hex
  dsimp only at hok
  cases hti : P.types[ty]? with
  | none => rw [hti] at hok; cases hok
  | some ti =>
    rw [hti] at hok
    cases hhex : hexBytes? hex with
    | none => rw [hhex] at hok; cases hok
    | some bs =>
      rw [hhex] at hok; dsimp only at hok
      cases hdsT : ti.dynString with
      | false => rw [hdsT] at hok; cases hok
      | true =>
        cases htk : ti.kind with
        | struct fs =>
          rw [hdsT, htk] at hok; dsimp only at hok
          split at hok; swap; · cases hok
          rename_i vRaw sz0 vPtr vRaw' vAgg aggTy aggTy' vPtr1 len1 sz1 vPtr2 len2 wordInsts hseg
          split at hok; swap; · cases hok
          rename_i hc
          cases hok
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvlt, hencLt⟩, hspLe⟩, hsz0⟩, hvRaw'⟩, htr⟩, hagg'⟩, hvPtr1⟩, hvPtr2⟩,
            hlen1⟩, hlen2⟩, hsz1⟩, hrv⟩, hnRaw⟩, hnPtr⟩, hnAgg⟩, hvPtrNe⟩, hvAggNe⟩, hwordsOk⟩ := hc
          rw [hsz0, hvRaw', hagg', hvPtr1, hvPtr2, hlen1, hlen2, hsz1] at hseg
          simp only [List.cons.injEq] at hseg
          exact ⟨v, ty, hex, ti, fs, bs, vRaw, vPtr, vAgg, aggTy, wordInsts, rfl, hti, hdsT, htk, hhex,
            hseg.1, hseg.2, hvlt, hencLt, hspLe, htr, hrv, by rw [hnRaw]; rfl, by rw [hnPtr]; rfl, by rw [hnAgg]; rfl,
            hvPtrNe, hvAggNe, hwordsOk, rfl⟩
        | _ => rw [hdsT, htk] at hok; cases hok

/-- Start a `DynString` literal statement by stepping instruction 0 (`evm_malloc encSize`). -/
theorem dynStringLit_start {B : Budgets} {budget : Nat} {P : Program}
    {I : ExecutionEnv} {S : HSection}
    {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {st : Statement} {i : HStmt} {tail : List HStmt}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : dynStringLitStmtOk B budget S.module.structs P b r a st (i :: tail) = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o)
    (hbd : budget > 0 → G.req0 + budget < heapBudget) :
    ∃ (dl : HeadDynLit) (G₁ : W) (env₁ : HEnv) (hs₁ : Fe.Sonatina.H.State),
      o = .cont env₁ hs₁ ∧ tail = dl.remInsts ∧ dl.exitAbs = a' ∧
      G ≤ G₁ ∧ G₁.objs = G.objs ∧ dl.Valid S.module.structs P b r base G₁ s w hs₁ fr env₁ blk := by
  obtain ⟨v, ty, hex, ti, fs, bs, vRaw, vPtr, vAgg, aggTy, wordInsts, hsk, hti, hdsTrue, htk, hhex,
    hiEq, htailEq, hvlt, hencLt, hspLe, htr, hrv, hnRaw, hnPtr, hnAgg, hvPtrNe, hvAggNe, hwordsOk, ha'⟩ :=
    dynStringLitStmtOk_spec hok
  obtain ⟨sid, sk⟩ := st
  simp only at hsk; subst hsk hiEq htailEq ha'
  set encSize := 32 + roundUpWords bs.length
  have halPos : 0 < align32 encSize := by
    have := align32_ge encSize
    have : 32 ≤ encSize := Nat.le_add_right 32 _
    omega
  have hbudPos : budget > 0 := by omega
  have hreqLt : hs.heapReq + align32 encSize < heapBudget := by
    have := hrel.req
    have := hinv.spent
    have := hbd hbudPos
    omega
  cases hrun with
  | step hstep _ => simp [stepInst] at hstep
  | exit hstep => simp [stepInst] at hstep
  | ub hstep => simp [stepInst] at hstep
  | alloca hi => cases hi
  | objAlloc hi => cases hi
  | exhausted hi hv _ hbud' =>
    cases hi; simp only [evalOp, Option.some.injEq] at hv; subst hv
    simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hbud'
    omega
  | malloc hi hv hsc hbud' ha hflen hbind =>
    rename_i addr fresh
    cases hi; simp only [evalOp, Option.some.injEq] at hv; subst hv
    simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at hflen ⊢
    have hbind' := bindVals_one_insert hbind; subst hbind'
    have hall := StRel.allocHeap (n := encSize) (addr := addr) (fresh := fresh) hrel hreqLt hflen
    obtain ⟨hmemLt, hle, hrel1, _⟩ := hall
    let e : HeapEntry := ⟨w.memory.size, encSize, hs.blocks.size⟩
    let G₁ : W := { G with heap := e :: G.heap, spent := G.spent + align32 encSize }
    let env₁ : HEnv := env.insert vRaw (.ptr hs.blocks.size 0)
    let hs₁ : Fe.Sonatina.H.State := { hs.alloc .malloc encSize addr fresh with heapReq := hs.heapReq + align32 encSize }
    let dl : HeadDynLit :=
      ⟨v, ty, hex, bs,
        { a with dN := (v, .dynString) :: a.dN, dU := vAgg :: a.dU, spent := a.spent + align32 encSize },
        .ptrToInt vRaw vPtr vAgg aggTy (bytesToBeWords bs) wordInsts⟩
    refine ⟨dl, G₁, env₁, hs₁, rfl, rfl, rfl, hle, rfl, ?_⟩
    refine ⟨sid, ti, fs, a, G, env, e, { w with memory := w.memory ++ ⟨Array.replicate encSize 0⟩ },
      hat.stmt, hat, hti, hdsTrue, htk, hhex, hvlt, hencLt,
      hinv, hle, rfl, hrel1, List.mem_cons_self, rfl, rfl, hmemLt,
      by simp [G₁, dl]; have := hinv.spent; omega, ?_, ?_⟩
    · intro k hk
      have hne : vRaw ≠ k := fun h => by
        subst h; exact absurd (List.contains_iff_mem.mpr hk) (by simp at hnRaw; simp [hnRaw])
      exact insert_ne hne
    · exact ⟨rfl, htr, hrv, hnPtr, hnAgg, hvAggNe, hwordsOk,
        by change (env.insert vRaw (.ptr hs.blocks.size 0))[vRaw]? = some (.ptr hs.blocks.size 0); simp, rfl, rfl⟩

private theorem matchLitWordStoresS_cons {vPtr vAgg : Nat} {dU : List Nat} {off w : Nat}
    {ws : List Nat} {insts : List HStmt}
    (h : matchLitWordStoresS vPtr vAgg dU off (w :: ws) insts = true) :
    ∃ vOff restM,
      insts = ⟨[(vOff, .int 256)], .base (.bin .add (.var vPtr) (.imm 256 off))⟩ ::
              ⟨[], .base (.mstore (.var vOff) (.imm 256 w) (.int 256))⟩ :: restM ∧
      dU.contains vOff = false ∧ vOff ≠ vPtr ∧ vOff ≠ vAgg ∧
      matchLitWordStoresS vPtr vAgg dU (off + 32) ws restM = true := by
  unfold matchLitWordStoresS at h
  cases insts with
  | nil => simp at h
  | cons iA restA =>
    cases restA with
    | nil => simp at h
    | cons iM restM =>
      split at h
      · rename_i h1 _; cases h1
      · rename_i w1 ws1 vOff vPtr' off' vOff' w' restM' hW hI
        simp only [List.cons.injEq] at hW hI
        obtain ⟨rfl, rfl⟩ := hW
        obtain ⟨rfl, rfl, rfl⟩ := hI
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hvPtr', hoff'⟩, hvOff'⟩, hw'⟩, hnOff⟩, hvOffPtr⟩, hvOffAgg⟩, hrest⟩ := h
        rw [hvPtr', hoff', hvOff', hw'] at *
        exact ⟨vOff, restM, rfl, hnOff, hvOffPtr, hvOffAgg, hrest⟩
      · cases h

/-- Step one instruction of `HeadDynLit`: advances to the next stage or finishes the `DynString` literal. -/
theorem HeadDynLit.step {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {blk : Block} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {dl : HeadDynLit} {i : HStmt} {tail : List HStmt} {o : BOut}
    (hrem : dl.remInsts = i :: tail)
    (hval : dl.Valid S.module.structs P b r base G s w hs fr env blk)
    (hrun : InstRun S I env hs i o) :
    DynLitStep S.module.structs P regionLen creations I base b r blk rest G s w fr dl.exitAbs tail o := by
  obtain ⟨stId, ti, fs, a0, G0, env0, e, wCur, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
    hinv0, hG0, hObjs, hrelCur, he, heAddr, heLen, hmemLt, hspent, hag, hstage⟩ := hval
  obtain ⟨v, ty, hex, bytes, exitAbs, stage⟩ := dl
  dsimp only [HeadDynLit.remInsts] at hrem
  dsimp only at hst hat hti hds htk hhex hvlt hencLt hinv0 hG0 hObjs hrelCur he heAddr heLen hmemLt hspent hag hstage
  cases stage with
  | ptrToInt vRaw vPtr vAgg aggTy words wordInsts =>
    cases hrem
    obtain ⟨hws, htr, hrv, hnPtr, hnAgg, hvAggNe, hwordsOk, henvRaw, hwCur, hexit⟩ := hstage
    have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
    have hstepEq : stepInst S.ctx I env hs (.base (.cast .ptrToInt (.var vRaw) (.int 256))) =
        .ok [.ptr e.block 0] hs := by
      simp [stepInst, evalOp, henvRaw, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.castVal,
        Fe.Sonatina.H.Ty.value, hmem256]
    cases hrun with
    | exit hstep => rw [hstepEq] at hstep; cases hstep
    | ub hstep => rw [hstepEq] at hstep; cases hstep
    | alloca hi => cases hi
    | objAlloc hi => cases hi
    | malloc hi => cases hi
    | exhausted hi => cases hi
    | step hstep hbind =>
      rw [hstepEq] at hstep; cases hstep
      have hbind' := bindVals_one_insert hbind; subst hbind'
      let dl' : HeadDynLit := ⟨v, ty, hex, bytes, exitAbs, .aggMake vPtr vAgg aggTy words wordInsts⟩
      refine .cont dl' G (env.insert vPtr (.ptr e.block 0)) hs (W.le_refl G) rfl ?_ rfl
      refine ⟨stId, ti, fs, a0, G0, env0, e, wCur, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
        hinv0, hG0, hObjs, hrelCur, he, heAddr, heLen, hmemLt, hspent, ?_, ?_⟩
      · intro k hk
        have hne : vPtr ≠ k := fun h => by
          subst h; exact absurd (List.contains_iff_mem.mpr hk) (by simp at hnPtr; simp [hnPtr])
        rw [insert_ne hne]; exact hag k hk
      · exact ⟨hws, htr, hrv, hnAgg, hvAggNe, hwordsOk, by simp, hwCur, hexit⟩
  | aggMake vPtr vAgg aggTy words wordInsts =>
    cases hrem
    obtain ⟨hws, htr, hrv, hnAgg, hvAggNe, hwordsOk, henvPtr, hwCur, hexit⟩ := hstage
    cases aggTy with
    | struct sname =>
      simp only [isTripleI256StructS, beq_iff_eq] at htr
      have hlenLt : bytes.length < 2 ^ 256 := by rw [roundUpWords_eq_div] at hencLt; omega
      let vAggVal : Fe.Sonatina.H.Val :=
        .agg [.ptr e.block 0, .int 256 bytes.length, .int 256 (32 + roundUpWords bytes.length)]
      have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
      have hstepEq : stepInst S.ctx I env hs
          (.aggMake (.struct sname) [.op (.var vPtr), .op (.imm 256 bytes.length), .op (.imm 256 (32 + roundUpWords bytes.length))]) =
          .ok [vAggVal] hs := by
        have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct sname) = true := by
          unfold Fe.Sonatina.H.Ty.hType Fe.Sonatina.H.sizeFuel
          simp [Fe.Sonatina.H.HSection.ctx, htr, Fe.Sonatina.H.Ty.hType, hmem256]
        have hfit : Fe.Sonatina.H.Val.fitsIn S.ctx.structs vAggVal (.struct sname) = true := by
          unfold Fe.Sonatina.H.Val.fitsIn
          simp [Fe.Sonatina.H.HSection.ctx, Fe.Sonatina.Ty.fieldTys, htr,
            Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn]
          exact ⟨hlenLt, hencLt⟩
        simp [stepInst, List.mapM_cons, List.mapM_nil, Fe.Sonatina.H.evalAggArg, evalOp, henvPtr,
          vAggVal, hht, hfit]
      cases hrun with
      | exit hstep => rw [hstepEq] at hstep; cases hstep
      | ub hstep => rw [hstepEq] at hstep; cases hstep
      | alloca hi => cases hi
      | objAlloc hi => cases hi
      | malloc hi => cases hi
      | exhausted hi => cases hi
      | step hstep hbind =>
        rw [hstepEq] at hstep; cases hstep
        have hbind' := bindVals_one_insert hbind; subst hbind'
        let dl' : HeadDynLit := ⟨v, ty, hex, bytes, exitAbs, .mstoreLen vPtr vAgg words wordInsts⟩
        refine .cont dl' G (env.insert vAgg vAggVal) hs (W.le_refl G) rfl ?_ rfl
        refine ⟨stId, ti, fs, a0, G0, env0, e, wCur, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
          hinv0, hG0, hObjs, hrelCur, he, heAddr, heLen, hmemLt, hspent, ?_, ?_⟩
        · intro k hk
          have hne : vAgg ≠ k := fun h => by
            subst h; exact absurd (List.contains_iff_mem.mpr hk) (by simp at hnAgg; simp [hnAgg])
          rw [insert_ne hne]; exact hag k hk
        · exact ⟨hws, hrv, hwordsOk, by rw [insert_ne hvAggNe]; exact henvPtr,
            by rw [heLen]; change (env.insert vAgg vAggVal)[vAgg]? = some vAggVal; simp, hwCur, hexit⟩
    | _ => simp [isTripleI256StructS] at htr
  | mstoreLen vPtr vAgg words wordInsts =>
    cases hrem
    obtain ⟨hws, hrv, hwordsOk, henvPtr, henvAgg, hwCur, hexit⟩ := hstage
    have hlenLt : bytes.length < 2 ^ 256 := by rw [roundUpWords_eq_div] at hencLt; omega
    have hfit32 : 0 + 32 ≤ e.len := by rw [heLen]; omega
    have hms := StRel.mstoreWord (e := e) (b := e.block) (o := 0) (val := bytes.length)
      hrelCur he rfl hfit32 hlenLt
    obtain ⟨hrange, _, _, hle1, hrel1, hwr32⟩ := hms
    let st1 : Fe.Sonatina.H.State := hs.write (.at e.block 0) (Fe.Sonatina.H.Val.int 256 bytes.length).cells
    let G1 : W := { G with written := (e.block, 0, 0 + 32) :: G.written }
    let w1 : World := { wCur with memory := writeWord bytes.length wCur.memory (e.addr + 0) }
    have hrel1 : StRel G1 s w1 st1 := by rw [show w1 = { wCur with memory := (Fe.Sem.natBytes bytes.length 32).write 0 wCur.memory (e.addr + 0) 32 } by simp [w1, writeWord_eq]]; exact hrel1
    have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
    have hstepEq : stepInst S.ctx I env hs (.base (.mstore (.var vPtr) (.imm 256 bytes.length) (.int 256))) =
        .ok [] st1 := by
      simp [stepInst, evalOp, henvPtr, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.value,
        hmem256, Fe.Sonatina.H.Val.fits, hrange, st1]; exact hlenLt
    cases hrun with
    | exit hstep => rw [hstepEq] at hstep; cases hstep
    | ub hstep => rw [hstepEq] at hstep; cases hstep
    | alloca hi => cases hi
    | objAlloc hi => cases hi
    | malloc hi => cases hi
    | exhausted hi => cases hi
    | step hstep hbind =>
      rw [hstepEq] at hstep; cases hstep
      simp only [bindVals, List.length_nil, List.zip_nil_left] at hbind; cases hbind
      cases words with
      | nil =>
        cases tail with
        | cons _ _ => simp [matchLitWordStoresS] at hwordsOk
        | nil =>
          have hbsNil : bytes = [] := by
            have := bytesToBeWords_length bytes
            rw [← hws] at this; simp at this
            cases bytes with | nil => rfl | cons _ _ => simp at this; omega
          have he32 : e.len = 32 := by rw [heLen, hbsNil]; rfl
          have hw1Mem : w1.memory =
              foldMstoreWords (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
                (w.memory.size + 32) (bytesToBeWords bytes) := by
            rw [← hws]; simp only [foldMstoreWords, w1, hwCur, heAddr, Nat.add_zero]
          have hw1Other : { w1 with memory := w.memory } = w := by simp [w1, hwCur]
          exact .done (finish_dynStringLit hat hti hds htk hhex hvlt hencLt hinv0
            hG0 hle1 hObjs rfl hrel1 (hle1.2.1 e he) heAddr heLen hmemLt
            (fun i hi => by rw [he32] at hi; simpa using hwr32 i hi)
            (by simpa [G1] using hspent) hag hrv henvAgg hw1Mem hw1Other hexit)
      | cons w0 ws =>
        obtain ⟨vOff, restM, htailEq, hnOff, hvOffPtr, hvOffAgg, hrestOk⟩ := matchLitWordStoresS_cons hwordsOk
        subst htailEq
        obtain ⟨hbsLt, _⟩ := hexBytes?_spec hhex
        have hw0Lt : w0 < 2 ^ 256 := bytesToBeWords_lt bytes hbsLt w0 (by rw [← hws]; exact List.mem_cons_self)
        have hwsLt : ∀ w' ∈ ws, w' < 2 ^ 256 := fun w' hw' =>
          bytesToBeWords_lt bytes hbsLt w' (by rw [← hws]; exact List.mem_cons_of_mem _ hw')
        have hlenWs : 1 + ws.length = (bytes.length + 31) / 32 := by
          have := bytesToBeWords_length bytes; rw [← hws] at this; simp at this; omega
        have hoffLen : 32 + 32 + ws.length * 32 = e.len := by rw [heLen, roundUpWords_eq_div]; omega
        let dl' : HeadDynLit :=
          ⟨v, ty, hex, bytes, exitAbs,
            .addWord vPtr vAgg 32 w0 vOff ws
              (⟨[], .base (.mstore (.var vOff) (.imm 256 w0) (.int 256))⟩ :: restM)⟩
        refine .cont dl' G1 env st1 hle1 rfl ?_ rfl
        refine ⟨stId, ti, fs, a0, G0, env0, e, w1, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
          hinv0, W.le_trans hG0 hle1, hObjs, hrel1, hle1.2.1 e he, heAddr, heLen, hmemLt,
          by simpa [G1] using hspent, hag, ?_⟩
        refine ⟨hrv, Nat.le_refl _, hoffLen, fun i hi => by simpa using hwr32 i hi,
          hw0Lt, hwsLt, by rw [hnOff]; rfl, hvOffPtr, hvOffAgg, ⟨rfl, rfl, hrestOk⟩,
          henvPtr, henvAgg, ?_, by simp [w1, hwCur], hexit⟩
        change foldMstoreWords w1.memory (w.memory.size + 32) (w0 :: ws) =
          foldMstoreWords (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
            (w.memory.size + 32) (bytesToBeWords bytes)
        rw [← hws]; simp only [w1, hwCur, heAddr, Nat.add_zero]
  | addWord vPtr vAgg off wk vOff remWords remInsts =>
    cases hrem
    obtain ⟨hrv, hoffGe, hoffFit, hwrOff, hwkLt, hremLt, hnOff, hvOffPtr, hvOffAgg, hremM, henvPtr, henvAgg,
      hfoldEq, hwOther, hexit⟩ := hstage
    cases tail with
    | nil => cases hremM
    | cons iM restM =>
      split at hremM; swap; · cases hremM
      rename_i vOff' wk' restM' hEq
      simp only [List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨hvOffEq, hwkEq, hrestOk⟩ := hremM
      subst hvOffEq; subst hwkEq
      have hoffLt : off < 2 ^ 256 := by omega
      have hstepEq : stepInst S.ctx I env hs (.base (.bin .add (.var vPtr) (.imm 256 off))) =
          .ok [.ptr e.block off] hs := by
        have hgen : Fe.Sonatina.BinOp.add.generic = false := rfl
        simp [stepInst, evalOp, henvPtr, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
          Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hgen,
          Fe.Sonatina.H.ptrBin]
        exact hoffLt
      cases hrun with
      | exit hstep => rw [hstepEq] at hstep; cases hstep
      | ub hstep => rw [hstepEq] at hstep; cases hstep
      | alloca hi => cases hi
      | objAlloc hi => cases hi
      | malloc hi => cases hi
      | exhausted hi => cases hi
      | step hstep hbind =>
        rw [hstepEq] at hstep; cases hstep
        have hbind' := bindVals_one_insert hbind; subst hbind'
        let dl' : HeadDynLit := ⟨v, ty, hex, bytes, exitAbs, .mstoreWord vPtr vAgg off wk' vOff' remWords restM⟩
        refine .cont dl' G (env.insert vOff' (.ptr e.block off)) hs (W.le_refl G) rfl ?_ rfl
        refine ⟨stId, ti, fs, a0, G0, env0, e, wCur, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
          hinv0, hG0, hObjs, hrelCur, he, heAddr, heLen, hmemLt, hspent, ?_, ?_⟩
        · intro k hk
          have hne : vOff' ≠ k := fun h => by
            subst h; exact absurd (List.contains_iff_mem.mpr hk) (by simp at hnOff; simp [hnOff])
          rw [insert_ne hne]; exact hag k hk
        · exact ⟨hrv, hoffGe, hoffFit, hwrOff, hwkLt, hremLt, hrestOk,
            by rw [insert_ne hvOffPtr]; exact henvPtr,
            by simp,
            by rw [insert_ne hvOffAgg]; exact henvAgg,
            hfoldEq, hwOther, hexit⟩
  | mstoreWord vPtr vAgg off wk vOff remWords remInsts =>
    cases hrem
    obtain ⟨hrv, hoffGe, hoffFit, hwrOff, hwkLt, hremLt, hrestOk, henvPtr, henvOff, henvAgg,
      hfoldEq, hwOther, hexit⟩ := hstage
    have hms := StRel.mstoreWord (e := e) (b := e.block) (o := off) (val := wk)
      hrelCur he rfl (by omega) hwkLt
    obtain ⟨hrange, _, _, hle1, hrel1, hwr32⟩ := hms
    let st1 : Fe.Sonatina.H.State := hs.write (.at e.block off) (Fe.Sonatina.H.Val.int 256 wk).cells
    let G1 : W := { G with written := (e.block, off, off + 32) :: G.written }
    let w1 : World := { wCur with memory := writeWord wk wCur.memory (e.addr + off) }
    have hrel1 : StRel G1 s w1 st1 := by rw [show w1 = { wCur with memory := (Fe.Sem.natBytes wk 32).write 0 wCur.memory (e.addr + off) 32 } by simp [w1, writeWord_eq]]; exact hrel1
    have hwrNext : ∀ i < off + 32, Written G1 e.block i := by
      intro i hi
      by_cases hlt : i < off
      · obtain ⟨lo, hi', hm, h1, h2⟩ := hwrOff i hlt
        exact ⟨lo, hi', hle1.2.2.1 _ hm, h1, h2⟩
      · have := hwr32 (i - off) (by omega)
        rwa [show off + (i - off) = i by omega] at this
    have hfoldNext : foldMstoreWords w1.memory (w.memory.size + (off + 32)) remWords =
        foldMstoreWords (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
          (w.memory.size + 32) (bytesToBeWords bytes) := by
      rw [← hfoldEq]
      simp only [foldMstoreWords, w1, heAddr, Nat.add_assoc]
    have hw1Other : { w1 with memory := w.memory } = w := by
      cases wCur; cases w; simpa [w1] using hwOther
    have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
    have hstepEq : stepInst S.ctx I env hs (.base (.mstore (.var vOff) (.imm 256 wk) (.int 256))) =
        .ok [] st1 := by
      simp [stepInst, evalOp, henvOff, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.value,
        hmem256, Fe.Sonatina.H.Val.fits, hrange, st1]; exact hwkLt
    cases hrun with
    | exit hstep => rw [hstepEq] at hstep; cases hstep
    | ub hstep => rw [hstepEq] at hstep; cases hstep
    | alloca hi => cases hi
    | objAlloc hi => cases hi
    | malloc hi => cases hi
    | exhausted hi => cases hi
    | step hstep hbind =>
      rw [hstepEq] at hstep; cases hstep
      simp only [bindVals, List.length_nil, List.zip_nil_left] at hbind; cases hbind
      cases remWords with
      | nil =>
        cases tail with
        | cons _ _ => simp [matchLitWordStoresS] at hrestOk
        | nil =>
          have hoffEq : off + 32 = e.len := by simp at hoffFit; exact hoffFit
          have hw1Mem : w1.memory =
              foldMstoreWords (writeWord bytes.length (w.memory ++ ⟨Array.replicate e.len 0⟩) w.memory.size)
                (w.memory.size + 32) (bytesToBeWords bytes) := by
            simpa [foldMstoreWords] using hfoldNext
          exact .done (finish_dynStringLit hat hti hds htk hhex hvlt hencLt hinv0
            hG0 hle1 hObjs rfl hrel1 (hle1.2.1 e he) heAddr heLen hmemLt
            (fun i hi => hwrNext i (by omega))
            (by simpa [G1] using hspent) hag hrv henvAgg hw1Mem hw1Other hexit)
      | cons wNext wsNext =>
        obtain ⟨vOff2, restM, htailEq, hnOff2, hvOff2Ptr, hvOff2Agg, hrest2Ok⟩ := matchLitWordStoresS_cons hrestOk
        subst htailEq
        have hwNextLt : wNext < 2 ^ 256 := hremLt wNext List.mem_cons_self
        have hwsNextLt : ∀ w' ∈ wsNext, w' < 2 ^ 256 := fun w' hw' => hremLt w' (List.mem_cons_of_mem _ hw')
        have hfitNext : (off + 32) + 32 + wsNext.length * 32 = e.len := by simp at hoffFit; omega
        let dl' : HeadDynLit :=
          ⟨v, ty, hex, bytes, exitAbs,
            .addWord vPtr vAgg (off + 32) wNext vOff2 wsNext
              (⟨[], .base (.mstore (.var vOff2) (.imm 256 wNext) (.int 256))⟩ :: restM)⟩
        refine .cont dl' G1 env st1 hle1 rfl ?_ rfl
        refine ⟨stId, ti, fs, a0, G0, env0, e, w1, hst, hat, hti, hds, htk, hhex, hvlt, hencLt,
          hinv0, W.le_trans hG0 hle1, hObjs, hrel1, hle1.2.1 e he, heAddr, heLen, hmemLt,
          by simpa [G1] using hspent, hag, ?_⟩
        exact ⟨hrv, by omega, hfitNext, hwrNext, hwNextLt, hwsNextLt, by rw [hnOff2]; rfl, hvOff2Ptr, hvOff2Agg,
          ⟨rfl, rfl, hrest2Ok⟩, henvPtr, henvAgg, hfoldNext, hw1Other, hexit⟩

end Fe.Link2.DynString
