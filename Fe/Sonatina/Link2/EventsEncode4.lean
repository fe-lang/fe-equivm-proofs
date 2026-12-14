import Fe.Sonatina.Link2.EventsEncode3

/-!
# Link 2 M4: Payload Sizing, `allocation_len`, `encode_alloc`, and `encode_abi_payload` Soundness

- `dynamicPayloadSizeStaticN_sound`
- `tuplePayloadSize1_sound`
- `abiPayloadSize1_sound`
- `boundedMaxUsizeN_sound`
- `wordToUsizeN_sound`
- `allocationLenU_sound`
- `allocationLenN_sound`
- `enterEncodeAlloc`
- `encodeAlloc1_sound`
- `encodeAbiPayload1_sound`
-/

namespace Fe.Link2.Events


open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina.H Fe.Link2

@[simp] theorem setVal_pending' (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).pending = fr.pending := rfl
@[simp] theorem succ_pending' (fr : Frame) : fr.succ.pending = fr.pending := rfl
@[simp] theorem setVal_env_size' (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).env.size = fr.env.size := setVal_env_size fr v x
@[simp] theorem succ_env_size' (fr : Frame) : fr.succ.env.size = fr.env.size := rfl
@[simp] theorem frame0_body' (g : FuncId) (b : Body) (effs : Array (Nat × Ref)) (n : Nat) : (frame0 g b effs n).body = b := rfl
@[simp] theorem frame0_block' (g : FuncId) (b : Body) (effs : Array (Nat × Ref)) (n : Nat) : (frame0 g b effs n).block = b.entry := rfl
@[simp] theorem frame0_stmt' (g : FuncId) (b : Body) (effs : Array (Nat × Ref)) (n : Nat) : (frame0 g b effs n).stmt = 0 := rfl
@[simp] theorem frame0_env_size' (g : FuncId) (b : Body) (effs : Array (Nat × Ref)) (n : Nat) : (frame0 g b effs n).env.size = b.values.size := by simp [frame0]
theorem lt_2_256_of_32 : (32 : Nat) < 2 ^ 256 :=
  Nat.lt_trans (by decide : 32 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))

/-! ## Section 1: Payload size & allocation length helpers -/

/-- N-IR `core::abi::dynamic_payload_size<T>` for a static type (`IS_DYNAMIC == false`) returns `0`. -/
theorem dynamicPayloadSizeStaticN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId}
    {vN : Value} {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynamicPayloadSizeStaticNOk P gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[vN] #[] rest s w (.int 0) s w := by
  unfold dynamicPayloadSizeStaticNOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some body =>
    rw [hbN] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases hnb0 : body.blocks[0]? with
    | none => simp [hnb0] at hblks
    | some nb0 =>
      cases hnb2 : body.blocks[2]? with
      | none => simp [hnb0, hnb2] at hblks
      | some nb2 =>
        cases hnb3 : body.blocks[3]? with
        | none => simp [hnb0, hnb2, hnb3] at hblks
        | some nb3 =>
          rw [hnb0, hnb2, hnb3] at hblks; dsimp only at hblks
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨⟨⟨⟨⟨hpar0, hpar2⟩, hpar3⟩, hok0⟩, hok2⟩, hok3⟩ := hblks
          split at hok0; swap; · cases hok0
          rename_i sid0 vDyn cDyn cnd0 t0 e0 hss0 htm0
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok0
          obtain ⟨⟨⟨⟨hvDynlt, hcDyn⟩, hcnd0⟩, he0b⟩, he0e⟩ := hok0
          split at hok3; swap; · cases hok3
          rename_i sid3 vZ c0 nr3 hss3 htm3
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok3
          obtain ⟨⟨hvZlt, hc0⟩, hnr3⟩ := hok3
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
            exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
            exact hsb.1.1.1.1.1.1
          have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := vN) hbN hsb (fun _ _ h => by simp at h)
          let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 vN
          have hstmts0 : nb0.statements = #[⟨sid0, .define vDyn (.const cDyn)⟩] := by
            have := congrArg Array.mk hss0; simpa using this
          have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vDyn (.const cDyn)⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0, hstmts0], rfl⟩
          have hevDyn : (evalExpr P (specHost regionLen creations) fr0 (.const cDyn) :
              InterpM Fe.EVM.Env World (Value × Frame)) = pure (.bool false, fr0) := by
            unfold sconstBool? at hcDyn
            cases cDyn with
            | value cv =>
              cases cv with
              | bool _ bv => simp only [Option.some.injEq] at hcDyn; subst bv; rfl
              | _ => cases hcDyn
            | ref _ _ ov =>
              cases ov with
              | none => cases hcDyn
              | some cv =>
                cases cv with
                | bool _ bv => simp only [Option.some.injEq] at hcDyn; subst bv; rfl
                | _ => cases hcDyn
            | _ => cases hcDyn
          have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat0 hevDyn (by simp [fr0, frame0, hvDynlt])
          let fr01 := (fr0.setVal vDyn (.bool false)).succ
          have hbr0 : StepTo P (specHost regionLen creations) I ⟨fr01 :: rest⟩ s w ⟨(fr01.goto 2) :: rest⟩ s w := by
            have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr01) (blk := nb0) (blkT := nb2) (cond := cnd0) (thenT := t0) (elseT := e0) (bVal := false)
              (rest := rest) (s := s) (w := w) hfl
              (by simp [fr01, fr0, frame0, hentb, hnb0])
              (by simp [fr01, fr0, frame0, hstmts0])
              rfl htm0
              (by rw [hcnd0]; dsimp only [fr01]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hvDynlt])])
              (by simp [Array.isEmpty_iff.mp he0e])
              (by simp [fr01, fr0, frame0, he0b, hnb2]) hpar2
            simpa [he0b] using h
          let fr20 := fr01.goto 2
          have hnb2_steps : ∃ fr30 : Frame,
              Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ s w ⟨fr30 :: rest⟩ s w ∧
              fr30.body = body ∧ fr30.block = 3 ∧ fr30.stmt = 0 ∧
              fr30.work = [] ∧ fr30.borrows = #[] ∧ fr30.sessions = #[] ∧
              fr30.env.size = body.values.size := by
            split at hok2
            · rename_i sid20 vu1 sid21 vu2 fu gt2 hss2 htm2
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
              obtain ⟨⟨⟨⟨hvu1lt, hvu2lt⟩, hfu⟩, hgt2b⟩, hgt2e⟩ := hok2
              have hstmts2 : nb2.statements =
                  #[⟨sid20, .define vu1 (.const (.value .unit))⟩, ⟨sid21, .define vu2 (.forward fu)⟩] := by
                have := congrArg Array.mk hss2; simpa using this
              have hat20 : AtStmt fr20 nb2 ⟨sid20, .define vu1 (.const (.value .unit))⟩ :=
                ⟨hfl, by simp [fr20, fr01, fr0, frame0, hnb2], by simp [fr20, hstmts2], rfl⟩
              have hst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                (s := s) (w := w) hat20 (evalExpr_sconstUnit rfl) (by simp [fr20, fr01, fr0, frame0, hvu1lt])
              let fr21 := (fr20.setVal vu1 unitValue).succ
              have hat21 : AtStmt fr21 nb2 ⟨sid21, .define vu2 (.forward fu)⟩ :=
                ⟨hfl, by simp [fr21, fr20, fr01, fr0, frame0, hnb2], by simp [fr21, fr20, hstmts2], rfl⟩
              have hst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                (s := s) (w := w) (val := unitValue) hat21
                (by rw [hfu]; dsimp only [fr21]; rw [succ_env, setVal_env_self _ (by simp [fr20, fr01, fr0, frame0, hvu1lt])])
                (by simp [fr21, fr20, fr01, fr0, frame0, hvu2lt])
              let fr22 := (fr21.setVal vu2 unitValue).succ
              have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
              have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr22) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                (by simp [fr22, fr21, fr20, fr01, fr0, frame0, hnb2])
                (by simp [fr22, fr21, fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                (by simp [fr22, fr21, fr20, fr01, fr0, frame0, hnb3]) hpar3
              exact ⟨fr22.goto 3, .step hst20 (.step hst21 (.single hgt)),
                rfl, rfl, rfl, rfl, rfl, rfl, by simp [fr22, fr21, fr20, fr01, fr0, frame0]⟩
            · rename_i gt2 hss2 htm2
              simp only [Bool.and_eq_true, beq_iff_eq] at hok2
              obtain ⟨hgt2b, hgt2e⟩ := hok2
              have hstmts2 : nb2.statements = #[] := by
                have := congrArg Array.mk hss2; simpa using this
              have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
              have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr20) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                (by simp [fr20, fr01, fr0, frame0, hnb2])
                (by simp [fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                (by simp [fr20, fr01, fr0, frame0, hnb3]) hpar3
              exact ⟨fr20.goto 3, .single hgt, rfl, rfl, rfl, rfl, rfl, rfl, by simp [fr20, fr01, fr0, frame0]⟩
            · cases hok2
          obtain ⟨fr30, hsteps2, h30b, h30blk, h30st, h30w, h30br, h30se, h30sz⟩ := hnb2_steps
          have hstmts3 : nb3.statements = #[⟨sid3, .define vZ (.const c0)⟩] := by
            have := congrArg Array.mk hss3; simpa using this
          have hat3 : AtStmt fr30 nb3 ⟨sid3, .define vZ (.const c0)⟩ :=
            ⟨by rw [h30b]; exact hfl, by rw [h30b, h30blk]; exact hnb3, by rw [h30st, hstmts3]; rfl, h30w⟩
          have hst3 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat3 (sconstInt?_evalExpr (by decide) hc0) (by rw [h30sz]; exact hvZlt)
          let fr31 := (fr30.setVal vZ (.int 0)).succ
          refine ⟨fr0, s, w, fr31, hent0, .step hst0 (.step hbr0 (Steps.trans hsteps2 (.single hst3))), ?_⟩
          refine ⟨rfl, by simp [fr31, h30se], by simp [fr31, h30br],
            fun _ => by rw [applyFlags_eq (by simp [fr31, h30b, hfl]) _]; rfl,
            nb3, some nr3, by simp [fr31, h30b, h30blk, hnb3], by simp [fr31, h30st, hstmts3], htm3,
            by simp only [RetVal, hnr3]; dsimp only [fr31]; rw [succ_env, setVal_env_self _ (by rw [h30sz]; exact hvZlt)]⟩

/-- `<(T0,) as AbiSize>::payload_size` for a 1-field static-word tuple returns `32` on both U and N. -/
theorem tuplePayloadSize1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {objBlk cTup : Nat}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {s : InterpState} {w : World} {rest : List Frame}
    {expectedElem : Option Fe.Sonatina.Ty}
    (hok : tuplePayloadSizeOk P S.module gU gN 1 expectedElem = true)
    (hobj : ObjBlock st objBlk 32)
    (hwrObj : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hloadObj : ∀ ty, isWordOrStruct1U S.module ty = true →
      scalarValMatchesTy vU ty →
      st.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32))
    (hmatchU : ∀ tupP elemL, S.module.structs.lookup tupP = some [elemL] →
      isWordOrStruct1U S.module elemL = true →
      expectedElem.all (· == elemL) = true →
      scalarValMatchesTy vU elemL)
    (hcTup : s.cells[cTup]? = some (some (.agg #[vN])))
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [.int 256 32] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cTup [])] #[] rest s w (.int 32) s w := by
  unfold tuplePayloadSizeOk at hok
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at hok
  | some p =>
    rcases p with ⟨ps, b1⟩
    cases hbN : bodyOf P gN with
    | none => simp [hu, hbN] at hok
    | some body =>
      rw [hu, hbN] at hok
      rcases ps with _ | ⟨⟨v0, t0⟩, _ | _⟩ <;> try simp at hok
      cases t0 with | objRef t0' => ?_ | _ => simp at hok
      cases t0' with | struct sn0 => ?_ | _ => simp at hok
      dsimp only at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hrest⟩ := hok
      cases hvi0 : body.values[0]? with
      | none => simp [hvi0] at hcap0
      | some vi0 =>
        rw [hvi0] at hcap0; dsimp only at hcap0
        obtain ⟨ci0, sty0, si0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := isCapViewStruct_spec hcap0
        have hft0 : ∃ ft0, fts0[0]? = some ft0 := ⟨fts0[0]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
        obtain ⟨ft0, hft0⟩ := hft0
        cases h0 : body.blocks[0]? with
        | none => simp [h0] at hrest
        | some blk =>
          rw [h0] at hrest
          cases ht1 : b1.term with | base bt1 => ?_ | _ => simp [ht1] at hrest
          cases bt1 with | ret rvs => ?_ | _ => simp [ht1] at hrest
          rcases rvs with _ | ⟨rv, _ | _⟩ <;> try (simp [ht1] at hrest; done)
          cases rv with | var vSum' => ?_ | _ => simp [ht1] at hrest
          rw [ht1] at hrest
          generalize ha : (1 : Nat) = ar at hrest
          generalize hbd : b1.body = bd at hrest
          split at hrest; swap; · cases hrest
          rename_i vProj tProj tupP a0 vVal tVal elemL vProj' vDyn dynU vVal' vSum vDyn' vSum'' blk' htermEq hblkEq
          have hbe : blk' = blk := (Option.some.inj hblkEq).symm; subst blk'
          have hte : vSum'' = vSum' := by
            injection htermEq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4; exact h4.symm
          subst vSum''
          simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hvProj'⟩, hvVal'⟩, hvDyn'⟩, hvSum'⟩, hlkP⟩, helemL⟩, hexp⟩, hdynU⟩, hpar0⟩, hnb⟩ := hrest
          rcases ha0.symm with rfl; rcases hvProj'.symm with rfl; rcases hvVal'.symm with rfl; rcases hvDyn'.symm with rfl; rcases hvSum'.symm with rfl
          split at hnb; swap; · cases hnb
          rename_i sid0 v32 c32 sid1 vValN pl m1 sid2 vDynN sp2 dynN argsD effsD sid3 vSumN lA rA nr hss htm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv32lt, hvValNlt⟩, hvDynNlt⟩, hvSumNlt⟩, hv32n0⟩, hvValNn32⟩, hvDynNn32⟩,
            hc32⟩, hplB⟩, hplP⟩, hcaD⟩, hlA⟩, hrA⟩, hnr⟩, hv32Ty⟩, hdynN⟩ := hnb
          obtain ⟨ad0, rfl, rfl, had0⟩ := callArgsIs_1 hcaD
          -- U side
          obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
          have he0 := bindVals_empty_one hbind; subst he0
          obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
          rw [hbd] at hbo
          have hgep := gepOffset_field0_struct1 (word := st.word) hlkP helemL rfl
          have hstProj : stepInst S.ctx I (Std.TreeMap.insert ∅ v0 (.ptr objBlk 0)) st
              (.objProj (.struct tupP) (.var v0) [.imm 256 0]) = .ok [.ptr objBlk 0] st := by
            simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hgep]
          obtain ⟨env1, hbv1, hbo1⟩ := hbody_inst_ok hbo hstProj
          have he1 := bindVals_one_insert hbv1; subst he1
          obtain ⟨hszL, hhtL⟩ := isWordOrStruct1U_size_hType helemL
          have hrangeObj : st.range (.ptr objBlk 0) 32 = some (.at objBlk 0) := by
            obtain ⟨blkO, hblkO, _, hszO, _, _⟩ := hobj
            simp [Fe.Sonatina.H.State.range, hblkO, hszO]
          have hloadL := hloadObj elemL helemL (hmatchU tupP elemL hlkP helemL hexp)
          have hstLoad : stepInst S.ctx I ((Std.TreeMap.insert ∅ v0 (.ptr objBlk 0)).insert vProj (.ptr objBlk 0)) st
              (.objLoad elemL (.var vProj)) = .ok [vU] st := by
            simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hhtL, hszL, hrangeObj, hwrObj, hloadL]
          obtain ⟨env2, hbv2, hbo2⟩ := hbody_inst_ok hbo1 hstLoad
          have he2 := bindVals_one_insert hbv2; subst he2
          have hargsD : ([.var vVal] : List Fe.Sonatina.Operand).mapM
              (evalOp (((Std.TreeMap.insert ∅ v0 (.ptr objBlk 0)).insert vProj (.ptr objBlk 0)).insert vVal vU)) = some [vU] := by
            simp [evalOp]
          rcases hbody_call_step hbo2 hargsD with
            ⟨valsD, stD, env3, hcallD, hbv3, hbo3⟩ | ⟨outD, hcallD, _⟩
          swap
          · have hret := constZeroWordU_sound hdynU hcallD; cases hret
          have hoD := constZeroWordU_sound hdynU hcallD
          cases hoD
          have he3 := bindVals_one_insert hbv3; subst he3
          have hstAdd : stepInst S.ctx I
              ((((Std.TreeMap.insert ∅ v0 (.ptr objBlk 0)).insert vProj (.ptr objBlk 0)).insert vVal vU).insert vDyn (.int 256 0)) st
              (.base (.bin .add (.imm 256 32) (.var vDyn))) = .ok [.int 256 32] st := by
            have haddEq : Fe.Sonatina.wrap 256 32 = 32 := by
              simp [Fe.Sonatina.wrap]
            simp [stepInst, evalOp, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
              Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, haddEq]
          obtain ⟨env4, hbv4, hbo4⟩ := hbody_inst_ok hbo3 hstAdd
          have he4 := bindVals_one_insert hbv4; subst he4
          have hboEq := hbody_nil_eq hbo4; subst hboEq
          dsimp only at hcont
          have hretU : o = .ret [.int 256 32] st := by
            rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
            · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
            · rw [ht1] at ht'
              simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
              rcases ht' with ⟨rfl, rfl⟩; exact ho
            · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
          refine ⟨hretU, ?_⟩
          -- N side
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
            exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
            exact hsb.1.1.1.1.1.1
          have hvlt : 1 ≤ body.values.size := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
          have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ref (.cell cTup [])) hbN hsb (fun i _ hc => by
              simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hc
              subst hc; exact ⟨.cell cTup [], rfl⟩)
          let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cTup []))
          have hstmts : blk.statements =
              #[⟨sid0, .define v32 (.const c32)⟩,
                ⟨sid1, .define vValN (.load pl m1)⟩,
                ⟨sid2, .define vDynN (.call sp2 dynN #[ad0] #[])⟩,
                ⟨sid3, .define vSumN (.binary (.add .wrapping) lA rA)⟩] := by
            have := congrArg Array.mk hss; simpa using this
          have hat0 : AtStmt fr0 blk ⟨sid0, .define v32 (.const c32)⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
          have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc32) (by simp [fr0, frame0, hv32lt])
          let fr1 := (fr0.setVal v32 (.int 32)).succ
          have hplEq := place_cap_field_eq hplB hplP
          have hat1 : AtStmt fr1 blk ⟨sid1, .define vValN (.load ⟨.capabilityTarget 0, #[.field 0], pl.ty⟩ m1)⟩ := by
            rw [← hplEq]; exact ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
          have hfr1_0 : fr1.env[0]? = some (some (.ref (.cell cTup []))) := by
            dsimp only [fr1]; rw [succ_env, setVal_env_ne _ hv32n0]
            simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
          have hst1 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I)
            (c := cTup) (fv := vN) (rest := rest) (s := s) (w := w) hat1 hfr1_0
            (by simp [fr1, fr0, frame0, hvi0]) hci0 hck0 hcTup hsi0 hfts0 hft0 rfl
            (by simp [fr1, fr0, frame0, hvValNlt])
          let fr2 := (fr1.setVal vValN vN).succ
          have hat2 : AtStmt fr2 blk ⟨sid2, .define vDynN (.call sp2 dynN #[ad0] #[])⟩ :=
            ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts], rfl⟩
          have hargs2 : (#[ad0] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
              (pure #[vN] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hv : fr2.env[vValN]? = some (some vN) := by
              dsimp only [fr2]; rw [succ_env, setVal_env_self _ (by simp [fr1, fr0, frame0, hvValNlt])]
            simp [Frame.value, had0, hv]
          have hdynBodySome : (nBodyOf P dynN).isSome = true := by
            unfold dynamicPayloadSizeStaticNOk bodyOf at hdynN
            cases h : nBodyOf P dynN <;> simp [h] at hdynN ⊢
          have hst2 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
            (rest := rest) (s := s) (w := w) hat2 hargs2 hdynBodySome
            (by simp [fr2, fr1, fr0, frame0, hvDynNlt]) rfl
            (dynamicPayloadSizeStaticN_sound (regionLen := regionLen) (creations := creations)
              (rest := { fr2 with work := [], pending := some ⟨.define vDynN, #[]⟩ } :: rest) hdynN)
          let fr3 := (fr2.setVal vDynN (.int 0)).succ
          have hat3 : AtStmt fr3 blk ⟨sid3, .define vSumN (.binary (.add .wrapping) lA rA)⟩ :=
            ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], by simp [fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
          cases hvi32 : body.values[v32]? with
          | none => simp [hvi32] at hv32Ty
          | some vi32 =>
            rw [hvi32] at hv32Ty
            have hfr3_32 : fr3.env[v32]? = some (some (.int 32)) := by
              dsimp only [fr3, fr2]; rw [succ_env, setVal_env_ne _ hvDynNn32, succ_env, setVal_env_ne _ hvValNn32]
              dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hv32lt])]
            have hfr3_dyn : fr3.env[vDynN]? = some (some (.int 0)) := by
              dsimp only [fr3]; rw [succ_env, setVal_env_self _ (by simp [fr2, fr1, fr0, frame0, hvDynNlt])]
            have hst3 := step_define_add_wrapping (P := P) (host := specHost regionLen creations) (I := I)
              (rest := rest) (s := s) (w := w) (a := 32) (b := 0) hat3
              (by rw [hlA]; exact hfr3_32) (by rw [hrA]; exact hfr3_dyn)
              (by rw [hlA]; simp [fr3, fr2, fr1, fr0, frame0, hvi32]) hv32Ty (by decide)
              (by simp [fr3, fr2, fr1, fr0, frame0, hvSumNlt])
            let fr4 := (fr3.setVal vSumN (.int 32)).succ
            refine ⟨fr0, s, w, fr4, hent0, .step hst0 (Steps.trans hst1 (Steps.trans hst2 (.single (by simpa using hst3)))), ?_⟩
            refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
              by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
              by simp [fr4, fr3, fr2, fr1, fr0, frame0, hstmts], htm,
              by simp only [RetVal, hnr]; dsimp only [fr4]; rw [succ_env, setVal_env_self _ (by simp [fr3, fr2, fr1, fr0, frame0, hvSumNlt])]⟩

/-- `core::abi::abi_payload_size<(T0,)>`: 1-call wrapper to `tuplePayloadSize1_sound`. -/
theorem abiPayloadSize1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {objBlk cTup : Nat}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {s : InterpState} {w : World} {rest : List Frame}
    {expectedElem : Option Fe.Sonatina.Ty}
    (hok : abiPayloadSizeOk P S.module gU gN 1 expectedElem = true)
    (hobj : ObjBlock st objBlk 32)
    (hwrObj : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hloadObj : ∀ ty, isWordOrStruct1U S.module ty = true →
      scalarValMatchesTy vU ty →
      st.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32))
    (hmatchU : ∀ tupP elemL, S.module.structs.lookup tupP = some [elemL] →
      isWordOrStruct1U S.module elemL = true →
      expectedElem.all (· == elemL) = true →
      scalarValMatchesTy vU elemL)
    (hcTup : s.cells[cTup]? = some (some (.agg #[vN])))
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [.int 256 32] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cTup [])] #[] rest s w (.int 32) s w := by
  unfold abiPayloadSizeOk at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 b1 body hu hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vR psU a0 vR' blk hbd1 ht1 h0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨ha0, hvR'⟩, _⟩, hnb⟩ := hrest
  subst a0; subst vR'
  split at hnb; swap; · cases hnb
  rename_i sid0 v1 sp0 psN args1 effs1 nr hss htm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
  obtain ⟨⟨⟨hv1lt, hca1⟩, hnr⟩, hpsOk⟩ := hnb
  obtain ⟨a0', rfl, rfl, ha0'⟩ := callArgsIs_1 hca1
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  have he0 := bindVals_empty_one hbind; subst he0
  obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbd1] at hbo
  have hargs : ([.var v0] : List Fe.Sonatina.Operand).mapM (evalOp (Std.TreeMap.insert ∅ v0 (.ptr objBlk 0))) =
      some [.ptr objBlk 0] := by simp [evalOp]
  rcases hbody_call_step hbo hargs with
    ⟨valsC, stC, env1, hcallC, hbv1, hbo1⟩ | ⟨outC, hcallC, _⟩
  swap
  · have ⟨hret, _⟩ := tuplePayloadSize1_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := [])
      hpsOk hobj hwrObj hloadObj hmatchU hcTup hcallC
    cases hret
  have hpsRes := fun restP =>
    tuplePayloadSize1_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := restP)
      hpsOk hobj hwrObj hloadObj hmatchU hcTup hcallC
  obtain ⟨hoC, _⟩ := hpsRes []
  cases hoC
  have he1 := bindVals_one_insert hbv1; subst he1
  have hboEq := hbody_nil_eq hbo1; subst hboEq
  dsimp only at hcont
  have hretU : o = .ret [.int 256 32] st := by
    rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
    · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
    · rw [ht1] at ht'
      simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
      rcases ht' with ⟨rfl, rfl⟩; exact ho
    · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
  refine ⟨hretU, ?_⟩
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
    exact hsb.1.1.1.1.1.1
  have hvlt : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := .ref (.cell cTup [])) hbN hsb (fun i _ hc => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hc
      subst hc; exact ⟨.cell cTup [], rfl⟩)
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cTup []))
  have hstmts : blk.statements = #[⟨sid0, .define v1 (.call sp0 psN #[a0'] #[])⟩] := by
    have := congrArg Array.mk hss; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.call sp0 psN #[a0'] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargs0 : (#[a0'] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cTup [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ha0', fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hpsBodySome : (nBodyOf P psN).isSome = true := by
    unfold tuplePayloadSizeOk bodyOf at hpsOk
    cases hu' : uSingleBlock? S.module psU <;> cases h : nBodyOf P psN <;> simp [hu', h] at hpsOk ⊢
  have hst0 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat0 hargs0 hpsBodySome
    (by simp [fr0, frame0, hv1lt]) rfl
    ((hpsRes ({ fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)).2)
  let fr1 := (fr0.setVal v1 (.int 32)).succ
  refine ⟨fr0, s, w, fr1, hent0, hst0, ?_⟩
  refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
    by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], htm,
    by simp only [RetVal, hnr]; dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hv1lt])]⟩

/-- N-IR `<usize as Bounded>::max` returns `2^256 - 1`. -/
theorem boundedMaxUsizeN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : boundedMaxUsizeNOk P gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[] #[] rest s w (.int (2 ^ 256 - 1 : Nat)) s w := by
  unfold boundedMaxUsizeNOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some body =>
    rw [hbN] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk⟩ := hok
    cases h0 : body.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; dsimp only at hblk
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hnb⟩ := hblk
      split at hnb; swap; · cases hnb
      rename_i sid0 vZ c0 sid1 vM sp1 bnN argsM effsM nr hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
      obtain ⟨⟨⟨⟨⟨hvZlt, hvMlt⟩, hc0⟩, hcaM⟩, hnr⟩, hbn⟩ := hnb
      obtain ⟨am0, rfl, rfl, ham0⟩ := callArgsIs_1 hcaM
      cases hfn : P.funcs[bnN]? with
      | none => simp [hfn] at hbn
      | some fn =>
        rw [hfn] at hbn; dsimp only at hbn
        split at hbn; swap; · cases hbn
        rename_i ps res tyArgs hfk
        simp only [Bool.and_eq_true, beq_iff_eq] at hbn
        obtain ⟨⟨⟨hpsz, hp0S⟩, hp0I⟩, _⟩ := hbn
        have hpsEq : ps = #[ps[0]'(by omega)] := by
          apply Array.ext
          · simp [hpsz]
          · intro i hi1 _; have hi0 : i = 0 := by omega
            subst hi0; rfl
        have hp0S' : P.types[ps[0]'(by omega)]?.isSome = true := by
          simpa [Array.getElem!_eq_getD, Array.getD, show 0 < ps.size by omega] using hp0S
        have hp0I' : isIntTy P (unwrapViewTy P (ps[0]'(by omega))) 256 false = true := by
          simpa [Array.getElem!_eq_getD, Array.getD, show 0 < ps.size by omega] using hp0I
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
          exact hsb.1.1.1.1.1.1
        have hent0 := enterSimpleBody (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (n := 0) (capIdxs := []) (args := #[]) hbN hsb rfl (fun _ h _ => by omega)
        let fr0 := frame0 gN body #[] s.cells.size
        have hstmts : blk.statements =
            #[⟨sid0, .define vZ (.const c0)⟩, ⟨sid1, .define vM (.call sp1 bnN #[am0] #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid0, .define vZ (.const c0)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
          (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc0) (by simp [fr0, frame0, hvZlt])
        let fr1 := (fr0.setVal vZ (.int 0)).succ
        have hat1 : AtStmt fr1 blk ⟨sid1, .define vM (.call sp1 bnN #[am0] #[])⟩ :=
          ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
        have hargs1 : (#[am0] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
            (pure #[.int 0] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hv : fr1.env[vZ]? = some (some (.int 0)) := by
            dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hvZlt])]
          simp [Frame.value, ham0, hv]
        have hintBn : (intrinsic P (specHost regionLen creations) (.numeric (.unary .bitNot)) ps res tyArgs #[.int 0] :
            InterpM Fe.EVM.Env World Value) = pure (.int ((2 ^ 256 - 1 : Nat) : Int)) := by
          rw [hpsEq]
          have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations)
            (p0 := ps[0]'(by omega)) (v0 := .int 0) (by rintro ⟨_, h⟩; cases h) hp0S'
          obtain ⟨ti, hti, hkind⟩ := isIntTy_spec hp0I'
          cases ti; simp only at hkind; subst hkind
          have hbitNot : (Sem.IntTy.mk 256 false).bitNot 0 = ((2 ^ 256 - 1 : Nat) : Int) := by
            unfold Sem.IntTy.bitNot Sem.IntTy.wrap Sem.IntTy.ofPattern Sem.IntTy.pattern
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have h1 : ((-0 - 1 : Int) % ((2 ^ 256 : Nat) : Int)) = ((2 ^ 256 - 1 : Nat) : Int) := by
              have hp : (0 : Nat) < 2 ^ 256 := Nat.two_pow_pos 256
              omega
            rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos 256; omega)]
          unfold intrinsic
          have hszEq : (#[ps[0]'(by omega)] : Array TypeId).size = (#[Value.int 0] : Array Value).size := rfl
          have h0t : (#[unwrapViewTy P (ps[0]'(by omega))] : Array TypeId)[0]? = some (unwrapViewTy P (ps[0]'(by omega))) := rfl
          have hor : (some (unwrapViewTy P (ps[0]'(by omega))) <|> some res) = some (unwrapViewTy P (ps[0]'(by omega))) := rfl
          simp only [hszEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsc, pure_bind,
            h0t, hor, expectSome_some, unaryValue, intTyOf, intTy?, hti, hbitNot]
        have hst1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
            ⟨(fr1.setVal vM (.int (2 ^ 256 - 1 : Nat))).succ :: rest⟩ s w := by
          unfold StepTo; rw [step_atStmt P _ hat1]
          have hvMlt1 : vM < fr1.env.size := by simp [fr1, fr0, frame0, hvMlt]
          simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs1, hintBn,
            define_eq hvMlt1,
            next_eq (fr := fr1.setVal vM (.int (2 ^ 256 - 1 : Nat))) hat1.flags hat1.block hat1.stmt]
          rfl
        let fr2 := (fr1.setVal vM (.int (2 ^ 256 - 1 : Nat))).succ
        refine ⟨fr0, s, w, fr2, by simpa [fr0] using hent0, .step hst0 (.single hst1), ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
          by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts], htm,
          by simp only [RetVal, hnr]; dsimp only [fr2]; rw [succ_env, setVal_env_self _ (by simp [fr1, fr0, frame0, hvMlt])]⟩

/-- N-IR `core::num::word_to_usize`: bitcast `u256 → usize` returns `n` unchanged for `n < 2^256`. -/
theorem wordToUsizeN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId}
    {n : Nat} {s : InterpState} {w : World} {rest : List Frame}
    (hok : wordToUsizeNOk P gN = true) (hn : n < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold wordToUsizeNOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some body =>
    rw [hbN] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk⟩ := hok
    cases h0 : body.blocks[0]? with
    | none => simp [h0] at hblk
    | some blk =>
      rw [h0] at hblk; dsimp only at hblk
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hnb⟩ := hblk
      split at hnb; swap; · cases hnb
      rename_i sid0 v1 sp0 bcN args1 effs1 nr hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
      obtain ⟨⟨⟨hv1lt, hca1⟩, hnr⟩, hbc⟩ := hnb
      obtain ⟨a0', rfl, rfl, ha0'⟩ := callArgsIs_1 hca1
      cases hfn : P.funcs[bcN]? with
      | none => simp [hfn] at hbc
      | some fn =>
        rw [hfn] at hbc; dsimp only at hbc
        split at hbc; swap; · cases hbc
        rename_i ps res tyArgs hfk
        simp only [Bool.and_eq_true, beq_iff_eq] at hbc
        obtain ⟨⟨⟨hpsz, hp0S⟩, hp0I⟩, hresI⟩ := hbc
        have hpsEq : ps = #[ps[0]'(by omega)] := by
          apply Array.ext
          · simp [hpsz]
          · intro i hi1 _; have hi0 : i = 0 := by omega
            subst hi0; rfl
        have hp0S' : P.types[ps[0]'(by omega)]?.isSome = true := by
          simpa [Array.getElem!_eq_getD, Array.getD, show 0 < ps.size by omega] using hp0S
        have hp0I' : isIntTy P (unwrapViewTy P (ps[0]'(by omega))) 256 false = true := by
          simpa [Array.getElem!_eq_getD, Array.getD, show 0 < ps.size by omega] using hp0I
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
          exact hsb.1.1.1.1.1.1
        have hv0lt : 0 < body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
        have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .int n) hbN hsb (fun _ _ h => by simp at h)
        let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.int n)
        have hstmts : blk.statements = #[⟨sid0, .define v1 (.call sp0 bcN #[a0'] #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.call sp0 bcN #[a0'] #[])⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hargs0 : (#[a0'] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
            (pure #[.int n] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, ha0', fr0, Frame.setVal, frame0, hv0lt]
        have hintBc : (intrinsic P (specHost regionLen creations) .bitcast ps res tyArgs #[.int n] :
            InterpM Fe.EVM.Env World Value) = pure (.int n) := by
          rw [hpsEq]
          have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations)
            (p0 := ps[0]'(by omega)) (v0 := .int n) (by rintro ⟨_, h⟩; cases h) hp0S'
          obtain ⟨ti1, hti1, hkind1⟩ := isIntTy_spec hp0I'
          obtain ⟨ti2, hti2, hkind2⟩ := isIntTy_spec hresI
          have hwrap : (Sem.IntTy.mk 256 false).wrap (n : Int) = n := by
            unfold Sem.IntTy.wrap Sem.IntTy.ofPattern Sem.IntTy.pattern
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have h1 : ((n : Int) % ((2 ^ 256 : Nat) : Int)) = (n : Int) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn)
            rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hn]
          have hcastP : Fold.castP P (unwrapViewTy P (ps[0]'(by omega))) res (.int n) = some (.int n) := by
            simp [Fold.castP, Fold.castWrapP, hti1, hti2, hkind1, hkind2, oneField, fieldTys, hwrap]
          have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
          unfold intrinsic
          have hszEq : (#[ps[0]'(by omega)] : Array TypeId).size = (#[Value.int n] : Array Value).size := rfl
          have h0t : (#[unwrapViewTy P (ps[0]'(by omega))] : Array TypeId)[0]? = some (unwrapViewTy P (ps[0]'(by omega))) := rfl
          have h0v : (#[Value.int n] : Array Value)[0]? = some (Value.int n) := rfl
          have hor : (some (unwrapViewTy P (ps[0]'(by omega))) <|> some res) = some (unwrapViewTy P (ps[0]'(by omega))) := rfl
          simp only [hszEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsc, pure_bind,
            h0t, h0v, hor, expectSome_some, hcast]
        have hst0 := step_call_bitcast_define (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s) (w := w) hat0 hargs0 hfn hfk hintBc (by simp [fr0, frame0, hv1lt])
        let fr1 := (fr0.setVal v1 (.int n)).succ
        refine ⟨fr0, s, w, fr1, hent0, .single hst0, ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
          by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], htm,
          by simp only [RetVal, hnr]; dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hv1lt])]⟩

/-- U-IR `core::ptr::allocation_len` returns `n` unchanged for any `n < 2^256`. -/
theorem allocationLenU_sound {S : HSection} {I : ExecutionEnv} {gU : String}
    {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : allocationLenUOk S.module gU = true) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 n] st := by
  unfold allocationLenUOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 hu
  split at hok; swap; · cases hok
  rename_i vC a0 maxW vC' bPanic bOk hbd1 ht1
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨ha0, hmaxW⟩, hvC'⟩, hrest⟩ := hok
  subst a0; subst maxW; subst hvC'
  cases hfU : S.module.func? gU with
  | none => simp [hfU] at hrest
  | some fU =>
    rw [hfU] at hrest; dsimp only at hrest
    cases hbp : fU.block? bPanic with
    | none => simp [hbp] at hrest
    | some bp =>
      cases hbo : fU.block? bOk with
      | none => simp [hbp, hbo] at hrest
      | some bo =>
        rw [hbp, hbo] at hrest; dsimp only at hrest
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨⟨⟨_, _⟩, hphO⟩, hbdO⟩, htO⟩ := hrest
        split at htO; swap; · cases htO
        rename_i bW htOeq
        cases hbw : fU.block? bW with
        | none => simp [hbw] at htO
        | some bw =>
          rw [hbw] at htO; dsimp only at htO
          simp only [Bool.and_eq_true] at htO
          obtain ⟨hphW, hrestW⟩ := htO
          split at hrestW; swap; · cases hrestW
          rename_i vR wtuU a1 vR' hbdW htW
          simp only [Bool.and_eq_true, beq_iff_eq] at hrestW
          obtain ⟨⟨ha1, hvR'⟩, hwtuOk⟩ := hrestW
          subst a1; subst hvR'
          obtain ⟨fU', env0, hfU', _, hndB1, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
          rw [hfU] at hfU'; cases hfU'
          have he0 := bindVals_empty_one hbind; subst he0
          have hvC_ne0 : vC' ≠ v0 := by
            rw [hbd1] at hndB1
            simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndB1
            exact fun h => hndB1.1 (Or.inl h.symm)
          -- b1: cmp gt n (2^256 - 1) = 0 -> br bOk
          obtain ⟨bo1, hbo1, hcont1⟩ := hblocks_step_body hb1 hph1 hblks
          rw [hbd1] at hbo1
          have hng : ¬ (n > 2 ^ 256 - 1) := by omega
          have hstCmp : stepInst S.ctx I (Std.TreeMap.insert ∅ v0 (.int 256 n)) st
              (.base (.cmp .gt (.var v0) (.imm 256 (2 ^ 256 - 1)))) = .ok [.int 1 0] st := by
            have hcmp : Fe.Sonatina.CmpOp.eval .gt 256 n (2 ^ 256 - 1) = false := by
              simp only [Fe.Sonatina.CmpOp.eval, decide_eq_false_iff_not]; omega
            simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
              Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, hcmp,
              beq_self_eq_true, ↓reduceIte]
            rfl
          obtain ⟨env1, hbv1, hbo1'⟩ := hbody_inst_ok hbo1 hstCmp
          have he1 := bindVals_one_insert hbv1; subst he1
          have hbo1Eq := hbody_nil_eq hbo1'; subst hbo1Eq
          dsimp only at hcont1
          have hblksO : ExecBlocks S I fU ((Std.TreeMap.insert ∅ v0 (.int 256 n)).insert vC' (.int 1 0))
              (some b1.id) bOk st o := by
            rcases hcont1 with ⟨d, ht1', hnx⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
            · rw [ht1] at ht1'
              simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.State.word,
                Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, TRes.goto.injEq] at ht1'
              subst ht1'; exact hnx
            · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht1'
            · rw [ht1] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht1'
          -- bo: empty body, jump bW
          obtain ⟨boO, hboO, hcontO⟩ := hblocks_step_body hbo (List.isEmpty_iff.mp hphO) hblksO
          rw [List.isEmpty_iff.mp hbdO] at hboO
          have hboOEq := hbody_nil_eq hboO; subst hboOEq
          dsimp only at hcontO
          have hblksW : ExecBlocks S I fU ((Std.TreeMap.insert ∅ v0 (.int 256 n)).insert vC' (.int 1 0))
              (some bOk) bW st o := by
            rcases hcontO with ⟨d, ht', hnx⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
            · rw [htOeq] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnx
            · rw [htOeq] at ht'; simp [stepTerm] at ht'
            · rw [htOeq] at ht'; simp [stepTerm] at ht'
          -- bw: call wtuU [v0] -> n; ret n
          obtain ⟨boW, hboW, hcontW⟩ := hblocks_step_body hbw (List.isEmpty_iff.mp hphW) hblksW
          rw [hbdW] at hboW
          have hl0_W : ((Std.TreeMap.insert (∅ : HEnv) v0 (.int 256 n)).insert vC' (.int 1 0))[v0]? = some (.int 256 n) := by
            rw [insert_ne hvC_ne0, Std.TreeMap.getElem?_insert_self]
          have hargsW : ([.var v0] : List Fe.Sonatina.Operand).mapM
              (evalOp ((Std.TreeMap.insert (∅ : HEnv) v0 (.int 256 n)).insert vC' (.int 1 0))) = some [.int 256 n] := by
            simp only [List.mapM_cons, List.mapM_nil, evalOp, hl0_W, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
          rcases hbody_call_step hboW hargsW with
            ⟨valsW, stW, envW, hcallW, hbvW, hboW'⟩ | ⟨outW, hcallW, _⟩
          swap
          · have hret := idWordU_sound hwtuOk hcallW; cases hret
          have hoW := idWordU_sound hwtuOk hcallW
          cases hoW
          have heW := bindVals_one_insert hbvW; subst heW
          have hboWEq := hbody_nil_eq hboW'; subst hboWEq
          dsimp only at hcontW
          rcases hcontW with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
          · rw [htW] at ht'; simp [stepTerm, evalOp] at ht'
          · rw [htW] at ht'
            simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
              Option.pure_def, Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
            rcases ht' with ⟨rfl, rfl⟩; exact ho
          · rw [htW] at ht'; simp [stepTerm, evalOp] at ht'

/-- N-IR `core::ptr::allocation_len` returns `n` unchanged for any `n < 2^256`. -/
theorem allocationLenN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId}
    {n : Nat} {s : InterpState} {w : World} {rest : List Frame}
    (hok : allocationLenNOk P gN = true) (hn : n < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold allocationLenNOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some body =>
    rw [hbN] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases hnb0 : body.blocks[0]? with
    | none => simp [hnb0] at hblks
    | some nb0 =>
      cases hnb2 : body.blocks[2]? with
      | none => simp [hnb0, hnb2] at hblks
      | some nb2 =>
        cases hnb3 : body.blocks[3]? with
        | none => simp [hnb0, hnb2, hnb3] at hblks
        | some nb3 =>
          rw [hnb0, hnb2, hnb3] at hblks; dsimp only at hblks
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨⟨⟨⟨⟨hpar0, hpar2⟩, hpar3⟩, hok0⟩, hok2⟩, hok3⟩ := hblks
          split at hok0; swap; · cases hok0
          rename_i sid00 vF f0 sid01 vMax sp01 maxN argsM effsM sid02 vCast sc toTy sid03 vCmp lC rC cnd t0 eT hss0 htm0
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok0
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvFlt, hvMaxlt⟩, hvCastlt⟩, hvCmplt⟩, hvFn0⟩, hvMaxn0⟩, hvMaxnF⟩,
            hvCastn0⟩, hvCastnF⟩, hvCmpn0⟩, hcaM⟩, hf0⟩, hmaxOk⟩, hsc⟩, htoTy⟩, hviTypes⟩, hlC⟩, hrC⟩, hcnd⟩, heTb⟩, heTe⟩ := hok0
          obtain ⟨rfl, rfl⟩ := callArgsIs_0 hcaM
          split at hok3; swap; · cases hok3
          rename_i sid30 vW sp30 w2uN argsW effsW nr hss3 htm3
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok3
          obtain ⟨⟨⟨hvWlt, hcaW⟩, hnr⟩, hw2uOk⟩ := hok3
          obtain ⟨aw0, rfl, rfl, haw0⟩ := callArgsIs_1 hcaW
          cases hviF : body.values[vF]? with
          | none => simp [hviF] at hviTypes
          | some viF =>
            cases hviM : body.values[vMax]? with
            | none => simp [hviF, hviM] at hviTypes
            | some viM =>
              cases hviC : body.values[vCast]? with
              | none => simp [hviF, hviM, hviC] at hviTypes
              | some viC =>
                rw [hviF, hviM, hviC] at hviTypes; dsimp only at hviTypes
                simp only [Bool.and_eq_true] at hviTypes
                obtain ⟨⟨hviFI, hviMI⟩, hviCI⟩ := hviTypes
                have hfl : NoFlags body := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
                  exact simpleNoFlags_noFlags hsb.1.1.2
                have hentb : body.entry = 0 := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
                  exact hsb.1.1.1.1.1.1
                have hv0lt : 0 < body.values.size := by
                  unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
                have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                  (s := s) (w := w) (v0 := .int n) hbN hsb (fun _ _ h => by simp at h)
                let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.int n)
                have hstmts0 : nb0.statements =
                    #[⟨sid00, .define vF (.forward f0)⟩,
                      ⟨sid01, .define vMax (.call sp01 maxN #[] #[])⟩,
                      ⟨sid02, .define vCast (.scalarCast sc toTy)⟩,
                      ⟨sid03, .define vCmp (.binary (.comp .gt) lC rC)⟩] := by
                  have := congrArg Array.mk hss0; simpa using this
                have hat00 : AtStmt fr0 nb0 ⟨sid00, .define vF (.forward f0)⟩ :=
                  ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0, hstmts0], rfl⟩
                have hst00 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s) (w := w) (val := .int n) hat00
                  (by rw [hf0]; simp [fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, frame0, hvFlt])
                let fr01 := (fr0.setVal vF (.int n)).succ
                have hat01 : AtStmt fr01 nb0 ⟨sid01, .define vMax (.call sp01 maxN #[] #[])⟩ :=
                  ⟨hfl, by simp [fr01, fr0, frame0, hentb, hnb0], by simp [fr01, fr0, frame0, hstmts0], rfl⟩
                have hmaxBodySome : (nBodyOf P maxN).isSome = true := by
                  unfold boundedMaxUsizeNOk bodyOf at hmaxOk
                  cases h : nBodyOf P maxN <;> simp [h] at hmaxOk ⊢
                have hst01 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s) (w := w) hat01 (by simp) hmaxBodySome
                  (by simp [fr01, fr0, frame0, hvMaxlt]) rfl
                  (boundedMaxUsizeN_sound (regionLen := regionLen) (creations := creations)
                    (rest := { fr01 with work := [], pending := some ⟨.define vMax, #[]⟩ } :: rest) hmaxOk)
                let fr02 := (fr01.setVal vMax (.int (2 ^ 256 - 1 : Nat))).succ
                have hat02 : AtStmt fr02 nb0 ⟨sid02, .define vCast (.scalarCast sc toTy)⟩ :=
                  ⟨hfl, by simp [fr02, fr01, fr0, frame0, hentb, hnb0], by simp [fr02, fr01, fr0, frame0, hstmts0], rfl⟩
                have hwrapMax : (Sem.IntTy.mk 256 false).wrap ((2 ^ 256 - 1 : Nat) : Int) = (2 ^ 256 - 1 : Nat) := by decide
                have hst02 := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s) (w := w) (srcTy := viM.ty) (bits1 := 256) (sg1 := false)
                  (bits2 := 256) (sg2 := false) (a := (2 ^ 256 - 1 : Nat)) hat02
                  (by rw [hsc]; dsimp only [fr02]; rw [succ_env, setVal_env_self _ (by simp [fr01, fr0, frame0, hvMaxlt])])
                  (by rw [hsc]; simp [fr02, fr01, fr0, frame0, hviM]) hviMI htoTy (by simp [fr02, fr01, fr0, frame0, hvCastlt])
                rw [hwrapMax] at hst02
                let fr03 := (fr02.setVal vCast (.int (2 ^ 256 - 1 : Nat))).succ
                have hat03 : AtStmt fr03 nb0 ⟨sid03, .define vCmp (.binary (.comp .gt) lC rC)⟩ :=
                  ⟨hfl, by simp [fr03, fr02, fr01, fr0, frame0, hentb, hnb0], by simp [fr03, fr02, fr01, fr0, frame0, hstmts0], rfl⟩
                have hfr03_F : fr03.env[vF]? = some (some (.int n)) := by
                  dsimp only [fr03, fr02]; rw [succ_env, setVal_env_ne _ hvCastnF, succ_env, setVal_env_ne _ hvMaxnF]
                  dsimp only [fr01]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hvFlt])]
                have hfr03_C : fr03.env[vCast]? = some (some (.int (2 ^ 256 - 1 : Nat))) := by
                  dsimp only [fr03]; rw [succ_env, setVal_env_self _ (by simp [fr02, fr01, fr0, frame0, hvCastlt])]
                have hcmpFalse : decide (((n : Int)) > ((2 ^ 256 - 1 : Nat) : Int)) = false := by
                  simp only [decide_eq_false_iff_not]; omega
                have hst03 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s) (w := w) (cop := .gt) (a := n) (b := (2 ^ 256 - 1 : Nat)) hat03
                  (by rw [hlC]; exact hfr03_F) (by rw [hrC]; exact hfr03_C)
                  (by rw [hlC]; simp [fr03, fr02, fr01, fr0, frame0, hviF]) hviFI
                  (by simp [fr03, fr02, fr01, fr0, frame0, hvCmplt])
                dsimp only at hst03
                rw [hcmpFalse] at hst03
                let fr04 := (fr03.setVal vCmp (.bool false)).succ
                have hbr0 : StepTo P (specHost regionLen creations) I ⟨fr04 :: rest⟩ s w ⟨(fr04.goto 2) :: rest⟩ s w := by
                  have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                    (fr := fr04) (blk := nb0) (blkT := nb2) (cond := cnd) (thenT := t0) (elseT := eT) (bVal := false)
                    (rest := rest) (s := s) (w := w) hfl
                    (by simp [fr04, fr03, fr02, fr01, fr0, frame0, hentb, hnb0])
                    (by simp [fr04, fr03, fr02, fr01, fr0, frame0, hstmts0])
                    rfl htm0
                    (by rw [hcnd]; dsimp only [fr04]; rw [succ_env, setVal_env_self _ (by simp [fr03, fr02, fr01, fr0, frame0, hvCmplt])])
                    (by simp [Array.isEmpty_iff.mp heTe])
                    (by simp [fr04, fr03, fr02, fr01, fr0, frame0, heTb, hnb2]) hpar2
                  simpa [heTb] using h
                let fr20 := fr04.goto 2
                have hfr20_0 : fr20.env[0]? = some (some (.int n)) := by
                  dsimp only [fr20, fr04, fr03, fr02, fr01]
                  rw [goto_env, succ_env, setVal_env_ne _ hvCmpn0, succ_env, setVal_env_ne _ hvCastn0,
                    succ_env, setVal_env_ne _ hvMaxn0, succ_env, setVal_env_ne _ hvFn0]
                  simp [fr0, Frame.setVal, frame0, hv0lt]
                have hnb2_steps : ∃ fr30 : Frame,
                    Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ s w ⟨fr30 :: rest⟩ s w ∧
                    fr30.body = body ∧ fr30.block = 3 ∧ fr30.stmt = 0 ∧
                    fr30.work = [] ∧ fr30.pending = none ∧ fr30.borrows = #[] ∧ fr30.sessions = #[] ∧
                    fr30.env.size = body.values.size ∧ fr30.env[0]? = some (some (.int n)) := by
                  split at hok2
                  · rename_i sid20 vu1 sid21 vu2 fu gt2 hss2 htm2
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok2
                    obtain ⟨⟨⟨⟨⟨⟨hvu1lt, hvu2lt⟩, hvu1n0⟩, hvu2n0⟩, hfu⟩, hgt2b⟩, hgt2e⟩ := hok2
                    have hstmts2 : nb2.statements =
                        #[⟨sid20, .define vu1 (.const (.value .unit))⟩, ⟨sid21, .define vu2 (.forward fu)⟩] := by
                      have := congrArg Array.mk hss2; simpa using this
                    have hat20 : AtStmt fr20 nb2 ⟨sid20, .define vu1 (.const (.value .unit))⟩ :=
                      ⟨hfl, by simp [fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb2], by simp [fr20, hstmts2], rfl⟩
                    have hst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) hat20 (evalExpr_sconstUnit rfl) (by dsimp only [fr20, fr04, fr03, fr02, fr01, fr0]; simp only [goto_env, succ_env, setVal_env_size]; simp [frame0, hvu1lt])
                    let fr21 := (fr20.setVal vu1 unitValue).succ
                    have hat21 : AtStmt fr21 nb2 ⟨sid21, .define vu2 (.forward fu)⟩ :=
                      ⟨hfl, by simp [fr21, fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb2], by simp [fr21, fr20, hstmts2], rfl⟩
                    have hst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                      (s := s) (w := w) (val := unitValue) hat21
                      (by rw [hfu]; dsimp only [fr21]; rw [succ_env, setVal_env_self _ (by dsimp only [fr20, fr04, fr03, fr02, fr01, fr0]; simp only [goto_env, succ_env, setVal_env_size]; simp [frame0, hvu1lt])])
                      (by dsimp only [fr21, fr20, fr04, fr03, fr02, fr01, fr0]; simp only [goto_env, succ_env, setVal_env_size]; simp [frame0, hvu2lt])
                    let fr22 := (fr21.setVal vu2 unitValue).succ
                    have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                      cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                    have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                      (fr := fr22) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                      (by simp [fr22, fr21, fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb2])
                      (by simp [fr22, fr21, fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                      (by simp [fr22, fr21, fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb3]) hpar3
                    have h22sz : (fr22.goto 3).env.size = body.values.size := by
                      dsimp only [fr22, fr21, fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_env, succ_env, setVal_env_size]; simp [frame0]
                    have h22br : (fr22.goto 3).borrows = #[] := by
                      dsimp only [fr22, fr21, fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_borrows, succ_borrows, setVal_borrows]; rfl
                    have h22se : (fr22.goto 3).sessions = #[] := by
                      dsimp only [fr22, fr21, fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_sessions, succ_sessions, setVal_sessions]; rfl
                    exact ⟨fr22.goto 3, .step hst20 (.step hst21 (.single hgt)),
                      rfl, rfl, rfl, rfl, rfl, h22br, h22se, h22sz,
                      by dsimp only [fr22, fr21]; rw [goto_env, succ_env, setVal_env_ne _ hvu2n0, succ_env, setVal_env_ne _ hvu1n0]; exact hfr20_0⟩
                  · rename_i gt2 hss2 htm2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hok2
                    obtain ⟨hgt2b, hgt2e⟩ := hok2
                    have hstmts2 : nb2.statements = #[] := by
                      have := congrArg Array.mk hss2; simpa using this
                    have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                      cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                    have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                      (fr := fr20) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s) (w := w) hfl
                      (by simp [fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb2])
                      (by simp [fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                      (by simp [fr20, fr04, fr03, fr02, fr01, fr0, frame0, hnb3]) hpar3
                    have h20sz : (fr20.goto 3).env.size = body.values.size := by
                      dsimp only [fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_env, succ_env, setVal_env_size]; simp [frame0]
                    have h20br : (fr20.goto 3).borrows = #[] := by
                      dsimp only [fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_borrows, succ_borrows, setVal_borrows]; rfl
                    have h20se : (fr20.goto 3).sessions = #[] := by
                      dsimp only [fr20, fr04, fr03, fr02, fr01, fr0]
                      simp only [goto_sessions, succ_sessions, setVal_sessions]; rfl
                    exact ⟨fr20.goto 3, .single hgt, rfl, rfl, rfl, rfl, rfl, h20br, h20se, h20sz,
                      by rw [goto_env]; exact hfr20_0⟩
                  · cases hok2
                obtain ⟨fr30, hsteps2, h30b, h30blk, h30st, h30w, h30p, h30br, h30se, h30sz, h30_0⟩ := hnb2_steps
                have hstmts3 : nb3.statements = #[⟨sid30, .define vW (.call sp30 w2uN #[aw0] #[])⟩] := by
                  have := congrArg Array.mk hss3; simpa using this
                have hat30 : AtStmt fr30 nb3 ⟨sid30, .define vW (.call sp30 w2uN #[aw0] #[])⟩ :=
                  ⟨by rw [h30b]; exact hfl, by rw [h30b, h30blk]; exact hnb3, by rw [h30st, hstmts3]; rfl, h30w⟩
                have hargs30 : (#[aw0] : Array Fe.IR.Operand).mapM (fun o => fr30.value o.value) =
                    (pure #[.int n] : InterpM Fe.EVM.Env World (Array Value)) := by
                  simp [Frame.value, haw0, h30_0]
                have hw2uBodySome : (nBodyOf P w2uN).isSome = true := by
                  unfold wordToUsizeNOk bodyOf at hw2uOk
                  cases h : nBodyOf P w2uN <;> simp [h] at hw2uOk ⊢
                have hst30 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s) (w := w) hat30 hargs30 hw2uBodySome
                  (by rw [h30sz]; exact hvWlt) h30p
                  (wordToUsizeN_sound (regionLen := regionLen) (creations := creations)
                    (rest := { fr30 with work := [], pending := some ⟨.define vW, #[]⟩ } :: rest) hw2uOk hn)
                let fr31 := (fr30.setVal vW (.int n)).succ
                refine ⟨fr0, s, w, fr31, hent0,
                  .step hst00 (Steps.trans hst01 (.step hst02 (.step hst03 (.step hbr0 (Steps.trans hsteps2 hst30))))), ?_⟩
                refine ⟨rfl, by simp [fr31, h30se], by simp [fr31, h30br],
                  fun _ => by rw [applyFlags_eq (by simp [fr31, h30b, hfl]) _]; rfl,
                  nb3, some nr, by simp [fr31, h30b, h30blk, hnb3], by simp [fr31, h30st, hstmts3], htm3,
                  by simp only [RetVal, hnr]; dsimp only [fr31]; rw [succ_env, setVal_env_self _ (by rw [h30sz]; exact hvWlt)]⟩

/-! ## Section 2: `encode_alloc` and `encode_abi_payload` -/

/-- Entering `encode_alloc`: 1 input (`0 → root 0`), 3 local roots. -/
theorem enterEncodeAlloc {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 : Value} {s : InterpState} {w : World}
    {r0 rt1 rt2 : RootInfo} {i0 : Input}
    (hfn : bodyOf P fid = some b)
    (hp : b.paramCount = 1) (hroots : b.roots = #[r0, rt1, rt2])
    (hins : b.inputs = #[i0])
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true) (ht0 : i0.target = .root 0)
    (htyR0 : P.types[r0.ty]?.isSome = true) (hcR0 : capTy P r0.ty = false)
    (hr0 : (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr1 : (match rt1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr2 : (match rt2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hfl : NoFlags b)
    (hnr0 : ¬∃ r, v0 = .ref r) :
    let s1 : InterpState :=
      { s with cells := ((s.cells.push (some v0)).push none).push none,
               tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
    let fr0 : Frame := frame0 fid b #[] s.cells.size
    EnterOk P host I fid #[v0] #[] s w fr0 s1 w := by
  intro s1 fr0
  have hnb := hfn
  unfold bodyOf nBodyOf at hnb
  cases hfunc : P.funcs[fid]? with
  | none => simp [hfunc] at hnb
  | some func =>
    rw [hfunc] at hnb
    cases hfk : func.kind with
    | body owner proj dimpl res body' =>
      simp [hfk] at hnb; subst body'
      have hbrL : b.roots.toList = [r0, rt1, rt2] := by rw [hroots]
      have hfrInit :
          Frame.mk fid b b.entry 0 (Array.replicate b.values.size none)
            #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])]
            #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) =
          fr0 := by
        have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell s.cells.size []) := by
          cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr0; cases hr0)
        have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
          cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr1; cases hr1)
        have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
          cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr2; cases hr2)
        simp [fr0, frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
      have hflEq : (fr0.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure fr0 :=
        applyFlags_eq (fr := fr0) hfl _
      have hmat0 : (materialize P r0.ty v0 : InterpM Fe.EVM.Env World Value) = pure v0 :=
        materialize_nonCap htyR0 hcR0
      have hfr0_roots : fr0.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] :=
        congrArg Frame.roots hfrInit.symm
      have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by rw [hfr0_roots]; rfl
      have hcellEq :
          (((s.cells.push none).push none).push none).setIfInBounds s.cells.size (some v0) =
          ((s.cells.push (some v0)).push none).push none := by
        apply Array.ext
        · simp
        · intro k hk1 hk2
          rw [Array.getElem_setIfInBounds (by simp at hk1 ⊢; exact hk1)]
          by_cases hke : k = s.cells.size
          · subst hke; simp only [↓reduceIte]
            rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
          · simp only [Ne.symm hke, ↓reduceIte]
            by_cases hlt : k < s.cells.size
            · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt (by simp; omega),
                Array.getElem_push_lt hlt,
                Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt (by simp; omega),
                Array.getElem_push_lt hlt]
            · by_cases h1 : k = s.cells.size + 1
              · subst h1
                have hlt1 : s.cells.size + 1 < ((s.cells.push none).push none).size := by simp
                have hlt2 : s.cells.size + 1 < ((s.cells.push (some v0)).push none).size := by simp
                have he1 : (s.cells.push none).size = s.cells.size + 1 := by simp
                have he2 : (s.cells.push (some v0)).size = s.cells.size + 1 := by simp
                rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt2]
                simp [Array.getElem_push, he1, he2]
              · have h2 : k = s.cells.size + 2 := by simp at hk1; omega
                subst h2
                have he1 : ((s.cells.push none).push none).size = s.cells.size + 2 := by simp
                have he2 : ((s.cells.push (some v0)).push none).size = s.cells.size + 2 := by simp
                simp [Array.getElem_push, he1, he2]
      have hwc : (writeCell s.cells.size [] v0 : InterpM Fe.EVM.Env World Unit).run
          { s with cells := ((s.cells.push none).push none).push none,
                   tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty } =
          pure ((), s1) := by
        have hltC : s.cells.size < (((s.cells.push none).push none).push none).size := by simp; omega
        have hgetC : (((s.cells.push none).push none).push none)[s.cells.size]'hltC = none := by
          rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        have hsetC : (((s.cells.push none).push none).push none).set s.cells.size (some v0) hltC =
            ((s.cells.push (some v0)).push none).push none := by
          have h := hcellEq; rw [Array.setIfInBounds, dite_eq_left hltC] at h; exact h
        have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run st = pure (st, st) := fun _ => rfl
        have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Fe.EVM.Env World Unit).run st = pure ((), st') := fun _ _ => rfl
        simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hltC, ↓reduceDIte, hgetC,
          List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC, s1]
      cases hi0k : i0.input with
      | effect _ => rw [hi0k] at hi0; cases hi0
      | param k0 sp0 sc0 =>
        rw [hi0k] at hi0
        have hk0Eq : k0 = 0 ∧ sc0 = false := by
          cases k0 with | zero => cases sc0 <;> simp at hi0 ⊢ | succ _ => cases hi0
        obtain ⟨rfl, rfl⟩ := hk0Eq
        have hg0 : (#[v0] : Array Value)[0]? = some v0 := rfl
        have hsz1 : (#[v0] : Array Value).size = 1 := rfl
        have hmap3 : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
            (#[r0, rt1, rt2].mapM f) = (do let a ← f r0; let b ← f rt1; let c ← f rt2; pure #[a, b, c]) := by
          intro f; simp [Array.mapM_eq_mapM_toList]
        have hfold1 : ∀ (f : Frame → Input → InterpM Fe.EVM.Env World Frame) (fr : Frame),
            (#[i0].foldlM f fr) = f fr i0 := by
          intro f fr; simp
        have hncRun : ∀ (ty : TypeId) (st : InterpState),
            ((some <$> (Ref.cell · []) <$> newCell ty none : InterpM Fe.EVM.Env World (Option Ref)).run st) =
            pure (some (.cell st.cells.size []), { st with cells := st.cells.push none, tys := st.tys.push ty }) := by
          intro ty st; rfl
        have hk0 : (∃ nm, r0.kind = .localSlot nm) ∨ (∃ pm, r0.kind = .paramPlace pm) := by
          cases h : r0.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [h] at hr0; cases hr0)
        have hk1 : (∃ nm, rt1.kind = .localSlot nm) ∨ (∃ pm, rt1.kind = .paramPlace pm) := by
          cases h : rt1.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [h] at hr1; cases hr1)
        have hk2 : (∃ nm, rt2.kind = .localSlot nm) ∨ (∃ pm, rt2.kind = .paramPlace pm) := by
          cases h : rt2.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [h] at hr2; cases hr2)
        have hrt0_arr : (#[r0, rt1, rt2] : Array RootInfo)[0]? = some r0 := rfl
        let stepFn : Frame → Input → InterpM Fe.EVM.Env World Frame := fun fr input => do
          let ty ← match input.target with
            | .value v => fr.valueTy v
            | .root r => (·.ty) <$> expectSome "root" #[r0, rt1, rt2][r]?
          let v ← match input.input with
            | .param index _ sessionCopy => do
              let arg ← expectSome s!"{func.name}: no argument {index}" #[v0][index]?
              match arg, sessionCopy with
              | .ref (.host .code ..), _ | .ref (.host .calldata ..), _ => pure arg
              | .ref r, true => do
                let .capability _ target := (← typeInfo P ty).kind | malformed "session copy of no view"
                pure (.ref (.cell (← newCell target (some (← loadRef P host r target))) []))
              | arg, _ => pure arg
            | .effect provider =>
              loadRef P host (← expectSome s!"{func.name}: no effect argument for provider {provider}"
                (((#[] : Array (Nat × Ref)).find? (·.1 == provider)).map (·.2))) ty
          match input.target with
          | .value value => fr.define value (← materialize P ty v)
          | .root root => do
            let some (some (Ref.cell cell [])) := fr.roots[root]? | malformed "input root with no cell"
            writeCell cell [] (← materialize P ty v)
            pure fr
        have hs0 : stepFn fr0 i0 = (do writeCell s.cells.size [] v0; pure fr0) := by
          dsimp only [stepFn]; simp only [ht0, hi0k, hrt0_arr, hg0, expectSome_some, map_pure, pure_bind, hfr0_r0]
          cases hv0c : v0 with
          | ref r => exact False.elim (hnr0 ⟨r, hv0c⟩)
          | _ => rw [hv0c] at hmat0; simp only [hmat0, pure_bind]
        unfold EnterOk
        simp only [Fe.Sem.enter, hfunc, hfk, expectSome_some, pure_bind, hp, hsz1,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, hins]
        rw [hmap3]
        rcases hk0 with ⟨_, h0k⟩ | ⟨_, h0k⟩ <;>
        rcases hk1 with ⟨_, h1k⟩ | ⟨_, h1k⟩ <;>
        rcases hk2 with ⟨_, h2k⟩ | ⟨_, h2k⟩ <;>
        (simp only [h0k, h1k, h2k, StateT.run_bind, hncRun, Array.size_push, pure_bind, StateT.run_pure,
          hfrInit, hflEq]
         change ((#[i0].foldlM stepFn fr0).run _).run.exec I w = _
         rw [hfold1, hs0]
         simp only [StateT.run_bind, hwc, StateT.run_pure, pure_bind, ExceptT.run_pure, Fe.M.exec_pure])
    | _ => simp [hfk] at hnb

/-- Helper: `ObjBlock`, `cellsAt`, and `loadTy` for plain-byte 32-byte scalar/struct1 objects
    are preserved whenever `st'.blocks[objBlk]? = st.blocks[objBlk]?`. -/
theorem objBlock_of_blocks_eq {U : HModule} {st st' : Fe.Sonatina.H.State} {objBlk : Nat}
    (hb : st'.blocks[objBlk]? = st.blocks[objBlk]?)
    (hplain : ∀ c ∈ st.cellsAt objBlk 0 32, ∃ byte, c = .byte byte) :
    (ObjBlock st objBlk 32 → ObjBlock st' objBlk 32) ∧
    st'.cellsAt objBlk 0 32 = st.cellsAt objBlk 0 32 ∧
    (∀ ty, isWordOrStruct1U U ty = true →
      st'.loadTy U.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty =
      st.loadTy U.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty) := by
  have hcells : st'.cellsAt objBlk 0 32 = st.cellsAt objBlk 0 32 := by
    simp [Fe.Sonatina.H.State.cellsAt, hb]
  have hobj : ObjBlock st objBlk 32 → ObjBlock st' objBlk 32 := by
    rintro ⟨blk, hblk, hkind, hsz, hbytes, haddr⟩
    exact ⟨blk, by rw [hb]; exact hblk, hkind, hsz, hbytes, haddr⟩
  have hmapM : (st.cellsAt objBlk 0 32).mapM (MByte.val? st'.addrOf) =
      (st.cellsAt objBlk 0 32).mapM (MByte.val? st.addrOf) := by
    have hgen : ∀ (cs : List MByte), (∀ c ∈ cs, ∃ byte, c = .byte byte) →
        cs.mapM (MByte.val? st'.addrOf) = cs.mapM (MByte.val? st.addrOf) := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c tl ih =>
        obtain ⟨byte, rfl⟩ := hcs c (by simp)
        simp only [List.mapM_cons, MByte.val?, ih (fun x hx => hcs x (by simp [hx]))]
    exact hgen _ hplain
  have hloadInt : ∀ bits, st'.load objBlk 0 (.int bits) = st.load objBlk 0 (.int bits) := by
    intro bits
    simp only [Fe.Sonatina.H.State.load, hcells, hmapM]
  have hload : ∀ ty, isWordOrStruct1U U ty = true →
      st'.loadTy U.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty =
      st.loadTy U.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty := by
    intro ty hty
    cases ty with
    | int bits =>
      simp only [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.State.loadTy, hloadInt]
    | struct sn =>
      unfold isWordOrStruct1U at hty
      cases hlk : U.structs.lookup sn with
      | none => simp [hlk] at hty
      | some fs =>
        rcases fs with _ | ⟨ft, _ | _⟩ <;> try (simp [hlk] at hty; done)
        cases ft with
        | int b =>
          simp only [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.State.loadTy, Fe.Sonatina.Ty.fieldTys, hlk,
            Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Nat.add_zero, hloadInt]
        | _ => simp [hlk] at hty
    | _ => simp [isWordOrStruct1U] at hty
  exact ⟨hobj, hcells, hload⟩

/-- Plain-byte property of `tempTuple1_store`: writing `.agg [vU]` (scalar or 1-field u256 struct)
    at offset 0 of a 32-byte `ObjBlock` yields 32 plain `MByte.byte` cells. -/
theorem tempTuple1_plain_bytes {st : Fe.Sonatina.H.State} {objBlk : Nat}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {word : Nat}
    (hobj : ObjBlock st objBlk 32) (hsc : ScalarEncVal vU vN word) :
    ∀ c ∈ (st.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [vU]).cells).cellsAt objBlk 0 32,
      ∃ byte, c = .byte byte := by
  obtain ⟨blk, hblk, _, _, hbytes, _⟩ := hobj
  have hcells_eq : (Fe.Sonatina.H.Val.agg [vU]).cells = vU.cells := by
    simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
  have hcells_plain : ∀ c ∈ vU.cells, ∃ byte, c = .byte byte := by
    intro c hc
    cases hsc with
    | u256 _ =>
      simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
      obtain ⟨b, _, rfl⟩ := hc; exact ⟨b, rfl⟩
    | uint _ _ _ =>
      simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
      obtain ⟨b, _, rfl⟩ := hc; exact ⟨b, rfl⟩
    | bool _ =>
      simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
      obtain ⟨b, _, rfl⟩ := hc; exact ⟨b, rfl⟩
    | struct1 _ =>
      simp only [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll, List.append_nil, List.mem_map] at hc
      obtain ⟨b, _, rfl⟩ := hc; exact ⟨b, rfl⟩
  have hcells_len : vU.cells.length = 32 := by
    cases hsc with
    | u256 _ => exact Fe.Sonatina.H.cells_length _ rfl
    | uint _ _ _ => exact Fe.Sonatina.H.cells_length _ rfl
    | bool _ => exact Fe.Sonatina.H.cells_length _ rfl
    | struct1 _ =>
      have : (Fe.Sonatina.H.Val.agg [.int 256 word]).cells = (Fe.Sonatina.H.Val.int 256 word).cells := by
        simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
      rw [this]; exact Fe.Sonatina.H.cells_length _ rfl
  intro c hc
  rw [hcells_eq] at hc
  have hltB : objBlk < (st.write (.at objBlk 0) vU.cells).blocks.size := by
    rw [Fe.Sonatina.H.write_blocks_size]
    exact (Array.getElem?_eq_some_iff.mp hblk).1
  rw [Fe.Sonatina.H.cellsAt_eq hltB] at hc
  obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hc
  have hi : i < 32 := List.mem_range.mp hi_mem
  have hltS : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hblkEq : st.blocks[objBlk]'hltS = blk := (Array.getElem?_eq_some_iff.mp hblk).2
  have hcw := Fe.Sonatina.H.cell_write st objBlk 0 vU.cells objBlk i hltS
    (by rw [hblkEq, hbytes]; omega)
  simp only [↓reduceIte, Nat.zero_le, true_and, Nat.sub_zero,
    List.getElem?_eq_getElem (by omega : i < vU.cells.length), Option.getD_some] at hcw
  rw [Nat.zero_add, hcw]
  exact hcells_plain _ (List.getElem_mem _)

/-- Extract `memBufPtrOk` + `capTy` view-struct info from `memBufferPtrOk`. -/
theorem memBufferPtrOk_spec {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (hok : memBufferPtrOk P U gU gN = true) :
    Fe.Link2.memBufPtrOk P U gU gN = true ∧
    ∃ (capTy sty : TypeId) (cinfo sinfo : TypeInfo) (sfields : Array FieldInfo) (fi : FieldInfo),
      (∀ b, nBodyOf P gN = some b → b.values[0]?.map (·.ty) = some capTy) ∧
      P.types[capTy]? = some cinfo ∧ cinfo.kind = .capability .view sty ∧
      P.types[sty]? = some sinfo ∧ sinfo.kind = .struct sfields ∧ sfields[0]? = some fi := by
  unfold memBufferPtrOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hmb, hty⟩ := hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hty
  | some body =>
    rw [hbN] at hty; dsimp only at hty
    cases hvi : body.values[0]? with
    | none => simp [hvi] at hty
    | some vi =>
      rw [hvi] at hty; dsimp only at hty
      cases hci : P.types[vi.ty]? with
      | none => simp [hci] at hty
      | some ci =>
        rw [hci] at hty; dsimp only at hty
        cases hck : ci.kind with
        | capability acc sty =>
          cases acc with
          | view =>
            rw [hck] at hty; dsimp only at hty
            cases hsi : P.types[sty]? with
            | none => simp [hsi] at hty
            | some si =>
              rw [hsi] at hty; dsimp only at hty
              cases hsk : si.kind with
              | struct fs =>
                rw [hsk] at hty; simp only [decide_eq_true_eq] at hty
                refine ⟨hmb, vi.ty, sty, ci, si, fs, fs[0]'(by omega), ?_, hci, hck, hsi, hsk,
                  Array.getElem?_eq_getElem (by omega)⟩
                intro b hb
                have hbe : body = b := by
                  change nBodyOf P gN = some body at hbN; rw [hbN] at hb; exact Option.some.inj hb
                subst hbe; simp [hvi]
              | _ => simp [hsk] at hty
          | _ => simp [hck] at hty
        | _ => simp [hck] at hty

private theorem ea_stepVal_meta {fr fr' : Frame} {b : Body} {k : Nat} {v : ValueId} {val : Value}
    {r0 r1 r2 : Option Ref}
    (h : fr' = (fr.setVal v val).succ)
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k) (hp : fr.pending = none)
    (hsz : fr.env.size = b.values.size)
    (hr : fr.roots = #[r0, r1, r2]) (hbr : fr.borrows = #[]) (hse : fr.sessions = #[])
    (hrsz : b.roots.size = 3)
    (hloc : ∀ i (hi : i < b.roots.size),
      (match b.roots[i].kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k + 1 ∧ fr'.work = [] ∧ fr'.pending = none ∧
    fr'.env.size = b.values.size ∧ fr'.roots = #[r0, r1, r2] ∧
    fr'.borrows = #[] ∧ fr'.sessions = #[] := by
  subst h
  exact ⟨hb, hblk, by simp [hst], rfl, hp, by simp [hsz],
    by rw [succ_roots, setVal_roots_local (by rw [hr, hb, hrsz]; rfl) (by rw [hb]; exact hloc)]; exact hr,
    by simp [hbr], by simp [hse]⟩

private theorem ea_stepSucc_meta {fr fr' : Frame} {b : Body} {k : Nat}
    {r0 r1 r2 : Option Ref}
    (h : fr' = fr.succ)
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k) (hp : fr.pending = none)
    (hsz : fr.env.size = b.values.size)
    (hr : fr.roots = #[r0, r1, r2]) (hbr : fr.borrows = #[]) (hse : fr.sessions = #[]) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k + 1 ∧ fr'.work = [] ∧ fr'.pending = none ∧
    fr'.env.size = b.values.size ∧ fr'.roots = #[r0, r1, r2] ∧
    fr'.borrows = #[] ∧ fr'.sessions = #[] := by
  subst h
  exact ⟨hb, hblk, by simp [hst], rfl, hp, by simp [hsz], hr, by simp [hbr], by simp [hse]⟩

private theorem hbody_objAlloc_step {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {ty : Fe.Sonatina.Ty} {rest : List HStmt}
    {st : Fe.Sonatina.H.State} {bo : BOut} {n : Nat}
    (h : ExecBody S I env ({ dsts := dsts, inst := .objAlloc ty } :: rest) st bo)
    (hsz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n) :
    ∃ (addr : Nat) (fresh : List UInt8) (env' : HEnv),
      Fe.Sonatina.H.AddrOk addr n ∧ fresh.length = n ∧
      bindVals S.module.structs env dsts [.ptr st.blocks.size 0] = some env' ∧
      ExecBody S I env' rest (st.allocObj n addr fresh) bo := by
  cases h with
  | objAlloc hinst hsz' ha hf hbv hr =>
    cases hinst; rw [hsz] at hsz'; cases hsz'
    exact ⟨_, _, _, ha, hf, hbv, hr⟩
  | step hstep _ _ => simp [stepInst] at hstep
  | exit hstep => simp [stepInst] at hstep
  | ub hstep => simp [stepInst] at hstep
  | alloca hinst _ _ _ _ _ => cases hinst
  | malloc hinst _ _ _ _ _ _ _ => cases hinst
  | exhausted hinst _ _ _ => cases hinst
  | call hinst _ _ _ _ => cases hinst
  | callHalt hinst _ _ => cases hinst

private theorem placeBase_eq_root {b : PlaceBase} {k : Nat} (h : (b == .root k) = true) : b = .root k := by
  cases b with
  | root r => simp only [BEq.beq] at h; rw [beq_iff_eq.mp h]
  | _ => cases h

private theorem fout_ret_inj {a c : List Fe.Sonatina.H.Val} {b d : Fe.Sonatina.H.State}
    (h : FOut.ret a b = FOut.ret c d) : a = c ∧ b = d := by
  cases h; exact ⟨rfl, rfl⟩

private def BOutCont (S : HSection) (I : ExecutionEnv) (fU : HFunc) (term : HTerm) (bid : Nat) (o : FOut) : BOut → Prop
  | BOut.cont env₂ st₂ =>
    (∃ d, stepTerm I env₂ st₂ term = TRes.goto d ∧ ExecBlocks S I fU env₂ (some bid) d st₂ o) ∨
    (∃ vals, stepTerm I env₂ st₂ term = TRes.ret vals ∧ o = FOut.ret vals st₂) ∨
    (∃ out, stepTerm I env₂ st₂ term = TRes.halt out ∧ o = FOut.halt out)
  | BOut.halt out => o = FOut.halt out

private theorem encodeAlloc1_tail {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {fU : HFunc} {b1 : HBlock} {body : Fe.IR.Body} {blk : Fe.IR.Block}
    {G G1 : W} {s s1 : InterpState} {w1 : World} {st2 st3' : Fe.Sonatina.H.State} {o : FOut} {bo1 : BOut}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {word : Nat} {elemTy : Fe.Sonatina.Ty}
    {b objBlk c0 c1 c2 bid1 : Nat} {e : HeapEntry} {rest : List Frame}
    {vObj vSz vBuf vPtr vFrm : Nat} {snFrm : String}
    {mbPtrU frpU encU : String} {mbPtrN frpN encN : FuncId}
    {rt0 rt1 rt2 : Fe.IR.RootInfo}
    {sid0 sid1 sid2 sid3 sid4 sid5 sid6 sidD sid8 sid9 sid10 sid11 sid12 sid13 sid14 sid15 : Nat}
    {vM0 vSzN vSzF vAlN vBN vBF vM1 vPN vFN vM0' vM2 vEnc vRet vdB : ValueId}
    {sp1 sp3 sp4 sp9 sp10 sp14 : String} {apsN alenN mbNewN : FuncId}
    {aSz0 aAl0 aB0 aP0 aF0 aF1 aE0 aE1 fSz fB svB svF nr : Fe.IR.Operand}
    {plR0 plR1 plR1' plR2 plR0' plR2' plRet : Fe.IR.Place} {m15 : Fe.IR.ReadMode}
    {fr5 : Frame} {envB3 : HEnv}
    (hsc : ScalarEncVal vU vN word)
    (heG1 : e ∈ G1.heap) (hbe : e.block = b) (helen : e.len = 32)
    (hG1objs : G1.objs = G.objs) (hG1froz : G1.frozen = G.frozen)
    (hobjs_lt : ∀ eo ∈ G.objs, eo.cell < s.cells.size)
    (hc0 : c0 = s.cells.size) (hc1 : c1 = s.cells.size + 1) (hc2 : c2 = s.cells.size + 2)
    (hs1_sz : s1.cells.size = s.cells.size + 3)
    (hs1_c0 : s1.cells[c0]? = some (some (.agg #[vN])))
    (_hs1_c1 : s1.cells[c1]? = some none) (_hs1_c2 : s1.cells[c2]? = some none)
    (hkeep1 : CellsKeep s.cells.size s s1)
    (hrel3_s1 : StRel G1 s1 w1 st3')
    (hblks3 : ∀ k < st2.blocks.size, st3'.blocks[k]? = st2.blocks[k]?)
    (hst2_blksz : objBlk < st2.blocks.size)
    (hobj2_props : ObjBlock st2 objBlk 32 ∧ (st2.cellsAt objBlk 0 32).all MByte.written = true ∧
      (∀ ty, isWordOrStruct1U S.module ty = true → scalarValMatchesTy vU ty →
        st2.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32)))
    (hplain2 : ∀ c ∈ st2.cellsAt objBlk 0 32, ∃ byte, c = .byte byte)
    (hmatchElem : ∀ tupP elemL, S.module.structs.lookup tupP = some [elemL] →
      isWordOrStruct1U S.module elemL = true →
      (some elemTy).all (· == elemL) = true → scalarValMatchesTy vU elemL)
    (hfl : NoFlags body) (h0 : body.blocks[0]? = some blk)
    (hrtSz : body.roots.size = 3)
    (hrt0 : body.roots[0]? = some rt0) (hrt1 : body.roots[1]? = some rt1) (hrt2 : body.roots[2]? = some rt2)
    (hlocR : ∀ i (hi : i < body.roots.size),
      (match body.roots[i].kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hstmts : blk.statements = #[⟨sid0, .define vM0 (.makeView plR0 .read)⟩,
      ⟨sid1, .define vSzN (.call sp1 apsN #[aSz0] #[])⟩,
      ⟨sid2, .define vSzF (.forward fSz)⟩,
      ⟨sid3, .define vAlN (.call sp3 alenN #[aAl0] #[])⟩,
      ⟨sid4, .define vBN (.call sp4 mbNewN #[aB0] #[])⟩,
      ⟨sid5, .define vBF (.forward fB)⟩,
      ⟨sid6, .store plR1 svB⟩,
      ⟨sidD, .drop (.value vdB)⟩,
      ⟨sid8, .define vM1 (.makeView plR1' .read)⟩,
      ⟨sid9, .define vPN (.call sp9 mbPtrN #[aP0] #[])⟩,
      ⟨sid10, .define vFN (.call sp10 frpN #[aF0, aF1] #[])⟩,
      ⟨sid11, .store plR2 svF⟩,
      ⟨sid12, .define vM0' (.makeView plR0' .read)⟩,
      ⟨sid13, .define vM2 (.makeView plR2' .read)⟩,
      ⟨sid14, .define vEnc (.call sp14 encN #[aE0, aE1] #[])⟩,
      ⟨sid15, .define vRet (.load plRet m15)⟩])
    (htm : blk.terminator = .return (some nr))
    (hfr5_b : fr5.body = body) (hfr5_blk : fr5.block = 0) (hfr5_st : fr5.stmt = 5)
    (hfr5_w : fr5.work = []) (hfr5_p : fr5.pending = none) (hfr5_sz : fr5.env.size = body.values.size)
    (hfr5_r : fr5.roots = #[some (.cell c0 []), some (.cell c1 []), some (.cell c2 [])])
    (hfr5_br : fr5.borrows = #[]) (hfr5_se : fr5.sessions = #[])
    (h5_SzF : fr5.env[vSzF]? = some (some (.int 32)))
    (h5_BN : fr5.env[vBN]? = some (some (.agg #[.ptr e.addr, .int 32, .int 32])))
    (hvBFlt : vBF < body.values.size) (hvBNlt : vBN < body.values.size) (hvM1lt : vM1 < body.values.size)
    (hvPNlt : vPN < body.values.size) (hvFNlt : vFN < body.values.size)
    (hvM0'lt : vM0' < body.values.size) (hvM2lt : vM2 < body.values.size)
    (hvEnclt : vEnc < body.values.size) (hvRetlt : vRet < body.values.size)
    (hvBFnSzF : vBF ≠ vSzF) (hvBFnBN : vBF ≠ vBN) (hvM1nSzF : vM1 ≠ vSzF) (hvPNnSzF : vPN ≠ vSzF)
    (hvM2nM0' : vM2 ≠ vM0')
    (hnoopD : isNoopDrop body sidD = true)
    (hfB : fB.value = vBN) (hsvB : svB.value = vBF) (hvdB : vdB = vBN)
    (haP0 : aP0.value = vM1) (haF0 : aF0.value = vPN) (haF1 : aF1.value = vSzF)
    (hsvF : svF.value = vFN) (haE0 : aE0.value = vM0') (haE1 : aE1.value = vM2) (hnr : nr.value = vRet)
    (hplR1Eq : plR1 = ⟨.root 1, #[], plR1.ty⟩) (hplR1'Eq : plR1' = ⟨.root 1, #[], plR1'.ty⟩)
    (hplR2Eq : plR2 = ⟨.root 2, #[], plR2.ty⟩) (hplR0'Eq : plR0' = ⟨.root 0, #[], plR0'.ty⟩)
    (hplR2'Eq : plR2' = ⟨.root 2, #[], plR2'.ty⟩) (hplRetEq : plRet = ⟨.root 1, #[], plRet.ty⟩)
    (hmbPtrOk : memBufferPtrOk P S.module mbPtrU mbPtrN = true)
    (hfrpOk : abiFrameFromRawPartsOk P S.module frpU frpN = true)
    (hencOk : tupleEncodeOk P S.module encU encN 1 (some elemTy) = true)
    (hlBuf_B3 : envB3[vBuf]? = some (.agg [.ptr b 0, .int 256 32, .int 256 32]))
    (hlSz_B3 : envB3[vSz]? = some (.int 256 32))
    (hlObj_B3 : envB3[vObj]? = some (.ptr objBlk 0))
    (hne_Ptr_Sz : vPtr ≠ vSz) (hne_Ptr_Obj : vPtr ≠ vObj) (hne_Ptr_Buf : vPtr ≠ vBuf)
    (hne_Frm_Obj : vFrm ≠ vObj) (hne_Frm_Buf : vFrm ≠ vBuf)
    (ht1U : b1.term = .base (.ret [.var vBuf]))
    (hbo1_3 : ExecBody S I envB3
      [⟨[(vPtr, .int 256)], .base (.call mbPtrU [.var vBuf])⟩,
       ⟨[(vFrm, .struct snFrm)], .base (.call frpU [.var vPtr, .var vSz])⟩,
       ⟨[], .base (.call encU [.var vObj, .var vFrm])⟩] st3' bo1)
    (hcont1 : BOutCont S I fU b1.term bid1 o bo1) :
    ∃ (s3 : InterpState) (fr16 : Frame),
      o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]]
        (st3'.write (.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells) ∧
      G1 ≤ { G1 with written := (b, 0, 32) :: G1.written } ∧
      CellsKeep s.cells.size s s3 G { G1 with written := (b, 0, 32) :: G1.written } ∧
      StRel { G1 with written := (b, 0, 32) :: G1.written } s3
        { w1 with memory := (Fe.Sem.natBytes word 32).write 0 w1.memory e.addr 32 }
        (st3'.write (.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells) ∧
      (∀ j < 32, Written { G1 with written := (b, 0, 32) :: G1.written } b j) ∧
      Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s1 w1
        ⟨fr16 :: rest⟩ s3 { w1 with memory := (Fe.Sem.natBytes word 32).write 0 w1.memory e.addr 32 } ∧
      AtReturn fr16 (.agg #[.ptr e.addr, .int 32, .int 32]) := by
  let mbVal : Value := .agg #[.ptr e.addr, .int 32, .int 32]
  -- Step 5: vBF = forward vBN
  have hat5 : AtStmt fr5 blk ⟨sid5, .define vBF (.forward fB)⟩ :=
    ⟨by rw [hfr5_b]; exact hfl, by rw [hfr5_b, hfr5_blk]; exact h0, by rw [hfr5_st, hstmts]; rfl, hfr5_w⟩
  have hstN5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s1) (w := w1) (val := mbVal) hat5
    (by rw [hfB]; exact h5_BN) (by rw [hfr5_sz]; exact hvBFlt)
  obtain ⟨fr6, hfr6⟩ : ∃ x, x = (fr5.setVal vBF mbVal).succ := ⟨_, rfl⟩
  obtain ⟨hfr6_b, hfr6_blk, hfr6_st, hfr6_w, hfr6_p, hfr6_sz, hfr6_r, hfr6_br, hfr6_se⟩ :=
    ea_stepVal_meta hfr6 hfr5_b hfr5_blk hfr5_st hfr5_p hfr5_sz hfr5_r hfr5_br hfr5_se hrtSz hlocR
  rw [← hfr6] at hstN5
  have h6_SzF : fr6.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr6, succ_env, setVal_env_ne _ hvBFnSzF]; exact h5_SzF
  have h6_BN : fr6.env[vBN]? = some (some mbVal) := by
    rw [hfr6, succ_env, setVal_env_ne _ hvBFnBN]; exact h5_BN
  -- Step 6: store root 1 <- vBF
  have hat6 : AtStmt fr6 blk ⟨sid6, .store ⟨.root 1, #[], plR1.ty⟩ svB⟩ :=
    ⟨by rw [hfr6_b]; exact hfl, by rw [hfr6_b, hfr6_blk]; exact h0,
     by rw [hfr6_st, hstmts]; show some (Statement.mk sid6 (.store plR1 svB)) = _; rw [hplR1Eq], hfr6_w⟩
  have hstN6 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rinfo := rt1) (c := c1) (val := mbVal) (rest := rest) (s := s1) (w := w1) hat6
    (by rw [hfr6_b]; exact hrt1) (by rw [hfr6_r]; rfl)
    (by rw [hsvB, hfr6, succ_env, setVal_env_self _ (by rw [hfr5_sz]; exact hvBFlt)])
    (by rw [hs1_sz, hc1]; omega)
  let s2a : InterpState := { s1 with cells := s1.cells.set! c1 (some mbVal) }
  obtain ⟨fr7, hfr7⟩ : ∃ x, x = fr6.succ := ⟨_, rfl⟩
  obtain ⟨hfr7_b, hfr7_blk, hfr7_st, hfr7_w, hfr7_p, hfr7_sz, hfr7_r, hfr7_br, hfr7_se⟩ :=
    ea_stepSucc_meta hfr7 hfr6_b hfr6_blk hfr6_st hfr6_p hfr6_sz hfr6_r hfr6_br hfr6_se
  rw [← hfr7] at hstN6
  -- Step 7: drop (.value vdB) (noop)
  have hat7 : AtStmt fr7 blk ⟨sidD, .drop (.value vdB)⟩ :=
    ⟨by rw [hfr7_b]; exact hfl, by rw [hfr7_b, hfr7_blk]; exact h0, by rw [hfr7_st, hstmts]; rfl, hfr7_w⟩
  have htyBN : ∃ tyBN, body.values[vBN]?.map (·.ty) = some tyBN :=
    ⟨(body.values[vBN]'hvBNlt).ty, by rw [Array.getElem?_eq_getElem hvBNlt]; rfl⟩
  obtain ⟨tyBN, htyBN⟩ := htyBN
  have hstN7 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
    (val := mbVal) (ty := tyBN) (rest := rest) (s := s2a) (w := w1) hat7
    (by rw [hvdB, hfr7, succ_env]; exact h6_BN) (by rw [hvdB, hfr7_b]; exact htyBN)
    (by rw [hfr7_b]; exact hnoopD)
  obtain ⟨fr8, hfr8⟩ : ∃ x, x = fr7.succ := ⟨_, rfl⟩
  obtain ⟨hfr8_b, hfr8_blk, hfr8_st, hfr8_w, hfr8_p, hfr8_sz, hfr8_r, hfr8_br, hfr8_se⟩ :=
    ea_stepSucc_meta hfr8 hfr7_b hfr7_blk hfr7_st hfr7_p hfr7_sz hfr7_r hfr7_br hfr7_se
  rw [← hfr8] at hstN7
  have h8_SzF : fr8.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr8, succ_env, hfr7, succ_env]; exact h6_SzF
  -- Step 8: vM1 = makeView root 1
  have hat8 : AtStmt fr8 blk ⟨sid8, .define vM1 (.makeView ⟨.root 1, #[], plR1'.ty⟩ .read)⟩ :=
    ⟨by rw [hfr8_b]; exact hfl, by rw [hfr8_b, hfr8_blk]; exact h0,
     by rw [hfr8_st, hstmts]; show some (Statement.mk sid8 (.define vM1 (.makeView plR1' .read))) = _; rw [hplR1'Eq], hfr8_w⟩
  have hstN8 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rt := rt1) (c := c1) (rest := rest) (s := s2a) (w := w1) hat8
    (by rw [hfr8_b]; exact hrt1) (by rw [hfr8_r]; rfl) (by rw [hfr8_sz]; exact hvM1lt)
  obtain ⟨fr9, hfr9⟩ : ∃ x, x = (fr8.setVal vM1 (.ref (.cell c1 []))).succ := ⟨_, rfl⟩
  obtain ⟨hfr9_b, hfr9_blk, hfr9_st, hfr9_w, hfr9_p, hfr9_sz, hfr9_r, hfr9_br, hfr9_se⟩ :=
    ea_stepVal_meta hfr9 hfr8_b hfr8_blk hfr8_st hfr8_p hfr8_sz hfr8_r hfr8_br hfr8_se hrtSz hlocR
  rw [← hfr9] at hstN8
  have h9_SzF : fr9.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr9, succ_env, setVal_env_ne _ hvM1nSzF]; exact h8_SzF
  -- Step 9: call mbPtrU / mbPtrN
  have hargsU4 : ([.var vBuf] : List Fe.Sonatina.Operand).mapM (evalOp envB3) =
      some [.agg [.ptr b 0, .int 256 32, .int 256 32]] := by simp [evalOp, hlBuf_B3]
  obtain ⟨hmbPtr, capTyP, styP, cinfoP, sinfoP, sfieldsP, fiP, hcapTyP, hciP, hckP, hsiP, hskP, hfiP⟩ :=
    memBufferPtrOk_spec hmbPtrOk
  have hs2a_c1 : s2a.cells[c1]? = some (some mbVal) := by
    simp [s2a, show c1 < s1.cells.size by rw [hs1_sz, hc1]; omega]
  rcases hbody_call_step hbo1_3 hargsU4 with
    ⟨vals4, stA4, envU4, hcallU4, hbv4, hbo1_4⟩ | ⟨out4, hcallU4, _⟩
  swap
  · have ⟨hret, _⟩ := memBufPtr_sound (regionLen := regionLen) (creations := creations) (w := w1) (rest := [])
      hmbPtr hs2a_c1 hcapTyP hciP hckP hsiP hskP hfiP hcallU4
    cases hret
  have hat9 : AtStmt fr9 blk ⟨sid9, .define vPN (.call sp9 mbPtrN #[aP0] #[])⟩ :=
    ⟨by rw [hfr9_b]; exact hfl, by rw [hfr9_b, hfr9_blk]; exact h0, by rw [hfr9_st, hstmts]; rfl, hfr9_w⟩
  have hargsN9 : (#[aP0] : Array Fe.IR.Operand).mapM (fun o => fr9.value o.value) =
      (pure #[.ref (.cell c1 [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr9.env[vM1]? = some (some (.ref (.cell c1 []))) := by
      rw [hfr9, succ_env, setVal_env_self _ (by rw [hfr8_sz]; exact hvM1lt)]
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haP0, hv, pure_bind, map_pure]
  have hmbPtrBodySome : (nBodyOf P mbPtrN).isSome = true := by
    unfold memBufferPtrOk at hmbPtrOk
    simp only [Bool.and_eq_true] at hmbPtrOk
    cases hbn : bodyOf P mbPtrN with
    | none => simp [hbn] at hmbPtrOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨hoU4, hretN9⟩ := memBufPtr_sound (regionLen := regionLen) (creations := creations) (w := w1)
    (rest := { fr9 with work := [], pending := some ⟨.define vPN, #[]⟩ } :: rest)
    hmbPtr hs2a_c1 hcapTyP hciP hckP hsiP hskP hfiP hcallU4
  obtain ⟨hvalsU4, hstU4⟩ := fout_ret_inj hoU4; rw [hvalsU4] at hbv4; rw [hstU4] at hbo1_4
  have heU4 := bindVals_one_insert hbv4; rw [heU4] at hbo1_4
  have hstN9 := steps_call_body_define hat9 hargsN9 hmbPtrBodySome
    (by rw [hfr9_sz]; exact hvPNlt) hfr9_p hretN9
  obtain ⟨fr10, hfr10⟩ : ∃ x, x = (fr9.setVal vPN (.ptr e.addr)).succ := ⟨_, rfl⟩
  obtain ⟨hfr10_b, hfr10_blk, hfr10_st, hfr10_w, hfr10_p, hfr10_sz, hfr10_r, hfr10_br, hfr10_se⟩ :=
    ea_stepVal_meta hfr10 hfr9_b hfr9_blk hfr9_st hfr9_p hfr9_sz hfr9_r hfr9_br hfr9_se hrtSz hlocR
  rw [← hfr10] at hstN9
  -- Step 10: call frpU / frpN
  let envB4 : HEnv := envB3.insert vPtr (.ptr b 0)
  have hlSz_B4 : envB4[vSz]? = some (.int 256 32) := by
    dsimp only [envB4]
    rw [insert_ne hne_Ptr_Sz]; exact hlSz_B3
  have hargsU5 : ([.var vPtr, .var vSz] : List Fe.Sonatina.Operand).mapM (evalOp envB4) =
      some [.ptr b 0, .int 256 32] := by simp [evalOp, envB4, hlSz_B4]
  rcases hbody_call_step hbo1_4 hargsU5 with
    ⟨vals5, stA5, envU5, hcallU5, hbv5, hbo1_5⟩ | ⟨out5, hcallU5, _⟩
  swap
  · have ⟨hret, _⟩ := abiFrameFromRawParts_sound (regionLen := regionLen) (creations := creations) (s := s2a) (w := w1) (rest := [])
      (addrN := e.addr) hfrpOk hcallU5
    cases hret
  have hat10 : AtStmt fr10 blk ⟨sid10, .define vFN (.call sp10 frpN #[aF0, aF1] #[])⟩ :=
    ⟨by rw [hfr10_b]; exact hfl, by rw [hfr10_b, hfr10_blk]; exact h0, by rw [hfr10_st, hstmts]; rfl, hfr10_w⟩
  have hfr10_PN : fr10.env[vPN]? = some (some (.ptr e.addr)) := by
    rw [hfr10, succ_env, setVal_env_self _ (by rw [hfr9_sz]; exact hvPNlt)]
  have hfr10_SzF : fr10.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr10, succ_env, setVal_env_ne _ hvPNnSzF]; exact h9_SzF
  have hargsN10 : (#[aF0, aF1] : Array Fe.IR.Operand).mapM (fun o => fr10.value o.value) =
      (pure #[.ptr e.addr, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haF0, haF1, hfr10_PN, hfr10_SzF, pure_bind, map_pure]
  have hfrpBodySome : (nBodyOf P frpN).isSome = true := by
    unfold abiFrameFromRawPartsOk at hfrpOk
    cases hbn : bodyOf P frpN with
    | none => simp [hbn] at hfrpOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨hoU5, hretN10⟩ := abiFrameFromRawParts_sound (regionLen := regionLen) (creations := creations)
    (s := s2a) (w := w1) (rest := { fr10 with work := [], pending := some ⟨.define vFN, #[]⟩ } :: rest)
    (addrN := e.addr) hfrpOk hcallU5
  obtain ⟨hvalsU5, hstU5⟩ := fout_ret_inj hoU5; rw [hvalsU5] at hbv5; rw [hstU5] at hbo1_5
  have heU5 := bindVals_one_insert hbv5; rw [heU5] at hbo1_5
  let frmVal : Value := .agg #[.ptr e.addr, .int 32]
  have hstN10 := steps_call_body_define hat10 hargsN10 hfrpBodySome
    (by rw [hfr10_sz]; exact hvFNlt) hfr10_p hretN10
  obtain ⟨fr11, hfr11⟩ : ∃ x, x = (fr10.setVal vFN frmVal).succ := ⟨_, rfl⟩
  obtain ⟨hfr11_b, hfr11_blk, hfr11_st, hfr11_w, hfr11_p, hfr11_sz, hfr11_r, hfr11_br, hfr11_se⟩ :=
    ea_stepVal_meta hfr11 hfr10_b hfr10_blk hfr10_st hfr10_p hfr10_sz hfr10_r hfr10_br hfr10_se hrtSz hlocR
  have hstN10 : Steps P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s2a w1 ⟨fr11 :: rest⟩ s2a w1 := by
    rw [hfr11]; exact hstN10
  -- Step 11: store root 2 <- vFN
  have hat11 : AtStmt fr11 blk ⟨sid11, .store ⟨.root 2, #[], plR2.ty⟩ svF⟩ :=
    ⟨by rw [hfr11_b]; exact hfl, by rw [hfr11_b, hfr11_blk]; exact h0,
     by rw [hfr11_st, hstmts]; show some (Statement.mk sid11 (.store plR2 svF)) = _; rw [hplR2Eq], hfr11_w⟩
  have hstN11 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rinfo := rt2) (c := c2) (val := frmVal) (rest := rest) (s := s2a) (w := w1) hat11
    (by rw [hfr11_b]; exact hrt2) (by rw [hfr11_r]; rfl)
    (by rw [hsvF, hfr11, succ_env, setVal_env_self _ (by rw [hfr10_sz]; exact hvFNlt)])
    (by simp [s2a, hs1_sz, hc2])
  let s2 : InterpState := { s2a with cells := s2a.cells.set! c2 (some frmVal) }
  obtain ⟨fr12, hfr12⟩ : ∃ x, x = fr11.succ := ⟨_, rfl⟩
  obtain ⟨hfr12_b, hfr12_blk, hfr12_st, hfr12_w, hfr12_p, hfr12_sz, hfr12_r, hfr12_br, hfr12_se⟩ :=
    ea_stepSucc_meta hfr12 hfr11_b hfr11_blk hfr11_st hfr11_p hfr11_sz hfr11_r hfr11_br hfr11_se
  rw [← hfr12] at hstN11
  -- Step 12: vM0' = makeView root 0
  have hat12 : AtStmt fr12 blk ⟨sid12, .define vM0' (.makeView ⟨.root 0, #[], plR0'.ty⟩ .read)⟩ :=
    ⟨by rw [hfr12_b]; exact hfl, by rw [hfr12_b, hfr12_blk]; exact h0,
     by rw [hfr12_st, hstmts]; show some (Statement.mk sid12 (.define vM0' (.makeView plR0' .read))) = _; rw [hplR0'Eq], hfr12_w⟩
  have hstN12 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rt := rt0) (c := c0) (rest := rest) (s := s2) (w := w1) hat12
    (by rw [hfr12_b]; exact hrt0) (by rw [hfr12_r]; rfl) (by rw [hfr12_sz]; exact hvM0'lt)
  obtain ⟨fr13, hfr13⟩ : ∃ x, x = (fr12.setVal vM0' (.ref (.cell c0 []))).succ := ⟨_, rfl⟩
  obtain ⟨hfr13_b, hfr13_blk, hfr13_st, hfr13_w, hfr13_p, hfr13_sz, hfr13_r, hfr13_br, hfr13_se⟩ :=
    ea_stepVal_meta hfr13 hfr12_b hfr12_blk hfr12_st hfr12_p hfr12_sz hfr12_r hfr12_br hfr12_se hrtSz hlocR
  rw [← hfr13] at hstN12
  -- Step 13: vM2 = makeView root 2
  have hat13 : AtStmt fr13 blk ⟨sid13, .define vM2 (.makeView ⟨.root 2, #[], plR2'.ty⟩ .read)⟩ :=
    ⟨by rw [hfr13_b]; exact hfl, by rw [hfr13_b, hfr13_blk]; exact h0,
     by rw [hfr13_st, hstmts]; show some (Statement.mk sid13 (.define vM2 (.makeView plR2' .read))) = _; rw [hplR2'Eq], hfr13_w⟩
  have hstN13 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rt := rt2) (c := c2) (rest := rest) (s := s2) (w := w1) hat13
    (by rw [hfr13_b]; exact hrt2) (by rw [hfr13_r]; rfl) (by rw [hfr13_sz]; exact hvM2lt)
  obtain ⟨fr14, hfr14⟩ : ∃ x, x = (fr13.setVal vM2 (.ref (.cell c2 []))).succ := ⟨_, rfl⟩
  obtain ⟨hfr14_b, hfr14_blk, hfr14_st, hfr14_w, hfr14_p, hfr14_sz, hfr14_r, hfr14_br, hfr14_se⟩ :=
    ea_stepVal_meta hfr14 hfr13_b hfr13_blk hfr13_st hfr13_p hfr13_sz hfr13_r hfr13_br hfr13_se hrtSz hlocR
  rw [← hfr14] at hstN13
  have hs2_sz : s2.cells.size = s.cells.size + 3 := by simp [s2, s2a, hs1_sz]
  have hs2_c0 : s2.cells[c0]? = some (some (.agg #[vN])) := by
    have hc2_ne0 : c2 ≠ c0 := by omega
    have hc1_ne0 : c1 ≠ c0 := by omega
    simp [s2, s2a, hc2_ne0, hc1_ne0, hs1_c0]
  have hs2_c1 : s2.cells[c1]? = some (some mbVal) := by
    have hc2_ne1 : c2 ≠ c1 := by omega
    simp [s2, hc2_ne1, hs2a_c1]
  have hs2_c2 : s2.cells[c2]? = some (some frmVal) := by
    simp [s2, show c2 < s2a.cells.size by simp [s2a, hs1_sz, hc2]]
  have hrel3_s2 : StRel G1 s2 w1 st3' := by
    refine hrel3_s1.cellsAgree fun eo heo => ?_
    have hlt := hobjs_lt eo (by rwa [← hG1objs])
    have hne1 : c1 ≠ eo.cell := by omega
    have hne2 : c2 ≠ eo.cell := by omega
    simp [s2, s2a, hne2, hne1]
  have hobj3_eq := objBlock_of_blocks_eq (U := S.module) (hblks3 objBlk hst2_blksz) hplain2
  have hobj3 : ObjBlock st3' objBlk 32 := hobj3_eq.1 hobj2_props.1
  have hwrObj3 : (st3'.cellsAt objBlk 0 32).all MByte.written = true := by
    rw [hobj3_eq.2.1]; exact hobj2_props.2.1
  have hloadObj3 : ∀ ty, isWordOrStruct1U S.module ty = true → scalarValMatchesTy vU ty →
      st3'.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32) := by
    intro ty hty hm; rw [hobj3_eq.2.2 ty hty]; exact hobj2_props.2.2 ty hty hm
  -- Step 14: call encU / encN
  let envB5 : HEnv := envB4.insert vFrm (.agg [.ptr b 0, .int 256 32])
  have hlObj_B5 : envB5[vObj]? = some (.ptr objBlk 0) := by
    dsimp only [envB5, envB4]
    rw [insert_ne hne_Frm_Obj, insert_ne hne_Ptr_Obj]; exact hlObj_B3
  have hargsU6 : ([.var vObj, .var vFrm] : List Fe.Sonatina.Operand).mapM (evalOp envB5) =
      some [.ptr objBlk 0, .agg [.ptr b 0, .int 256 32]] := by
    simp [evalOp, envB5, hlObj_B5]
  rcases hbody_call_step hbo1_5 hargsU6 with
    ⟨vals6, st4, envU6, hcallU6, hbv6, hbo1_6⟩ | ⟨out6, hcallU6, _⟩
  swap
  · obtain ⟨_, hret, _⟩ := tupleEncode1_sound (regionLen := regionLen) (creations := creations) (rest := [])
      hencOk hsc hrel3_s2 heG1 hbe (by omega) hobj3 hwrObj3 hloadObj3 hmatchElem
      hs2_c0 hs2_c2 (by omega) hcallU6
    cases hret
  have hat14 : AtStmt fr14 blk ⟨sid14, .define vEnc (.call sp14 encN #[aE0, aE1] #[])⟩ :=
    ⟨by rw [hfr14_b]; exact hfl, by rw [hfr14_b, hfr14_blk]; exact h0, by rw [hfr14_st, hstmts]; rfl, hfr14_w⟩
  have hfr14_M0' : fr14.env[vM0']? = some (some (.ref (.cell c0 []))) := by
    rw [hfr14, succ_env, setVal_env_ne _ hvM2nM0', hfr13, succ_env, setVal_env_self _ (by rw [hfr12_sz]; exact hvM0'lt)]
  have hfr14_M2 : fr14.env[vM2]? = some (some (.ref (.cell c2 []))) := by
    rw [hfr14, succ_env, setVal_env_self _ (by rw [hfr13_sz]; exact hvM2lt)]
  have hargsN14 : (#[aE0, aE1] : Array Fe.IR.Operand).mapM (fun o => fr14.value o.value) =
      (pure #[.ref (.cell c0 []), .ref (.cell c2 [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haE0, haE1, hfr14_M0', hfr14_M2, pure_bind, map_pure]
  have hencBodySome : (nBodyOf P encN).isSome = true := by
    unfold tupleEncodeOk at hencOk
    cases hbn : bodyOf P encN with
    | none => simp [hbn] at hencOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨s3, hoU6, hGle2, hkeep3, hrel4, hwr4, hretN14⟩ :=
    tupleEncode1_sound (regionLen := regionLen) (creations := creations)
      (rest := { fr14 with work := [], pending := some ⟨.define vEnc, #[]⟩ } :: rest)
      hencOk hsc hrel3_s2 heG1 hbe (by omega) hobj3 hwrObj3 hloadObj3 hmatchElem
      hs2_c0 hs2_c2 (by omega) hcallU6
  obtain ⟨hvalsU6, hstU6⟩ := fout_ret_inj hoU6; rw [hvalsU6] at hbv6; rw [hstU6] at hbo1_6
  have heU6 : envU6 = envB5 := by
    simp [bindVals] at hbv6; exact hbv6.symm
  rw [heU6] at hbo1_6
  have hbo1Eq := hbody_nil_eq hbo1_6; rw [hbo1Eq] at hcont1
  dsimp only [BOutCont] at hcont1
  have hlBuf_B5 : envB5[vBuf]? = some (.agg [.ptr b 0, .int 256 32, .int 256 32]) := by
    dsimp only [envB5, envB4]
    rw [insert_ne hne_Frm_Buf, insert_ne hne_Ptr_Buf]; exact hlBuf_B3
  have hoFin : o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]]
      (st3'.write (.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells) := by
    rcases hcont1 with ⟨_, ht', _⟩ | ⟨vals, ht', ho'⟩ | ⟨_, ht', _⟩
    · rw [ht1U] at ht'; simp [stepTerm, evalOp, hlBuf_B5] at ht'
    · rw [ht1U] at ht'
      simp only [stepTerm, evalOp, hlBuf_B5, List.mapM_cons, List.mapM_nil, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
      rw [← ht'] at ho'; exact ho'
    · rw [ht1U] at ht'; simp [stepTerm, evalOp, hlBuf_B5] at ht'
  have hstN14 := steps_call_body_define hat14 hargsN14 hencBodySome
    (by rw [hfr14_sz]; exact hvEnclt) hfr14_p hretN14
  obtain ⟨fr15, hfr15⟩ : ∃ x, x = (fr14.setVal vEnc unitValue).succ := ⟨_, rfl⟩
  obtain ⟨hfr15_b, hfr15_blk, hfr15_st, hfr15_w, hfr15_p, hfr15_sz, hfr15_r, hfr15_br, hfr15_se⟩ :=
    ea_stepVal_meta hfr15 hfr14_b hfr14_blk hfr14_st hfr14_p hfr14_sz hfr14_r hfr14_br hfr14_se hrtSz hlocR
  rw [← hfr15] at hstN14
  -- Step 15: load root 1 -> mbVal
  have hs3_c1 : s3.cells[c1]? = some (some mbVal) := by
    have hc1_notObj : ¬ ∃ eo ∈ G1.objs, eo.cell = c1 := by
      rintro ⟨eo, heo, heq⟩
      have hlt := hobjs_lt eo (by rwa [← hG1objs])
      omega
    rw [hkeep3.2.1 c1 (by omega) (.inr hc1_notObj)]
    exact hs2_c1
  have hat15 : AtStmt fr15 blk ⟨sid15, .define vRet (.load ⟨.root 1, #[], plRet.ty⟩ m15)⟩ :=
    ⟨by rw [hfr15_b]; exact hfl, by rw [hfr15_b, hfr15_blk]; exact h0,
     by rw [hfr15_st, hstmts]; show some (Statement.mk sid15 (.define vRet (.load plRet m15))) = _; rw [hplRetEq], hfr15_w⟩
  have hstN15 := steps_load_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rinfo := rt1) (c := c1) (val := mbVal) (rest := rest) (s := s3)
    (w := { w1 with memory := (Fe.Sem.natBytes word 32).write 0 w1.memory e.addr 32 }) hat15
    (by rw [hfr15_b]; exact hrt1) (by rw [hfr15_r]; rfl) hs3_c1 (by rw [hfr15_sz]; exact hvRetlt)
  obtain ⟨fr16, hfr16⟩ : ∃ x, x = (fr15.setVal vRet mbVal).succ := ⟨_, rfl⟩
  obtain ⟨hfr16_b, hfr16_blk, hfr16_st, hfr16_w, _, _, _, hfr16_br, hfr16_se⟩ :=
    ea_stepVal_meta hfr16 hfr15_b hfr15_blk hfr15_st hfr15_p hfr15_sz hfr15_r hfr15_br hfr15_se hrtSz hlocR
  rw [← hfr16] at hstN15
  let G2 : W := { G1 with written := (b, 0, 32) :: G1.written }
  have hkeepAll : CellsKeep s.cells.size s s3 G G2 := by
    refine ⟨by have := hkeep3.1; omega, ?_, ?_, ?_⟩
    · intro id hid hcond
      have hid2 : id < s2.cells.size := by omega
      have hcond1 : id ∈ G1.frozen ∨ ¬ ∃ eo ∈ G1.objs, eo.cell = id := by
        rw [hG1froz, hG1objs]; exact hcond
      rw [hkeep3.2.1 id hid2 hcond1]
      have hne1 : c1 ≠ id := by omega
      have hne2 : c2 ≠ id := by omega
      simp only [s2, s2a, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne2, hne1, ↓reduceIte]
      exact hkeep1.2.1 id hid (.inr fun ⟨_, hm, _⟩ => nomatch hm)
    · intro eo heo hlt
      have heoG : eo ∈ G.objs := by simpa [G2, hG1objs] using heo
      exact ⟨eo, heoG, rfl⟩
    · intro id hid x hx
      have hid2 : id < s2.cells.size := by omega
      have hx2 : s2.cells[id]? = some (some x) := by
        have hne1 : c1 ≠ id := by omega
        have hne2 : c2 ≠ id := by omega
        simp only [s2, s2a, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne2, hne1, ↓reduceIte]
        rw [hkeep1.2.1 id hid (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
        exact hx
      exact hkeep3.2.2.2 id hid2 x hx2
  refine ⟨s3, fr16, hoFin, hGle2, hkeepAll, hrel4, hwr4,
    .step hstN5 (Steps.trans hstN6 (Steps.trans hstN7
      (Steps.trans hstN8 (Steps.trans hstN9 (Steps.trans hstN10 (Steps.trans hstN11
        (Steps.trans hstN12 (Steps.trans hstN13 (Steps.trans hstN14 hstN15))))))))), ?_⟩
  refine ⟨hfr16_w, hfr16_se, hfr16_br,
    fun _ => by rw [applyFlags_eq (by rw [hfr16_b]; exact hfl) _]; rfl,
    blk, some nr,
    by rw [hfr16_b, hfr16_blk]; exact h0,
    by rw [hfr16_st, hstmts]; rfl,
    htm,
    by simp only [RetVal, hnr]; rw [hfr16, succ_env, setVal_env_self _ (by rw [hfr15_sz]; exact hvRetlt)]⟩

private theorem encodeAlloc1_mid {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Fe.IR.Body} {blk : Fe.IR.Block}
    {G : W} {s1 : InterpState} {w : World} {st2 : Fe.Sonatina.H.State} {bo1 : BOut}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {elemTy : Fe.Sonatina.Ty}
    {objBlk c0 c1 c2 : Nat} {rest : List Frame}
    {vObj vSz vAl vBuf vPtr vFrm : Nat} {snBuf snFrm : String}
    {apsU alenU mbNewU mbPtrU frpU encU : String} {apsN alenN mbNewN mbPtrN frpN encN : FuncId}
    {rt0 : Fe.IR.RootInfo}
    {sid0 sid1 sid2 sid3 sid4 sid5 sid6 sidD sid8 sid9 sid10 sid11 sid12 sid13 sid14 sid15 : Nat}
    {vM0 vSzN vSzF vAlN vBN vBF vM1 vPN vFN vM0' vM2 vEnc vRet vdB : ValueId}
    {sp1 sp3 sp4 sp9 sp10 sp14 : String}
    {aSz0 aAl0 aB0 aP0 aF0 aF1 aE0 aE1 fSz fB svB svF : Fe.IR.Operand}
    {plR0 plR1 plR1' plR2 plR0' plR2' plRet : Fe.IR.Place} {m15 : Fe.IR.ReadMode}
    {fr0 : Frame} {envB0 : HEnv}
    (hs1_c0 : s1.cells[c0]? = some (some (.agg #[vN])))
    (hrel2_s1 : StRel G s1 w st2)
    (hbud2 : st2.heapReq + 32 < heapBudget)
    (hobj2_props : ObjBlock st2 objBlk 32 ∧ (st2.cellsAt objBlk 0 32).all MByte.written = true ∧
      (∀ ty, isWordOrStruct1U S.module ty = true → scalarValMatchesTy vU ty →
        st2.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32)))
    (hmatchElem : ∀ tupP elemL, S.module.structs.lookup tupP = some [elemL] →
      isWordOrStruct1U S.module elemL = true →
      (some elemTy).all (· == elemL) = true → scalarValMatchesTy vU elemL)
    (hfl : NoFlags body) (h0 : body.blocks[0]? = some blk)
    (hrtSz : body.roots.size = 3) (hrt0 : body.roots[0]? = some rt0)
    (hlocR : ∀ i (hi : i < body.roots.size),
      (match body.roots[i].kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hstmts : blk.statements = #[⟨sid0, .define vM0 (.makeView plR0 .read)⟩,
      ⟨sid1, .define vSzN (.call sp1 apsN #[aSz0] #[])⟩,
      ⟨sid2, .define vSzF (.forward fSz)⟩,
      ⟨sid3, .define vAlN (.call sp3 alenN #[aAl0] #[])⟩,
      ⟨sid4, .define vBN (.call sp4 mbNewN #[aB0] #[])⟩,
      ⟨sid5, .define vBF (.forward fB)⟩,
      ⟨sid6, .store plR1 svB⟩,
      ⟨sidD, .drop (.value vdB)⟩,
      ⟨sid8, .define vM1 (.makeView plR1' .read)⟩,
      ⟨sid9, .define vPN (.call sp9 mbPtrN #[aP0] #[])⟩,
      ⟨sid10, .define vFN (.call sp10 frpN #[aF0, aF1] #[])⟩,
      ⟨sid11, .store plR2 svF⟩,
      ⟨sid12, .define vM0' (.makeView plR0' .read)⟩,
      ⟨sid13, .define vM2 (.makeView plR2' .read)⟩,
      ⟨sid14, .define vEnc (.call sp14 encN #[aE0, aE1] #[])⟩,
      ⟨sid15, .define vRet (.load plRet m15)⟩])
    (hfr0_b : fr0.body = body) (hfr0_blk : fr0.block = 0) (hfr0_st : fr0.stmt = 0)
    (hfr0_w : fr0.work = []) (hfr0_p : fr0.pending = none) (hfr0_sz : fr0.env.size = body.values.size)
    (hfr0_r : fr0.roots = #[some (.cell c0 []), some (.cell c1 []), some (.cell c2 [])])
    (hfr0_br : fr0.borrows = #[]) (hfr0_se : fr0.sessions = #[])
    (hvM0lt : vM0 < body.values.size) (hvSzNlt : vSzN < body.values.size)
    (hvSzFlt : vSzF < body.values.size) (hvAlNlt : vAlN < body.values.size) (hvBNlt : vBN < body.values.size)
    (hvAlNnSzF : vAlN ≠ vSzF) (hvBNnSzF : vBN ≠ vSzF)
    (haSz0 : aSz0.value = vM0) (hfSz : fSz.value = vSzN) (haAl0 : aAl0.value = vSzF) (haB0 : aB0.value = vAlN)
    (hplR0Eq : plR0 = ⟨.root 0, #[], plR0.ty⟩)
    (hapsOk : abiPayloadSizeOk P S.module apsU apsN 1 (some elemTy) = true)
    (halenU : allocationLenUOk S.module alenU = true)
    (halenN : allocationLenNOk P alenN = true)
    (hmbNewOk : memBufferNewOk P S.module mbNewU mbNewN = true)
    (hlObj_B0 : envB0[vObj]? = some (.ptr objBlk 0))
    (hbo1 : ExecBody S I envB0
      [⟨[(vSz, .int 256)], .base (.call apsU [.var vObj])⟩,
       ⟨[(vAl, .int 256)], .base (.call alenU [.var vSz])⟩,
       ⟨[(vBuf, .struct snBuf)], .base (.call mbNewU [.var vAl])⟩,
       ⟨[(vPtr, .int 256)], .base (.call mbPtrU [.var vBuf])⟩,
       ⟨[(vFrm, .struct snFrm)], .base (.call frpU [.var vPtr, .var vSz])⟩,
       ⟨[], .base (.call encU [.var vObj, .var vFrm])⟩] st2 bo1) :
    ∃ (b : Nat) (e : HeapEntry) (w1 : World) (st3' : Fe.Sonatina.H.State) (G1 : W) (fr5 : Frame),
      e ∈ G1.heap ∧ e.block = b ∧ e.len = 32 ∧
      G1.spent = G.spent + 32 ∧ G1.objs = G.objs ∧ G1.frozen = G.frozen ∧
      (∀ k < st2.blocks.size, st3'.blocks[k]? = st2.blocks[k]?) ∧
      G ≤ G1 ∧ StRel G1 s1 w1 st3' ∧
      ExecBody S I (((envB0.insert vSz (.int 256 32)).insert vAl (.int 256 32)).insert vBuf (.agg [.ptr b 0, .int 256 32, .int 256 32]))
        [⟨[(vPtr, .int 256)], .base (.call mbPtrU [.var vBuf])⟩,
         ⟨[(vFrm, .struct snFrm)], .base (.call frpU [.var vPtr, .var vSz])⟩,
         ⟨[], .base (.call encU [.var vObj, .var vFrm])⟩] st3' bo1 ∧
      fr5.body = body ∧ fr5.block = 0 ∧ fr5.stmt = 5 ∧ fr5.work = [] ∧ fr5.pending = none ∧
      fr5.env.size = body.values.size ∧
      fr5.roots = #[some (.cell c0 []), some (.cell c1 []), some (.cell c2 [])] ∧
      fr5.borrows = #[] ∧ fr5.sessions = #[] ∧
      fr5.env[vSzF]? = some (some (.int 32)) ∧
      fr5.env[vBN]? = some (some (.agg #[.ptr e.addr, .int 32, .int 32])) ∧
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr5 :: rest⟩ s1 w1 := by
  -- Step 0: makeView root 0
  have hat0 : AtStmt fr0 blk ⟨sid0, .define vM0 (.makeView ⟨.root 0, #[], plR0.ty⟩ .read)⟩ :=
    ⟨by rw [hfr0_b]; exact hfl, by rw [hfr0_b, hfr0_blk]; exact h0, by rw [hfr0_st, hstmts]; show some (Statement.mk sid0 (.define vM0 (.makeView plR0 .read))) = _; rw [hplR0Eq], hfr0_w⟩
  have hstN0 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rt := rt0) (c := c0) (rest := rest) (s := s1) (w := w) hat0
    (by rw [hfr0_b]; exact hrt0) (by rw [hfr0_r]; rfl) (by rw [hfr0_sz]; exact hvM0lt)
  obtain ⟨fr1, hfr1⟩ : ∃ x, x = (fr0.setVal vM0 (.ref (.cell c0 []))).succ := ⟨_, rfl⟩
  obtain ⟨hfr1_b, hfr1_blk, hfr1_st, hfr1_w, hfr1_p, hfr1_sz, hfr1_r, hfr1_br, hfr1_se⟩ :=
    ea_stepVal_meta hfr1 hfr0_b hfr0_blk hfr0_st hfr0_p hfr0_sz hfr0_r hfr0_br hfr0_se hrtSz hlocR
  rw [← hfr1] at hstN0
  -- Step 1: call apsU / apsN
  have hat1 : AtStmt fr1 blk ⟨sid1, .define vSzN (.call sp1 apsN #[aSz0] #[])⟩ :=
    ⟨by rw [hfr1_b]; exact hfl, by rw [hfr1_b, hfr1_blk]; exact h0, by rw [hfr1_st, hstmts]; rfl, hfr1_w⟩
  have hargsN1 : (#[aSz0] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
      (pure #[.ref (.cell c0 [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr1.env[vM0]? = some (some (.ref (.cell c0 []))) := by
      rw [hfr1, succ_env, setVal_env_self _ (by rw [hfr0_sz]; exact hvM0lt)]
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haSz0, hv, pure_bind, map_pure]
  have hargsU1 : ([.var vObj] : List Fe.Sonatina.Operand).mapM (evalOp envB0) = some [.ptr objBlk 0] := by
    simp [evalOp, hlObj_B0]
  rcases hbody_call_step hbo1 hargsU1 with
    ⟨vals1, stA1, envU1, hcallU1, hbv1, hbo1_1⟩ | ⟨out1, hcallU1, _⟩
  swap
  · have ⟨hret, _⟩ := abiPayloadSize1_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := [])
      hapsOk hobj2_props.1 hobj2_props.2.1 hobj2_props.2.2 hmatchElem hs1_c0 hcallU1
    cases hret
  have hapsBodySome : (nBodyOf P apsN).isSome = true := by
    unfold abiPayloadSizeOk at hapsOk
    cases hbn : bodyOf P apsN with
    | none => simp [hbn] at hapsOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨hoU1, hretN1⟩ := abiPayloadSize1_sound (regionLen := regionLen) (creations := creations) (w := w)
    (rest := { fr1 with work := [], pending := some ⟨.define vSzN, #[]⟩ } :: rest)
    hapsOk hobj2_props.1 hobj2_props.2.1 hobj2_props.2.2 hmatchElem hs1_c0 hcallU1
  obtain ⟨hvalsU1, hstU1⟩ := fout_ret_inj hoU1; rw [hvalsU1] at hbv1; rw [hstU1] at hbo1_1
  have heU1 := bindVals_one_insert hbv1; rw [heU1] at hbo1_1
  have hstN1 := steps_call_body_define hat1 hargsN1 hapsBodySome
    (by rw [hfr1_sz]; exact hvSzNlt) hfr1_p hretN1
  obtain ⟨fr2, hfr2⟩ : ∃ x, x = (fr1.setVal vSzN (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨hfr2_b, hfr2_blk, hfr2_st, hfr2_w, hfr2_p, hfr2_sz, hfr2_r, hfr2_br, hfr2_se⟩ :=
    ea_stepVal_meta hfr2 hfr1_b hfr1_blk hfr1_st hfr1_p hfr1_sz hfr1_r hfr1_br hfr1_se hrtSz hlocR
  rw [← hfr2] at hstN1
  -- Step 2: vSzF = forward vSzN
  have hat2 : AtStmt fr2 blk ⟨sid2, .define vSzF (.forward fSz)⟩ :=
    ⟨by rw [hfr2_b]; exact hfl, by rw [hfr2_b, hfr2_blk]; exact h0, by rw [hfr2_st, hstmts]; rfl, hfr2_w⟩
  have hstN2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s1) (w := w) (val := .int 32) hat2
    (by rw [hfSz, hfr2, succ_env, setVal_env_self _ (by rw [hfr1_sz]; exact hvSzNlt)])
    (by rw [hfr2_sz]; exact hvSzFlt)
  obtain ⟨fr3, hfr3⟩ : ∃ x, x = (fr2.setVal vSzF (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨hfr3_b, hfr3_blk, hfr3_st, hfr3_w, hfr3_p, hfr3_sz, hfr3_r, hfr3_br, hfr3_se⟩ :=
    ea_stepVal_meta hfr3 hfr2_b hfr2_blk hfr2_st hfr2_p hfr2_sz hfr2_r hfr2_br hfr2_se hrtSz hlocR
  rw [← hfr3] at hstN2
  have h3_SzF : fr3.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr3, succ_env, setVal_env_self _ (by rw [hfr2_sz]; exact hvSzFlt)]
  -- Step 3: call alenU / alenN
  have hargsU2 : ([.var vSz] : List Fe.Sonatina.Operand).mapM (evalOp (envB0.insert vSz (.int 256 32))) =
      some [.int 256 32] := by simp [evalOp]
  rcases hbody_call_step hbo1_1 hargsU2 with
    ⟨vals2, stA2, envU2, hcallU2, hbv2, hbo1_2⟩ | ⟨out2, hcallU2, _⟩
  swap
  · have hret := allocationLenU_sound halenU lt_2_256_of_32 hcallU2; cases hret
  have hoU2 := allocationLenU_sound halenU lt_2_256_of_32 hcallU2
  obtain ⟨hvalsU2, hstU2⟩ := fout_ret_inj hoU2; rw [hvalsU2] at hbv2; rw [hstU2] at hbo1_2
  have heU2 := bindVals_one_insert hbv2; rw [heU2] at hbo1_2
  have hat3 : AtStmt fr3 blk ⟨sid3, .define vAlN (.call sp3 alenN #[aAl0] #[])⟩ :=
    ⟨by rw [hfr3_b]; exact hfl, by rw [hfr3_b, hfr3_blk]; exact h0, by rw [hfr3_st, hstmts]; rfl, hfr3_w⟩
  have hargsN3 : (#[aAl0] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
      (pure #[.int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haAl0, h3_SzF, pure_bind, map_pure]
  have halenBodySome : (nBodyOf P alenN).isSome = true := by
    unfold allocationLenNOk at halenN
    cases hbn : bodyOf P alenN with
    | none => simp [hbn] at halenN
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  have hretN3 := allocationLenN_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s1) (w := w) (rest := { fr3 with work := [], pending := some ⟨.define vAlN, #[]⟩ } :: rest)
    halenN (n := 32) lt_2_256_of_32
  have hstN3 := steps_call_body_define hat3 hargsN3 halenBodySome
    (by rw [hfr3_sz]; exact hvAlNlt) hfr3_p hretN3
  obtain ⟨fr4, hfr4⟩ : ∃ x, x = (fr3.setVal vAlN (.int 32)).succ := ⟨_, rfl⟩
  obtain ⟨hfr4_b, hfr4_blk, hfr4_st, hfr4_w, hfr4_p, hfr4_sz, hfr4_r, hfr4_br, hfr4_se⟩ :=
    ea_stepVal_meta hfr4 hfr3_b hfr3_blk hfr3_st hfr3_p hfr3_sz hfr3_r hfr3_br hfr3_se hrtSz hlocR
  have hstN3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s1 w ⟨fr4 :: rest⟩ s1 w := by
    rw [hfr4]; exact hstN3
  have h4_SzF : fr4.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr4, succ_env, setVal_env_ne _ hvAlNnSzF]; exact h3_SzF
  -- Step 4: call mbNewU / mbNewN
  have hargsU3 : ([.var vAl] : List Fe.Sonatina.Operand).mapM
      (evalOp ((envB0.insert vSz (.int 256 32)).insert vAl (.int 256 32))) = some [.int 256 32] := by
    simp [evalOp]
  rcases hbody_call_step hbo1_2 hargsU3 with
    ⟨vals3, st3, envU3, hcallU3, hbv3, hbo1_3⟩ | ⟨out3, hcallU3, _⟩
  swap
  · obtain ⟨_, _, _, _, _, hret, _⟩ := memBufferNew32_sound (regionLen := regionLen) (creations := creations)
      (rest := []) hmbNewOk hrel2_s1 hbud2 hcallU3
    cases hret
  have hat4 : AtStmt fr4 blk ⟨sid4, .define vBN (.call sp4 mbNewN #[aB0] #[])⟩ :=
    ⟨by rw [hfr4_b]; exact hfl, by rw [hfr4_b, hfr4_blk]; exact h0, by rw [hfr4_st, hstmts]; rfl, hfr4_w⟩
  have hargsN4 : (#[aB0] : Array Fe.IR.Operand).mapM (fun o => fr4.value o.value) =
      (pure #[.int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr4.env[vAlN]? = some (some (.int 32)) := by
      rw [hfr4, succ_env, setVal_env_self _ (by rw [hfr3_sz]; exact hvAlNlt)]
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, Frame.value, haB0, hv, pure_bind, map_pure]
  have hmbNewBodySome : (nBodyOf P mbNewN).isSome = true := by
    unfold memBufferNewOk at hmbNewOk
    cases hbn : bodyOf P mbNewN with
    | none => simp [hbn] at hmbNewOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨b, e, w1, st3', G1, hoU3, heG1, hbe, helen, _, hspent1, hG1objs, hG1froz, hblks3, hGle1, hrel3_s1, _, hretN4⟩ :=
    memBufferNew32_sound (regionLen := regionLen) (creations := creations)
      (rest := { fr4 with work := [], pending := some ⟨.define vBN, #[]⟩ } :: rest)
      hmbNewOk hrel2_s1 hbud2 hcallU3
  obtain ⟨hvalsU3, hstU3⟩ := fout_ret_inj hoU3; rw [hvalsU3] at hbv3; rw [hstU3] at hbo1_3
  have heU3 := bindVals_one_insert hbv3; rw [heU3] at hbo1_3
  let mbVal : Value := .agg #[.ptr e.addr, .int 32, .int 32]
  have hstN4 := steps_call_body_define hat4 hargsN4 hmbNewBodySome
    (by rw [hfr4_sz]; exact hvBNlt) hfr4_p hretN4
  obtain ⟨fr5, hfr5⟩ : ∃ x, x = (fr4.setVal vBN mbVal).succ := ⟨_, rfl⟩
  obtain ⟨hfr5_b, hfr5_blk, hfr5_st, hfr5_w, hfr5_p, hfr5_sz, hfr5_r, hfr5_br, hfr5_se⟩ :=
    ea_stepVal_meta hfr5 hfr4_b hfr4_blk hfr4_st hfr4_p hfr4_sz hfr4_r hfr4_br hfr4_se hrtSz hlocR
  rw [← hfr5] at hstN4
  have h5_SzF : fr5.env[vSzF]? = some (some (.int 32)) := by
    rw [hfr5, succ_env, setVal_env_ne _ hvBNnSzF]; exact h4_SzF
  have h5_BN : fr5.env[vBN]? = some (some mbVal) := by
    rw [hfr5, succ_env, setVal_env_self _ (by rw [hfr4_sz]; exact hvBNlt)]
  exact ⟨b, e, w1, st3', G1, fr5, heG1, hbe, helen, hspent1, hG1objs, hG1froz, hblks3, hGle1, hrel3_s1,
    hbo1_3, hfr5_b, hfr5_blk, hfr5_st, hfr5_w, hfr5_p, hfr5_sz, hfr5_r, hfr5_br, hfr5_se, h5_SzF, h5_BN,
    Steps.trans hstN0 (Steps.trans hstN1 (.step hstN2 (Steps.trans hstN3 hstN4)))⟩

/-- `core::abi::encode_alloc<Sol, (T0,)>`: allocates a 32-byte `MemBuffer`, encodes the 1-field static
    tuple into it, and returns the `MemBuffer` with all 32 bytes written. -/
theorem encodeAlloc1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {word : Nat} {rest : List Frame}
    (hok : encodeAllocOk P S.module gU gN 1 = true)
    (hsc : ScalarEncVal vU vN word)
    (hrel : StRel G s w st)
    (hbud : st.heapReq + 32 < heapBudget)
    (hrun : ExecFunc S I gU [.agg [vU]] st o) :
    ∃ (b : Nat) (e : HeapEntry) (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
      o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]] st' ∧
      e ∈ G'.heap ∧ e.block = b ∧ e.len = 32 ∧
      G ≤ G' ∧ G'.spent = G.spent + 32 ∧
      G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
      CellsKeep s.cells.size s s' G G' ∧
      StRel G' s' w' st' ∧
      (∀ j < 32, Written G' b j) ∧
      (∀ k < st.blocks.size, IsObj st k → st'.blocks[k]? = st.blocks[k]?) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.agg #[vN]] #[] rest s w
        (.agg #[.ptr e.addr, .int 32, .int 32]) s' w' := by
  unfold encodeAllocOk at hok
  cases hfU : S.module.func? gU with
  | none => simp [hfU] at hok
  | some fU =>
    cases hbN : bodyOf P gN with
    | none => simp [hfU, hbN] at hok
    | some body =>
      rw [hfU, hbN] at hok; dsimp only at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨hentb, hpc⟩, hrtSz⟩, _⟩, hinsz⟩, hnf⟩, hInRt⟩, hrest⟩ := hok
      cases hi0 : body.inputs[0]? with
      | none => simp [hi0] at hInRt
      | some i0 =>
        cases hrt0 : body.roots[0]? with
        | none => simp [hi0, hrt0] at hInRt
        | some rt0 =>
          cases hrt1 : body.roots[1]? with
          | none => simp [hi0, hrt0, hrt1] at hInRt
          | some rt1 =>
            cases hrt2 : body.roots[2]? with
            | none => simp [hi0, hrt0, hrt1, hrt2] at hInRt
            | some rt2 =>
              rw [hi0, hrt0, hrt1, hrt2] at hInRt; dsimp only at hInRt
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hInRt
              obtain ⟨⟨⟨⟨⟨⟨hi0p, ht0⟩, htyR0⟩, hcR0⟩, hr0Ok⟩, hr1Ok⟩, hr2Ok⟩ := hInRt
              cases hps : fU.params with
              | nil => simp [hps] at hrest
              | cons p0 ps1 =>
                cases ps1 with
                | cons _ _ => simp [hps] at hrest
                | nil =>
                  rcases p0 with ⟨v0, t0⟩
                  cases t0 with | struct tup0 => ?_ | _ => simp [hps] at hrest
                  cases hb0hd : fU.blocks.head? with
                  | none => simp [hps, hb0hd] at hrest
                  | some b0 =>
                    rw [hps, hb0hd] at hrest; dsimp only at hrest
                    simp only [Bool.and_eq_true] at hrest
                    obtain ⟨hph0, hrest0⟩ := hrest
                    split at hrest0; swap; · cases hrest0
                    rename_i vObj snObj tup1 tup2 vObj1 a0 bid1 hbd0 ht0U
                    simp only [Bool.and_eq_true, beq_iff_eq] at hrest0
                    obtain ⟨⟨⟨⟨htup1, htup2⟩, hvObj1⟩, ha0⟩, hrest0'⟩ := hrest0
                    subst tup1; subst tup2; subst vObj1; subst a0
                    cases hlkTup : S.module.structs.lookup tup0 with
                    | none => simp [hlkTup] at hrest0'
                    | some fsTup =>
                      rcases fsTup with _ | ⟨elemTy, _ | _⟩ <;> try (simp [hlkTup] at hrest0'; done)
                      rw [hlkTup] at hrest0'; dsimp only at hrest0'
                      simp only [Bool.and_eq_true] at hrest0'
                      obtain ⟨helemTy, hrest1⟩ := hrest0'
                      cases hb1 : fU.block? bid1 with
                      | none => simp [hb1] at hrest1
                      | some b1 =>
                        rw [hb1] at hrest1; dsimp only at hrest1
                        simp only [Bool.and_eq_true] at hrest1
                        obtain ⟨hph1, hrest1'⟩ := hrest1
                        split at hrest1'; swap; · cases hrest1'
                        rename_i vSz apsU vObj2 vAl alenU vSz1 vBuf snBuf mbNewU vAl1 vPtr mbPtrU vBuf1 vFrm snFrm frpU vPtr1 vSz2 encU vObj3 vFrm1 vBuf2 hbd1 ht1U
                        simp only [Bool.and_eq_true, beq_iff_eq] at hrest1'
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvObj2, hvSz1⟩, hvAl1⟩, hvBuf1⟩, hvPtr1⟩, hvSz2⟩, hvObj3⟩, hvFrm1⟩, hvBuf2⟩, hndU⟩, halenU⟩, hblkN⟩ := hrest1'
                        subst vObj2; subst vSz1; subst vAl1; subst vBuf1; subst vPtr1; subst vSz2; subst vObj3; subst vFrm1; subst vBuf2
                        cases h0 : body.blocks[0]? with
                        | none => simp [h0] at hblkN
                        | some blk =>
                          rw [h0] at hblkN; dsimp only at hblkN
                          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblkN
                          obtain ⟨_, hnb⟩ := hblkN
                          split at hnb; swap; · cases hnb
                          rename_i sid0 vM0 plR0 sid1 vSzN sp1 apsN argsSz effsSz sid2 vSzF fSz sid3 vAlN sp3 alenN argsAl effsAl sid4 vBN sp4 mbNewN argsB effsB sid5 vBF fB sid6 plR1 svB sidD vdB sid8 vM1 plR1' sid9 vPN sp9 mbPtrN argsP effsP sid10 vFN sp10 frpN argsF effsF sid11 plR2 svF sid12 vM0' plR0' sid13 vM2 plR2' sid14 vEnc sp14 encN argsEnc effsEnc sid15 vRet plRet m15 nr hss htm
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
                          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
                            hvM0lt, hvSzNlt⟩, hvSzFlt⟩, hvAlNlt⟩, hvBNlt⟩, hvBFlt⟩, hvM1lt⟩, hvPNlt⟩, hvFNlt⟩, hvM0'lt⟩, hvM2lt⟩, hvEnclt⟩, hvRetlt⟩,
                            hvAlNnSzF⟩, hvBNnSzF⟩, hvBFnSzF⟩, hvM1nSzF⟩, hvPNnSzF⟩, hvBFnBN⟩, hvM2nM0'⟩,
                            hnoopD⟩,
                            hplR0B⟩, hplR0P⟩, hcaSz⟩, hfSz⟩, hcaAl⟩, hcaB⟩, hfB⟩,
                            hplR1B⟩, hplR1P⟩, hsvB⟩, hvdB⟩,
                            hplR1'B⟩, hplR1'P⟩, hcaP⟩, hcaF⟩,
                            hplR2B⟩, hplR2P⟩, hsvF⟩,
                            hplR0'B⟩, hplR0'P⟩, hplR2'B⟩, hplR2'P⟩, hcaEnc⟩,
                            hplRetB⟩, hplRetP⟩, hnr⟩,
                            halenN⟩, hapsOk⟩, hmbNewOk⟩, hmbPtrOk⟩, hfrpOk⟩, hencOk⟩ := hnb
                          obtain ⟨aSz0, rfl, rfl, haSz0⟩ := callArgsIs_1 hcaSz
                          obtain ⟨aAl0, rfl, rfl, haAl0⟩ := callArgsIs_1 hcaAl
                          obtain ⟨aB0, rfl, rfl, haB0⟩ := callArgsIs_1 hcaB
                          obtain ⟨aP0, rfl, rfl, haP0⟩ := callArgsIs_1 hcaP
                          obtain ⟨aF0, aF1, rfl, rfl, haF0, haF1⟩ := callArgsIs_2 hcaF
                          obtain ⟨aE0, aE1, rfl, rfl, haE0, haE1⟩ := callArgsIs_2 hcaEnc
                          have hplR0Eq : plR0 = ⟨.root 0, #[], plR0.ty⟩ := by
                            cases plR0; dsimp only at hplR0B hplR0P ⊢; rw [placeBase_eq_root hplR0B, Array.isEmpty_iff.mp hplR0P]
                          have hplR1Eq : plR1 = ⟨.root 1, #[], plR1.ty⟩ := by
                            cases plR1; dsimp only at hplR1B hplR1P ⊢; rw [placeBase_eq_root hplR1B, Array.isEmpty_iff.mp hplR1P]
                          have hplR1'Eq : plR1' = ⟨.root 1, #[], plR1'.ty⟩ := by
                            cases plR1'; dsimp only at hplR1'B hplR1'P ⊢; rw [placeBase_eq_root hplR1'B, Array.isEmpty_iff.mp hplR1'P]
                          have hplR2Eq : plR2 = ⟨.root 2, #[], plR2.ty⟩ := by
                            cases plR2; dsimp only at hplR2B hplR2P ⊢; rw [placeBase_eq_root hplR2B, Array.isEmpty_iff.mp hplR2P]
                          have hplR0'Eq : plR0' = ⟨.root 0, #[], plR0'.ty⟩ := by
                            cases plR0'; dsimp only at hplR0'B hplR0'P ⊢; rw [placeBase_eq_root hplR0'B, Array.isEmpty_iff.mp hplR0'P]
                          have hplR2'Eq : plR2' = ⟨.root 2, #[], plR2'.ty⟩ := by
                            cases plR2'; dsimp only at hplR2'B hplR2'P ⊢; rw [placeBase_eq_root hplR2'B, Array.isEmpty_iff.mp hplR2'P]
                          have hplRetEq : plRet = ⟨.root 1, #[], plRet.ty⟩ := by
                            cases plRet; dsimp only at hplRetB hplRetP ⊢; rw [placeBase_eq_root hplRetB, Array.isEmpty_iff.mp hplRetP]
                          have hndList : [v0, vObj, vSz, vAl, vBuf, vPtr, vFrm].Nodup := of_decide_eq_true hndU
                          have hne_Obj_0 : vObj ≠ v0 := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.1.1
                          have hne_Al_Sz : vAl ≠ vSz := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.2.1.1
                          have hne_Buf_Obj : vBuf ≠ vObj := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.1.2.2.1
                          have hne_Buf_Sz : vBuf ≠ vSz := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.2.1.2.1
                          have hne_Ptr_Obj : vPtr ≠ vObj := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.1.2.2.2.1
                          have hne_Ptr_Sz : vPtr ≠ vSz := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.2.1.2.2.1
                          have hne_Ptr_Buf : vPtr ≠ vBuf := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.2.2.2.1.1
                          have hne_Frm_Obj : vFrm ≠ vObj := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.1.2.2.2.2
                          have hne_Frm_Buf : vFrm ≠ vBuf := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.2.2.2.1.2
                          have hne_Sz_Obj : vSz ≠ vObj := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.1.1
                          have hne_Al_Obj : vAl ≠ vObj := by simp [List.nodup_cons] at hndList; exact Ne.symm hndList.2.1.2.1
                          rcases hrun with ⟨hfU', hhead0U, hbv0, hblks0⟩
                          rw [hfU] at hfU'; cases hfU'
                          rw [hb0hd] at hhead0U; cases hhead0U
                          rw [hps] at hbv0
                          have hfitsTup0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.agg [vU]) (.struct tup0) = true := by
                            unfold bindVals at hbv0
                            simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
                              List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hbv0
                            split at hbv0
                            · assumption
                            · cases hbv0
                          have hvMatchElem : scalarValMatchesTy vU elemTy := by
                            have hfitsE : Fe.Sonatina.H.Val.fitsIn S.module.structs vU elemTy = true := by
                              simpa [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hlkTup] using hfitsTup0
                            cases elemTy with
                            | int b =>
                              cases hsc with
                              | u256 _ | uint _ _ _ | bool _ =>
                                simp only [Fe.Sonatina.H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hfitsE
                                exact hfitsE.1
                              | struct1 _ => simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.Ty.fieldTys] at hfitsE
                            | struct sn =>
                              unfold isWordOrStruct1U at helemTy
                              cases hlkS : S.module.structs.lookup sn with
                              | none => simp [hlkS] at helemTy
                              | some fsS =>
                                rcases fsS with _ | ⟨ftS, _ | _⟩ <;> try (simp [hlkS] at helemTy; done)
                                cases ftS with
                                | int bS =>
                                  cases hsc with
                                  | struct1 _ => exact trivial
                                  | u256 _ | uint _ _ _ | bool _ =>
                                    simp [Fe.Sonatina.H.Val.fitsIn] at hfitsE
                                | _ => simp [hlkS] at helemTy
                            | _ => simp [isWordOrStruct1U] at helemTy
                          have he0 := bindVals_empty_one hbv0; subst he0
                          have hb0 : fU.block? b0.id = some b0 := by
                            cases hbl : fU.blocks with
                            | nil => simp [hbl] at hb0hd
                            | cons hd tl =>
                              simp [hbl] at hb0hd; subst hb0hd
                              simp [Fe.Sonatina.H.HFunc.block?, hbl]
                          obtain ⟨bo0, hbo0, hcont0⟩ := hblocks_step_body hb0 (List.isEmpty_iff.mp hph0) hblks0
                          rw [hbd0] at hbo0
                          have hszTup0 : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct tup0) = some 32 := by
                            have hszE' : Fe.Sonatina.H.sizeOf S.module.structs 63 elemTy = some 32 := by
                              cases elemTy with
                              | int bits =>
                                unfold isWordOrStruct1U at helemTy; simp only [decide_eq_true_eq] at helemTy
                                simp [Fe.Sonatina.H.sizeOf]
                              | struct sn =>
                                unfold isWordOrStruct1U at helemTy
                                cases hlkS : S.module.structs.lookup sn with
                                | none => simp [hlkS] at helemTy
                                | some fsS =>
                                  rcases fsS with _ | ⟨ftS, _ | _⟩ <;> try (simp [hlkS] at helemTy; done)
                                  cases ftS with
                                  | int bS =>
                                    simp only [hlkS, beq_iff_eq] at helemTy
                                    cases helemTy
                                    simp [Fe.Sonatina.H.sizeOf, hlkS]
                                  | _ => simp [hlkS] at helemTy
                              | _ => simp [isWordOrStruct1U] at helemTy
                            simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.sizeOf, hlkTup, hszE']
                          have hhtTup0 : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct tup0) = true := by
                            have hhtE' : Fe.Sonatina.H.Ty.hType S.module.structs 63 elemTy = true := by
                              cases elemTy with
                              | int bits => unfold isWordOrStruct1U at helemTy; simp [Fe.Sonatina.H.Ty.hType, helemTy]
                              | struct sn =>
                                unfold isWordOrStruct1U at helemTy
                                cases hlkS : S.module.structs.lookup sn with
                                | none => simp [hlkS] at helemTy
                                | some fsS =>
                                  rcases fsS with _ | ⟨ftS, _ | _⟩ <;> try (simp [hlkS] at helemTy; done)
                                  cases ftS with
                                  | int bS =>
                                    simp only [hlkS, beq_iff_eq] at helemTy
                                    cases helemTy
                                    simp [Fe.Sonatina.H.Ty.hType, hlkS, Fe.Sonatina.H.widths]
                                  | _ => simp [hlkS] at helemTy
                              | _ => simp [isWordOrStruct1U] at helemTy
                            simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.Ty.hType, hlkTup, hhtE']
                          obtain ⟨addrO, freshO, envA, ha0U, hf0U, hbvA, hbo0_1⟩ :=
                            hbody_objAlloc_step hbo0 hszTup0
                          have heA := bindVals_one_insert hbvA; subst heA
                          let objBlk : Nat := st.blocks.size
                          let st1 : Fe.Sonatina.H.State := st.allocObj 32 addrO freshO
                          have hobj1 : ObjBlock st1 objBlk 32 := by
                            refine ⟨{ size := 32, bytes := (freshO.map MByte.unw).toArray, addr := addrO, kind := .obj }, ?_, rfl, rfl, by simp [hf0U], lt_2_256_of_32⟩
                            simp [st1, objBlk, Fe.Sonatina.H.State.allocObj]
                          have hblks_lt1 : ∀ k < st.blocks.size, st1.blocks[k]? = st.blocks[k]? := by
                            intro k hk; simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk]
                          have hlObj0 : ((Std.TreeMap.insert (∅ : HEnv) v0 (.agg [vU])).insert vObj (.ptr objBlk 0))[vObj]? =
                              some (.ptr objBlk 0) := Std.TreeMap.getElem?_insert_self
                          have hlV0_0 : ((Std.TreeMap.insert (∅ : HEnv) v0 (.agg [vU])).insert vObj (.ptr objBlk 0))[v0]? =
                              some (.agg [vU]) := by
                            rw [insert_ne hne_Obj_0, Std.TreeMap.getElem?_insert_self]
                          have hrangeObj1 : st1.range (.ptr objBlk 0) 32 = some (.at objBlk 0) := by
                            obtain ⟨blk1, hblk1, _, hsz1, _, _⟩ := hobj1
                            simp [Fe.Sonatina.H.State.range, hblk1, hsz1]
                          have hstStore : stepInst S.ctx I ((Std.TreeMap.insert (∅ : HEnv) v0 (.agg [vU])).insert vObj (.ptr objBlk 0)) st1
                              (.objStore (.struct tup0) (.var vObj) (.var v0)) =
                              .ok [] (st1.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [vU]).cells) := by
                            simp only [stepInst, evalOp, hlObj0, hlV0_0, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
                              Fe.Sonatina.H.HSection.ctx, hhtTup0, hfitsTup0, Bool.and_self, hszTup0, hrangeObj1]
                          obtain ⟨envS, hbvS, hbo0_2⟩ := hbody_inst_ok hbo0_1 hstStore
                          have heS : envS = (Std.TreeMap.insert (∅ : HEnv) v0 (.agg [vU])).insert vObj (.ptr objBlk 0) := by
                            simp [bindVals] at hbvS; exact hbvS.symm
                          subst heS
                          have hbo0Eq := hbody_nil_eq hbo0_2; subst hbo0Eq
                          let st2 : Fe.Sonatina.H.State := st1.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [vU]).cells
                          have hblks_lt2 : ∀ k < st.blocks.size, st2.blocks[k]? = st.blocks[k]? := by
                            intro k hk
                            have hne : k ≠ objBlk := by omega
                            rw [Fe.Sonatina.H.write_blocks_get?]
                            cases h : st1.blocks[k]? with
                            | none => simp [← hblks_lt1 k hk, h]
                            | some b' => simp [hne, ← hblks_lt1 k hk, h]
                          have hrel2 : StRel G s w st2 :=
                            hrel.keepBlocks rfl rfl (by simp [st2, st1, Fe.Sonatina.H.State.write, Fe.Sonatina.H.State.allocObj]) hblks_lt2
                          have hst2_req : st2.heapReq = st.heapReq := rfl
                          have hst2_blksz : objBlk < st2.blocks.size := by
                            simp [st2, st1, objBlk, Fe.Sonatina.H.State.write, Fe.Sonatina.H.State.allocObj]
                          dsimp only at hcont0
                          have hblks1 : ExecBlocks S I fU ((Std.TreeMap.insert ∅ v0 (.agg [vU])).insert vObj (.ptr objBlk 0))
                              (some b0.id) bid1 st2 o := by
                            rcases hcont0 with ⟨d, ht', hnx⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
                            · rw [ht0U] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnx
                            · rw [ht0U] at ht'; simp [stepTerm] at ht'
                            · rw [ht0U] at ht'; simp [stepTerm] at ht'
                          have hbrEq : body.roots = #[rt0, rt1, rt2] := by
                            apply Array.ext
                            · simp [hrtSz]
                            · intro k hk1 _
                              match k with
                              | 0 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt0]; rfl)
                              | 1 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt1]; rfl)
                              | 2 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt2]; rfl)
                              | k + 3 => omega
                          have hbiEq : body.inputs = #[i0] := by
                            apply Array.ext
                            · simp [hinsz]
                            · intro k hk1 _
                              match k with
                              | 0 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hi0]; rfl)
                              | k + 1 => omega
                          have ht0Eq : i0.target = .root 0 := by
                            cases ht : i0.target with
                            | value _ => rw [ht] at ht0; cases ht0
                            | root r =>
                              rw [ht] at ht0; simp only [BEq.beq] at ht0
                              exact congrArg InputTarget.root (beq_iff_eq.mp ht0)
                          have hfl : NoFlags body := simpleNoFlags_noFlags hnf
                          have hent0 := enterEncodeAlloc (host := specHost regionLen creations) (I := I)
                            (v0 := .agg #[vN]) (s := s) (w := w) hbN hpc hbrEq hbiEq hi0p ht0Eq htyR0 hcR0
                            (by cases hk : rt0.kind <;> first | (simp; done) | (rw [hk] at hr0Ok; cases hr0Ok))
                            (by cases hk : rt1.kind <;> first | (simp; done) | (rw [hk] at hr1Ok; cases hr1Ok))
                            (by cases hk : rt2.kind <;> first | (simp; done) | (rw [hk] at hr2Ok; cases hr2Ok))
                            hfl (by rintro ⟨_, h⟩; cases h)
                          let s1 : InterpState :=
                            { s with cells := ((s.cells.push (some (.agg #[vN]))).push none).push none,
                                     tys := ((s.tys.push rt0.ty).push rt1.ty).push rt2.ty }
                          let fr0 : Frame := frame0 gN body #[] s.cells.size
                          let c0 : Nat := s.cells.size
                          let c1 : Nat := s.cells.size + 1
                          let c2 : Nat := s.cells.size + 2
                          have hs1_sz : s1.cells.size = s.cells.size + 3 := by simp [s1]
                          have hkeep1 : CellsKeep s.cells.size s s1 := by
                            have hkA := cellsKeep_push (base := s.cells.size) s (Nat.le_refl _) {} (some (.agg #[vN])) rt0.ty
                            have hkB := cellsKeep_push (base := s.cells.size)
                              { s with cells := s.cells.push (some (.agg #[vN])), tys := s.tys.push rt0.ty }
                              (by simp) {} none rt1.ty
                            have hkC := cellsKeep_push (base := s.cells.size)
                              { s with cells := (s.cells.push (some (.agg #[vN]))).push none, tys := (s.tys.push rt0.ty).push rt1.ty }
                              (by simp; omega) {} none rt2.ty
                            exact cellsKeep_trans hkA (cellsKeep_trans hkB hkC rfl) rfl
                          have hs1_c0 : s1.cells[c0]? = some (some (.agg #[vN])) := by
                            have hlt1 : c0 < (s.cells.push (some (.agg #[vN]))).size := by simp [c0]
                            have hlt2 : c0 < ((s.cells.push (some (.agg #[vN]))).push none).size := by simp [c0]
                            simp only [s1]
                            rw [Array.getElem?_push_lt hlt2, Array.getElem_push_lt hlt1, Array.getElem_push_eq]
                          have hs1_c1 : s1.cells[c1]? = some none := by
                            have hlt2 : c1 < ((s.cells.push (some (.agg #[vN]))).push none).size := by simp [c1]
                            simp only [s1]
                            rw [Array.getElem?_push_lt hlt2]
                            have h2 : ((s.cells.push (some (.agg #[vN]))).push none)[c1]'hlt2 = none := by
                              rw [Array.getElem_push]; simp [c1]
                            exact congrArg some h2
                          have hs1_c2 : s1.cells[c2]? = some none := by
                            simp only [s1, c2]
                            have hsz : ((s.cells.push (some (.agg #[vN]))).push none).size = s.cells.size + 2 := by simp
                            rw [← hsz, Array.getElem?_push_size]
                          have hrel2_s1 : StRel G s1 w st2 := hrel2.keepCells hkeep1
                          have hroots0 : fr0.roots = #[some (.cell c0 []), some (.cell c1 []), some (.cell c2 [])] := by
                            have hk0 : (∃ nm, rt0.kind = .localSlot nm) ∨ (∃ pm, rt0.kind = .paramPlace pm) := by
                              cases hk : rt0.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [hk] at hr0Ok; cases hr0Ok)
                            have hk1 : (∃ nm, rt1.kind = .localSlot nm) ∨ (∃ pm, rt1.kind = .paramPlace pm) := by
                              cases hk : rt1.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [hk] at hr1Ok; cases hr1Ok)
                            have hk2 : (∃ nm, rt2.kind = .localSlot nm) ∨ (∃ pm, rt2.kind = .paramPlace pm) := by
                              cases hk : rt2.kind <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (rw [hk] at hr2Ok; cases hr2Ok)
                            rcases hk0 with ⟨_, h0k⟩ | ⟨_, h0k⟩ <;>
                            rcases hk1 with ⟨_, h1k⟩ | ⟨_, h1k⟩ <;>
                            rcases hk2 with ⟨_, h2k⟩ | ⟨_, h2k⟩ <;>
                            simp [fr0, frame0, hbrEq, rootsFrom, rootRefAt, allocRoot, h0k, h1k, h2k, c0, c1, c2]
                          have hfr0_r0 : fr0.roots[0]? = some (some (.cell c0 [])) := by rw [hroots0]; rfl
                          have hfr0_r1 : fr0.roots[1]? = some (some (.cell c1 [])) := by rw [hroots0]; rfl
                          have hfr0_r2 : fr0.roots[2]? = some (some (.cell c2 [])) := by rw [hroots0]; rfl
                          have hstmts : blk.statements =
                              #[⟨sid0, .define vM0 (.makeView plR0 .read)⟩,
                                ⟨sid1, .define vSzN (.call sp1 apsN #[aSz0] #[])⟩,
                                ⟨sid2, .define vSzF (.forward fSz)⟩,
                                ⟨sid3, .define vAlN (.call sp3 alenN #[aAl0] #[])⟩,
                                ⟨sid4, .define vBN (.call sp4 mbNewN #[aB0] #[])⟩,
                                ⟨sid5, .define vBF (.forward fB)⟩,
                                ⟨sid6, .store plR1 svB⟩,
                                ⟨sidD, .drop (.value vdB)⟩,
                                ⟨sid8, .define vM1 (.makeView plR1' .read)⟩,
                                ⟨sid9, .define vPN (.call sp9 mbPtrN #[aP0] #[])⟩,
                                ⟨sid10, .define vFN (.call sp10 frpN #[aF0, aF1] #[])⟩,
                                ⟨sid11, .store plR2 svF⟩,
                                ⟨sid12, .define vM0' (.makeView plR0' .read)⟩,
                                ⟨sid13, .define vM2 (.makeView plR2' .read)⟩,
                                ⟨sid14, .define vEnc (.call sp14 encN #[aE0, aE1] #[])⟩,
                                ⟨sid15, .define vRet (.load plRet m15)⟩] := by
                            have := congrArg Array.mk hss; simpa using this
                          have hobj2_props : ObjBlock st2 objBlk 32 ∧
                              (st2.cellsAt objBlk 0 32).all MByte.written = true ∧
                              (∀ ty, isWordOrStruct1U S.module ty = true → scalarValMatchesTy vU ty →
                                st2.loadTy S.module.structs objBlk Fe.Sonatina.H.sizeFuel 0 ty = some (vU, 32)) := by
                            have hbase := tempTuple1_store_load (U := S.module) hobj1 hsc helemTy
                              (by cases hsc <;> cases elemTy <;> exact hvMatchElem)
                            refine ⟨hbase.1, hbase.2.1, fun ty hty hm => ?_⟩
                            exact (tempTuple1_store_load (U := S.module) hobj1 hsc hty
                              (by cases hsc <;> cases ty <;> exact hm)).2.2
                          have hplain2 : ∀ c ∈ st2.cellsAt objBlk 0 32, ∃ byte, c = .byte byte :=
                            tempTuple1_plain_bytes hobj1 hsc
                          have hmatchElem : ∀ tupP elemL, S.module.structs.lookup tupP = some [elemL] →
                              isWordOrStruct1U S.module elemL = true →
                              (some elemTy).all (· == elemL) = true →
                              scalarValMatchesTy vU elemL := by
                            intro _ elemL _ _ hexp
                            simp only [Option.all_some, beq_iff_eq] at hexp
                            subst hexp; exact hvMatchElem
                          -- Opaque frame chain fr0..fr16 (O(1) kernel checking!)
                          have hfr0_b : fr0.body = body := rfl
                          have hfr0_blk : fr0.block = 0 := hentb
                          have hfr0_st : fr0.stmt = 0 := rfl
                          have hfr0_w : fr0.work = [] := rfl
                          have hfr0_p : fr0.pending = none := rfl
                          have hfr0_sz : fr0.env.size = body.values.size := by simp [fr0]
                          have hfr0_br : fr0.borrows = #[] := rfl
                          have hfr0_se : fr0.sessions = #[] := rfl
                          have hlocR : ∀ i (hi : i < body.roots.size),
                              (match body.roots[i].kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                            intro i hi
                            have hi3 : i < 3 := by omega
                            have hget : body.roots[i]'hi = (#[rt0, rt1, rt2] : Array RootInfo)[i]'hi3 := by
                              exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hi, hbrEq, Array.getElem?_eq_getElem hi3])
                            rw [hget]
                            match i, hi3 with
                            | 0, _ => change (match rt0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true; cases hk : rt0.kind <;> first | rfl | (rw [hk] at hr0Ok; cases hr0Ok)
                            | 1, _ => change (match rt1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true; cases hk : rt1.kind <;> first | rfl | (rw [hk] at hr1Ok; cases hr1Ok)
                            | 2, _ => change (match rt2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true; cases hk : rt2.kind <;> first | rfl | (rw [hk] at hr2Ok; cases hr2Ok)
                          obtain ⟨bo1, hbo1, hcont1⟩ := hblocks_step_body hb1 (List.isEmpty_iff.mp hph1) hblks1
                          rw [hbd1] at hbo1
                          let envB0 : HEnv := (Std.TreeMap.insert (∅ : HEnv) v0 (.agg [vU])).insert vObj (.ptr objBlk 0)
                          have hlObj_B0 : envB0[vObj]? = some (.ptr objBlk 0) := Std.TreeMap.getElem?_insert_self
                          obtain ⟨b, e, w1, st3', G1, fr5, heG1, hbe, helen, hspent1, hG1objs, hG1froz, hblks3, hGle1, hrel3_s1,
                            hbo1_3, hfr5_b, hfr5_blk, hfr5_st, hfr5_w, hfr5_p, hfr5_sz, hfr5_r, hfr5_br, hfr5_se, h5_SzF, h5_BN, hstMid⟩ :=
                            encodeAlloc1_mid hs1_c0 hrel2_s1 (by rw [hst2_req]; exact hbud) hobj2_props hmatchElem
                              hfl h0 hrtSz hrt0 hlocR hstmts hfr0_b hfr0_blk hfr0_st hfr0_w hfr0_p hfr0_sz hroots0 hfr0_br hfr0_se
                              hvM0lt hvSzNlt hvSzFlt hvAlNlt hvBNlt hvAlNnSzF hvBNnSzF haSz0 hfSz haAl0 haB0 hplR0Eq
                              hapsOk halenU halenN hmbNewOk hlObj_B0 hbo1
                          let envB3 : HEnv := ((envB0.insert vSz (.int 256 32)).insert vAl (.int 256 32)).insert vBuf (.agg [.ptr b 0, .int 256 32, .int 256 32])
                          have hlBuf_B3 : envB3[vBuf]? = some (.agg [.ptr b 0, .int 256 32, .int 256 32]) :=
                            Std.TreeMap.getElem?_insert_self
                          have hlSz_B3 : envB3[vSz]? = some (.int 256 32) := by
                            dsimp only [envB3]
                            rw [insert_ne hne_Buf_Sz, insert_ne hne_Al_Sz, Std.TreeMap.getElem?_insert_self]
                          have hlObj_B3 : envB3[vObj]? = some (.ptr objBlk 0) := by
                            dsimp only [envB3, envB0]
                            rw [insert_ne hne_Buf_Obj, insert_ne hne_Al_Obj, insert_ne hne_Sz_Obj, Std.TreeMap.getElem?_insert_self]
                          obtain ⟨s3, fr16, hoFin, hGle2, hkeepAll, hrel4, hwr4, hstTail, hatRet⟩ :=
                            encodeAlloc1_tail hsc heG1 hbe helen hG1objs hG1froz
                              (fun eo heo => by obtain ⟨_, hx, _⟩ := hrel.objs.cell eo heo; exact (Array.getElem?_eq_some_iff.mp hx).1)
                              rfl rfl rfl hs1_sz hs1_c0 hs1_c1 hs1_c2
                              hkeep1 hrel3_s1 hblks3 hst2_blksz hobj2_props hplain2 hmatchElem hfl h0 hrtSz hrt0 hrt1 hrt2
                              hlocR hstmts htm hfr5_b hfr5_blk hfr5_st hfr5_w hfr5_p hfr5_sz hfr5_r hfr5_br hfr5_se
                              h5_SzF h5_BN hvBFlt hvBNlt hvM1lt hvPNlt hvFNlt hvM0'lt hvM2lt hvEnclt hvRetlt
                              hvBFnSzF hvBFnBN hvM1nSzF hvPNnSzF hvM2nM0' hnoopD hfB hsvB hvdB haP0 haF0 haF1 hsvF haE0 haE1 hnr
                              hplR1Eq hplR1'Eq hplR2Eq hplR0'Eq hplR2'Eq hplRetEq hmbPtrOk hfrpOk hencOk
                              hlBuf_B3 hlSz_B3 hlObj_B3 hne_Ptr_Sz hne_Ptr_Obj hne_Ptr_Buf hne_Frm_Obj hne_Frm_Buf
                              ht1U hbo1_3 hcont1
                          let G2 : W := { G1 with written := (b, 0, 32) :: G1.written }
                          have hobjKeep : ∀ k < st.blocks.size, IsObj st k →
                              (st3'.write (.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells).blocks[k]? = st.blocks[k]? := by
                            intro k hk hok_k
                            have hk_ne_obj : k ≠ objBlk := Nat.ne_of_lt hk
                            have hk_st1 : st1.blocks[k]? = st.blocks[k]? := by
                              change (st.blocks.push _)[k]? = st.blocks[k]?
                              rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
                            have hk_st2 : st2.blocks[k]? = st.blocks[k]? := by
                              change (st1.write (.at objBlk 0) _).blocks[k]? = st.blocks[k]?
                              rw [Fe.Sonatina.H.write_blocks_get?, hk_st1]
                              cases hst_k : st.blocks[k]? with
                              | none => rfl
                              | some blk => simp [hk_ne_obj]
                            have hk_st3 : st3'.blocks[k]? = st.blocks[k]? := by
                              rw [hblks3 k (by omega), hk_st2]
                            obtain ⟨blk_k, hblk_k, hkind_k⟩ := hok_k
                            obtain ⟨mb_b, hmb_b, hkind_b, _⟩ := hrel3_s1.heap.block e heG1
                            rw [hbe] at hmb_b
                            have hk_ne_b : k ≠ b := by
                              intro heq; subst heq
                              rw [hk_st3, hblk_k] at hmb_b
                              cases hmb_b; rw [hkind_k] at hkind_b; cases hkind_b
                            rw [Fe.Sonatina.H.write_blocks_get?, hk_st3, hblk_k]
                            simp [hk_ne_b]
                          refine ⟨b, e, G2, s3, { w1 with memory := (Fe.Sem.natBytes word 32).write 0 w1.memory e.addr 32 },
                            st3'.write (.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells,
                            hoFin, by simpa [G2] using heG1, hbe, helen,
                            W.le_trans hGle1 hGle2, by simpa [G2] using hspent1,
                            by simpa [G2] using hG1objs, by simpa [G2] using hG1froz,
                            hkeepAll, hrel4, hwr4, hobjKeep, ?_⟩
                          refine ⟨fr0, s1, w, fr16, hent0,
                            Steps.trans hstMid hstTail, hatRet⟩

/-- `std::evm::effects::encode_abi_payload<(T0,)>`: 1-call wrapper to `encodeAlloc1_sound`. -/
theorem encodeAbiPayload1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {word : Nat} {rest : List Frame}
    (hok : encodeAbiPayloadOk P S.module gU gN 1 = true)
    (hsc : ScalarEncVal vU vN word)
    (hrel : StRel G s w st)
    (hbud : st.heapReq + 32 < heapBudget)
    (hrun : ExecFunc S I gU [.agg [vU]] st o) :
    ∃ (b : Nat) (e : HeapEntry) (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
      o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]] st' ∧
      e ∈ G'.heap ∧ e.block = b ∧ e.len = 32 ∧
      G ≤ G' ∧ G'.spent = G.spent + 32 ∧
      G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
      CellsKeep s.cells.size s s' G G' ∧
      StRel G' s' w' st' ∧
      (∀ j < 32, Written G' b j) ∧
      (∀ k < st.blocks.size, IsObj st k → st'.blocks[k]? = st.blocks[k]?) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.agg #[vN]] #[] rest s w
        (.agg #[.ptr e.addr, .int 32, .int 32]) s' w' := by
  unfold encodeAbiPayloadOk at hok
  split at hok; swap; · cases hok
  rename_i v0 sn0 b1 body hu hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vR snR eaU a0 vR' blk hbd1 ht1 h0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨ha0, hvR'⟩, _⟩, hnb⟩ := hrest
  subst a0; subst vR'
  split at hnb; swap; · cases hnb
  rename_i sid0 v1 sp0 eaN args1 effs1 nr hss htm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
  obtain ⟨⟨⟨hv1lt, hca1⟩, hnr⟩, heaOk⟩ := hnb
  obtain ⟨a0', rfl, rfl, ha0'⟩ := callArgsIs_1 hca1
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
    exact hsb.1.1.1.1.1.1
  have hv0lt : 0 < body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := .agg #[vN]) hbN hsb (fun _ _ h => by simp at h)
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.agg #[vN])
  have hstmts : blk.statements = #[⟨sid0, .define v1 (.call sp0 eaN #[a0'] #[])⟩] := by
    have := congrArg Array.mk hss; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.call sp0 eaN #[a0'] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargsN : (#[a0'] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.agg #[vN]] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr0.env[0]? = some (some (.agg #[vN])) := by
      dsimp only [fr0]; rw [setVal_env_self _ (by simp [frame0, hv0lt])]
    simp [Frame.value, ha0', hv]
  have heaBodySome : (nBodyOf P eaN).isSome = true := by
    unfold encodeAllocOk at heaOk
    cases hbn : bodyOf P eaN with
    | none => simp [hbn] at heaOk
    | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  have he0 := bindVals_empty_one hbind; subst he0
  obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbd1] at hbo
  have hargsU : ([.var v0] : List Fe.Sonatina.Operand).mapM (evalOp (Std.TreeMap.insert ∅ v0 (.agg [vU]))) =
      some [.agg [vU]] := by simp [evalOp]
  rcases hbody_call_step hbo hargsU with
    ⟨valsC, stC, env1, hcallC, hbv1, hbo1⟩ | ⟨outC, hcallC, _⟩
  swap
  · obtain ⟨_, _, _, _, _, _, hret, _⟩ := encodeAlloc1_sound (regionLen := regionLen) (creations := creations)
      (rest := []) heaOk hsc hrel hbud hcallC
    cases hret
  obtain ⟨b, e, G', s', w', st', hoC, heG', hbe, helen, hGle, hspent', hGobjs, hGfroz, hkeep, hrel', hwr', hobjKeep, hretN⟩ :=
    encodeAlloc1_sound (regionLen := regionLen) (creations := creations)
      (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest) heaOk hsc hrel hbud hcallC
  cases hoC
  have he1 := bindVals_one_insert hbv1; subst he1
  have hboEq := hbody_nil_eq hbo1; subst hboEq
  dsimp only at hcont
  have hoFin : o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]] stC := by
    rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho'⟩ | ⟨_, ht', _⟩
    · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
    · rw [ht1] at ht'
      simp only [stepTerm, evalOp, Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, TRes.ret.injEq] at ht'
      rw [← ht'] at ho'; exact ho'
    · rw [ht1] at ht'; simp [stepTerm, evalOp] at ht'
  have hst0 := steps_call_body_define hat0 hargsN heaBodySome (by simp [fr0, frame0, hv1lt]) rfl hretN
  let fr1 := (fr0.setVal v1 (.agg #[.ptr e.addr, .int 32, .int 32])).succ
  refine ⟨b, e, G', s', w', stC, hoFin, heG', hbe, helen, hGle, hspent', hGobjs, hGfroz, hkeep, hrel', hwr', hobjKeep, ?_⟩
  refine ⟨fr0, s, w, fr1, hent0, hst0, ?_⟩
  refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
    by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], htm,
    by simp only [RetVal, hnr]; dsimp only [fr1]; rw [succ_env, setVal_env_self _ (by simp [fr0, frame0, hv1lt])]⟩

end Fe.Link2.Events
