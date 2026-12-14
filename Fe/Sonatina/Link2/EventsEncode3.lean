import Fe.Sonatina.Link2.EventsEncode2

/-!
# Link 2 M4: Static Scalar/Tuple ABI Encoders & `encode_abi_payload` Soundness

- Section 1: `scalarEncode_sound`, `enterEncodeField`, `encodeFieldStatic_sound`, `tupleEncode1_sound`.
- Section 2: `dynamicPayloadSizeStaticN_sound`, `tuplePayloadSize1_sound`, `abiPayloadSize1_sound`,
  `boundedMaxUsizeN_sound`, `wordToUsizeN_sound`, `allocationLenU_sound`, `allocationLenN_sound`,
  `enterEncodeAlloc`, `encodeAlloc1_sound`, `encodeAbiPayload1_sound`.
-/

namespace Fe.Link2.Events

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Sonatina.H Fe.Link2

@[simp] theorem setVal_sessions (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).sessions = fr.sessions := rfl
@[simp] theorem setVal_borrows (fr : Frame) (v : ValueId) (x : Value) : (fr.setVal v x).borrows = fr.borrows := rfl
@[simp] theorem succ_sessions (fr : Frame) : fr.succ.sessions = fr.sessions := rfl
@[simp] theorem succ_borrows (fr : Frame) : fr.succ.borrows = fr.borrows := rfl
@[simp] theorem goto_sessions (fr : Frame) (j : Nat) : (fr.goto j).sessions = fr.sessions := rfl
@[simp] theorem goto_borrows (fr : Frame) (j : Nat) : (fr.goto j).borrows = fr.borrows := rfl

/-! ## Section 1: Static scalar & 1-tuple ABI encoders -/

/-- `<T as Encode<Sol>>::encode` for a static-word type `T` (`u256`, `bool`/narrow uint,
    or 1-field `u256` wrapper struct such as `Address`): stores `word` at `(b, baseOff)`. -/
theorem scalarEncode_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {b baseOff flen word cFrame : Nat}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {rest : List Frame}
    (hok : scalarEncodeOk P S.module gU gN = true)
    (hsc : ScalarEncVal vU vN word)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfitFrame : 32 ≤ flen) (hflen : flen < 2 ^ 256)
    (hfitHeap : baseOff + 32 ≤ e.len)
    (hc : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + baseOff), .int flen])))
    (hrun : ExecFunc S I gU [vU, .agg [.ptr b baseOff, .int 256 flen]] st o) :
    let G' : W := { G with written := (b, baseOff, baseOff + 32) :: G.written }
    let st' : Fe.Sonatina.H.State := st.write (Fe.Sonatina.H.Range.at b baseOff) (Fe.Sonatina.H.Val.int 256 word).cells
    let w' : World := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + baseOff) 32 }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' b (baseOff + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN #[vN, .ref (.cell cFrame [])] #[] rest s w unitValue s w' := by
  have hwordLt : word < 2 ^ 256 := hsc.lt
  unfold scalarEncodeOk at hok
  split at hok; swap; · cases hok
  rename_i v0 t0 v1 sn1 b1 body hu hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
    exact hsb.1.1.1.1.1.1
  have hvlt : 2 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := vN) (v1 := .ref (.cell cFrame []))
    hbN hsb (fun i _ hc => by simp at hc; subst hc; exact ⟨.cell cFrame [], rfl⟩)
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 vN).setVal 1 (.ref (.cell cFrame []))
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  have hv01 : v0 ≠ v1 := by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h)
  have he0 := bindVals_empty_two hbind; subst he0
  let env0' : HEnv := (({} : HEnv).insert v0 vU).insert v1 (.agg [.ptr b baseOff, .int 256 flen])
  have hl0 : env0'[v0]? = some vU := by
    rw [insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
  have hl1 : env0'[v1]? = some (.agg [.ptr b baseOff, .int 256 flen]) := Std.TreeMap.getElem?_insert_self
  have hfit0 : baseOff + 0 + 32 ≤ e.len := by omega
  have hfitF0 : 0 + 32 ≤ flen := by omega
  split at hrest
  · -- Case 1: u256 direct
    rename_i fswU a1 a0 blk hbd1 ht1 h0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨ht0Eq, ha1⟩, ha0⟩, _⟩, hnb⟩ := hrest
    subst t0; subst a1; subst a0
    split at hnb; swap; · cases hnb
    rename_i sid0 vZ c0 sid1 vR sp1 fswN argsR effsR hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
    obtain ⟨⟨⟨⟨⟨⟨hvZlt, hvRlt⟩, hvZn0⟩, hvZn1⟩, hc0⟩, hcaR⟩, hfswOk⟩ := hnb
    obtain ⟨a0', a1', a2', rfl, rfl, ha0', ha1', ha2'⟩ := callArgsIs_3 hcaR
    have hvUEq : vU = .int 256 word ∧ vN = .int word := by
      unfold bindVals at hbind
      split at hbind; swap; · cases hbind
      rename_i hfits
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hfits
      cases hsc with
      | u256 _ => exact ⟨rfl, rfl⟩
      | @uint bits' _ _ _ _ =>
        have hbits : bits' = 256 := (by simpa [Fe.Sonatina.H.Val.fitsIn] using hfits.2.1 : bits' = 256 ∧ _).1
        subst hbits; exact ⟨rfl, rfl⟩
      | bool _ => simp [Fe.Sonatina.H.Val.fitsIn] at hfits
      | struct1 _ => simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.Ty.fieldTys] at hfits
    obtain ⟨hvU1, hvN1⟩ := hvUEq
    subst hvU1; subst hvN1
    obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbd1] at hbo
    have hargs : ([.var v1, .imm 256 0, .var v0] : List Fe.Sonatina.Operand).mapM (evalOp env0') =
        some [.agg [.ptr b baseOff, .int 256 flen], .int 256 0, .int 256 word] := by
      simp [evalOp, hl1, hl0]
    rcases hbody_call_step hbo hargs with
      ⟨valsC, stC, env1, hcallC, hbv1, hbo1⟩ | ⟨outC, hcallC, _⟩
    swap
    · have ⟨hret, _⟩ := abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := [])
        hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
      cases hret
    have hfswRes := fun restF =>
      abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := restF)
        hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
    obtain ⟨hoC, hGle, hrel', hwr', _⟩ := hfswRes []
    cases hoC
    have he1 := bindVals_nil_keep hbv1; subst he1
    have hboEq := hbody_nil_eq hbo1; subst hboEq
    dsimp only at hcont
    have hretU : o = .ret [] (st.write (Fe.Sonatina.H.Range.at b baseOff) (Fe.Sonatina.H.Val.int 256 word).cells) := by
      rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
      · rw [ht1] at ht'; simp [stepTerm] at ht'
      · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'
        rcases ht' with ⟨rfl, rfl⟩; simpa using ho
      · rw [ht1] at ht'; simp [stepTerm] at ht'
    refine ⟨hretU, by simpa using hGle, by simpa using hrel', by simpa using hwr', ?_⟩
    have hstmts : blk.statements =
        #[⟨sid0, .define vZ (.const c0)⟩,
          ⟨sid1, .define vR (.call sp1 fswN #[a0', a1', a2'] #[])⟩] := by
      have := congrArg Array.mk hss; simpa using this
    have hat0 : AtStmt fr0 blk ⟨sid0, .define vZ (.const c0)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
    have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc0) (by simp [fr0, frame0, hvZlt])
    let fr1 := (fr0.setVal vZ (.int 0)).succ
    have hat1 : AtStmt fr1 blk ⟨sid1, .define vR (.call sp1 fswN #[a0', a1', a2'] #[])⟩ :=
      ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
    have hargs1 : (#[a0', a1', a2'] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
        (pure #[.ref (.cell cFrame []), .int 0, .int word] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, ha0', ha1', ha2', fr1, Frame.setVal, fr0, frame0,
        show 0 < body.values.size by omega, show 1 < body.values.size by omega, hvZlt, hvZn0, hvZn1]
    have hfswBodySome : (nBodyOf P fswN).isSome = true := by
      unfold abiFrameStoreWordOk bodyOf at hfswOk
      cases h : nBodyOf P fswN <;> simp [h] at hfswOk ⊢
    have hfswCall := (hfswRes ({ fr1 with work := [], pending := some ⟨.define vR, #[]⟩ } :: rest)).2.2.2.2
    simp only [Nat.add_zero] at hfswCall
    have hst1 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat1 hargs1 hfswBodySome
      (by simp [fr1, fr0, frame0, hvRlt]) rfl hfswCall
    let fr2 := (fr1.setVal vR unitValue).succ
    refine ⟨fr0, s, w, fr2, hent0, .step hst0 (Steps.trans hst1 (.refl _ _ _)), ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
      by simp [fr2, fr1, fr0, frame0, hentb, h0],
      by simp [fr2, fr1, fr0, frame0, hstmts], htm, rfl⟩
  · -- Case 2: bool / narrow unsigned int (`zext` to `i256`)
    rename_i vW a0 fswU a1 vW' blk hbd1 ht1 h0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨ha0, ha1⟩, hvW'⟩, _⟩, hnb⟩ := hrest
    subst a0; subst a1; subst vW'
    split at hnb; swap; · cases hnb
    rename_i sid0 vZ c0 sid1 vF f0 sid2 vC sc toTy sid3 vR sp3 fswN argsR effsR hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvZlt, hvFlt⟩, hvClt⟩, hvRlt⟩, hvZn0⟩, hvZn1⟩, hvFn1⟩, hvFnZ⟩, hvCn1⟩, hvCnZ⟩, hvFTy⟩, hc0⟩, hf0⟩, hscOp⟩, htoTy⟩, hcaR⟩, hfswOk⟩ := hnb
    obtain ⟨a0', a1', a2', rfl, rfl, ha0', ha1', ha2'⟩ := callArgsIs_3 hcaR
    obtain ⟨tiTo, htiTo, hkindTo⟩ := isIntTy_spec htoTy
    cases ht0C : t0 with
    | int bits =>
      cases hviF : body.values[vF]? with
      | none => rw [ht0C, hviF] at hvFTy; cases bits with | zero => cases hvFTy | succ n => cases n <;> cases hvFTy
      | some viF =>
        have hvUEq : vU = .int bits word := by
          unfold bindVals at hbind
          split at hbind; swap; · cases hbind
          rename_i hfits
          simp only [ht0C, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true] at hfits
          cases hsc with
          | u256 _ =>
            have hbEq : 256 = bits := (by simpa [Fe.Sonatina.H.Val.fitsIn] using hfits.2.1 : 256 = bits ∧ _).1
            subst hbEq; rfl
          | @uint bits' _ _ _ _ =>
            have hbEq : bits' = bits := (by simpa [Fe.Sonatina.H.Val.fitsIn] using hfits.2.1 : bits' = bits ∧ _).1
            subst hbEq; rfl
          | bool _ =>
            have hbEq : 1 = bits := (by simpa [Fe.Sonatina.H.Val.fitsIn] using hfits.2.1 : 1 = bits ∧ _).1
            subst hbEq; rfl
          | struct1 _ => simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.Ty.fieldTys] at hfits
        have hvWne1 : vW ≠ v1 := by
          simp only [hbd1, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
          exact fun h => hnd.2.1 (Or.inl h.symm)
        obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
        rw [hbd1] at hbo
        have hstCast : stepInst S.ctx I env0' st (.base (.cast .zext (.var v0) (.int 256))) =
            .ok [.int 256 word] st := by
          have hw256 : Fe.Sonatina.wrap 256 (word : Int) = word := by
            unfold Fe.Sonatina.wrap; omega
          simp [stepInst, evalOp, hl0, hvUEq, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value,
            Fe.Sonatina.Ty.bits, Fe.Sonatina.H.widths, Fe.Sonatina.H.Val.isScalar,
            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CastOp.eval, hw256]
        obtain ⟨env1, hbv1, hbo1⟩ := hbody_inst_ok hbo hstCast
        have he1 := bindVals_one_insert hbv1; subst he1
        have hl1_1 : (env0'.insert vW (.int 256 word))[v1]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
          rw [insert_ne hvWne1, hl1]
        have hargs : ([.var v1, .imm 256 0, .var vW] : List Fe.Sonatina.Operand).mapM
            (evalOp (env0'.insert vW (.int 256 word))) =
            some [.agg [.ptr b baseOff, .int 256 flen], .int 256 0, .int 256 word] := by
          simp [evalOp, hl1_1]
        rcases hbody_call_step hbo1 hargs with
          ⟨valsC, stC, env2, hcallC, hbv2, hbo2⟩ | ⟨outC, hcallC, _⟩
        swap
        · have ⟨hret, _⟩ := abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := [])
            hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
          cases hret
        have hfswRes := fun restF =>
          abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := restF)
            hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
        obtain ⟨hoC, hGle, hrel', hwr', _⟩ := hfswRes []
        cases hoC
        have he2 := bindVals_nil_keep hbv2; subst he2
        have hboEq := hbody_nil_eq hbo2; subst hboEq
        dsimp only at hcont
        have hretU : o = .ret [] (st.write (Fe.Sonatina.H.Range.at b baseOff) (Fe.Sonatina.H.Val.int 256 word).cells) := by
          rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
          · rw [ht1] at ht'; simp [stepTerm] at ht'
          · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'
            rcases ht' with ⟨rfl, rfl⟩; simpa using ho
          · rw [ht1] at ht'; simp [stepTerm] at ht'
        refine ⟨hretU, by simpa using hGle, by simpa using hrel', by simpa using hwr', ?_⟩
        have hstmts : blk.statements =
            #[⟨sid0, .define vZ (.const c0)⟩,
              ⟨sid1, .define vF (.forward f0)⟩,
              ⟨sid2, .define vC (.scalarCast sc toTy)⟩,
              ⟨sid3, .define vR (.call sp3 fswN #[a0', a1', a2'] #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid0, .define vZ (.const c0)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
          (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc0) (by simp [fr0, frame0, hvZlt])
        let fr1 := (fr0.setVal vZ (.int 0)).succ
        have hat1 : AtStmt fr1 blk ⟨sid1, .define vF (.forward f0)⟩ :=
          ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
        have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
          (s := s) (w := w) (val := vN) hat1
          (by rw [hf0]; simp [fr1, Frame.setVal, fr0, frame0, show 0 < body.values.size by omega, hvZn0])
          (by simp [fr1, fr0, frame0, hvFlt])
        let fr2 := (fr1.setVal vF vN).succ
        have hat2 : AtStmt fr2 blk ⟨sid2, .define vC (.scalarCast sc toTy)⟩ :=
          ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hst2 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w
            ⟨(fr2.setVal vC (.int word)).succ :: rest⟩ s w := by
          have hwrap256 : (Sem.IntTy.mk 256 false).wrap (word : Int) = word := by
            simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
              Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            omega
          cases hsc with
          | bool bv =>
            cases hvUEq
            rw [ht0C, hviF] at hvFTy
            cases htiF : P.types[viF.ty]? with
            | none => simp [htiF] at hvFTy
            | some tiF =>
              simp only [htiF, beq_iff_eq] at hvFTy
              exact step_define_scalarCast_bool (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                (s := s) (w := w) hat2
                (by rw [hscOp]; simp [fr2, Frame.setVal, fr1, fr0, frame0, hvFlt])
                (by rw [hscOp]; simp [fr2, fr1, fr0, frame0, hviF])
                htiF hvFTy htiTo hkindTo (by simp [fr2, fr1, fr0, frame0, hvClt])
          | u256 _ =>
            cases hvUEq
            rw [ht0C, hviF] at hvFTy
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvFTy
            have h := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
              (s := s) (w := w) (srcTy := viF.ty) (bits1 := 256) (sg1 := false) (bits2 := 256) (sg2 := false) (a := word)
              hat2 (by rw [hscOp]; simp [fr2, Frame.setVal, fr1, fr0, frame0, hvFlt])
              (by rw [hscOp]; simp [fr2, fr1, fr0, frame0, hviF]) hvFTy.2 htoTy (by simp [fr2, fr1, fr0, frame0, hvClt])
            simpa [hwrap256] using h
          | uint hb1 _ _ =>
            cases hvUEq
            rw [ht0C, hviF] at hvFTy
            cases hb : bits with
            | zero => omega
            | succ n =>
              cases n with
              | zero => omega
              | succ m =>
                subst hb
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hvFTy
                have h := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                  (s := s) (w := w) (srcTy := viF.ty) (bits1 := m + 2) (sg1 := false) (bits2 := 256) (sg2 := false) (a := word)
                  hat2 (by rw [hscOp]; simp [fr2, Frame.setVal, fr1, fr0, frame0, hvFlt])
                  (by rw [hscOp]; simp [fr2, fr1, fr0, frame0, hviF]) hvFTy.2 htoTy (by simp [fr2, fr1, fr0, frame0, hvClt])
                simpa [hwrap256] using h
          | struct1 _ => cases hvUEq
        let fr3 := (fr2.setVal vC (.int word)).succ
        have hat3 : AtStmt fr3 blk ⟨sid3, .define vR (.call sp3 fswN #[a0', a1', a2'] #[])⟩ :=
          ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], by simp [fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hargs3 : (#[a0', a1', a2'] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
            (pure #[.ref (.cell cFrame []), .int 0, .int word] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, ha0', ha1', ha2', fr3, Frame.setVal, fr2, fr1, fr0, frame0,
            show 1 < body.values.size by omega, hvZlt, hvClt, hvCn1, hvCnZ, hvFn1, hvFnZ, hvZn1]
        have hfswBodySome : (nBodyOf P fswN).isSome = true := by
          unfold abiFrameStoreWordOk bodyOf at hfswOk
          cases h : nBodyOf P fswN <;> simp [h] at hfswOk ⊢
        have hfswCall := (hfswRes ({ fr3 with work := [], pending := some ⟨.define vR, #[]⟩ } :: rest)).2.2.2.2
        simp only [Nat.add_zero] at hfswCall
        have hst3 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s) (w := w) hat3 hargs3 hfswBodySome
          (by simp [fr3, fr2, fr1, fr0, frame0, hvRlt]) rfl hfswCall
        let fr4 := (fr3.setVal vR unitValue).succ
        refine ⟨fr0, s, w, fr4, hent0, .step hst0 (.step hst1 (.step hst2 (Steps.trans hst3 (.refl _ _ _)))), ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
          by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
          by simp [fr4, fr3, fr2, fr1, fr0, frame0, hstmts], htm, rfl⟩
    | _ => rw [ht0C] at hvFTy; cases hvFTy
  · -- Case 3: 1-field wrapper struct (`extract_value v0 0`)
    rename_i vW a0 fswU a1 vW' blk hbd1 ht1 h0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨⟨ht0Ok, ha0⟩, ha1⟩, hvW'⟩, _⟩, hnb⟩ := hrest
    subst a0; subst a1; subst vW'
    split at hnb; swap; · cases hnb
    rename_i sid0 vZ c0 sid1 vWN pv pvPath sid2 vR sp2 fswN argsR effsR hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvZlt, hvWNlt⟩, hvRlt⟩, hvZn0⟩, hvZn1⟩, hvWNn1⟩, hvWNnZ⟩, hc0⟩, hpv⟩, hpvP⟩, hcaR⟩, hfswOk⟩ := hnb
    obtain ⟨a0', a1', a2', rfl, rfl, ha0', ha1', ha2'⟩ := callArgsIs_3 hcaR
    have hpvPEq := projFieldIs_eq hpvP
    cases ht0C : t0 with
    | struct sName =>
      rw [ht0C] at ht0Ok
      have hvUEq : vU = .agg [.int 256 word] ∧ vN = .agg #[.int word] := by
        unfold bindVals at hbind
        split at hbind; swap; · cases hbind
        rename_i hfits
        simp only [ht0C, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at hfits
        cases hsc with
        | struct1 _ => exact ⟨rfl, rfl⟩
        | u256 _ | uint _ _ _ | bool _ => simp [Fe.Sonatina.H.Val.fitsIn] at hfits
      obtain ⟨hvU3, hvN3⟩ := hvUEq
      subst hvU3; subst hvN3
      have hvWne1 : vW ≠ v1 := by
        simp only [hbd1, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
        exact fun h => hnd.2.1 (Or.inl h.symm)
      obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
      rw [hbd1] at hbo
      have hstExt : stepInst S.ctx I env0' st (.extractConst (.var v0) 0) = .ok [.int 256 word] st := by
        simp [stepInst, evalOp, hl0]
      obtain ⟨env1, hbv1, hbo1⟩ := hbody_inst_ok hbo hstExt
      have he1 := bindVals_one_insert hbv1; subst he1
      have hl1_1 : (env0'.insert vW (.int 256 word))[v1]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
        rw [insert_ne hvWne1, hl1]
      have hargs : ([.var v1, .imm 256 0, .var vW] : List Fe.Sonatina.Operand).mapM
          (evalOp (env0'.insert vW (.int 256 word))) =
          some [.agg [.ptr b baseOff, .int 256 flen], .int 256 0, .int 256 word] := by
        simp [evalOp, hl1_1]
      rcases hbody_call_step hbo1 hargs with
        ⟨valsC, stC, env2, hcallC, hbv2, hbo2⟩ | ⟨outC, hcallC, _⟩
      swap
      · have ⟨hret, _⟩ := abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := [])
          hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
        cases hret
      have hfswRes := fun restF =>
        abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (rest := restF)
          hfswOk hrel he hb hfitF0 hflen hfit0 hwordLt hc hcallC
      obtain ⟨hoC, hGle, hrel', hwr', _⟩ := hfswRes []
      cases hoC
      have he2 := bindVals_nil_keep hbv2; subst he2
      have hboEq := hbody_nil_eq hbo2; subst hboEq
      dsimp only at hcont
      have hretU : o = .ret [] (st.write (Fe.Sonatina.H.Range.at b baseOff) (Fe.Sonatina.H.Val.int 256 word).cells) := by
        rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
        · rw [ht1] at ht'; simp [stepTerm] at ht'
        · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'
          rcases ht' with ⟨rfl, rfl⟩; simpa using ho
        · rw [ht1] at ht'; simp [stepTerm] at ht'
      refine ⟨hretU, by simpa using hGle, by simpa using hrel', by simpa using hwr', ?_⟩
      have hstmts : blk.statements =
          #[⟨sid0, .define vZ (.const c0)⟩,
            ⟨sid1, .define vWN (.projectValue pv pvPath)⟩,
            ⟨sid2, .define vR (.call sp2 fswN #[a0', a1', a2'] #[])⟩] := by
        have := congrArg Array.mk hss; simpa using this
      have hat0 : AtStmt fr0 blk ⟨sid0, .define vZ (.const c0)⟩ :=
        ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
      have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
        (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide) hc0) (by simp [fr0, frame0, hvZlt])
      let fr1 := (fr0.setVal vZ (.int 0)).succ
      have hat1 : AtStmt fr1 blk ⟨sid1, .define vWN (.projectValue pv #[.field 0])⟩ := by
        rw [← hpvPEq]; exact ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
      have hst1 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
        (s := s) (w := w) (fields := #[.int word]) (fv := .int word) hat1
        (by rw [hpv]; simp [fr1, Frame.setVal, fr0, frame0, show 0 < body.values.size by omega, hvZn0])
        rfl (by simp [fr1, fr0, frame0, hvWNlt])
      let fr2 := (fr1.setVal vWN (.int word)).succ
      have hat2 : AtStmt fr2 blk ⟨sid2, .define vR (.call sp2 fswN #[a0', a1', a2'] #[])⟩ :=
        ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts], rfl⟩
      have hargs2 : (#[a0', a1', a2'] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
          (pure #[.ref (.cell cFrame []), .int 0, .int word] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp [Frame.value, ha0', ha1', ha2', fr2, Frame.setVal, fr1, fr0, frame0,
          show 1 < body.values.size by omega, hvZlt, hvWNlt, hvWNn1, hvWNnZ, hvZn1]
      have hfswBodySome : (nBodyOf P fswN).isSome = true := by
        unfold abiFrameStoreWordOk bodyOf at hfswOk
        cases h : nBodyOf P fswN <;> simp [h] at hfswOk ⊢
      have hfswCall := (hfswRes ({ fr2 with work := [], pending := some ⟨.define vR, #[]⟩ } :: rest)).2.2.2.2
      simp only [Nat.add_zero] at hfswCall
      have hst2 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
        (rest := rest) (s := s) (w := w) hat2 hargs2 hfswBodySome
        (by simp [fr2, fr1, fr0, frame0, hvRlt]) rfl hfswCall
      let fr3 := (fr2.setVal vR unitValue).succ
      refine ⟨fr0, s, w, fr3, hent0, .step hst0 (.step hst1 (Steps.trans hst2 (.refl _ _ _))), ?_⟩
      refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
        by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0],
        by simp [fr3, fr2, fr1, fr0, frame0, hstmts], htm, rfl⟩
    | _ => rw [ht0C] at ht0Ok; cases ht0Ok
  · cases hrest

/-- If every root in `fr.body.roots` is `.localSlot` or `.paramPlace`, `Frame.setVal` preserves `fr.roots`. -/
theorem setVal_roots_local {fr : Frame} {v : ValueId} {x : Value}
    (hsz : fr.roots.size = fr.body.roots.size)
    (hloc : ∀ i (hi : i < fr.body.roots.size),
      (match (fr.body.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true) :
    (fr.setVal v x).roots = fr.roots := by
  apply Array.ext
  · simp [Frame.setVal, hsz]
  · intro i hi1 hi2
    simp only [Frame.setVal, Array.getElem_map, Array.getElem_zip]
    have h := hloc i (by omega)
    cases hk : (fr.body.roots[i]'(by omega)).kind <;> try (rw [hk] at h; cases h)
    all_goals rfl

/-- Entering `encode_field`: 4 inputs (`0→val 0`, `1→val 1 (cap)`, `2→val 2`, `3→root 0`), 3 local roots. -/
theorem enterEncodeField {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 v2 v3 : Value} {r1 : Ref} {s : InterpState} {w : World}
    {r0 rt1 rt2 : RootInfo} {vi0 vi1 vi2 : ValueInfo} {i0 i1 i2 i3 : Input}
    (hfn : bodyOf P fid = some b)
    (hp : b.paramCount = 4) (hroots : b.roots = #[r0, rt1, rt2])
    (hins : b.inputs = #[i0, i1, i2, i3])
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true) (ht0 : i0.target = .value 0)
    (hi1 : (match i1.input with | .param 1 _ false => true | _ => false) = true) (ht1 : i1.target = .value 1)
    (hi2 : (match i2.input with | .param 2 _ false => true | _ => false) = true) (ht2 : i2.target = .value 2)
    (hi3 : (match i3.input with | .param 3 _ false => true | _ => false) = true) (ht3 : i3.target = .root 0)
    (hv0 : b.values[0]? = some vi0) (hv1 : b.values[1]? = some vi1) (hv2 : b.values[2]? = some vi2)
    (hty0 : P.types[vi0.ty]?.isSome = true) (hty1 : P.types[vi1.ty]?.isSome = true)
    (hty2 : P.types[vi2.ty]?.isSome = true) (htyR0 : P.types[r0.ty]?.isSome = true)
    (hc0 : capTy P vi0.ty = false) (_hc1 : capTy P vi1.ty = true) (hc2 : capTy P vi2.ty = false)
    (hcR0 : capTy P r0.ty = false)
    (hr0 : (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr1 : (match rt1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr2 : (match rt2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hfl : NoFlags b)
    (hnr0 : ¬∃ r, v0 = .ref r) (hnr2 : ¬∃ r, v2 = .ref r) (hnr3 : ¬∃ r, v3 = .ref r) :
    let s1 : InterpState :=
      { s with cells := ((s.cells.push (some v3)).push none).push none,
               tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
    let fr0 : Frame :=
      (((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 (.ref r1)).setVal 2 v2
    EnterOk P host I fid #[v0, .ref r1, v2, v3] #[] s w fr0 s1 w := by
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
      have hv0lt : 0 < b.values.size := (Array.getElem?_eq_some_iff.mp hv0).1
      have hv1lt : 1 < b.values.size := (Array.getElem?_eq_some_iff.mp hv1).1
      have hv2lt : 2 < b.values.size := (Array.getElem?_eq_some_iff.mp hv2).1
      have hlocB : ∀ i (hi : i < b.roots.size),
          (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
        intro i hi
        have hi3' : i < 3 := by rw [hroots] at hi; exact hi
        match i with
        | 0 => simpa [hroots] using hr0
        | 1 => simpa [hroots] using hr1
        | 2 => simpa [hroots] using hr2
      have hbrL : b.roots.toList = [r0, rt1, rt2] := by rw [hroots]
      have hfrInit :
          Frame.mk fid b b.entry 0 (Array.replicate b.values.size none)
            #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])]
            #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) =
          frame0 fid b #[] s.cells.size := by
        have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell s.cells.size []) := by
          cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr0; cases hr0)
        have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
          cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr1; cases hr1)
        have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
          cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr2; cases hr2)
        simp [frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
      let frInit := frame0 fid b #[] s.cells.size
      have hflEq : ((frame0 fid b #[] s.cells.size).applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure (frame0 fid b #[] s.cells.size) :=
        applyFlags_eq (fr := frame0 fid b #[] s.cells.size) hfl _
      have hmat0 : (materialize P vi0.ty v0 : InterpM Fe.EVM.Env World Value) = pure v0 :=
        materialize_nonCap hty0 hc0
      have hmat1 : (materialize P vi1.ty (.ref r1) : InterpM Fe.EVM.Env World Value) = pure (.ref r1) := by
        obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hty1
        unfold materialize
        simp only [typeInfo, hti, expectSome_some, pure_bind]
        cases ti.kind <;> rfl
      have hmat2 : (materialize P vi2.ty v2 : InterpM Fe.EVM.Env World Value) = pure v2 :=
        materialize_nonCap hty2 hc2
      have hmat3 : (materialize P r0.ty v3 : InterpM Fe.EVM.Env World Value) = pure v3 :=
        materialize_nonCap htyR0 hcR0
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hv0, expectSome_some]
      have hvt1 : ((frInit.setVal 0 v0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
        simp [Frame.valueTy, frInit, frame0, hv1, expectSome_some]
      have hvt2 : (((frInit.setVal 0 v0).setVal 1 (.ref r1)).valueTy 2 : InterpM Fe.EVM.Env World TypeId) = pure vi2.ty := by
        simp [Frame.valueTy, frInit, frame0, hv2, expectSome_some]
      have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
      have hdef1 : 1 < (frInit.setVal 0 v0).env.size := by simp [frInit, frame0, hv1lt]
      have hdef2 : 2 < ((frInit.setVal 0 v0).setVal 1 (.ref r1)).env.size := by simp [frInit, frame0, hv2lt]
      have hcellEq :
          (((s.cells.push none).push none).push none).setIfInBounds s.cells.size (some v3) =
          ((s.cells.push (some v3)).push none).push none := by
        apply Array.ext
        · simp
        · intro k hk1 hk2
          rw [Array.getElem_setIfInBounds (by simp at hk1 ⊢; exact hk1)]
          by_cases hke : k = s.cells.size
          · subst hke
            simp only [↓reduceIte]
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
                have hlt2 : s.cells.size + 1 < ((s.cells.push (some v3)).push none).size := by simp
                have he1 : (s.cells.push none).size = s.cells.size + 1 := by simp
                have he2 : (s.cells.push (some v3)).size = s.cells.size + 1 := by simp
                rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt2]
                simp [Array.getElem_push, he1, he2]
              · have h2 : k = s.cells.size + 2 := by simp at hk1; omega
                subst h2
                have he1 : ((s.cells.push none).push none).size = s.cells.size + 2 := by simp
                have he2 : ((s.cells.push (some v3)).push none).size = s.cells.size + 2 := by simp
                simp [Array.getElem_push, he1, he2]
      have hfrInit_roots : frInit.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
        exact congrArg Frame.roots hfrInit.symm
      have hfr0_roots : fr0.roots = frInit.roots := by
        have hsz0 : frInit.roots.size = b.roots.size := by rw [hfrInit_roots, hroots]; rfl
        have h1 : (frInit.setVal 0 v0).roots = frInit.roots := setVal_roots_local hsz0 hlocB
        have h2 : ((frInit.setVal 0 v0).setVal 1 (.ref r1)).roots = frInit.roots := by
          rw [setVal_roots_local (by rw [h1]; exact hsz0) hlocB, h1]
        rw [show fr0 = (((frInit.setVal 0 v0).setVal 1 (.ref r1)).setVal 2 v2) from rfl,
          setVal_roots_local (by rw [h2]; exact hsz0) hlocB, h2]
      have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by
        rw [hfr0_roots, hfrInit_roots]; rfl
      have hr0_get : b.roots[0]? = some r0 := by rw [hroots]; rfl
      have hwc : (writeCell s.cells.size [] v3 : InterpM Fe.EVM.Env World Unit).run
          { s with cells := ((s.cells.push none).push none).push none,
                   tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty } =
          pure ((), s1) := by
        have hltC : s.cells.size < (((s.cells.push none).push none).push none).size := by simp; omega
        have hgetC : (((s.cells.push none).push none).push none)[s.cells.size]'hltC = none := by
          rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        have hsetC : (((s.cells.push none).push none).push none).set s.cells.size (some v3) hltC =
            ((s.cells.push (some v3)).push none).push none := by
          have h := hcellEq; rw [Array.setIfInBounds, dite_eq_left hltC] at h; exact h
        have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run st = pure (st, st) := fun _ => rfl
        have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Fe.EVM.Env World Unit).run st = pure ((), st') := fun _ _ => rfl
        simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hltC, ↓reduceDIte, hgetC,
          List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC, s1]
      cases hi0k : i0.input with
      | effect _ => rw [hi0k] at hi0; cases hi0
      | param k0 sp0 sc0 =>
        rw [hi0k] at hi0
        have hk0 : k0 = 0 ∧ sc0 = false := by
          cases k0 with | zero => cases sc0 <;> simp at hi0 ⊢ | succ _ => cases hi0
        obtain ⟨rfl, rfl⟩ := hk0
        cases hi1k : i1.input with
        | effect _ => rw [hi1k] at hi1; cases hi1
        | param k1 sp1 sc1 =>
          rw [hi1k] at hi1
          have hk1 : k1 = 1 ∧ sc1 = false := by
            cases k1 with | zero => cases hi1 | succ m => cases m with | zero => cases sc1 <;> simp at hi1 ⊢ | succ _ => cases hi1
          obtain ⟨rfl, rfl⟩ := hk1
          cases hi2k : i2.input with
          | effect _ => rw [hi2k] at hi2; cases hi2
          | param k2 sp2 sc2 =>
            rw [hi2k] at hi2
            have hk2 : k2 = 2 ∧ sc2 = false := by
              cases k2 with | zero => cases hi2 | succ m => cases m with | zero => cases hi2 | succ m2 => cases m2 with | zero => cases sc2 <;> simp at hi2 ⊢ | succ _ => cases hi2
            obtain ⟨rfl, rfl⟩ := hk2
            cases hi3k : i3.input with
            | effect _ => rw [hi3k] at hi3; cases hi3
            | param k3 sp3 sc3 =>
              rw [hi3k] at hi3
              have hk3 : k3 = 3 ∧ sc3 = false := by
                cases k3 with | zero => cases hi3 | succ m => cases m with | zero => cases hi3 | succ m2 => cases m2 with | zero => cases hi3 | succ m3 => cases m3 with | zero => cases sc3 <;> simp at hi3 ⊢ | succ _ => cases hi3
              obtain ⟨rfl, rfl⟩ := hk3
              have hg0 : (#[v0, .ref r1, v2, v3] : Array Value)[0]? = some v0 := rfl
              have hg1 : (#[v0, .ref r1, v2, v3] : Array Value)[1]? = some (.ref r1) := rfl
              have hg2 : (#[v0, .ref r1, v2, v3] : Array Value)[2]? = some v2 := rfl
              have hg3 : (#[v0, .ref r1, v2, v3] : Array Value)[3]? = some v3 := rfl
              have hsz4 : (#[v0, .ref r1, v2, v3] : Array Value).size = 4 := rfl
              have hmap3 : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
                  (#[r0, rt1, rt2].mapM f) = (do let a ← f r0; let b ← f rt1; let c ← f rt2; pure #[a, b, c]) := by
                intro f; simp [Array.mapM_eq_mapM_toList]
              have hfold4 : ∀ (f : Frame → Input → InterpM Fe.EVM.Env World Frame) (fr : Frame),
                  (#[i0, i1, i2, i3].foldlM f fr) = (do
                    let fr ← f fr i0
                    let fr ← f fr i1
                    let fr ← f fr i2
                    f fr i3) := by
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
              let stepFn : Frame → Input → InterpM Fe.EVM.Env World Frame := fun fr input => do
                let ty ← match input.target with
                  | .value v => fr.valueTy v
                  | .root r => (·.ty) <$> expectSome "root" #[r0, rt1, rt2][r]?
                let v ← match input.input with
                  | .param index _ sessionCopy => do
                    let arg ← expectSome s!"{func.name}: no argument {index}" #[v0, Value.ref r1, v2, v3][index]?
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
              dsimp only [frInit] at hvt0 hvt1 hvt2 hdef0 hdef1 hdef2
              have hrt0_arr : (#[r0, rt1, rt2] : Array RootInfo)[0]? = some r0 := rfl
              have hs0 : stepFn (frame0 fid b #[] s.cells.size) i0 = pure ((frame0 fid b #[] s.cells.size).setVal 0 v0) := by
                dsimp only [stepFn]; simp only [ht0, hi0k, hvt0, hg0, expectSome_some, pure_bind]
                cases hv0c : v0 with
                | ref r => exact False.elim (hnr0 ⟨r, hv0c⟩)
                | _ => rw [hv0c] at hmat0; simp only [hmat0, pure_bind, define_eq hdef0]
              have hs1 : stepFn ((frame0 fid b #[] s.cells.size).setVal 0 v0) i1 =
                  pure (((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 (.ref r1)) := by
                dsimp only [stepFn]; simp only [ht1, hi1k, hvt1, hg1, expectSome_some, pure_bind]
                cases hr1c : r1 with
                | host sp _ _ => rw [hr1c] at hmat1; cases sp <;> simp only [hmat1, pure_bind, define_eq hdef1]
                | _ => rw [hr1c] at hmat1; simp only [hmat1, pure_bind, define_eq hdef1]
              have hs2 : stepFn (((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 (.ref r1)) i2 = pure fr0 := by
                dsimp only [stepFn]; simp only [ht2, hi2k, hvt2, hg2, expectSome_some, pure_bind]
                cases hv2c : v2 with
                | ref r => exact False.elim (hnr2 ⟨r, hv2c⟩)
                | _ => rw [hv2c] at hmat2; simp only [hmat2, pure_bind, define_eq hdef2, fr0, hv2c]
              have hs3 : stepFn fr0 i3 = (do writeCell s.cells.size [] v3; pure fr0) := by
                dsimp only [stepFn]; simp only [ht3, hi3k, hrt0_arr, hg3, expectSome_some, map_pure, pure_bind, hfr0_r0]
                cases hv3c : v3 with
                | ref r => exact False.elim (hnr3 ⟨r, hv3c⟩)
                | _ => rw [hv3c] at hmat3; simp only [hmat3, pure_bind]
              have hfold_eq : (#[i0, i1, i2, i3].foldlM stepFn (frame0 fid b #[] s.cells.size)) =
                  (do writeCell s.cells.size [] v3; pure fr0) := by
                rw [hfold4, hs0, pure_bind, hs1, pure_bind, hs2, pure_bind, hs3]
              unfold EnterOk
              simp only [Fe.Sem.enter, hfunc, hfk, expectSome_some, pure_bind, hp, hsz4,
                bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroots, hins]
              rw [hmap3]
              rcases hk0 with ⟨_, h0k⟩ | ⟨_, h0k⟩ <;>
              rcases hk1 with ⟨_, h1k⟩ | ⟨_, h1k⟩ <;>
              rcases hk2 with ⟨_, h2k⟩ | ⟨_, h2k⟩ <;>
              (simp only [h0k, h1k, h2k, StateT.run_bind, hncRun, Array.size_push, pure_bind, StateT.run_pure,
                hfrInit, hflEq]
               change ((#[i0, i1, i2, i3].foldlM stepFn (frame0 fid b #[] s.cells.size)).run _).run.exec I w = _
               rw [hfold_eq]
               simp only [StateT.run_bind, hwc, StateT.run_pure, pure_bind, ExceptT.run_pure, Fe.M.exec_pure])
    | _ => simp [hfk] at hnb

/-- `core::abi::encode_field<Sol, T>` for a static-word type `T`:
    slices `[off, off + 32)`, calls `scalarEncode`, returns `tail` unchanged, preserves `CellsKeep`. -/
theorem encodeFieldStatic_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {b baseOff flen off word cFrame : Nat}
    {vU tailU : Fe.Sonatina.H.Val} {vN tailN : Value} {rest : List Frame}
    (hok : encodeFieldStaticOk P S.module gU gN = true)
    (hsc : ScalarEncVal vU vN word)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfitFrame : off + 32 ≤ flen) (hflen : flen < 2 ^ 256)
    (hfitHeap : baseOff + off + 32 ≤ e.len)
    (hc : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + baseOff), .int flen])))
    (hcLt : cFrame < s.cells.size)
    (htailNR : ¬ ∃ r, tailN = .ref r)
    (hrun : ExecFunc S I gU [vU, .agg [.ptr b baseOff, .int 256 flen], .int 256 off, tailU] st o) :
    let G' : W := { G with written := (b, baseOff + off, baseOff + off + 32) :: G.written }
    let st' : Fe.Sonatina.H.State := st.write (Fe.Sonatina.H.Range.at b (baseOff + off)) (Fe.Sonatina.H.Val.int 256 word).cells
    let w' : World := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + baseOff + off) 32 }
    ∃ s',
      o = .ret [tailU] st' ∧
      G ≤ G' ∧
      CellsKeep s.cells.size s s' G G' ∧
      StRel G' s' w' st' ∧
      (∀ j < 32, Written G' b (baseOff + off + j)) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[vN, .ref (.cell cFrame []), .int off, tailN] #[] rest s w tailN s' w' := by
  have hwordLt : word < 2 ^ 256 := hsc.lt
  have hnr0 : ¬ ∃ r, vN = .ref r := by
    cases hsc <;> rintro ⟨_, h⟩ <;> cases h
  have hnr2 : ¬ ∃ r, Value.int off = .ref r := by rintro ⟨_, h⟩; cases h
  unfold encodeFieldStaticOk at hok
  split at hok; swap; · cases hok
  rename_i v0 t0 v1 sn1 v2 v3 sn3 b1 body fU hu hbN hfU
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hentb, hpc⟩, _⟩, hinsz⟩, hrtSz⟩, hnf⟩, hvlt⟩, hInRt⟩, hrest⟩ := hok
  -- Unpack inputs and roots
  cases hi0 : body.inputs[0]? with
  | none => simp [hi0] at hInRt
  | some i0 =>
    cases hi1 : body.inputs[1]? with
    | none => simp [hi0, hi1] at hInRt
    | some i1 =>
      cases hi2 : body.inputs[2]? with
      | none => simp [hi0, hi1, hi2] at hInRt
      | some i2 =>
        cases hi3 : body.inputs[3]? with
        | none => simp [hi0, hi1, hi2, hi3] at hInRt
        | some i3 =>
          rw [hi0, hi1, hi2, hi3] at hInRt; dsimp only at hInRt
          simp only [Bool.and_eq_true] at hInRt
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi0p, ht0⟩, hi1p⟩, ht1⟩, hi2p⟩, ht2⟩, hi3p⟩, ht3⟩, hvalsOk⟩, hrtsOk⟩ := hInRt
          cases hvi0 : body.values[0]? with
          | none => simp [hvi0] at hvalsOk
          | some vi0 =>
            cases hvi1 : body.values[1]? with
            | none => simp [hvi0, hvi1] at hvalsOk
            | some vi1 =>
              cases hvi2 : body.values[2]? with
              | none => simp [hvi0, hvi1, hvi2] at hvalsOk
              | some vi2 =>
                rw [hvi0, hvi1, hvi2] at hvalsOk; dsimp only at hvalsOk
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvalsOk
                obtain ⟨⟨⟨⟨⟨hty0, hty1⟩, hty2⟩, hc0⟩, hc1⟩, hc2⟩ := hvalsOk
                cases hrt0 : body.roots[0]? with
                | none => simp [hrt0] at hrtsOk
                | some rt0 =>
                  cases hrt1 : body.roots[1]? with
                  | none => simp [hrt0, hrt1] at hrtsOk
                  | some rt1 =>
                    cases hrt2 : body.roots[2]? with
                    | none => simp [hrt0, hrt1, hrt2] at hrtsOk
                    | some rt2 =>
                      rw [hrt0, hrt1, hrt2] at hrtsOk; dsimp only at hrtsOk
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrtsOk
                      obtain ⟨⟨⟨⟨htyR0, hcR0⟩, hr0Ok⟩, hr1Ok⟩, hr2Ok⟩ := hrtsOk
                      -- Unpack U blocks
                      split at hrest; swap; · cases hrest
                      rename_i bThen bElse hbd1 ht1U
                      cases hbe : fU.block? bElse with
                      | none => simp [hbe] at hrest
                      | some be =>
                        rw [hbe] at hrest; dsimp only at hrest
                        simp only [Bool.and_eq_true] at hrest
                        obtain ⟨⟨hphE, hbdE⟩, htE⟩ := hrest
                        split at htE; swap; · cases htE
                        rename_i bWork htEeq
                        cases hbw : fU.block? bWork with
                        | none => simp [hbw] at htE
                        | some bw =>
                          rw [hbw] at htE; dsimp only at htE
                          simp only [Bool.and_eq_true] at htE
                          obtain ⟨hphW, hrestW⟩ := htE
                          split at hrestW; swap; · cases hrestW
                          rename_i vSl snSl sliceU a1 a2 encU a0 vSl' a3 hbdW htW
                          simp only [Bool.and_eq_true, beq_iff_eq] at hrestW
                          obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, ha0⟩, hvSl'⟩, ha3⟩, hNblks⟩ := hrestW
                          subst a1; subst a2; subst a0; subst vSl'; subst a3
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
                                -- Unpack nb3
                                split at hok3; swap; · cases hok3
                                rename_i sid30 v32 c32 sid31 vSlN sp31 sliceN argsSl effsSl sid32 plS sv sid33 vMv plV sid34 vE sp34 encN argsE effsE sid35 vRet plR m35 nr3 hss3 htm3
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok3
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv32lt, hvSlNlt⟩, hvMvlt⟩, hvElt⟩, hvRetlt⟩, hv32n0⟩, hv32n1⟩, hv32n2⟩, hvSlNn0⟩, hvMvn0⟩, hc32⟩, hcaSl⟩, hsv⟩, hplSV⟩, hplSP⟩, hplVP⟩, hplSRk⟩, hcaE⟩, hplRB⟩, hplRP⟩, hnr3⟩, hslOk⟩, hencOk⟩ := hok3
                                obtain ⟨as0, as1, as2, rfl, rfl, has0, has1, has2⟩ := callArgsIs_3 hcaSl
                                obtain ⟨ae0, ae1, rfl, rfl, hae0, hae1⟩ := callArgsIs_2 hcaE
                                -- Enter N body to get s1 with 3 new cells!
                                have hbrEq : body.roots = #[rt0, rt1, rt2] := by
                                  apply Array.ext
                                  · simp [hrtSz]
                                  · intro k hk1 hk2
                                    match k with
                                    | 0 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt0]; rfl)
                                    | 1 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt1]; rfl)
                                    | 2 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hrt2]; rfl)
                                    | k + 3 => omega
                                have hbiEq : body.inputs = #[i0, i1, i2, i3] := by
                                  apply Array.ext
                                  · simp [hinsz]
                                  · intro k hk1 hk2
                                    match k with
                                    | 0 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hi0]; rfl)
                                    | 1 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hi1]; rfl)
                                    | 2 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hi2]; rfl)
                                    | 3 => exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hk1, hi3]; rfl)
                                    | k + 4 => omega
                                have hfl : NoFlags body := simpleNoFlags_noFlags hnf
                                have hEqT : ∀ {t1 t2 : InputTarget}, (t1 == t2) = true → t1 = t2 := by
                                  intro t1 t2 h
                                  cases t1 <;> cases t2 <;> simp only [BEq.beq] at h
                                  all_goals first | cases h | (congr 1; exact beq_iff_eq.mp h)
                                have hent0 := enterEncodeField (host := specHost regionLen creations) (I := I)
                                  (v0 := vN) (v2 := .int off) (v3 := tailN) (r1 := .cell cFrame []) (s := s) (w := w)
                                  hbN hpc hbrEq hbiEq hi0p (hEqT ht0) hi1p (hEqT ht1) hi2p (hEqT ht2) hi3p (hEqT ht3)
                                  hvi0 hvi1 hvi2 hty0 hty1 hty2 htyR0 hc0 hc1 hc2 hcR0
                                  (by cases hk : rt0.kind <;> first | (simp; done) | (rw [hk] at hr0Ok; cases hr0Ok)) (by cases hk : rt1.kind <;> first | (simp; done) | (rw [hk] at hr1Ok; cases hr1Ok)) (by cases hk : rt2.kind <;> first | (simp; done) | (rw [hk] at hr2Ok; cases hr2Ok)) hfl hnr0 hnr2 htailNR
                                let s1 : InterpState :=
                                  { s with cells := ((s.cells.push (some tailN)).push none).push none,
                                           tys := ((s.tys.push rt0.ty).push rt1.ty).push rt2.ty }
                                let fr0 : Frame :=
                                  (((frame0 gN body #[] s.cells.size).setVal 0 vN).setVal 1 (.ref (.cell cFrame []))).setVal 2 (.int off)
                                -- Determine rk ∈ {1, 2} for plS / plV
                                have hrkEx : ∃ rk : Nat, (rk = 1 ∨ rk = 2) ∧ plS.base = .root rk ∧ plV.base = .root rk := by
                                  cases hbs : plS.base with
                                  | root rk =>
                                    rw [hbs] at hplSRk hplSV
                                    have h12 : rk = 1 ∨ rk = 2 := by
                                      simp only [Bool.or_eq_true, beq_iff_eq] at hplSRk; exact hplSRk
                                    have hbv : plV.base = .root rk := by
                                      cases hbv' : plV.base with
                                      | root rk' =>
                                        rw [hbv'] at hplSV
                                        have : rk = rk' := beq_iff_eq.mp hplSV
                                        subst this; rfl
                                      | _ => rw [hbv'] at hplSV; cases hplSV
                                    exact ⟨rk, h12, rfl, hbv⟩
                                  | _ => rw [hbs] at hplSRk; cases hplSRk
                                obtain ⟨rk, hrk12, hplSB, hplVB⟩ := hrkEx
                                let cSub : Nat := s.cells.size + rk
                                let s2 : InterpState := { s1 with cells := s1.cells.set! cSub (some (.agg #[.ptr (e.addr + baseOff + off), .int 32])) }
                                -- Preserve StRel and CellsKeep across pushing 3 cells and writing cell cSub (≥ s.cells.size)
                                have hkeep1 : CellsKeep s.cells.size s s1 := by
                                  have hkA := cellsKeep_push (base := s.cells.size) s (Nat.le_refl _) {} (some tailN) rt0.ty
                                  have hkB := cellsKeep_push (base := s.cells.size)
                                    { s with cells := s.cells.push (some tailN), tys := s.tys.push rt0.ty }
                                    (by simp) {} none rt1.ty
                                  have hkC := cellsKeep_push (base := s.cells.size)
                                    { s with cells := (s.cells.push (some tailN)).push none, tys := (s.tys.push rt0.ty).push rt1.ty }
                                    (by simp; omega) {} none rt2.ty
                                  exact cellsKeep_trans hkA (cellsKeep_trans hkB hkC rfl) rfl
                                have hkeep2 : CellsKeep s.cells.size s s2 :=
                                  cellsKeep_trans hkeep1 (cellsKeep_set_ge (base := s.cells.size) (s := s1) (G := {})
                                    (idx := cSub) (v := some (.agg #[.ptr (e.addr + baseOff + off), .int 32]))
                                    (by simp [cSub])) rfl
                                have hs1_cFrame : s1.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + baseOff), .int flen])) := by
                                  rw [hkeep1.2.1 cFrame hcLt (.inr fun ⟨_, hm, _⟩ => nomatch hm)]; exact hc
                                have hs2_cSub : s2.cells[cSub]? = some (some (.agg #[.ptr (e.addr + baseOff + off), .int 32])) := by
                                  have hclt : cSub < s1.cells.size := by simp [s1, cSub]; omega
                                  simp [s2, Array.set!_eq_setIfInBounds, hclt]
                                have hs2_c0 : s2.cells[s.cells.size]? = some (some tailN) := by
                                  have hne : cSub ≠ s.cells.size := by simp [cSub]; omega
                                  have hlt1 : s.cells.size < (s.cells.push (some tailN)).size := by simp
                                  have hlt2 : s.cells.size < ((s.cells.push (some tailN)).push none).size := by simp
                                  simp only [s2, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
                                    ↓reduceIte, s1]
                                  rw [Array.getElem?_push_lt hlt2, Array.getElem_push_lt hlt1, Array.getElem_push_eq]
                                have hrel_s2 : StRel G s2 w st := hrel.keepCells hkeep2
                                -- U execution + callee N returns
                                have hInMem := hrel.heap.inMem e he
                                have hMemLt := hrel.heap.memLt
                                unfold UInt256.size at hMemLt
                                have haddrLt' : e.addr + (baseOff + off) < 2 ^ 256 := by omega
                                have hboff : baseOff + off < 2 ^ 256 := by omega
                                have haddr : (e.addr + baseOff) + off < 2 ^ 256 := by omega
                                have hUandCalls :
                                    let G' : W := { G with written := (b, baseOff + off, baseOff + off + 32) :: G.written }
                                    let st' : Fe.Sonatina.H.State := st.write (Fe.Sonatina.H.Range.at b (baseOff + off)) (Fe.Sonatina.H.Val.int 256 word).cells
                                    let w' : World := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + baseOff + off) 32 }
                                    o = .ret [tailU] st' ∧
                                    G ≤ G' ∧ StRel G' s2 w' st' ∧
                                    (∀ j < 32, Written G' b (baseOff + off + j)) ∧
                                    (∀ restSl, ReturnsTo P (specHost regionLen creations) I sliceN
                                      #[.ref (.cell cFrame []), .int off, .int 32] #[] restSl s1 w
                                      (.agg #[.ptr (e.addr + baseOff + off), .int 32]) s1 w) ∧
                                    (∀ restE, ReturnsTo P (specHost regionLen creations) I encN
                                      #[vN, .ref (.cell cSub [])] #[] restE s2 w unitValue s2 w') := by
                                  obtain ⟨fU', env0, hfU', _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
                                  rw [hfU] at hfU'; cases hfU'
                                  have hndAll := uSingleBlock_nodupAll hu hfU
                                  have hndP : [v0, v1, v2, v3].Nodup := by
                                    simpa using (List.nodup_append.mp hndAll).1
                                  have hv01 : v0 ≠ v1 := by simp at hndP; exact hndP.1.1
                                  have hv02 : v0 ≠ v2 := by simp at hndP; exact hndP.1.2.1
                                  have hv03 : v0 ≠ v3 := by simp at hndP; exact hndP.1.2.2
                                  have hv12 : v1 ≠ v2 := by simp at hndP; exact hndP.2.1.1
                                  have hv13 : v1 ≠ v3 := by simp at hndP; exact hndP.2.1.2
                                  have hv23 : v2 ≠ v3 := by simp at hndP; exact hndP.2.2
                                  have he0 : env0 = (((({} : HEnv).insert v0 vU).insert v1 (.agg [.ptr b baseOff, .int 256 flen])).insert v2 (.int 256 off)).insert v3 tailU := by
                                    unfold bindVals at hbind; split at hbind
                                    · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
                                        Option.some.injEq] at hbind
                                      exact hbind.symm
                                    · cases hbind
                                  subst he0
                                  let env0' : HEnv := (((({} : HEnv).insert v0 vU).insert v1 (.agg [.ptr b baseOff, .int 256 flen])).insert v2 (.int 256 off)).insert v3 tailU
                                  -- b1: empty body, br 0 -> bElse
                                  obtain ⟨bo1, hbo1', hcont1⟩ := hblocks_step_body hb1 hph1 hblks
                                  rw [hbd1] at hbo1'
                                  have hbo1Eq := hbody_nil_eq hbo1'; subst hbo1Eq
                                  dsimp only at hcont1
                                  rcases hcont1 with ⟨d1, ht1', hblksE⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
                                  swap; · rw [ht1U] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                                  swap; · rw [ht1U] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar] at ht1'
                                  rw [ht1U] at ht1'
                                  simp only [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
                                    Fe.Sonatina.H.Val.isScalar, ↓reduceIte, TRes.goto.injEq] at ht1'
                                  subst ht1'
                                  -- be: empty body, jump bWork
                                  obtain ⟨boE, hboE, hcontE⟩ := hblocks_step_body hbe (List.isEmpty_iff.mp hphE) hblksE
                                  rw [List.isEmpty_iff.mp hbdE] at hboE
                                  have hboEEq := hbody_nil_eq hboE; subst hboEEq
                                  dsimp only at hcontE
                                  rcases hcontE with ⟨dE, htE', hblksW⟩ | ⟨_, htE', _⟩ | ⟨_, htE', _⟩
                                  swap; · rw [htEeq] at htE'; simp [stepTerm] at htE'
                                  swap; · rw [htEeq] at htE'; simp [stepTerm] at htE'
                                  rw [htEeq] at htE'; simp only [stepTerm, TRes.goto.injEq] at htE'; subst htE'
                                  -- bw: call sliceU [v1, v2, 32] -> vSl; call encU [v0, vSl]; ret [v3]
                                  have dne : ∀ {v p}, v ∈ bw.body.flatMap (fun s => s.dsts.map (·.1)) → p ∈ [v0, v1, v2, v3] → v ≠ p :=
                                    fun hv hp => nodupAll_dst_ne_param' hndAll hbw hv (by simpa using hp)
                                  have hvSl_ne0 : vSl ≠ v0 := dne (by simp [hbdW]) (by simp)
                                  have hvSl_ne3 : vSl ≠ v3 := dne (by simp [hbdW]) (by simp)
                                  obtain ⟨boW, hboW, hcontW⟩ := hblocks_step_body hbw (List.isEmpty_iff.mp hphW) hblksW
                                  rw [hbdW] at hboW
                                  have hl0 : env0'[v0]? = some vU := by
                                    rw [insert_ne hv03.symm, insert_ne hv02.symm, insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
                                  have hl1 : env0'[v1]? = some (.agg [.ptr b baseOff, .int 256 flen]) := by
                                    rw [insert_ne hv13.symm, insert_ne hv12.symm, Std.TreeMap.getElem?_insert_self]
                                  have hl2 : env0'[v2]? = some (.int 256 off) := by
                                    rw [insert_ne hv23.symm, Std.TreeMap.getElem?_insert_self]
                                  have hl3 : env0'[v3]? = some tailU := Std.TreeMap.getElem?_insert_self
                                  have hargsSl : ([.var v1, .var v2, .imm 256 32] : List Fe.Sonatina.Operand).mapM (evalOp env0') =
                                      some [.agg [.ptr b baseOff, .int 256 flen], .int 256 off, .int 256 32] := by
                                    simp [evalOp, hl1, hl2]
                                  rcases hbody_call_step hboW hargsSl with
                                    ⟨valsSl, stSl, envWa, hcallSl, hbvWa, hboWa⟩ | ⟨outSl, hcallSl, _⟩
                                  swap
                                  · have ⟨hret, _⟩ := abiFrameSlice_sound (regionLen := regionLen) (creations := creations)
                                      (s := s1) (w := w) (rest := []) hslOk hfitFrame hflen hboff haddr hs1_cFrame hcallSl
                                    cases hret
                                  have hslRes := fun restSl =>
                                    abiFrameSlice_sound (regionLen := regionLen) (creations := creations)
                                      (s := s1) (w := w) (rest := restSl) hslOk hfitFrame hflen hboff haddr hs1_cFrame hcallSl
                                  obtain ⟨hoSl, _⟩ := hslRes []
                                  cases hoSl
                                  have heWa := bindVals_one_insert hbvWa; subst heWa
                                  have hl0_Wa : (env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32]))[v0]? = some vU := by
                                    rw [insert_ne hvSl_ne0, hl0]
                                  have hargsEnc : ([.var v0, .var vSl] : List Fe.Sonatina.Operand).mapM
                                      (evalOp (env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32]))) =
                                      some [vU, .agg [.ptr b (baseOff + off), .int 256 32]] := by
                                    simp [evalOp, hl0_Wa]
                                  have hwEq : e.addr + (baseOff + off) = e.addr + baseOff + off := by omega
                                  have hs2_cSub' : s2.cells[cSub]? = some (some (.agg #[.ptr (e.addr + (baseOff + off)), .int 32])) := by
                                    simpa [hwEq] using hs2_cSub
                                  rcases hbody_call_step hboWa hargsEnc with
                                    ⟨valsE, stE, envWb, hcallE, hbvWb, hboWb⟩ | ⟨outE, hcallE, _⟩
                                  swap
                                  · have ⟨hret, _⟩ := scalarEncode_sound (regionLen := regionLen) (creations := creations)
                                      (flen := 32) (rest := []) hencOk hsc hrel_s2 he hb (Nat.le_refl 32) (by decide) hfitHeap hs2_cSub' hcallE
                                    cases hret
                                  have hencRes := fun restE =>
                                    scalarEncode_sound (regionLen := regionLen) (creations := creations)
                                      (flen := 32) (rest := restE) hencOk hsc hrel_s2 he hb (Nat.le_refl 32) (by decide) hfitHeap hs2_cSub' hcallE
                                  obtain ⟨hoE, hGle, hrel', hwr', _⟩ := hencRes []
                                  cases hoE
                                  have heWb := bindVals_nil_keep hbvWb; subst heWb
                                  have hboWEq := hbody_nil_eq hboWb; subst hboWEq
                                  dsimp only at hcontW
                                  have hl3_Wa : (env0'.insert vSl (.agg [.ptr b (baseOff + off), .int 256 32]))[v3]? = some tailU := by
                                    rw [insert_ne hvSl_ne3, hl3]
                                  dsimp only [env0'] at hl3_Wa
                                  rcases hcontW with ⟨_, htW', _⟩ | ⟨vals, htW', ho⟩ | ⟨_, htW', _⟩
                                  · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                                  · rw [htW] at htW'
                                    simp only [stepTerm, evalOp, hl3_Wa, List.mapM_cons, List.mapM_nil, Option.pure_def] at htW'
                                    refine ⟨by rcases htW' with ⟨rfl, rfl⟩; exact ho, hGle, by simpa [hwEq] using hrel',
                                      by simpa [Nat.add_assoc] using hwr',
                                      fun restSl => (hslRes restSl).2,
                                      fun restE => by simpa [hwEq] using (hencRes restE).2.2.2.2⟩
                                  · rw [htW] at htW'; simp [stepTerm, evalOp] at htW'
                                obtain ⟨hretU, hGle, hrel', hwr', hslN, hencN⟩ := hUandCalls
                                have hkeep2' : CellsKeep s.cells.size s s2 G { G with written := (b, baseOff + off, baseOff + off + 32) :: G.written } :=
                                  ⟨hkeep2.1,
                                   fun id hid _ => hkeep2.2.1 id hid (.inr fun ⟨_, hm, _⟩ => nomatch hm),
                                   fun oe hoe _ => ⟨oe, hoe, rfl⟩,
                                   hkeep2.2.2.2⟩
                                refine ⟨s2, hretU, hGle, hkeep2', hrel', hwr', ?_⟩
                                -- N side: nb0 -> nb2 -> nb3
                                -- nb0
                                split at hok0; swap; · cases hok0
                                rename_i sid00 vDyn cDyn cnd0 t0 e0 hss0 htm0
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok0
                                obtain ⟨⟨⟨⟨⟨⟨⟨hvDynlt, hvDyn0⟩, hvDyn1⟩, hvDyn2⟩, hcDyn⟩, hcnd0⟩, he0b⟩, he0e⟩ := hok0
                                have hstmts0 : nb0.statements = #[⟨sid00, .define vDyn (.const cDyn)⟩] := by
                                  have := congrArg Array.mk hss0; simpa using this
                                have hat00 : AtStmt fr0 nb0 ⟨sid00, .define vDyn (.const cDyn)⟩ :=
                                  ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0, hstmts0], rfl⟩
                                have hevDyn : (evalExpr P (specHost regionLen creations) fr0 (.const cDyn) :
                                    InterpM Fe.EVM.Env World (Value × Frame)) = pure (.bool false, fr0) := by
                                  unfold sconstBool? at hcDyn
                                  cases cDyn with
                                  | value cv =>
                                    cases cv with
                                    | bool _ bv =>
                                      simp only [Option.some.injEq] at hcDyn; subst bv; rfl
                                    | _ => cases hcDyn
                                  | ref _ _ ov =>
                                    cases ov with
                                    | none => cases hcDyn
                                    | some cv =>
                                      cases cv with
                                      | bool _ bv =>
                                        simp only [Option.some.injEq] at hcDyn; subst bv; rfl
                                      | _ => cases hcDyn
                                  | _ => cases hcDyn
                                have hst00 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s1) (w := w) hat00 hevDyn (by simp [fr0, frame0, hvDynlt])
                                let fr01 := (fr0.setVal vDyn (.bool false)).succ
                                have hbr0 : StepTo P (specHost regionLen creations) I ⟨fr01 :: rest⟩ s1 w
                                    ⟨(fr01.goto 2) :: rest⟩ s1 w := by
                                  have h := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                                    (fr := fr01) (blk := nb0) (blkT := nb2) (cond := cnd0) (thenT := t0) (elseT := e0) (bVal := false)
                                    (rest := rest) (s := s1) (w := w) hfl
                                    (by simp [fr01, fr0, frame0, hentb, hnb0])
                                    (by simp [fr01, fr0, frame0, hstmts0])
                                    rfl htm0
                                    (by rw [hcnd0]; simp [fr01, Frame.setVal, fr0, frame0, hvDynlt])
                                    (by simp [Array.isEmpty_iff.mp he0e])
                                    (by simp [fr01, fr0, frame0, he0b, hnb2]) hpar2
                                  simpa [he0b] using h
                                -- nb2 -> nb3 (2 possible shapes: empty or 2-stmt unit forward)
                                let fr20 := fr01.goto 2
                                have hnb2_steps : ∃ fr30 : Frame,
                                    Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ s1 w ⟨fr30 :: rest⟩ s1 w ∧
                                    fr30.func = gN ∧ fr30.body = body ∧ fr30.block = 3 ∧ fr30.stmt = 0 ∧
                                    fr30.work = [] ∧ fr30.pending = none ∧ fr30.borrows = #[] ∧ fr30.sessions = #[] ∧
                                    fr30.env.size = body.values.size ∧
                                    fr30.env[0]? = some (some vN) ∧
                                    fr30.env[1]? = some (some (.ref (.cell cFrame []))) ∧
                                    fr30.env[2]? = some (some (.int off)) ∧
                                    fr30.roots = fr0.roots := by
                                  have hfr20_0 : fr20.env[0]? = some (some vN) := by
                                    dsimp only [fr20, fr01]; rw [goto_env, succ_env, setVal_env_ne _ hvDyn0]
                                    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
                                  have hfr20_1 : fr20.env[1]? = some (some (.ref (.cell cFrame []))) := by
                                    dsimp only [fr20, fr01]; rw [goto_env, succ_env, setVal_env_ne _ hvDyn1]
                                    simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
                                  have hfr20_2 : fr20.env[2]? = some (some (.int off)) := by
                                    dsimp only [fr20, fr01]; rw [goto_env, succ_env, setVal_env_ne _ hvDyn2]
                                    simp [fr0, Frame.setVal, frame0, show 2 < body.values.size by omega]
                                  have hlocB : ∀ i (hi : i < body.roots.size),
                                      (match (body.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                                    intro i hi
                                    have hi3' : i < 3 := by rw [hbrEq] at hi; exact hi
                                    match i with
                                    | 0 => simp only [hbrEq]; cases hk : rt0.kind <;> first | (simp [hk]; done) | (rw [hk] at hr0Ok; cases hr0Ok)
                                    | 1 => simp only [hbrEq]; cases hk : rt1.kind <;> first | (simp [hk]; done) | (rw [hk] at hr1Ok; cases hr1Ok)
                                    | 2 => simp only [hbrEq]; cases hk : rt2.kind <;> first | (simp [hk]; done) | (rw [hk] at hr2Ok; cases hr2Ok)
                                  have hinit_roots : (frame0 gN body #[] s.cells.size).roots =
                                      #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
                                    have hbrL : body.roots.toList = [rt0, rt1, rt2] := by rw [hbrEq]
                                    have ha0 : allocRoot #[] rt0 = true ∧ rootRefAt #[] s.cells.size rt0 = some (.cell s.cells.size []) := by
                                      cases hk : rt0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr0Ok; cases hr0Ok)
                                    have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
                                      cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr1Ok; cases hr1Ok)
                                    have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
                                      cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr2Ok; cases hr2Ok)
                                    simp [frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
                                  have hfr0_roots_eq : fr0.roots =
                                      #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
                                    have hsz0 : (frame0 gN body #[] s.cells.size).roots.size = body.roots.size := by
                                      rw [hinit_roots, hbrEq]; rfl
                                    have h1 : ((frame0 gN body #[] s.cells.size).setVal 0 vN).roots =
                                        (frame0 gN body #[] s.cells.size).roots := setVal_roots_local hsz0 hlocB
                                    have h2 : (((frame0 gN body #[] s.cells.size).setVal 0 vN).setVal 1 (.ref (.cell cFrame []))).roots =
                                        (frame0 gN body #[] s.cells.size).roots := by
                                      rw [setVal_roots_local (by rw [h1]; exact hsz0) hlocB, h1]
                                    dsimp only [fr0]
                                    rw [setVal_roots_local (by rw [h2]; exact hsz0) hlocB, h2, hinit_roots]
                                  have hfr0_rsz : fr0.roots.size = body.roots.size := by rw [hfr0_roots_eq, hbrEq]; rfl
                                  have hfr20_rt : fr20.roots = fr0.roots := by
                                    dsimp only [fr20, Frame.goto, fr01, Frame.succ]
                                    exact setVal_roots_local hfr0_rsz hlocB
                                  split at hok2
                                  · -- Empty nb2
                                    rename_i gt2 hss2 htm2
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hok2
                                    obtain ⟨hgt2b, hgt2e⟩ := hok2
                                    have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                                      cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                                    have hstmts2 : nb2.statements = #[] := by
                                      have := congrArg Array.mk hss2; simpa using this
                                    have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := fr20) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s1) (w := w) hfl
                                      (by simp [fr20, fr01, fr0, frame0, hnb2])
                                      (by simp [fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                                      (by simp [fr20, fr01, fr0, frame0, hnb3]) hpar3
                                    exact ⟨fr20.goto 3, .single hgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                      by simp [fr20, fr01, fr0, frame0], hfr20_0, hfr20_1, hfr20_2, hfr20_rt⟩
                                  · -- 2-stmt nb2
                                    rename_i sid20 vu1 sid21 vu2 fu gt2 hss2 htm2
                                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hok2
                                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvu1lt, hvu2lt⟩, hvu1n0⟩, hvu1n1⟩, hvu1n2⟩, hvu2n0⟩, hvu2n1⟩, hvu2n2⟩, hfu⟩, hgt2b⟩, hgt2e⟩ := hok2
                                    have hstmts2 : nb2.statements =
                                        #[⟨sid20, .define vu1 (.const (.value .unit))⟩, ⟨sid21, .define vu2 (.forward fu)⟩] := by
                                      have := congrArg Array.mk hss2; simpa using this
                                    have hat20 : AtStmt fr20 nb2 ⟨sid20, .define vu1 (.const (.value .unit))⟩ :=
                                      ⟨hfl, by simp [fr20, fr01, fr0, frame0, hnb2], by simp [fr20, hstmts2], rfl⟩
                                    have hst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                      (s := s1) (w := w) hat20 (evalExpr_sconstUnit rfl) (by simp [fr20, fr01, fr0, frame0, hvu1lt])
                                    let fr21 := (fr20.setVal vu1 unitValue).succ
                                    have hat21 : AtStmt fr21 nb2 ⟨sid21, .define vu2 (.forward fu)⟩ :=
                                      ⟨hfl, by simp [fr21, fr20, fr01, fr0, frame0, hnb2], by simp [fr21, fr20, hstmts2], rfl⟩
                                    have hst21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                      (s := s1) (w := w) (val := unitValue) hat21
                                      (by rw [hfu]; simp [fr21, Frame.setVal, fr20, fr01, fr0, frame0, hvu1lt])
                                      (by simp [fr21, fr20, fr01, fr0, frame0, hvu2lt])
                                    let fr22 := (fr21.setVal vu2 unitValue).succ
                                    have hgt2Eq : gt2 = ⟨3, #[]⟩ := by
                                      cases gt2; dsimp only at hgt2b hgt2e; rw [hgt2b, Array.isEmpty_iff.mp hgt2e]
                                    have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
                                      (fr := fr22) (blk := nb2) (blkT := nb3) (tgt := 3) (rest := rest) (s := s1) (w := w) hfl
                                      (by simp [fr22, fr21, fr20, fr01, fr0, frame0, hnb2])
                                      (by simp [fr22, fr21, fr20, hstmts2]) rfl (by rw [htm2, hgt2Eq])
                                      (by simp [fr22, fr21, fr20, fr01, fr0, frame0, hnb3]) hpar3
                                    have hfr22_rt : fr22.roots = fr0.roots := by
                                      have h1 : fr21.roots = fr0.roots := by
                                        dsimp only [fr21, Frame.succ]
                                        rw [setVal_roots_local (by rw [hfr20_rt]; exact hfr0_rsz) hlocB, hfr20_rt]
                                      dsimp only [fr22, Frame.succ]
                                      rw [setVal_roots_local (by rw [h1]; exact hfr0_rsz) hlocB, h1]
                                    refine ⟨fr22.goto 3, .step hst20 (.step hst21 (.single hgt)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                      by simp [fr22, fr21, fr20, fr01, fr0, frame0], ?_, ?_, ?_, hfr22_rt⟩
                                    · dsimp only [fr22, fr21]; rw [goto_env, succ_env, setVal_env_ne _ hvu2n0, succ_env, setVal_env_ne _ hvu1n0]; exact hfr20_0
                                    · dsimp only [fr22, fr21]; rw [goto_env, succ_env, setVal_env_ne _ hvu2n1, succ_env, setVal_env_ne _ hvu1n1]; exact hfr20_1
                                    · dsimp only [fr22, fr21]; rw [goto_env, succ_env, setVal_env_ne _ hvu2n2, succ_env, setVal_env_ne _ hvu1n2]; exact hfr20_2
                                  · cases hok2
                                obtain ⟨fr30, hsteps2, h30f, h30b, h30blk, h30st, h30w, h30p, h30br, h30se, h30sz, h30_0, h30_1, h30_2, h30_rt⟩ := hnb2_steps
                                -- Helper for fr30 roots (localSlot/paramPlace roots are never cleared by setVal)
                                have hlocB : ∀ i (hi : i < body.roots.size),
                                    (match (body.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                                  intro i hi
                                  have hi3' : i < 3 := by rw [hbrEq] at hi; exact hi
                                  match i with
                                  | 0 => simp only [hbrEq]; cases hk : rt0.kind <;> first | (simp [hk]; done) | (rw [hk] at hr0Ok; cases hr0Ok)
                                  | 1 => simp only [hbrEq]; cases hk : rt1.kind <;> first | (simp [hk]; done) | (rw [hk] at hr1Ok; cases hr1Ok)
                                  | 2 => simp only [hbrEq]; cases hk : rt2.kind <;> first | (simp [hk]; done) | (rw [hk] at hr2Ok; cases hr2Ok)
                                have hinit_roots : (frame0 gN body #[] s.cells.size).roots =
                                    #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
                                  have hbrL : body.roots.toList = [rt0, rt1, rt2] := by rw [hbrEq]
                                  have ha0 : allocRoot #[] rt0 = true ∧ rootRefAt #[] s.cells.size rt0 = some (.cell s.cells.size []) := by
                                    cases hk : rt0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr0Ok; cases hr0Ok)
                                  have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
                                    cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr1Ok; cases hr1Ok)
                                  have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
                                    cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr2Ok; cases hr2Ok)
                                  simp [frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
                                have hfr0_roots_eq : fr0.roots =
                                    #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
                                  have hsz0 : (frame0 gN body #[] s.cells.size).roots.size = body.roots.size := by
                                    rw [hinit_roots, hbrEq]; rfl
                                  have h1 : ((frame0 gN body #[] s.cells.size).setVal 0 vN).roots =
                                      (frame0 gN body #[] s.cells.size).roots := setVal_roots_local hsz0 hlocB
                                  have h2 : (((frame0 gN body #[] s.cells.size).setVal 0 vN).setVal 1 (.ref (.cell cFrame []))).roots =
                                      (frame0 gN body #[] s.cells.size).roots := by
                                    rw [setVal_roots_local (by rw [h1]; exact hsz0) hlocB, h1]
                                  dsimp only [fr0]
                                  rw [setVal_roots_local (by rw [h2]; exact hsz0) hlocB, h2, hinit_roots]
                                have hfr0_rsz : fr0.roots.size = body.roots.size := by rw [hfr0_roots_eq, hbrEq]; rfl
                                have hsetRootPreserve : ∀ (fr : Frame) v val, fr.body = body → fr.roots = fr0.roots → (fr.setVal v val).roots = fr0.roots := by
                                  intro fr v val hbd hrt
                                  rw [setVal_roots_local (by rw [hbd, hrt]; exact hfr0_rsz) (by rw [hbd]; exact hlocB), hrt]
                                have hroot_rk : fr0.roots[rk]? = some (some (.cell cSub [])) := by
                                  rw [hfr0_roots_eq]; rcases hrk12 with rfl | rfl <;> rfl
                                have hroot_0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by
                                  rw [hfr0_roots_eq]; rfl
                                have hrt_rk : ∃ rti, body.roots[rk]? = some rti := by
                                  rw [hbrEq]; rcases hrk12 with rfl | rfl
                                  · exact ⟨rt1, rfl⟩
                                  · exact ⟨rt2, rfl⟩
                                obtain ⟨rti, hrti⟩ := hrt_rk
                                -- nb3 steps
                                have hstmts3 : nb3.statements =
                                    #[⟨sid30, .define v32 (.const c32)⟩,
                                      ⟨sid31, .define vSlN (.call sp31 sliceN #[as0, as1, as2] #[])⟩,
                                      ⟨sid32, .store plS sv⟩,
                                      ⟨sid33, .define vMv (.makeView plV .read)⟩,
                                      ⟨sid34, .define vE (.call sp34 encN #[ae0, ae1] #[])⟩,
                                      ⟨sid35, .define vRet (.load plR m35)⟩] := by
                                  have := congrArg Array.mk hss3; simpa using this
                                have hat30 : AtStmt fr30 nb3 ⟨sid30, .define v32 (.const c32)⟩ :=
                                  ⟨by rw [h30b]; exact hfl, by rw [h30b, h30blk]; exact hnb3, by rw [h30st, hstmts3]; rfl, h30w⟩
                                have hst30 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                  (s := s1) (w := w) hat30 (sconstInt?_evalExpr (by decide) hc32) (by rw [h30sz]; exact hv32lt)
                                let fr31 := (fr30.setVal v32 (.int 32)).succ
                                have hat31 : AtStmt fr31 nb3 ⟨sid31, .define vSlN (.call sp31 sliceN #[as0, as1, as2] #[])⟩ :=
                                  ⟨by simp [fr31, h30b, hfl], by simp [fr31, h30b, h30blk, hnb3], by simp [fr31, h30st, hstmts3], rfl⟩
                                have hargs31 : (#[as0, as1, as2] : Array Fe.IR.Operand).mapM (fun o => fr31.value o.value) =
                                    (pure #[.ref (.cell cFrame []), .int off, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
                                  have h1 : fr31.env[1]? = some (some (.ref (.cell cFrame []))) := by
                                    dsimp only [fr31]; rw [succ_env, setVal_env_ne _ hv32n1]; exact h30_1
                                  have h2 : fr31.env[2]? = some (some (.int off)) := by
                                    dsimp only [fr31]; rw [succ_env, setVal_env_ne _ hv32n2]; exact h30_2
                                  have h3 : fr31.env[v32]? = some (some (.int 32)) := by
                                    dsimp only [fr31]; rw [succ_env, setVal_env_self _ (by rw [h30sz]; exact hv32lt)]
                                  simp [Frame.value, has0, has1, has2, h1, h2, h3]
                                have hslBodySome : (nBodyOf P sliceN).isSome = true := by
                                  unfold abiFrameSliceOk bodyOf at hslOk
                                  cases h : nBodyOf P sliceN <;> simp [h] at hslOk ⊢
                                have hst31 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                                  (rest := rest) (s := s1) (w := w) hat31 hargs31 hslBodySome
                                  (by simp [fr31, h30sz, hvSlNlt]) (by simp [fr31, Frame.succ, Frame.setVal, h30p])
                                  (hslN ({ fr31 with work := [], pending := some ⟨.define vSlN, #[]⟩ } :: rest))
                                let fr32 := (fr31.setVal vSlN (.agg #[.ptr (e.addr + baseOff + off), .int 32])).succ
                                have hplSEq : plS = ⟨.root rk, #[], plS.ty⟩ := by
                                  cases plS; dsimp only at hplSB hplSP; rw [hplSB, Array.isEmpty_iff.mp hplSP]
                                have hat32 : AtStmt fr32 nb3 ⟨sid32, .store ⟨.root rk, #[], plS.ty⟩ sv⟩ := by
                                  rw [← hplSEq]; exact ⟨by simp [fr32, fr31, h30b, hfl],
                                    by simp [fr32, fr31, h30b, h30blk, hnb3], by simp [fr32, fr31, h30st, hstmts3], rfl⟩
                                have hfr32_rt : fr32.roots = fr0.roots := by
                                  have h31rt : fr31.roots = fr0.roots := hsetRootPreserve fr30 v32 (.int 32) h30b h30_rt
                                  exact hsetRootPreserve fr31 vSlN (.agg #[.ptr (e.addr + baseOff + off), .int 32]) (by simp [fr31, h30b]) h31rt
                                have hst32 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I) (rinfo := rti)
                                  (rest := rest) (s := s1) (w := w) hat32
                                  (by simp [fr32, fr31, h30b, hrti]) (by rw [hfr32_rt]; exact hroot_rk)
                                  (by rw [hsv]; dsimp only [fr32]; rw [succ_env, setVal_env_self _ (by simp [fr31, h30sz, hvSlNlt])])
                                  (by simp [s1, cSub]; omega)
                                let fr33 := fr32.succ
                                have hplVEq : plV = ⟨.root rk, #[], plV.ty⟩ := by
                                  cases plV; dsimp only at hplVB hplVP; rw [hplVB, Array.isEmpty_iff.mp hplVP]
                                have hat33 : AtStmt fr33 nb3 ⟨sid33, .define vMv (.makeView ⟨.root rk, #[], plV.ty⟩ .read)⟩ := by
                                  rw [← hplVEq]; exact ⟨by simp [fr33, fr32, fr31, h30b, hfl],
                                    by simp [fr33, fr32, fr31, h30b, h30blk, hnb3], by simp [fr33, fr32, fr31, h30st, hstmts3], rfl⟩
                                have hst33 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I) (rt := rti) (c := cSub)
                                  (rest := rest) (s := s2) (w := w) hat33
                                  (by simp [fr33, fr32, fr31, h30b, hrti]) (by simp [fr33, Frame.succ, hfr32_rt, hroot_rk])
                                  (by simp [fr33, fr32, fr31, h30sz, hvMvlt])
                                let fr34 := (fr33.setVal vMv (.ref (.cell cSub []))).succ
                                have hat34 : AtStmt fr34 nb3 ⟨sid34, .define vE (.call sp34 encN #[ae0, ae1] #[])⟩ :=
                                  ⟨by simp [fr34, fr33, fr32, fr31, h30b, hfl],
                                   by simp [fr34, fr33, fr32, fr31, h30b, h30blk, hnb3],
                                   by simp [fr34, fr33, fr32, fr31, h30st, hstmts3], rfl⟩
                                have hargs34 : (#[ae0, ae1] : Array Fe.IR.Operand).mapM (fun o => fr34.value o.value) =
                                    (pure #[vN, .ref (.cell cSub [])] : InterpM Fe.EVM.Env World (Array Value)) := by
                                  have h0' : fr34.env[0]? = some (some vN) := by
                                    dsimp only [fr34, fr33, fr32, fr31]
                                    rw [succ_env, setVal_env_ne _ hvMvn0, succ_env, succ_env, setVal_env_ne _ hvSlNn0,
                                      succ_env, setVal_env_ne _ hv32n0]; exact h30_0
                                  have hmv' : fr34.env[vMv]? = some (some (.ref (.cell cSub []))) := by
                                    dsimp only [fr34]; rw [succ_env, setVal_env_self _ (by simp [fr33, fr32, fr31, h30sz, hvMvlt])]
                                  simp [Frame.value, hae0, hae1, h0', hmv']
                                have hencBodySome : (nBodyOf P encN).isSome = true := by
                                  unfold scalarEncodeOk bodyOf at hencOk
                                  cases h : nBodyOf P encN <;> simp [h] at hencOk ⊢
                                have hst34 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
                                  (rest := rest) (s := s2) (w := w) hat34 hargs34 hencBodySome
                                  (by simp [fr34, fr33, fr32, fr31, h30sz, hvElt]) (by simp [fr34, fr33, fr32, fr31, Frame.succ, Frame.setVal, h30p])
                                  (hencN ({ fr34 with work := [], pending := some ⟨.define vE, #[]⟩ } :: rest))
                                let fr35 := (fr34.setVal vE unitValue).succ
                                have hplREq : plR = ⟨.root 0, #[], plR.ty⟩ := by
                                  cases plR with | mk pb pp pt =>
                                  dsimp only at hplRB hplRP
                                  have hpb : pb = .root 0 := by
                                    cases pb with | root k => exact congrArg _ (beq_iff_eq.mp hplRB) | _ => cases hplRB
                                  rw [hpb, Array.isEmpty_iff.mp hplRP]
                                have hat35 : AtStmt fr35 nb3 ⟨sid35, .define vRet (.load ⟨.root 0, #[], plR.ty⟩ m35)⟩ := by
                                  rw [← hplREq]; exact ⟨by simp [fr35, fr34, fr33, fr32, fr31, h30b, hfl],
                                    by simp [fr35, fr34, fr33, fr32, fr31, h30b, h30blk, hnb3],
                                    by simp [fr35, fr34, fr33, fr32, fr31, h30st, hstmts3], rfl⟩
                                have hfr35_rt : fr35.roots = fr0.roots := by
                                  have h34rt : fr34.roots = fr0.roots :=
                                    hsetRootPreserve fr33 vMv (.ref (.cell cSub [])) (by simp [fr33, fr32, fr31, h30b]) hfr32_rt
                                  exact hsetRootPreserve fr34 vE unitValue (by simp [fr34, fr33, fr32, fr31, h30b]) h34rt
                                have hst35 := steps_load_rootK (P := P) (host := specHost regionLen creations) (I := I) (rinfo := rt0)
                                  (rest := rest) (s := s2)
                                  (w := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + baseOff + off) 32 })
                                  hat35 (by simp [fr35, fr34, fr33, fr32, fr31, h30b, hrt0])
                                  (by rw [hfr35_rt]; exact hroot_0) hs2_c0 (by simp [fr35, fr34, fr33, fr32, fr31, h30sz, hvRetlt])
                                let fr36 := (fr35.setVal vRet tailN).succ
                                refine ⟨fr0, s1, w, fr36, hent0,
                                  .step hst00 (.step hbr0 (Steps.trans hsteps2 (.step hst30
                                    (Steps.trans hst31 (Steps.trans hst32 (Steps.trans hst33
                                      (Steps.trans hst34 (Steps.trans hst35 (.refl _ _ _))))))))), ?_⟩
                                refine ⟨rfl,
                                  by simp [fr36, fr35, fr34, fr33, fr32, fr31, h30se],
                                  by simp [fr36, fr35, fr34, fr33, fr32, fr31, h30br],
                                  fun _ => by rw [applyFlags_eq (by simp [fr36, fr35, fr34, fr33, fr32, fr31, h30b, hfl]) _]; rfl,
                                  nb3, some nr3,
                                  by simp [fr36, fr35, fr34, fr33, fr32, fr31, h30b, h30blk, hnb3],
                                  by simp [fr36, fr35, fr34, fr33, fr32, fr31, h30st, hstmts3],
                                  htm3, by simp only [RetVal, hnr3]; dsimp only [fr36]; rw [succ_env, setVal_env_self _ (by simp [fr35, fr34, fr33, fr32, fr31, h30sz, hvRetlt])]⟩

/-- Unpack `tupleEncodeU? U gU 1 = some (tailU, [efU])` cleanly without binder-order fragility. -/
theorem tupleEncodeU?_1_spec {U : HModule} {gU tailU efU : String}
    {expectedElem : Option Fe.Sonatina.Ty}
    (h : tupleEncodeU? U gU 1 expectedElem = some (tailU, [efU])) :
    ∃ v0 sn0 v1 sn1 b1 vProj tProj tupP vTailU snTail vValU tValU elemL vEfU snEf,
      uSingleBlock? U gU = some ([(v0, .objRef (.struct sn0)), (v1, .struct sn1)], b1) ∧
      b1.term = .base (.ret []) ∧
      b1.body =
[⟨[(vProj, .objRef tProj)], .objProj (.struct tupP) (.var v0) [.imm 256 0]⟩,
 ⟨[(vTailU, .struct snTail)], .base (.call tailU [.var v1, .imm 256 32])⟩,
 ⟨[(vValU, tValU)], .objLoad elemL (.var vProj)⟩,
 ⟨[(vEfU, .struct snEf)], .base (.call efU [.var vValU, .var v1, .imm 256 0, .var vTailU])⟩] ∧
      U.structs.lookup tupP = some [elemL] ∧
      isWordOrStruct1U U elemL = true ∧
      expectedElem.all (· == elemL) = true := by
  unfold tupleEncodeU? at h
  cases hu : uSingleBlock? U gU with
  | none => simp [hu] at h
  | some p =>
    rcases p with ⟨ps, b1⟩
    rw [hu] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    rcases ps with _ | ⟨⟨v0, t0⟩, _ | ⟨⟨v1, t1⟩, _ | _⟩⟩ <;> try (simp at h; done)
    cases t0 with | objRef t0' => ?_ | _ => simp at h
    cases t0' with | struct sn0 => ?_ | _ => simp at h
    cases t1 with | struct sn1 => ?_ | _ => simp at h
    cases ht1 : b1.term with | base bt1 => ?_ | _ => simp [ht1] at h
    cases bt1 with | ret rvs => ?_ | _ => simp [ht1] at h
    cases rvs with | nil => ?_ | cons _ _ => simp [ht1] at h
    rw [ht1] at h; dsimp only at h
    generalize ha : (1 : Nat) = ar at h
    generalize hbd : b1.body = bd at h
    split at h; swap; · cases h
    split at h; swap; · cases h
    rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hlkP⟩, helemL⟩, hexp⟩
    exact ⟨_, _, _, _, b1, _, _, _, _, _, _, _, _, _, _, rfl, ht1, hbd, hlkP, helemL, hexp⟩

def scalarValMatchesTy (vU : Fe.Sonatina.H.Val) (ty : Fe.Sonatina.Ty) : Prop :=
  match vU, ty with
  | .int b1 _, .int b2 => b1 = b2
  | .agg [.int 256 _], .struct _ => True
  | _, _ => False

/-- `<(T0,) as Encode<Sol>>::encode`: encodes a 1-field static-word tuple into `AbiFrame` at offset 0. -/
theorem tupleEncode1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {b objBlk word cTup cFrame : Nat}
    {vU : Fe.Sonatina.H.Val} {vN : Value} {rest : List Frame}
    {expectedElem : Option Fe.Sonatina.Ty}
    (hok : tupleEncodeOk P S.module gU gN 1 expectedElem = true)
    (hsc : ScalarEncVal vU vN word)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b) (hlen : 32 ≤ e.len)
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
    (hcFrame : s.cells[cFrame]? = some (some (.agg #[.ptr e.addr, .int 32])))
    (hcFrameLt : cFrame < s.cells.size)
    (hrun : ExecFunc S I gU [.ptr objBlk 0, .agg [.ptr b 0, .int 256 32]] st o) :
    let G' : W := { G with written := (b, 0, 32) :: G.written }
    let st' : Fe.Sonatina.H.State := st.write (Fe.Sonatina.H.Range.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells
    let w' : World := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory e.addr 32 }
    ∃ s',
      o = .ret [] st' ∧
      G ≤ G' ∧
      CellsKeep s.cells.size s s' G G' ∧
      StRel G' s' w' st' ∧
      (∀ j < 32, Written G' b j) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cTup []), .ref (.cell cFrame [])] #[] rest s w unitValue s' w' := by
  unfold tupleEncodeOk at hok
  split at hok; swap; · cases hok
  rename_i tailU efU body hteU hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, hsb⟩, _⟩, hcap0⟩, hrest⟩ := hok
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
      rw [h0] at hrest; dsimp only at hrest
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hrest
      obtain ⟨_, hnb⟩ := hrest
      split at hnb; swap; · cases hnb
      rename_i sid0 vB plB provB sid1 v0c c0 sid2 v32 c32 sid3 vTail sp3 tailN argsT effsT sid4 vVal plL m4 sid5 vEf sp5 efN argsEf effsEf sid6 vEnd hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvBlt, hv0clt⟩, hv32lt⟩, hvTaillt⟩, hvVallt⟩, hvEflt⟩, hvBn0⟩, hvBn1⟩, hv0cn1⟩, hv0cnB⟩, hv32n1⟩, hv32nB⟩, hv32n0c⟩, hvTailn1⟩, hvTailnB⟩, hvTailn0c⟩, hvValn1⟩, hvValnB⟩, hvValn0c⟩, hvValnTail⟩, hplBB⟩, hplBP⟩, hc0⟩, hc32⟩, hcaT⟩, hvBCap⟩, hplLB⟩, hplLP⟩, hcaEf⟩, hvEnd⟩, htailOk⟩, hefOk⟩ := hnb
      obtain ⟨at0, at1, rfl, rfl, hat0', hat1'⟩ := callArgsIs_2 hcaT
      obtain ⟨ae0, ae1, ae2, ae3, rfl, rfl, hae0, hae1, hae2, hae3⟩ := callArgsIs_4 hcaEf
      cases hviB : body.values[vB]? with
      | none => simp [hviB] at hvBCap
      | some viB =>
        rw [hviB] at hvBCap; dsimp only at hvBCap
        obtain ⟨ciB, ckB, styB, hciB, hckB⟩ := isCapTy_spec hvBCap
        -- Unpack tupleEncodeU?
        obtain ⟨v0, sn0, v1, sn1, b1, vProj, tProj, tupP, vTailU, snTail, vValU, tValU, elemL, vEfU, snEf,
          hu, ht1, hbd1, hlkP, helemL, hexp⟩ := tupleEncodeU?_1_spec hteU
        -- U execution
        obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
        have he0 := bindVals_empty_two hbind; subst he0
        let env0' : HEnv := (({} : HEnv).insert v0 (.ptr objBlk 0)).insert v1 (.agg [.ptr b 0, .int 256 32])
        have hndL : [v0, v1, vProj, vTailU, vValU, vEfU].Nodup := by
          simpa [hbd1] using hnd
        have hv01 : v0 ≠ v1 := by simp at hndL; exact hndL.1.1
        have hvProj_ne1 : vProj ≠ v1 := by simp at hndL; exact Ne.symm hndL.2.1.1
        have hvTail_ne_vProj : vTailU ≠ vProj := by simp at hndL; exact Ne.symm hndL.2.2.1.1
        have hvTail_ne1 : vTailU ≠ v1 := by simp at hndL; exact Ne.symm hndL.2.1.2.1
        have hvVal_ne1 : vValU ≠ v1 := by simp at hndL; exact Ne.symm hndL.2.1.2.2.1
        have hvVal_ne_vTail : vValU ≠ vTailU := by simp at hndL; exact Ne.symm hndL.2.2.2.1.1
        obtain ⟨bo, hbo, hcont⟩ := hblocks_step_body hb1 hph1 hblks
        rw [hbd1] at hbo
        have hl0 : env0'[v0]? = some (.ptr objBlk 0) := by
          rw [insert_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
        have hl1 : env0'[v1]? = some (.agg [.ptr b 0, .int 256 32]) := Std.TreeMap.getElem?_insert_self
        -- Step 1 (U): objProj -> .ptr objBlk 0
        have hgep := gepOffset_field0_struct1 (word := st.word) hlkP helemL rfl
        have hstProj : stepInst S.ctx I env0' st (.objProj (.struct tupP) (.var v0) [.imm 256 0]) =
            .ok [.ptr objBlk 0] st := by
          simp [stepInst, evalOp, hl0, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hgep]
        obtain ⟨env1, hbv1, hbo1⟩ := hbody_inst_ok hbo hstProj
        have he1 := bindVals_one_insert hbv1; subst he1
        -- Step 2 (U): call tailU [v1, 32] -> .agg [.ptr b 32, .int 256 0]
        have hms := StRel.mstoreWord hrel he hb (o := 0) (val := word) (by omega) hsc.lt
        obtain ⟨_, _, haddrLt, _, _, _⟩ := hms
        have haddrLt' : e.addr + 0 < 2 ^ 256 := haddrLt
        have haddr32 : e.addr + 32 < 2 ^ 256 := by
          have hInMem := hrel.heap.inMem e he
          have hMemLt := hrel.heap.memLt
          unfold UInt256.size at hMemLt
          omega
        have hl1_1 : (env0'.insert vProj (.ptr objBlk 0))[v1]? = some (.agg [.ptr b 0, .int 256 32]) := by
          rw [insert_ne hvProj_ne1, hl1]
        have hargsTail : ([.var v1, .imm 256 32] : List Fe.Sonatina.Operand).mapM
            (evalOp (env0'.insert vProj (.ptr objBlk 0))) =
            some [.agg [.ptr b 0, .int 256 32], .int 256 32] := by
          simp [evalOp, hl1_1]
        rcases hbody_call_step hbo1 hargsTail with
          ⟨valsT, stT, env2, hcallT, hbv2, hbo2⟩ | ⟨outT, hcallT, _⟩
        swap
        · have ⟨hret, _⟩ := abiFrameTail_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := [])
            htailOk (by decide) (by decide) (by decide) haddr32 hcFrame hcallT
          cases hret
        have htailRes := fun restT =>
          abiFrameTail_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := restT)
            htailOk (by decide) (by decide) (by decide) haddr32 hcFrame hcallT
        obtain ⟨hoT, _⟩ := htailRes []
        cases hoT
        have he2 := bindVals_one_insert hbv2; subst he2
        -- Step 3 (U): objLoad elemL (.ptr objBlk 0) -> vU
        let env2' := (env0'.insert vProj (.ptr objBlk 0)).insert vTailU (.agg [.ptr b 32, .int 256 0])
        have hlProj_2 : env2'[vProj]? = some (.ptr objBlk 0) := by
          rw [insert_ne hvTail_ne_vProj, Std.TreeMap.getElem?_insert_self]
        obtain ⟨hszL, hhtL⟩ := isWordOrStruct1U_size_hType helemL
        have hrangeObj : st.range (.ptr objBlk 0) 32 = some (.at objBlk 0) := by
          obtain ⟨blkO, hblkO, _, hszO, _, _⟩ := hobj
          simp [Fe.Sonatina.H.State.range, hblkO, hszO]
        have hloadL := hloadObj elemL helemL (hmatchU tupP elemL hlkP helemL hexp)
        have hstLoad : stepInst S.ctx I env2' st (.objLoad elemL (.var vProj)) = .ok [vU] st := by
          simp [stepInst, evalOp, hlProj_2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hhtL, hszL, hrangeObj, hwrObj, hloadL]
        obtain ⟨env3, hbv3, hbo3⟩ := hbody_inst_ok hbo2 hstLoad
        have he3 := bindVals_one_insert hbv3; subst he3
        -- Step 4 (U): call efU [vU, frame, 0, tail] -> tail
        have hl1_3 : (env2'.insert vValU vU)[v1]? = some (.agg [.ptr b 0, .int 256 32]) := by
          rw [insert_ne hvVal_ne1, insert_ne hvTail_ne1, hl1_1]
        have hlTail_3 : (env2'.insert vValU vU)[vTailU]? = some (.agg [.ptr b 32, .int 256 0]) := by
          rw [insert_ne hvVal_ne_vTail, Std.TreeMap.getElem?_insert_self]
        have hargsEf : ([.var vValU, .var v1, .imm 256 0, .var vTailU] : List Fe.Sonatina.Operand).mapM
            (evalOp (env2'.insert vValU vU)) =
            some [vU, .agg [.ptr b 0, .int 256 32], .int 256 0, .agg [.ptr b 32, .int 256 0]] := by
          simp [evalOp, hl1_3, hlTail_3]
        have hcFrame0 : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + 0), .int 32])) := by
          simpa using hcFrame
        rcases hbody_call_step hbo3 hargsEf with
          ⟨valsEf, stEf, env4, hcallEf, hbv4, hbo4⟩ | ⟨outEf, hcallEf, _⟩
        swap
        · have ⟨_, hret, _⟩ := encodeFieldStatic_sound (regionLen := regionLen) (creations := creations)
            (tailN := .agg #[.ptr (e.addr + 32), .int 0]) (rest := [])
            hefOk hsc hrel he hb (by decide) (by decide) (by omega) hcFrame0 hcFrameLt (by rintro ⟨_, h⟩; cases h) hcallEf
          cases hret
        -- Build N frames up to the `encode_field` call BEFORE invoking `encodeFieldStatic_sound`
        -- so `s'` is obtained directly at the exact caller continuation!
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
          exact hsb.1.1.1.1.1.1
        have hvlt : 2 ≤ body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
        have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .ref (.cell cTup [])) (v1 := .ref (.cell cFrame []))
          hbN hsb (fun i _ hc => by
            simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl
            · exact ⟨.cell cTup [], rfl⟩
            · exact ⟨.cell cFrame [], rfl⟩)
        let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cTup []))).setVal 1 (.ref (.cell cFrame []))
        have hstmts : blk.statements =
            #[⟨sid0, .define vB (.borrow plB .ref provB)⟩,
              ⟨sid1, .define v0c (.const c0)⟩,
              ⟨sid2, .define v32 (.const c32)⟩,
              ⟨sid3, .define vTail (.call sp3 tailN #[at0, at1] #[])⟩,
              ⟨sid4, .define vVal (.load plL m4)⟩,
              ⟨sid5, .define vEf (.call sp5 efN #[ae0, ae1, ae2, ae3] #[])⟩,
              ⟨sid6, .«end» vEnd⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hplBEq := place_cap_field_eq hplBB hplBP
        have hat0 : AtStmt fr0 blk ⟨sid0, .define vB (.borrow ⟨.capabilityTarget 0, #[.field 0], plB.ty⟩ .ref provB)⟩ := by
          rw [← hplBEq]; exact ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hst0 := steps_borrow_capField_ref (P := P) (host := specHost regionLen creations) (I := I) (c := cTup) (rest := rest)
          (s := s) (w := w) hat0
          (by simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega])
          (by simp [fr0, frame0, hvi0]) hci0 hck0 hsi0 hfts0 hft0 (by simp [fr0, frame0, hvBlt])
        let fr1 := (fr0.setVal vB (.ref (.cell cTup [.field 0]))).succ
        have hat1 : AtStmt fr1 blk ⟨sid1, .define v0c (.const c0)⟩ :=
          ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], rfl⟩
        have hst1 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
          (s := s) (w := w) hat1 (sconstInt?_evalExpr (by decide) hc0) (by simp [fr1, fr0, frame0, hv0clt])
        let fr2 := (fr1.setVal v0c (.int 0)).succ
        have hat2 : AtStmt fr2 blk ⟨sid2, .define v32 (.const c32)⟩ :=
          ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hst2 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
          (s := s) (w := w) hat2 (sconstInt?_evalExpr (by decide) hc32) (by simp [fr2, fr1, fr0, frame0, hv32lt])
        let fr3 := (fr2.setVal v32 (.int 32)).succ
        have hat3 : AtStmt fr3 blk ⟨sid3, .define vTail (.call sp3 tailN #[at0, at1] #[])⟩ :=
          ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], by simp [fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hargs3 : (#[at0, at1] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
            (pure #[.ref (.cell cFrame []), .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
          have h1 : fr3.env[1]? = some (some (.ref (.cell cFrame []))) := by
            dsimp only [fr3, fr2, fr1]
            rw [succ_env, setVal_env_ne _ hv32n1, succ_env, setVal_env_ne _ hv0cn1, succ_env, setVal_env_ne _ hvBn1]
            simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
          have h2 : fr3.env[v32]? = some (some (.int 32)) := by
            dsimp only [fr3]; rw [succ_env, setVal_env_self _ (by simp [fr2, fr1, fr0, frame0, hv32lt])]
          simp [Frame.value, hat0', hat1', h1, h2]
        have htailBodySome : (nBodyOf P tailN).isSome = true := by
          unfold abiFrameTailOk bodyOf at htailOk
          cases h : nBodyOf P tailN <;> simp [h] at htailOk ⊢
        have hst3 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s) (w := w) hat3 hargs3 htailBodySome
          (by simp [fr3, fr2, fr1, fr0, frame0, hvTaillt]) rfl
          ((htailRes ({ fr3 with work := [], pending := some ⟨.define vTail, #[]⟩ } :: rest)).2)
        let fr4 := (fr3.setVal vTail (.agg #[.ptr (e.addr + 32), .int 0])).succ
        have hplLEq : plL = ⟨.capabilityTarget vB, #[], plL.ty⟩ := by
          cases plL with | mk pb pp pt =>
          dsimp only at hplLB hplLP
          have hpb : pb = .capabilityTarget vB := by
            cases pb with | capabilityTarget k => exact congrArg _ (beq_iff_eq.mp hplLB) | _ => cases hplLB
          rw [hpb, Array.isEmpty_iff.mp hplLP]
        have hat4 : AtStmt fr4 blk ⟨sid4, .define vVal (.load ⟨.capabilityTarget vB, #[], plL.ty⟩ m4)⟩ := by
          rw [← hplLEq]; exact ⟨hfl, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
            by simp [fr4, fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hfr4_vB : fr4.env[vB]? = some (some (.ref (.cell cTup [.field 0]))) := by
          dsimp only [fr4, fr3, fr2, fr1]
          rw [succ_env, setVal_env_ne _ hvTailnB, succ_env, setVal_env_ne _ hv32nB, succ_env, setVal_env_ne _ hv0cnB,
            succ_env, setVal_env_self _ (by simp [fr0, frame0, hvBlt])]
        have hst4 := steps_load_capEmpty (P := P) (host := specHost regionLen creations) (I := I) (fv := vN)
          (rest := rest) (s := s) (w := w) hat4 hfr4_vB (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hviB])
          hciB hckB hcTup (by simp [Value.get]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvVallt])
        let fr5 := (fr4.setVal vVal vN).succ
        have hat5 : AtStmt fr5 blk ⟨sid5, .define vEf (.call sp5 efN #[ae0, ae1, ae2, ae3] #[])⟩ :=
          ⟨hfl, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
           by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
        have hargs5 : (#[ae0, ae1, ae2, ae3] : Array Fe.IR.Operand).mapM (fun o => fr5.value o.value) =
            (pure #[vN, .ref (.cell cFrame []), .int 0, .agg #[.ptr (e.addr + 32), .int 0]] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hv0' : fr5.env[vVal]? = some (some vN) := by
            dsimp only [fr5]; rw [succ_env, setVal_env_self _ (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvVallt])]
          have hv1' : fr5.env[1]? = some (some (.ref (.cell cFrame []))) := by
            dsimp only [fr5, fr4, fr3, fr2, fr1]
            rw [succ_env, setVal_env_ne _ hvValn1, succ_env, setVal_env_ne _ hvTailn1,
              succ_env, setVal_env_ne _ hv32n1, succ_env, setVal_env_ne _ hv0cn1, succ_env, setVal_env_ne _ hvBn1]
            simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
          have hv2' : fr5.env[v0c]? = some (some (.int 0)) := by
            dsimp only [fr5, fr4, fr3, fr2]
            rw [succ_env, setVal_env_ne _ hvValn0c, succ_env, setVal_env_ne _ hvTailn0c,
              succ_env, setVal_env_ne _ hv32n0c, succ_env, setVal_env_self _ (by simp [fr1, fr0, frame0, hv0clt])]
          have hv3' : fr5.env[vTail]? = some (some (.agg #[.ptr (e.addr + 32), .int 0])) := by
            dsimp only [fr5, fr4]
            rw [succ_env, setVal_env_ne _ hvValnTail, succ_env, setVal_env_self _ (by simp [fr3, fr2, fr1, fr0, frame0, hvTaillt])]
          simp [Frame.value, hae0, hae1, hae2, hae3, hv0', hv1', hv2', hv3']
        have hefBodySome : (nBodyOf P efN).isSome = true := by
          unfold encodeFieldStaticOk bodyOf at hefOk
          cases h : nBodyOf P efN <;> simp [h] at hefOk ⊢
        obtain ⟨s', hoEf, hGle, hkeep, hrel', hwr', hefN⟩ :=
          encodeFieldStatic_sound (regionLen := regionLen) (creations := creations)
            (tailN := .agg #[.ptr (e.addr + 32), .int 0])
            (rest := { fr5 with work := [], pending := some ⟨.define vEf, #[]⟩ } :: rest)
            hefOk hsc hrel he hb (by decide) (by decide) (by omega) hcFrame0 hcFrameLt (by rintro ⟨_, h⟩; cases h) hcallEf
        cases hoEf
        have he4 := bindVals_one_insert hbv4; subst he4
        have hboEq := hbody_nil_eq hbo4; subst hboEq
        dsimp only at hcont
        have hretU : o = .ret [] (st.write (Fe.Sonatina.H.Range.at b 0) (Fe.Sonatina.H.Val.int 256 word).cells) := by
          rcases hcont with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
          · rw [ht1] at ht'; simp [stepTerm] at ht'
          · rw [ht1] at ht'; simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht'
            rcases ht' with ⟨rfl, rfl⟩; simpa using ho
          · rw [ht1] at ht'; simp [stepTerm] at ht'
        have hst5 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s) (w := w) hat5 hargs5 hefBodySome
          (by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hvEflt]) rfl hefN
        let fr6 := (fr5.setVal vEf (.agg #[.ptr (e.addr + 32), .int 0])).succ
        have hat6 : AtStmt fr6 blk ⟨sid6, .«end» vEnd⟩ :=
          ⟨hfl, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
           by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
        let w' : World := { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory e.addr 32 }
        have hst6 := step_end_empty (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s') (w := w') hat6
        let fr7 := fr6.succ
        refine ⟨s', hretU, by simpa using hGle, by simpa using hkeep, by simpa using hrel',
          by simpa using hwr', ?_⟩
        refine ⟨fr0, s, w, fr7, hent0, ?_, ?_⟩
        · exact Steps.trans hst0 (.step hst1 (.step hst2 (Steps.trans hst3 (Steps.trans hst4
            (Steps.trans (by simpa [w'] using hst5) (.single (hst6 rfl rfl)))))))
        · refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
            by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0],
            by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hstmts], htm, rfl⟩

end Fe.Link2.Events
