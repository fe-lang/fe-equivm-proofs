import Fe.Sonatina.Link2.RevertErrorCheck
import Fe.Sonatina.Link2.CallPrimitives
import Fe.Sonatina.Link2.SendValueHelpers
import Fe.Sonatina.Link2.SendValue
import Fe.Sonatina.Link2.EventsEncode4
import Fe.Sonatina.Link2.EventsBody

/-!
# Soundness of `std::evm::effects::revert_error<E>` (M5a)

Proves `revertError_sound`: any function accepted by `revertErrorOk` (0-field or 1-word scalar
error structs, including `Panic { code: u256 }` used by `DynString::stored_len` in M5b) halts on
both U and N with the exact same `Exit.revert bs` payload (`OutMatches`).
-/

namespace Fe.Link2.RevertError

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Link2 Fe.Link2.Events Fe.Link2.SendValue
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut MByte MemBlock align32 heapBudget)

/-! ### Section 1: Small Helper Lemmas -/

private theorem isRevertScalarClass_to_enc {c : Class} (h : isRevertScalarClass c = true) :
    isScalarEncClass c = true := by
  cases c with
  | word bits sg =>
    cases sg with
    | true => simp [isRevertScalarClass] at h
    | false => simpa [isRevertScalarClass, isScalarEncClass] using h
  | _ => simp [isRevertScalarClass] at h


private theorem succ_setVal_env_ne (fr : Frame) {v i : ValueId} {val : Value} (h : i ≠ v) :
    (fr.setVal v val).succ.env[i]? = fr.env[i]? :=
  setVal_env_ne h

private theorem succ_setVal_env_self (fr : Frame) {v : ValueId} {val : Value} (hv : v < fr.env.size) :
    (fr.setVal v val).succ.env[v]? = some (some val) :=
  Fe.Link2.setVal_env_self hv

private theorem placeBase_cap0_eq {pb : PlaceBase} (h : (pb == PlaceBase.capabilityTarget 0) = true) :
    pb = .capabilityTarget 0 := by
  cases pb with
  | capabilityTarget n =>
    have : n = 0 := by simpa [BEq.beq, instBEqPlaceBase.beq] using h
    subst this; rfl
  | _ => cases h

private theorem stepPath_field_eq {pp : Array Step} {fidx : Nat} (h : (pp == #[.field fidx]) = true) :
    pp = #[.field fidx] := by
  rcases pp with ⟨l⟩
  cases l with
  | nil => cases h
  | cons s t =>
    cases t with
    | cons _ _ => cases h
    | nil =>
      cases s with
      | field n =>
        have : n = fidx := by simpa [BEq.beq, List.isEqv, instBEqStep.beq] using h
        subst this; rfl
      | _ => cases h

private theorem sconstU32?_evalExpr {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {fr : Frame} {c : SConst} {k : Nat} (h : sconstU32? P c = some k) :
    (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (.int k, fr) := by
  have hgo : ∀ ty (lit : Fe.IR.IntLit), isIntTy P ty 32 false = true →
      0 ≤ lit.val → lit.val < 2 ^ 32 →
      (constValue P host (.int ty lit) : InterpM Fe.EVM.Env World Value) = pure (.int lit.val.toNat) := by
    intro ty lit hty hnn hlt
    unfold isIntTy at hty
    cases ht : P.types[ty]? with
    | none => simp [ht] at hty
    | some info =>
      rw [ht] at hty; simp only [beq_iff_eq] at hty
      have hit : intTy? P ty = some ⟨32, false⟩ := by cases info; simp_all [intTy?]
      have hfits : (Fe.Sem.IntTy.mk 32 false).fits lit.val = true := by
        simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]
        omega
      rw [constValue_int P host hit hfits, Int.toNat_of_nonneg hnn]
  cases c with
  | value cv =>
    cases cv with
    | int ty lit =>
      unfold sconstU32? at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases h
      simp [evalExpr, hgo ty lit hcond.1.1 hcond.1.2 hcond.2]
    | _ => simp [sconstU32?] at h
  | ref _ _ cv? =>
    cases cv? with
    | none => simp [sconstU32?] at h
    | some cv =>
      cases cv with
      | int ty' lit =>
        unfold sconstU32? at h; dsimp only at h
        split at h; swap; · cases h
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases h
        simp [evalExpr, hgo ty' lit hcond.1.1 hcond.1.2 hcond.2]
      | _ => simp [sconstU32?] at h
  | _ => simp [sconstU32?] at h

/-- `zero_bytes(ptr + off, n)` for `n = 0` (no-op) or `n = 32` (at arbitrary `off` with `off + 32 ≤ e.len`). -/
private theorem zeroBytesAt_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {e : HeapEntry} {b off len : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World}
    (hok : zeroBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : off + len ≤ e.len) (hlen : len = 0 ∨ len = 32)
    (hrun : ExecFunc S I gU [.ptr b off, .int 256 len] st o) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State),
      o = .ret [] st' ∧
      G ≤ G' ∧ G'.spent = G.spent ∧ G'.objs = G.objs ∧ G'.heap = G.heap ∧
      (∀ blk', blk' < st.blocks.size → blk' ≠ b → st'.blocks[blk']? = st.blocks[blk']?) ∧
      st'.blocks.size = st.blocks.size ∧
      st'.heapReq = st.heapReq ∧
      StRel G' s w' st' ∧
      (∀ j < len, Written G' b (off + j)) ∧
      ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int len] #[] rest s w unitValue s w' := by
  unfold zeroBytesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  have hZeroN : ∀ (w' : World),
      (((specHost regionLen creations).memWrite (e.addr + off) ⟨Array.replicate len 0⟩ : FeM Unit).exec I w = some (.ok ((), w'))) →
      ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int len] #[] rest s w unitValue s w' := by
    intro w' hzm rest
    cases hbN : bodyOf P gN with
    | none => simp [hbN] at hnOk
    | some body =>
      rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
      obtain ⟨⟨hsb, _⟩, hblks⟩ := hnOk
      cases hblk0 : body.blocks[0]? with
      | none => simp [hblk0] at hblks
      | some blk =>
        rw [hblk0] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
        obtain ⟨_, hsts⟩ := hblks
        split at hsts; swap; · cases hsts
        rename_i sid2 v2 cs zm args effs hstL htmN
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsts
        obtain ⟨⟨hv2, hca⟩, hfnZ⟩ := hsts
        cases hfn : P.funcs[zm]? with
        | none => simp [hfn] at hfnZ
        | some fn =>
          rw [hfn] at hfnZ; dsimp only at hfnZ
          split at hfnZ; swap; · cases hfnZ
          rename_i ps res tyArgs hfk
          simp only [Bool.and_eq_true, beq_iff_eq] at hfnZ
          obtain ⟨⟨hpsz, hp0⟩, hp1⟩ := hfnZ
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
          have hvlt : 2 ≤ body.values.size := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
          have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ptr (e.addr + off)) (v1 := .int len) hbN hsb (fun _ _ h => by simp at h)
          let fr0 : Frame := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.int len)
          obtain ⟨a0, a1, rfl, rfl, ha0, ha1⟩ := callArgsIs_2 hca
          have hst0 : blk.statements[0]? = some ⟨sid2, .define v2 (.call cs zm #[a0, a1] #[])⟩ := by
            rw [← Array.getElem?_toList, hstL]; rfl
          have hst1 : blk.statements[1]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
          have hat0 : AtStmt fr0 blk ⟨sid2, .define v2 (.call cs zm #[a0, a1] #[])⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hst0, rfl⟩
          have hargs0 : (#[a0, a1].mapM (fun o => fr0.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ptr (e.addr + off), .int len] := by
            have hv0 : fr0.env[0]? = some (some (.ptr (e.addr + off))) := by
              simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
            have hv1 : fr0.env[1]? = some (some (.int len)) := by
              simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
            simp [Frame.value, ha0, ha1, hv0, hv1]
          have hpsEq : ps = #[ps[0]!, ps[1]!] := by
            apply Array.ext (by simp [hpsz])
            intro i hi _
            match i with
            | 0 => simp [getElem!_pos ps 0 (by omega)]
            | 1 => simp [getElem!_pos ps 1 (by omega)]
            | _ + 2 => omega
          have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr (e.addr + off), .int len] :
              InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
              pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr (e.addr + off), .int len]) := by
            rw [hpsEq]
            exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
              (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr (e.addr + off)) (v1 := .int len)
              (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
              (isPtrTy_unwrap_isSome hp0) (isIntTy_unwrap_isSome hp1)
          have hlenLt : len < 2 ^ 256 := by rcases hlen with rfl | rfl <;> omega
          have hzmExec :
              ((intrinsic P (specHost regionLen creations) (.builtin .ZeroMem) ps res tyArgs
                  #[.ptr (e.addr + off), .int len]).run s).run.exec I w =
              some (.ok (.ok (unitValue, s), w')) := by
            have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := e.addr + off) hp0
            have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := len) hp1 hlenLt
            unfold intrinsic; rw [hpsEq]
            have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr (e.addr + off), .int len] :
                InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
                pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr (e.addr + off), .int len]) := by
              rw [← hpsEq]; exact hsc
            simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr (e.addr + off), Value.int len].size) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
              show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
              show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
              show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
              show (#[Value.ptr (e.addr + off), Value.int len])[0]? = some (.ptr (e.addr + off)) from rfl,
              show (#[Value.ptr (e.addr + off), Value.int len])[1]? = some (.int len) from rfl,
              htw0, htw1, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
            simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hzm]; rfl
          have hnh : Fe.IR.Builtin.ZeroMem ≠ .ReturnData ∧ Fe.IR.Builtin.ZeroMem ≠ .ReturnWord ∧
              Fe.IR.Builtin.ZeroMem ≠ .Stop ∧ Fe.IR.Builtin.ZeroMem ≠ .SelfDestruct ∧ Fe.IR.Builtin.ZeroMem ≠ .Clear :=
            ⟨by decide, by decide, by decide, by decide, by decide⟩
          have hst := step_call_builtin_define (rest := rest) (s := s) (w := w) (w' := w')
            hat0 hargs0 hfn hfk hnh hsc hzmExec (by simp [fr0, frame0, hv2])
          let fr1 := (fr0.setVal v2 unitValue).succ
          refine ⟨fr0, s, w, fr1, hent0, .step hst (.refl _ _ _), ?_⟩
          exact ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
            by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0],
            by simp [fr1, Frame.succ, fr0, frame0, hst1], htmN, rfl⟩
  -- Unpack U single block
  split at hu; swap; · cases hu
  rename_i v0 v1 b1 hus
  split at hu; swap; · cases hu
  rename_i a0 a1 hbd htm
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  obtain ⟨ha0, ha1⟩ := hu; rw [ha0, ha1] at hbd
  obtain ⟨f, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hv01 : v0 ≠ v1 := by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun heq => hnd.1 (Or.inl heq)
  have henv0 := bindVals_empty_two hbind; subst henv0
  obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbd] at hbody
  let env0' : HEnv := ((∅ : HEnv).insert v0 (.ptr b off)).insert v1 (.int 256 len)
  have hev0 : evalOp env0' (.var v0) = some (.ptr b off) := by
    simp only [env0', evalOp]; rw [insert_ne (Ne.symm hv01)]; simp
  have hev1 : evalOp env0' (.var v1) = some (.int 256 len) := by simp [env0', evalOp]
  rcases hlen with rfl | rfl
  · -- Case len = 0: no-op on both U and N!
    have hrange0 : st.range (.ptr b off) 0 = some .empty := rfl
    have hwb0 : st.writeBytes .empty ⟨Array.replicate 0 0⟩ = st := rfl
    have hsi : stepInst S.ctx I env0' st (.base (.memzero (.var v0) (.var v1))) = .ok [] st := by
      simp only [stepInst, hev0, hev1, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrange0, hwb0]
    obtain ⟨env1, _, hnil⟩ := hbody_inst_ok hbody hsi
    have hcont := hbody_nil_eq hnil; subst hcont
    have hoRet : o = .ret [] st := by
      rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htm] at ht; simp [stepTerm] at ht
      · rw [htm] at ht; simp [stepTerm] at ht; subst ht; exact ho
      · rw [htm] at ht; simp [stepTerm] at ht
    have hzm0 : (((specHost regionLen creations).memWrite (e.addr + off) ⟨Array.replicate 0 0⟩ : FeM Unit).exec I w) =
        some (.ok ((), w)) := by
      dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
      simp only [Fe.M.exec_modify, ByteArray.size, Array.size_replicate, ByteArray.write, ↓reduceIte]
    exact ⟨G, w, st, hoRet, W.le_refl G, rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl, hrel, fun _ h => by omega, hZeroN w hzm0⟩
  · -- Case len = 32: reuse StRel.mstoreWord with val = 0!
    obtain ⟨hrange, hmemFit, haddrLt, hGle, hrel', hwr'⟩ := StRel.mstoreWord hrel he hb hfit (by decide : (0 : Nat) < 2 ^ 256)
    have hzeroBytes : (⟨Array.replicate 32 0⟩ : ByteArray) = Fe.Sem.natBytes 0 32 := by
      unfold Fe.Sem.natBytes; congr 1
    have hw0 : (Fe.Sonatina.H.wordBytes 0).toList = List.replicate 32 0 := by
      rw [Fe.Link2.wordBytes_eq_natBytes (by decide : 0 < 2 ^ 256), ← hzeroBytes, ba_toList_eq_data_toList]
      simp
    have hzeroCells : (Fe.Sonatina.H.Val.int 256 0).cells = List.replicate 32 (MByte.byte 0) := by
      simp [Fe.Sonatina.H.Val.cells, hw0]
    have hwb32 : st.writeBytes (.at b off) ⟨Array.replicate 32 0⟩ =
        st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells := by
      unfold Fe.Sonatina.H.State.writeBytes
      rw [ba_toList_eq_data_toList, hzeroCells]; simp
    have hsi : stepInst S.ctx I env0' st (.base (.memzero (.var v0) (.var v1))) =
        .ok [] (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells) := by
      simp only [stepInst, hev0, hev1, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrange]
      exact congrArg (IRes.ok []) hwb32
    obtain ⟨env1, _, hnil⟩ := hbody_inst_ok hbody hsi
    have hcont := hbody_nil_eq hnil; subst hcont
    have hoRet : o = .ret [] (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells) := by
      rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htm] at ht; simp [stepTerm] at ht
      · rw [htm] at ht; simp [stepTerm] at ht; subst ht; exact ho
      · rw [htm] at ht; simp [stepTerm] at ht
    let w' : World := { w with memory := (Fe.Sem.natBytes 0 32).write 0 w.memory (e.addr + off) 32 }
    have hzm32 : (((specHost regionLen creations).memWrite (e.addr + off) ⟨Array.replicate 32 0⟩ : FeM Unit).exec I w) =
        some (.ok ((), w')) := by
      dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
      simp only [Fe.M.exec_modify, UInt256.toNat_ofNat_of_lt haddrLt, ByteArray.size, Array.size_replicate, hzeroBytes, w']
    have hblkOther : ∀ blk', blk' < st.blocks.size → blk' ≠ b →
        (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells).blocks[blk']? = st.blocks[blk']? := by
      intro blk' _ hne
      rw [Fe.Sonatina.H.write_blocks_get?]
      cases st.blocks[blk']? <;> simp [hne]
    have hblkSz : (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells).blocks.size = st.blocks.size := by
      exact Fe.Sonatina.H.write_blocks_size st b off _
    have hreqEq : (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells).heapReq = st.heapReq := rfl
    exact ⟨{ G with written := (b, off, off + 32) :: G.written }, w',
      st.write (.at b off) (Fe.Sonatina.H.Val.int 256 0).cells,
      hoRet, hGle, rfl, rfl, rfl, hblkOther, hblkSz, hreqEq, hrel', hwr', hZeroN w' hzm32⟩

/-- By-value `MemBuffer` field getter (`fidx = 0` for `ptr`, `fidx = 1` for `len`). -/
private theorem memBufFieldVal_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {fidx c : Nat} {v0U v1U v2U : Fe.Sonatina.H.Val} {xs : Array Value} {fv : Value}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : memBufFieldValOk P S.module fidx gU gN = true)
    (hfidx : fidx = 0 ∨ fidx = 1)
    (hc : s.cells[c]? = some (some (.agg xs))) (hget : xs[fidx]? = some fv)
    (hrun : ExecFunc S I gU [.agg [v0U, v1U, v2U]] st o) :
    o = .ret [if fidx = 0 then v0U else v1U] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w fv s w := by
  unfold memBufFieldValOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  constructor
  · -- U execution
    split at hu; swap; · cases hu
    rename_i v0 bufS b1 hus
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    obtain ⟨hbufS, hbdT⟩ := hu
    split at hbdT; swap; · cases hbdT
    rename_i vR a0 idx aR hbd htm
    simp only [Bool.and_eq_true, beq_iff_eq] at hbdT
    obtain ⟨⟨ha0, haR⟩, hidx⟩ := hbdT; rw [ha0, hidx] at hbd; rw [haR] at htm
    obtain ⟨f, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have henv0 := bindVals_empty_one hbind; subst henv0
    obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbd] at hbody
    have hsi : stepInst S.ctx I ((∅ : HEnv).insert v0 (.agg [v0U, v1U, v2U])) st
        (.extractConst (.var v0) fidx) = .ok [if fidx = 0 then v0U else v1U] st := by
      rcases hfidx with rfl | rfl <;> simp [stepInst, evalOp]
    obtain ⟨env1, hb1Eq, hnil⟩ := hbody_inst_ok hbody hsi
    have henv1 := bindVals_one_insert hb1Eq
    have hcont := hbody_nil_eq hnil; subst hcont
    rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htm] at ht; simp [stepTerm, evalOp, henv1] at ht
    · rw [htm] at ht; simp [stepTerm, evalOp, henv1] at ht; subst ht; exact ho
    · rw [htm] at ht; simp [stepTerm, evalOp, henv1] at ht
  · -- N execution
    cases hbN : bodyOf P gN with
    | none => simp [hbN] at hnOk
    | some body =>
      rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
      obtain ⟨⟨⟨hsb, _⟩, hvf⟩, hblks⟩ := hnOk
      cases hblk0 : body.blocks[0]? with
      | none => simp [hblk0] at hblks
      | some blk =>
        rw [hblk0] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
        obtain ⟨_, hsts⟩ := hblks
        split at hsts; swap; · cases hsts
        rename_i sid1 v1 pl mode nr hstL htmN
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hsts
        obtain ⟨⟨⟨⟨hv1, hv1ne0⟩, hbase⟩, hpath⟩, hnr⟩ := hsts
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
        have hvlt : 1 ≤ body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
        have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .ref (.cell c [])) hbN hsb
          (fun i hi _ => by cases i with | zero => exact ⟨.cell c [], rfl⟩ | succ _ => omega)
        let fr0 : Frame := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c []))
        have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.load pl mode)⟩ := by
          rw [← Array.getElem?_toList, hstL]; rfl
        have hst1 : blk.statements[1]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
        rcases pl with ⟨pb, pp, pty⟩
        have hpb := placeBase_cap0_eq hbase; have hpp := stepPath_field_eq hpath; subst hpb; subst hpp
        have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.load ⟨.capabilityTarget 0, #[.field fidx], pty⟩ mode)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hst0, rfl⟩
        obtain ⟨vi0, ci0, sty0, si0, fs0, hvi0, hci0, hck0, hsi0, hsk0, hfi0⟩ := hasViewField_spec hvf
        have hft : (fieldTys si0).bind (·[fidx]?) = some fs0[fidx].ty := by
          simp [fieldTys, hsk0, Array.getElem?_eq_getElem hfi0]
        have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell c []))) := by
          simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
        have hstep0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨(fr0.setVal v1 fv).succ :: rest⟩ s w :=
          steps_loadView1 (P := P) (host := specHost regionLen creations) (I := I)
            hat0 hfr0_0 hvi0 hci0 hck0 hsi0 hft hc (by simp [Value.get, List.nil_append, hget]) (by simp [fr0, Frame.setVal, frame0, hv1])
        let fr1 := (fr0.setVal v1 fv).succ
        refine ⟨fr0, s, w, fr1, hent0, hstep0, ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
          by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0],
          by simp [fr1, Frame.succ, fr0, frame0, hst1], htmN, ?_⟩
        simp [RetVal, fr1, Frame.succ, Frame.setVal, fr0, frame0, hnr, hv1]

/-- N-side `std::evm::ops::mstore(ptr, word)` intrinsic step. -/
private theorem step_call_mstore_define {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {fid : FuncId} {args : Array Fe.IR.Operand}
    {addr val : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs fid args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ptr addr, .int val])
    (hok : mstoreBuiltinOk P fid = true) (haddrLt : addr < UInt256.size) (hval : val < 2 ^ 256) (hv : v < fr.env.size) :
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory addr 32 }
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨(fr.setVal v unitValue).succ :: rest⟩ s w' := by
  unfold mstoreBuiltinOk at hok
  cases hfn : P.funcs[fid]? with
  | none => simp [hfn] at hok
  | some fn =>
    rw [hfn] at hok; dsimp only at hok
    split at hok; swap; · cases hok
    rename_i ps res tyArgs hfk
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hpsz, hp0⟩, hp1⟩ := hok
    have hpsEq : ps = #[ps[0]!, ps[1]!] := by
      apply Array.ext (by simp [hpsz])
      intro i hi _
      match i with
      | 0 => simp [getElem!_pos ps 0 (by omega)]
      | 1 => simp [getElem!_pos ps 1 (by omega)]
      | _ + 2 => omega
    have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr addr, .int val] :
        InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
        pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int val]) := by
      rw [hpsEq]
      exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr addr) (v1 := .int val)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
        (isPtrTy_unwrap_isSome hp0) (isIntTy_unwrap_isSome hp1)
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory addr 32 }
    have hmsExec :
        ((intrinsic P (specHost regionLen creations) (.builtin .Mstore) ps res tyArgs
            #[.ptr addr, .int val]).run s).run.exec I w =
        some (.ok (.ok (unitValue, s), w')) := by
      have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := addr) hp0
      have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := val) hp1 hval
      unfold intrinsic; rw [hpsEq]
      have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr addr, .int val] :
          InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
          pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int val]) := by
        rw [← hpsEq]; exact hsc
      simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr addr, Value.int val].size) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
        show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[Value.ptr addr, Value.int val])[0]? = some (.ptr addr) from rfl,
        show (#[Value.ptr addr, Value.int val])[1]? = some (.int val) from rfl,
        htw0, htw1, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      have hmw : ((specHost regionLen creations).memWrite addr (Fe.Sem.natBytes val 32) : FeM Unit).exec I w = some (.ok ((), w')) := by
        dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
        simp only [Fe.M.exec_modify, UInt256.toNat_ofNat_of_lt haddrLt, natBytes_size, w']
      simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hmw]; rfl
    have hnh : Fe.IR.Builtin.Mstore ≠ .ReturnData ∧ Fe.IR.Builtin.Mstore ≠ .ReturnWord ∧
        Fe.IR.Builtin.Mstore ≠ .Stop ∧ Fe.IR.Builtin.Mstore ≠ .SelfDestruct ∧ Fe.IR.Builtin.Mstore ≠ .Clear :=
      ⟨by decide, by decide, by decide, by decide, by decide⟩
    exact step_call_builtin_define (rest := rest) (s := s) (w := w) (w' := w') hat hargs hfn hfk hnh hsc hmsExec hv

/-- N-side `core::ptr::offset_bytes<u8>(ptr, off)` intrinsic step. -/
private theorem step_call_ptrOffsetBytes_define {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {fid : FuncId} {args : Array Fe.IR.Operand}
    {addr off : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs fid args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ptr addr, .int off])
    (hok : ptrOffsetBytesBuiltinOk P fid = true) (hoff : off < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ptr ((addr + off) % 2 ^ 256))).succ :: rest⟩ s w := by
  unfold ptrOffsetBytesBuiltinOk at hok
  cases hfn : P.funcs[fid]? with
  | none => simp [hfn] at hok
  | some fn =>
    rw [hfn] at hok; dsimp only at hok
    split at hok; swap; · cases hok
    rename_i ps res tyArgs hfk
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hpsz, hp0⟩, hp1⟩, hres⟩ := hok
    have hpsEq : ps = #[ps[0]!, ps[1]!] := by
      apply Array.ext (by simp [hpsz])
      intro i hi _
      match i with
      | 0 => simp [getElem!_pos ps 0 (by omega)]
      | 1 => simp [getElem!_pos ps 1 (by omega)]
      | _ + 2 => omega
    have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr addr, .int off] :
        InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
        pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int off]) := by
      rw [hpsEq]
      exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr addr) (v1 := .int off)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
        (isPtrTy_unwrap_isSome hp0) (isIntTy_unwrap_isSome hp1)
    have hpobExec :
        ((intrinsic P (specHost regionLen creations) (.builtin .PtrOffsetBytes) ps res tyArgs
            #[.ptr addr, .int off]).run s).run.exec I w =
        some (.ok (.ok (.ptr ((addr + off) % 2 ^ 256), s), w)) := by
      have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := addr) hp0
      have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := off) hp1 hoff
      have hofw := ofWord_ptr (P := P) (ty := res) (w := (addr + off) % 2 ^ 256) hres
      unfold intrinsic; rw [hpsEq]
      have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr addr, .int off] :
          InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
          pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int off]) := by
        rw [← hpsEq]; exact hsc
      simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr addr, Value.int off].size) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
        show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[Value.ptr addr, Value.int off])[0]? = some (.ptr addr) from rfl,
        show (#[Value.ptr addr, Value.int off])[1]? = some (.int off) from rfl,
        htw0, htw1, hofw, wordMod, Nat.mod_mod, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    have hnh : Fe.IR.Builtin.PtrOffsetBytes ≠ .ReturnData ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .ReturnWord ∧
        Fe.IR.Builtin.PtrOffsetBytes ≠ .Stop ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .SelfDestruct ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .Clear :=
      ⟨by decide, by decide, by decide, by decide, by decide⟩
    exact step_call_builtin_define (rest := rest) (s := s) (w := w) hat hargs hfn hfk hnh hsc hpobExec hv

/-- N-side `std::evm::ops::revert(ptr, len)` intrinsic step exiting with `Exit.revert bs`. -/
private theorem step_call_revert_exit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {fid : FuncId} {args : Array Fe.IR.Operand}
    {addr len : Nat} {bs : ByteArray} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs fid args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ptr addr, .int len])
    (hok : revertBuiltinOk P fid = true) (hlen : len < 2 ^ 256)
    (hread : ((specHost regionLen creations).memRead addr len : FeM ByteArray).exec I w = some (.ok (bs, w))) :
    StepExits P (specHost regionLen creations) I ⟨fr :: rest⟩ s w (.revert bs) := by
  unfold revertBuiltinOk at hok
  cases hfn : P.funcs[fid]? with
  | none => simp [hfn] at hok
  | some fn =>
    rw [hfn] at hok; dsimp only at hok
    split at hok; swap; · cases hok
    rename_i ps res tyArgs hfk
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hpsz, hp0⟩, hp1⟩ := hok
    have hpsEq : ps = #[ps[0]!, ps[1]!] := by
      apply Array.ext (by simp [hpsz])
      intro i hi _
      match i with
      | 0 => simp [getElem!_pos ps 0 (by omega)]
      | 1 => simp [getElem!_pos ps 1 (by omega)]
      | _ + 2 => omega
    have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr addr, .int len] :
        InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
        pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int len]) := by
      rw [hpsEq]
      exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr addr) (v1 := .int len)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
        (isPtrTy_unwrap_isSome hp0) (isIntTy_unwrap_isSome hp1)
    have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := addr) hp0
    have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := len) hp1 hlen
    have hrevExec :
        ((intrinsic P (specHost regionLen creations) (.builtin .Revert) ps res tyArgs
            #[.ptr addr, .int len]).run s).run.exec I w =
        some (.error (.revert bs)) := by
      unfold intrinsic; rw [hpsEq]
      have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr addr, .int len] :
          InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
          pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int len]) := by
        rw [← hpsEq]; exact hsc
      simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr addr, Value.int len].size) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
        show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
        show (#[Value.ptr addr, Value.int len])[0]? = some (.ptr addr) from rfl,
        show (#[Value.ptr addr, Value.int len])[1]? = some (.int len) from rfl,
        htw0, htw1, liftHost, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      simp only [StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hread]
      rfl
    unfold StepExits
    rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, hargs, hfn, hfk, pure_bind, expectSome_some,
      hsc, StateT.run_map, ExceptT.run_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_map, Fe.M.exec_bind, hrevExec]

/-- N-side `binary (.add .checked)` on `u256` without overflow. -/
private theorem step_define_add_checked_u256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {lhs rhs : Fe.IR.Operand}
    {a b : Nat} {ty : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .checked) lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int b)))
    (hty : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (htk : isIntTy P ty 256 false = true)
    (hfit : a + b < 2 ^ 256) (hv : v < fr.env.size) :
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
  have hfits : (Sem.IntTy.mk 256 false).fits ((a : Int) + (b : Int)) = true := by
    simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega
  have har : (Sem.IntTy.mk 256 false).arith (.add .checked) a b = .ok ((a + b : Nat) : Int) := by
    simp [Sem.IntTy.arith, Sem.IntTy.checked, hfits]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hvt, pure_bind,
    binaryValue, hiti, har, liftOp, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.int (a + b : Nat))) hat.flags hat.block hat.stmt]
  rfl

/-- N-side `binary .shl` on `u256`: `a << sh` (when `a < 2^32`, `sh = 224`). -/
private theorem step_define_shl_u256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {lhs rhs : Fe.IR.Operand}
    {a sh : Nat} {ty : TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary .shl lhs rhs)⟩)
    (hl : fr.env[lhs.value]? = some (some (.int a)))
    (hr : fr.env[rhs.value]? = some (some (.int sh)))
    (hty : fr.body.values[lhs.value]?.map (·.ty) = some ty)
    (htk : isIntTy P ty 256 false = true)
    (ha : a < 2 ^ 32) (hsh : sh = 224) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a * 2 ^ 224 : Nat))).succ :: rest⟩ s w := by
  subst hsh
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
  have hlt : a * 2 ^ 224 < 2 ^ 256 := by
    have : a * 2 ^ 224 < 2 ^ 32 * 2 ^ 224 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    omega
  have har : (Sem.IntTy.mk 256 false).arith .shl a (224 : Nat) = .ok ((a * 2 ^ 224 : Nat) : Int) := by
    simp only [Sem.IntTy.arith, Sem.IntTy.shl, Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
      Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    congr 1
    have h1 : (((a : Int) * (2 ^ 224 : Nat) % (2 ^ 256 : Int)).toNat) % 2 ^ 256 = a * 2 ^ 224 := by
      have hcast : ((a : Int) * (2 ^ 224 : Nat) % (2 ^ 256 : Int)) = ((a * 2 ^ 224 : Nat) : Int) := by
        rw [← Int.natCast_mul]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
      rw [hcast, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
    exact congrArg Nat.cast h1
  simp only [execStatement, statementWork, evalExpr, Frame.value, hl, hr, hvt, pure_bind,
    binaryValue, hiti, har, liftOp, map_pure, define_eq hv,
    next_eq (fr := fr.setVal v (.int (a * 2 ^ 224 : Nat))) hat.flags hat.block hat.stmt]
  rfl

/-! ### Section 2: `errPayloadSize_sound`, `errAbiPayloadSize_sound`, `errEncode_sound` -/

/-- Soundness of `<E as AbiSize>::payload_size` for `arity = 0` (`→ 0`) and `arity = 1` (`→ 32`). -/
private theorem errPayloadSize_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {arity cErr : Nat} {errValN : Value} {errArgsU : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : errPayloadSizeOk P S.module gU gN arity = true)
    (harity : arity = 0 ∨ arity = 1)
    (herrU : (arity = 0 ∧ errArgsU = []) ∨
             (arity = 1 ∧ ∃ v0U, errArgsU = [.agg [v0U]]))
    (herrN : (arity = 0 ∧ s.cells[cErr]? = some (some errValN)) ∨
             (arity = 1 ∧ ∃ v0N, s.cells[cErr]? = some (some (.agg #[v0N]))))
    (hrun : ExecFunc S I gU errArgsU st o) :
    let ps := if arity = 0 then 0 else 32
    o = .ret [.int 256 ps] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cErr [])] #[] rest s w (.int ps) s w := by
  rcases harity with rfl | rfl
  · -- arity = 0
    rcases herrU with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
    unfold errPayloadSizeOk at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hu, hnOk⟩ := hok
    constructor
    · split at hu; swap; · cases hu
      rename_i b1 hus
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hu
      obtain ⟨hbd, htm⟩ := hu
      obtain ⟨_, _, _, _, _, hb1, hph1, _, hblks⟩ := uSingleBlock_exec hus hrun
      obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
      rw [hbd] at hbody; have hcont := hbody_nil_eq hbody; subst hcont
      rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htm] at ht; simp [stepTerm, evalOp] at ht
      · rw [htm] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
      · rw [htm] at ht; simp [stepTerm, evalOp] at ht
    · cases hbN : bodyOf P gN with
      | none => simp [hbN] at hnOk
      | some body =>
        rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
        obtain ⟨⟨hsb, _⟩, hblks⟩ := hnOk
        cases hblk0 : body.blocks[0]? with
        | none => simp [hblk0] at hblks
        | some blk =>
          rw [hblk0] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨_, hsts⟩ := hblks
          split at hsts; swap; · cases hsts
          rename_i sid1 v1 c0 nr hstL htmN
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
          obtain ⟨⟨hv1, hc0⟩, hnr⟩ := hsts
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
          have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ref (.cell cErr [])) hbN hsb
            (fun i hi _ => by cases i with | zero => exact ⟨.cell cErr [], rfl⟩ | succ _ => omega)
          let fr0 : Frame := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cErr []))
          have hst0 : blk.statements[0]? = some ⟨sid1, .define v1 (.const c0)⟩ := by
            rw [← Array.getElem?_toList, hstL]; rfl
          have hst1 : blk.statements[1]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
          have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.const c0)⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hst0, rfl⟩
          have hstep0 := step_define_const (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide : 0 < 2 ^ 256) hc0) (by simp [fr0, frame0, hv1])
          let fr1 := (fr0.setVal v1 (.int 0)).succ
          refine ⟨fr0, s, w, fr1, hent0, .step hstep0 (.refl _ _ _), ?_⟩
          refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
            by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0],
            by simp [fr1, Frame.succ, fr0, frame0, hst1], htmN, ?_⟩
          simp [RetVal, fr1, Frame.succ, Frame.setVal, fr0, frame0, hnr, hv1]
  · -- arity = 1
    rcases herrU with ⟨h, _⟩ | ⟨_, v0U, rfl⟩; · cases h
    rcases herrN with ⟨h, _⟩ | ⟨_, v0N, hcErr⟩; · cases h
    unfold errPayloadSizeOk at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hu, hnOk⟩ := hok
    constructor
    · -- U execution
      cases hfU : S.module.func? gU with
      | none => simp [hfU] at hu
      | some f =>
        rw [hfU] at hu; dsimp only at hu
        split at hu; swap; · cases hu
        rename_i v0 sName b0 hfp hb0h
        cases hlk : S.module.structs.lookup sName with
        | none => simp [hlk] at hu
        | some fs =>
          cases fs with
          | nil => simp [hlk] at hu
          | cons elemTy restF =>
            cases restF with
            | cons _ _ => simp [hlk] at hu
            | nil =>
              rw [hlk] at hu; simp only [Bool.and_eq_true, List.isEmpty_iff] at hu
              obtain ⟨⟨⟨_, hb0p⟩, hb0b⟩, hu⟩ := hu
              split at hu; swap; · cases hu
              rename_i id1 hb0t
              cases hb1 : f.block? id1 with
              | none => simp [hb1] at hu
              | some b1 =>
                rw [hb1] at hu; simp only [Bool.and_eq_true, List.isEmpty_iff] at hu
                obtain ⟨hb1p, hu⟩ := hu
                split at hu; swap; · cases hu
                rename_i v4 t4 a0 v5 dynU a4 v6 v7 a5 a7 id2 id3 hb1b hb1t
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
                obtain ⟨⟨⟨⟨⟨⟨ha0, ha4⟩, ha5⟩, ha7⟩, hnd⟩, hdynOk⟩, hu⟩ := hu
                rw [ha0, ha4, ha5] at hb1b; rw [ha7] at hb1t
                cases hb3 : f.block? id3 with
                | none => simp [hb3] at hu
                | some b3 =>
                  rw [hb3] at hu; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hu
                  obtain ⟨⟨hb3p, hb3b⟩, hb3t⟩ := hu
                  cases hrun with
                  | mk hfU' hb0h' hbind hblks0 =>
                    rw [hfU] at hfU'; cases hfU'
                    rw [hb0h] at hb0h'; cases hb0h'
                    rw [hfp] at hbind
                    have henv0 := bindVals_empty_one hbind; subst henv0
                    have hb0_self : f.block? b0.id = some b0 := by
                      cases hbl : f.blocks with
                      | nil => simp [hbl] at hb0h
                      | cons b t => simp [hbl] at hb0h; subst hb0h; simp [HFunc.block?, hbl]
                    -- b0 -> b1
                    have hblks1 : ExecBlocks S I f ((∅ : HEnv).insert v0 (.agg [v0U])) (some b0.id) id1 st o := by
                      cases hblks0 with
                      | goto hb' hphi hbd ht hnext =>
                        rw [hb0_self] at hb'; cases hb'
                        simp [Fe.Sonatina.H.enter, hb0p] at hphi; cases hphi
                        rw [hb0b] at hbd; cases hbd
                        rw [hb0t] at ht; simp [stepTerm] at ht; subst ht; exact hnext
                      | ret hb' hphi hbd ht =>
                        rw [hb0_self] at hb'; cases hb'; simp [Fe.Sonatina.H.enter, hb0p] at hphi; cases hphi
                        rw [hb0b] at hbd; cases hbd; rw [hb0t] at ht; simp [stepTerm] at ht
                      | halt hb' hphi hbd ht =>
                        rw [hb0_self] at hb'; cases hb'; simp [Fe.Sonatina.H.enter, hb0p] at hphi; cases hphi
                        rw [hb0b] at hbd; cases hbd; rw [hb0t] at ht; simp [stepTerm] at ht
                      | bodyHalt hb' hphi hbd =>
                        rw [hb0_self] at hb'; cases hb'; simp [Fe.Sonatina.H.enter, hb0p] at hphi; cases hphi
                        rw [hb0b] at hbd; cases hbd
                    -- b1 -> b3
                    obtain ⟨bo1, hbody1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                    rw [hb1b] at hbody1
                    have hsi1 : stepInst S.ctx I ((∅ : HEnv).insert v0 (.agg [v0U])) st
                        (.extractConst (.var v0) 0) = .ok [v0U] st := by simp [stepInst, evalOp]
                    obtain ⟨env1, hb1_1, hbody1b⟩ := hbody_inst_ok hbody1 hsi1
                    have henv1 := bindVals_one_insert hb1_1; subst henv1
                    have hargsD : [Fe.Sonatina.Operand.var v4].mapM (evalOp (((∅ : HEnv).insert v0 (.agg [v0U])).insert v4 v0U)) = some [v0U] := by
                      simp [evalOp]
                    rcases hbody_call_step hbody1b hargsD with
                      ⟨valsD, stD, env2, hcallD, hb1_2, hbody1c⟩ | ⟨_, hcallD, _⟩
                    swap
                    · have := constZeroWordU_sound hdynOk hcallD; cases this
                    have hretD := constZeroWordU_sound hdynOk hcallD; cases hretD
                    have henv2 := bindVals_one_insert hb1_2; subst henv2
                    have hsi3 : stepInst S.ctx I ((((∅ : HEnv).insert v0 (.agg [v0U])).insert v4 v0U).insert v5 (.int 256 0)) st
                        (.base (.ovf .uaddo (.imm 256 32) (.var v5))) = .ok [.int 256 32, .int 1 0] st := by
                      have hev : Fe.Sonatina.BinOp.add.eval 256 32 0 = 32 := by decide
                      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
                        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval,
                        Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, hev]
                    obtain ⟨env3, hb1_3, hbody1d⟩ := hbody_inst_ok hbody1c hsi3
                    have hcont1 := hbody_nil_eq hbody1d; subst hcont1
                    have henv3 : env3 = (((((∅ : HEnv).insert v0 (.agg [v0U])).insert v4 v0U).insert v5 (.int 256 0)).insert v6 (.int 256 32)).insert v7 (.int 1 0) := by
                      unfold bindVals at hb1_3
                      split at hb1_3
                      · cases hb1_3; rfl
                      · cases hb1_3
                    have hne67 : v6 ≠ v7 := by
                      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.1.1
                    have hv7 : env3[v7]? = some (.int 1 0) := by rw [henv3]; simp
                    have hv6 : env3[v6]? = some (.int 256 32) := by rw [henv3, insert_ne hne67.symm]; simp
                    rcases hres1 with ⟨dest, ht1, hblks3⟩ | ⟨_, ht1, _⟩ | ⟨_, ht1, _⟩
                    · rw [hb1t] at ht1
                      simp [stepTerm, evalOp, hv7, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
                      subst ht1
                      obtain ⟨bo3, hbody3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                      rw [hb3b] at hbody3; have hcont3 := hbody_nil_eq hbody3; subst hcont3
                      rcases hres3 with ⟨_, ht3, _⟩ | ⟨_, ht3, ho3⟩ | ⟨_, ht3, _⟩
                      · rw [hb3t] at ht3; simp [stepTerm, evalOp, hv6] at ht3
                      · rw [hb3t] at ht3; simp [stepTerm, evalOp, hv6] at ht3; subst ht3; exact ho3
                      · rw [hb3t] at ht3; simp [stepTerm, evalOp, hv6] at ht3
                    · rw [hb1t] at ht1; simp [stepTerm, evalOp, hv7, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
                    · rw [hb1t] at ht1; simp [stepTerm, evalOp, hv7, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
    · -- N execution
      cases hbN : bodyOf P gN with
      | none => simp [hbN] at hnOk
      | some body =>
        rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
        obtain ⟨⟨⟨hsb, _⟩, hvf⟩, hblks⟩ := hnOk
        cases hblk0 : body.blocks[0]? with
        | none => simp [hblk0] at hblks
        | some blk =>
          rw [hblk0] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨_, hsts⟩ := hblks
          split at hsts; swap; · cases hsts
          rename_i sid1 v1 c32 sid2 v2 pl m2 sid3 v3 csD dynN argsD effsD sid4 v4 opL opR nr hstL htmN
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hc32⟩, hbase⟩, hpath⟩, hcaD⟩, hopL⟩, hopR⟩, hnr⟩, hv1Ty⟩, hdynN⟩ := hsts
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
          have hvlt : 1 ≤ body.values.size := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
          have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ref (.cell cErr [])) hbN hsb
            (fun i hi _ => by cases i with | zero => exact ⟨.cell cErr [], rfl⟩ | succ _ => omega)
          let fr0 : Frame := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cErr []))
          rcases pl with ⟨pb, pp, pty⟩
          have hpb := placeBase_cap0_eq hbase; have hpp := stepPath_field_eq hpath; subst hpb; subst hpp
          have hs0 : blk.statements[0]? = some ⟨sid1, .define v1 (.const c32)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
          have hs1 : blk.statements[1]? = some ⟨sid2, .define v2 (.load ⟨.capabilityTarget 0, #[.field 0], pty⟩ m2)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
          have hs2 : blk.statements[2]? = some ⟨sid3, .define v3 (.call csD dynN argsD effsD)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
          have hs3 : blk.statements[3]? = some ⟨sid4, .define v4 (.binary (.add .checked) opL opR)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
          have hs4 : blk.statements[4]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          -- Stmt 0: const 32
          have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.const c32)⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hs0, rfl⟩
          have hstep0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat0
            (sconstInt?_evalExpr (by decide : 32 < 2 ^ 256) hc32) (by simp [fr0, Frame.setVal, frame0, hv1])
          let fr1 := (fr0.setVal v1 (.int 32)).succ
          -- Stmt 1: load capTarget 0 [field 0]
          obtain ⟨vi0, ci0, sty0, si0, fs0, hvi0, hci0, hck0, hsi0, hsk0, hfi0⟩ := hasViewField_spec hvf
          have hft0 : (fieldTys si0).bind (·[0]?) = some fs0[0].ty := by
            simp [fieldTys, hsk0, Array.getElem?_eq_getElem hfi0]
          have hfr1_0 : fr1.env[0]? = some (some (.ref (.cell cErr []))) := by
            dsimp only [fr1, Frame.succ]; rw [setVal_env_ne hnd.1.1]
            simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
          have hat1 : AtStmt fr1 blk ⟨sid2, .define v2 (.load ⟨.capabilityTarget 0, #[.field 0], pty⟩ m2)⟩ :=
            ⟨hfl, by simp [fr1, Frame.succ, fr0, Frame.setVal, frame0, hentb, hblk0],
              by simp [fr1, Frame.succ, fr0, Frame.setVal, frame0, hs1], rfl⟩
          have hstep1 := steps_loadView1 (P := P) (host := specHost regionLen creations) (I := I)
            hat1 hfr1_0 hvi0 hci0 hck0 hsi0 hft0 hcErr (by rfl)
            (by simp [fr1, Frame.succ, fr0, Frame.setVal, frame0, hv2]) (rest := rest) (w := w)
          let fr2 := (fr1.setVal v2 v0N).succ
          -- Stmt 2: call dynN(v2) -> 0
          obtain ⟨aD0, hargD, heffD, haD0⟩ := callArgsIs_1 hcaD
          subst heffD; rw [hargD] at hs2
          have hargsD : (#[aD0].mapM (fun o => fr2.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[v0N] := by
            have hv2' : fr2.env[v2]? = some (some v0N) := by
              dsimp only [fr2, Frame.succ]; exact Fe.Link2.setVal_env_self (by simp [fr1, Frame.succ, fr0, Frame.setVal, frame0, hv2])
            simp [Frame.value, haD0, hv2']
          have hdynBody : (nBodyOf P dynN).isSome = true := by
            unfold dynamicPayloadSizeStaticNOk bodyOf at hdynN
            cases h : nBodyOf P dynN with | none => simp [h] at hdynN | some _ => rfl
          have hat2 : AtStmt fr2 blk ⟨sid3, .define v3 (.call csD dynN #[aD0] #[])⟩ :=
            ⟨hfl, by simp [fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hentb, hblk0],
              by simp [fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hs2], rfl⟩
          have hstep2 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
            (s := s) (w := w) hat2 hargsD hdynBody (by simp [fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hv3])
            rfl (dynamicPayloadSizeStaticN_sound hdynN)
          let fr3 := (fr2.setVal v3 (.int 0)).succ
          -- Stmt 3: checked add 32 + 0 = 32
          have hfr3_L : fr3.env[opL.value]? = some (some (.int 32)) := by
            rw [hopL]; dsimp only [fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hnd.2.1.2.1, setVal_env_ne hnd.2.1.1]
            exact Fe.Link2.setVal_env_self (by simp [fr0, frame0, hv1])
          have hfr3_R : fr3.env[opR.value]? = some (some (.int 0)) := by
            rw [hopR]; dsimp only [fr3, Frame.succ]
            exact Fe.Link2.setVal_env_self (by simp [fr2, fr1, Frame.succ, setVal_env_size, fr0, frame0, hv3])
          cases hvi1 : body.values[v1]? with
          | none => simp [hvi1] at hv1Ty
          | some vi1 =>
            rw [hvi1] at hv1Ty
            have htyL : fr3.body.values[opL.value]?.map (·.ty) = some vi1.ty := by
              simp [fr3, fr2, fr1, Frame.succ, fr0, frame0, hopL, hvi1]
            have hat3 : AtStmt fr3 blk ⟨sid4, .define v4 (.binary (.add .checked) opL opR)⟩ :=
              ⟨hfl, by simp [fr3, fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hentb, hblk0],
                by simp [fr3, fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hs3], rfl⟩
            have hstep3 := step_define_add_checked_u256 (host := specHost regionLen creations) (I := I) (rest := rest)
              (s := s) (w := w) hat3 hfr3_L hfr3_R htyL hv1Ty (by decide)
              (by simp [fr3, fr2, fr1, Frame.succ, fr0, Frame.setVal, frame0, hv4])
            let fr4 := (fr3.setVal v4 (.int 32)).succ
            refine ⟨fr0, s, w, fr4, hent0,
              Steps.step hstep0 (hstep1.trans (hstep2.trans (.step hstep3 (.refl _ _ _)))), ?_⟩
            refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
              by simp [fr4, fr3, fr2, fr1, Frame.succ, fr0, frame0, hentb, hblk0],
              by simp [fr4, fr3, fr2, fr1, Frame.succ, fr0, frame0, hs4], htmN, ?_⟩
            have hv4e : fr4.env[nr.value]? = some (some (.int 32)) := by
              rw [hnr]; dsimp only [fr4, Frame.succ]
              exact Fe.Link2.setVal_env_self (by simp [fr3, fr2, fr1, Frame.succ, setVal_env_size, fr0, frame0, hv4])
            simp [RetVal, hv4e]

/-- Soundness of `core::abi::abi_payload_size<E>` for `arity = 0` (`→ 0`) and `arity = 1` (`→ 32`). -/
private theorem errAbiPayloadSize_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {arity cErr : Nat} {errValN : Value} {errArgsU : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : errAbiPayloadSizeOk P S.module gU gN arity = true)
    (harity : arity = 0 ∨ arity = 1)
    (herrU : (arity = 0 ∧ errArgsU = []) ∨
             (arity = 1 ∧ ∃ v0U, errArgsU = [.agg [v0U]]))
    (herrN : (arity = 0 ∧ s.cells[cErr]? = some (some errValN)) ∨
             (arity = 1 ∧ ∃ v0N, s.cells[cErr]? = some (some (.agg #[v0N]))))
    (hrun : ExecFunc S I gU errArgsU st o) :
    let ps := if arity = 0 then 0 else 32
    o = .ret [.int 256 ps] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cErr [])] #[] rest s w (.int ps) s w := by
  have hwrapN : ∀ {body : Body} {psN : FuncId} {ps : Nat},
      bodyOf P gN = some body → simpleBody P body 1 [0] = true →
      (∃ blk sid1 v1 cs args nr, body.blocks[0]? = some blk ∧
        blk.statements.toList = [⟨sid1, .define v1 (.call cs psN args #[])⟩] ∧
        blk.terminator = .return (some nr) ∧
        v1 < body.values.size ∧ callArgsIs args #[] [0] = true ∧ nr.value = v1) →
      (nBodyOf P psN).isSome = true →
      (∀ r', ReturnsTo P (specHost regionLen creations) I psN #[.ref (.cell cErr [])] #[] r' s w (.int ps) s w) →
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cErr [])] #[] rest s w (.int ps) s w := by
    intro body psN ps hbN hsb ⟨blk, sid1, v1, cs, args, nr, hblk0, hstL, htmN, hv1, hca, hnr⟩ hpsBody hpsRet
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
    have hvlt : 1 ≤ body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
    have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cErr [])) hbN hsb
      (fun i hi _ => by cases i with | zero => exact ⟨.cell cErr [], rfl⟩ | succ _ => omega)
    let fr0 : Frame := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cErr []))
    have hs0 : blk.statements[0]? = some ⟨sid1, .define v1 (.call cs psN args #[])⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
    have hs1 : blk.statements[1]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
    have hargs : (args.mapM (fun o => fr0.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ref (.cell cErr [])] := by
      obtain ⟨a0, hargEq, _, ha0⟩ := callArgsIs_1 hca
      rw [hargEq]
      have hv0 : fr0.env[0]? = some (some (.ref (.cell cErr []))) := by
        simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
      simp [Frame.value, ha0, hv0]
    have hstep0 := steps_call_body_define (host := specHost regionLen creations) (I := I) (rest := rest)
      ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hs0, rfl⟩ hargs hpsBody
      (by simp [fr0, Frame.setVal, frame0, hv1]) rfl (hpsRet _)
    let fr1 := (fr0.setVal v1 (.int ps)).succ
    refine ⟨fr0, s, w, fr1, hent0, hstep0, ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
      by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0],
      by simp [fr1, Frame.succ, fr0, frame0, hs1], htmN, ?_⟩
    simp [RetVal, fr1, Frame.succ, Frame.setVal, fr0, frame0, hnr, hv1]
  rcases harity with rfl | rfl
  · rcases herrU with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
    simp only [errAbiPayloadSizeOk] at hok
    split at hok; swap; · cases hok
    rename_i b1 body hus hbN
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
    split at hrest; swap; · cases hrest
    rename_i vR psU vR' blk hbdU htmU hblk0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨hvR', _⟩, hsts⟩ := hrest; subst hvR'
    split at hsts; swap; · cases hsts
    rename_i sid1 v1 cs psN args effs nr hstL htmN
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
    obtain ⟨⟨⟨hv1, hca⟩, hnr⟩, hpsOk⟩ := hsts
    have heff : effs = #[] := by unfold callArgsIs at hca; simpa [Array.isEmpty_iff] using (Bool.and_eq_true _ _ |>.mp hca).1
    subst heff
    obtain ⟨_, _, _, _, _, hb1, hph1, _, hblks⟩ := uSingleBlock_exec hus hrun
    obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbdU] at hbody
    rcases hbody_call_step (vs := []) hbody rfl with ⟨vals, st1, env1, hcall, hbv, hnil⟩ | ⟨_, hcall, _⟩
    swap
    · have := (errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := []) (cErr := cErr)
        (errValN := errValN) (w := w) hpsOk (.inl rfl) (.inl ⟨rfl, rfl⟩) herrN hcall).1; cases this
    have ⟨hretU, _⟩ := errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := []) (cErr := cErr)
      (errValN := errValN) (w := w) hpsOk (.inl rfl) (.inl ⟨rfl, rfl⟩) herrN hcall
    cases hretU
    have henv1 := bindVals_one_insert hbv; subst henv1
    have hcont := hbody_nil_eq hnil; subst hcont
    have hoRet : o = .ret [.int 256 0] st := by
      rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    have hpsBody : (nBodyOf P psN).isSome = true := by
      unfold errPayloadSizeOk bodyOf at hpsOk
      simp only [Bool.and_eq_true] at hpsOk
      cases h : nBodyOf P psN with | none => simp [h] at hpsOk | some _ => rfl
    exact ⟨hoRet, hwrapN hbN hsb ⟨blk, sid1, v1, cs, args, nr, hblk0, hstL, htmN, hv1, hca, hnr⟩ hpsBody
      (fun r' => (errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := r') (cErr := cErr)
        (errValN := errValN) hpsOk (.inl rfl) (.inl ⟨rfl, rfl⟩) herrN hcall).2)⟩
  · rcases herrU with ⟨h, _⟩ | ⟨_, v0U, rfl⟩; · cases h
    simp only [errAbiPayloadSizeOk] at hok
    split at hok; swap; · cases hok
    rename_i v0 sn0 b1 body hus hbN
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
    split at hrest; swap; · cases hrest
    rename_i vR psU a0 vR' blk hbdU htmU hblk0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨ha0, hvR'⟩, _⟩, hsts⟩ := hrest; subst ha0; subst hvR'
    split at hsts; swap; · cases hsts
    rename_i sid1 v1 cs psN args effs nr hstL htmN
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
    obtain ⟨⟨⟨hv1, hca⟩, hnr⟩, hpsOk⟩ := hsts
    have heff : effs = #[] := by unfold callArgsIs at hca; simpa [Array.isEmpty_iff] using (Bool.and_eq_true _ _ |>.mp hca).1
    subst heff
    obtain ⟨_, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have henv0 := bindVals_empty_one hbind; subst henv0
    obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbdU] at hbody
    rcases hbody_call_step (vs := [.agg [v0U]]) hbody (by simp [evalOp]) with ⟨vals, st1, env1, hcall, hbv, hnil⟩ | ⟨_, hcall, _⟩
    swap
    · have := (errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := []) (cErr := cErr)
        (errValN := errValN) (w := w) hpsOk (.inr rfl) (.inr ⟨rfl, v0U, rfl⟩) herrN hcall).1; cases this
    have ⟨hretU, _⟩ := errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := []) (cErr := cErr)
      (errValN := errValN) (w := w) hpsOk (.inr rfl) (.inr ⟨rfl, v0U, rfl⟩) herrN hcall
    cases hretU
    have henv1 := bindVals_one_insert hbv; subst henv1
    have hcont := hbody_nil_eq hnil; subst hcont
    have hoRet : o = .ret [.int 256 32] st := by
      rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    have hpsBody : (nBodyOf P psN).isSome = true := by
      unfold errPayloadSizeOk bodyOf at hpsOk
      simp only [Bool.and_eq_true] at hpsOk
      cases h : nBodyOf P psN with | none => simp [h] at hpsOk | some _ => rfl
    exact ⟨hoRet, hwrapN hbN hsb ⟨blk, sid1, v1, cs, args, nr, hblk0, hstL, htmN, hv1, hca, hnr⟩ hpsBody
      (fun r' => (errPayloadSize_sound (regionLen := regionLen) (creations := creations) (rest := r') (cErr := cErr)
        (errValN := errValN) hpsOk (.inr rfl) (.inr ⟨rfl, v0U, rfl⟩) herrN hcall).2)⟩

private theorem errEncode1_part1 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {blk : Block} {rt0 rt1 : RootInfo}
    {sid2 sid3 sid4 sidS0 sid5 sid6 sidS1 : Nat}
    {v2 v3 v4n v5 v6 : ValueId} {c32 c0 : SConst} {csT : String} {tailN : FuncId}
    {argsT : Array Fe.IR.Operand} {f3 op4 f5 op6 : Fe.IR.Operand} {tyS0 tyS1 : TypeId}
    {tailU : String} {b cErr cFrame : Nat} {e : HeapEntry}
    {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {rest : List Frame}
    {fr0 : Frame} {rootsArr : Array (Option Ref)}
    (hnf : NoFlags body) (hblk0 : body.blocks[0]? = some blk)
    (hrt0 : body.roots[0]? = some rt0) (hrt1 : body.roots[1]? = some rt1)
    (hfr0_b : fr0.body = body) (hfr0_blk : fr0.block = 0) (hfr0_st : fr0.stmt = 0)
    (hfr0_w : fr0.work = []) (hfr0_p : fr0.pending = none) (hfr0_ss : fr0.sessions = #[]) (hfr0_br : fr0.borrows = #[])
    (hfr0_r : fr0.roots = rootsArr) (hfr0_sz : fr0.env.size = body.values.size)
    (hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cErr []))))
    (hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cFrame []))))
    (hrootsArr : rootsArr = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])])
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hs0 : blk.statements[0]? = some ⟨sid2, .define v2 (.const c32)⟩)
    (hs1 : blk.statements[1]? = some ⟨sid3, .define v3 (.call csT tailN argsT #[])⟩)
    (hs2 : blk.statements[2]? = some ⟨sid4, .define v4n (.forward f3)⟩)
    (hs3 : blk.statements[3]? = some ⟨sidS0, .store ⟨.root 0, #[], tyS0⟩ op4⟩)
    (hs4 : blk.statements[4]? = some ⟨sid5, .define v5 (.const c0)⟩)
    (hs5 : blk.statements[5]? = some ⟨sid6, .define v6 (.forward f5)⟩)
    (hs6 : blk.statements[6]? = some ⟨sidS1, .store ⟨.root 1, #[], tyS1⟩ op6⟩)
    (hnd : [0, 1, v2, v3, v4n, v5, v6].Nodup)
    (hv2 : v2 < body.values.size) (hv3 : v3 < body.values.size) (hv4n : v4n < body.values.size)
    (hv5 : v5 < body.values.size) (hv6 : v6 < body.values.size)
    (hc32 : sconstInt? P c32 = some 32) (hc0 : sconstInt? P c0 = some 0)
    (hcaT : callArgsIs argsT #[] [1, v2] = true)
    (hf3 : f3.value = v3) (hop4 : op4.value = v4n) (hf5 : f5.value = v5) (hop6 : op6.value = v6)
    (htailOk : abiFrameTailOk P S.module tailU tailN = true)
    (haddr36 : e.addr + 4 + 32 < 2 ^ 256)
    (hcFrame : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + 4), .int 32])))
    (hcFrameLt : cFrame < s.cells.size)
    (hcallT : ExecFunc S I tailU [.agg [.ptr b 4, .int 256 32], .int 256 32] st
      (.ret [.agg [.ptr b (4 + 32), .int 256 (32 - 32)]] st)) :
    let sR0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
    let sR : InterpState := { sR0 with cells := sR0.cells.push none, tys := sR0.tys.push rt1.ty }
    let sA : InterpState := { sR with cells := sR.cells.set s.cells.size (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) (by simp [sR, sR0]) }
    let sB : InterpState := { sA with cells := sA.cells.set (s.cells.size + 1) (some (.int 0)) (by simp [sA, sR, sR0]) }
    ∃ fr7 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ sR w ⟨fr7 :: rest⟩ sB w ∧
      fr7.body = body ∧ fr7.block = 0 ∧ fr7.stmt = 7 ∧ fr7.work = [] ∧ fr7.pending = none ∧
      fr7.sessions = #[] ∧ fr7.borrows = #[] ∧ fr7.roots = rootsArr ∧
      fr7.env.size = body.values.size ∧
      fr7.env[0]? = some (some (.ref (.cell cErr []))) ∧
      fr7.env[1]? = some (some (.ref (.cell cFrame []))) := by
  intro sR0 sR sA sB
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hat0 : AtStmt fr0 blk ⟨sid2, .define v2 (.const c32)⟩ :=
    ⟨hfr0_b ▸ hnf, by rw [hfr0_b, hfr0_blk]; exact hblk0, by rw [hfr0_st]; exact hs0, hfr0_w⟩
  have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sR) (w := w) hat0 (sconstInt?_evalExpr (by decide : 32 < 2 ^ 256) hc32) (by rw [hfr0_sz]; exact hv2)
  let fr1 := (fr0.setVal v2 (.int 32)).succ
  have hfr1_r : fr1.roots = rootsArr := hsetRts fr0 v2 (.int 32) hfr0_b hfr0_r
  have hfr1_sz : fr1.env.size = body.values.size := by simp [fr1, Frame.succ, setVal_env_size, hfr0_sz]
  have hargsT : (argsT.mapM (fun o => fr1.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[.ref (.cell cFrame []), .int 32] := by
    obtain ⟨aT0, aT1, hargT, _, haT0, haT1⟩ := callArgsIs_2 hcaT
    rw [hargT]
    have h1' : fr1.env[1]? = some (some (.ref (.cell cFrame []))) := by
      dsimp only [fr1, Frame.succ]; rw [setVal_env_ne hnd.2.1.1]; exact hfr0_1
    have h2' : fr1.env[v2]? = some (some (.int 32)) := by
      dsimp only [fr1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr0_sz]; exact hv2)
    simp [Frame.value, haT0, haT1, h1', h2']
  have htailBody : (nBodyOf P tailN).isSome = true := by
    unfold abiFrameTailOk bodyOf at htailOk
    split at htailOk; swap; · cases htailOk
    cases h : nBodyOf P tailN with | none => simp [h] at * | some _ => rfl
  have hcFrameR : sR.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + 4), .int 32])) := by
    dsimp only [sR, sR0]
    simp only [Array.getElem?_push, Array.size_push, show cFrame ≠ s.cells.size + 1 by omega, show cFrame ≠ s.cells.size by omega, ↓reduceIte]
    exact hcFrame
  have hretTR := (abiFrameTail_sound (regionLen := regionLen) (creations := creations)
    (rest := { fr1 with work := [], pending := some ⟨.define v3, #[]⟩ } :: rest)
    (baseOff := 4) (flen := 32) (off := 32) (w := w) htailOk (by decide) (by decide) (by decide) haddr36 hcFrameR hcallT).2
  have hat1 : AtStmt fr1 blk ⟨sid3, .define v3 (.call csT tailN argsT #[])⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr1, Frame.succ, hfr0_st, hs1], rfl⟩
  have hst1 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    hat1 hargsT htailBody (by rw [hfr1_sz]; exact hv3) hfr0_p hretTR
  let fr2 := (fr1.setVal v3 (.agg #[.ptr (e.addr + 4 + 32), .int 0])).succ
  have hfr2_r : fr2.roots = rootsArr := hsetRts fr1 v3 (.agg #[.ptr (e.addr + 4 + 32), .int 0]) hfr0_b hfr1_r
  have hfr2_sz : fr2.env.size = body.values.size := by simp [fr2, Frame.succ, setVal_env_size, hfr1_sz]
  have hat2 : AtStmt fr2 blk ⟨sid4, .define v4n (.forward f3)⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr2, fr1, Frame.succ, hfr0_st, hs2], rfl⟩
  have hst2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sR) (w := w) hat2
    (by rw [hf3]; dsimp only [fr2, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr1_sz]; exact hv3))
    (by rw [hfr2_sz]; exact hv4n)
  let fr3 := (fr2.setVal v4n (.agg #[.ptr (e.addr + 4 + 32), .int 0])).succ
  have hfr3_r : fr3.roots = rootsArr := hsetRts fr2 v4n (.agg #[.ptr (e.addr + 4 + 32), .int 0]) hfr0_b hfr2_r
  have hfr3_sz : fr3.env.size = body.values.size := by simp [fr3, Frame.succ, setVal_env_size, hfr2_sz]
  have hat3 : AtStmt fr3 blk ⟨sidS0, .store ⟨.root 0, #[], tyS0⟩ op4⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr3, fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr3, fr2, fr1, Frame.succ, hfr0_st, hs3], rfl⟩
  have hst3 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := sR) (w := w) hat3 (hfr0_b ▸ hrt0) (by rw [hfr3_r, hrootsArr]; rfl)
    (by rw [hop4]; dsimp only [fr3, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr2_sz]; exact hv4n))
    (by simp [sR, sR0])
  have hsA_eq : { sR with cells := sR.cells.set! s.cells.size (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) } = sA := by
    simp [Array.set!, Array.setIfInBounds, sA, sR, sR0]
  rw [hsA_eq] at hst3
  let fr4 := fr3.succ
  have hat4 : AtStmt fr4 blk ⟨sid5, .define v5 (.const c0)⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr4, fr3, fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr4, fr3, fr2, fr1, Frame.succ, hfr0_st, hs4], rfl⟩
  have hst4 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sA) (w := w) hat4 (sconstInt?_evalExpr (by decide : 0 < 2 ^ 256) hc0) (by simp [fr4, Frame.succ, hfr3_sz, hv5])
  let fr5 := (fr4.setVal v5 (.int 0)).succ
  have hfr5_r : fr5.roots = rootsArr := hsetRts fr4 v5 (.int 0) hfr0_b hfr3_r
  have hfr5_sz : fr5.env.size = body.values.size := by simp [fr5, fr4, Frame.succ, setVal_env_size, hfr3_sz]
  have hat5 : AtStmt fr5 blk ⟨sid6, .define v6 (.forward f5)⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr5, fr4, fr3, fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr5, fr4, fr3, fr2, fr1, Frame.succ, hfr0_st, hs5], rfl⟩
  have hst5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sA) (w := w) hat5
    (by rw [hf5]; dsimp only [fr5, Frame.succ]; exact Fe.Link2.setVal_env_self (by simp [fr4, Frame.succ, hfr3_sz, hv5]))
    (by rw [hfr5_sz]; exact hv6)
  let fr6 := (fr5.setVal v6 (.int 0)).succ
  have hfr6_r : fr6.roots = rootsArr := hsetRts fr5 v6 (.int 0) hfr0_b hfr5_r
  have hfr6_sz : fr6.env.size = body.values.size := by simp [fr6, Frame.succ, setVal_env_size, hfr5_sz]
  have hat6 : AtStmt fr6 blk ⟨sidS1, .store ⟨.root 1, #[], tyS1⟩ op6⟩ :=
    ⟨hfr0_b ▸ hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hblk0], by simp [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ, hfr0_st, hs6], rfl⟩
  have hst6 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := sA) (w := w) hat6 (hfr0_b ▸ hrt1) (by rw [hfr6_r, hrootsArr]; rfl)
    (by rw [hop6]; dsimp only [fr6, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr5_sz]; exact hv6))
    (by simp [sA, sR, sR0])
  have hsB_eq : { sA with cells := sA.cells.set! (s.cells.size + 1) (some (.int 0)) } = sB := by
    simp [Array.set!, Array.setIfInBounds, sB, sA, sR, sR0]
  rw [hsB_eq] at hst6
  refine ⟨fr6.succ, Steps.step hst0 (hst1.trans (.step hst2 (hst3.trans (.step hst4 (.step hst5 hst6))))),
    hfr0_b, hfr0_blk, by simp [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ, hfr0_st], rfl, hfr0_p, hfr0_ss, hfr0_br, hfr6_r, hfr6_sz, ?_, ?_⟩
  · dsimp only [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.1.2.2.2.2.2.1, setVal_env_ne hnd.1.2.2.2.2.1,
      setVal_env_ne hnd.1.2.2.2.1, setVal_env_ne hnd.1.2.2.1, setVal_env_ne hnd.1.2.1]
    exact hfr0_0
  · dsimp only [fr6, fr5, fr4, fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.2.1.2.2.2.2.1, setVal_env_ne hnd.2.1.2.2.2.1,
      setVal_env_ne hnd.2.1.2.2.1, setVal_env_ne hnd.2.1.2.1, setVal_env_ne hnd.2.1.1]
    exact hfr0_1

private theorem errEncode1_part2 {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {blk : Block} {rt0 rt1 : RootInfo}
    {sid7 sid8 sid9 sid10 sid11 : Nat} {v7n v8n v9 v10 v11 : ValueId}
    {pty7 tyL1 tyL0 : TypeId} {m7 m8 m10 : ReadMode} {f8 f10 : Fe.IR.Operand}
    {cErr cFrame : Nat} {v0N : Value} {e : HeapEntry}
    {s : InterpState} {w : World} {rest : List Frame}
    {fr7 : Frame} {rootsArr : Array (Option Ref)}
    (hnf : NoFlags body) (hblk0 : body.blocks[0]? = some blk)
    (hrt0 : body.roots[0]? = some rt0) (hrt1 : body.roots[1]? = some rt1)
    (hvf0 : hasViewField P body 0 0 = true)
    (h7b : fr7.body = body) (h7blk : fr7.block = 0) (h7st : fr7.stmt = 7)
    (h7w : fr7.work = []) (h7p : fr7.pending = none)
    (h7ss : fr7.sessions = #[]) (h7br : fr7.borrows = #[])
    (h7r : fr7.roots = rootsArr) (h7sz : fr7.env.size = body.values.size)
    (h7_0 : fr7.env[0]? = some (some (.ref (.cell cErr []))))
    (h7_1 : fr7.env[1]? = some (some (.ref (.cell cFrame []))))
    (hrootsArr : rootsArr = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])])
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hs7 : blk.statements[7]? = some ⟨sid7, .define v7n (.load ⟨.capabilityTarget 0, #[.field 0], pty7⟩ m7)⟩)
    (hs8 : blk.statements[8]? = some ⟨sid8, .define v8n (.load ⟨.root 1, #[], tyL1⟩ m8)⟩)
    (hs9 : blk.statements[9]? = some ⟨sid9, .define v9 (.forward f8)⟩)
    (hs10 : blk.statements[10]? = some ⟨sid10, .define v10 (.load ⟨.root 0, #[], tyL0⟩ m10)⟩)
    (hs11 : blk.statements[11]? = some ⟨sid11, .define v11 (.forward f10)⟩)
    (hf8 : f8.value = v8n) (hf10 : f10.value = v10)
    (hv7n : v7n < body.values.size) (hv8n : v8n < body.values.size)
    (hv9 : v9 < body.values.size) (hv10 : v10 < body.values.size) (hv11 : v11 < body.values.size)
    (h1_7 : 1 ≠ v7n) (h1_8 : 1 ≠ v8n) (h1_9 : 1 ≠ v9) (h1_10 : 1 ≠ v10) (h1_11 : 1 ≠ v11)
    (h7_8 : v7n ≠ v8n) (h7_9 : v7n ≠ v9) (h7_10 : v7n ≠ v10) (h7_11 : v7n ≠ v11)
    (h9_10 : v9 ≠ v10) (h9_11 : v9 ≠ v11)
    (sB : InterpState)
    (hcErrB : sB.cells[cErr]? = some (some (.agg #[v0N])))
    (hcell1B : sB.cells[s.cells.size + 1]? = some (some (.int 0)))
    (hcell0B : sB.cells[s.cells.size]? = some (some (.agg #[.ptr (e.addr + 4 + 32), .int 0]))) :
    ∃ fr12 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ sB w ⟨fr12 :: rest⟩ sB w ∧
      fr12.body = body ∧ fr12.block = 0 ∧ fr12.stmt = 12 ∧ fr12.work = [] ∧ fr12.pending = none ∧
      fr12.sessions = #[] ∧ fr12.borrows = #[] ∧ fr12.env.size = body.values.size ∧
      fr12.env[v7n]? = some (some v0N) ∧
      fr12.env[1]? = some (some (.ref (.cell cFrame []))) ∧
      fr12.env[v9]? = some (some (.int 0)) ∧
      fr12.env[v11]? = some (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) := by
  obtain ⟨vi0', ci0, sty0, si0, fs0, hvi0', hci0, hck0, hsi0, hsk0, hfi0⟩ := hasViewField_spec hvf0
  have hft0 : (fieldTys si0).bind (·[0]?) = some fs0[0].ty := by
    simp [fieldTys, hsk0, Array.getElem?_eq_getElem hfi0]
  have hat7 : AtStmt fr7 blk ⟨sid7, .define v7n (.load ⟨.capabilityTarget 0, #[.field 0], pty7⟩ m7)⟩ :=
    ⟨h7b ▸ hnf, by rw [h7b, h7blk]; exact hblk0, by rw [h7st]; exact hs7, h7w⟩
  have hst7 : Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ sB w ⟨(fr7.setVal v7n v0N).succ :: rest⟩ sB w :=
    steps_loadView1 (P := P) (host := specHost regionLen creations) (I := I)
      hat7 h7_0 (h7b ▸ hvi0') hci0 hck0 hsi0 hft0 hcErrB (by rfl) (by rw [h7sz]; exact hv7n)
  let fr8 := (fr7.setVal v7n v0N).succ
  have hfr8_r : fr8.roots = rootsArr := hsetRts fr7 v7n v0N h7b h7r
  have hfr8_sz : fr8.env.size = body.values.size := by simp [fr8, Frame.succ, setVal_env_size, h7sz]
  have hat8 : AtStmt fr8 blk ⟨sid8, .define v8n (.load ⟨.root 1, #[], tyL1⟩ m8)⟩ :=
    ⟨h7b ▸ hnf, by simp [fr8, Frame.succ, h7b, h7blk, hblk0], by simp [fr8, Frame.succ, h7st, hs8], rfl⟩
  have hst8 := steps_load_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := sB) (w := w) (val := .int 0) hat8 (h7b ▸ hrt1) (by rw [hfr8_r, hrootsArr]; rfl)
    hcell1B (by rw [hfr8_sz]; exact hv8n)
  let fr9 := (fr8.setVal v8n (.int 0)).succ
  have hfr9_r : fr9.roots = rootsArr := hsetRts fr8 v8n (.int 0) h7b hfr8_r
  have hfr9_sz : fr9.env.size = body.values.size := by simp [fr9, Frame.succ, setVal_env_size, hfr8_sz]
  have hat9 : AtStmt fr9 blk ⟨sid9, .define v9 (.forward f8)⟩ :=
    ⟨h7b ▸ hnf, by simp [fr9, fr8, Frame.succ, h7b, h7blk, hblk0], by simp [fr9, fr8, Frame.succ, h7st, hs9], rfl⟩
  have hst9 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sB) (w := w) hat9
    (by rw [hf8]; dsimp only [fr9, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr8_sz]; exact hv8n))
    (by rw [hfr9_sz]; exact hv9)
  let fr10 := (fr9.setVal v9 (.int 0)).succ
  have hfr10_r : fr10.roots = rootsArr := hsetRts fr9 v9 (.int 0) h7b hfr9_r
  have hfr10_sz : fr10.env.size = body.values.size := by simp [fr10, Frame.succ, setVal_env_size, hfr9_sz]
  have hat10 : AtStmt fr10 blk ⟨sid10, .define v10 (.load ⟨.root 0, #[], tyL0⟩ m10)⟩ :=
    ⟨h7b ▸ hnf, by simp [fr10, fr9, fr8, Frame.succ, h7b, h7blk, hblk0], by simp [fr10, fr9, fr8, Frame.succ, h7st, hs10], rfl⟩
  have hst10 := steps_load_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := sB) (w := w) hat10 (h7b ▸ hrt0) (by rw [hfr10_r, hrootsArr]; rfl)
    hcell0B (by rw [hfr10_sz]; exact hv10)
  let fr11 := (fr10.setVal v10 (.agg #[.ptr (e.addr + 4 + 32), .int 0])).succ
  have hfr11_sz : fr11.env.size = body.values.size := by simp [fr11, Frame.succ, setVal_env_size, hfr10_sz]
  have hat11 : AtStmt fr11 blk ⟨sid11, .define v11 (.forward f10)⟩ :=
    ⟨h7b ▸ hnf, by simp [fr11, fr10, fr9, fr8, Frame.succ, h7b, h7blk, hblk0], by simp [fr11, fr10, fr9, fr8, Frame.succ, h7st, hs11], rfl⟩
  have hst11 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sB) (w := w) hat11
    (by rw [hf10]; dsimp only [fr11, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hfr10_sz]; exact hv10))
    (by rw [hfr11_sz]; exact hv11)
  let fr12 := (fr11.setVal v11 (.agg #[.ptr (e.addr + 4 + 32), .int 0])).succ
  have hfr12_sz : fr12.env.size = body.values.size := by simp [fr12, Frame.succ, setVal_env_size, hfr11_sz]
  have hv7e : fr12.env[v7n]? = some (some v0N) :=
    (succ_setVal_env_ne fr11 h7_11).trans <| (succ_setVal_env_ne fr10 h7_10).trans <|
    (succ_setVal_env_ne fr9 h7_9).trans <| (succ_setVal_env_ne fr8 h7_8).trans <|
    succ_setVal_env_self fr7 (by rw [h7sz]; exact hv7n)
  have hv1e : fr12.env[1]? = some (some (.ref (.cell cFrame []))) :=
    (succ_setVal_env_ne fr11 h1_11).trans <| (succ_setVal_env_ne fr10 h1_10).trans <|
    (succ_setVal_env_ne fr9 h1_9).trans <| (succ_setVal_env_ne fr8 h1_8).trans <|
    (succ_setVal_env_ne fr7 h1_7).trans h7_1
  have hv9e : fr12.env[v9]? = some (some (.int 0)) :=
    (succ_setVal_env_ne fr11 h9_11).trans <| (succ_setVal_env_ne fr10 h9_10).trans <|
    succ_setVal_env_self fr9 (by rw [hfr9_sz]; exact hv9)
  have hv11e : fr12.env[v11]? = some (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) :=
    Fe.Link2.setVal_env_self (by rw [hfr11_sz]; exact hv11)
  exact ⟨fr12, hst7.trans (hst8.trans (.step hst9 (hst10.trans (.step hst11 (.refl _ _ _))))),
    h7b, h7blk, by simp [fr12, fr11, fr10, fr9, fr8, Frame.succ, h7st], rfl, h7p, h7ss, h7br, hfr12_sz,
    hv7e, hv1e, hv9e, hv11e⟩

/-- Soundness of `<E as Encode<Sol>>::encode` for `arity = 0` (no-op) and `arity = 1` (writes word at `e.addr + 4`). -/
private theorem errEncode_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {arity cErr cFrame b : Nat} {e : HeapEntry} {errValN : Value} {v0U : Fe.Sonatina.H.Val}
    {v0N : Value} {word : Nat} {encArgsU : List Fe.Sonatina.H.Val}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut} {rest : List Frame}
    (hok : errEncodeOk P S.module gU gN arity = true)
    (harity : arity = 0 ∨ arity = 1)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : (if arity = 0 then 4 else 36) ≤ e.len)
    (herrU : (arity = 0 ∧ encArgsU = [.agg [.ptr b 4, .int 256 0]]) ∨
             (arity = 1 ∧ encArgsU = [.agg [v0U], .agg [.ptr b 4, .int 256 32]] ∧ ScalarEncVal v0U v0N word))
    (herrN : (arity = 0 ∧ s.cells[cErr]? = some (some errValN)) ∨
             (arity = 1 ∧ s.cells[cErr]? = some (some (.agg #[v0N]))))
    (hcFrame : s.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + 4), .int (if arity = 0 then 0 else 32)])))
    (hrun : ExecFunc S I gU encArgsU st o) :
    ∃ (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
      o = .ret [] st' ∧
      G ≤ G' ∧ G'.spent = G.spent ∧ G'.objs = G.objs ∧ G'.heap = G.heap ∧
      (∀ id < s.cells.size, (¬ ∃ eo ∈ G.objs, eo.cell = id) → s'.cells[id]? = s.cells[id]?) ∧
      (∀ blk', blk' < st.blocks.size → blk' ≠ b → st'.blocks[blk']? = st.blocks[blk']?) ∧
      st'.blocks.size = st.blocks.size ∧
      st'.heapReq = st.heapReq ∧
      StRel G' s' w' st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cErr []), .ref (.cell cFrame [])] #[] rest s w unitValue s' w' := by
  rcases harity with rfl | rfl
  · -- arity = 0: no-op!
    rcases herrU with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
    unfold errEncodeOk at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hu, hnOk⟩ := hok
    have hoRet : o = .ret [] st := by
      split at hu; swap; · cases hu
      rename_i v0 sn0 b1 hus
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hu
      obtain ⟨hbd, htm⟩ := hu
      obtain ⟨_, _, _, _, _, hb1, hph1, _, hblks⟩ := uSingleBlock_exec hus hrun
      obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
      rw [hbd] at hbody; have hcont := hbody_nil_eq hbody; subst hcont
      rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, ho⟩ | ⟨_, ht, _⟩
      · rw [htm] at ht; simp [stepTerm] at ht
      · rw [htm] at ht; simp [stepTerm] at ht; subst ht; exact ho
      · rw [htm] at ht; simp [stepTerm] at ht
    have hretN : ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cErr []), .ref (.cell cFrame [])] #[] rest s w unitValue s w := by
      cases hbN : bodyOf P gN with
      | none => simp [hbN] at hnOk
      | some body =>
        rw [hbN] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
        obtain ⟨⟨hsb, _⟩, hblks⟩ := hnOk
        cases hblk0 : body.blocks[0]? with
        | none => simp [hblk0] at hblks
        | some blk =>
          rw [hblk0] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨_, hsts⟩ := hblks
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
          have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ref (.cell cErr [])) (v1 := .ref (.cell cFrame [])) hbN hsb
            (fun i _ => by rcases i with _ | _ | _ <;> simp)
          let fr0 : Frame := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cErr []))).setVal 1 (.ref (.cell cFrame []))
          split at hsts
          · rename_i sid2 v2 hstL htmN
            simp only [decide_eq_true_eq] at hsts
            have hs0 : blk.statements[0]? = some ⟨sid2, .define v2 (.const (.value .unit))⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
            have hs1 : blk.statements[1]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
            have hat0 : AtStmt fr0 blk ⟨sid2, .define v2 (.const (.value .unit))⟩ :=
              ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hs0, rfl⟩
            have hstep0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
              (s := s) (w := w) (val := unitValue) hat0
              (by simp [evalExpr, constValue, unitValue]) (by simp [fr0, Frame.setVal, frame0, hsts])
            let fr1 := (fr0.setVal v2 unitValue).succ
            exact ⟨fr0, s, w, fr1, hent0, .step hstep0 (.refl _ _ _),
              rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
              by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0],
              by simp [fr1, Frame.succ, fr0, frame0, hs1], htmN, rfl⟩
          · rename_i hstL htmN
            have hs0 : blk.statements[0]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
            exact ⟨fr0, s, w, fr0, hent0, .refl _ _ _,
              rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
              by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hs0], htmN, rfl⟩
          · cases hsts
    exact ⟨G, s, w, st, hoRet, W.le_refl G, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hrel, hretN⟩
  · -- arity = 1: tail(frame, 32) + encode_field(v0, frame, 0, tail)
    rcases herrU with ⟨h, _⟩ | ⟨_, rfl, hsc⟩; · cases h
    rcases herrN with ⟨h, _⟩ | ⟨_, hcErr⟩; · cases h
    simp only [show (1 = 0) ↔ False from by decide, ↓reduceIte] at hfit hcFrame
    simp only [errEncodeOk] at hok
    split at hok; swap; · cases hok
    rename_i v0 sName v1 sn1 b1 body hus hbN
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hent0, hpc2⟩, hblks1⟩, hrts2⟩, hins2⟩, hnfB⟩, hvsz2⟩, hvf0⟩, hlkS⟩, hinL⟩, hrtK⟩, hrest⟩ := hok
    split at hrest; swap; · cases hrest
    rename_i v4 sn4 tailU a1 v7 t7 a0 v8 sn8 efU a7 a1' a4 blk hbdU htmU hblk0
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha1'⟩, ha4⟩, ha7⟩, hndU⟩, hpar0⟩, hsts⟩ := hrest
    rw [ha0, ha1, ha1', ha4, ha7] at hbdU
    split at hsts; swap; · cases hsts
    rename_i sid2 v2 c32 sid3 v3 csT tailN argsT effsT sid4 v4n f3 sidS0 pS0 tyS0 op4
      sid5 v5 c0 sid6 v6 f5 sidS1 pS1 tyS1 op6 sid7 v7n pl7 m7
      sid8 v8n pL1 tyL1 m8 sid9 v9 f8 sid10 v10 pL0 tyL0 m10 sid11 v11 f10
      sid12 v12 csEf efN argsEf effsEf hstL htmN
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff] at hsts
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hv2⟩, hv3⟩, hv4n⟩, hv5⟩, hv6⟩, hv7n⟩, hv8n⟩, hv9⟩, hv10⟩, hv11⟩, hv12⟩,
      hc32⟩, hc0⟩, hcaT⟩, hf3⟩, hpS0⟩, hop4⟩, hf5⟩, hpS1⟩, hop6⟩, hbase7⟩, hpath7⟩,
      hpL1⟩, hf8⟩, hpL0⟩, hf10⟩, hcaEf⟩, htailOk⟩, hefOk⟩ := hsts
    have hcFrameLt : cFrame < s.cells.size := (Array.getElem?_eq_some_iff.mp hcFrame).1
    have hmemLt : w.memory.size < UInt256.size := hrel.heap.memLt
    obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
    have hmemLt' : w.memory.size < 2 ^ 256 := hmemLt
    have haddr36 : e.addr + 4 + 32 < 2 ^ 256 := by omega
    -- U execution of errEncode
    obtain ⟨_, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have henv0 := bindVals_empty_two hbind; subst henv0
    obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbdU] at hbody
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndU
    have hev1 : evalOp (((∅ : HEnv).insert v0 (.agg [v0U])).insert v1 (.agg [.ptr b 4, .int 256 32])) (.var v1) =
        some (.agg [.ptr b 4, .int 256 32]) := by simp [evalOp]
    have hargsT_U : [Fe.Sonatina.Operand.var v1, .imm 256 32].mapM
        (evalOp (((∅ : HEnv).insert v0 (.agg [v0U])).insert v1 (.agg [.ptr b 4, .int 256 32]))) =
        some [.agg [.ptr b 4, .int 256 32], .int 256 32] := by simp [evalOp]
    rcases hbody_call_step hbody hargsT_U with ⟨valsT, stT, env1, hcallT, hbvT, hbody2⟩ | ⟨_, hcallT, _⟩
    swap
    · have := (abiFrameTail_sound (regionLen := regionLen) (creations := creations) (rest := [])
        (baseOff := 4) (flen := 32) (off := 32) (w := w) htailOk (by decide) (by decide) (by decide) haddr36 hcFrame hcallT).1; cases this
    have ⟨hretTU, hretTN⟩ := abiFrameTail_sound (regionLen := regionLen) (creations := creations) (rest := [])
      (baseOff := 4) (flen := 32) (off := 32) (w := w) htailOk (by decide) (by decide) (by decide) haddr36 hcFrame hcallT
    cases hretTU
    have henv1 := bindVals_one_insert hbvT; subst henv1
    have hev0_1 : evalOp ((((∅ : HEnv).insert v0 (.agg [v0U])).insert v1 (.agg [.ptr b 4, .int 256 32])).insert v4 (.agg [.ptr b 36, .int 256 0])) (.var v0) =
        some (.agg [v0U]) := by
      simp only [evalOp]; rw [insert_ne (Ne.symm hndU.1.2.1), insert_ne (Ne.symm hndU.1.1)]; simp
    have hsi2 : stepInst S.ctx I ((((∅ : HEnv).insert v0 (.agg [v0U])).insert v1 (.agg [.ptr b 4, .int 256 32])).insert v4 (.agg [.ptr b 36, .int 256 0])) st
        (.extractConst (.var v0) 0) = .ok [v0U] st := by simp [stepInst, hev0_1]
    obtain ⟨env2, hbv2, hbody3⟩ := hbody_inst_ok hbody2 hsi2
    have henv2 := bindVals_one_insert hbv2; subst henv2
    have hargsEf_U : [Fe.Sonatina.Operand.var v7, .var v1, .imm 256 0, .var v4].mapM
        (evalOp (((((∅ : HEnv).insert v0 (.agg [v0U])).insert v1 (.agg [.ptr b 4, .int 256 32])).insert v4 (.agg [.ptr b 36, .int 256 0])).insert v7 v0U)) =
        some [v0U, .agg [.ptr b 4, .int 256 32], .int 256 0, .agg [.ptr b 36, .int 256 0]] := by
      simp only [List.mapM_cons, List.mapM_nil, evalOp]
      rw [insert_ne (Ne.symm hndU.2.1.2.1), insert_ne (Ne.symm hndU.2.1.1),
        insert_ne (Ne.symm hndU.2.2.1.1)]
      simp
    rcases hbody_call_step hbody3 hargsEf_U with ⟨valsEf, stEf, env3, hcallEf, hbvEf, hbody4⟩ | ⟨_, hcallEf, _⟩
    swap
    · obtain ⟨_, hcontra, _⟩ := encodeFieldStatic_sound (regionLen := regionLen) (creations := creations)
        (baseOff := 4) (flen := 32) (off := 0) (tailN := .agg #[.ptr (e.addr + 36), .int 0]) (rest := []) hefOk hsc hrel he hb (by omega) (by decide) (by omega)
        hcFrame hcFrameLt (by rintro ⟨_, h⟩; cases h) hcallEf
      cases hcontra
    -- Set up N-side entry of errEncode (allocating 2 local slots at s.cells.size and s.cells.size + 1)
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push (body.roots[0]!.ty) }
    let s2 : InterpState := { s1 with cells := s1.cells.push none, tys := s1.tys.push (body.roots[1]!.ty) }
    have hnf : NoFlags body := simpleNoFlags_noFlags hnfB
    cases hrt0 : body.roots[0]? with
    | none => simp [hrt0] at hrtK
    | some rt0 =>
      cases hrt1 : body.roots[1]? with
      | none => simp [hrt0, hrt1] at hrtK
      | some rt1 =>
        rw [hrt0, hrt1] at hrtK; simp only [Bool.and_eq_true] at hrtK
        obtain ⟨hrt0K, hrt1K⟩ := hrtK
        let sR0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
        let sR : InterpState := { sR0 with cells := sR0.cells.push none, tys := sR0.tys.push rt1.ty }
        let sA : InterpState := { sR with cells := sR.cells.set s.cells.size (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) (by simp [sR, sR0]) }
        let sB : InterpState := { sA with cells := sA.cells.set (s.cells.size + 1) (some (.int 0)) (by simp [sA, sR, sR0]) }
        have hsB_lt : ∀ i < s.cells.size, sB.cells[i]? = s.cells[i]? := by
          intro i hi
          dsimp only [sB, sA, sR, sR0]
          rw [Array.getElem?_set_ne (by simp) (by omega),
            Array.getElem?_set_ne (by simp) (by omega)]
          simp [Array.getElem?_push, show i ≠ s.cells.size + 1 by omega, show i ≠ s.cells.size by omega, hi]
        have hrelB : StRel G sB w st :=
          StRel.cellsAgree hrel fun eo heo => by
            obtain ⟨_, hx, _⟩ := hrel.objs.cell eo heo
            exact hsB_lt eo.cell (Array.getElem?_eq_some_iff.mp hx).1
        have hcFrameB : sB.cells[cFrame]? = some (some (.agg #[.ptr (e.addr + 4), .int 32])) := by
          rw [hsB_lt cFrame hcFrameLt]; exact hcFrame
        have hcFrameLtB : cFrame < sB.cells.size := by simp [sB, sA, sR, sR0]; omega
        -- Enter body & step N-side statements 0..12
        have hrootsL : body.roots.toList = [rt0, rt1] := by
          have hl : body.roots.toList.length = 2 := by simpa using hrts2
          cases h : body.roots.toList with
          | nil => simp [h] at hl
          | cons r0 rs =>
            cases rs with
            | nil => simp [h] at hl
            | cons r1 rs' =>
              cases rs' with
              | cons _ _ => simp [h] at hl
              | nil =>
                have h0' : body.roots[0]? = some r0 := by rw [← Array.getElem?_toList, h]; rfl
                have h1' : body.roots[1]? = some r1 := by rw [← Array.getElem?_toList, h]; rfl
                rw [hrt0] at h0'; cases h0'; rw [hrt1] at h1'; cases h1'; rfl
        have hrootsEq : body.roots = #[rt0, rt1] := by
          have := congrArg List.toArray hrootsL; simpa using this
        generalize hInLEq : body.inputs.toList = ins at hinL
        revert hInLEq
        split at hinL; swap; · intro _; cases hinL
        rename_i sp0 sp1
        intro hInLEq
        cases hvi0 : body.values[0]? with
        | none => simp [hvi0] at hinL
        | some vi0 =>
          cases hvi1 : body.values[1]? with
          | none => simp [hvi0, hvi1] at hinL
          | some vi1 =>
            rw [hvi0, hvi1] at hinL; simp only [Bool.and_eq_true] at hinL
            obtain ⟨hcap0, hcap1⟩ := hinL
            have hnb := hbN; unfold bodyOf nBodyOf at hnb
            cases hfunc : P.funcs[gN]? with
            | none => simp [hfunc] at hnb
            | some func =>
              rw [hfunc] at hnb
              cases hfk : func.kind with
              | intrinsic _ _ _ _ => simp [hfk] at hnb
              | body ow pr dr res b' =>
                simp [hfk] at hnb; subst b'
                let rootsArr : Array (Option Ref) := #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])]
                let frInit : Frame :=
                  { func := gN, body := body, block := 0, stmt := 0,
                    env := Array.replicate body.values.size none, roots := rootsArr,
                    borrows := #[], pending := none, sessions := #[],
                    flags := (body.drops.map (·.flags)).getD #[] }
                let fr0 : Frame := (frInit.setVal 0 (.ref (.cell cErr []))).setVal 1 (.ref (.cell cFrame []))
                have hent : EnterOk P (specHost regionLen creations) I gN
                    #[.ref (.cell cErr []), .ref (.cell cFrame [])] #[] s w fr0 sR w := by
                  have hrootsAny : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
                      (∀ rt : RootInfo, (match rt.kind with | .localSlot _ => true | _ => false) = true →
                        f rt = some <$> (Ref.cell · []) <$> newCell rt.ty none) →
                      ((body.roots.mapM f).run s).run = pure (.ok (rootsArr, sR)) := by
                    intro f hf
                    rw [Array.mapM_eq_mapM_toList, hrootsL]
                    simp only [List.mapM_cons, List.mapM_nil, hf rt0 hrt0K, hf rt1 hrt1K]
                    have hszP : s.cells.size + 1 = (s.cells.push none).size := by simp
                    dsimp only [rootsArr]; rw [hszP]; rfl
                  have hflInit : (({ func := gN, body := body, block := 0, stmt := 0, env := Array.replicate body.values.size none, roots := rootsArr, borrows := #[], pending := none, sessions := #[], flags := (body.drops.map (·.flags)).getD #[] } : Frame).applyFlags (.blockStart 0) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
                    applyFlags_eq (fr := frInit) hnf _
                  have hdef0 : (frInit.define 0 (.ref (.cell cErr [])) : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 (.ref (.cell cErr []))) :=
                    define_eq (fr := frInit) (by show 0 < (Array.replicate body.values.size (none : Option Value)).size; simp; omega)
                  have hdef1 : ((frInit.setVal 0 (.ref (.cell cErr []))).define 1 (.ref (.cell cFrame [])) : InterpM Fe.EVM.Env World Frame) =
                      pure fr0 :=
                    define_eq (fr := frInit.setVal 0 (.ref (.cell cErr []))) (by rw [Frame.setVal_env_size]; show 1 < (Array.replicate body.values.size (none : Option Value)).size; simp; omega)
                  have hmat0 : (materialize P vi0.ty (.ref (.cell cErr [])) : InterpM Fe.EVM.Env World Value) = pure (.ref (.cell cErr [])) := by
                    obtain ⟨ti, ck, tgt, hti, htk⟩ := isCapTy_spec hcap0
                    unfold materialize typeInfo; simp [hti, htk]
                  have hmat1 : (materialize P vi1.ty (.ref (.cell cFrame [])) : InterpM Fe.EVM.Env World Value) = pure (.ref (.cell cFrame [])) := by
                    obtain ⟨ti, ck, tgt, hti, htk⟩ := isCapTy_spec hcap1
                    unfold materialize typeInfo; simp [hti, htk]
                  have ha0 : (#[Value.ref (.cell cErr []), Value.ref (.cell cFrame [])] : Array Value)[0]? = some (.ref (.cell cErr [])) := rfl
                  have ha1 : (#[Value.ref (.cell cErr []), Value.ref (.cell cFrame [])] : Array Value)[1]? = some (.ref (.cell cFrame [])) := rfl
                  have hfrInitB : frInit.body = body := rfl
                  unfold EnterOk enter
                  simp only [hfunc, hfk, hpc2, show (#[Value.ref (.cell cErr []), Value.ref (.cell cFrame [])] : Array Value).size = 2 from rfl,
                    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind]
                  simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                  rw [hrootsAny _ (fun rt hrt => by cases hk : rt.kind <;> simp [hk] at hrt ⊢)]
                  simp only [Fe.M.exec_pure, hent0, hflInit, StateT.run_pure, ExceptT.run_pure, pure_bind]
                  rw [← Array.foldlM_toList, hInLEq]
                  simp only [List.foldlM_cons, List.foldlM_nil, ha0, ha1, expectSome_some,
                    Frame.valueTy, hfrInitB, hvi0, map_pure, pure_bind, hmat0, hdef0,
                    Frame.setVal_body, hvi1, hmat1, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                -- Execute the 13 statements of blk 0
                have hrt0_eq : ∃ nm0, rt0.kind = .localSlot nm0 := by
                  cases h : rt0.kind <;> simp [h] at hrt0K; exact ⟨_, rfl⟩
                have hrt1_eq : ∃ nm1, rt1.kind = .localSlot nm1 := by
                  cases h : rt1.kind <;> simp [h] at hrt1K; exact ⟨_, rfl⟩
                obtain ⟨nm0, hrt0k⟩ := hrt0_eq
                obtain ⟨nm1, hrt1k⟩ := hrt1_eq
                have hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr := by
                  intro fr v x hfb hfr
                  unfold Frame.setVal; dsimp only; rw [hfb, hfr, hrootsEq]
                  simp [rootsArr, hrt0k, hrt1k]
                have hfr0_b : fr0.body = body := rfl
                have hfr0_r : fr0.roots = rootsArr := by
                  have h1 : (frInit.setVal 0 (.ref (.cell cErr []))).roots = rootsArr := hsetRts frInit 0 _ rfl rfl
                  exact hsetRts _ 1 _ rfl h1
                have hfr0_sz : fr0.env.size = body.values.size := by
                  simp [fr0, Frame.setVal, frInit]
                have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cErr []))) := by
                  simp [fr0, Frame.setVal, frInit, show 0 < body.values.size by omega]
                have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cFrame []))) := by
                  simp [fr0, Frame.setVal, frInit, show 1 < body.values.size by omega]
                -- Helper: step statements 0..12
                have hpl7Eq : pl7 = ⟨.capabilityTarget 0, #[.field 0], pl7.ty⟩ := by
                  rcases pl7 with ⟨pb7, pp7, pty7⟩; have h1 := placeBase_cap0_eq hbase7; have h2 := stepPath_field_eq hpath7; subst h1; subst h2; rfl
                rw [hpl7Eq, hpS0, hpS1, hpL1, hpL0] at hstL
                have hs0 : blk.statements[0]? = some ⟨sid2, .define v2 (.const c32)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs1 : blk.statements[1]? = some ⟨sid3, .define v3 (.call csT tailN argsT effsT)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs2 : blk.statements[2]? = some ⟨sid4, .define v4n (.forward f3)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs3 : blk.statements[3]? = some ⟨sidS0, .store ⟨.root 0, #[], tyS0⟩ op4⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs4 : blk.statements[4]? = some ⟨sid5, .define v5 (.const c0)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs5 : blk.statements[5]? = some ⟨sid6, .define v6 (.forward f5)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs6 : blk.statements[6]? = some ⟨sidS1, .store ⟨.root 1, #[], tyS1⟩ op6⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs7 : blk.statements[7]? = some ⟨sid7, .define v7n (.load ⟨.capabilityTarget 0, #[.field 0], pl7.ty⟩ m7)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs8 : blk.statements[8]? = some ⟨sid8, .define v8n (.load ⟨.root 1, #[], tyL1⟩ m8)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs9 : blk.statements[9]? = some ⟨sid9, .define v9 (.forward f8)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs10 : blk.statements[10]? = some ⟨sid10, .define v10 (.load ⟨.root 0, #[], tyL0⟩ m10)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs11 : blk.statements[11]? = some ⟨sid11, .define v11 (.forward f10)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs12 : blk.statements[12]? = some ⟨sid12, .define v12 (.call csEf efN argsEf effsEf)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
                have hs13 : blk.statements[13]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
                have heffT : effsT = #[] := by unfold callArgsIs at hcaT; simpa [Array.isEmpty_iff] using (Bool.and_eq_true _ _ |>.mp hcaT).1
                have heffEf : effsEf = #[] := by unfold callArgsIs at hcaEf; simpa [Array.isEmpty_iff] using (Bool.and_eq_true _ _ |>.mp hcaEf).1
                subst heffT; subst heffEf
                simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
                -- Stmts 0..6: const 32, call tailN, forward, store root 0, const 0, forward, store root 1 -> (fr7, sB)
                have hnd7 : [0, 1, v2, v3, v4n, v5, v6].Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, not_or]
                  exact ⟨⟨hndN.1.1, hndN.1.2.1, hndN.1.2.2.1, hndN.1.2.2.2.1, hndN.1.2.2.2.2.1, hndN.1.2.2.2.2.2.1, by simp⟩,
                    ⟨hndN.2.1.1, hndN.2.1.2.1, hndN.2.1.2.2.1, hndN.2.1.2.2.2.1, hndN.2.1.2.2.2.2.1, by simp⟩,
                    ⟨hndN.2.2.1.1, hndN.2.2.1.2.1, hndN.2.2.1.2.2.1, hndN.2.2.1.2.2.2.1, by simp⟩,
                    ⟨hndN.2.2.2.1.1, hndN.2.2.2.1.2.1, hndN.2.2.2.1.2.2.1, by simp⟩,
                    ⟨hndN.2.2.2.2.1.1, hndN.2.2.2.2.1.2.1, by simp⟩,
                    ⟨hndN.2.2.2.2.2.1.1, by simp⟩, by simp⟩
                have hPart1 := errEncode1_part1 (S := S) (P := P) (regionLen := regionLen) (creations := creations) (I := I)
                  (rest := rest) (e := e) (s := s) (w := w) (st := st) (fr0 := fr0) (rootsArr := rootsArr)
                  hnf hblk0 hrt0 hrt1 hfr0_b rfl rfl rfl rfl rfl rfl hfr0_r hfr0_sz hfr0_0 hfr0_1 rfl hsetRts
                  hs0 hs1 hs2 hs3 hs4 hs5 hs6 hnd7 hv2 hv3 hv4n hv5 hv6 hc32 hc0 hcaT hf3 hop4 hf5 hop6
                  htailOk haddr36 hcFrame hcFrameLt hcallT
                obtain ⟨fr7, hsteps1, h7b, h7blk, h7st, h7w, h7p, h7ss, h7br, h7r, h7sz, h7_0, h7_1⟩ := hPart1
                -- Stmts 7..12 + return
                have hcErrB : sB.cells[cErr]? = some (some (.agg #[v0N])) := by
                  rw [hsB_lt cErr (Array.getElem?_eq_some_iff.mp hcErr).1]; exact hcErr
                have hcell1B : sB.cells[s.cells.size + 1]? = some (some (.int 0)) := by
                  simp [sB, sA, sR, sR0]
                have hcell0B : sB.cells[s.cells.size]? = some (some (.agg #[.ptr (e.addr + 4 + 32), .int 0])) := by
                  dsimp only [sB, sA]
                  rw [Array.getElem?_set_ne (by simp [sR, sR0]) (by omega)]
                  simp [sR, sR0]
                rcases hndN with ⟨_, ⟨_, _, _, _, _, h1_7, h1_8, h1_9, h1_10, h1_11, _⟩,
                  _, _, _, _, _, ⟨h7_8, h7_9, h7_10, h7_11, _⟩, _, ⟨h9_10, h9_11, _⟩, _⟩
                obtain ⟨fr12, hsteps2, h12b, h12blk, h12st, h12w, h12p, h12ss, h12br, h12sz, hv7e, hv1e, hv9e, hv11e⟩ :=
                  errEncode1_part2 (P := P) (regionLen := regionLen) (creations := creations) (I := I)
                    (rest := rest) (e := e) (s := s) (w := w) (fr7 := fr7) (rootsArr := rootsArr)
                    hnf hblk0 hrt0 hrt1 hvf0 h7b h7blk h7st h7w h7p h7ss h7br h7r h7sz h7_0 h7_1 rfl hsetRts
                    hs7 hs8 hs9 hs10 hs11 hf8 hf10 hv7n hv8n hv9 hv10 hv11
                    h1_7 h1_8 h1_9 h1_10 h1_11 h7_8 h7_9 h7_10 h7_11 h9_10 h9_11 sB hcErrB hcell1B hcell0B
                have hargsEf : (argsEf.mapM (fun o => fr12.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
                    pure #[v0N, .ref (.cell cFrame []), .int 0, .agg #[.ptr (e.addr + 4 + 32), .int 0]] := by
                  unfold callArgsIs at hcaEf; simp only [Bool.and_eq_true, beq_iff_eq] at hcaEf
                  obtain ⟨_, haEfL⟩ := hcaEf
                  rw [Array.mapM_eq_mapM_toList]
                  rcases argsEf with ⟨al⟩
                  change (al.map (·.value)) = [v7n, 1, v9, v11] at haEfL
                  cases al with
                  | nil => simp at haEfL
                  | cons a0 t1 =>
                    cases t1 with
                    | nil => simp at haEfL
                    | cons a1 t2 =>
                      cases t2 with
                      | nil => simp at haEfL
                      | cons a2 t3 =>
                        cases t3 with
                        | nil => simp at haEfL
                        | cons a3 t4 =>
                          cases t4 with
                          | cons _ _ => simp at haEfL
                          | nil =>
                            simp only [List.map_cons, List.map_nil, List.cons.injEq] at haEfL
                            simp [List.mapM_cons, List.mapM_nil, Frame.value, haEfL.1, haEfL.2.1, haEfL.2.2.1, haEfL.2.2.2.1,
                              hv7e, hv1e, hv9e, hv11e]
                have hefBody : (nBodyOf P efN).isSome = true := by
                  unfold encodeFieldStaticOk bodyOf at hefOk
                  split at hefOk; swap; · cases hefOk
                  cases h : nBodyOf P efN with | none => simp [h] at * | some _ => rfl
                obtain ⟨sEf, hretEfU, hGleEf, hkeepEf, hrelEf, _, hretEfN⟩ :=
                  encodeFieldStatic_sound (regionLen := regionLen) (creations := creations)
                    (baseOff := 4) (flen := 32) (off := 0) (tailN := .agg #[.ptr (e.addr + 4 + 32), .int 0])
                    (rest := { fr12 with work := [], pending := some ⟨.define v12, #[]⟩ } :: rest)
                    hefOk hsc hrelB he hb (by omega) (by decide) (by omega)
                    hcFrameB hcFrameLtB (by rintro ⟨_, h⟩; cases h) hcallEf
                cases hretEfU
                have henv3 := bindVals_one_insert hbvEf; subst henv3
                have hcont4 := hbody_nil_eq hbody4; subst hcont4
                have hoRet : o = .ret [] (st.write (.at b 4) (Fe.Sonatina.H.Val.int 256 word).cells) := by
                  rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, ho⟩ | ⟨_, ht, _⟩
                  · rw [htmU] at ht; simp [stepTerm] at ht
                  · rw [htmU] at ht; simp [stepTerm] at ht; subst ht; exact ho
                  · rw [htmU] at ht; simp [stepTerm] at ht
                have hat12 : AtStmt fr12 blk ⟨sid12, .define v12 (.call csEf efN argsEf #[])⟩ :=
                  ⟨h12b ▸ hnf, by rw [h12b, h12blk]; exact hblk0, by rw [h12st]; exact hs12, h12w⟩
                have hst12 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                  hat12 hargsEf hefBody (by rw [h12sz]; exact hv12) h12p hretEfN
                let fr13 := (fr12.setVal v12 (.agg #[.ptr (e.addr + 4 + 32), .int 0])).succ
                have hretN : ReturnsTo P (specHost regionLen creations) I gN
                    #[.ref (.cell cErr []), .ref (.cell cFrame [])] #[] rest s w unitValue sEf
                    { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + 4 + 0) 32 } :=
                  ⟨fr0, sR, w, fr13, hent,
                    hsteps1.trans (hsteps2.trans hst12),
                    rfl, h12ss, h12br, fun _ => by rw [applyFlags_eq (h12b ▸ hnf) _]; rfl, blk, none,
                    by simp [fr13, Frame.succ, h12b, h12blk, hblk0],
                    by simp [fr13, Frame.succ, h12st, hs13], htmN, rfl⟩
                have hcellsKeep : ∀ id < s.cells.size, (¬ ∃ eo ∈ G.objs, eo.cell = id) → sEf.cells[id]? = s.cells[id]? := by
                  intro id hid hnoObj
                  have hltB : id < sB.cells.size := by simp [sB, sA, sR, sR0]; omega
                  rw [hkeepEf.2.1 id hltB (.inr hnoObj), hsB_lt id hid]
                have hblkOther : ∀ blk', blk' < st.blocks.size → blk' ≠ b →
                    (st.write (.at b 4) (Fe.Sonatina.H.Val.int 256 word).cells).blocks[blk']? = st.blocks[blk']? := by
                  intro blk' _ hne
                  rw [Fe.Sonatina.H.write_blocks_get?]
                  cases st.blocks[blk']? <;> simp [hne]
                have hblkSz : (st.write (.at b 4) (Fe.Sonatina.H.Val.int 256 word).cells).blocks.size = st.blocks.size :=
                  Fe.Sonatina.H.write_blocks_size st b 4 _
                have hreqEq : (st.write (.at b 4) (Fe.Sonatina.H.Val.int 256 word).cells).heapReq = st.heapReq := rfl
                exact ⟨{ G with written := (b, 4, 4 + 32) :: G.written }, sEf,
                  { w with memory := (Fe.Sem.natBytes word 32).write 0 w.memory (e.addr + 4 + 0) 32 },
                  st.write (.at b 4) (Fe.Sonatina.H.Val.int 256 word).cells,
                  hoRet, hGleEf, rfl, rfl, rfl, hcellsKeep, hblkOther, hblkSz, hreqEq, hrelEf, hretN⟩


/-! ### Section 3: `encodeCalldata_sound` -/

private theorem load_ptr0_of_cells_re {st : Fe.Sonatina.H.State} {objBlk off b : Nat}
    (h : st.cellsAt objBlk off 32 = (Fe.Sonatina.H.Val.ptr b 0).cells) :
    st.load objBlk off (.int 256) = some (.ptr b 0) := by
  unfold Fe.Sonatina.H.State.load; dsimp only; rw [h]
  rw [Fe.Sonatina.H.cells_val st (.ptr b 0) rfl]
  have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.ptr b 0).cells = some (b, 0) := by
    simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.fragsOf, List.finRange_succ]
  rw [hfrags]; simp

private theorem load_int_of_cells_re {st : Fe.Sonatina.H.State} {objBlk off n : Nat}
    (hn : n < 2 ^ 256)
    (h : st.cellsAt objBlk off 32 = (Fe.Sonatina.H.Val.int 256 n).cells) :
    st.load objBlk off (.int 256) = some (.int 256 n) := by
  unfold Fe.Sonatina.H.State.load; dsimp only; rw [h]
  have hmap : (Fe.Sonatina.H.Val.int 256 n).cells.mapM (fun c : MByte => c.val? st.addrOf) =
      some (Fe.Sonatina.H.wordBytes n).toList := by
    simpa [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] using
      Fe.Sonatina.H.cells_val st (.int 256 n) rfl
  rw [hmap]
  have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int 256 n).cells = none := by
    have hlen : (Fe.Sonatina.H.Val.int 256 n).cells.length = 32 := Fe.Sonatina.H.cells_length (.int 256 n) rfl
    have hne : (Fe.Sonatina.H.Val.int 256 n).cells ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    cases hcs : (Fe.Sonatina.H.Val.int 256 n).cells with
    | nil => exact absurd hcs hne
    | cons c rest =>
      have hc0 : c ∈ (Fe.Sonatina.H.Val.int 256 n).cells := hcs ▸ List.mem_cons_self
      simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc0
      obtain ⟨_, _, rfl⟩ := hc0
      simp [Fe.Sonatina.H.fragsOf]
  rw [hfrags]
  have hwb : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes n).toList.toArray⟩).toNat = n := by
    have hba : (⟨(Fe.Sonatina.H.wordBytes n).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes n := by
      rw [Reasoning.Theory.byteArray_toList_eq, Array.toArray_toList]
    rw [hba, Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
    exact UInt256.toNat_ofNat_of_lt hn
  simp only [hwb, hn, ↓reduceIte]

private theorem tempBuf_store3_cells {st : Fe.Sonatina.H.State} {objBlk b len0 cap : Nat}
    (hobj : ObjBlock st objBlk 96) :
    let v : Fe.Sonatina.H.Val := .agg [.ptr b 0, .int 256 len0, .int 256 cap]
    let st' : Fe.Sonatina.H.State := st.write (.at objBlk 0) v.cells
    ObjBlock st' objBlk 96 ∧
    st'.blocks.size = st.blocks.size ∧
    (∀ b' ≠ objBlk, st'.blocks[b']? = st.blocks[b']?) ∧
    st'.heapReq = st.heapReq ∧
    st'.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr b 0).cells ∧
    st'.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 cap).cells ∧
    (st'.cellsAt objBlk 0 32).all MByte.written = true ∧
    (st'.cellsAt objBlk 64 32).all MByte.written = true := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes, -⟩ := hobj
  let v : Fe.Sonatina.H.Val := .agg [.ptr b 0, .int 256 len0, .int 256 cap]
  let cs0 := (Fe.Sonatina.H.Val.ptr b 0).cells
  let cs1 := (Fe.Sonatina.H.Val.int 256 len0).cells
  let cs2 := (Fe.Sonatina.H.Val.int 256 cap).cells
  have hcs0_len : cs0.length = 32 := Fe.Sonatina.H.cells_length (.ptr b 0) rfl
  have hcs1_len : cs1.length = 32 := Fe.Sonatina.H.cells_length (.int 256 len0) rfl
  have hcs2_len : cs2.length = 32 := Fe.Sonatina.H.cells_length (.int 256 cap) rfl
  have hv_cells : v.cells = cs0 ++ cs1 ++ cs2 := by
    simp [v, cs0, cs1, cs2, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll, List.append_assoc]
  have hv_len : v.cells.length = 96 := by
    rw [hv_cells, List.length_append, List.length_append, hcs0_len, hcs1_len, hcs2_len]
  have hblk' : ∃ blk', (st.write (.at objBlk 0) v.cells).blocks[objBlk]? = some blk' ∧
      blk'.kind = .obj ∧ blk'.size = 96 ∧ blk'.bytes.size = 96 := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  obtain ⟨blk', hblk'eq, hkind', hsz', hbytes'⟩ := hblk'
  have hget_cell : ∀ i < 96, blk'.bytes.getD i (.byte 0) = v.cells.getD i (.byte 0) := by
    intro i hi
    have hblt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hszle : 0 + v.cells.length ≤ st.blocks[objBlk].bytes.size := by
      have heq : st.blocks[objBlk] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
      rw [heq, hbytes, hv_len]
    have hcell := Fe.Sonatina.H.cell_write st objBlk 0 v.cells objBlk i hblt hszle
    simp only [Fe.Sonatina.H.State.cell, hblk'eq, Option.map_some, Option.getD_some, true_and, Nat.zero_le,
      ↓reduceIte, Nat.sub_zero] at hcell
    rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hcells0 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 0 32 = cs0 := by
    unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq]
    apply List.ext_getElem (by simp [hcs0_len])
    intro i hi1 _
    have hi : i < 32 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [hget_cell i (by omega), hv_cells,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, hcs0_len, hcs1_len, hcs2_len]; omega),
      List.getElem_append_left (by rw [List.length_append, hcs0_len, hcs1_len]; omega),
      List.getElem_append_left (by omega)]
  have hcells2 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 64 32 = cs2 := by
    unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq]
    apply List.ext_getElem (by simp [hcs2_len])
    intro i hi1 _
    have hi : i < 32 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [hget_cell (64 + i) (by omega), hv_cells,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, hcs0_len, hcs1_len, hcs2_len]; omega),
      List.getElem_append_right (by rw [List.length_append, hcs0_len, hcs1_len]; omega)]
    simp [hcs0_len, hcs1_len]
  have hwr0 : cs0.all MByte.written = true := by
    simp only [cs0, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  have hwr2 : cs2.all MByte.written = true := by
    simp only [cs2, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  have hne : ∀ b' ≠ objBlk, (st.write (.at objBlk 0) v.cells).blocks[b']? = st.blocks[b']? := by
    intro b' hne; rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b']? <;> simp [hne]
  exact ⟨⟨blk', hblk'eq, hkind', hsz', hbytes', by decide⟩,
    Fe.Sonatina.H.write_blocks_size st objBlk 0 v.cells, hne, rfl,
    hcells0, hcells2, by rw [hcells0]; exact hwr0, by rw [hcells2]; exact hwr2⟩

private theorem tempBuf_setLen_cells {st : Fe.Sonatina.H.State} {objBlk b newLen cap : Nat}
    (hobj : ObjBlock st objBlk 96)
    (hc0 : st.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr b 0).cells)
    (hc2 : st.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 cap).cells) :
    let st' := st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 newLen).cells
    st'.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr b 0).cells ∧
    st'.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 newLen).cells ∧
    st'.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 cap).cells := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes, -⟩ := hobj
  let cs := (Fe.Sonatina.H.Val.int 256 newLen).cells
  have hcsLen : cs.length = 32 := Fe.Sonatina.H.cells_length (.int 256 newLen) rfl
  have hblt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hszle : 32 + cs.length ≤ st.blocks[objBlk].bytes.size := by
    have heq : st.blocks[objBlk] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
    rw [heq, hbytes, hcsLen]; omega
  have hblk' : ∃ blk', (st.write (.at objBlk 32) cs).blocks[objBlk]? = some blk' ∧
      ∀ i, blk'.bytes.getD i (.byte 0) =
        if 32 ≤ i then (cs[i - 32]?).getD (blk.bytes.getD i (.byte 0))
        else blk.bytes.getD i (.byte 0) := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    refine ⟨_, rfl, fun i => ?_⟩
    have hcell := Fe.Sonatina.H.cell_write st objBlk 32 cs objBlk i hblt hszle
    simp only [Fe.Sonatina.H.State.cell, Fe.Sonatina.H.write_blocks_get?, hblk, ↓reduceIte,
      Option.map_some, Option.getD_some, true_and] at hcell
    simpa [Array.getD_eq_getD_getElem?] using hcell
  obtain ⟨blk', hblk'eq, hget⟩ := hblk'
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc0]; unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq, hblk]
    apply List.ext_getElem (by simp)
    intro i hi _; have hi' : i < 32 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [hget i]; simp [show ¬(32 ≤ i) by omega]
  · unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq]
    apply List.ext_getElem (by simp; exact hcsLen.symm)
    intro i hi _; have hi' : i < 32 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range]
    rw [hget (32 + i)]
    simp only [show 32 ≤ 32 + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by omega : i < cs.length)]; rfl
  · rw [← hc2]; unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq, hblk]
    apply List.ext_getElem (by simp)
    intro i hi _; have hi' : i < 32 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range]
    rw [hget (64 + i)]
    simp only [show 32 ≤ 64 + i by omega, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega : cs.length ≤ 64 + i - 32)]; rfl

private theorem tempBuf_objLoad_step {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {objBlk v2 b len cap : Nat} {bufS : String}
    (hobj : ObjBlock st objBlk 96)
    (hstr : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256])
    (hv2 : env[v2]? = some (.ptr objBlk 0))
    (hc0 : st.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr b 0).cells)
    (hc1 : st.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 len).cells)
    (hc2 : st.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 cap).cells)
    (hlen : len < 2 ^ 256) (hcap : cap < 2 ^ 256) :
    stepInst S.ctx I env st (.objLoad (.struct bufS) (.var v2)) =
      .ok [.agg [.ptr b 0, .int 256 len, .int 256 cap]] st := by
  obtain ⟨blk, hblk, _, hblksz, _, _⟩ := hobj
  have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.HSection.ctx, hstr, Fe.Sonatina.H.widths]
  have hsz : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = some 96 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.HSection.ctx, hstr]
  have hrange : st.range (.ptr objBlk 0) 96 = some (.at objBlk 0) := by
    unfold Fe.Sonatina.H.State.range
    simp [hblk, hblksz]
  have hwr96 : (st.cellsAt objBlk 0 96).all MByte.written = true := by
    simp only [Fe.Sonatina.H.State.cellsAt, hblk, List.all_eq_true, List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    have hsplit : blk.bytes.getD (0 + i) (.byte 0) ∈ st.cellsAt objBlk 0 32 ∨
        blk.bytes.getD (0 + i) (.byte 0) ∈ st.cellsAt objBlk 32 32 ∨
        blk.bytes.getD (0 + i) (.byte 0) ∈ st.cellsAt objBlk 64 32 := by
      by_cases h1 : i < 32
      · left; simp only [Fe.Sonatina.H.State.cellsAt, hblk, List.mem_map, List.mem_range]
        exact ⟨i, h1, rfl⟩
      · by_cases h2 : i < 64
        · right; left; simp only [Fe.Sonatina.H.State.cellsAt, hblk, List.mem_map, List.mem_range]
          exact ⟨i - 32, by omega, by congr 1; omega⟩
        · right; right; simp only [Fe.Sonatina.H.State.cellsAt, hblk, List.mem_map, List.mem_range]
          exact ⟨i - 64, by omega, by congr 1; omega⟩
    rcases hsplit with h | h | h
    · rw [hc0] at h; simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at h; rcases h with ⟨_, _, heq⟩; rw [← heq]; rfl
    · rw [hc1] at h; simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at h; rcases h with ⟨_, _, heq⟩; rw [← heq]; rfl
    · rw [hc2] at h; simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at h; rcases h with ⟨_, _, heq⟩; rw [← heq]; rfl
  have hld0 := load_ptr0_of_cells_re hc0
  have hld1 := load_int_of_cells_re hlen hc1
  have hld2 := load_int_of_cells_re hcap hc2
  have hldTy : st.loadTy S.ctx.structs objBlk Fe.Sonatina.H.sizeFuel 0 (.struct bufS) =
      some (.agg [.ptr b 0, .int 256 len, .int 256 cap], 96) := by
    simp [Fe.Sonatina.H.State.loadTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.Ty.fieldTys,
      Fe.Sonatina.H.HSection.ctx, hstr, hld0, hld1, hld2]
  simp only [stepInst, evalOp, hv2, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, hht, hsz, hrange, hwr96, hldTy]

/-- Enter `encode_calldata`: 2 params (`selU` → value 0, `errArgN` → root 0) and 3 roots (`paramPlace 1`, `localSlot`, `localSlot`). -/
private theorem encodeCalldataN_enter {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {selU : Nat} {errArgN : Value} {s : InterpState} {w : World}
    {r0 rt1 rt2 : RootInfo} {sp0 sp1 : AddressSpace} {vi0 : Fe.IR.ValueInfo}
    (hfn : bodyOf P fid = some b)
    (hp : b.paramCount = 2) (hroots : b.roots = #[r0, rt1, rt2])
    (hins : b.inputs = #[⟨.param 0 sp0 false, .value 0⟩, ⟨.param 1 sp1 false, .root 0⟩])
    (hvi0 : b.values[0]? = some vi0) (hty0 : isIntTy P vi0.ty 32 false = true)
    (htyR0 : P.types[r0.ty]?.isSome = true) (hcR0 : capTy P r0.ty = false)
    (hr0 : (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr1 : (match rt1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr2 : (match rt2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hfl : NoFlags b) :
    let s1 : InterpState :=
      { s with cells := ((s.cells.push (some errArgN)).push none).push none,
               tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
    let fr0 : Frame := (frame0 fid b #[] s.cells.size).setVal 0 (.int selU)
    EnterOk P host I fid #[.int selU, errArgN] #[] s w fr0 s1 w := by
  intro s1 fr0
  have hnb := hfn
  unfold bodyOf nBodyOf at hnb
  cases hfunc : P.funcs[fid]? with
  | none => simp [hfunc] at hnb
  | some func =>
    rw [hfunc] at hnb
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hnb
    | body owner proj dimpl res body' =>
      simp [hfk] at hnb; subst body'
      have hbrL : b.roots.toList = [r0, rt1, rt2] := by rw [hroots]
      have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell s.cells.size []) := by
        cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (simp [hk] at hr0)
      have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
        cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (simp [hk] at hr1)
      have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
        cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (simp [hk] at hr2)
      let frInit := frame0 fid b #[] s.cells.size
      have hfrInit :
          Frame.mk fid b b.entry 0 (Array.replicate b.values.size none)
            #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])]
            #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) = frInit := by
        simp [frInit, frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
      have hfrInit_roots : frInit.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] :=
        congrArg Frame.roots hfrInit.symm
      have hsetR : fr0.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
        dsimp only [fr0, Frame.setVal]
        rw [hfrInit_roots, show frInit.body = b from rfl, hroots]
        cases hk0' : r0.kind <;> cases hk1' : rt1.kind <;> cases hk2' : rt2.kind <;>
          first | (simp [hk0'] at hr0; done)
                | (simp [hk1'] at hr1; done)
                | (simp [hk2'] at hr2; done)
                | simp [Array.zip, hk0', hk1', hk2']
      have hflEq : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) hfl _
      have hty0Is : P.types[vi0.ty]?.isSome = true ∧ capTy P vi0.ty = false := by
        unfold isIntTy at hty0
        cases h : P.types[vi0.ty]? with
        | none => simp [h] at hty0
        | some ti =>
          rw [h] at hty0; simp only [beq_iff_eq] at hty0
          exact ⟨by simp, by cases ti; dsimp only at hty0; subst hty0; simp [capTy, h]⟩
      have hmat0 : (materialize P vi0.ty (.int selU) : InterpM Fe.EVM.Env World Value) = pure (.int selU) :=
        materialize_nonCap hty0Is.1 hty0Is.2
      have hmat1 : (materialize P r0.ty errArgN : InterpM Fe.EVM.Env World Value) = pure errArgN :=
        materialize_nonCap htyR0 hcR0
      let sA : InterpState := { s with cells := ((s.cells.push none).push none).push none,
                                       tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
      have hcellEq :
          (((s.cells.push none).push none).push none).setIfInBounds s.cells.size (some errArgN) =
          ((s.cells.push (some errArgN)).push none).push none := by
        apply Array.toList_inj.mp
        simp only [Array.toList_setIfInBounds, Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append, ← Array.length_toList, List.set_append]
        simp
      have hwc : (writeCell s.cells.size [] errArgN : InterpM Fe.EVM.Env World Unit).run sA = pure ((), s1) := by
        have hltC : s.cells.size < sA.cells.size := by simp [sA]; omega
        have hgetC : sA.cells[s.cells.size]'hltC = none := by
          dsimp only [sA]; rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        have hsetC : sA.cells.set s.cells.size (some errArgN) hltC = s1.cells := by
          have h := hcellEq; rw [Array.setIfInBounds, dite_eq_left hltC] at h; exact h
        have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run st = pure (st, st) := fun _ => rfl
        have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Fe.EVM.Env World Unit).run st = pure ((), st') := fun _ _ => rfl
        simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hltC, ↓reduceDIte, hgetC,
          List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC, s1, sA]
      have hmap3 : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
          (#[r0, rt1, rt2].mapM f) = (do let a ← f r0; let b ← f rt1; let c ← f rt2; pure #[a, b, c]) := by
        intro f; simp [Array.mapM_eq_mapM_toList]
      have hncRun : ∀ (ty : TypeId) (st : InterpState),
          ((some <$> (Ref.cell · []) <$> newCell ty none : InterpM Fe.EVM.Env World (Option Ref)).run st) =
          pure (some (.cell st.cells.size []), { st with cells := st.cells.push none, tys := st.tys.push ty }) := fun _ _ => rfl
      have hfold2 : ∀ (f : Frame → Input → InterpM Fe.EVM.Env World Frame) (fr : Frame) (i0 i1 : Input),
          (#[i0, i1].foldlM f fr) = (do let fr' ← f fr i0; f fr' i1) := by
        intro f fr i0 i1; simp
      have hv0lt : 0 < b.values.size := (Array.getElem?_eq_some_iff.mp hvi0).1
      have hdef0 : (frInit.define 0 (.int selU) : InterpM Fe.EVM.Env World Frame) = pure fr0 :=
        define_eq (by simp [frInit, frame0, hv0lt])
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
      have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by rw [hsetR]; rfl
      unfold EnterOk enter
      simp only [hfunc, hfk, hp, show (#[Value.int selU, errArgN]).size = 2 from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind,
        hroots, hmap3, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      cases hk0' : r0.kind <;> cases hk1' : rt1.kind <;> cases hk2' : rt2.kind <;>
        first | (simp [hk0'] at hr0; done) | (simp [hk1'] at hr1; done) | (simp [hk2'] at hr2; done) |
          (simp only [hncRun, pure_bind, Array.size_push, hfrInit, hflEq, hins, hfold2,
            show (#[Value.int selU, errArgN])[0]? = some (.int selU) from rfl,
            show (#[Value.int selU, errArgN])[1]? = some errArgN from rfl,
            show (#[r0, rt1, rt2])[0]? = some r0 from rfl,
            expectSome_some, map_pure, hvt0, hmat0, hdef0, hfr0_r0,
            StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, Fe.M.exec_pure];
           cases errArgN with
           | ref r =>
             cases r with
             | host hk =>
               cases hk <;> (
                 simp only [StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, Fe.M.exec_bind]
                 rw [hmat1]; dsimp only [sA] at hwc
                 simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hwc, pure_bind])
             | _ =>
               simp only [StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, Fe.M.exec_bind]
               rw [hmat1]; dsimp only [sA] at hwc
               simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hwc, pure_bind]
           | _ =>
             simp only [StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
               Fe.M.exec_bind]
             rw [hmat1]
             dsimp only [sA] at hwc
             simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hwc, pure_bind])

/-- N-side `encode_calldata`: block 0 through the live branch (`nb4→nb1` or `nb2`) to entry of block 3 (`stmt = 0`). -/
private theorem encodeCalldataN_b0_to_b3 {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {nb0 nb1 nb2 nb3 nb4 : Block} {r0 : RootInfo}
    {sid2 sid3 sid4 sid5 sid6 sid7 sid8 sid9 sid10 sid11 sid12 : Nat}
    {n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 nParam : ValueId}
    {c4 cHead c28 : SConst} {tyV0 tyN3 tyN10 : TypeId}
    {fn2 fn5 fn8 opAddL opAddR opLt1L opLt1R opBr1 : Fe.IR.Operand}
    {csAps csDc1 : String} {apsN dcN : FuncId} {argsAps argsDc1 : Array Fe.IR.Operand}
    {tThen1 tElse1 : Successor}
    {arity selU c0 : Nat} {s : InterpState} {w : World} {rest : List Frame}
    {fr0 : Frame} {rootsArr : Array (Option Ref)}
    (harity : arity = 0 ∨ arity = 1)
    (hnf : NoFlags body)
    (hb0 : body.blocks[0]? = some nb0) (hb1 : body.blocks[1]? = some nb1)
    (hb2 : body.blocks[2]? = some nb2) (hb3 : body.blocks[3]? = some nb3)
    (hb4 : body.blocks[4]? = some nb4)
    (hrt0 : body.roots[0]? = some r0)
    (hfr0_b : fr0.body = body) (hfr0_blk : fr0.block = 0) (hfr0_st : fr0.stmt = 0)
    (hfr0_w : fr0.work = []) (hfr0_p : fr0.pending = none)
    (hfr0_ss : fr0.sessions = #[]) (hfr0_br : fr0.borrows = #[])
    (hfr0_r : fr0.roots = rootsArr) (hfr0_sz : fr0.env.size = body.values.size)
    (hfr0_0 : fr0.env[0]? = some (some (.int selU)))
    (hrc0 : rootsArr[0]? = some (some (.cell c0 [])))
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hnb0_st : nb0.statements.toList =
      [⟨sid2, .define n2 (.const c4)⟩,
       ⟨sid3, .define n3 (.forward fn2)⟩,
       ⟨sid4, .define n4 (.makeView ⟨.root 0, #[], tyV0⟩ .read)⟩,
       ⟨sid5, .define n5 (.call csAps apsN argsAps #[])⟩,
       ⟨sid6, .define n6 (.forward fn5)⟩,
       ⟨sid7, .define n7 (.call csDc1 dcN argsDc1 #[])⟩,
       ⟨sid8, .define n8 (.binary (.add .wrapping) opAddL opAddR)⟩,
       ⟨sid9, .define n9 (.forward fn8)⟩,
       ⟨sid10, .define n10 (.const cHead)⟩,
       ⟨sid11, .define n11 (.const c28)⟩,
       ⟨sid12, .define n12 (.binary (.comp .lt) opLt1L opLt1R)⟩])
    (hnb0_tm : nb0.terminator = .branch opBr1 tThen1 tElse1)
    (hb0nd : [0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12].Nodup)
    (hb0lt : [0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12].all (· < body.values.size) = true)
    (hc4 : sconstInt? P c4 = some 4) (hfn2 : fn2.value = n2)
    (hcaAps : callArgsIs argsAps #[] [n4] = true) (hfn5 : fn5.value = n5)
    (hcaDc1 : callArgsIs argsDc1 #[] [n6] = true)
    (hopAddL : opAddL.value = n3) (hopAddR : opAddR.value = n7) (hfn8 : fn8.value = n8)
    (hn3Ty : body.values[n3]?.map (·.ty) = some tyN3) (hn3Int : isIntTy P tyN3 256 false = true)
    (hcHead : sconstInt? P cHead = some (if arity = 0 then 0 else 32))
    (hc28 : sconstInt? P c28 = some 28)
    (hopLt1L : opLt1L.value = n10) (hopLt1R : opLt1R.value = n11)
    (hn10Ty : body.values[n10]?.map (·.ty) = some tyN10) (hn10Int : isIntTy P tyN10 256 false = true)
    (hopBr1 : opBr1.value = n12)
    (htThen1 : tThen1 = ⟨4, #[]⟩) (htElse1 : tElse1 = ⟨2, #[]⟩)
    (hnb3_params : nb3.params = #[nParam])
    (hnParam_lt : nParam < body.values.size)
    (hnParam_ne : nParam ≠ 0 ∧ nParam ≠ n3 ∧ nParam ≠ n6 ∧ nParam ≠ n9)
    (hapsBody : (nBodyOf P apsN).isSome = true)
    (hdcBody : (nBodyOf P dcN).isSome = true)
    (hapsRet : ∀ r', ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell c0 [])] #[] r' s w
      (.int ((if arity = 0 then (0 : Nat) else 32) : Nat)) s w)
    (hdcRet : ∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int ((if arity = 0 then (0 : Nat) else 32) : Nat)] #[] r' s w
      (.int ((if arity = 0 then (0 : Nat) else 32) : Nat)) s w)
    (hmid :
      if arity = 0 then
        nb4.params = #[] ∧ nb1.params = #[] ∧
        ∃ sid13 n13 c32a sid14 n14 opLt2L opLt2R opBr2 tThen2 tElse2
          sid15 n15 c32b sid16 n16 fn15 tG1 tyN9,
          nb4.statements.toList =
            [⟨sid13, .define n13 (.const c32a)⟩,
             ⟨sid14, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩] ∧
          nb4.terminator = .branch opBr2 tThen2 tElse2 ∧
          nb1.statements.toList =
            [⟨sid15, .define n15 (.const c32b)⟩,
             ⟨sid16, .define n16 (.forward fn15)⟩] ∧
          nb1.terminator = .goto tG1 ∧
          n13 < body.values.size ∧ n14 < body.values.size ∧
          n15 < body.values.size ∧ n16 < body.values.size ∧
          [0, n3, n6, n9, n13, n14, n15, n16].Nodup ∧
          sconstInt? P c32a = some 32 ∧ opLt2L.value = n9 ∧ opLt2R.value = n13 ∧
          body.values[n9]?.map (·.ty) = some tyN9 ∧ isIntTy P tyN9 256 false = true ∧
          opBr2.value = n14 ∧ tThen2 = ⟨1, #[]⟩ ∧
          sconstInt? P c32b = some 32 ∧ fn15.value = n15 ∧
          tG1.block = 3 ∧ tG1.args.size = 1 ∧ tG1.args[0]!.value = n16
      else
        nb2.params = #[] ∧
        ∃ sid17 n17 fn9 tG2,
          nb2.statements.toList = [⟨sid17, .define n17 (.forward fn9)⟩] ∧
          nb2.terminator = .goto tG2 ∧
          n17 < body.values.size ∧ [0, n3, n6, n9, n17].Nodup ∧
          fn9.value = n9 ∧ tG2.block = 3 ∧ tG2.args.size = 1 ∧ tG2.args[0]!.value = n17) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    ∃ frB3 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB3 :: rest⟩ s w ∧
      frB3.body = body ∧ frB3.block = 3 ∧ frB3.stmt = 0 ∧ frB3.work = [] ∧ frB3.pending = none ∧
      frB3.sessions = #[] ∧ frB3.borrows = #[] ∧ frB3.roots = rootsArr ∧
      frB3.env.size = body.values.size ∧
      frB3.env[0]? = some (some (.int selU)) ∧
      frB3.env[n3]? = some (some (.int 4)) ∧
      frB3.env[n6]? = some (some (.int headSize)) ∧
      frB3.env[n9]? = some (some (.int totalLen)) ∧
      frB3.env[nParam]? = some (some (.int allocLen)) := by
  intro headSize totalLen allocLen
  have hltL : ∀ v ∈ [0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12], v < body.values.size := by
    intro v hv; exact of_decide_eq_true (List.all_eq_true.mp hb0lt v hv)
  have hv2 : n2 < body.values.size := hltL n2 (by simp)
  have hv3 : n3 < body.values.size := hltL n3 (by simp)
  have hv4 : n4 < body.values.size := hltL n4 (by simp)
  have hv5 : n5 < body.values.size := hltL n5 (by simp)
  have hv6 : n6 < body.values.size := hltL n6 (by simp)
  have hv7 : n7 < body.values.size := hltL n7 (by simp)
  have hv8 : n8 < body.values.size := hltL n8 (by simp)
  have hv9 : n9 < body.values.size := hltL n9 (by simp)
  have hv10 : n10 < body.values.size := hltL n10 (by simp)
  have hv11 : n11 < body.values.size := hltL n11 (by simp)
  have hv12 : n12 < body.values.size := hltL n12 (by simp)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hb0nd
  rcases hb0nd with ⟨⟨h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, _⟩,
    _, ⟨h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, _⟩,
    _, _, ⟨h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, _⟩,
    _, _, ⟨h9_10, h9_11, h9_12, _⟩, ⟨h10_11, h10_12, _⟩, _, _⟩
  have hs0 : nb0.statements[0]? = some ⟨sid2, .define n2 (.const c4)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs1 : nb0.statements[1]? = some ⟨sid3, .define n3 (.forward fn2)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs2 : nb0.statements[2]? = some ⟨sid4, .define n4 (.makeView ⟨.root 0, #[], tyV0⟩ .read)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs3 : nb0.statements[3]? = some ⟨sid5, .define n5 (.call csAps apsN argsAps #[])⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs4 : nb0.statements[4]? = some ⟨sid6, .define n6 (.forward fn5)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs5 : nb0.statements[5]? = some ⟨sid7, .define n7 (.call csDc1 dcN argsDc1 #[])⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs6 : nb0.statements[6]? = some ⟨sid8, .define n8 (.binary (.add .wrapping) opAddL opAddR)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs7 : nb0.statements[7]? = some ⟨sid9, .define n9 (.forward fn8)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs8 : nb0.statements[8]? = some ⟨sid10, .define n10 (.const cHead)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs9 : nb0.statements[9]? = some ⟨sid11, .define n11 (.const c28)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs10 : nb0.statements[10]? = some ⟨sid12, .define n12 (.binary (.comp .lt) opLt1L opLt1R)⟩ := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  have hs11 : nb0.statements[11]? = none := by rw [← Array.getElem?_toList, hnb0_st]; rfl
  -- Chunk A1: stmts 0..2 -> opaque fr3
  have hChunkA1 : ∃ fr3 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3 :: rest⟩ s w ∧
      fr3.body = body ∧ fr3.block = 0 ∧ fr3.stmt = 3 ∧ fr3.work = [] ∧ fr3.pending = none ∧
      fr3.sessions = #[] ∧ fr3.borrows = #[] ∧ fr3.roots = rootsArr ∧ fr3.env.size = body.values.size ∧
      fr3.env[0]? = some (some (.int selU)) ∧
      fr3.env[n3]? = some (some (.int 4)) ∧
      fr3.env[n4]? = some (some (.ref (.cell c0 []))) := by
    have hat0 : AtStmt fr0 nb0 ⟨sid2, .define n2 (.const c4)⟩ :=
      ⟨hfr0_b ▸ hnf, by rw [hfr0_b, hfr0_blk]; exact hb0, by rw [hfr0_st]; exact hs0, hfr0_w⟩
    have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat0 (sconstInt?_evalExpr (by decide : 4 < 2 ^ 256) hc4) (by rw [hfr0_sz]; exact hv2)
    let fr1 := (fr0.setVal n2 (.int 4)).succ
    have hfr1_r : fr1.roots = rootsArr := hsetRts fr0 n2 (.int 4) hfr0_b hfr0_r
    have hfr1_sz : fr1.env.size = body.values.size := by simp [fr1, Frame.succ, setVal_env_size, hfr0_sz]
    have hat1 : AtStmt fr1 nb0 ⟨sid3, .define n3 (.forward fn2)⟩ :=
      ⟨hfr0_b ▸ hnf, by simp [fr1, Frame.succ, hfr0_b, hfr0_blk, hb0], by simp [fr1, Frame.succ, hfr0_st, hs1], rfl⟩
    have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat1 (by rw [hfn2]; exact succ_setVal_env_self fr0 (by rw [hfr0_sz]; exact hv2))
      (by rw [hfr1_sz]; exact hv3)
    let fr2 := (fr1.setVal n3 (.int 4)).succ
    have hfr2_r : fr2.roots = rootsArr := hsetRts fr1 n3 (.int 4) hfr0_b hfr1_r
    have hfr2_sz : fr2.env.size = body.values.size := by simp [fr2, Frame.succ, setVal_env_size, hfr1_sz]
    have hat2 : AtStmt fr2 nb0 ⟨sid4, .define n4 (.makeView ⟨.root 0, #[], tyV0⟩ .read)⟩ :=
      ⟨hfr0_b ▸ hnf, by simp [fr2, fr1, Frame.succ, hfr0_b, hfr0_blk, hb0], by simp [fr2, fr1, Frame.succ, hfr0_st, hs2], rfl⟩
    have hst2 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat2 (hfr0_b ▸ hrt0) (by rw [hfr2_r]; exact hrc0) (by rw [hfr2_sz]; exact hv4)
    let fr3 := (fr2.setVal n4 (.ref (.cell c0 []))).succ
    have hfr3_r : fr3.roots = rootsArr := hsetRts fr2 n4 (.ref (.cell c0 [])) hfr0_b hfr2_r
    have hfr3_sz : fr3.env.size = body.values.size := by simp [fr3, Frame.succ, setVal_env_size, hfr2_sz]
    exact ⟨fr3, Steps.step hst0 (.step hst1 hst2),
      hfr0_b, hfr0_blk, by simp [fr3, fr2, fr1, Frame.succ, hfr0_st], rfl, hfr0_p, hfr0_ss, hfr0_br,
      hfr3_r, hfr3_sz,
      (succ_setVal_env_ne fr2 h0_4).trans <| (succ_setVal_env_ne fr1 h0_3).trans <| (succ_setVal_env_ne fr0 h0_2).trans hfr0_0,
      (succ_setVal_env_ne fr2 h3_4).trans (succ_setVal_env_self fr1 (by rw [hfr1_sz]; exact hv3)),
      succ_setVal_env_self fr2 (by rw [hfr2_sz]; exact hv4)⟩
  obtain ⟨fr3, hstepsA1, h3b, h3blk, h3st, h3w, h3p, h3ss, h3br, h3r, h3sz, h3_0, h3_3, h3_4⟩ := hChunkA1
  -- Chunk A2: stmts 3..5 -> opaque fr6
  have hChunkA2 : ∃ fr6 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨fr6 :: rest⟩ s w ∧
      fr6.body = body ∧ fr6.block = 0 ∧ fr6.stmt = 6 ∧ fr6.work = [] ∧ fr6.pending = none ∧
      fr6.sessions = #[] ∧ fr6.borrows = #[] ∧ fr6.roots = rootsArr ∧ fr6.env.size = body.values.size ∧
      fr6.env[0]? = some (some (.int selU)) ∧
      fr6.env[n3]? = some (some (.int 4)) ∧
      fr6.env[n6]? = some (some (.int headSize)) ∧
      fr6.env[n7]? = some (some (.int headSize)) := by
    have hargsAps : (argsAps.mapM (fun o => fr3.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ref (.cell c0 [])] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaAps
      rw [hEq]; simp [Frame.value, ha0, h3_4]
    have hat3 : AtStmt fr3 nb0 ⟨sid5, .define n5 (.call csAps apsN argsAps #[])⟩ :=
      ⟨h3b ▸ hnf, by rw [h3b, h3blk]; exact hb0, by rw [h3st]; exact hs3, h3w⟩
    have hst3 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (val := .int headSize) hat3 hargsAps hapsBody (by rw [h3sz]; exact hv5) h3p (hapsRet _)
    let fr4 := (fr3.setVal n5 (.int headSize)).succ
    have hfr4_r : fr4.roots = rootsArr := hsetRts fr3 n5 (.int headSize) h3b h3r
    have hfr4_sz : fr4.env.size = body.values.size := by simp [fr4, Frame.succ, setVal_env_size, h3sz]
    have hat4 : AtStmt fr4 nb0 ⟨sid6, .define n6 (.forward fn5)⟩ :=
      ⟨h3b ▸ hnf, by simp [fr4, Frame.succ, h3b, h3blk, hb0], by simp [fr4, Frame.succ, h3st, hs4], rfl⟩
    have hst4 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat4 (by rw [hfn5]; exact succ_setVal_env_self fr3 (by rw [h3sz]; exact hv5))
      (by rw [hfr4_sz]; exact hv6)
    let fr5 := (fr4.setVal n6 (.int headSize)).succ
    have hfr5_r : fr5.roots = rootsArr := hsetRts fr4 n6 (.int headSize) h3b hfr4_r
    have hfr5_sz : fr5.env.size = body.values.size := by simp [fr5, Frame.succ, setVal_env_size, hfr4_sz]
    have hargsDc1 : (argsDc1.mapM (fun o => fr5.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.int headSize] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaDc1
      rw [hEq]
      have h6 : fr5.env[n6]? = some (some (.int headSize)) := succ_setVal_env_self fr4 (by rw [hfr4_sz]; exact hv6)
      simp [Frame.value, ha0, h6]
    have hat5 : AtStmt fr5 nb0 ⟨sid7, .define n7 (.call csDc1 dcN argsDc1 #[])⟩ :=
      ⟨h3b ▸ hnf, by simp [fr5, fr4, Frame.succ, h3b, h3blk, hb0], by simp [fr5, fr4, Frame.succ, h3st, hs5], rfl⟩
    have hst5 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (val := .int headSize) hat5 hargsDc1 hdcBody (by rw [hfr5_sz]; exact hv7) h3p (hdcRet _)
    let fr6 := (fr5.setVal n7 (.int headSize)).succ
    have hfr6_r : fr6.roots = rootsArr := hsetRts fr5 n7 (.int headSize) h3b hfr5_r
    have hfr6_sz : fr6.env.size = body.values.size := by simp [fr6, Frame.succ, setVal_env_size, hfr5_sz]
    exact ⟨fr6, hst3.trans (.step hst4 hst5),
      h3b, h3blk, by simp [fr6, fr5, fr4, Frame.succ, h3st], rfl, h3p, h3ss, h3br, hfr6_r, hfr6_sz,
      (succ_setVal_env_ne fr5 h0_7).trans <| (succ_setVal_env_ne fr4 h0_6).trans <| (succ_setVal_env_ne fr3 h0_5).trans h3_0,
      (succ_setVal_env_ne fr5 h3_7).trans <| (succ_setVal_env_ne fr4 h3_6).trans <| (succ_setVal_env_ne fr3 h3_5).trans h3_3,
      (succ_setVal_env_ne fr5 h6_7).trans (succ_setVal_env_self fr4 (by rw [hfr4_sz]; exact hv6)),
      succ_setVal_env_self fr5 (by rw [hfr5_sz]; exact hv7)⟩
  obtain ⟨fr6, hstepsA2, h6b, h6blk, h6st, h6w, h6p, h6ss, h6br, h6r, h6sz, h6_0, h6_3, h6_6, h6_7⟩ := hChunkA2
  have hstepsA := hstepsA1.trans hstepsA2
  -- Chunk B1: stmts 6..8 -> opaque fr9
  have hHeadLt : headSize < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hTotLt : 4 + headSize < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hChunkB1 : ∃ fr9 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w ⟨fr9 :: rest⟩ s w ∧
      fr9.body = body ∧ fr9.block = 0 ∧ fr9.stmt = 9 ∧ fr9.work = [] ∧ fr9.pending = none ∧
      fr9.sessions = #[] ∧ fr9.borrows = #[] ∧ fr9.roots = rootsArr ∧ fr9.env.size = body.values.size ∧
      fr9.env[0]? = some (some (.int selU)) ∧
      fr9.env[n3]? = some (some (.int 4)) ∧
      fr9.env[n6]? = some (some (.int headSize)) ∧
      fr9.env[n9]? = some (some (.int totalLen)) ∧
      fr9.env[n10]? = some (some (.int headSize)) := by
    have hat6 : AtStmt fr6 nb0 ⟨sid8, .define n8 (.binary (.add .wrapping) opAddL opAddR)⟩ :=
      ⟨h6b ▸ hnf, by rw [h6b, h6blk]; exact hb0, by rw [h6st]; exact hs6, h6w⟩
    have hst6 := step_define_add_wrapping (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (a := 4) (b := headSize) (s := s) (w := w) hat6 (by rw [hopAddL]; exact h6_3) (by rw [hopAddR]; exact h6_7)
      (by rw [h6b, hopAddL]; exact hn3Ty) hn3Int hTotLt (by rw [h6sz]; exact hv8)
    let fr7 := (fr6.setVal n8 (.int totalLen)).succ
    have hfr7_r : fr7.roots = rootsArr := hsetRts fr6 n8 (.int totalLen) h6b h6r
    have hfr7_sz : fr7.env.size = body.values.size := by simp [fr7, Frame.succ, setVal_env_size, h6sz]
    have hat7 : AtStmt fr7 nb0 ⟨sid9, .define n9 (.forward fn8)⟩ :=
      ⟨h6b ▸ hnf, by simp [fr7, Frame.succ, h6b, h6blk, hb0], by simp [fr7, Frame.succ, h6st, hs7], rfl⟩
    have hst7 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat7 (by rw [hfn8]; exact succ_setVal_env_self fr6 (by rw [h6sz]; exact hv8))
      (by rw [hfr7_sz]; exact hv9)
    let fr8 := (fr7.setVal n9 (.int totalLen)).succ
    have hfr8_r : fr8.roots = rootsArr := hsetRts fr7 n9 (.int totalLen) h6b hfr7_r
    have hfr8_sz : fr8.env.size = body.values.size := by simp [fr8, Frame.succ, setVal_env_size, hfr7_sz]
    have hat8 : AtStmt fr8 nb0 ⟨sid10, .define n10 (.const cHead)⟩ :=
      ⟨h6b ▸ hnf, by simp [fr8, fr7, Frame.succ, h6b, h6blk, hb0], by simp [fr8, fr7, Frame.succ, h6st, hs8], rfl⟩
    have hst8 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat8 (sconstInt?_evalExpr hHeadLt hcHead) (by rw [hfr8_sz]; exact hv10)
    let fr9 := (fr8.setVal n10 (.int headSize)).succ
    have hfr9_r : fr9.roots = rootsArr := hsetRts fr8 n10 (.int headSize) h6b hfr8_r
    have hfr9_sz : fr9.env.size = body.values.size := by simp [fr9, Frame.succ, setVal_env_size, hfr8_sz]
    exact ⟨fr9, Steps.step hst6 (.step hst7 (.single hst8)),
      h6b, h6blk, by simp [fr9, fr8, fr7, Frame.succ, h6st], rfl, h6p, h6ss, h6br, hfr9_r, hfr9_sz,
      (succ_setVal_env_ne fr8 h0_10).trans <| (succ_setVal_env_ne fr7 h0_9).trans <| (succ_setVal_env_ne fr6 h0_8).trans h6_0,
      (succ_setVal_env_ne fr8 h3_10).trans <| (succ_setVal_env_ne fr7 h3_9).trans <| (succ_setVal_env_ne fr6 h3_8).trans h6_3,
      (succ_setVal_env_ne fr8 h6_10).trans <| (succ_setVal_env_ne fr7 h6_9).trans <| (succ_setVal_env_ne fr6 h6_8).trans h6_6,
      (succ_setVal_env_ne fr8 h9_10).trans (succ_setVal_env_self fr7 (by rw [hfr7_sz]; exact hv9)),
      succ_setVal_env_self fr8 (by rw [hfr8_sz]; exact hv10)⟩
  obtain ⟨fr9, hstepsB1, h9b, h9blk, h9st, h9w, h9p, h9ss, h9br, h9r, h9sz, h9_0, h9_3, h9_6, h9_9, h9_10⟩ := hChunkB1
  -- Chunk B2: stmts 9..10 + branch -> opaque frBr
  have hChunkB : ∃ frBr : Frame,
      Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w ⟨frBr :: rest⟩ s w ∧
      frBr.body = body ∧ frBr.block = (if arity = 0 then 4 else 2) ∧ frBr.stmt = 0 ∧
      frBr.work = [] ∧ frBr.pending = none ∧ frBr.sessions = #[] ∧ frBr.borrows = #[] ∧
      frBr.roots = rootsArr ∧ frBr.env.size = body.values.size ∧
      frBr.env[0]? = some (some (.int selU)) ∧
      frBr.env[n3]? = some (some (.int 4)) ∧
      frBr.env[n6]? = some (some (.int headSize)) ∧
      frBr.env[n9]? = some (some (.int totalLen)) := by
    have hat9 : AtStmt fr9 nb0 ⟨sid11, .define n11 (.const c28)⟩ :=
      ⟨h9b ▸ hnf, by rw [h9b, h9blk]; exact hb0, by rw [h9st]; exact hs9, h9w⟩
    have hst9 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat9 (sconstInt?_evalExpr (by decide : 28 < 2 ^ 256) hc28) (by rw [h9sz]; exact hv11)
    let fr10 := (fr9.setVal n11 (.int 28)).succ
    have hfr10_r : fr10.roots = rootsArr := hsetRts fr9 n11 (.int 28) h9b h9r
    have hfr10_sz : fr10.env.size = body.values.size := by simp [fr10, Frame.succ, setVal_env_size, h9sz]
    have hat10 : AtStmt fr10 nb0 ⟨sid12, .define n12 (.binary (.comp .lt) opLt1L opLt1R)⟩ :=
      ⟨h9b ▸ hnf, by simp [fr10, Frame.succ, h9b, h9blk, hb0], by simp [fr10, Frame.succ, h9st, hs10], rfl⟩
    have hst10 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat10
      (by rw [hopLt1L]; exact (succ_setVal_env_ne fr9 h10_11).trans h9_10)
      (by rw [hopLt1R]; exact succ_setVal_env_self fr9 (by rw [h9sz]; exact hv11))
      (by rw [show fr10.body = body from h9b, hopLt1L]; exact hn10Ty) hn10Int (by rw [hfr10_sz]; exact hv12)
    let condVal : Bool := decide ((headSize : Int) < (28 : Int))
    have hcondEq : condVal = (arity == 0) := by rcases harity with rfl | rfl <;> decide
    let fr11 := (fr10.setVal n12 (.bool condVal)).succ
    have hfr11_r : fr11.roots = rootsArr := hsetRts fr10 n12 (.bool condVal) h9b hfr10_r
    have hfr11_sz : fr11.env.size = body.values.size := by simp [fr11, Frame.succ, setVal_env_size, hfr10_sz]
    have hbr_op : fr11.env[opBr1.value]? = some (some (.bool condVal)) := by
      rw [hopBr1]; exact succ_setVal_env_self fr10 (by rw [hfr10_sz]; exact hv12)
    have hcondBlk : (if condVal then tThen1 else tElse1).block = (if arity = 0 then 4 else 2) := by
      rw [hcondEq, htThen1, htElse1]; rcases harity with rfl | rfl <;> rfl
    have hdestBlk : body.blocks[(if condVal then tThen1 else tElse1).block]? =
        some (if arity = 0 then nb4 else nb2) := by
      rw [hcondBlk]; rcases harity with rfl | rfl <;> simp [hb4, hb2]
    have hdestP : (if arity = 0 then nb4 else nb2).params = #[] := by
      rcases harity with rfl | rfl
      · simpa using hmid.1
      · simpa using hmid.1
    have hargsEmpty : (if condVal then tThen1 else tElse1).args = #[] := by
      rw [htThen1, htElse1]; cases condVal <;> rfl
    have hstBr := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (fr := fr11) (blk := nb0) (blkT := if arity = 0 then nb4 else nb2)
      (h9b ▸ hnf) (by simp [fr11, fr10, Frame.succ, h9b, h9blk, hb0])
      (by simp [fr11, fr10, Frame.succ, h9st, hs11]) rfl hnb0_tm hbr_op
      hargsEmpty (by rw [show fr11.body = body from h9b]; exact hdestBlk) hdestP
    have he0 : fr11.env[0]? = some (some (.int selU)) :=
      (succ_setVal_env_ne fr10 h0_12).trans <| (succ_setVal_env_ne fr9 h0_11).trans h9_0
    have he3 : fr11.env[n3]? = some (some (.int 4)) :=
      (succ_setVal_env_ne fr10 h3_12).trans <| (succ_setVal_env_ne fr9 h3_11).trans h9_3
    have he6 : fr11.env[n6]? = some (some (.int headSize)) :=
      (succ_setVal_env_ne fr10 h6_12).trans <| (succ_setVal_env_ne fr9 h6_11).trans h9_6
    have he9 : fr11.env[n9]? = some (some (.int totalLen)) :=
      (succ_setVal_env_ne fr10 h9_12).trans <| (succ_setVal_env_ne fr9 h9_11).trans h9_9
    exact ⟨fr11.goto (if condVal then tThen1 else tElse1).block,
      hstepsB1.trans (Steps.step hst9 (.step hst10 (.single hstBr))),
      h9b, hcondBlk, rfl, rfl, h9p, h9ss, h9br, hfr11_r, hfr11_sz, he0, he3, he6, he9⟩
  obtain ⟨frBr, hstepsB, hBrb, hBrblk, hBrst, hBrw, hBrp, hBrss, hBrbr, hBrr, hBrsz, hBr_0, hBr_3, hBr_6, hBr_9⟩ := hChunkB
  -- Now finish live branch -> block 3
  rcases harity with rfl | rfl
  · -- arity = 0: nb4 (lt 4 32 = true -> blk 1) -> nb1 (const 32, forward, goto blk 3 [32])
    simp only [↓reduceIte] at hmid hBrblk
    obtain ⟨_, hnb1_p, sid13, n13, c32a, sid14, n14, opLt2L, opLt2R, opBr2, tThen2, tElse2,
      sid15, n15, c32b, sid16, n16, fn15, tG1, tyN9,
      hnb4_st, hnb4_tm, hnb1_st, hnb1_tm, hv13, hv14, hv15, hv16, hndM,
      hc32a, hopLt2L, hopLt2R, hn9Ty, hn9Int, hopBr2, htThen2, hc32b, hfn15, htG1_blk, htG1_sz, htG1_arg⟩ := hmid
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndM
    rcases hndM with ⟨⟨_, _, _, hm0_13, hm0_14, hm0_15, hm0_16, _⟩,
      ⟨_, _, hm3_13, hm3_14, hm3_15, hm3_16, _⟩,
      ⟨_, hm6_13, hm6_14, hm6_15, hm6_16, _⟩,
      ⟨hm9_13, hm9_14, hm9_15, hm9_16, _⟩,
      ⟨hm13_14, _, _, _⟩, _, ⟨hm15_16, _⟩, _⟩
    have hs4_0 : nb4.statements[0]? = some ⟨sid13, .define n13 (.const c32a)⟩ := by rw [← Array.getElem?_toList, hnb4_st]; rfl
    have hs4_1 : nb4.statements[1]? = some ⟨sid14, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩ := by rw [← Array.getElem?_toList, hnb4_st]; rfl
    have hs4_2 : nb4.statements[2]? = none := by rw [← Array.getElem?_toList, hnb4_st]; rfl
    have hat4_0 : AtStmt frBr nb4 ⟨sid13, .define n13 (.const c32a)⟩ :=
      ⟨hBrb ▸ hnf, by rw [hBrb, hBrblk]; exact hb4, by rw [hBrst]; exact hs4_0, hBrw⟩
    have hC4 : ∃ frC : Frame,
        Steps P (specHost regionLen creations) I ⟨frBr :: rest⟩ s w ⟨frC :: rest⟩ s w ∧
        frC.body = body ∧ frC.block = 1 ∧ frC.stmt = 0 ∧ frC.work = [] ∧ frC.pending = none ∧
        frC.sessions = #[] ∧ frC.borrows = #[] ∧ frC.roots = rootsArr ∧ frC.env.size = body.values.size ∧
        frC.env[0]? = some (some (.int selU)) ∧
        frC.env[n3]? = some (some (.int 4)) ∧
        frC.env[n6]? = some (some (.int 0)) ∧
        frC.env[n9]? = some (some (.int 4)) := by
      have hst4_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
        (s := s) (w := w) hat4_0 (sconstInt?_evalExpr (by decide : 32 < 2 ^ 256) hc32a) (by rw [hBrsz]; exact hv13)
      let frA := (frBr.setVal n13 (.int 32)).succ
      have hfrA_r : frA.roots = rootsArr := hsetRts frBr n13 (.int 32) hBrb hBrr
      have hfrA_sz : frA.env.size = body.values.size := by simp [frA, Frame.succ, setVal_env_size, hBrsz]
      have hat4_1 : AtStmt frA nb4 ⟨sid14, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩ :=
        ⟨hBrb ▸ hnf, by simp [frA, Frame.succ, hBrb, hBrblk, hb4], by simp [frA, Frame.succ, hBrst, hs4_1], rfl⟩
      have hst4_1 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
        (s := s) (w := w) hat4_1
        (by rw [hopLt2L]; exact (succ_setVal_env_ne frBr hm9_13).trans hBr_9)
        (by rw [hopLt2R]; exact succ_setVal_env_self frBr (by rw [hBrsz]; exact hv13))
        (by rw [show frA.body = body from hBrb, hopLt2L]; exact hn9Ty) hn9Int (by rw [hfrA_sz]; exact hv14)
      have hlt4_32 : decide (((totalLen : Nat) : Int) < (32 : Int)) = true := by decide
      let frB := (frA.setVal n14 (.bool true)).succ
      rw [hlt4_32] at hst4_1
      have hfrB_r : frB.roots = rootsArr := hsetRts frA n14 (.bool true) hBrb hfrA_r
      have hfrB_sz : frB.env.size = body.values.size := by simp [frB, Frame.succ, setVal_env_size, hfrA_sz]
      have hstBr2 := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
        (s := s) (w := w) (fr := frB) (blk := nb4) (blkT := nb1)
        (hBrb ▸ hnf) (by simp [frB, frA, Frame.succ, hBrb, hBrblk, hb4])
        (by simp [frB, frA, Frame.succ, hBrst, hs4_2]) rfl hnb4_tm
        (by rw [hopBr2]; exact succ_setVal_env_self frA (by rw [hfrA_sz]; exact hv14))
        (by simp [htThen2]) (by rw [show frB.body = body from hBrb]; simp [htThen2, hb1]) hnb1_p
      exact ⟨frB.goto tThen2.block, .step hst4_0 (.step hst4_1 (.single hstBr2)),
        hBrb, by simp [Frame.goto, htThen2], rfl, rfl, hBrp, hBrss, hBrbr, hfrB_r, hfrB_sz,
        (succ_setVal_env_ne frA hm0_14).trans <| (succ_setVal_env_ne frBr hm0_13).trans hBr_0,
        (succ_setVal_env_ne frA hm3_14).trans <| (succ_setVal_env_ne frBr hm3_13).trans hBr_3,
        (succ_setVal_env_ne frA hm6_14).trans <| (succ_setVal_env_ne frBr hm6_13).trans hBr_6,
        (succ_setVal_env_ne frA hm9_14).trans <| (succ_setVal_env_ne frBr hm9_13).trans hBr_9⟩
    obtain ⟨frC, hstepsC4, hCb, hCblk, hCst, hCw, hCp, hCss, hCbr, hCr, hCsz, hC0, hC3, hC6, hC9⟩ := hC4
    have hs1_0 : nb1.statements[0]? = some ⟨sid15, .define n15 (.const c32b)⟩ := by rw [← Array.getElem?_toList, hnb1_st]; rfl
    have hs1_1 : nb1.statements[1]? = some ⟨sid16, .define n16 (.forward fn15)⟩ := by rw [← Array.getElem?_toList, hnb1_st]; rfl
    have hs1_2 : nb1.statements[2]? = none := by rw [← Array.getElem?_toList, hnb1_st]; rfl
    have hat1_0 : AtStmt frC nb1 ⟨sid15, .define n15 (.const c32b)⟩ :=
      ⟨hCb ▸ hnf, by rw [hCb, hCblk]; exact hb1, by rw [hCst]; exact hs1_0, hCw⟩
    have hst1_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat1_0 (sconstInt?_evalExpr (by decide : 32 < 2 ^ 256) hc32b) (by rw [hCsz]; exact hv15)
    let frD := (frC.setVal n15 (.int 32)).succ
    have hfrD_r : frD.roots = rootsArr := hsetRts frC n15 (.int 32) hCb hCr
    have hfrD_sz : frD.env.size = body.values.size := by simp [frD, Frame.succ, setVal_env_size, hCsz]
    have hat1_1 : AtStmt frD nb1 ⟨sid16, .define n16 (.forward fn15)⟩ :=
      ⟨hCb ▸ hnf, by simp [frD, Frame.succ, hCb, hCblk, hb1], by simp [frD, Frame.succ, hCst, hs1_1], rfl⟩
    have hst1_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat1_1 (by rw [hfn15]; exact succ_setVal_env_self frC (by rw [hCsz]; exact hv15))
      (by rw [hfrD_sz]; exact hv16)
    let frE := (frD.setVal n16 (.int 32)).succ
    have hfrE_r : frE.roots = rootsArr := hsetRts frD n16 (.int 32) hCb hfrD_r
    have hfrE_sz : frE.env.size = body.values.size := by simp [frE, Frame.succ, setVal_env_size, hfrD_sz]
    have htG1_args : tG1.args = #[tG1.args[0]!] := by
      apply Array.ext (by simp [htG1_sz])
      intro i hi _; have : i = 0 := by omega
      subst this; simp [getElem!_pos tG1.args 0 (by omega)]
    have htmG1 : nb1.terminator = .goto ⟨tG1.block, #[tG1.args[0]!]⟩ := by
      rw [hnb1_tm]; cases tG1; exact congrArg Terminator.goto (congrArg (Fe.IR.Successor.mk _) htG1_args)
    have hstG1 := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (fr := frE) (blk := nb1) (blkT := nb3) (val := .int 32) (pId := nParam)
      (hCb ▸ hnf) (by simp [frE, frD, Frame.succ, hCb, hCblk, hb1])
      (by simp [frE, frD, Frame.succ, hCst, hs1_2]) rfl htmG1
      (by rw [show frE.body = body from hCb, htG1_blk]; exact hb3) hnb3_params
      (by rw [htG1_arg]; exact succ_setVal_env_self frD (by rw [hfrD_sz]; exact hv16))
      (by rw [hfrE_sz]; exact hnParam_lt)
    let frF := (frE.setVal nParam (.int 32)).goto tG1.block
    have hfrF_r : frF.roots = rootsArr := hsetRts frE nParam (.int 32) hCb hfrE_r
    have hfrF_sz : frF.env.size = body.values.size := by simp [frF, Frame.goto, setVal_env_size, hfrE_sz]
    have hE0 : frE.env[0]? = some (some (.int selU)) :=
      (succ_setVal_env_ne frD hm0_16).trans <| (succ_setVal_env_ne frC hm0_15).trans hC0
    have hE3 : frE.env[n3]? = some (some (.int 4)) :=
      (succ_setVal_env_ne frD hm3_16).trans <| (succ_setVal_env_ne frC hm3_15).trans hC3
    have hE6 : frE.env[n6]? = some (some (.int 0)) :=
      (succ_setVal_env_ne frD hm6_16).trans <| (succ_setVal_env_ne frC hm6_15).trans hC6
    have hE9 : frE.env[n9]? = some (some (.int 4)) :=
      (succ_setVal_env_ne frD hm9_16).trans <| (succ_setVal_env_ne frC hm9_15).trans hC9
    refine ⟨frF, hstepsA.trans (hstepsB.trans (hstepsC4.trans (.step hst1_0 (.step hst1_1 (.single hstG1))))),
      hCb, by simp [frF, Frame.setVal, Frame.goto, htG1_blk], rfl, rfl, hCp, hCss, hCbr, hfrF_r, hfrF_sz,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (setVal_env_ne (fr := frE) hnParam_ne.1.symm).trans hE0
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.1.symm).trans hE3
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.2.1.symm).trans hE6
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.2.2.symm).trans hE9
    · exact Fe.Link2.setVal_env_self (by rw [hfrE_sz]; exact hnParam_lt)
  · -- arity = 1: nb2 (forward n9, goto blk 3 [36])
    simp only [show (1 = 0) ↔ False from by decide, ↓reduceIte] at hmid hBrblk
    obtain ⟨_, sid17, n17, fn9, tG2, hnb2_st, hnb2_tm, hv17, hndM, hfn9, htG2_blk, htG2_sz, htG2_arg⟩ := hmid
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndM
    rcases hndM with ⟨⟨_, _, _, hm0_17, _⟩, ⟨_, _, hm3_17, _⟩, ⟨_, hm6_17, _⟩, ⟨hm9_17, _⟩, _⟩
    have hs2_0 : nb2.statements[0]? = some ⟨sid17, .define n17 (.forward fn9)⟩ := by rw [← Array.getElem?_toList, hnb2_st]; rfl
    have hs2_1 : nb2.statements[1]? = none := by rw [← Array.getElem?_toList, hnb2_st]; rfl
    have hat2_0 : AtStmt frBr nb2 ⟨sid17, .define n17 (.forward fn9)⟩ :=
      ⟨hBrb ▸ hnf, by rw [hBrb, hBrblk]; exact hb2, by rw [hBrst]; exact hs2_0, hBrw⟩
    have hst2_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat2_0 (by rw [hfn9]; exact hBr_9) (by rw [hBrsz]; exact hv17)
    let frE := (frBr.setVal n17 (.int 36)).succ
    have hfrE_r : frE.roots = rootsArr := hsetRts frBr n17 (.int 36) hBrb hBrr
    have hfrE_sz : frE.env.size = body.values.size := by simp [frE, Frame.succ, setVal_env_size, hBrsz]
    have htG2_args : tG2.args = #[tG2.args[0]!] := by
      apply Array.ext (by simp [htG2_sz])
      intro i hi _; have : i = 0 := by omega
      subst this; simp [getElem!_pos tG2.args 0 (by omega)]
    have htmG2 : nb2.terminator = .goto ⟨tG2.block, #[tG2.args[0]!]⟩ := by
      rw [hnb2_tm]; cases tG2; exact congrArg Terminator.goto (congrArg (Fe.IR.Successor.mk _) htG2_args)
    have hstG2 := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (fr := frE) (blk := nb2) (blkT := nb3) (val := .int 36) (pId := nParam)
      (hBrb ▸ hnf) (by simp [frE, Frame.succ, hBrb, hBrblk, hb2])
      (by simp [frE, Frame.succ, hBrst, hs2_1]) rfl htmG2
      (by rw [show frE.body = body from hBrb, htG2_blk]; exact hb3) hnb3_params
      (by rw [htG2_arg]; exact succ_setVal_env_self frBr (by rw [hBrsz]; exact hv17))
      (by rw [hfrE_sz]; exact hnParam_lt)
    let frF := (frE.setVal nParam (.int 36)).goto tG2.block
    have hfrF_r : frF.roots = rootsArr := hsetRts frE nParam (.int 36) hBrb hfrE_r
    have hfrF_sz : frF.env.size = body.values.size := by simp [frF, Frame.goto, setVal_env_size, hfrE_sz]
    refine ⟨frF, hstepsA.trans (hstepsB.trans (.step hst2_0 (.single hstG2))),
      hBrb, by simp [frF, Frame.setVal, Frame.goto, htG2_blk], rfl, rfl, hBrp, hBrss, hBrbr, hfrF_r, hfrF_sz,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (setVal_env_ne (fr := frE) hnParam_ne.1.symm).trans ((succ_setVal_env_ne frBr hm0_17).trans hBr_0)
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.1.symm).trans ((succ_setVal_env_ne frBr hm3_17).trans hBr_3)
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.2.1.symm).trans ((succ_setVal_env_ne frBr hm6_17).trans hBr_6)
    · exact (setVal_env_ne (fr := frE) hnParam_ne.2.2.2.symm).trans ((succ_setVal_env_ne frBr hm9_17).trans hBr_9)
    · exact Fe.Link2.setVal_env_self (by rw [hfrE_sz]; exact hnParam_lt)

/-- N-side `encode_calldata`: block 3 statements 0..11 (`new_uninit`, `store root 1`, `drop`, `ptr`, `offset_bytes 4`, `set_len`, `end`). -/
private theorem encodeCalldataN_b3_part1 {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {nb3 : Block} {r1 : RootInfo}
    {sid18 sid19 sid20 sidS1 sidD19 sid21 sid22 sid23 sid24 sid25 sid26 sidE25 : Nat}
    {n3 n6 n9 nParam n18 n19 n20 n21 n22 n23 n24 n25 n26 : ValueId}
    {fnP fn19 op20 fn23 : Fe.IR.Operand}
    {csNu csPtr1 csOff csSl : String} {nuN ptrN offN setLenN : FuncId}
    {argsNu argsPtr1 argsOff argsSl : Array Fe.IR.Operand}
    {tyS1 tyV1a tyB1 : TypeId} {provB1 : Option AddressSpace}
    {selU headSize totalLen allocLen c1 addr : Nat}
    {s : InterpState} {w w1 : World} {rest : List Frame}
    {frB3 : Frame} {rootsArr : Array (Option Ref)}
    (hnf : NoFlags body) (hb3 : body.blocks[3]? = some nb3) (hrt1 : body.roots[1]? = some r1)
    (hB3b : frB3.body = body) (hB3blk : frB3.block = 3) (hB3st : frB3.stmt = 0)
    (hB3w : frB3.work = []) (hB3p : frB3.pending = none)
    (hB3ss : frB3.sessions = #[]) (hB3br : frB3.borrows = #[])
    (hB3r : frB3.roots = rootsArr) (hB3sz : frB3.env.size = body.values.size)
    (hB3_0 : frB3.env[0]? = some (some (.int selU)))
    (hB3_3 : frB3.env[n3]? = some (some (.int 4)))
    (hB3_6 : frB3.env[n6]? = some (some (.int headSize)))
    (hB3_9 : frB3.env[n9]? = some (some (.int totalLen)))
    (hB3_P : frB3.env[nParam]? = some (some (.int allocLen)))
    (hrc1 : rootsArr[1]? = some (some (.cell c1 [])))
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hs0 : nb3.statements[0]? = some ⟨sid18, .define n18 (.forward fnP)⟩)
    (hs1 : nb3.statements[1]? = some ⟨sid19, .define n19 (.call csNu nuN argsNu #[])⟩)
    (hs2 : nb3.statements[2]? = some ⟨sid20, .define n20 (.forward fn19)⟩)
    (hs3 : nb3.statements[3]? = some ⟨sidS1, .store ⟨.root 1, #[], tyS1⟩ op20⟩)
    (hs4 : nb3.statements[4]? = some ⟨sidD19, .drop (.value n19)⟩)
    (hs5 : nb3.statements[5]? = some ⟨sid21, .define n21 (.makeView ⟨.root 1, #[], tyV1a⟩ .read)⟩)
    (hs6 : nb3.statements[6]? = some ⟨sid22, .define n22 (.call csPtr1 ptrN argsPtr1 #[])⟩)
    (hs7 : nb3.statements[7]? = some ⟨sid23, .define n23 (.call csOff offN argsOff #[])⟩)
    (hs8 : nb3.statements[8]? = some ⟨sid24, .define n24 (.forward fn23)⟩)
    (hs9 : nb3.statements[9]? = some ⟨sid25, .define n25 (.borrow ⟨.root 1, #[], tyB1⟩ .mut provB1)⟩)
    (hs10 : nb3.statements[10]? = some ⟨sid26, .define n26 (.call csSl setLenN argsSl #[])⟩)
    (hs11 : nb3.statements[11]? = some ⟨sidE25, .end n25⟩)
    (hnd : [0, n3, n6, n9, nParam, n18, n19, n20, n21, n22, n23, n24, n25, n26].Nodup)
    (hlt : [n18, n19, n20, n21, n22, n23, n24, n25, n26].all (· < body.values.size) = true)
    (hfnP : fnP.value = nParam) (hcaNu : callArgsIs argsNu #[] [n18] = true)
    (hfn19 : fn19.value = n19) (hop20 : op20.value = n20) (hdrop19 : dropNoopOk body sidD19 = true)
    (hcaPtr1 : callArgsIs argsPtr1 #[] [n21] = true) (hcaOff : callArgsIs argsOff #[] [n22, n3] = true)
    (hfn23 : fn23.value = n23) (hcaSl : callArgsIs argsSl #[] [n25, n9] = true)
    (hoffOk : ptrOffsetBytesBuiltinOk P offN = true)
    (haddr4 : addr + 4 < 2 ^ 256)
    (hc1 : s.cells[c1]? = some none)
    (hnuBody : (nBodyOf P nuN).isSome = true)
    (hptrBody : (nBodyOf P ptrN).isSome = true)
    (hslBody : (nBodyOf P setLenN).isSome = true)
    (hnuRet : ReturnsTo P (specHost regionLen creations) I nuN #[.int allocLen] #[]
      ({ (frB3.setVal n18 (.int allocLen)).succ with work := [], pending := some ⟨.define n19, #[]⟩ } :: rest) s w
      (.agg #[.ptr addr, .int allocLen, .int allocLen]) s w1)
    (hptrRet : ∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r'
      { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 (.ptr addr)
      { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1)
    (hslRet : ∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r'
      { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 unitValue
      { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1) :
    let sM : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
    ∃ frM : Frame,
      Steps P (specHost regionLen creations) I ⟨frB3 :: rest⟩ s w ⟨frM :: rest⟩ sM w1 ∧
      frM.body = body ∧ frM.block = 3 ∧ frM.stmt = 12 ∧ frM.work = [] ∧ frM.pending = none ∧
      frM.sessions = #[] ∧ frM.borrows = #[] ∧ frM.roots = rootsArr ∧ frM.env.size = body.values.size ∧
      frM.env[0]? = some (some (.int selU)) ∧
      frM.env[n6]? = some (some (.int headSize)) ∧
      frM.env[n24]? = some (some (.ptr (addr + 4))) := by
  intro sM
  let hc1Lt : c1 < s.cells.size := (Array.getElem?_eq_some_iff.mp hc1).1
  let sA : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) hc1Lt }
  have hltL : ∀ v ∈ [n18, n19, n20, n21, n22, n23, n24, n25, n26], v < body.values.size := by
    intro v hv; exact of_decide_eq_true (List.all_eq_true.mp hlt v hv)
  have hv18 : n18 < body.values.size := hltL n18 (by simp)
  have hv19 : n19 < body.values.size := hltL n19 (by simp)
  have hv20 : n20 < body.values.size := hltL n20 (by simp)
  have hv21 : n21 < body.values.size := hltL n21 (by simp)
  have hv22 : n22 < body.values.size := hltL n22 (by simp)
  have hv23 : n23 < body.values.size := hltL n23 (by simp)
  have hv24 : n24 < body.values.size := hltL n24 (by simp)
  have hv25 : n25 < body.values.size := hltL n25 (by simp)
  have hv26 : n26 < body.values.size := hltL n26 (by simp)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨_, _, _, _, h0_18, h0_19, h0_20, h0_21, h0_22, h0_23, h0_24, h0_25, h0_26, _⟩,
    ⟨_, _, _, h3_18, h3_19, h3_20, h3_21, h3_22, h3_23, h3_24, h3_25, h3_26, _⟩,
    ⟨_, _, h6_18, h6_19, h6_20, h6_21, h6_22, h6_23, h6_24, h6_25, h6_26, _⟩,
    ⟨_, h9_18, h9_19, h9_20, h9_21, h9_22, h9_23, h9_24, h9_25, h9_26, _⟩,
    _, _, ⟨h19_20, _⟩, _, _, _, _, ⟨h24_25, h24_26, _⟩, ⟨h25_26, _⟩, _⟩
  -- Chunk 1a: stmts 0..2 -> opaque fr3
  have hC1a : ∃ fr3 : Frame,
      Steps P (specHost regionLen creations) I ⟨frB3 :: rest⟩ s w ⟨fr3 :: rest⟩ s w1 ∧
      fr3.body = body ∧ fr3.block = 3 ∧ fr3.stmt = 3 ∧ fr3.work = [] ∧ fr3.pending = none ∧
      fr3.sessions = #[] ∧ fr3.borrows = #[] ∧ fr3.roots = rootsArr ∧ fr3.env.size = body.values.size ∧
      fr3.env[0]? = some (some (.int selU)) ∧
      fr3.env[n3]? = some (some (.int 4)) ∧
      fr3.env[n6]? = some (some (.int headSize)) ∧
      fr3.env[n9]? = some (some (.int totalLen)) ∧
      fr3.env[n19]? = some (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) ∧
      fr3.env[n20]? = some (some (.agg #[.ptr addr, .int allocLen, .int allocLen])) := by
    have hat0 : AtStmt frB3 nb3 ⟨sid18, .define n18 (.forward fnP)⟩ :=
      ⟨hB3b ▸ hnf, by rw [hB3b, hB3blk]; exact hb3, by rw [hB3st]; exact hs0, hB3w⟩
    have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) hat0 (by rw [hfnP]; exact hB3_P) (by rw [hB3sz]; exact hv18)
    let fr1 := (frB3.setVal n18 (.int allocLen)).succ
    have hfr1_r : fr1.roots = rootsArr := hsetRts frB3 n18 (.int allocLen) hB3b hB3r
    have hfr1_sz : fr1.env.size = body.values.size := by simp [fr1, Frame.succ, setVal_env_size, hB3sz]
    have hargsNu : (argsNu.mapM (fun o => fr1.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.int allocLen] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaNu
      rw [hEq]; have h18 : fr1.env[n18]? = some (some (.int allocLen)) := succ_setVal_env_self frB3 (by rw [hB3sz]; exact hv18)
      simp [Frame.value, ha0, h18]
    have hat1 : AtStmt fr1 nb3 ⟨sid19, .define n19 (.call csNu nuN argsNu #[])⟩ :=
      ⟨hB3b ▸ hnf, by simp [fr1, Frame.succ, hB3b, hB3blk, hb3], by simp [fr1, Frame.succ, hB3st, hs1], rfl⟩
    have hst1 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w) (val := .agg #[.ptr addr, .int allocLen, .int allocLen])
      hat1 hargsNu hnuBody (by rw [hfr1_sz]; exact hv19) hB3p hnuRet
    let fr2 := (fr1.setVal n19 (.agg #[.ptr addr, .int allocLen, .int allocLen])).succ
    have hfr2_r : fr2.roots = rootsArr := hsetRts fr1 n19 (.agg #[.ptr addr, .int allocLen, .int allocLen]) hB3b hfr1_r
    have hfr2_sz : fr2.env.size = body.values.size := by simp [fr2, Frame.succ, setVal_env_size, hfr1_sz]
    have hat2 : AtStmt fr2 nb3 ⟨sid20, .define n20 (.forward fn19)⟩ :=
      ⟨hB3b ▸ hnf, by simp [fr2, fr1, Frame.succ, hB3b, hB3blk, hb3], by simp [fr2, fr1, Frame.succ, hB3st, hs2], rfl⟩
    have hst2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w1) hat2 (by rw [hfn19]; exact succ_setVal_env_self fr1 (by rw [hfr1_sz]; exact hv19))
      (by rw [hfr2_sz]; exact hv20)
    let fr3 := (fr2.setVal n20 (.agg #[.ptr addr, .int allocLen, .int allocLen])).succ
    have hfr3_r : fr3.roots = rootsArr := hsetRts fr2 n20 (.agg #[.ptr addr, .int allocLen, .int allocLen]) hB3b hfr2_r
    have hfr3_sz : fr3.env.size = body.values.size := by simp [fr3, Frame.succ, setVal_env_size, hfr2_sz]
    exact ⟨fr3, Steps.step hst0 (hst1.trans (.single hst2)),
      hB3b, hB3blk, by simp [fr3, fr2, fr1, Frame.succ, hB3st], rfl, hB3p, hB3ss, hB3br,
      hfr3_r, hfr3_sz,
      (succ_setVal_env_ne fr2 h0_20).trans <| (succ_setVal_env_ne fr1 h0_19).trans <| (succ_setVal_env_ne frB3 h0_18).trans hB3_0,
      (succ_setVal_env_ne fr2 h3_20).trans <| (succ_setVal_env_ne fr1 h3_19).trans <| (succ_setVal_env_ne frB3 h3_18).trans hB3_3,
      (succ_setVal_env_ne fr2 h6_20).trans <| (succ_setVal_env_ne fr1 h6_19).trans <| (succ_setVal_env_ne frB3 h6_18).trans hB3_6,
      (succ_setVal_env_ne fr2 h9_20).trans <| (succ_setVal_env_ne fr1 h9_19).trans <| (succ_setVal_env_ne frB3 h9_18).trans hB3_9,
      (succ_setVal_env_ne fr2 h19_20).trans (succ_setVal_env_self fr1 (by rw [hfr1_sz]; exact hv19)),
      succ_setVal_env_self fr2 (by rw [hfr2_sz]; exact hv20)⟩
  obtain ⟨fr3, hsteps1a, h3b, h3blk, h3st, h3w, h3p, h3ss, h3br, h3r, h3sz, h3_0, h3_3, h3_6, h3_9, h3_19, h3_20⟩ := hC1a
  -- Chunk 1b: stmts 3..5 -> opaque fr6
  have hC1b : ∃ fr6 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w1 ⟨fr6 :: rest⟩ sA w1 ∧
      fr6.body = body ∧ fr6.block = 3 ∧ fr6.stmt = 6 ∧ fr6.work = [] ∧ fr6.pending = none ∧
      fr6.sessions = #[] ∧ fr6.borrows = #[] ∧ fr6.roots = rootsArr ∧ fr6.env.size = body.values.size ∧
      fr6.env[0]? = some (some (.int selU)) ∧
      fr6.env[n3]? = some (some (.int 4)) ∧
      fr6.env[n6]? = some (some (.int headSize)) ∧
      fr6.env[n9]? = some (some (.int totalLen)) ∧
      fr6.env[n21]? = some (some (.ref (.cell c1 []))) := by
    have hat3 : AtStmt fr3 nb3 ⟨sidS1, .store ⟨.root 1, #[], tyS1⟩ op20⟩ :=
      ⟨h3b ▸ hnf, by rw [h3b, h3blk]; exact hb3, by rw [h3st]; exact hs3, h3w⟩
    have hst3 := steps_store_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := s) (w := w1) hat3 (h3b ▸ hrt1) (by rw [h3r]; exact hrc1) (by rw [hop20]; exact h3_20) hc1
    let fr4 := fr3.succ
    have hvi19 : ∃ vi19, body.values[n19]? = some vi19 := ⟨body.values[n19], Array.getElem?_eq_getElem hv19⟩
    obtain ⟨vi19, hvi19⟩ := hvi19
    have hat4 : AtStmt fr4 nb3 ⟨sidD19, .drop (.value n19)⟩ :=
      ⟨h3b ▸ hnf, by simp [fr4, Frame.succ, h3b, h3blk, hb3], by simp [fr4, Frame.succ, h3st, hs4], rfl⟩
    have hst4 := steps_drop_value_noop (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sA) (w := w1) (val := .agg #[.ptr addr, .int allocLen, .int allocLen]) hat4 (h3b ▸ hdrop19) (h3b ▸ hvi19) h3_19
    let fr5 := fr4.succ
    have hat5 : AtStmt fr5 nb3 ⟨sid21, .define n21 (.makeView ⟨.root 1, #[], tyV1a⟩ .read)⟩ :=
      ⟨h3b ▸ hnf, by simp [fr5, fr4, Frame.succ, h3b, h3blk, hb3], by simp [fr5, fr4, Frame.succ, h3st, hs5], rfl⟩
    have hst5 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sA) (w := w1) hat5 (h3b ▸ hrt1) (by rw [show fr5.roots = fr3.roots from rfl, h3r]; exact hrc1)
      (by rw [show fr5.env.size = fr3.env.size from rfl, h3sz]; exact hv21)
    let fr6 := (fr5.setVal n21 (.ref (.cell c1 []))).succ
    have hfr6_r : fr6.roots = rootsArr := hsetRts fr5 n21 (.ref (.cell c1 [])) h3b h3r
    have hfr6_sz : fr6.env.size = body.values.size := by simp [fr6, Frame.succ, setVal_env_size, fr5, fr4, h3sz]
    exact ⟨fr6, hst3.trans (hst4.trans hst5),
      h3b, h3blk, by simp [fr6, fr5, fr4, Frame.succ, h3st], rfl, h3p, h3ss, h3br, hfr6_r, hfr6_sz,
      (succ_setVal_env_ne fr5 h0_21).trans h3_0,
      (succ_setVal_env_ne fr5 h3_21).trans h3_3,
      (succ_setVal_env_ne fr5 h6_21).trans h3_6,
      (succ_setVal_env_ne fr5 h9_21).trans h3_9,
      succ_setVal_env_self fr5 (by rw [show fr5.env.size = fr3.env.size from rfl, h3sz]; exact hv21)⟩
  obtain ⟨fr6, hsteps1b, h6b, h6blk, h6st, h6w, h6p, h6ss, h6br, h6r, h6sz, h6_0, h6_3, h6_6, h6_9, h6_21⟩ := hC1b
  have hsteps1 := hsteps1a.trans hsteps1b
  -- Chunk 2a: stmts 6..8 -> opaque fr9
  have hC2a : ∃ fr9 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ sA w1 ⟨fr9 :: rest⟩ sA w1 ∧
      fr9.body = body ∧ fr9.block = 3 ∧ fr9.stmt = 9 ∧ fr9.work = [] ∧ fr9.pending = none ∧
      fr9.sessions = #[] ∧ fr9.borrows = #[] ∧ fr9.roots = rootsArr ∧ fr9.env.size = body.values.size ∧
      fr9.env[0]? = some (some (.int selU)) ∧
      fr9.env[n6]? = some (some (.int headSize)) ∧
      fr9.env[n9]? = some (some (.int totalLen)) ∧
      fr9.env[n24]? = some (some (.ptr (addr + 4))) := by
    have hargsPtr1 : (argsPtr1.mapM (fun o => fr6.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ref (.cell c1 [])] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaPtr1
      rw [hEq]; simp [Frame.value, ha0, h6_21]
    have hat6 : AtStmt fr6 nb3 ⟨sid22, .define n22 (.call csPtr1 ptrN argsPtr1 #[])⟩ :=
      ⟨h6b ▸ hnf, by rw [h6b, h6blk]; exact hb3, by rw [h6st]; exact hs6, h6w⟩
    have hst6 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sA) (w := w1) (val := .ptr addr) hat6 hargsPtr1 hptrBody (by rw [h6sz]; exact hv22) h6p (hptrRet _)
    let fr7 := (fr6.setVal n22 (.ptr addr)).succ
    have hfr7_r : fr7.roots = rootsArr := hsetRts fr6 n22 (.ptr addr) h6b h6r
    have hfr7_sz : fr7.env.size = body.values.size := by simp [fr7, Frame.succ, setVal_env_size, h6sz]
    have hargsOff : (argsOff.mapM (fun o => fr7.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ptr addr, .int 4] := by
      obtain ⟨a0, a1, hEq, _, ha0, ha1⟩ := callArgsIs_2 hcaOff
      rw [hEq]
      have h22 : fr7.env[n22]? = some (some (.ptr addr)) := succ_setVal_env_self fr6 (by rw [h6sz]; exact hv22)
      have h3' : fr7.env[n3]? = some (some (.int 4)) := (succ_setVal_env_ne fr6 h3_22).trans h6_3
      simp [Frame.value, ha0, ha1, h22, h3']
    have hat7 : AtStmt fr7 nb3 ⟨sid23, .define n23 (.call csOff offN argsOff #[])⟩ :=
      ⟨h6b ▸ hnf, by simp [fr7, Frame.succ, h6b, h6blk, hb3], by simp [fr7, Frame.succ, h6st, hs7], rfl⟩
    have hst7 := step_call_ptrOffsetBytes_define (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (rest := rest) (s := sA) (w := w1) hat7 hargsOff hoffOk (by decide : 4 < 2 ^ 256) (by rw [hfr7_sz]; exact hv23)
    rw [Nat.mod_eq_of_lt haddr4] at hst7
    let fr8 := (fr7.setVal n23 (.ptr (addr + 4))).succ
    have hfr8_r : fr8.roots = rootsArr := hsetRts fr7 n23 (.ptr (addr + 4)) h6b hfr7_r
    have hfr8_sz : fr8.env.size = body.values.size := by simp [fr8, Frame.succ, setVal_env_size, hfr7_sz]
    have hat8 : AtStmt fr8 nb3 ⟨sid24, .define n24 (.forward fn23)⟩ :=
      ⟨h6b ▸ hnf, by simp [fr8, fr7, Frame.succ, h6b, h6blk, hb3], by simp [fr8, fr7, Frame.succ, h6st, hs8], rfl⟩
    have hst8 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sA) (w := w1) hat8 (by rw [hfn23]; exact succ_setVal_env_self fr7 (by rw [hfr7_sz]; exact hv23))
      (by rw [hfr8_sz]; exact hv24)
    let fr9 := (fr8.setVal n24 (.ptr (addr + 4))).succ
    have hfr9_r : fr9.roots = rootsArr := hsetRts fr8 n24 (.ptr (addr + 4)) h6b hfr8_r
    have hfr9_sz : fr9.env.size = body.values.size := by simp [fr9, Frame.succ, setVal_env_size, hfr8_sz]
    exact ⟨fr9, hst6.trans (.step hst7 (.single hst8)),
      h6b, h6blk, by simp [fr9, fr8, fr7, Frame.succ, h6st], rfl, h6p, h6ss, h6br, hfr9_r, hfr9_sz,
      (succ_setVal_env_ne fr8 h0_24).trans <| (succ_setVal_env_ne fr7 h0_23).trans <| (succ_setVal_env_ne fr6 h0_22).trans h6_0,
      (succ_setVal_env_ne fr8 h6_24).trans <| (succ_setVal_env_ne fr7 h6_23).trans <| (succ_setVal_env_ne fr6 h6_22).trans h6_6,
      (succ_setVal_env_ne fr8 h9_24).trans <| (succ_setVal_env_ne fr7 h9_23).trans <| (succ_setVal_env_ne fr6 h9_22).trans h6_9,
      succ_setVal_env_self fr8 (by rw [hfr8_sz]; exact hv24)⟩
  obtain ⟨fr9, hsteps2a, h9b, h9blk, h9st, h9w, h9p, h9ss, h9br, h9r, h9sz, h9_0, h9_6, h9_9, h9_24⟩ := hC2a
  -- Chunk 2b: stmts 9..11 -> frM
  have hat9 : AtStmt fr9 nb3 ⟨sid25, .define n25 (.borrow ⟨.root 1, #[], tyB1⟩ .mut provB1)⟩ :=
    ⟨h9b ▸ hnf, by rw [h9b, h9blk]; exact hb3, by rw [h9st]; exact hs9, h9w⟩
  have hst9 := steps_borrow_root_mut (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sA) (w := w1) hat9 (h9b ▸ hrt1) (by rw [h9r]; exact hrc1) (by rw [h9sz]; exact hv25)
  let fr10 := (fr9.setVal n25 (.ref (.cell c1 []))).succ
  have hfr10_r : fr10.roots = rootsArr := hsetRts fr9 n25 (.ref (.cell c1 [])) h9b h9r
  have hfr10_sz : fr10.env.size = body.values.size := by simp [fr10, Frame.succ, setVal_env_size, h9sz]
  have hargsSl : (argsSl.mapM (fun o => fr10.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
      pure #[.ref (.cell c1 []), .int totalLen] := by
    obtain ⟨a0, a1, hEq, _, ha0, ha1⟩ := callArgsIs_2 hcaSl
    rw [hEq]
    have h25 : fr10.env[n25]? = some (some (.ref (.cell c1 []))) := succ_setVal_env_self fr9 (by rw [h9sz]; exact hv25)
    have h9' : fr10.env[n9]? = some (some (.int totalLen)) :=
      (succ_setVal_env_ne fr9 h9_25).trans h9_9
    simp [Frame.value, ha0, ha1, h25, h9']
  have hat10 : AtStmt fr10 nb3 ⟨sid26, .define n26 (.call csSl setLenN argsSl #[])⟩ :=
    ⟨h9b ▸ hnf, by simp [fr10, Frame.succ, h9b, h9blk, hb3], by simp [fr10, Frame.succ, h9st, hs10], rfl⟩
  have hst10 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sA) (w := w1) (val := unitValue) hat10 hargsSl hslBody (by rw [hfr10_sz]; exact hv26) h9p (hslRet _)
  let fr11 := (fr10.setVal n26 unitValue).succ
  have hfr11_r : fr11.roots = rootsArr := hsetRts fr10 n26 unitValue h9b hfr10_r
  have hfr11_sz : fr11.env.size = body.values.size := by simp [fr11, Frame.succ, setVal_env_size, hfr10_sz]
  have hat11 : AtStmt fr11 nb3 ⟨sidE25, .end n25⟩ :=
    ⟨h9b ▸ hnf, by simp [fr11, fr10, Frame.succ, h9b, h9blk, hb3], by simp [fr11, fr10, Frame.succ, h9st, hs11], rfl⟩
  have hst11 := step_end_empty (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sM) (w := w1) hat11 h9ss h9br
  let frM := fr11.succ
  have he0 : frM.env[0]? = some (some (.int selU)) :=
    (succ_setVal_env_ne fr10 h0_26).trans <| (succ_setVal_env_ne fr9 h0_25).trans h9_0
  have he6 : frM.env[n6]? = some (some (.int headSize)) :=
    (succ_setVal_env_ne fr10 h6_26).trans <| (succ_setVal_env_ne fr9 h6_25).trans h9_6
  have he24 : frM.env[n24]? = some (some (.ptr (addr + 4))) :=
    (succ_setVal_env_ne fr10 h24_26).trans <| (succ_setVal_env_ne fr9 h24_25).trans h9_24
  exact ⟨frM, hsteps1.trans (hsteps2a.trans (hst9.trans (hst10.trans (.single hst11)))),
    h9b, h9blk, by simp [frM, fr11, fr10, Frame.succ, h9st], rfl, h9p, h9ss, h9br,
    hfr11_r, hfr11_sz, he0, he6, he24⟩

/-- N-side `encode_calldata`: block 3 statements 12..26 + `return` (`mstore`, `zero_bytes`, `from_raw_parts`, `encode`, `load root 1`, `return`). -/
private theorem encodeCalldataN_b3_part2 {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {nb3 : Block} {r0 r1 r2 : RootInfo}
    {sid27 sid28 sid29 sid30 sid31 sid32 sid33 sid34 sid35 sid36 sidS2 sid37 sid38 : Nat}
    {n6 n24 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 : ValueId}
    {fn0 op29 opShlL opShlR op36 : Fe.IR.Operand}
    {c224 : SConst} {tyV1b tyU256 tyN29 tyN30 tyS2 tyV0b tyV2 : TypeId}
    {csPtr2 csMs csDc2 csZb csFrp : String} {ptrN msN dcN zbN frpN : FuncId}
    {argsPtr2 argsMs argsDc2 argsZb argsFrp : Array Fe.IR.Operand}
    {selU headSize c0 c1 c2 addr : Nat}
    {sM : InterpState} {w1 w3 : World} {rest : List Frame}
    {frM : Frame} {rootsArr : Array (Option Ref)}
    (hnf : NoFlags body) (hb3 : body.blocks[3]? = some nb3)
    (hrt0 : body.roots[0]? = some r0) (hrt1 : body.roots[1]? = some r1) (hrt2 : body.roots[2]? = some r2)
    (hMb : frM.body = body) (hMblk : frM.block = 3) (hMst : frM.stmt = 12)
    (hMw : frM.work = []) (hMp : frM.pending = none)
    (hMss : frM.sessions = #[]) (hMbr : frM.borrows = #[])
    (hMr : frM.roots = rootsArr) (hMsz : frM.env.size = body.values.size)
    (hM_0 : frM.env[0]? = some (some (.int selU)))
    (hM_6 : frM.env[n6]? = some (some (.int headSize)))
    (hM_24 : frM.env[n24]? = some (some (.ptr (addr + 4))))
    (hrc0 : rootsArr[0]? = some (some (.cell c0 [])))
    (hrc1 : rootsArr[1]? = some (some (.cell c1 [])))
    (hrc2 : rootsArr[2]? = some (some (.cell c2 [])))
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = body → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hs12 : nb3.statements[12]? = some ⟨sid27, .define n27 (.makeView ⟨.root 1, #[], tyV1b⟩ .read)⟩)
    (hs13 : nb3.statements[13]? = some ⟨sid28, .define n28 (.call csPtr2 ptrN argsPtr2 #[])⟩)
    (hs14 : nb3.statements[14]? = some ⟨sid29, .define n29 (.forward fn0)⟩)
    (hs15 : nb3.statements[15]? = some ⟨sid30, .define n30 (.scalarCast op29 tyU256)⟩)
    (hs16 : nb3.statements[16]? = some ⟨sid31, .define n31 (.const c224)⟩)
    (hs17 : nb3.statements[17]? = some ⟨sid32, .define n32 (.binary .shl opShlL opShlR)⟩)
    (hs18 : nb3.statements[18]? = some ⟨sid33, .define n33 (.call csMs msN argsMs #[])⟩)
    (hs19 : nb3.statements[19]? = some ⟨sid34, .define n34 (.call csDc2 dcN argsDc2 #[])⟩)
    (hs20 : nb3.statements[20]? = some ⟨sid35, .define n35 (.call csZb zbN argsZb #[])⟩)
    (hs21 : nb3.statements[21]? = some ⟨sid36, .define n36 (.call csFrp frpN argsFrp #[])⟩)
    (hs22 : nb3.statements[22]? = some ⟨sidS2, .store ⟨.root 2, #[], tyS2⟩ op36⟩)
    (hs23 : nb3.statements[23]? = some ⟨sid37, .define n37 (.makeView ⟨.root 0, #[], tyV0b⟩ .read)⟩)
    (hs24 : nb3.statements[24]? = some ⟨sid38, .define n38 (.makeView ⟨.root 2, #[], tyV2⟩ .read)⟩)
    (hnd : [0, n6, n24, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40].Nodup)
    (hlt : [n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40].all (· < body.values.size) = true)
    (hcaPtr2 : callArgsIs argsPtr2 #[] [n27] = true)
    (hfn0 : fn0.value = 0) (hop29 : op29.value = n29)
    (htyU256 : isIntTy P tyU256 256 false = true)
    (hn29Ty : body.values[n29]?.map (·.ty) = some tyN29) (hn29Int : isIntTy P tyN29 32 false = true)
    (hc224 : sconstInt? P c224 = some 224)
    (hopShlL : opShlL.value = n30) (hopShlR : opShlR.value = n31)
    (hn30Ty : body.values[n30]?.map (·.ty) = some tyN30) (hn30Int : isIntTy P tyN30 256 false = true)
    (hcaMs : callArgsIs argsMs #[] [n28, n32] = true)
    (hcaDc2 : callArgsIs argsDc2 #[] [n6] = true)
    (hcaZb : callArgsIs argsZb #[] [n24, n34] = true)
    (hcaFrp : callArgsIs argsFrp #[] [n24, n6] = true)
    (hop36 : op36.value = n36)
    (hmsOk : mstoreBuiltinOk P msN = true)
    (hselLt : selU < 2 ^ 32) (haddrLt : addr < UInt256.size)
    (hc2 : sM.cells[c2]? = some none)
    (hptrBody : (nBodyOf P ptrN).isSome = true)
    (hdcBody : (nBodyOf P dcN).isSome = true)
    (hzbBody : (nBodyOf P zbN).isSome = true)
    (hfrpBody : (nBodyOf P frpN).isSome = true)
    (hptrRet : ∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sM w1 (.ptr addr) sM w1)
    (hdcRet : ∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' sM
      { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory addr 32 } (.int headSize) sM
      { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory addr 32 })
    (hzbRet : ∀ r', ReturnsTo P (specHost regionLen creations) I zbN #[.ptr (addr + 4), .int headSize] #[] r' sM
      { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory addr 32 } unitValue sM w3)
    (hfrpRet : ∀ r', ReturnsTo P (specHost regionLen creations) I frpN #[.ptr (addr + 4), .int headSize] #[] r' sM w3
      (.agg #[.ptr (addr + 4), .int headSize]) sM w3) :
    let sP : InterpState := { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (addr + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2).1 }
    ∃ fr25 : Frame,
      Steps P (specHost regionLen creations) I ⟨frM :: rest⟩ sM w1 ⟨fr25 :: rest⟩ sP w3 ∧
      fr25.body = body ∧ fr25.block = 3 ∧ fr25.stmt = 25 ∧ fr25.work = [] ∧ fr25.pending = none ∧
      fr25.sessions = #[] ∧ fr25.borrows = #[] ∧ fr25.roots = rootsArr ∧ fr25.env.size = body.values.size ∧
      fr25.env[n37]? = some (some (.ref (.cell c0 []))) ∧
      fr25.env[n38]? = some (some (.ref (.cell c2 []))) := by
  intro sP
  let w2 : World := { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory addr 32 }
  have hltL : ∀ v ∈ [n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40], v < body.values.size := by
    intro v hv; exact of_decide_eq_true (List.all_eq_true.mp hlt v hv)
  have hv27 : n27 < body.values.size := hltL n27 (by simp)
  have hv28 : n28 < body.values.size := hltL n28 (by simp)
  have hv29 : n29 < body.values.size := hltL n29 (by simp)
  have hv30 : n30 < body.values.size := hltL n30 (by simp)
  have hv31 : n31 < body.values.size := hltL n31 (by simp)
  have hv32 : n32 < body.values.size := hltL n32 (by simp)
  have hv33 : n33 < body.values.size := hltL n33 (by simp)
  have hv34 : n34 < body.values.size := hltL n34 (by simp)
  have hv35 : n35 < body.values.size := hltL n35 (by simp)
  have hv36 : n36 < body.values.size := hltL n36 (by simp)
  have hv37 : n37 < body.values.size := hltL n37 (by simp)
  have hv38 : n38 < body.values.size := hltL n38 (by simp)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨_, _, h0_27, h0_28, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨_, h6_27, h6_28, h6_29, h6_30, h6_31, h6_32, h6_33, h6_34, h6_35, _, _, _, _, _, _⟩,
    ⟨h24_27, h24_28, h24_29, h24_30, h24_31, h24_32, h24_33, h24_34, h24_35, _, _, _, _, _, _⟩,
    _, ⟨h28_29, h28_30, h28_31, h28_32, _, _, _, _, _, _, _, _, _⟩,
    _, ⟨h30_31, _, _, _, _, _, _, _, _, _, _⟩,
    _, _, _, _, _, _, ⟨h37_38, _, _, _⟩, _, _, _⟩
  -- Chunk 1a: stmts 12..15 -> opaque fr16
  have hC1a : ∃ fr16 : Frame,
      Steps P (specHost regionLen creations) I ⟨frM :: rest⟩ sM w1 ⟨fr16 :: rest⟩ sM w1 ∧
      fr16.body = body ∧ fr16.block = 3 ∧ fr16.stmt = 16 ∧ fr16.work = [] ∧ fr16.pending = none ∧
      fr16.sessions = #[] ∧ fr16.borrows = #[] ∧ fr16.roots = rootsArr ∧ fr16.env.size = body.values.size ∧
      fr16.env[n6]? = some (some (.int headSize)) ∧
      fr16.env[n24]? = some (some (.ptr (addr + 4))) ∧
      fr16.env[n28]? = some (some (.ptr addr)) ∧
      fr16.env[n30]? = some (some (.int selU)) := by
    have hat12 : AtStmt frM nb3 ⟨sid27, .define n27 (.makeView ⟨.root 1, #[], tyV1b⟩ .read)⟩ :=
      ⟨hMb ▸ hnf, by rw [hMb, hMblk]; exact hb3, by rw [hMst]; exact hs12, hMw⟩
    have hst12 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) hat12 (hMb ▸ hrt1) (by rw [hMr]; exact hrc1) (by rw [hMsz]; exact hv27)
    let fr13 := (frM.setVal n27 (.ref (.cell c1 []))).succ
    have hfr13_r : fr13.roots = rootsArr := hsetRts frM n27 (.ref (.cell c1 [])) hMb hMr
    have hfr13_sz : fr13.env.size = body.values.size := by simp [fr13, Frame.succ, setVal_env_size, hMsz]
    have hargsPtr2 : (argsPtr2.mapM (fun o => fr13.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ref (.cell c1 [])] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaPtr2
      rw [hEq]; have h27 : fr13.env[n27]? = some (some (.ref (.cell c1 []))) := succ_setVal_env_self frM (by rw [hMsz]; exact hv27)
      simp [Frame.value, ha0, h27]
    have hat13 : AtStmt fr13 nb3 ⟨sid28, .define n28 (.call csPtr2 ptrN argsPtr2 #[])⟩ :=
      ⟨hMb ▸ hnf, by simp [fr13, Frame.succ, hMb, hMblk, hb3], by simp [fr13, Frame.succ, hMst, hs13], rfl⟩
    have hst13 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) (val := .ptr addr) hat13 hargsPtr2 hptrBody (by rw [hfr13_sz]; exact hv28) hMp (hptrRet _)
    let fr14 := (fr13.setVal n28 (.ptr addr)).succ
    have hfr14_r : fr14.roots = rootsArr := hsetRts fr13 n28 (.ptr addr) hMb hfr13_r
    have hfr14_sz : fr14.env.size = body.values.size := by simp [fr14, Frame.succ, setVal_env_size, hfr13_sz]
    have hat14 : AtStmt fr14 nb3 ⟨sid29, .define n29 (.forward fn0)⟩ :=
      ⟨hMb ▸ hnf, by simp [fr14, fr13, Frame.succ, hMb, hMblk, hb3], by simp [fr14, fr13, Frame.succ, hMst, hs14], rfl⟩
    have hst14 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) hat14
      (by rw [hfn0]; exact (succ_setVal_env_ne fr13 h0_28).trans ((succ_setVal_env_ne frM h0_27).trans hM_0))
      (by rw [hfr14_sz]; exact hv29)
    let fr15 := (fr14.setVal n29 (.int selU)).succ
    have hfr15_r : fr15.roots = rootsArr := hsetRts fr14 n29 (.int selU) hMb hfr14_r
    have hfr15_sz : fr15.env.size = body.values.size := by simp [fr15, Frame.succ, setVal_env_size, hfr14_sz]
    have hat15 : AtStmt fr15 nb3 ⟨sid30, .define n30 (.scalarCast op29 tyU256)⟩ :=
      ⟨hMb ▸ hnf, by simp [fr15, fr14, fr13, Frame.succ, hMb, hMblk, hb3], by simp [fr15, fr14, fr13, Frame.succ, hMst, hs15], rfl⟩
    have hst15 := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) hat15 (by rw [hop29]; exact succ_setVal_env_self fr14 (by rw [hfr14_sz]; exact hv29))
      (by rw [show fr15.body = body from hMb, hop29]; exact hn29Ty) hn29Int htyU256 (by rw [hfr15_sz]; exact hv30)
    have hwrapSel : (Sem.IntTy.mk 256 false).wrap (selU : Int) = (selU : Int) := by
      simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : (selU : Int) % ((2 ^ 256 : Nat) : Int) = (selU : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg selU) (Int.ofNat_lt.mpr (by omega))
      rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hwrapSel] at hst15
    let fr16 := (fr15.setVal n30 (.int selU)).succ
    have hfr16_r : fr16.roots = rootsArr := hsetRts fr15 n30 (.int selU) hMb hfr15_r
    have hfr16_sz : fr16.env.size = body.values.size := by simp [fr16, Frame.succ, setVal_env_size, hfr15_sz]
    exact ⟨fr16, hst12.trans (hst13.trans (.step hst14 (.single hst15))),
      hMb, hMblk, by simp [fr16, fr15, fr14, fr13, Frame.succ, hMst], rfl, hMp, hMss, hMbr,
      hfr16_r, hfr16_sz,
      (succ_setVal_env_ne fr15 h6_30).trans <| (succ_setVal_env_ne fr14 h6_29).trans <| (succ_setVal_env_ne fr13 h6_28).trans <| (succ_setVal_env_ne frM h6_27).trans hM_6,
      (succ_setVal_env_ne fr15 h24_30).trans <| (succ_setVal_env_ne fr14 h24_29).trans <| (succ_setVal_env_ne fr13 h24_28).trans <| (succ_setVal_env_ne frM h24_27).trans hM_24,
      (succ_setVal_env_ne fr15 h28_30).trans <| (succ_setVal_env_ne fr14 h28_29).trans (succ_setVal_env_self fr13 (by rw [hfr13_sz]; exact hv28)),
      succ_setVal_env_self fr15 (by rw [hfr15_sz]; exact hv30)⟩
  obtain ⟨fr16, hsteps1a, h16b, h16blk, h16st, h16w, h16p, h16ss, h16br, h16r, h16sz, h16_6, h16_24, h16_28, h16_30⟩ := hC1a
  -- Chunk 1b: stmts 16..18 -> opaque fr19
  have hC1b : ∃ fr19 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr16 :: rest⟩ sM w1 ⟨fr19 :: rest⟩ sM w2 ∧
      fr19.body = body ∧ fr19.block = 3 ∧ fr19.stmt = 19 ∧ fr19.work = [] ∧ fr19.pending = none ∧
      fr19.sessions = #[] ∧ fr19.borrows = #[] ∧ fr19.roots = rootsArr ∧ fr19.env.size = body.values.size ∧
      fr19.env[n6]? = some (some (.int headSize)) ∧
      fr19.env[n24]? = some (some (.ptr (addr + 4))) := by
    have hat16 : AtStmt fr16 nb3 ⟨sid31, .define n31 (.const c224)⟩ :=
      ⟨h16b ▸ hnf, by rw [h16b, h16blk]; exact hb3, by rw [h16st]; exact hs16, h16w⟩
    have hst16 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) hat16 (sconstInt?_evalExpr (by decide : 224 < 2 ^ 256) hc224) (by rw [h16sz]; exact hv31)
    let fr17 := (fr16.setVal n31 (.int 224)).succ
    have hfr17_r : fr17.roots = rootsArr := hsetRts fr16 n31 (.int 224) h16b h16r
    have hfr17_sz : fr17.env.size = body.values.size := by simp [fr17, Frame.succ, setVal_env_size, h16sz]
    have hat17 : AtStmt fr17 nb3 ⟨sid32, .define n32 (.binary .shl opShlL opShlR)⟩ :=
      ⟨h16b ▸ hnf, by simp [fr17, Frame.succ, h16b, h16blk, hb3], by simp [fr17, Frame.succ, h16st, hs17], rfl⟩
    have hst17 := step_define_shl_u256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w1) hat17
      (by rw [hopShlL]; exact (succ_setVal_env_ne fr16 h30_31).trans h16_30)
      (by rw [hopShlR]; exact succ_setVal_env_self fr16 (by rw [h16sz]; exact hv31))
      (by rw [show fr17.body = body from h16b, hopShlL]; exact hn30Ty) hn30Int hselLt rfl (by rw [hfr17_sz]; exact hv32)
    let fr18 := (fr17.setVal n32 (.int (selU * 2 ^ 224 : Nat))).succ
    have hfr18_r : fr18.roots = rootsArr := hsetRts fr17 n32 (.int (selU * 2 ^ 224 : Nat)) h16b hfr17_r
    have hfr18_sz : fr18.env.size = body.values.size := by simp [fr18, Frame.succ, setVal_env_size, hfr17_sz]
    have hargsMs : (argsMs.mapM (fun o => fr18.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ptr addr, .int (selU * 2 ^ 224 : Nat)] := by
      obtain ⟨a0, a1, hEq, _, ha0, ha1⟩ := callArgsIs_2 hcaMs
      rw [hEq]
      have h28 : fr18.env[n28]? = some (some (.ptr addr)) := (succ_setVal_env_ne fr17 h28_32).trans <| (succ_setVal_env_ne fr16 h28_31).trans h16_28
      have h32 : fr18.env[n32]? = some (some (.int (selU * 2 ^ 224 : Nat))) := succ_setVal_env_self fr17 (by rw [hfr17_sz]; exact hv32)
      simp [Frame.value, ha0, ha1, h28, h32]
    have hat18 : AtStmt fr18 nb3 ⟨sid33, .define n33 (.call csMs msN argsMs #[])⟩ :=
      ⟨h16b ▸ hnf, by simp [fr18, fr17, Frame.succ, h16b, h16blk, hb3], by simp [fr18, fr17, Frame.succ, h16st, hs18], rfl⟩
    have hselShlLt : selU * 2 ^ 224 < 2 ^ 256 := by
      have : selU * 2 ^ 224 < 2 ^ 32 * 2 ^ 224 := Nat.mul_lt_mul_of_pos_right hselLt (by positivity)
      omega
    have hst18 := step_call_mstore_define (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (rest := rest) (s := sM) (w := w1) hat18 hargsMs hmsOk haddrLt hselShlLt (by rw [hfr18_sz]; exact hv33)
    let fr19 := (fr18.setVal n33 unitValue).succ
    have hfr19_r : fr19.roots = rootsArr := hsetRts fr18 n33 unitValue h16b hfr18_r
    have hfr19_sz : fr19.env.size = body.values.size := by simp [fr19, Frame.succ, setVal_env_size, hfr18_sz]
    exact ⟨fr19, .step hst16 (.step hst17 (.single hst18)),
      h16b, h16blk, by simp [fr19, fr18, fr17, Frame.succ, h16st], rfl, h16p, h16ss, h16br,
      hfr19_r, hfr19_sz,
      (succ_setVal_env_ne fr18 h6_33).trans <| (succ_setVal_env_ne fr17 h6_32).trans <| (succ_setVal_env_ne fr16 h6_31).trans h16_6,
      (succ_setVal_env_ne fr18 h24_33).trans <| (succ_setVal_env_ne fr17 h24_32).trans <| (succ_setVal_env_ne fr16 h24_31).trans h16_24⟩
  obtain ⟨fr19, hsteps1b, h19b, h19blk, h19st, h19w, h19p, h19ss, h19br, h19r, h19sz, h19_6, h19_24⟩ := hC1b
  have hsteps1 := hsteps1a.trans hsteps1b
  -- Chunk 2a: stmts 19..22 -> opaque fr23
  have hC2a : ∃ fr23 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr19 :: rest⟩ sM w2 ⟨fr23 :: rest⟩ sP w3 ∧
      fr23.body = body ∧ fr23.block = 3 ∧ fr23.stmt = 23 ∧ fr23.work = [] ∧ fr23.pending = none ∧
      fr23.sessions = #[] ∧ fr23.borrows = #[] ∧ fr23.roots = rootsArr ∧ fr23.env.size = body.values.size := by
    have hargsDc2 : (argsDc2.mapM (fun o => fr19.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.int headSize] := by
      obtain ⟨a0, hEq, _, ha0⟩ := callArgsIs_1 hcaDc2
      rw [hEq]; simp [Frame.value, ha0, h19_6]
    have hat19 : AtStmt fr19 nb3 ⟨sid34, .define n34 (.call csDc2 dcN argsDc2 #[])⟩ :=
      ⟨h19b ▸ hnf, by rw [h19b, h19blk]; exact hb3, by rw [h19st]; exact hs19, h19w⟩
    have hst19 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w2) (val := .int headSize) hat19 hargsDc2 hdcBody (by rw [h19sz]; exact hv34) h19p (hdcRet _)
    let fr20 := (fr19.setVal n34 (.int headSize)).succ
    have hfr20_r : fr20.roots = rootsArr := hsetRts fr19 n34 (.int headSize) h19b h19r
    have hfr20_sz : fr20.env.size = body.values.size := by simp [fr20, Frame.succ, setVal_env_size, h19sz]
    have hargsZb : (argsZb.mapM (fun o => fr20.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ptr (addr + 4), .int headSize] := by
      obtain ⟨a0, a1, hEq, _, ha0, ha1⟩ := callArgsIs_2 hcaZb
      rw [hEq]
      have h24' : fr20.env[n24]? = some (some (.ptr (addr + 4))) := (succ_setVal_env_ne fr19 h24_34).trans h19_24
      have h34' : fr20.env[n34]? = some (some (.int headSize)) := succ_setVal_env_self fr19 (by rw [h19sz]; exact hv34)
      simp [Frame.value, ha0, ha1, h24', h34']
    have hat20 : AtStmt fr20 nb3 ⟨sid35, .define n35 (.call csZb zbN argsZb #[])⟩ :=
      ⟨h19b ▸ hnf, by simp [fr20, Frame.succ, h19b, h19blk, hb3], by simp [fr20, Frame.succ, h19st, hs20], rfl⟩
    have hst20 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w2) (val := unitValue) hat20 hargsZb hzbBody (by rw [hfr20_sz]; exact hv35) h19p (hzbRet _)
    let fr21 := (fr20.setVal n35 unitValue).succ
    have hfr21_r : fr21.roots = rootsArr := hsetRts fr20 n35 unitValue h19b hfr20_r
    have hfr21_sz : fr21.env.size = body.values.size := by simp [fr21, Frame.succ, setVal_env_size, hfr20_sz]
    have hargsFrp : (argsFrp.mapM (fun o => fr21.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.ptr (addr + 4), .int headSize] := by
      obtain ⟨a0, a1, hEq, _, ha0, ha1⟩ := callArgsIs_2 hcaFrp
      rw [hEq]
      have h24' : fr21.env[n24]? = some (some (.ptr (addr + 4))) := (succ_setVal_env_ne fr20 h24_35).trans ((succ_setVal_env_ne fr19 h24_34).trans h19_24)
      have h6' : fr21.env[n6]? = some (some (.int headSize)) := (succ_setVal_env_ne fr20 h6_35).trans ((succ_setVal_env_ne fr19 h6_34).trans h19_6)
      simp [Frame.value, ha0, ha1, h24', h6']
    have hat21 : AtStmt fr21 nb3 ⟨sid36, .define n36 (.call csFrp frpN argsFrp #[])⟩ :=
      ⟨h19b ▸ hnf, by simp [fr21, fr20, Frame.succ, h19b, h19blk, hb3], by simp [fr21, fr20, Frame.succ, h19st, hs21], rfl⟩
    have hst21 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w3) (val := .agg #[.ptr (addr + 4), .int headSize]) hat21 hargsFrp hfrpBody (by rw [hfr21_sz]; exact hv36) h19p (hfrpRet _)
    let fr22 := (fr21.setVal n36 (.agg #[.ptr (addr + 4), .int headSize])).succ
    have hfr22_r : fr22.roots = rootsArr := hsetRts fr21 n36 (.agg #[.ptr (addr + 4), .int headSize]) h19b hfr21_r
    have hfr22_sz : fr22.env.size = body.values.size := by simp [fr22, Frame.succ, setVal_env_size, hfr21_sz]
    have hat22 : AtStmt fr22 nb3 ⟨sidS2, .store ⟨.root 2, #[], tyS2⟩ op36⟩ :=
      ⟨h19b ▸ hnf, by simp [fr22, fr21, fr20, Frame.succ, h19b, h19blk, hb3], by simp [fr22, fr21, fr20, Frame.succ, h19st, hs22], rfl⟩
    have hst22 := steps_store_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      (s := sM) (w := w3) hat22 (h19b ▸ hrt2) (by rw [hfr22_r]; exact hrc2)
      (by rw [hop36]; exact succ_setVal_env_self fr21 (by rw [hfr21_sz]; exact hv36)) hc2
    let fr23 := fr22.succ
    exact ⟨fr23, hst19.trans (hst20.trans (hst21.trans hst22)),
      h19b, h19blk, by simp [fr23, fr22, fr21, fr20, Frame.succ, h19st], rfl, h19p, h19ss, h19br, hfr22_r, hfr22_sz⟩
  obtain ⟨fr23, hsteps2a, h23b, h23blk, h23st, h23w, h23p, h23ss, h23br, h23r, h23sz⟩ := hC2a
  -- Chunk 2b: stmts 23..26 + return
  have hat23 : AtStmt fr23 nb3 ⟨sid37, .define n37 (.makeView ⟨.root 0, #[], tyV0b⟩ .read)⟩ :=
    ⟨h23b ▸ hnf, by rw [h23b, h23blk]; exact hb3, by rw [h23st]; exact hs23, h23w⟩
  have hst23 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sP) (w := w3) hat23 (h23b ▸ hrt0) (by rw [h23r]; exact hrc0) (by rw [h23sz]; exact hv37)
  let fr24 := (fr23.setVal n37 (.ref (.cell c0 []))).succ
  have hfr24_r : fr24.roots = rootsArr := hsetRts fr23 n37 (.ref (.cell c0 [])) h23b h23r
  have hfr24_sz : fr24.env.size = body.values.size := by simp [fr24, Frame.succ, setVal_env_size, h23sz]
  have hat24 : AtStmt fr24 nb3 ⟨sid38, .define n38 (.makeView ⟨.root 2, #[], tyV2⟩ .read)⟩ :=
    ⟨h23b ▸ hnf, by simp [fr24, Frame.succ, h23b, h23blk, hb3], by simp [fr24, Frame.succ, h23st, hs24], rfl⟩
  have hst24 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
    (s := sP) (w := w3) hat24 (h23b ▸ hrt2) (by rw [hfr24_r]; exact hrc2) (by rw [hfr24_sz]; exact hv38)
  let fr25 := (fr24.setVal n38 (.ref (.cell c2 []))).succ
  have hfr25_r : fr25.roots = rootsArr := hsetRts fr24 n38 (.ref (.cell c2 [])) h23b hfr24_r
  have hfr25_sz : fr25.env.size = body.values.size := by simp [fr25, Frame.succ, setVal_env_size, hfr24_sz]
  exact ⟨fr25, hsteps1.trans (hsteps2a.trans (hst23.trans hst24)),
    h23b, h23blk, by simp [fr25, fr24, Frame.succ, h23st], rfl, h23p, h23ss, h23br, hfr25_r, hfr25_sz,
    (succ_setVal_env_ne fr24 h37_38).trans (succ_setVal_env_self fr23 (by rw [h23sz]; exact hv37)),
    succ_setVal_env_self fr24 (by rw [hfr24_sz]; exact hv38)⟩

private theorem hbody_objAlloc_step_re {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {ty : Fe.Sonatina.Ty} {rest : List HStmt}
    {st : Fe.Sonatina.H.State} {bo : BOut} {n : Nat}
    (h : ExecBody S I env ({ dsts := dsts, inst := .objAlloc ty } :: rest) st bo)
    (hsz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n) :
    ∃ addr fresh env',
      Fe.Sonatina.H.AddrOk addr n ∧ fresh.length = n ∧
      bindVals S.module.structs env dsts [.ptr st.blocks.size 0] = some env' ∧
      ExecBody S I env' rest (st.allocObj n addr fresh) bo := by
  cases h with
  | step hst => simp [stepInst] at hst
  | exit hst => simp [stepInst] at hst
  | ub hst => simp [stepInst] at hst
  | alloca hst => simp at hst
  | malloc hst => simp at hst
  | exhausted hst => simp at hst
  | call hst => simp at hst
  | callHalt hst => simp at hst
  | objAlloc hs hsz' ha hf hb hrest =>
    cases hs; rw [hsz] at hsz'; cases hsz'
    exact ⟨_, _, _, ha, hf, hb, hrest⟩

private theorem hblocks_step_phis_re {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {id : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {b : HBlock}
    (hb : f.block? id = some b) (h : ExecBlocks S I f env prev id st o) :
    ∃ envP bo, Fe.Sonatina.H.enter S.module.structs env prev b = some envP ∧
      ExecBody S I envP b.body st bo ∧
      match bo with
      | .cont env₂ st₂ =>
        (∃ d, stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks S I f env₂ (some id) d st₂ o) ∨
        (∃ vals, stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
        (∃ out, stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out := by
  cases h with
  | goto hb' he hbody ht hr => rw [hb] at hb'; cases hb'; exact ⟨_, .cont _ _, he, hbody, .inl ⟨_, ht, hr⟩⟩
  | ret hb' he hbody ht => rw [hb] at hb'; cases hb'; exact ⟨_, .cont _ _, he, hbody, .inr (.inl ⟨_, ht, rfl⟩)⟩
  | halt hb' he hbody ht => rw [hb] at hb'; cases hb'; exact ⟨_, .cont _ _, he, hbody, .inr (.inr ⟨_, ht, rfl⟩)⟩
  | bodyHalt hb' he hbody => rw [hb] at hb'; cases hb'; exact ⟨_, .halt _, he, hbody, rfl⟩

private theorem hbody_call_re {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {rest : List HStmt} {st : Fe.Sonatina.H.State} {o : BOut} {vs : List Fe.Sonatina.H.Val}
    (h : ExecBody S I env (⟨dsts, .base (.call g ops)⟩ :: rest) st o)
    (ha : ops.mapM (evalOp env) = some vs) :
    ∃ oCall, ExecFunc S I g vs st oCall ∧
      match oCall with
      | .ret vals st₁ => ∃ env₁, bindVals S.module.structs env dsts vals = some env₁ ∧
          ExecBody S I env₁ rest st₁ o
      | .halt out => o = .halt out := by
  rcases hbody_call_step h ha with ⟨vals, st₁, env₁, hrun, hbv, hr⟩ | ⟨out, hrun, ho⟩
  · exact ⟨.ret vals st₁, hrun, env₁, hbv, hr⟩
  · exact ⟨.halt out, hrun, ho⟩

private theorem env_insert_ne_re {env : HEnv} {k1 k2 : Nat} {v : Fe.Sonatina.H.Val} (h : k1 ≠ k2) :
    (env.insert k1 v)[k2]? = env[k2]? := by
  rw [Std.TreeMap.getElem?_insert]; simp [h]

/-- U-side `encode_calldata`: step blocks `b0 → b1 → liveBranch` up to entering `b4` (`id4`). -/
private theorem encodeCalldataU_b0_to_b4 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b0 b1 : HBlock} {id1 id5 id3 id4 predId arity selU cErr : Nat}
    {v0 v2 v5 v6 v7 : Nat} {v1? : Option Nat} {bufS apsU dcU : String}
    {apsArgsU : List Fe.Sonatina.Operand} {apsN dcN : FuncId}
    {errValN : Value} {v0N : Value} {v0U : Fe.Sonatina.H.Val}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    (harity : arity = 0 ∨ arity = 1)
    (hbufS : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256])
    (hb0 : f.block? b0.id = some b0) (hph0 : b0.phis = [])
    (hbd0 : b0.body = [⟨[(v2, .objRef (.struct bufS))], .objAlloc (.struct bufS)⟩])
    (htm0 : b0.term = .base (.jump id1))
    (hb1 : f.block? id1 = some b1) (hph1 : b1.phis = [])
    (hbd1 : b1.body =
      [⟨[(v5, .int 256)], .base (.call apsU apsArgsU)⟩,
       ⟨[(v6, .int 256)], .base (.call dcU [.var v5])⟩,
       ⟨[(v7, .int 256)], .base (.bin .add (.imm 256 4) (.var v6))⟩])
    (htm1 : b1.term = .base (.br (.imm 1 (if arity == 0 then 1 else 0)) id5 id3))
    (hv1 : (arity = 0 ∧ v1? = none ∧ apsArgsU = []) ∨
           (arity = 1 ∧ ∃ v1, v1? = some v1 ∧ apsArgsU = [.var v1]))
    (hnd : (match v1? with | none => [v0, v2, v5, v6, v7] | some v1 => [v0, v1, v2, v5, v6, v7]).Nodup)
    (hbranch :
      if arity = 0 then
        ∃ b5 b2 id2 v30,
          f.block? id5 = some b5 ∧ b5.phis = [] ∧
          b5.body = [⟨[(v30, .int 1)], .base (.cmp .lt (.var v7) (.imm 256 32))⟩] ∧
          (∃ idElse, b5.term = .base (.br (.var v30) id2 idElse)) ∧
          v30 ≠ v0 ∧ v30 ≠ v2 ∧ v30 ≠ v5 ∧ v30 ≠ v6 ∧ v30 ≠ v7 ∧
          f.block? id2 = some b2 ∧ b2.phis = [] ∧ b2.body = [] ∧
          b2.term = .base (.jump id4) ∧ predId = id2
      else
        ∃ b3,
          f.block? id3 = some b3 ∧ b3.phis = [] ∧ b3.body = [] ∧
          b3.term = .base (.jump id4) ∧ predId = id3)
    (hapsOk : errAbiPayloadSizeOk P S.module apsU apsN arity = true)
    (hdcOk : downcastUncheckedOk P S.module dcU dcN = true)
    (herrN : (arity = 0 ∧ s.cells[cErr]? = some (some errValN)) ∨
             (arity = 1 ∧ s.cells[cErr]? = some (some (.agg #[v0N]))))
    (hrel : StRel G s w st)
    (hblks : ExecBlocks S I f
      (match v1? with
       | none => ({} : HEnv).insert v0 (.int 32 selU)
       | some v1 => (({} : HEnv).insert v0 (.int 32 selU)).insert v1 (.agg [v0U]))
      none b0.id st o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let objBlk := st.blocks.size
    ∃ (st1 : Fe.Sonatina.H.State) (envB4 : HEnv),
      StRel G s w st1 ∧
      ObjBlock st1 objBlk 96 ∧
      st1.blocks.size = st.blocks.size + 1 ∧
      st1.heapReq = st.heapReq ∧
      (∀ e ∈ G.objs, e.block ≠ objBlk) ∧
      (∀ e ∈ G.heap, e.block ≠ objBlk) ∧
      (∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk) ∧
      envB4[v0]? = some (.int 32 selU) ∧
      (∀ v1, v1? = some v1 → envB4[v1]? = some (.agg [v0U])) ∧
      envB4[v2]? = some (.ptr objBlk 0) ∧
      envB4[v5]? = some (.int 256 headSize) ∧
      envB4[v7]? = some (.int 256 totalLen) ∧
      ExecBlocks S I f envB4 (some predId) id4 st1 o ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell cErr [])] #[] r' s w (.int headSize) s w) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' s w (.int headSize) s w) := by
  intro headSize totalLen objBlk
  have hszBuf : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = some 96 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hbufS]
  obtain ⟨bo0, hbody0, hrest0⟩ := hblocks_step_body hb0 hph0 hblks
  rw [hbd0] at hbody0
  obtain ⟨addrObj, freshObj, env0', haObj, hfObj, hbv0, hbody0'⟩ := hbody_objAlloc_step_re hbody0 hszBuf
  have hbv0Eq : env0' = (match v1? with
      | none => ({} : HEnv).insert v0 (.int 32 selU)
      | some v1 => (({} : HEnv).insert v0 (.int 32 selU)).insert v1 (.agg [v0U])).insert v2 (.ptr objBlk 0) := by
    simp [bindVals, Fe.Sonatina.H.Val.fitsIn] at hbv0
    exact hbv0.symm
  subst hbv0Eq
  have hbo0Eq := hbody_nil_eq hbody0'; subst hbo0Eq
  let st1 := st.allocObj 96 addrObj freshObj
  obtain ⟨hrel1, hobj1, hdisjO, hdisjH, hdisjW⟩ := hrel.allocTempObj haObj hfObj
  have hst1_sz : st1.blocks.size = st.blocks.size + 1 := by simp [st1, Fe.Sonatina.H.State.allocObj]
  have hst1_hr : st1.heapReq = st.heapReq := rfl
  let env1 := (match v1? with
      | none => ({} : HEnv).insert v0 (.int 32 selU)
      | some v1 => (({} : HEnv).insert v0 (.int 32 selU)).insert v1 (.agg [v0U])).insert v2 (.ptr objBlk 0)
  have hblks1 : ExecBlocks S I f env1 (some b0.id) id1 st1 o := by
    rcases hrest0 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
    · rw [htm0] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
    · rw [htm0] at ht'; simp [stepTerm] at ht'
    · rw [htm0] at ht'; simp [stepTerm] at ht'
  obtain ⟨bo1, hbody1, hrest1⟩ := hblocks_step_body hb1 hph1 hblks1
  rw [hbd1] at hbody1
  have hapsEval : (apsArgsU.mapM (evalOp env1)) =
      some (if arity = 0 then [] else [.agg [v0U]]) := by
    rcases hv1 with ⟨rfl, hv1n, rfl⟩ | ⟨rfl, v1, hv1s, rfl⟩
    · rfl
    · subst hv1s
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      have hv1_2 : v1 ≠ v2 := hnd.2.1.1
      have hlookup : env1[v1]? = some (.agg [v0U]) := by
        dsimp only [env1]; rw [env_insert_ne_re hv1_2.symm]; simp
      simp [evalOp, hlookup]
  obtain ⟨oAps, hcallAps, hcontAps⟩ := hbody_call_re hbody1 hapsEval
  have herrU_aps : (arity = 0 ∧ (if arity = 0 then ([] : List Fe.Sonatina.H.Val) else [.agg [v0U]]) = []) ∨
      (arity = 1 ∧ ∃ v0U', (if arity = 0 then ([] : List Fe.Sonatina.H.Val) else [.agg [v0U]]) = [.agg [v0U']]) := by
    rcases harity with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, v0U, rfl⟩
  have hapsS := fun r' => errAbiPayloadSize_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (s := s) (w := w) (rest := r') hapsOk harity herrU_aps (herrN.imp id fun ⟨ha, h⟩ => ⟨ha, v0N, h⟩) hcallAps
  have hoApsEq : oAps = .ret [.int 256 headSize] st1 := (hapsS []).1
  have hapsRet : ∀ r', ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell cErr [])] #[] r' s w (.int headSize) s w :=
    fun r' => (hapsS r').2
  subst hoApsEq
  obtain ⟨env1a, hbvAps, hbody1a⟩ := hcontAps
  have hHeadLt : headSize < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hbvApsEq : env1a = env1.insert v5 (.int 256 headSize) := bindVals_one_insert hbvAps
  subst hbvApsEq
  have hdcEval : ([.var v5] : List Fe.Sonatina.Operand).mapM (evalOp (env1.insert v5 (.int 256 headSize))) =
      some [.int 256 headSize] := by simp [evalOp]
  obtain ⟨oDc, hcallDc, hcontDc⟩ := hbody_call_re hbody1a hdcEval
  have hdcS := fun r' => downcastUnchecked_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (s := s) (w := w) (rest := r') hdcOk hHeadLt hcallDc
  have hoDcEq : oDc = .ret [.int 256 headSize] st1 := (hdcS []).1
  have hdcRet : ∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' s w (.int headSize) s w :=
    fun r' => (hdcS r').2
  subst hoDcEq
  obtain ⟨env1b, hbvDc, hbody1b⟩ := hcontDc
  have hbvDcEq : env1b = (env1.insert v5 (.int 256 headSize)).insert v6 (.int 256 headSize) := bindVals_one_insert hbvDc
  subst hbvDcEq
  have hTotLt : totalLen < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have haddStep : stepInst S.ctx I ((env1.insert v5 (.int 256 headSize)).insert v6 (.int 256 headSize)) st1
      (.base (.bin .add (.imm 256 4) (.var v6))) = .ok [.int 256 totalLen] st1 := by
    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, totalLen]
    omega
  obtain ⟨env1c_, hbvAdd, hbody1c⟩ := hbody_inst_ok hbody1b haddStep
  have hbvAddEq : env1c_ = ((env1.insert v5 (.int 256 headSize)).insert v6 (.int 256 headSize)).insert v7 (.int 256 totalLen) := bindVals_one_insert hbvAdd
  subst hbvAddEq
  let env1c : HEnv := ((env1.insert v5 (.int 256 headSize)).insert v6 (.int 256 headSize)).insert v7 (.int 256 totalLen)
  have hbo1Eq := hbody_nil_eq hbody1c; subst hbo1Eq
  have henv1c : env1c[v0]? = some (.int 32 selU) ∧
      (∀ v1, v1? = some v1 → env1c[v1]? = some (.agg [v0U])) ∧
      env1c[v2]? = some (.ptr objBlk 0) ∧
      env1c[v5]? = some (.int 256 headSize) ∧
      env1c[v7]? = some (.int 256 totalLen) := by
    rcases hv1 with ⟨rfl, rfl, _⟩ | ⟨rfl, v1, rfl, _⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨h02, h05, h06, h07, _⟩, ⟨h25, h26, h27, _⟩, ⟨h56, h57, _⟩, ⟨h67, _⟩, _⟩
      refine ⟨?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
      · dsimp only [env1c, env1]; rw [env_insert_ne_re (Ne.symm h07), env_insert_ne_re (Ne.symm h06), env_insert_ne_re (Ne.symm h05), env_insert_ne_re (Ne.symm h02)]; simp
      · dsimp only [env1c, env1]; rw [env_insert_ne_re (Ne.symm h27), env_insert_ne_re (Ne.symm h26), env_insert_ne_re (Ne.symm h25)]; simp
      · dsimp only [env1c]; rw [env_insert_ne_re (Ne.symm h57), env_insert_ne_re (Ne.symm h56)]; simp
      · simp [env1c]
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨h01, h02, h05, h06, h07, _⟩, ⟨h12, h15, h16, h17, _⟩,
        ⟨h25, h26, h27, _⟩, ⟨h56, h57, _⟩, ⟨h67, _⟩, _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [env1c, env1]; rw [env_insert_ne_re (Ne.symm h07), env_insert_ne_re (Ne.symm h06), env_insert_ne_re (Ne.symm h05), env_insert_ne_re (Ne.symm h02), env_insert_ne_re (Ne.symm h01)]; simp
      · intro v1' hv1'; cases hv1'
        dsimp only [env1c, env1]; rw [env_insert_ne_re (Ne.symm h17), env_insert_ne_re (Ne.symm h16), env_insert_ne_re (Ne.symm h15), env_insert_ne_re (Ne.symm h12)]; simp
      · dsimp only [env1c, env1]; rw [env_insert_ne_re (Ne.symm h27), env_insert_ne_re (Ne.symm h26), env_insert_ne_re (Ne.symm h25)]; simp
      · dsimp only [env1c]; rw [env_insert_ne_re (Ne.symm h57), env_insert_ne_re (Ne.symm h56)]; simp
      · simp [env1c]
  rcases harity with rfl | rfl
  · simp only [↓reduceIte] at hbranch
    obtain ⟨b5, b2, id2, v30, hb5, hph5, hbd5, ⟨idElse, htm5⟩, hv30_0, hv30_2, hv30_5, _, hv30_7,
      hb2, hph2, hbd2, htm2, hpred⟩ := hbranch
    have hblks5 : ExecBlocks S I f env1c (some id1) id5 st1 o := by
      rcases hrest1 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'; subst ht'; exact hnext
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
    obtain ⟨bo5, hbody5, hrest5⟩ := hblocks_step_body hb5 hph5 hblks5
    rw [hbd5] at hbody5
    have hcmp5 : stepInst S.ctx I env1c st1 (.base (.cmp .lt (.var v7) (.imm 256 32))) = .ok [.int 1 1] st1 := by
      simp [stepInst, evalOp, henv1c.2.2.2.2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, totalLen, headSize]
    obtain ⟨env5, hbv5, hbody5'⟩ := hbody_inst_ok hbody5 hcmp5
    have hbv5Eq : env5 = env1c.insert v30 (.int 1 1) := bindVals_one_insert hbv5
    subst hbv5Eq
    have hbo5Eq := hbody_nil_eq hbody5'; subst hbo5Eq
    have hblks2 : ExecBlocks S I f (env1c.insert v30 (.int 1 1)) (some id5) id2 st1 o := by
      rcases hrest5 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [htm5] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'; subst ht'; exact hnext
      · rw [htm5] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
      · rw [htm5] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
    obtain ⟨bo2, hbody2, hrest2⟩ := hblocks_step_body hb2 hph2 hblks2
    rw [hbd2] at hbody2; have hbo2Eq := hbody_nil_eq hbody2; subst hbo2Eq
    have hblks4 : ExecBlocks S I f (env1c.insert v30 (.int 1 1)) (some predId) id4 st1 o := by
      rw [hpred]
      rcases hrest2 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [htm2] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
      · rw [htm2] at ht'; simp [stepTerm] at ht'
      · rw [htm2] at ht'; simp [stepTerm] at ht'
    refine ⟨st1, env1c.insert v30 (.int 1 1), hrel1, hobj1, hst1_sz, hst1_hr, hdisjO, hdisjH, hdisjW,
      (by rw [env_insert_ne_re hv30_0]; exact henv1c.1),
      (fun v1 hv1' => by cases hv1 with | inl h => rw [h.2.1] at hv1'; cases hv1' | inr h => exact absurd h.1 (by decide)),
      (by rw [env_insert_ne_re hv30_2]; exact henv1c.2.2.1),
      (by rw [env_insert_ne_re hv30_5]; exact henv1c.2.2.2.1),
      (by rw [env_insert_ne_re hv30_7]; exact henv1c.2.2.2.2),
      hblks4, hapsRet, hdcRet⟩
  · simp only [show (1 = 0) ↔ False from by decide, ↓reduceIte] at hbranch
    obtain ⟨b3, hb3, hph3, hbd3, htm3, hpred⟩ := hbranch
    have hblks3 : ExecBlocks S I f env1c (some id1) id3 st1 o := by
      rcases hrest1 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'; subst ht'; exact hnext
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
      · rw [htm1] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht'
    obtain ⟨bo3, hbody3, hrest3⟩ := hblocks_step_body hb3 hph3 hblks3
    rw [hbd3] at hbody3; have hbo3Eq := hbody_nil_eq hbody3; subst hbo3Eq
    have hblks4 : ExecBlocks S I f env1c (some predId) id4 st1 o := by
      rw [hpred]
      rcases hrest3 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [htm3] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
      · rw [htm3] at ht'; simp [stepTerm] at ht'
      · rw [htm3] at ht'; simp [stepTerm] at ht'
    exact ⟨st1, env1c, hrel1, hobj1, hst1_sz, hst1_hr, hdisjO, hdisjH, hdisjW,
      henv1c.1, henv1c.2.1, henv1c.2.2.1, henv1c.2.2.2.1, henv1c.2.2.2.2, hblks4, hapsRet, hdcRet⟩

/-- U-side `encode_calldata` block `b4` part 1: phi + steps 1..6 (`new_uninit`, `objStore`,
    `ptrU`, `add 4`, `setLenU`, `ptrU`), leaving the tail of `b4.body` ready for part 2. -/
private theorem encodeCalldataU_b4_part1 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b4 : HBlock} {id4 predId arity objBlk c1 : Nat}
    {v0 v2 v5 v7 v12 v13 v14 v16 v19 : Nat} {v1? : Option Nat}
    {inc : List (Fe.Sonatina.Operand × Nat)} {tailStmts : List HStmt}
    {bufS nuU ptrU setLenU : String} {nuN ptrN setLenN : FuncId}
    {selU : Nat} {v0U : Fe.Sonatina.H.Val}
    {G : W} {s : InterpState} {w : World} {st1 : Fe.Sonatina.H.State} {envB4 : HEnv} {o : FOut}
    {restNu : List Frame}
    (harity : arity = 0 ∨ arity = 1)
    (hbufS : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256])
    (hb4 : f.block? id4 = some b4)
    (hph4 : b4.phis = [⟨v12, .int 256, inc⟩])
    (hbd4 : b4.body =
      [⟨[(v13, .struct bufS)], .base (.call nuU [.var v12])⟩,
       ⟨[], .objStore (.struct bufS) (.var v2) (.var v13)⟩,
       ⟨[(v14, .int 256)], .base (.call ptrU [.var v2])⟩,
       ⟨[(v16, .int 256)], .base (.bin .add (.var v14) (.imm 256 4))⟩,
       ⟨[], .base (.call setLenU [.var v2, .var v7])⟩,
       ⟨[(v19, .int 256)], .base (.call ptrU [.var v2])⟩] ++ tailStmts)
    (hphi : inc.find? (·.2 == predId) = some (if arity = 0 then .imm 256 32 else .var v7, predId))
    (hnd : (match v1? with
      | none => [v0, v2, v5, v7, v12, v13, v14, v16, v19]
      | some v1 => [v0, v1, v2, v5, v7, v12, v13, v14, v16, v19]).Nodup)
    (henv0 : envB4[v0]? = some (.int 32 selU))
    (henv1 : ∀ v1, v1? = some v1 → envB4[v1]? = some (.agg [v0U]))
    (henv2 : envB4[v2]? = some (.ptr objBlk 0))
    (henv5 : envB4[v5]? = some (.int 256 (if arity = 0 then 0 else 32)))
    (henv7 : envB4[v7]? = some (.int 256 (4 + if arity = 0 then 0 else 32)))
    (hnuOk : newUninitOk P S.module nuU nuN = true)
    (hptrOk : memBufFieldLoadOk P S.module ptrU ptrN 0 = true)
    (hslOk : setLenOk P S.module setLenU setLenN = true)
    (hrel1 : StRel G s w st1) (hobj1 : ObjBlock st1 objBlk 96) (hobjLt : objBlk < st1.blocks.size)
    (hdisjO : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hdisjH : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hdisjW : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk)
    (hbud : st1.heapReq + align32 (if arity = 0 then 32 else 36) < heapBudget)
    (hc1 : s.cells[c1]? = some none)
    (hc1_noObj : ∀ eo ∈ G.objs, eo.cell ≠ c1)
    (hblks : ExecBlocks S I f envB4 (some predId) id4 st1 o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    let sA : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr w.memory.size, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
    let sM : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr w.memory.size, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
    ∃ (G1 : W) (w1 : World) (st4 : Fe.Sonatina.H.State) (e : HeapEntry) (env4 : HEnv) (bo4 : BOut),
      G ≤ G1 ∧ G1.spent = G.spent + align32 allocLen ∧ G1.objs = G.objs ∧
      e ∈ G1.heap ∧ e.addr = w.memory.size ∧ e.len = allocLen ∧ e.block ≠ objBlk ∧
      StRel G1 sM w1 st4 ∧ ObjBlock st4 objBlk 96 ∧
      st4.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells ∧
      st4.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells ∧
      st4.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells ∧
      env4[v0]? = some (.int 32 selU) ∧
      (∀ v1, v1? = some v1 → env4[v1]? = some (.agg [v0U])) ∧
      env4[v2]? = some (.ptr objBlk 0) ∧
      env4[v5]? = some (.int 256 headSize) ∧
      env4[v16]? = some (.ptr e.block 4) ∧
      env4[v19]? = some (.ptr e.block 0) ∧
      ExecBody S I env4 tailStmts st4 bo4 ∧
      (match bo4 with
       | .cont env₂ st₂ =>
         (∃ d, stepTerm I env₂ st₂ b4.term = .goto d ∧ ExecBlocks S I f env₂ (some id4) d st₂ o) ∨
         (∃ vals, stepTerm I env₂ st₂ b4.term = .ret vals ∧ o = .ret vals st₂) ∨
         (∃ out, stepTerm I env₂ st₂ b4.term = .halt out ∧ o = .halt out)
       | .halt out => o = .halt out) ∧
      ReturnsTo P (specHost regionLen creations) I nuN #[.int allocLen] #[] restNu s w
        (.agg #[.ptr e.addr, .int allocLen, .int allocLen]) s w1 ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sA w1 (.ptr e.addr) sA w1) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r' sA w1 unitValue sM w1) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sM w1 (.ptr e.addr) sM w1) := by
  intro headSize totalLen allocLen sA sM
  have hAllocLt64 : allocLen < 2 ^ 64 := by rcases harity with rfl | rfl <;> decide
  have hAllocLt256 : allocLen < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hTotLeAlloc : totalLen ≤ allocLen := by rcases harity with rfl | rfl <;> decide
  have hnd0 : [v0, v2, v5, v7, v12, v13, v14, v16, v19].Nodup := by
    cases v1? with
    | none => exact hnd
    | some v1 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
      exact ⟨⟨hnd.1.2.1, hnd.1.2.2⟩, hnd.2.2⟩
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd0
  rcases hnd0 with ⟨⟨_, _, _, h0_12, h0_13, h0_14, h0_16, h0_19, _⟩,
    ⟨_, _, h2_12, h2_13, h2_14, h2_16, h2_19, _⟩,
    ⟨_, h5_12, h5_13, h5_14, h5_16, h5_19, _⟩,
    ⟨h7_12, h7_13, h7_14, h7_16, _, _⟩,
    _, _, _, ⟨h16_19, _⟩, _⟩
  obtain ⟨envP, bo4, hphiEval, hbody4, hrest4⟩ := hblocks_step_phis_re hb4 hblks
  simp only [Fe.Sonatina.H.enter, hph4] at hphiEval
  have hphiVal : envP = envB4.insert v12 (.int 256 allocLen) := by
    have hev : evalOp envB4 (if arity = 0 then .imm 256 32 else .var v7) = some (.int 256 allocLen) := by
      rcases harity with rfl | rfl
      · rfl
      · simp [evalOp, henv7, allocLen]
    simp [hphi, hev, bindVals, Fe.Sonatina.H.Val.fitsIn] at hphiEval
    exact hphiEval.2.symm
  subst hphiVal
  rw [hbd4] at hbody4
  let env0 : HEnv := envB4.insert v12 (.int 256 allocLen)
  -- 1. call nuU [v12] -> v13
  have hnuEval : ([.var v12] : List Fe.Sonatina.Operand).mapM (evalOp env0) = some [.int 256 allocLen] := by
    simp [env0, evalOp]
  obtain ⟨oNu, hcallNu, hcontNu⟩ := hbody_call_re hbody4 hnuEval
  obtain ⟨G1, w1, st2, e, hleG1, hG1eq, hkeep2, heAddr, heLen, heBlk, _hhr2, hoNu, hnuRet, hrel2⟩ :=
    Fe.Link2.newUninit_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
      (I := I) (rest := restNu) hnuOk hrel1 hAllocLt64 hbud hcallNu
  subst hoNu
  obtain ⟨env1_, hbvNu, hbody4a⟩ := hcontNu
  have hfitsBuf : Fe.Sonatina.H.Val.fitsIn S.module.structs
      (.agg [.ptr st1.blocks.size 0, .int 256 allocLen, .int 256 allocLen]) (.struct bufS) = true := by
    simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hbufS]
    exact hAllocLt256
  have hbvNuEq : env1_ = env0.insert v13 (.agg [.ptr e.block 0, .int 256 allocLen, .int 256 allocLen]) := by
    rw [heBlk]; exact bindVals_one_insert hbvNu
  subst hbvNuEq
  let env1 : HEnv := env0.insert v13 (.agg [.ptr e.block 0, .int 256 allocLen, .int 256 allocLen])
  have heInG1 : e ∈ G1.heap := by rw [hG1eq]; simp
  have hG1objs : G1.objs = G.objs := by rw [hG1eq]
  have hG1spent : G1.spent = G.spent + align32 allocLen := by rw [hG1eq]
  have heBlkNeObj : e.block ≠ objBlk := by omega
  have hdisjO1 : ∀ eo ∈ G1.objs, eo.block ≠ objBlk := by rw [hG1objs]; exact hdisjO
  have hdisjH1 : ∀ eh ∈ G1.heap, eh.block ≠ objBlk := by
    intro eh heh; rw [hG1eq] at heh; simp only [List.mem_cons] at heh
    cases heh with
    | inl h => rw [h]; exact heBlkNeObj
    | inr h => exact hdisjH eh h
  have hdisjW1 : ∀ b' lo hi, (b', lo, hi) ∈ G1.written → b' ≠ objBlk := by
    rw [hG1eq]; exact hdisjW
  have hobj2 : ObjBlock st2 objBlk 96 := by
    obtain ⟨blk, hblk, h1, h2, h3, h4⟩ := hobj1
    exact ⟨blk, by rw [hkeep2 objBlk hobjLt]; exact hblk, h1, h2, h3, h4⟩
  -- 2. objStore bufS v2 v13 -> st3
  have hhTypeBuf : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.HSection.ctx, hbufS, Fe.Sonatina.H.widths]
  have hszBuf : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = some 96 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.HSection.ctx, hbufS]
  have hrange2 : st2.range (.ptr objBlk 0) 96 = some (.at objBlk 0) := by
    obtain ⟨blk, hblk, _, hblksz, _, _⟩ := hobj2
    simp [Fe.Sonatina.H.State.range, hblk, hblksz]
  have hv2_e1 : env1[v2]? = some (.ptr objBlk 0) := by
    dsimp only [env1, env0]; rw [env_insert_ne_re (Ne.symm h2_13), env_insert_ne_re (Ne.symm h2_12)]; exact henv2
  have hv13_e1 : env1[v13]? = some (.agg [.ptr e.block 0, .int 256 allocLen, .int 256 allocLen]) := by
    simp [env1]
  let st3 := st2.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [.ptr e.block 0, .int 256 allocLen, .int 256 allocLen]).cells
  have hosStep : stepInst S.ctx I env1 st2 (.objStore (.struct bufS) (.var v2) (.var v13)) = .ok [] st3 := by
    have hfitsBuf' : Fe.Sonatina.H.Val.fitsIn S.ctx.structs
        (.agg [.ptr e.block 0, .int 256 allocLen, .int 256 allocLen]) (.struct bufS) = true := by
      rw [heBlk]; exact hfitsBuf
    simp only [stepInst, evalOp, hv2_e1, hv13_e1, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
      hhTypeBuf, hfitsBuf', Bool.and_self, hszBuf, hrange2, st3]
  obtain ⟨env1', hbvOs, hbody4b⟩ := hbody_inst_ok hbody4a hosStep
  have henv1'Eq : env1' = env1 := by simp [bindVals] at hbvOs; exact hbvOs.symm
  subst henv1'Eq
  obtain ⟨hobj3, _hsz3, _hblk3, _hhr3, hc0_3, hc2_3, hwr0_3, hwr2_3⟩ :=
    tempBuf_store3_cells hobj2 (b := e.block) (len0 := allocLen) (cap := allocLen)
  have hrel3 : StRel G1 s w1 st3 := hrel2.writeUnrelated hdisjO1 hdisjH1 hdisjW1
  have hrel3_sA : StRel G1 sA w1 st3 := hrel3.cellsAgree fun eo heo => by
    simp [sA, Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 (by rw [hG1objs] at heo; exact (hc1_noObj eo heo).symm)]
  -- 3. call ptrU [v2] -> v14
  have hld0_3 : st3.load objBlk 0 (.int 256) = some (.ptr e.block 0) := load_ptr0_of_cells_re hc0_3
  have hptr1Eval : ([.var v2] : List Fe.Sonatina.Operand).mapM (evalOp env1) = some [.ptr objBlk 0] := by
    simp [evalOp, hv2_e1]
  obtain ⟨oPtr1, hcallPtr1, hcontPtr1⟩ := hbody_call_re hbody4b hptr1Eval
  have hc1_sA : sA.cells[c1]? = some (some (.agg #[.ptr e.addr, .int allocLen, .int allocLen])) := by
    rw [heAddr]; simp [sA, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hc1).1]
  obtain ⟨hoPtr1, hptrRet1⟩ := memBufFieldLoad_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (fidx := 0) (objBlk := objBlk) (c := c1) (s := sA) (w := w1)
    hptrOk (.inl rfl) hobj3 hwr0_3 hld0_3 hc1_sA rfl hcallPtr1
  subst hoPtr1
  obtain ⟨env2_, hbvPtr1, hbody4c⟩ := hcontPtr1
  have hbvPtr1Eq : env2_ = env1.insert v14 (.ptr e.block 0) := bindVals_one_insert hbvPtr1
  subst hbvPtr1Eq
  let env2 : HEnv := env1.insert v14 (.ptr e.block 0)
  -- 4. add v14 4 -> v16
  have hadd4Step : stepInst S.ctx I env2 st3 (.base (.bin .add (.var v14) (.imm 256 4))) = .ok [.ptr e.block 4] st3 := by
    simp [stepInst, evalOp, env2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.H.ptrBin, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits]
  obtain ⟨env3_, hbvAdd4, hbody4d⟩ := hbody_inst_ok hbody4c hadd4Step
  have hbvAdd4Eq : env3_ = env2.insert v16 (.ptr e.block 4) := bindVals_one_insert hbvAdd4
  subst hbvAdd4Eq
  let env3 : HEnv := env2.insert v16 (.ptr e.block 4)
  -- 5. call setLenU [v2, v7] -> st4
  have hv2_e3 : env3[v2]? = some (.ptr objBlk 0) := by
    dsimp only [env3, env2]; rw [env_insert_ne_re (Ne.symm h2_16), env_insert_ne_re (Ne.symm h2_14)]; exact hv2_e1
  have hv7_e3 : env3[v7]? = some (.int 256 totalLen) := by
    dsimp only [env3, env2, env1, env0]
    rw [env_insert_ne_re (Ne.symm h7_16), env_insert_ne_re (Ne.symm h7_14), env_insert_ne_re (Ne.symm h7_13), env_insert_ne_re (Ne.symm h7_12)]
    exact henv7
  have hslEval : ([.var v2, .var v7] : List Fe.Sonatina.Operand).mapM (evalOp env3) =
      some [.ptr objBlk 0, .int 256 totalLen] := by simp [evalOp, hv2_e3, hv7_e3]
  obtain ⟨oSl, hcallSl, hcontSl⟩ := hbody_call_re hbody4d hslEval
  have hld2_3 : st3.load objBlk 64 (.int 256) = some (.int 256 allocLen) := load_int_of_cells_re hAllocLt256 hc2_3
  have hslS := fun r' => setLen_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (rest := r') (objBlk := objBlk) (cid := c1) (newLen := totalLen) (cap := allocLen)
    (ptrVal := .ptr e.addr) (oldLenVal := .int allocLen)
    hslOk hrel3_sA hobj3 hdisjO1 hdisjH1 hdisjW1 hwr2_3 hld2_3 hTotLeAlloc hAllocLt256 hc1_sA hcallSl
  let st4 := st3.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 totalLen).cells
  have hoSlEq : oSl = .ret [] st4 := (hslS []).1
  have hobj4 : ObjBlock st4 objBlk 96 := (hslS []).2.1
  have hrel4_sA : StRel G1 sA w1 st4 := (hslS []).2.2.2.2.2
  have hrel4_sM : StRel G1 sM w1 st4 := hrel4_sA.cellsAgree fun eo heo => by
    simp [sA, sM, Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 (by rw [hG1objs] at heo; exact (hc1_noObj eo heo).symm)]
  have hslRet : ∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r' sA w1 unitValue sM w1 := by
    intro r'
    have h := (hslS r').2.2.2.2.1
    have hsEq : { sA with cells := sA.cells.set c1 (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1_sA).1 } = sM := by
      simp only [sA, sM, heAddr]; congr 1
      apply Array.ext (by simp)
      intro k hk _
      by_cases hkc : k = c1
      · subst hkc; simp
      · simp
    rwa [hsEq] at h
  subst hoSlEq
  obtain ⟨env3', hbvSl, hbody4e⟩ := hcontSl
  have henv3'Eq : env3' = env3 := by simp [bindVals] at hbvSl; exact hbvSl.symm
  subst henv3'Eq
  obtain ⟨hc0_4, hc1_4, hc2_4⟩ := tempBuf_setLen_cells hobj3 hc0_3 hc2_3 (newLen := totalLen)
  -- 6. call ptrU [v2] -> v19
  have hwr0_4 : (st4.cellsAt objBlk 0 32).all MByte.written = true := by
    rw [hc0_4]; simp [Fe.Sonatina.H.Val.cells, List.all_map, Fe.Sonatina.H.MByte.written]
  have hld0_4 : st4.load objBlk 0 (.int 256) = some (.ptr e.block 0) := load_ptr0_of_cells_re hc0_4
  have hptr2Eval : ([.var v2] : List Fe.Sonatina.Operand).mapM (evalOp env3) = some [.ptr objBlk 0] := by
    simp [evalOp, hv2_e3]
  obtain ⟨oPtr2, hcallPtr2, hcontPtr2⟩ := hbody_call_re hbody4e hptr2Eval
  have hc1_sM : sM.cells[c1]? = some (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) := by
    rw [heAddr]; simp [sM, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hc1).1]
  obtain ⟨hoPtr2, hptrRet2⟩ := memBufFieldLoad_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (fidx := 0) (objBlk := objBlk) (c := c1) (s := sM) (w := w1)
    hptrOk (.inl rfl) hobj4 hwr0_4 hld0_4 hc1_sM rfl hcallPtr2
  subst hoPtr2
  obtain ⟨env4_, hbvPtr2, hbody4f⟩ := hcontPtr2
  have hbvPtr2Eq : env4_ = env3.insert v19 (.ptr e.block 0) := bindVals_one_insert hbvPtr2
  subst hbvPtr2Eq
  let env4 : HEnv := env3.insert v19 (.ptr e.block 0)
  have hv0_e4 : env4[v0]? = some (.int 32 selU) := by
    dsimp only [env4, env3, env2, env1, env0]
    rw [env_insert_ne_re (Ne.symm h0_19), env_insert_ne_re (Ne.symm h0_16), env_insert_ne_re (Ne.symm h0_14),
      env_insert_ne_re (Ne.symm h0_13), env_insert_ne_re (Ne.symm h0_12)]
    exact henv0
  have hv1_e4 : ∀ v1, v1? = some v1 → env4[v1]? = some (.agg [v0U]) := by
    intro v1 hv1s; subst hv1s
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨_, ⟨_, _, _, h1_12, h1_13, h1_14, h1_16, h1_19, _⟩, _⟩
    dsimp only [env4, env3, env2, env1, env0]
    rw [env_insert_ne_re (Ne.symm h1_19), env_insert_ne_re (Ne.symm h1_16), env_insert_ne_re (Ne.symm h1_14),
      env_insert_ne_re (Ne.symm h1_13), env_insert_ne_re (Ne.symm h1_12)]
    exact henv1 v1 rfl
  have hv2_e4 : env4[v2]? = some (.ptr objBlk 0) := by
    dsimp only [env4]; rw [env_insert_ne_re (Ne.symm h2_19)]; exact hv2_e3
  have hv5_e4 : env4[v5]? = some (.int 256 headSize) := by
    dsimp only [env4, env3, env2, env1, env0]
    rw [env_insert_ne_re (Ne.symm h5_19), env_insert_ne_re (Ne.symm h5_16), env_insert_ne_re (Ne.symm h5_14),
      env_insert_ne_re (Ne.symm h5_13), env_insert_ne_re (Ne.symm h5_12)]
    exact henv5
  have hv16_e4 : env4[v16]? = some (.ptr e.block 4) := by
    dsimp only [env4, env3]; rw [env_insert_ne_re (Ne.symm h16_19)]; simp
  have hv19_e4 : env4[v19]? = some (.ptr e.block 0) := by simp [env4]
  exact ⟨G1, w1, st4, e, env4, bo4, hleG1, hG1spent, hG1objs, heInG1, heAddr, heLen, heBlkNeObj,
    hrel4_sM, hobj4, hc0_4, hc1_4, hc2_4, hv0_e4, hv1_e4, hv2_e4, hv5_e4, hv16_e4, hv19_e4,
    hbody4f, hrest4, hnuRet, hptrRet1, hslRet, hptrRet2⟩

/-- U-side `encode_calldata` block `b4` part 2: steps 7..13 (`zext`, `shl`, `mstore`, `dcU`,
    `zbU`, `frpU`, `call encU`) and continuation `hcontFin` to `objLoad` + `ret`. -/
private theorem encodeCalldataU_b4_part2 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b4 : HBlock} {id4 arity selU objBlk c2 : Nat}
    {v0 v2 v5 v16 v19 v21 v23 v25 v26 v28 : Nat} {v1? : Option Nat}
    {encArgsU : List Fe.Sonatina.Operand}
    {bufS dcU zbU frpU encU : String} {dcN zbN frpN : FuncId} {tyFrpU : Fe.Sonatina.Ty}
    {v0U : Fe.Sonatina.H.Val}
    {G1 : W} {sM : InterpState} {w1 : World} {st4 : Fe.Sonatina.H.State} {env4 : HEnv} {e : HeapEntry}
    {bo4 : BOut} {o : FOut}
    (harity : arity = 0 ∨ arity = 1) (hselLt : selU < 2 ^ 32)
    (hbufS : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256])
    (htm4 : b4.term = .base (.ret [.var v28]))
    (hencArgs : (arity = 0 ∧ v1? = none ∧ encArgsU = [.var v26]) ∨
                (arity = 1 ∧ ∃ v1, v1? = some v1 ∧ encArgsU = [.var v1, .var v26]))
    (hnd : (match v1? with
      | none => [v2, v5, v16, v19, v21, v23, v25, v26, v28]
      | some v1 => [v1, v2, v5, v16, v19, v21, v23, v25, v26, v28]).Nodup)
    (hv0_e4 : env4[v0]? = some (.int 32 selU))
    (hv1_e4 : ∀ v1, v1? = some v1 → env4[v1]? = some (.agg [v0U]))
    (hv2_e4 : env4[v2]? = some (.ptr objBlk 0))
    (hv5_e4 : env4[v5]? = some (.int 256 (if arity = 0 then 0 else 32)))
    (hv16_e4 : env4[v16]? = some (.ptr e.block 4))
    (hv19_e4 : env4[v19]? = some (.ptr e.block 0))
    (hdcOk : downcastUncheckedOk P S.module dcU dcN = true)
    (hzbOk : zeroBytesOk P S.module zbU zbN = true)
    (hfrpOk : abiFrameFromRawPartsOk P S.module frpU frpN = true)
    (hrel4 : StRel G1 sM w1 st4) (hobj4 : ObjBlock st4 objBlk 96)
    (heInG1 : e ∈ G1.heap) (heLen : e.len = if arity = 0 then 32 else 36) (heBlkNeObj : e.block ≠ objBlk)
    (hc0_4 : st4.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells)
    (hc1_4 : st4.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 (4 + if arity = 0 then 0 else 32)).cells)
    (hc2_4 : st4.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 (if arity = 0 then 32 else 36)).cells)
    (hc2M : sM.cells[c2]? = some none)
    (hc2_noObj : ∀ eo ∈ G1.objs, eo.cell ≠ c2)
    (hbody4f : ExecBody S I env4
      [⟨[(v21, .int 256)], .base (.cast .zext (.var v0) (.int 256))⟩,
       ⟨[(v23, .int 256)], .base (.bin .shl (.imm 256 224) (.var v21))⟩,
       ⟨[], .base (.mstore (.var v19) (.var v23) (.int 256))⟩,
       ⟨[(v25, .int 256)], .base (.call dcU [.var v5])⟩,
       ⟨[], .base (.call zbU [.var v16, .var v25])⟩,
       ⟨[(v26, tyFrpU)], .base (.call frpU [.var v16, .var v5])⟩,
       ⟨[], .base (.call encU encArgsU)⟩,
       ⟨[(v28, .struct bufS)], .objLoad (.struct bufS) (.var v2)⟩]
      st4 bo4)
    (hrest4 : match bo4 with
      | .cont env₂ st₂ =>
        (∃ d, stepTerm I env₂ st₂ b4.term = .goto d ∧ ExecBlocks S I f env₂ (some id4) d st₂ o) ∨
        (∃ vals, stepTerm I env₂ st₂ b4.term = .ret vals ∧ o = .ret vals st₂) ∨
        (∃ out, stepTerm I env₂ st₂ b4.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    let w2 : World := { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 }
    let sP : InterpState := { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (e.addr + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 }
    ∃ (G3 : W) (w3 : World) (st5 : Fe.Sonatina.H.State) (oEnc : FOut),
      G1 ≤ G3 ∧ G3.spent = G1.spent ∧ G3.objs = G1.objs ∧ G3.heap = G1.heap ∧
      e.addr + 4 < 2 ^ 256 ∧ e.addr < UInt256.size ∧
      (∀ i < totalLen, Written G3 e.block i) ∧
      StRel G3 sP w3 st5 ∧ ObjBlock st5 objBlk 96 ∧
      st5.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells ∧
      st5.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells ∧
      st5.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells ∧
      ExecFunc S I encU
        (if arity = 0 then [.agg [.ptr e.block 4, .int 256 0]]
         else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) st5 oEnc ∧
      (∀ st6, oEnc = .ret [] st6 →
        ObjBlock st6 objBlk 96 →
        st6.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells →
        st6.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells →
        st6.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells →
        o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st6) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' sM w2 (.int headSize) sM w2) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I zbN #[.ptr (e.addr + 4), .int headSize] #[] r' sM w2 unitValue sM w3) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I frpN #[.ptr (e.addr + 4), .int headSize] #[] r' sM w3
        (.agg #[.ptr (e.addr + 4), .int headSize]) sM w3) := by
  intro headSize totalLen allocLen w2 sP
  have hHeadLt : headSize < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hTotLt256 : totalLen < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hAllocLt256 : allocLen < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hTotLeAlloc : totalLen ≤ allocLen := by rcases harity with rfl | rfl <;> decide
  have hnd0 : [v2, v5, v16, v19, v21, v23, v25, v26, v28].Nodup := by
    cases v1? with
    | none => exact hnd
    | some v1 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
      exact hnd.2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd0
  rcases hnd0 with ⟨⟨_, _, _, h2_21, h2_23, h2_25, h2_26, _⟩,
    ⟨_, _, h5_21, h5_23, h5_25, _, _⟩,
    ⟨_, h16_21, h16_23, h16_25, _, _⟩,
    ⟨h19_21, h19_23, _, _, _⟩, _, _, _, _, _⟩
  -- 7. zext v0 -> v21
  have hzextStep : stepInst S.ctx I env4 st4 (.base (.cast .zext (.var v0) (.int 256))) = .ok [.int 256 selU] st4 := by
    simp [stepInst, evalOp, hv0_e4, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.castVal, Fe.Sonatina.Ty.bits,
      Fe.Sonatina.H.Ty.value, Fe.Sonatina.H.widths, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
      Fe.Sonatina.CastOp.eval, Fe.Sonatina.wrap]
    omega
  obtain ⟨env5_, hbvZext, hbody4g⟩ := hbody_inst_ok hbody4f hzextStep
  have hbvZextEq : env5_ = env4.insert v21 (.int 256 selU) := bindVals_one_insert hbvZext
  subst hbvZextEq
  let env5 : HEnv := env4.insert v21 (.int 256 selU)
  -- 8. shl 224 v21 -> v23
  have hselShlLt : selU * 2 ^ 224 < 2 ^ 256 := by
    have : selU * 2 ^ 224 < 2 ^ 32 * 2 ^ 224 := Nat.mul_lt_mul_of_pos_right hselLt (by positivity)
    omega
  have hv21_e5 : env5[v21]? = some (.int 256 selU) := by simp [env5]
  have hshlStep : stepInst S.ctx I env5 st4 (.base (.bin .shl (.imm 256 224) (.var v21))) =
      .ok [.int 256 (selU * 2 ^ 224)] st4 := by
    simp [stepInst, evalOp, hv21_e5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, Nat.shiftLeft_eq]
    omega
  obtain ⟨env6_, hbvShl, hbody4h⟩ := hbody_inst_ok hbody4g hshlStep
  have hbvShlEq : env6_ = env5.insert v23 (.int 256 (selU * 2 ^ 224)) := bindVals_one_insert hbvShl
  subst hbvShlEq
  let env6 : HEnv := env5.insert v23 (.int 256 (selU * 2 ^ 224))
  -- 9. mstore v19 v23 -> G2, w2, st4m
  have hfit32 : 0 + 32 ≤ e.len := by rw [heLen]; rcases harity with rfl | rfl <;> decide
  obtain ⟨hrangeMs, haddr32Le, haddrLt, hleG2, hrelMs, hwrMs⟩ :=
    hrel4.mstoreWord heInG1 rfl hfit32 hselShlLt
  let st4m := st4.write (.at e.block 0) (Fe.Sonatina.H.Val.int 256 (selU * 2 ^ 224)).cells
  let G2 : W := { G1 with written := (e.block, 0, 0 + 32) :: G1.written }
  have haddr4Lt : e.addr + 4 < 2 ^ 256 := by
    have hU : UInt256.size = 2 ^ 256 := by decide
    have hmem : e.addr + 0 + 32 ≤ w1.memory.size := haddr32Le
    have hlt := hrel4.heap.memLt
    omega
  have hv19_e6 : env6[v19]? = some (.ptr e.block 0) := by
    dsimp only [env6, env5]; rw [env_insert_ne_re (Ne.symm h19_23), env_insert_ne_re (Ne.symm h19_21)]; exact hv19_e4
  have hv23_e6 : env6[v23]? = some (.int 256 (selU * 2 ^ 224)) := by simp [env6]
  have hmsStep : stepInst S.ctx I env6 st4 (.base (.mstore (.var v19) (.var v23) (.int 256))) = .ok [] st4m := by
    simp [stepInst, evalOp, hv19_e6, hv23_e6, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.value,
      Fe.Sonatina.H.widths, Fe.Sonatina.H.Val.fits, hrangeMs, st4m]
    exact hselShlLt
  obtain ⟨env6', hbvMs, hbody4i⟩ := hbody_inst_ok hbody4h hmsStep
  have henv6'Eq : env6' = env6 := by simp [bindVals] at hbvMs; exact hbvMs.symm
  subst henv6'Eq
  have hblk4m_obj : st4m.blocks[objBlk]? = st4.blocks[objBlk]? := by
    rw [Fe.Sonatina.H.write_blocks_get?]; cases st4.blocks[objBlk]? <;> simp [heBlkNeObj.symm]
  have hobj4m : ObjBlock st4m objBlk 96 := by
    obtain ⟨blk, hblk, h1, h2, h3, h4⟩ := hobj4; exact ⟨blk, by rw [hblk4m_obj]; exact hblk, h1, h2, h3, h4⟩
  have hobjLt4m : objBlk < st4m.blocks.size := by
    obtain ⟨blk, hblk, _⟩ := hobj4m; exact (Array.getElem?_eq_some_iff.mp hblk).1
  have hcells4m : ∀ o' n', st4m.cellsAt objBlk o' n' = st4.cellsAt objBlk o' n' := fun o' n' => by
    simp [Fe.Sonatina.H.State.cellsAt, hblk4m_obj]
  -- 10. call dcU [v5] -> v25
  have hv5_e6 : env6[v5]? = some (.int 256 headSize) := by
    dsimp only [env6, env5]; rw [env_insert_ne_re (Ne.symm h5_23), env_insert_ne_re (Ne.symm h5_21)]; exact hv5_e4
  have hdc2Eval : ([.var v5] : List Fe.Sonatina.Operand).mapM (evalOp env6) = some [.int 256 headSize] := by
    simp [evalOp, hv5_e6]
  obtain ⟨oDc2, hcallDc2, hcontDc2⟩ := hbody_call_re hbody4i hdc2Eval
  have hdc2S := fun r' => downcastUnchecked_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (rest := r') (s := sM) (w := w2) hdcOk hHeadLt hcallDc2
  have hoDc2Eq : oDc2 = .ret [.int 256 headSize] st4m := (hdc2S []).1
  have hdc2Ret : ∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' sM w2 (.int headSize) sM w2 :=
    fun r' => (hdc2S r').2
  subst hoDc2Eq
  obtain ⟨env7_, hbvDc2, hbody4j⟩ := hcontDc2
  have hbvDc2Eq : env7_ = env6.insert v25 (.int 256 headSize) := bindVals_one_insert hbvDc2
  subst hbvDc2Eq
  let env7 : HEnv := env6.insert v25 (.int 256 headSize)
  -- 11. call zbU [v16, v25] -> G3, w3, st5
  have hv16_e7 : env7[v16]? = some (.ptr e.block 4) := by
    dsimp only [env7, env6, env5]
    rw [env_insert_ne_re (Ne.symm h16_25), env_insert_ne_re (Ne.symm h16_23), env_insert_ne_re (Ne.symm h16_21)]
    exact hv16_e4
  have hzbEval : ([.var v16, .var v25] : List Fe.Sonatina.Operand).mapM (evalOp env7) =
      some [.ptr e.block 4, .int 256 headSize] := by simp [evalOp, hv16_e7, env7]
  obtain ⟨oZb, hcallZb, hcontZb⟩ := hbody_call_re hbody4j hzbEval
  have hfitZb : 4 + headSize ≤ e.len := by rw [heLen]; exact hTotLeAlloc
  have hheadCases : headSize = 0 ∨ headSize = 32 := by rcases harity with rfl | rfl <;> simp [headSize]
  obtain ⟨G3, w3, st5, hoZb, hleG3, hspG3, hobjsG3, hheapG3, hkeep5, _hsz5, _hhr5, hrel5, hwrZb, hzbRet⟩ :=
    zeroBytesAt_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
      (I := I) hzbOk hrelMs heInG1 rfl hfitZb hheadCases hcallZb
  subst hoZb
  obtain ⟨env7', hbvZb, hbody4k⟩ := hcontZb
  have henv7'Eq : env7' = env7 := by simp [bindVals] at hbvZb; exact hbvZb.symm
  subst henv7'Eq
  -- 12. call frpU [v16, v5] -> v26
  have hv5_e7 : env7[v5]? = some (.int 256 headSize) := by
    dsimp only [env7]; rw [env_insert_ne_re (Ne.symm h5_25)]; exact hv5_e6
  have hfrpEval : ([.var v16, .var v5] : List Fe.Sonatina.Operand).mapM (evalOp env7) =
      some [.ptr e.block 4, .int 256 headSize] := by simp [evalOp, hv16_e7, hv5_e7]
  obtain ⟨oFrp, hcallFrp, hcontFrp⟩ := hbody_call_re hbody4k hfrpEval
  have hfrpS := fun r' => abiFrameFromRawParts_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (rest := r') (s := sM) (w := w3) (addrN := e.addr + 4) hfrpOk hcallFrp
  have hoFrpEq : oFrp = .ret [.agg [.ptr e.block 4, .int 256 headSize]] st5 := (hfrpS []).1
  have hfrpRet : ∀ r', ReturnsTo P (specHost regionLen creations) I frpN #[.ptr (e.addr + 4), .int headSize] #[] r' sM w3
      (.agg #[.ptr (e.addr + 4), .int headSize]) sM w3 := fun r' => (hfrpS r').2
  subst hoFrpEq
  obtain ⟨env8_, hbvFrp, hbody4l⟩ := hcontFrp
  have hbvFrpEq : env8_ = env7.insert v26 (.agg [.ptr e.block 4, .int 256 headSize]) := bindVals_one_insert hbvFrp
  subst hbvFrpEq
  let env8 : HEnv := env7.insert v26 (.agg [.ptr e.block 4, .int 256 headSize])
  -- 13. call encU encArgsU
  have hencEval : encArgsU.mapM (evalOp env8) =
      some (if arity = 0 then [.agg [.ptr e.block 4, .int 256 0]]
            else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) := by
    rcases hencArgs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, v1, hv1s, rfl⟩
    · simp [evalOp, env8, headSize]
    · subst hv1s
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨_, _, _, _, h1_21, h1_23, h1_25, h1_26, _⟩, _⟩
      have hv1_e8 : env8[v1]? = some (.agg [v0U]) := by
        dsimp only [env8, env7, env6, env5]
        rw [env_insert_ne_re (Ne.symm h1_26), env_insert_ne_re (Ne.symm h1_25),
          env_insert_ne_re (Ne.symm h1_23), env_insert_ne_re (Ne.symm h1_21)]
        exact hv1_e4 v1 rfl
      have hv26_e8 : env8[v26]? = some (.agg [.ptr e.block 4, .int 256 32]) := by simp [env8, headSize]
      simp [evalOp, hv1_e8, hv26_e8]
  obtain ⟨oEnc, hcallEnc, hcontEnc⟩ := hbody_call_re hbody4l hencEval
  have hv2_e8 : env8[v2]? = some (.ptr objBlk 0) := by
    dsimp only [env8, env7, env6, env5]
    rw [env_insert_ne_re (Ne.symm h2_26), env_insert_ne_re (Ne.symm h2_25),
      env_insert_ne_re (Ne.symm h2_23), env_insert_ne_re (Ne.symm h2_21)]
    exact hv2_e4
  have hblk5_obj : st5.blocks[objBlk]? = st4m.blocks[objBlk]? := hkeep5 objBlk hobjLt4m heBlkNeObj.symm
  have hobj5 : ObjBlock st5 objBlk 96 := by
    obtain ⟨blk, hblk, h1, h2, h3, h4⟩ := hobj4m; exact ⟨blk, by rw [hblk5_obj]; exact hblk, h1, h2, h3, h4⟩
  have hcells5 : ∀ o' n', st5.cellsAt objBlk o' n' = st4.cellsAt objBlk o' n' := fun o' n' => by
    rw [← hcells4m o' n']; simp [Fe.Sonatina.H.State.cellsAt, hblk5_obj]
  have hrel5_sP : StRel G3 sP w3 st5 := hrel5.cellsAgree fun eo heo => by
    simp [sP, Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc2M).1 (by rw [hobjsG3] at heo; exact (hc2_noObj eo heo).symm)]
  have hwrAll : ∀ i < totalLen, Written G3 e.block i := by
    intro i hi
    by_cases h4 : i < 4
    · have hw2 : Written G2 e.block i := by simpa using hwrMs i (by omega)
      obtain ⟨lo, hi, hm, h1, h2⟩ := hw2; exact ⟨lo, hi, hleG3.2.2.1 _ hm, h1, h2⟩
    · have : i - 4 < headSize := by omega
      have h := hwrZb (i - 4) this
      simpa [show 4 + (i - 4) = i by omega] using h
  have hcontFin : ∀ st6, oEnc = .ret [] st6 →
      ObjBlock st6 objBlk 96 →
      st6.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells →
      st6.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells →
      st6.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells →
      o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st6 := by
    intro st6 hoEnc hobj6 hc0_6 hc1_6 hc2_6
    subst hoEnc
    obtain ⟨env8', hbvEnc, hbody4m⟩ := hcontEnc
    have henv8'Eq : env8' = env8 := by simp [bindVals] at hbvEnc; exact hbvEnc.symm
    subst henv8'Eq
    have hldStep := tempBuf_objLoad_step (S := S) (I := I) hobj6 hbufS hv2_e8 hc0_6 hc1_6 hc2_6 hTotLt256 hAllocLt256
    obtain ⟨env9_, hbvLd, hbody4n⟩ := hbody_inst_ok hbody4m hldStep
    have hbvLdEq : env9_ = env8.insert v28 (.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]) :=
      bindVals_one_insert hbvLd
    subst hbvLdEq
    have hbo4Eq := hbody_nil_eq hbody4n; subst hbo4Eq
    rcases hrest4 with ⟨_, ht', _⟩ | ⟨_, ht', ho⟩ | ⟨_, ht', _⟩
    · rw [htm4] at ht'; simp [stepTerm, evalOp] at ht'
    · rw [htm4] at ht'; simp [stepTerm, evalOp] at ht'; subst ht'; exact ho
    · rw [htm4] at ht'; simp [stepTerm, evalOp] at ht'
  exact ⟨G3, w3, st5, oEnc, W.le_trans hleG2 hleG3, hspG3, hobjsG3, hheapG3, haddr4Lt, haddrLt, hwrAll,
    hrel5_sP, hobj5, by rw [hcells5]; exact hc0_4, by rw [hcells5]; exact hc1_4, by rw [hcells5]; exact hc2_4,
    hcallEnc, hcontFin, hdc2Ret, hzbRet, hfrpRet⟩

/-- Tiny helper: extract `(nBodyOf P gN).isSome = true` from `bodyOf P gN = some b`. -/
private theorem isSome_of_bodyOf {P : Program} {gN : FuncId} {b : Body} (h : bodyOf P gN = some b) :
    (nBodyOf P gN).isSome = true := by
  unfold bodyOf at h; rw [h]; rfl

private theorem errAbiPayloadSizeOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId} {arity : Nat}
    (h : errAbiPayloadSizeOk P U gU gN arity = true) : (nBodyOf P gN).isSome = true := by
  unfold errAbiPayloadSizeOk at h
  cases arity with
  | zero =>
    cases hb : bodyOf P gN with
    | none => simp [hb] at h
    | some b => exact isSome_of_bodyOf hb
  | succ n =>
    cases n with
    | zero =>
      cases hb : bodyOf P gN with
      | none => simp [hb] at h
      | some b => exact isSome_of_bodyOf hb
    | succ _ => cases h

private theorem downcastUncheckedOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (h : downcastUncheckedOk P U gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold downcastUncheckedOk at h
  cases hb : nBodyOf P gN with
  | none => simp [hb] at h
  | some b => simp

private theorem newUninitOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (h : Fe.Link2.newUninitOk P U gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold Fe.Link2.newUninitOk at h
  cases hb : nBodyOf P gN with
  | none => cases hu : U.func? gU <;> simp [hb, hu] at h
  | some b => simp

private theorem memBufFieldLoadOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId} {fidx : Nat}
    (h : memBufFieldLoadOk P U gU gN fidx = true) : (nBodyOf P gN).isSome = true := by
  unfold memBufFieldLoadOk at h
  simp only [Bool.and_eq_true] at h
  have hn := h.2; unfold sliceFieldLoadNOk at hn
  cases hb : nBodyOf P gN with
  | none => simp [hb] at hn
  | some b => simp

private theorem setLenOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (h : setLenOk P U gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold setLenOk at h
  cases hb : bodyOf P gN with
  | none => simp [hb] at h
  | some b => exact isSome_of_bodyOf hb

private theorem zeroBytesOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (h : zeroBytesOk P U gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold zeroBytesOk at h
  cases hb : bodyOf P gN with
  | none => cases hu : U.func? gU <;> simp [hb] at h
  | some b => exact isSome_of_bodyOf hb

private theorem abiFrameFromRawPartsOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId}
    (h : abiFrameFromRawPartsOk P U gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold abiFrameFromRawPartsOk at h
  cases hb : bodyOf P gN with
  | none => cases hu : uSingleBlock? U gU <;> simp [hb, hu] at h
  | some b => exact isSome_of_bodyOf hb

private theorem errEncodeOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId} {arity : Nat}
    (h : errEncodeOk P U gU gN arity = true) : (nBodyOf P gN).isSome = true := by
  unfold errEncodeOk at h
  cases arity with
  | zero =>
    simp only [Bool.and_eq_true] at h
    have hn := h.2
    cases hb : bodyOf P gN with
    | none => simp [hb] at hn
    | some b => exact isSome_of_bodyOf hb
  | succ n =>
    cases n with
    | zero =>
      cases hb : bodyOf P gN with
      | none => simp [hb] at h
      | some b => exact isSome_of_bodyOf hb
    | succ _ => cases h

/-- Helper: extract cell bound `e.cell < s.cells.size` from `ObjRel`. -/
private theorem objRel_cell_lt {G : W} {s : InterpState} {st : Fe.Sonatina.H.State}
    (h : ObjRel G s st) {eo : ObjEntry} (heo : eo ∈ G.objs) : eo.cell < s.cells.size := by
  obtain ⟨_, hx, _⟩ := h.cell eo heo
  exact (Array.getElem?_eq_some_iff.mp hx).1

/-- Bridge lemma unpacking `ecU_b01` and running `encodeCalldataU_b0_to_b4`. -/
private theorem ecU_b01_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {f : HFunc} {arity selU cErr : Nat}
    {v0 v2 v5 v6 v7 id4 predId b0id : Nat} {v1? : Option Nat}
    {bufS apsU dcU : String} {apsN dcN : FuncId}
    {errArgU : List Fe.Sonatina.H.Val} {errValN v0N : Value} {v0U : Fe.Sonatina.H.Val}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    (hfU : S.module.func? gU = some f)
    (h01 : ecU_b01 S.module f arity = some (v0, v1?, v2, v5, v6, v7, id4, predId, b0id, bufS, apsU, dcU))
    (harity : arity = 0 ∨ arity = 1)
    (herrU : (arity = 0 ∧ errArgU = []) ∨ (arity = 1 ∧ errArgU = [.agg [v0U]]))
    (herrN : (arity = 0 ∧ s.cells[cErr]? = some (some errValN)) ∨
             (arity = 1 ∧ s.cells[cErr]? = some (some (.agg #[v0N]))))
    (hapsOk : errAbiPayloadSizeOk P S.module apsU apsN arity = true)
    (hdcOk : downcastUncheckedOk P S.module dcU dcN = true)
    (hrel : StRel G s w st)
    (hrun : ExecFunc S I gU (.int 32 selU :: errArgU) st o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let objBlk := st.blocks.size
    S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256] ∧
    ((arity = 0 ∧ v1? = none) ∨ (arity = 1 ∧ ∃ v1, v1? = some v1)) ∧
    ∃ (st1 : Fe.Sonatina.H.State) (envB4 : HEnv),
      StRel G s w st1 ∧ ObjBlock st1 objBlk 96 ∧
      st1.blocks.size = st.blocks.size + 1 ∧ st1.heapReq = st.heapReq ∧
      (∀ e ∈ G.objs, e.block ≠ objBlk) ∧
      (∀ e ∈ G.heap, e.block ≠ objBlk) ∧
      (∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk) ∧
      envB4[v0]? = some (.int 32 selU) ∧
      (∀ v1, v1? = some v1 → envB4[v1]? = some (.agg [v0U])) ∧
      envB4[v2]? = some (.ptr objBlk 0) ∧
      envB4[v5]? = some (.int 256 headSize) ∧
      envB4[v7]? = some (.int 256 totalLen) ∧
      ExecBlocks S I f envB4 (some predId) id4 st1 o ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell cErr [])] #[] r' s w (.int headSize) s w) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' s w (.int headSize) s w) := by
  intro headSize totalLen objBlk
  unfold ecU_b01 at h01
  cases hu : ecU_params f arity with
  | none => cases hhead : f.blocks.head? <;> simp [hu, hhead] at h01
  | some p =>
  rcases p with ⟨v0', v1?'⟩
  cases hhead : f.blocks.head? with
  | none => simp [hu, hhead] at h01
  | some b0 =>
  rw [hu, hhead] at h01; dsimp only at h01
  have hparamsU' : (arity = 0 ∧ f.params = [(v0', .int 32)] ∧ v1?' = none) ∨
      (arity = 1 ∧ ∃ sn1 v1, f.params = [(v0', .int 32), (v1, .struct sn1)] ∧ v1?' = some v1) := by
    unfold ecU_params at hu
    rcases harity with rfl | rfl
    · cases hfp : f.params with
      | nil => simp [hfp] at hu
      | cons p0 ps =>
        rcases p0 with ⟨p0v, p0t⟩
        cases p0t <;> cases ps <;> try (simp [hfp] at hu)
        rename_i w0
        by_cases hw : w0 = 32
        · subst hw; simp at hu; rcases hu with ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        · simp [hw] at hu
    · cases hfp : f.params with
      | nil => simp [hfp] at hu
      | cons p0 ps =>
        rcases p0 with ⟨p0v, p0t⟩
        cases p0t <;> cases ps <;> try (simp [hfp] at hu)
        rename_i w0 p1 ps1; rcases p1 with ⟨p1v, p1t⟩
        cases p1t <;> cases ps1 <;> try (simp at hu)
        rename_i sn1
        by_cases hw : w0 = 32
        · subst hw; simp at hu; rcases hu with ⟨rfl, rfl⟩; exact .inr ⟨rfl, sn1, p1v, rfl, rfl⟩
        · simp [hw] at hu
  split at h01; · cases h01
  rename_i hph0n
  have hph0 : b0.phis = [] := by
    have : b0.phis.isEmpty = true := by
      cases h : b0.phis.isEmpty
      · exfalso; exact hph0n (by simp [h])
      · rfl
    exact List.isEmpty_iff.mp this
  split at h01; swap; · cases h01
  rename_i v2' bufS' bufS'' id1 hbd0 htm0
  split at h01; · cases h01
  rename_i hbufCond
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbufCond
  obtain ⟨hbufEq, hbufS⟩ := hbufCond; subst bufS''
  cases hb1 : f.block? id1 with
  | none => simp [hb1] at h01
  | some b1 =>
  rw [hb1] at h01; dsimp only at h01
  split at h01; · cases h01
  rename_i hph1n
  have hph1 : b1.phis = [] := by
    have : b1.phis.isEmpty = true := by
      cases h : b1.phis.isEmpty
      · exfalso; exact hph1n (by simp [h])
      · rfl
    exact List.isEmpty_iff.mp this
  split at h01; swap; · cases h01
  rename_i v5' apsU' apsArgsU v6' dcU' a5 v7' a6 brBit id5 id3 hbd1 htm1
  cases hb1Cond : ecU_b1_cond arity v0' v1?' v2' v5' v6' v7' a5 a6 brBit apsArgsU with
  | false => simp [hb1Cond] at h01
  | true =>
  simp only [hb1Cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h01
  unfold ecU_b1_cond at hb1Cond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb1Cond
  rcases hb1Cond with ⟨⟨⟨⟨hapsArgsM, hu01Nd⟩, ha5⟩, ha6⟩, hbrBit⟩
  subst a5 a6 brBit
  have hbranch :
      v0' = v0 ∧ v1?' = v1? ∧ v2' = v2 ∧ v5' = v5 ∧ v6' = v6 ∧ v7' = v7 ∧
      bufS' = bufS ∧ apsU' = apsU ∧ dcU' = dcU ∧
      if arity = 0 then
        ∃ b5 b2 id2 v30,
          f.block? id5 = some b5 ∧ b5.phis = [] ∧
          b5.body = [⟨[(v30, .int 1)], .base (.cmp .lt (.var v7') (.imm 256 32))⟩] ∧
          (∃ idElse, b5.term = .base (.br (.var v30) id2 idElse)) ∧
          v30 ≠ v0' ∧ v30 ≠ v2' ∧ v30 ≠ v5' ∧ v30 ≠ v6' ∧ v30 ≠ v7' ∧
          f.block? id2 = some b2 ∧ b2.phis = [] ∧ b2.body = [] ∧
          b2.term = .base (.jump id4) ∧ predId = id2
      else
        ∃ b3,
          f.block? id3 = some b3 ∧ b3.phis = [] ∧ b3.body = [] ∧
          b3.term = .base (.jump id4) ∧ predId = id3 := by
    rcases harity with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at h01 ⊢
      cases hb5 : f.block? id5 with
      | none => simp [hb5] at h01
      | some b5 =>
      rw [hb5] at h01; dsimp only at h01
      split at h01; · cases h01
      rename_i hph5n
      have hph5 : b5.phis = [] := by
        have : b5.phis.isEmpty = true := by
          cases h : b5.phis.isEmpty
          · exfalso; exact hph5n (by simp [h])
          · rfl
        exact List.isEmpty_iff.mp this
      split at h01; swap; · cases h01
      rename_i v30 a7 a30 id2 idElse hbd5 htm5
      split at h01; swap; · cases h01
      rename_i hc5
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc5
      rcases hc5 with ⟨⟨⟨⟨⟨⟨ha7, ha30⟩, h30_0⟩, h30_2⟩, h30_5⟩, h30_6⟩, h30_7⟩
      subst a7 a30
      cases hb2 : f.block? id2 with
      | none => simp [hb2] at h01
      | some b2 =>
      rw [hb2] at h01; dsimp only at h01
      split at h01; swap; · cases h01
      rename_i hb2e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hb2e
      split at h01; swap; · cases h01
      rename_i id4' htm2
      injection h01 with hp
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hv0e, hv1e, hv2e, hv5e, hv6e, hv7e, hid4e, hprede, _, hbufe, hapse, hdce⟩
      subst id4'
      exact ⟨hv0e, hv1e, hv2e, hv5e, hv6e, hv7e, hbufe, hapse, hdce,
        b5, b2, id2, v30, rfl, hph5, hbd5, ⟨idElse, htm5⟩,
        h30_0, h30_2, h30_5, h30_6, h30_7, hb2, hb2e.1, hb2e.2, htm2, hprede.symm⟩
    · simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show (1 = 0) ↔ False from by decide] at h01 ⊢
      cases hb3 : f.block? id3 with
      | none => simp [hb3] at h01
      | some b3 =>
      rw [hb3] at h01; dsimp only at h01
      split at h01; swap; · cases h01
      rename_i hb3e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hb3e
      split at h01; swap; · cases h01
      rename_i id4' htm3
      injection h01 with hp
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hv0e, hv1e, hv2e, hv5e, hv6e, hv7e, hid4e, hprede, _, hbufe, hapse, hdce⟩
      subst id4'
      exact ⟨hv0e, hv1e, hv2e, hv5e, hv6e, hv7e, hbufe, hapse, hdce, b3, rfl, hb3e.1, hb3e.2, htm3, hprede.symm⟩
  rcases hbranch with ⟨hv0e, hv1e, hv2e, hv5e, hv6e, hv7e, hbufe, hapse, hdce, hbr⟩
  subst v0' v1?' v2' v5' v6' v7' bufS' apsU' dcU'
  have hparamsU := hparamsU'
  have hv1Shape : (arity = 0 ∧ v1? = none) ∨ (arity = 1 ∧ ∃ v1, v1? = some v1) := by
    rcases hparamsU with ⟨rfl, _, hv1n⟩ | ⟨rfl, _, v1, _, hv1s⟩
    · exact .inl ⟨rfl, hv1n⟩
    · exact .inr ⟨rfl, v1, hv1s⟩
  have hv1Aps : (arity = 0 ∧ v1? = none ∧ apsArgsU = []) ∨
      (arity = 1 ∧ ∃ v1, v1? = some v1 ∧ apsArgsU = [.var v1]) := by
    rcases hparamsU with ⟨rfl, _, hv1n⟩ | ⟨rfl, _, v1, _, hv1s⟩
    · rw [hv1n] at hapsArgsM; exact .inl ⟨rfl, hv1n, beq_iff_eq.mp hapsArgsM⟩
    · rw [hv1s] at hapsArgsM; exact .inr ⟨rfl, v1, hv1s, beq_iff_eq.mp hapsArgsM⟩
  cases hrun with
  | mk hf' hhead' he' hblks0 =>
    rw [hfU] at hf'; cases hf'
    rw [hhead] at hhead'; cases hhead'
    have hblksU0 : ExecBlocks S I f
        (match (generalizing := false) v1? with
         | none => ({} : HEnv).insert v0 (.int 32 selU)
         | some v1 => (({} : HEnv).insert v0 (.int 32 selU)).insert v1 (.agg [v0U]))
        none b0.id st o := by
      rcases hparamsU with ⟨rfl, hfp, hv1n⟩ | ⟨rfl, sn1, v1, hfp, hv1s⟩
      · rcases herrU with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
        rw [hfp] at he'; rw [hv1n]
        have heq := bindVals_one_insert he'
        rw [← heq]; exact hblks0
      · rcases herrU with ⟨h, _⟩ | ⟨_, rfl⟩; · cases h
        rw [hfp] at he'; rw [hv1s]
        simp only [bindVals] at he'
        cases hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int 32 selU) (.int 32) <;>
        cases hfit1 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.agg [v0U]) (.struct sn1) <;>
          simp [hfit0, hfit1] at he'
        dsimp only; rw [he']; exact hblks0
    exact ⟨hbufS, hv1Shape,
      encodeCalldataU_b0_to_b4 (S := S) (P := P) (regionLen := regionLen) (creations := creations)
        (I := I) (errValN := errValN) (v0N := v0N) (v0U := v0U) (cErr := cErr)
        harity hbufS (hblock_head_eq hhead) hph0 hbd0 htm0 hb1 hph1 hbd1
        (by simpa only [beq_iff_eq] using htm1) hv1Aps hu01Nd hbr
        hapsOk hdcOk herrN hrel hblksU0⟩

/-- Bridge lemma unpacking `ecU_b4` and running `encodeCalldataU_b4_part1` + `part2`. -/
private theorem ecU_b4_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {arity selU objBlk c1 c2 : Nat}
    {v0 v2 v5 v6 v7 id4 predId : Nat} {v1? : Option Nat}
    {bufS dcU nuU ptrU setLenU zbU frpU encU : String}
    {nuN ptrN setLenN dcN zbN frpN : FuncId} {v0U : Fe.Sonatina.H.Val}
    {G : W} {s : InterpState} {w : World} {st1 : Fe.Sonatina.H.State} {envB4 : HEnv} {o : FOut}
    {restNu : List Frame}
    (hb4Ok : ecU_b4 f arity v0 v1? v2 v5 v6 v7 id4 predId bufS dcU = some (nuU, ptrU, setLenU, zbU, frpU, encU))
    (harity : arity = 0 ∨ arity = 1) (hselLt : selU < 2 ^ 32)
    (hv1Shape : (arity = 0 ∧ v1? = none) ∨ (arity = 1 ∧ ∃ v1, v1? = some v1))
    (hbufS : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256])
    (henv0 : envB4[v0]? = some (.int 32 selU))
    (henv1 : ∀ v1, v1? = some v1 → envB4[v1]? = some (.agg [v0U]))
    (henv2 : envB4[v2]? = some (.ptr objBlk 0))
    (henv5 : envB4[v5]? = some (.int 256 (if arity = 0 then 0 else 32)))
    (henv7 : envB4[v7]? = some (.int 256 (4 + if arity = 0 then 0 else 32)))
    (hnuOk : newUninitOk P S.module nuU nuN = true)
    (hptrOk : memBufFieldLoadOk P S.module ptrU ptrN 0 = true)
    (hslOk : setLenOk P S.module setLenU setLenN = true)
    (hdcOk : downcastUncheckedOk P S.module dcU dcN = true)
    (hzbOk : zeroBytesOk P S.module zbU zbN = true)
    (hfrpOk : abiFrameFromRawPartsOk P S.module frpU frpN = true)
    (hrel1 : StRel G s w st1) (hobj1 : ObjBlock st1 objBlk 96) (hobjLt : objBlk < st1.blocks.size)
    (hdisjO : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hdisjH : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hdisjW : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk)
    (hbud : st1.heapReq + align32 (if arity = 0 then 32 else 36) < heapBudget)
    (hc1 : s.cells[c1]? = some none) (hc2 : s.cells[c2]? = some none) (hc12 : c1 ≠ c2)
    (hc1_noObj : ∀ eo ∈ G.objs, eo.cell ≠ c1) (hc2_noObj : ∀ eo ∈ G.objs, eo.cell ≠ c2)
    (hblks : ExecBlocks S I f envB4 (some predId) id4 st1 o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    let sA : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr w.memory.size, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
    let sM : InterpState := { s with cells := s.cells.set c1 (some (.agg #[.ptr w.memory.size, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
    have hc2M : sM.cells[c2]? = some none := by rw [show sM.cells[c2]? = s.cells[c2]? from Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 hc12]; exact hc2
    let sP : InterpState := { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (w.memory.size + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 }
    ∃ (G3 : W) (w1 w3 : World) (st5 : Fe.Sonatina.H.State) (e : HeapEntry) (oEnc : FOut),
      G ≤ G3 ∧ G3.spent = G.spent + align32 allocLen ∧ G3.objs = G.objs ∧
      e ∈ G3.heap ∧ e.addr = w.memory.size ∧ e.len = allocLen ∧ e.block ≠ objBlk ∧
      e.addr + 4 < 2 ^ 256 ∧ e.addr < UInt256.size ∧
      (∀ i < totalLen, Written G3 e.block i) ∧
      StRel G3 sP w3 st5 ∧ ObjBlock st5 objBlk 96 ∧
      st5.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells ∧
      st5.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells ∧
      st5.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells ∧
      ExecFunc S I encU
        (if arity = 0 then [.agg [.ptr e.block 4, .int 256 0]]
         else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) st5 oEnc ∧
      (∀ st6, oEnc = .ret [] st6 →
        ObjBlock st6 objBlk 96 →
        st6.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells →
        st6.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells →
        st6.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells →
        o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st6) ∧
      ReturnsTo P (specHost regionLen creations) I nuN #[.int allocLen] #[] restNu s w
        (.agg #[.ptr e.addr, .int allocLen, .int allocLen]) s w1 ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sA w1 (.ptr e.addr) sA w1) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r' sA w1 unitValue sM w1) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sM w1 (.ptr e.addr) sM w1) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' sM
        { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 } (.int headSize) sM
        { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 }) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I zbN #[.ptr (e.addr + 4), .int headSize] #[] r' sM
        { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 } unitValue sM w3) ∧
      (∀ r', ReturnsTo P (specHost regionLen creations) I frpN #[.ptr (e.addr + 4), .int headSize] #[] r' sM w3
        (.agg #[.ptr (e.addr + 4), .int headSize]) sM w3) := by
  intro headSize totalLen allocLen sA sM hc2M sP
  unfold ecU_b4 at hb4Ok
  cases hb4 : f.block? id4 with
  | none => simp [hb4] at hb4Ok
  | some b4 =>
  rw [hb4] at hb4Ok; dsimp only at hb4Ok
  split at hb4Ok; swap; · cases hb4Ok
  rename_i v12 inc v13 bufS13 nuU' a12 bufSst a2s a13 v14 ptrU' a2p1 v16 a14
    setLenU' a2sl a7sl v19 ptrU'' a2p2 v21 a0z v23 a21 a19 a23 v25 dcU' a5b
    zbU' a16z a25 v26 tyFrpU frpU' a16f a5f encU' encArgsU v28 bufSld bufSld' a2ld a28
    hph4 hbd4 htm4
  cases hcondEq : ecU_b4_cond arity v0 v1? v2 v5 v6 v7 predId v12 inc
      v13 v14 v16 v19 v21 v23 v25 v26 v28
      bufS bufS13 bufSst bufSld bufSld' ptrU' ptrU'' dcU dcU'
      a12 a2s a13 a2p1 a14 a2sl a7sl a2p2 a0z a21 a19 a23 a5b a16z a25 a16f a5f a2ld a28
      encArgsU with
  | false => rw [hcondEq] at hb4Ok; cases hb4Ok
  | true =>
  rw [hcondEq] at hb4Ok
  have hresEq : (nuU', ptrU', setLenU', zbU', frpU', encU') = (nuU, ptrU, setLenU, zbU, frpU, encU) :=
    Option.some.inj (by simpa using hb4Ok)
  unfold ecU_b4_cond at hcondEq; dsimp only at hcondEq
  simp only [Prod.mk.injEq] at hresEq
  rcases hresEq with ⟨hnu', hptr', hsl', hzb', hfrp', henc'⟩
  subst nuU' ptrU' setLenU' zbU' frpU' encU'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hcondEq
  rcases hcondEq with ⟨hphiValOk, hencArgsM, huVarsNd,
    hbuf13, hbufSt, hbufLd, hbufLd', ha12, ha2s, ha13, ha2p1, ha14,
    ha2sl, ha7sl, hptrU'', ha2p2, ha0z, ha21, ha19, ha23, hdcU', ha5b,
    ha16z, ha25, ha16f, ha5f, ha2ld, ha28⟩
  subst bufS13 bufSst bufSld bufSld' a12 a2s a13 a2p1 a14 a2sl a7sl ptrU'' a2p2 a0z a21 a19 a23 dcU' a5b a16z a25 a16f a5f a2ld a28
  have hphiIn : inc.find? (·.2 == predId) = some (if arity = 0 then .imm 256 32 else .var v7, predId) := by
    cases hfnd : inc.find? (·.2 == predId) with
    | none => simp [hfnd] at hphiValOk
    | some p =>
      rcases p with ⟨op, pid⟩
      have hpid : pid = predId := by have := List.find?_some hfnd; simpa using this
      subst hpid; rw [hfnd] at hphiValOk
      rcases harity with rfl | rfl <;> (simp at hphiValOk; subst hphiValOk; rfl)
  have huNd4a : (match v1? with
      | none => [v0, v2, v5, v7, v12, v13, v14, v16, v19]
      | some v1 => [v0, v1, v2, v5, v7, v12, v13, v14, v16, v19]).Nodup := by
    cases v1? with
    | none =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at huVarsNd ⊢
      rcases huVarsNd with ⟨⟨h02, h05, _, h07, h012, h013, h014, h016, h019, _⟩,
        ⟨h25, _, h27, h212, h213, h214, h216, h219, _⟩,
        ⟨_, h57, h512, h513, h514, h516, h519, _⟩, _,
        ⟨h712, h713, h714, h716, h719, _⟩,
        ⟨h1213, h1214, h1216, h1219, _⟩,
        ⟨h1314, h1316, h1319, _⟩, ⟨h1416, h1419, _⟩, ⟨h1619, _⟩, _⟩
      exact ⟨⟨h02, h05, h07, h012, h013, h014, h016, h019, by simp⟩,
        ⟨h25, h27, h212, h213, h214, h216, h219, by simp⟩,
        ⟨h57, h512, h513, h514, h516, h519, by simp⟩,
        ⟨h712, h713, h714, h716, h719, by simp⟩,
        ⟨h1213, h1214, h1216, h1219, by simp⟩,
        ⟨h1314, h1316, h1319, by simp⟩, ⟨h1416, h1419, by simp⟩, ⟨h1619, by simp⟩, by simp⟩
    | some v1 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at huVarsNd ⊢
      rcases huVarsNd with ⟨⟨h01, h02, h05, _, h07, h012, h013, h014, h016, h019, _⟩,
        ⟨h12, h15, _, h17, h112, h113, h114, h116, h119, _⟩,
        ⟨h25, _, h27, h212, h213, h214, h216, h219, _⟩,
        ⟨_, h57, h512, h513, h514, h516, h519, _⟩, _,
        ⟨h712, h713, h714, h716, h719, _⟩,
        ⟨h1213, h1214, h1216, h1219, _⟩,
        ⟨h1314, h1316, h1319, _⟩, ⟨h1416, h1419, _⟩, ⟨h1619, _⟩, _⟩
      exact ⟨⟨h01, h02, h05, h07, h012, h013, h014, h016, h019, by simp⟩,
        ⟨h12, h15, h17, h112, h113, h114, h116, h119, by simp⟩,
        ⟨h25, h27, h212, h213, h214, h216, h219, by simp⟩,
        ⟨h57, h512, h513, h514, h516, h519, by simp⟩,
        ⟨h712, h713, h714, h716, h719, by simp⟩,
        ⟨h1213, h1214, h1216, h1219, by simp⟩,
        ⟨h1314, h1316, h1319, by simp⟩, ⟨h1416, h1419, by simp⟩, ⟨h1619, by simp⟩, by simp⟩
  have huNd4b : (match v1? with
      | none => [v2, v5, v16, v19, v21, v23, v25, v26, v28]
      | some v1 => [v1, v2, v5, v16, v19, v21, v23, v25, v26, v28]).Nodup := by
    cases v1? with
    | none =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at huVarsNd ⊢
      rcases huVarsNd with ⟨_, ⟨h25, _, _, _, _, _, h216, h219, h221, h223, h225, h226, h228, _⟩,
        ⟨_, _, _, _, _, h516, h519, h521, h523, h525, h526, h528, _⟩, _, _, _, _, _,
        ⟨h1619, h1621, h1623, h1625, h1626, h1628, _⟩,
        ⟨h1921, h1923, h1925, h1926, h1928, _⟩,
        ⟨h2123, h2125, h2126, h2128, _⟩, ⟨h2325, h2326, h2328, _⟩,
        ⟨h2526, h2528, _⟩, ⟨h2628, _⟩, _⟩
      exact ⟨⟨h25, h216, h219, h221, h223, h225, h226, h228, by simp⟩,
        ⟨h516, h519, h521, h523, h525, h526, h528, by simp⟩,
        ⟨h1619, h1621, h1623, h1625, h1626, h1628, by simp⟩,
        ⟨h1921, h1923, h1925, h1926, h1928, by simp⟩,
        ⟨h2123, h2125, h2126, h2128, by simp⟩, ⟨h2325, h2326, h2328, by simp⟩,
        ⟨h2526, h2528, by simp⟩, ⟨h2628, by simp⟩, by simp⟩
    | some v1 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at huVarsNd ⊢
      rcases huVarsNd with ⟨_, ⟨h12, h15, _, _, _, _, _, h116, h119, h121, h123, h125, h126, h128, _⟩,
        ⟨h25, _, _, _, _, _, h216, h219, h221, h223, h225, h226, h228, _⟩,
        ⟨_, _, _, _, _, h516, h519, h521, h523, h525, h526, h528, _⟩, _, _, _, _, _,
        ⟨h1619, h1621, h1623, h1625, h1626, h1628, _⟩,
        ⟨h1921, h1923, h1925, h1926, h1928, _⟩,
        ⟨h2123, h2125, h2126, h2128, _⟩, ⟨h2325, h2326, h2328, _⟩,
        ⟨h2526, h2528, _⟩, ⟨h2628, _⟩, _⟩
      exact ⟨⟨h12, h15, h116, h119, h121, h123, h125, h126, h128, by simp⟩,
        ⟨h25, h216, h219, h221, h223, h225, h226, h228, by simp⟩,
        ⟨h516, h519, h521, h523, h525, h526, h528, by simp⟩,
        ⟨h1619, h1621, h1623, h1625, h1626, h1628, by simp⟩,
        ⟨h1921, h1923, h1925, h1926, h1928, by simp⟩,
        ⟨h2123, h2125, h2126, h2128, by simp⟩, ⟨h2325, h2326, h2328, by simp⟩,
        ⟨h2526, h2528, by simp⟩, ⟨h2628, by simp⟩, by simp⟩
  have hencArgsU : (arity = 0 ∧ v1? = none ∧ encArgsU = [.var v26]) ∨
      (arity = 1 ∧ ∃ v1, v1? = some v1 ∧ encArgsU = [.var v1, .var v26]) := by
    rcases hv1Shape with ⟨rfl, hv1n⟩ | ⟨rfl, v1, hv1s⟩
    · subst hv1n; exact .inl ⟨rfl, rfl, beq_iff_eq.mp hencArgsM⟩
    · subst hv1s; exact .inr ⟨rfl, v1, rfl, beq_iff_eq.mp hencArgsM⟩
  obtain ⟨G1, w1, st4, e, env4, bo4, hleG1, hspG1, hobjsG1, heInG1, heAddr, heLen, heBlkNeObj,
      hrel4, hobj4, hc0_4, hc1_4, hc2_4, hv0_e4, hv1_e4, hv2_e4, hv5_e4, hv16_e4, hv19_e4,
      hbody4f, hrest4, hnuRet, hptrRet1, hslRet, hptrRet2⟩ :=
    encodeCalldataU_b4_part1 (S := S) (P := P) (regionLen := regionLen) (creations := creations)
      (I := I) (c1 := c1) (restNu := restNu)
      harity hbufS hb4 hph4 hbd4 hphiIn huNd4a henv0 henv1 henv2 henv5 henv7
      hnuOk hptrOk hslOk hrel1 hobj1 hobjLt hdisjO hdisjH hdisjW hbud hc1 hc1_noObj hblks
  have hc2_noObj1 : ∀ eo ∈ G1.objs, eo.cell ≠ c2 := by rw [hobjsG1]; exact hc2_noObj
  obtain ⟨G3, w3, st5, oEnc, hleG3, hspG3, hobjsG3, hheapG3, haddr4Lt, haddrLt, hwrAll,
      hrel5, hobj5, hc0_5, hc1_5, hc2_5, hcallEnc, hcontFin, hdc2Ret, hzbRet, hfrpRet⟩ :=
    encodeCalldataU_b4_part2 (S := S) (P := P) (regionLen := regionLen) (creations := creations)
      (I := I) (f := f) (id4 := id4) (c2 := c2) (tyFrpU := .struct tyFrpU) (o := o)
      harity hselLt hbufS htm4 hencArgsU huNd4b hv0_e4 hv1_e4 hv2_e4 hv5_e4 hv16_e4 hv19_e4
      hdcOk hzbOk hfrpOk hrel4 hobj4 heInG1 heLen heBlkNeObj hc0_4 hc1_4 hc2_4 hc2M hc2_noObj1
      hbody4f (by cases bo4 <;> exact hrest4)
  have hsp3 : G3.spent = G.spent + align32 allocLen := hspG3.trans hspG1
  have hobjs3 : G3.objs = G.objs := hobjsG3.trans hobjsG1
  have heInG3 : e ∈ G3.heap := by rw [hheapG3]; exact heInG1
  have hsP_eq : { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (e.addr + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 } = sP := by
    simp [sP, heAddr]
  rw [hsP_eq] at hrel5
  exact ⟨G3, w1, w3, st5, e, oEnc, W.le_trans hleG1 hleG3, hsp3, hobjs3, heInG3, heAddr, heLen, heBlkNeObj,
    haddr4Lt, haddrLt, hwrAll, hrel5, hobj5, hc0_5, hc1_5, hc2_5, hcallEnc, hcontFin,
    hnuRet, hptrRet1, hslRet, hptrRet2, hdc2Ret, hzbRet, hfrpRet⟩

private theorem setVal_roots_eq {body : Body} {r0 r1 r2 : RootInfo} {rootsArr : Array (Option Ref)}
    (hroots : body.roots = #[r0, r1, r2])
    (hr0 : (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr1 : (match r1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hr2 : (match r2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true)
    (hsz : rootsArr.size = 3)
    (fr : Frame) (v : ValueId) (x : Value) (hb : fr.body = body) (hr : fr.roots = rootsArr) :
    (fr.setVal v x).roots = rootsArr := by
  simp only [Frame.setVal, hb, hr, hroots]
  apply Array.ext (by simp [hsz])
  intro i hi _
  have hlt : i < 3 := by simp [hsz] at hi; omega
  simp only [Array.getElem_map, Array.getElem_zip]
  match i with
  | 0 => cases hk : r0.kind <;> simp [hk] at hr0 ⊢
  | 1 => cases hk : r1.kind <;> simp [hk] at hr1 ⊢
  | 2 => cases hk : r2.kind <;> simp [hk] at hr2 ⊢

/-- Bridge lemma unpacking `ecN_b0`: enters `gN` and steps `nb0 → liveBranch → nb3 (stmt 0)`. -/
private theorem ecN_b0_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {b : Body} {nb3 : Block} {arity selU : Nat} {n3 n6 n9 nParam : ValueId} {apsN dcN : FuncId}
    {errArgN : Value} {s : InterpState} {w : World} {rest : List Frame}
    (hbN : bodyOf P gN = some b)
    (hn0 : ecN_b0 P b arity = some (n3, n6, n9, apsN, dcN))
    (harity : arity = 0 ∨ arity = 1) (_hselLt : selU < 2 ^ 32)
    (hnb3 : b.blocks[3]? = some nb3) (hnb3p : nb3.params = #[nParam])
    (hnParam_lt : nParam < b.values.size)
    (hnParam_ne : nParam ≠ 0 ∧ nParam ≠ n3 ∧ nParam ≠ n6 ∧ nParam ≠ n9)
    (hapsBody : (nBodyOf P apsN).isSome = true) (hdcBody : (nBodyOf P dcN).isSome = true)
    (hapsRet : ∀ s1 r', s1.cells[s.cells.size]? = some (some errArgN) →
      (∀ i < s.cells.size, s1.cells[i]? = s.cells[i]?) →
      ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell s.cells.size [])] #[] r' s1 w
        (.int ((if arity = 0 then (0 : Nat) else 32) : Nat)) s1 w)
    (hdcRet : ∀ s1 r', s1.cells[s.cells.size]? = some (some errArgN) →
      (∀ i < s.cells.size, s1.cells[i]? = s.cells[i]?) →
      ReturnsTo P (specHost regionLen creations) I dcN #[.int ((if arity = 0 then (0 : Nat) else 32) : Nat)] #[] r' s1 w
        (.int ((if arity = 0 then (0 : Nat) else 32) : Nat)) s1 w) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    ∃ (fr0 frB3 : Frame) (s1 : InterpState) (r0 r1 r2 : RootInfo) (rootsArr : Array (Option Ref)),
      NoFlags b ∧ b.roots[0]? = some r0 ∧ b.roots[1]? = some r1 ∧ b.roots[2]? = some r2 ∧
      (∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = b → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr) ∧
      EnterOk P (specHost regionLen creations) I gN #[.int selU, errArgN] #[] s w fr0 s1 w ∧
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frB3 :: rest⟩ s1 w ∧
      s1.cells.size = s.cells.size + 3 ∧
      (∀ i < s.cells.size, s1.cells[i]? = s.cells[i]?) ∧
      s1.cells[s.cells.size]? = some (some errArgN) ∧
      s1.cells[s.cells.size + 1]? = some none ∧
      s1.cells[s.cells.size + 2]? = some none ∧
      frB3.body = b ∧ frB3.block = 3 ∧ frB3.stmt = 0 ∧ frB3.work = [] ∧ frB3.pending = none ∧
      frB3.sessions = #[] ∧ frB3.borrows = #[] ∧ frB3.roots = rootsArr ∧ frB3.env.size = b.values.size ∧
      rootsArr[0]? = some (some (.cell s.cells.size [])) ∧
      rootsArr[1]? = some (some (.cell (s.cells.size + 1) [])) ∧
      rootsArr[2]? = some (some (.cell (s.cells.size + 2) [])) ∧
      frB3.env[0]? = some (some (.int selU)) ∧
      frB3.env[n3]? = some (some (.int 4)) ∧
      frB3.env[n6]? = some (some (.int headSize)) ∧
      frB3.env[n9]? = some (some (.int totalLen)) ∧
      frB3.env[nParam]? = some (some (.int allocLen)) := by
  intro headSize totalLen allocLen
  unfold ecN_b0 at hn0
  split at hn0; · cases hn0
  rename_i hhdr
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false, beq_iff_eq, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨hbEnt, hbPc⟩, hbBsz⟩, hbRsz⟩, hbIsz⟩, hnoFl⟩, hbVsz⟩
  let rootsOk := match b.roots[0]?, b.roots[1]?, b.roots[2]? with
    | some r0, some r1, some r2 =>
      (match r0.kind with | .paramPlace 1 => true | _ => false) &&
      (match r1.kind with | .localSlot _ => true | _ => false) &&
      (match r2.kind with | .localSlot _ => true | _ => false) &&
      (match P.types[r0.ty]? with
       | some ti => match ti.kind with | .capability .. => false | _ => true
       | none => false)
    | _, _, _ => false
  let inputsOk := match b.inputs.toList with
    | [⟨.param 0 _ false, .value 0⟩, ⟨.param 1 _ false, .root 0⟩] =>
      match b.values[0]? with
      | some vi0 => isIntTy P vi0.ty 32 false
      | none => false
    | _ => false
  have hri : rootsOk = true ∧ inputsOk = true := by
    cases hriB : (rootsOk && inputsOk) with
    | true => exact (Bool.and_eq_true _ _).mp hriB
    | false =>
      have h : (if !(rootsOk && inputsOk) then none else _) = some (n3, n6, n9, apsN, dcN) := hn0
      rw [hriB] at h; cases h
  have hriF : (!(rootsOk && inputsOk)) = false := by rw [hri.1, hri.2]; rfl
  have hn0' : (match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[4]? with
    | some nb0, some nb1, some nb2, some nb4 =>
      if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb4.params.isEmpty) then none
      else match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define n2 (.const c4)⟩, ⟨_, .define n3 (.forward fn2)⟩,
         ⟨_, .define n4 (.makeView ⟨.root 0, p0v, _⟩ .read)⟩, ⟨_, .define n5 (.call _ apsN argsAps effsAps)⟩,
         ⟨_, .define n6 (.forward fn5)⟩, ⟨_, .define n7 (.call _ dcN argsDc1 effsDc1)⟩,
         ⟨_, .define n8 (.binary (.add .wrapping) opAddL opAddR)⟩, ⟨_, .define n9 (.forward fn8)⟩,
         ⟨_, .define n10 (.const cHead)⟩, ⟨_, .define n11 (.const c28)⟩,
         ⟨_, .define n12 (.binary (.comp .lt) opLt1L opLt1R)⟩], .branch opBr1 tThen1 tElse1 =>
        let headSizeExpected := if arity == 0 then 0 else 32
        let b0Vars := [0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
        let b0Ok := b0Vars.Nodup && b0Vars.all (· < b.values.size) &&
          sconstInt? P c4 == some 4 && fn2.value == n2 && p0v.isEmpty &&
          callArgsIs argsAps effsAps [n4] && fn5.value == n5 && callArgsIs argsDc1 effsDc1 [n6] &&
          opAddL.value == n3 && opAddR.value == n7 && fn8.value == n8 &&
          (match b.values[n3]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
          sconstInt? P cHead == some headSizeExpected && sconstInt? P c28 == some 28 &&
          opLt1L.value == n10 && opLt1R.value == n11 &&
          (match b.values[n10]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
          opBr1.value == n12 && tThen1.block == 4 && tThen1.args.isEmpty &&
          tElse1.block == 2 && tElse1.args.isEmpty
        let midOk :=
          if arity == 0 then
            match nb4.statements.toList, nb4.terminator, nb1.statements.toList, nb1.terminator with
            | [⟨_, .define n13 (.const c32a)⟩, ⟨_, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩],
              .branch opBr2 tThen2 _,
              [⟨_, .define n15 (.const c32b)⟩, ⟨_, .define n16 (.forward fn15)⟩], .goto tG1 =>
              n13 < b.values.size && n14 < b.values.size && n15 < b.values.size && n16 < b.values.size &&
              [0, n3, n6, n9, n13, n14, n15, n16].Nodup &&
              sconstInt? P c32a == some 32 && opLt2L.value == n9 && opLt2R.value == n13 &&
              (match b.values[n9]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
              opBr2.value == n14 && tThen2.block == 1 && tThen2.args.isEmpty &&
              sconstInt? P c32b == some 32 && fn15.value == n15 &&
              tG1.block == 3 && tG1.args.size == 1 && tG1.args[0]!.value == n16
            | _, _, _, _ => false
          else
            match nb2.statements.toList, nb2.terminator with
            | [⟨_, .define n17 (.forward fn9)⟩], .goto tG2 =>
              n17 < b.values.size && [0, n3, n6, n9, n17].Nodup &&
              fn9.value == n9 && tG2.block == 3 && tG2.args.size == 1 && tG2.args[0]!.value == n17
            | _, _ => false
        if b0Ok && midOk then some (n3, n6, n9, apsN, dcN) else none
      | _, _ => none
    | _, _, _, _ => none) = some (n3, n6, n9, apsN, dcN) := by
    have h : (if !(rootsOk && inputsOk) then none else _) = some (n3, n6, n9, apsN, dcN) := hn0
    rw [hriF] at h; exact h
  clear hn0; have hn0 := hn0'
  obtain ⟨hrootsOk, hinputsOk⟩ := hri
  dsimp only [rootsOk] at hrootsOk
  dsimp only [inputsOk] at hinputsOk
  cases hr0l : b.roots[0]? with
  | none => simp [hr0l] at hrootsOk
  | some r0 =>
  cases hr1l : b.roots[1]? with
  | none => simp [hr0l, hr1l] at hrootsOk
  | some r1 =>
  cases hr2l : b.roots[2]? with
  | none => simp [hr0l, hr1l, hr2l] at hrootsOk
  | some r2 =>
  rw [hr0l, hr1l, hr2l] at hrootsOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hrootsOk
  obtain ⟨⟨⟨hr0k, hr1k⟩, hr2k⟩, hr0nc⟩ := hrootsOk
  have hrootsEq : b.roots = #[r0, r1, r2] := by
    have h0 : b.roots.size = 3 := hbRsz
    apply Array.ext (by simp [h0])
    intro i hi _
    have hlt : i < 3 := by omega
    match i with
    | 0 => exact Option.some.inj (by simpa [Array.getElem?_eq_getElem (by omega : 0 < b.roots.size)] using hr0l)
    | 1 => exact Option.some.inj (by simpa [Array.getElem?_eq_getElem (by omega : 1 < b.roots.size)] using hr1l)
    | 2 => exact Option.some.inj (by simpa [Array.getElem?_eq_getElem (by omega : 2 < b.roots.size)] using hr2l)
  have hr0_ty : P.types[r0.ty]?.isSome = true ∧ capTy P r0.ty = false := by
    cases ht : P.types[r0.ty]? with
    | none => simp [ht] at hr0nc
    | some ti =>
      rw [ht] at hr0nc; dsimp only at hr0nc
      refine ⟨rfl, ?_⟩
      unfold capTy; rw [ht]
      cases hk : ti.kind <;> simp [hk] at hr0nc ⊢
  have hr0_k : (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
    cases hk : r0.kind <;> simp [hk] at hr0k ⊢
  have hr1_k : (match r1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
    cases hk : r1.kind <;> simp [hk] at hr1k ⊢
  have hr2_k : (match r2.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
    cases hk : r2.kind <;> simp [hk] at hr2k ⊢
  obtain ⟨sp0, sp1, hinputsArr, vi0, hvi0, hvi0Ty⟩ : ∃ sp0 sp1,
      b.inputs = #[⟨.param 0 sp0 false, .value 0⟩, ⟨.param 1 sp1 false, .root 0⟩] ∧
      ∃ vi0, b.values[0]? = some vi0 ∧ isIntTy P vi0.ty 32 false = true := by
    split at hinputsOk; swap; · cases hinputsOk
    rename_i sp0 sp1 hl
    split at hinputsOk; swap; · cases hinputsOk
    rename_i vi0 hvi0
    exact ⟨sp0, sp1, Array.toList_inj.mp hl, vi0, hvi0, hinputsOk⟩
  have hnf : NoFlags b := simpleNoFlags_noFlags hnoFl
  -- Unpack blocks 0,1,2,4
  cases hnb0 : b.blocks[0]? with | none => simp [hnb0] at hn0 | some nb0 =>
  cases hnb1 : b.blocks[1]? with | none => simp [hnb0, hnb1] at hn0 | some nb1 =>
  cases hnb2 : b.blocks[2]? with | none => simp [hnb0, hnb1, hnb2] at hn0 | some nb2 =>
  cases hnb4 : b.blocks[4]? with | none => simp [hnb0, hnb1, hnb2, hnb4] at hn0 | some nb4 =>
  rw [hnb0, hnb1, hnb2, hnb4] at hn0; dsimp only at hn0
  split at hn0; · cases hn0
  rename_i hpsn
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false, Array.isEmpty_iff] at hpsn
  rcases hpsn with ⟨⟨⟨_hp0, hp1⟩, hp2⟩, hp4⟩
  split at hn0; swap; · cases hn0
  rename_i sid2 n2 c4 sid3 n3' fn2 sid4 n4 p0v tyV0 sid5 n5 csAps apsN' argsAps effsAps
    sid6 n6' fn5 sid7 n7 csDc1 dcN' argsDc1 effsDc1 sid8 n8 opAddL opAddR sid9 n9' fn8
    sid10 n10 cHead sid11 n11 c28 sid12 n12 opLt1L opLt1R opBr1 tThen1 tElse1 hnb0s hnb0t
  generalize hbothEq : (_ && _) = bothB at hn0
  cases bothB with
  | false => simp at hn0
  | true =>
  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn0
  rcases hn0 with ⟨h3e, h6e, h9e, hae, hde⟩
  subst n3' n6' n9' apsN' dcN'
  rw [Bool.and_eq_true] at hbothEq
  obtain ⟨hb0Ok, hmidOk⟩ := hbothEq
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, and_assoc] at hb0Ok
  rcases hb0Ok with ⟨hb0Nd, hb0Lt, hc4, hfn2, hp0v, hargsAps, hfn5, hargsDc1,
    hopAddL, hopAddR, hfn8, htyN3, hcHead, hc28, hopLt1L, hopLt1R, htyN10, hopBr1,
    htThen1B, htThen1A, htElse1B, htElse1A⟩
  subst hp0v
  have heffsAps : effsAps = #[] := by unfold callArgsIs at hargsAps; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsAps; exact hargsAps.1
  have heffsDc1 : effsDc1 = #[] := by unfold callArgsIs at hargsDc1; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsDc1; exact hargsDc1.1
  subst heffsAps heffsDc1
  obtain ⟨tyN3, hn3Ty, hn3Int⟩ : ∃ tyN3, b.values[n3]?.map (·.ty) = some tyN3 ∧ isIntTy P tyN3 256 false = true := by
    cases h : b.values[n3]? with | none => simp [h] at htyN3 | some vi => rw [h] at htyN3; exact ⟨vi.ty, rfl, htyN3⟩
  obtain ⟨tyN10, hn10Ty, hn10Int⟩ : ∃ tyN10, b.values[n10]?.map (·.ty) = some tyN10 ∧ isIntTy P tyN10 256 false = true := by
    cases h : b.values[n10]? with | none => simp [h] at htyN10 | some vi => rw [h] at htyN10; exact ⟨vi.ty, rfl, htyN10⟩
  have htThen1Eq : tThen1 = ⟨4, #[]⟩ := by cases tThen1; exact congrArg₂ Successor.mk htThen1B htThen1A
  have htElse1Eq : tElse1 = ⟨2, #[]⟩ := by cases tElse1; exact congrArg₂ Successor.mk htElse1B htElse1A
  have hmidN :
      if arity = 0 then
        nb4.params = #[] ∧ nb1.params = #[] ∧
        ∃ sid13 n13 c32a sid14 n14 opLt2L opLt2R opBr2 tThen2 tElse2
          sid15 n15 c32b sid16 n16 fn15 tG1 tyN9,
          nb4.statements.toList = [⟨sid13, .define n13 (.const c32a)⟩, ⟨sid14, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩] ∧
          nb4.terminator = .branch opBr2 tThen2 tElse2 ∧
          nb1.statements.toList = [⟨sid15, .define n15 (.const c32b)⟩, ⟨sid16, .define n16 (.forward fn15)⟩] ∧
          nb1.terminator = .goto tG1 ∧
          n13 < b.values.size ∧ n14 < b.values.size ∧ n15 < b.values.size ∧ n16 < b.values.size ∧
          [0, n3, n6, n9, n13, n14, n15, n16].Nodup ∧
          sconstInt? P c32a = some 32 ∧ opLt2L.value = n9 ∧ opLt2R.value = n13 ∧
          b.values[n9]?.map (·.ty) = some tyN9 ∧ isIntTy P tyN9 256 false = true ∧
          opBr2.value = n14 ∧ tThen2 = ⟨1, #[]⟩ ∧
          sconstInt? P c32b = some 32 ∧ fn15.value = n15 ∧
          tG1.block = 3 ∧ tG1.args.size = 1 ∧ tG1.args[0]!.value = n16
      else
        nb2.params = #[] ∧
        ∃ sid17 n17 fn9 tG2,
          nb2.statements.toList = [⟨sid17, .define n17 (.forward fn9)⟩] ∧
          nb2.terminator = .goto tG2 ∧
          n17 < b.values.size ∧ [0, n3, n6, n9, n17].Nodup ∧
          fn9.value = n9 ∧ tG2.block = 3 ∧ tG2.args.size = 1 ∧ tG2.args[0]!.value = n17 := by
    rcases harity with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hmidOk ⊢
      split at hmidOk; swap; · cases hmidOk
      rename_i sid13 n13 c32a sid14 n14 opLt2L opLt2R opBr2 tThen2 tElse2
        sid15 n15 c32b sid16 n16 fn15 tG1 h4s h4t h1s h1t
      simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, and_assoc] at hmidOk
      rcases hmidOk with ⟨h13, h14, h15, h16, hnd4, hc32a, hl2, hr2, hty9,
        hbr2, ht2b, ht2a, hc32b, hfn15, htg1b, htg1sz, htg1a⟩
      obtain ⟨tyN9, hn9Ty, hn9Int⟩ : ∃ tyN9, b.values[n9]?.map (·.ty) = some tyN9 ∧ isIntTy P tyN9 256 false = true := by
        cases h : b.values[n9]? with | none => simp [h] at hty9 | some vi => rw [h] at hty9; exact ⟨vi.ty, rfl, hty9⟩
      have ht2Eq : tThen2 = ⟨1, #[]⟩ := by cases tThen2; exact congrArg₂ Successor.mk ht2b ht2a
      exact ⟨hp4, hp1, sid13, n13, c32a, sid14, n14, opLt2L, opLt2R, opBr2, tThen2, tElse2,
        sid15, n15, c32b, sid16, n16, fn15, tG1, tyN9, h4s, h4t, h1s, h1t,
        h13, h14, h15, h16, hnd4, hc32a, hl2, hr2, hn9Ty, hn9Int, hbr2, ht2Eq, hc32b, hfn15, htg1b, htg1sz, htg1a⟩
    · simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show (1 = 0) ↔ False from by decide] at hmidOk ⊢
      split at hmidOk; swap; · cases hmidOk
      rename_i sid17 n17 fn9 tG2 h2s h2t
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hmidOk
      rcases hmidOk with ⟨h17, hnd2, hfn9, htg2b, htg2sz, htg2a⟩
      exact ⟨hp2, sid17, n17, fn9, tG2, h2s, h2t, h17, hnd2, hfn9, htg2b, htg2sz, htg2a⟩
  -- Enter gN
  let s1 : InterpState :=
    { s with cells := ((s.cells.push (some errArgN)).push none).push none,
             tys := ((s.tys.push r0.ty).push r1.ty).push r2.ty }
  let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 (.int selU)
  have hEnt : EnterOk P (specHost regionLen creations) I gN #[.int selU, errArgN] #[] s w fr0 s1 w :=
    encodeCalldataN_enter hbN hbPc hrootsEq hinputsArr hvi0 hvi0Ty hr0_ty.1 hr0_ty.2 hr0_k hr1_k hr2_k hnf
  have hs1_sz : s1.cells.size = s.cells.size + 3 := by simp [s1]
  have hs1_old : ∀ i < s.cells.size, s1.cells[i]? = s.cells[i]? := fun i hi => by
    simp only [s1, Array.getElem?_push, Array.size_push, hi, Array.getElem?_eq_getElem,
      show i ≠ s.cells.size + 1 + 1 by omega, show i ≠ s.cells.size + 1 by omega,
      show i ≠ s.cells.size by omega, ↓reduceIte]
  have hs1_c0 : s1.cells[s.cells.size]? = some (some errArgN) := by
    simp only [s1, Array.getElem?_push, Array.size_push]
    simp; omega
  have hs1_c1 : s1.cells[s.cells.size + 1]? = some none := by
    simp only [s1, Array.getElem?_push, Array.size_push]
    simp
  have hs1_c2 : s1.cells[s.cells.size + 2]? = some none := by
    simp only [s1, Array.getElem?_push, Array.size_push]
    simp
  have hfr0_0 : fr0.env[0]? = some (some (.int selU)) := by
    have h0lt : 0 < b.values.size := by omega
    simp [fr0, Frame.setVal, frame0, h0lt]
  have hfr0_roots : fr0.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] := by
    simp only [fr0, Frame.setVal, frame0, hrootsEq]
    cases hk0 : r0.kind <;> cases hk1 : r1.kind <;> cases hk2 : r2.kind <;>
      first | (simp [hk0] at hr0_k; done) | (simp [hk1] at hr1_k; done) | (simp [hk2] at hr2_k; done) |
        simp [rootsFrom, rootRefAt, allocRoot, hk0, hk1, hk2, Array.zip]
  have hrc0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by rw [hfr0_roots]; rfl
  have hrc1 : fr0.roots[1]? = some (some (.cell (s.cells.size + 1) [])) := by rw [hfr0_roots]; rfl
  have hrc2 : fr0.roots[2]? = some (some (.cell (s.cells.size + 2) [])) := by rw [hfr0_roots]; rfl
  have hfr0_rsz : fr0.roots.size = 3 := by rw [hfr0_roots]; rfl
  have hsetRts0 := setVal_roots_eq hrootsEq hr0_k hr1_k hr2_k hfr0_rsz
  obtain ⟨frB3, hN_to_b3, hB3b, hB3blk, hB3st, hB3w, hB3p, hB3ss, hB3br, hB3r, hB3sz,
      hB3_0, hB3_3, hB3_6, hB3_9, hB3_P⟩ :=
    encodeCalldataN_b0_to_b3 (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (body := b) (nb0 := nb0) (nb1 := nb1) (nb2 := nb2) (nb3 := nb3) (nb4 := nb4) (r0 := r0)
      (nParam := nParam) (rest := rest) (fr0 := fr0) (rootsArr := fr0.roots) (s := s1) (w := w)
      harity hnf hnb0 hnb1 hnb2 hnb3 hnb4 hr0l
      rfl (by simp [fr0, Frame.setVal, frame0, hbEnt]) rfl rfl rfl rfl rfl rfl (by simp [fr0, Frame.setVal, frame0])
      hfr0_0 hrc0 hsetRts0 hnb0s hnb0t hb0Nd hb0Lt hc4 hfn2 hargsAps hfn5 hargsDc1
      hopAddL hopAddR hfn8 hn3Ty hn3Int (by rcases harity with rfl | rfl <;> exact hcHead) hc28
      hopLt1L hopLt1R hn10Ty hn10Int hopBr1 htThen1Eq htElse1Eq hnb3p hnParam_lt hnParam_ne
      hapsBody hdcBody
      (fun r' => hapsRet s1 r' hs1_c0 hs1_old) (fun r' => hdcRet s1 r' hs1_c0 hs1_old) hmidN
  exact ⟨fr0, frB3, s1, r0, r1, r2, fr0.roots, hnf, rfl, rfl, rfl, hsetRts0, hEnt, hN_to_b3,
    hs1_sz, hs1_old, hs1_c0, hs1_c1, hs1_c2,
    hB3b, hB3blk, hB3st, hB3w, hB3p, hB3ss, hB3br, hB3r, hB3sz, hrc0, hrc1, hrc2,
    hB3_0, hB3_3, hB3_6, hB3_9, hB3_P⟩

/-- Bridge lemma unpacking `ecN_b3_p1` + `ecN_b3_p2`, stepping U-side `b4` via `hU`, N-side `nb3`
    parts 1 & 2, `errEncode_sound`, final `load root 1`, `return`, and U-side `hcontFin`. -/
private theorem ecN_b3_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {b : Body} {nb3 : Block} {r0 r1 r2 : RootInfo} {arity selU objBlk c0 c1 c2 : Nat}
    {n3 n6 n9 nParam n24 : ValueId} {nuN ptrN offN setLenN msN dcN zbN frpN encN : FuncId}
    {encU : String} {errArgN v0N : Value} {v0U : Fe.Sonatina.H.Val} {word : Nat}
    {G : W} {s1 : InterpState} {w : World} {o : FOut} {frB3 : Frame} {rootsArr : Array (Option Ref)}
    {rest : List Frame}
    (hn3p1 : ecN_b3_p1 b nb3 n3 n6 n9 = some (nParam, n24, nuN, ptrN, offN, setLenN))
    (hn3p2 : ecN_b3_p2 P b nb3 n6 n24 ptrN dcN = some (msN, zbN, frpN, encN))
    (harity : arity = 0 ∨ arity = 1) (hselLt : selU < 2 ^ 32)
    (hnf : NoFlags b) (hnb3 : b.blocks[3]? = some nb3)
    (hrt0 : b.roots[0]? = some r0) (hrt1 : b.roots[1]? = some r1) (hrt2 : b.roots[2]? = some r2)
    (hnuBody : (nBodyOf P nuN).isSome = true) (hptrBody : (nBodyOf P ptrN).isSome = true)
    (hslBody : (nBodyOf P setLenN).isSome = true) (hdcBody : (nBodyOf P dcN).isSome = true)
    (hzbBody : (nBodyOf P zbN).isSome = true) (hfrpBody : (nBodyOf P frpN).isSome = true)
    (hencBody : (nBodyOf P encN).isSome = true)
    (hoffOk : ptrOffsetBytesBuiltinOk P offN = true)
    (hmsOk : mstoreBuiltinOk P msN = true)
    (hencOk : errEncodeOk P S.module encU encN arity = true)
    (herrN : (arity = 0 ∧ s1.cells[c0]? = some (some errArgN)) ∨
             (arity = 1 ∧ s1.cells[c0]? = some (some (.agg #[v0N])) ∧ ScalarEncVal v0U v0N word))
    (hB3b : frB3.body = b) (hB3blk : frB3.block = 3) (hB3st : frB3.stmt = 0)
    (hB3w : frB3.work = []) (hB3p : frB3.pending = none)
    (hB3ss : frB3.sessions = #[]) (hB3br : frB3.borrows = #[])
    (hB3r : frB3.roots = rootsArr) (hB3sz : frB3.env.size = b.values.size)
    (hrc0 : rootsArr[0]? = some (some (.cell c0 [])))
    (hrc1 : rootsArr[1]? = some (some (.cell c1 [])))
    (hrc2 : rootsArr[2]? = some (some (.cell c2 [])))
    (hsetRts : ∀ (fr : Frame) (v : ValueId) (x : Value), fr.body = b → fr.roots = rootsArr → (fr.setVal v x).roots = rootsArr)
    (hB3_0 : frB3.env[0]? = some (some (.int selU)))
    (hB3_3 : frB3.env[n3]? = some (some (.int 4)))
    (hB3_6 : frB3.env[n6]? = some (some (.int ((if arity = 0 then (0 : Nat) else 32) : Nat))))
    (hB3_9 : frB3.env[n9]? = some (some (.int ((4 + if arity = 0 then (0 : Nat) else 32) : Nat))))
    (hB3_P : frB3.env[nParam]? = some (some (.int ((if arity = 0 then (32 : Nat) else 36) : Nat))))
    (hc1 : s1.cells[c1]? = some none) (hc2 : s1.cells[c2]? = some none)
    (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2)
    (hc1_noObj : ∀ eo ∈ G.objs, eo.cell ≠ c1)
    (hU : ∀ restNu : List Frame,
      let headSize : Nat := if arity = 0 then 0 else 32
      let totalLen : Nat := 4 + headSize
      let allocLen : Nat := if arity = 0 then 32 else 36
      let sA : InterpState := { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr w.memory.size, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      let sM : InterpState := { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr w.memory.size, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      have hc2M : sM.cells[c2]? = some none := by rw [show sM.cells[c2]? = s1.cells[c2]? from Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 hc12]; exact hc2
      let sP : InterpState := { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (w.memory.size + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 }
      ∃ (G3 : W) (w1 w3 : World) (st5 : Fe.Sonatina.H.State) (e : HeapEntry) (oEnc : FOut),
        G ≤ G3 ∧ G3.spent = G.spent + align32 allocLen ∧ G3.objs = G.objs ∧
        e ∈ G3.heap ∧ e.addr = w.memory.size ∧ e.len = allocLen ∧ e.block ≠ objBlk ∧
        e.addr + 4 < 2 ^ 256 ∧ e.addr < UInt256.size ∧
        (∀ i < totalLen, Written G3 e.block i) ∧
        StRel G3 sP w3 st5 ∧ ObjBlock st5 objBlk 96 ∧
        st5.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells ∧
        st5.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells ∧
        st5.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells ∧
        ExecFunc S I encU
          (if arity = 0 then [.agg [.ptr e.block 4, .int 256 0]]
           else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) st5 oEnc ∧
        (∀ st6, oEnc = .ret [] st6 →
          ObjBlock st6 objBlk 96 →
          st6.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr e.block 0).cells →
          st6.cellsAt objBlk 32 32 = (Fe.Sonatina.H.Val.int 256 totalLen).cells →
          st6.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 allocLen).cells →
          o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st6) ∧
        ReturnsTo P (specHost regionLen creations) I nuN #[.int allocLen] #[] restNu s1 w
          (.agg #[.ptr e.addr, .int allocLen, .int allocLen]) s1 w1 ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sA w1 (.ptr e.addr) sA w1) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r' sA w1 unitValue sM w1) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r' sM w1 (.ptr e.addr) sM w1) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' sM
          { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 } (.int headSize) sM
          { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 }) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I zbN #[.ptr (e.addr + 4), .int headSize] #[] r' sM
          { w1 with memory := (Fe.Sem.natBytes (selU * 2 ^ 224) 32).write 0 w1.memory e.addr 32 } unitValue sM w3) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I frpN #[.ptr (e.addr + 4), .int headSize] #[] r' sM w3
          (.agg #[.ptr (e.addr + 4), .int headSize]) sM w3)) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    ∃ (G4 : W) (sF : InterpState) (w4 : World) (st6 : Fe.Sonatina.H.State) (e : HeapEntry) (frFin : Frame) (nr : Fe.IR.Operand),
      G ≤ G4 ∧ G4.spent = G.spent + align32 allocLen ∧ G4.objs = G.objs ∧
      e ∈ G4.heap ∧ e.len = allocLen ∧
      (∀ i < totalLen, Written G4 e.block i) ∧
      (∀ id < s1.cells.size, id ≠ c1 → id ≠ c2 → (¬ ∃ eo ∈ G.objs, eo.cell = id) → sF.cells[id]? = s1.cells[id]?) ∧
      StRel G4 sF w4 st6 ∧
      o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st6 ∧
      Steps P (specHost regionLen creations) I ⟨frB3 :: rest⟩ s1 w ⟨frFin :: rest⟩ sF w4 ∧
      frFin.body = b ∧ frFin.work = [] ∧ frFin.sessions = #[] ∧ frFin.borrows = #[] ∧
      frFin.body.blocks[frFin.block]? = some nb3 ∧ frFin.stmt = nb3.statements.size ∧
      nb3.terminator = .return (some nr) ∧
      RetVal frFin (some nr) (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) := by
  intro headSize totalLen allocLen
  -- Unpack ecN_b3_p1 (12 statements)
  unfold ecN_b3_p1 at hn3p1
  split at hn3p1; swap; · cases hn3p1
  rename_i nParam' sid18 n18 fnP sid19 n19 csNu nuN' argsNu effsNu sid20 n20 fn19
    sidS1 pS1 tyS1 op20 sidD19 n19d sid21 n21 pV1a tyV1a sid22 n22 csPtr1 ptrN' argsPtr1 effsPtr1
    sid23 n23 csOff offN' argsOff effsOff sid24 n24' fn23 sid25 n25 pB1 tyB1 provB1
    sid26 n26 csSl setLenN' argsSl effsSl sidE25 n25e hnb3p' htake12
  dsimp only at hn3p1
  generalize hp1Cond : (_ && _) = p1B at hn3p1
  cases p1B with | false => simp at hn3p1 | true =>
  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn3p1
  rcases hn3p1 with ⟨hnPe, hn24e, hnue, hptre, hoffe, hsle⟩
  subst nParam' n24' nuN' ptrN' offN' setLenN'
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, and_assoc] at hp1Cond
  rcases hp1Cond with ⟨hp1Nd, hp1Lt, hfnP, hargsNu, hfn19, hpS1, hop20, hn19d, hdrop19,
    hpV1a, hargsPtr1, hargsOff, hfn23, hpB1, hargsSl, hn25e⟩
  subst hpS1 hpV1a hpB1 n19d n25e
  have heffsNu : effsNu = #[] := by unfold callArgsIs at hargsNu; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsNu; exact hargsNu.1
  have heffsPtr1 : effsPtr1 = #[] := by unfold callArgsIs at hargsPtr1; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsPtr1; exact hargsPtr1.1
  have heffsOff : effsOff = #[] := by unfold callArgsIs at hargsOff; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsOff; exact hargsOff.1
  have heffsSl : effsSl = #[] := by unfold callArgsIs at hargsSl; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsSl; exact hargsSl.1
  subst heffsNu heffsPtr1 heffsOff heffsSl
  -- Unpack ecN_b3_p2 (15 statements)
  unfold ecN_b3_p2 at hn3p2
  split at hn3p2; swap; · cases hn3p2
  rename_i sid27 n27 pV1b tyV1b sid28 n28 csPtr2 ptrN'' argsPtr2 effsPtr2
    sid29 n29 fn0 sid30 n30 op29 tyU256 sid31 n31 c224 sid32 n32 opShlL opShlR
    sid33 n33 csMs msN' argsMs effsMs sid34 n34 csDc2 dcN' argsDc2 effsDc2
    sid35 n35 csZb zbN' argsZb effsZb sid36 n36 csFrp frpN' argsFrp effsFrp
    sidS2 pS2 tyS2 op36 sid37 n37 pV0b tyV0b sid38 n38 pV2 tyV2
    sid39 n39 csEnc encN' argsEnc effsEnc sid40 n40 pL1 tyL1 lmL1 nr hdrop12 hnb3t
  dsimp only at hn3p2
  generalize hp2Cond : (_ && _) = p2B at hn3p2
  cases p2B with | false => simp at hn3p2 | true =>
  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn3p2
  rcases hn3p2 with ⟨hmse, hzbe, hfrpe, hence⟩
  subst msN' zbN' frpN' encN'
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, and_assoc] at hp2Cond
  rcases hp2Cond with ⟨hp2Nd, hp2Lt, hpV1b, hptrN'', hargsPtr2, hfn0, hop29, htyU256, htyN29, hc224,
    hopShlL, hopShlR, htyN30, hargsMs, hdcN', hargsDc2, hargsZb, hargsFrp, hpS2, hop36,
    hpV0b, hpV2, hargsEnc, hpL1, hnr⟩
  subst hpV1b ptrN'' dcN' hpS2 hpV0b hpV2 hpL1
  have heffsPtr2 : effsPtr2 = #[] := by unfold callArgsIs at hargsPtr2; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsPtr2; exact hargsPtr2.1
  have heffsMs : effsMs = #[] := by unfold callArgsIs at hargsMs; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsMs; exact hargsMs.1
  have heffsDc2 : effsDc2 = #[] := by unfold callArgsIs at hargsDc2; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsDc2; exact hargsDc2.1
  have heffsZb : effsZb = #[] := by unfold callArgsIs at hargsZb; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsZb; exact hargsZb.1
  have heffsFrp : effsFrp = #[] := by unfold callArgsIs at hargsFrp; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsFrp; exact hargsFrp.1
  have heffsEnc : effsEnc = #[] := by unfold callArgsIs at hargsEnc; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hargsEnc; exact hargsEnc.1
  subst heffsPtr2 heffsMs heffsDc2 heffsZb heffsFrp heffsEnc
  -- Reconstruct nb3.statements.toList via take_append_drop
  have hnb3s : nb3.statements.toList = nb3.statements.toList.take 12 ++ nb3.statements.toList.drop 12 :=
    (List.take_append_drop 12 nb3.statements.toList).symm
  rw [htake12, hdrop12] at hnb3s
  have hget : ∀ k, nb3.statements[k]? = nb3.statements.toList[k]? := fun k => (Array.getElem?_toList).symm
  -- Construct concrete restNu and invoke hU!
  let restNu : List Frame :=
    { (frB3.setVal n18 (.int allocLen)).succ with work := [], pending := some ⟨.define n19, #[]⟩ } :: rest
  let sA : InterpState := { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr w.memory.size, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
  let sM : InterpState := { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr w.memory.size, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
  have hc2M : sM.cells[c2]? = some none := by rw [show sM.cells[c2]? = s1.cells[c2]? from Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 hc12]; exact hc2
  let sP : InterpState := { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (w.memory.size + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 }
  obtain ⟨G3, w1, w3, st5, e, oEnc, hleG3, hspG3, hobjsG3, heInG3, heAddr, heLen, heBlkNeObj,
      haddr4Lt, haddrLt, hwrAll, hrel5, hobj5, hc0_5, hc1_5, hc2_5, hcallEnc, hcontFin,
      hnuRet, hptrRet1, hslRet, hptrRet2, hdc2Ret, hzbRet, hfrpRet⟩ := hU restNu
  have hp1Lt' : [n18, n19, n20, n21, n22, n23, n24, n25, n26].all (· < b.values.size) = true := by
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hp1Lt ⊢
    intro v hv; exact hp1Lt v (by rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hptr1_addr : ∀ r', ReturnsTo P (specHost regionLen creations) I ptrN #[.ref (.cell c1 [])] #[] r'
      { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr e.addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 (.ptr e.addr)
      { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr e.addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 := fun r' => by have h := hptrRet1 r'; rw [← heAddr] at h; exact h
  have hsl_addr : ∀ r', ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell c1 []), .int totalLen] #[] r'
      { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr e.addr, .int allocLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 unitValue
      { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 }
      w1 := fun r' => by have h := hslRet r'; rw [← heAddr] at h; exact h
  obtain ⟨frM, hN_p1, hMb, hMblk, hMst, hMw, hMp, hMss, hMbr, hMr, hMsz, hM_0, hM_6, hM_24⟩ :=
    encodeCalldataN_b3_part1 (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (body := b) (nb3 := nb3) (r1 := r1) (c1 := c1)
      (selU := selU) (headSize := headSize) (totalLen := totalLen) (allocLen := allocLen) (addr := e.addr)
      (rest := rest) (frB3 := frB3) (rootsArr := rootsArr) (s := s1) (w := w) (w1 := w1)
      hnf hnb3 hrt1 hB3b hB3blk hB3st hB3w hB3p hB3ss hB3br hB3r hB3sz
      hB3_0 hB3_3 hB3_6 hB3_9 hB3_P hrc1 hsetRts
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      hp1Nd hp1Lt' hfnP hargsNu hfn19 hop20 hdrop19 hargsPtr1 hargsOff hfn23 hargsSl
      hoffOk haddr4Lt hc1 hnuBody hptrBody hslBody hnuRet hptr1_addr hsl_addr
  have hsM_eq : { s1 with cells := s1.cells.set c1 (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) (Array.getElem?_eq_some_iff.mp hc1).1 } = sM := by
    simp [sM, heAddr]
  rw [hsM_eq] at hN_p1
  obtain ⟨tyN29, hn29Ty, hn29Int⟩ : ∃ tyN29, b.values[n29]?.map (·.ty) = some tyN29 ∧ isIntTy P tyN29 32 false = true := by
    cases h : b.values[n29]? with | none => simp [h] at htyN29 | some vi => rw [h] at htyN29; exact ⟨vi.ty, rfl, htyN29⟩
  obtain ⟨tyN30, hn30Ty, hn30Int⟩ : ∃ tyN30, b.values[n30]?.map (·.ty) = some tyN30 ∧ isIntTy P tyN30 256 false = true := by
    cases h : b.values[n30]? with | none => simp [h] at htyN30 | some vi => rw [h] at htyN30; exact ⟨vi.ty, rfl, htyN30⟩
  obtain ⟨fr25, hN_p2, h25b, h25blk, h25st, h25w, h25p, h25ss, h25br, h25r, h25sz, h25_37, h25_38⟩ :=
    encodeCalldataN_b3_part2 (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (body := b) (nb3 := nb3) (r0 := r0) (r1 := r1) (r2 := r2)
      (n39 := n39) (n40 := n40) (c0 := c0) (c1 := c1) (c2 := c2)
      (selU := selU) (headSize := headSize) (addr := e.addr)
      (rest := rest) (frM := frM) (rootsArr := rootsArr) (sM := sM) (w1 := w1) (w3 := w3)
      hnf hnb3 hrt0 hrt1 hrt2 hMb hMblk hMst hMw hMp hMss hMbr hMr hMsz
      hM_0 hM_6 hM_24 hrc0 hrc1 hrc2 hsetRts
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl) (by rw [hget, hnb3s]; rfl)
      (by rw [hget, hnb3s]; rfl)
      hp2Nd hp2Lt hargsPtr2 hfn0 hop29 htyU256 hn29Ty hn29Int hc224 hopShlL hopShlR hn30Ty hn30Int
      hargsMs hargsDc2 hargsZb hargsFrp hop36 hmsOk hselLt haddrLt hc2M
      hptrBody hdcBody hzbBody hfrpBody hptrRet2 hdc2Ret hzbRet hfrpRet
  have hsP_eq : { sM with cells := sM.cells.set c2 (some (.agg #[.ptr (e.addr + 4), .int headSize])) (Array.getElem?_eq_some_iff.mp hc2M).1 } = sP := by
    simp [sP, heAddr]
  rw [hsP_eq] at hN_p2
  -- Call errEncode_sound with concrete restEnc
  let restEnc : List Frame := { fr25 with work := [], pending := some ⟨.define n39, #[]⟩ } :: rest
  have hfitEnc : (if arity = 0 then 4 else 36) ≤ e.len := by rw [heLen]; rcases harity with rfl | rfl <;> decide
  have hc0_sP : sP.cells[c0]? = s1.cells[c0]? := by
    have h1 : sP.cells[c0]? = sM.cells[c0]? := Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc2M).1 hc02.symm
    have h2 : sM.cells[c0]? = s1.cells[c0]? := Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 hc01.symm
    exact h1.trans h2
  have herrU_enc : (arity = 0 ∧ (if arity = 0 then [Fe.Sonatina.H.Val.agg [.ptr e.block 4, .int 256 0]]
          else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) = [.agg [.ptr e.block 4, .int 256 0]]) ∨
      (arity = 1 ∧ (if arity = 0 then [Fe.Sonatina.H.Val.agg [.ptr e.block 4, .int 256 0]]
          else [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]]) = [.agg [v0U], .agg [.ptr e.block 4, .int 256 32]] ∧
        ScalarEncVal v0U v0N word) := by
    rcases herrN with ⟨rfl, _⟩ | ⟨rfl, _, hsc⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, hsc⟩
  have herrN_sP : (arity = 0 ∧ sP.cells[c0]? = some (some errArgN)) ∨
      (arity = 1 ∧ sP.cells[c0]? = some (some (.agg #[v0N]))) := by
    rw [hc0_sP]; rcases herrN with ⟨rfl, h⟩ | ⟨rfl, h, _⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, h⟩
  have hcFrame_sP : sP.cells[c2]? = some (some (.agg #[.ptr (e.addr + 4), .int headSize])) := by
    rw [heAddr]; simp [sP, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hc2M).1]
  obtain ⟨G4, sF, w4, st6, hoEnc, hleG4, hspG4, hobjsG4, hheapG4, hcellsF, hkeep6, _hsz6, _hhr6, hrel6, hencRet⟩ :=
    errEncode_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
      (I := I) (arity := arity) (cErr := c0) (cFrame := c2) (b := e.block)
      (e := e) (errValN := errArgN) (v0U := v0U) (v0N := v0N) (word := word) (rest := restEnc)
      hencOk harity hrel5 heInG3 rfl hfitEnc herrU_enc herrN_sP (by rcases harity with rfl | rfl <;> exact hcFrame_sP) hcallEnc
  -- Finish U via hcontFin
  have hobjLt5 : objBlk < st5.blocks.size := by
    obtain ⟨blk, hblk, _⟩ := hobj5; exact (Array.getElem?_eq_some_iff.mp hblk).1
  have hblk6_obj : st6.blocks[objBlk]? = st5.blocks[objBlk]? := hkeep6 objBlk hobjLt5 heBlkNeObj.symm
  have hobj6 : ObjBlock st6 objBlk 96 := by
    obtain ⟨blk, hblk, h1, h2, h3, h4⟩ := hobj5
    exact ⟨blk, by rw [hblk6_obj]; exact hblk, h1, h2, h3, h4⟩
  have hcells6 : ∀ o' n', st6.cellsAt objBlk o' n' = st5.cellsAt objBlk o' n' := fun o' n' => by
    simp [Fe.Sonatina.H.State.cellsAt, hblk6_obj]
  have hoFin := hcontFin st6 hoEnc hobj6 (by rw [hcells6]; exact hc0_5) (by rw [hcells6]; exact hc1_5) (by rw [hcells6]; exact hc2_5)
  -- Finish N: stmt 25 (call encN), stmt 26 (load root 1), return nr
  have hsP_sz : sP.cells.size = s1.cells.size := by simp [sP, sM]
  have hc1_sP : sP.cells[c1]? = some (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) := by
    rw [show sP.cells[c1]? = sM.cells[c1]? from Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc2M).1 hc12.symm]
    rw [heAddr]; simp [sM, Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp hc1).1]
  have hc1_sF : sF.cells[c1]? = some (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) := by
    have hlt1 : c1 < sP.cells.size := by rw [hsP_sz]; exact (Array.getElem?_eq_some_iff.mp hc1).1
    have h := hcellsF c1 hlt1 (by rw [hobjsG3]; rintro ⟨eo, heo, heq⟩; exact hc1_noObj eo heo heq)
    exact h.trans hc1_sP
  have hlt2 : ∀ v ∈ [n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40], v < b.values.size := fun v hv =>
    of_decide_eq_true (List.all_eq_true.mp hp2Lt v hv)
  have hstep25 : Steps P (specHost regionLen creations) I
      ⟨fr25 :: rest⟩ sP w3 ⟨(fr25.setVal n39 unitValue).succ :: rest⟩ sF w4 := by
    have hat25 : AtStmt fr25 nb3 ⟨sid39, .define n39 (.call csEnc encN argsEnc #[])⟩ :=
      ⟨h25b ▸ hnf, by rw [h25b, h25blk]; exact hnb3, by rw [h25st, hget, hnb3s]; rfl, h25w⟩
    have hargs25 : argsEnc.mapM (fun o => fr25.value o.value) =
        (pure #[.ref (.cell c0 []), .ref (.cell c2 [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      have hlist := callArgsIs_2 hargsEnc
      obtain ⟨o0, o1, hArr, ho0, ho1⟩ := hlist
      rw [hArr]; simp [Frame.value, ho1, h25_37, h25_38]
    exact steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      hat25 hargs25 hencBody (by rw [h25sz]; exact hlt2 n39 (by simp)) h25p hencRet
  let fr26 := (fr25.setVal n39 unitValue).succ
  have hstep26 : Steps P (specHost regionLen creations) I
      ⟨fr26 :: rest⟩ sF w4 ⟨(fr26.setVal n40 (.agg #[.ptr e.addr, .int totalLen, .int allocLen])).succ :: rest⟩ sF w4 := by
    have hat26 : AtStmt fr26 nb3 ⟨sid40, .define n40 (.load ⟨.root 1, #[], tyL1⟩ lmL1)⟩ :=
      ⟨by simp [fr26, Frame.succ, Frame.setVal, h25b]; exact hnf,
       by simp [fr26, Frame.succ, Frame.setVal, h25b, h25blk, hnb3],
       by simp [fr26, Frame.succ, Frame.setVal, h25st, hget, hnb3s],
       by simp [fr26, Frame.succ, Frame.setVal, h25w]⟩
    have hfr26_r : fr26.roots = rootsArr := hsetRts fr25 n39 unitValue h25b h25r
    exact steps_load_rootK (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
      hat26 (by simp only [fr26, Frame.succ, Frame.setVal, h25b]; exact hrt1)
      (by rw [hfr26_r]; exact hrc1) hc1_sF
      (by simp [fr26, Frame.succ, Frame.setVal, h25sz]; exact hlt2 n40 (by simp))
  let frFin := (fr26.setVal n40 (.agg #[.ptr e.addr, .int totalLen, .int allocLen])).succ
  have h27 : nb3.statements.size = 27 := by rw [← Array.length_toList, hnb3s]; rfl
  have hnrVal : RetVal frFin (some nr) (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) := by
    have hv40 : n40 < fr26.env.size := by simp [fr26, Frame.succ, Frame.setVal, h25sz]; exact hlt2 n40 (by simp)
    show frFin.env[nr.value]? = some (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen]))
    rw [hnr]; exact succ_setVal_env_self fr26 hv40
  have hwrFinal : ∀ i < totalLen, Written G4 e.block i := fun i hi => by
    obtain ⟨lo, hi', hm, h1, h2⟩ := hwrAll i hi
    exact ⟨lo, hi', hleG4.2.2.1 _ hm, h1, h2⟩
  have hcellsKeep : ∀ id < s1.cells.size, id ≠ c1 → id ≠ c2 → (¬ ∃ eo ∈ G.objs, eo.cell = id) → sF.cells[id]? = s1.cells[id]? := by
    intro id hid hne1 hne2 hno
    have h1 : sF.cells[id]? = sP.cells[id]? := hcellsF id (by rw [hsP_sz]; exact hid) (by rw [hobjsG3]; exact hno)
    have h2 : sP.cells[id]? = sM.cells[id]? := Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc2M).1 hne2.symm
    have h3 : sM.cells[id]? = s1.cells[id]? := Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hc1).1 hne1.symm
    exact h1.trans (h2.trans h3)
  exact ⟨G4, sF, w4, st6, e, frFin, nr, W.le_trans hleG3 hleG4, hspG4.trans hspG3, hobjsG4.trans hobjsG3,
    by rw [hheapG4]; exact heInG3, heLen, hwrFinal, hcellsKeep, hrel6, hoFin,
    hN_p1.trans (hN_p2.trans (hstep25.trans hstep26)),
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25b],
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25w],
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25ss],
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25br],
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25b, h25blk, hnb3],
    by simp [frFin, fr26, Frame.succ, Frame.setVal, h25st, h27],
    hnb3t, hnrVal⟩

/-- Full Link 2 soundness for `std::evm::effects::encode_calldata<E>` (`arity = 0` or `1`). -/
private theorem encodeCalldata_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {arity selU : Nat}
    {errArgU : List Fe.Sonatina.H.Val} {errArgN : Value} {v0U : Fe.Sonatina.H.Val} {v0N : Value} {word : Nat}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut} {rest : List Frame}
    (hok : encodeCalldataOk P S.module gU gN arity = true)
    (harity : arity = 0 ∨ arity = 1) (hselLt : selU < 2 ^ 32)
    (herr : (arity = 0 ∧ errArgU = []) ∨
            (arity = 1 ∧ errArgU = [.agg [v0U]] ∧ errArgN = .agg #[v0N] ∧ ScalarEncVal v0U v0N word))
    (hrel : StRel G s w st)
    (hbud : st.heapReq + align32 (if arity = 0 then 32 else 36) < heapBudget)
    (hrun : ExecFunc S I gU (.int 32 selU :: errArgU) st o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    ∃ (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧ G'.spent ≤ G.spent + align32 allocLen ∧ G'.objs = G.objs ∧
      e ∈ G'.heap ∧ e.len = allocLen ∧
      (∀ i < totalLen, Written G' e.block i) ∧
      (∀ id < s.cells.size, (¬ ∃ eo ∈ G.objs, eo.cell = id) → s'.cells[id]? = s.cells[id]?) ∧
      StRel G' s' w' st' ∧
      o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int selU, errArgN] #[] rest s w
        (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) s' w' := by
  intro headSize totalLen allocLen
  unfold encodeCalldataOk at hok
  cases hfU : S.module.func? gU with | none => simp [hfU] at hok | some f =>
  cases hbN : bodyOf P gN with | none => simp [hfU, hbN] at hok | some b =>
  rw [hfU, hbN] at hok; dsimp only at hok
  cases h01 : ecU_b01 S.module f arity with | none => simp [h01] at hok | some r01 =>
  rcases r01 with ⟨v0, v1?, v2, v5, v6, v7, id4, predId, b0id, bufS, apsU, dcU⟩
  rw [h01] at hok; dsimp only at hok
  cases hb4Ok : ecU_b4 f arity v0 v1? v2 v5 v6 v7 id4 predId bufS dcU with | none => simp [hb4Ok] at hok | some rb4 =>
  rcases rb4 with ⟨nuU, ptrU, setLenU, zbU, frpU, encU⟩
  rw [hb4Ok] at hok; dsimp only at hok
  cases hn0 : ecN_b0 P b arity with | none => simp [hn0] at hok | some rn0 =>
  rcases rn0 with ⟨n3, n6, n9, apsN, dcN⟩
  cases hnb3 : b.blocks[3]? with | none => simp [hn0, hnb3] at hok | some nb3 =>
  rw [hn0, hnb3] at hok; dsimp only at hok
  cases hn3p1 : ecN_b3_p1 b nb3 n3 n6 n9 with | none => simp [hn3p1] at hok | some rp1 =>
  rcases rp1 with ⟨nParam, n24, nuN, ptrN, offN, setLenN⟩
  rw [hn3p1] at hok; dsimp only at hok
  cases hn3p2 : ecN_b3_p2 P b nb3 n6 n24 ptrN dcN with | none => simp [hn3p2] at hok | some rp2 =>
  rcases rp2 with ⟨msN, zbN, frpN, encN⟩
  rw [hn3p2] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, and_assoc] at hok
  rcases hok with ⟨hapsOk, hdcOk, hnuOk, hptrOk, hoffOk, hslOk, hmsOk, hzbOk, hfrpOk, hencOk⟩
  -- Extract nb3.params = #[nParam], nParam < b.values.size, nParam ≠ 0/n3/n6/n9 from hn3p1 (tiny!)
  obtain ⟨hnb3p, hnParam_lt, hnParam_ne⟩ :
      nb3.params = #[nParam] ∧ nParam < b.values.size ∧ (nParam ≠ 0 ∧ nParam ≠ n3 ∧ nParam ≠ n6 ∧ nParam ≠ n9) := by
    have hp := hn3p1; unfold ecN_b3_p1 at hp
    split at hp; swap; · cases hp
    rename_i np _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnp _
    dsimp only at hp
    generalize hc : (_ && _) = cb at hp
    cases cb with | false => simp at hp | true =>
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨hnpEq, _⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.nodup_cons, List.mem_cons, not_or] at hc
    have hnd := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hlt := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    rw [hnpEq] at hnp hnd hlt
    exact ⟨Array.toList_inj.mp hnp, hlt nParam (by simp),
      ⟨Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.1.2.1, Ne.symm hnd.2.2.2.1.1⟩⟩
  have herrU : (arity = 0 ∧ errArgU = []) ∨ (arity = 1 ∧ errArgU = [.agg [v0U]]) := by
    rcases herr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _, _⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have hU01 : ∀ s1 : InterpState,
      s1.cells[s.cells.size]? = some (some errArgN) →
      (∀ i < s.cells.size, s1.cells[i]? = s.cells[i]?) →
      S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256] ∧
      ((arity = 0 ∧ v1? = none) ∨ (arity = 1 ∧ ∃ v1, v1? = some v1)) ∧
      ∃ (st1 : Fe.Sonatina.H.State) (envB4 : HEnv),
        StRel G s1 w st1 ∧ ObjBlock st1 st.blocks.size 96 ∧
        st1.blocks.size = st.blocks.size + 1 ∧ st1.heapReq = st.heapReq ∧
        (∀ e ∈ G.objs, e.block ≠ st.blocks.size) ∧
        (∀ e ∈ G.heap, e.block ≠ st.blocks.size) ∧
        (∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ st.blocks.size) ∧
        envB4[v0]? = some (.int 32 selU) ∧
        (∀ v1, v1? = some v1 → envB4[v1]? = some (.agg [v0U])) ∧
        envB4[v2]? = some (.ptr st.blocks.size 0) ∧
        envB4[v5]? = some (.int 256 headSize) ∧
        envB4[v7]? = some (.int 256 totalLen) ∧
        ExecBlocks S I f envB4 (some predId) id4 st1 o ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I apsN #[.ref (.cell s.cells.size [])] #[] r' s1 w (.int headSize) s1 w) ∧
        (∀ r', ReturnsTo P (specHost regionLen creations) I dcN #[.int headSize] #[] r' s1 w (.int headSize) s1 w) := by
    intro s1 hc0 hold
    have hrel_s1 : StRel G s1 w st := hrel.cellsAgree fun eo heo => hold eo.cell (objRel_cell_lt hrel.objs heo)
    have herrN_s1 : (arity = 0 ∧ s1.cells[s.cells.size]? = some (some errArgN)) ∨
        (arity = 1 ∧ s1.cells[s.cells.size]? = some (some (.agg #[v0N]))) := by
      rcases herr with ⟨rfl, _⟩ | ⟨rfl, _, rfl, _⟩
      · exact .inl ⟨rfl, hc0⟩
      · exact .inr ⟨rfl, hc0⟩
    exact ecU_b01_sound hfU h01 harity herrU herrN_s1 hapsOk hdcOk hrel_s1 hrun
  -- Step 1: N-side enter + b0..b3
  obtain ⟨fr0, frB3, s1, r0, r1, r2, rootsArr, hnf, hrt0, hrt1, hrt2, hsetRts, hEnt, hN_to_b3,
      hs1_sz, hs1_old, hs1_c0, hs1_c1, hs1_c2,
      hB3b, hB3blk, hB3st, hB3w, hB3p, hB3ss, hB3br, hB3r, hB3sz, hrc0, hrc1, hrc2,
      hB3_0, hB3_3, hB3_6, hB3_9, hB3_P⟩ :=
    ecN_b0_sound (rest := rest) hbN hn0 harity hselLt hnb3 hnb3p hnParam_lt hnParam_ne
      (errAbiPayloadSizeOk_isBody hapsOk) (downcastUncheckedOk_isBody hdcOk)
      (fun s1' r' hc0 hold => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haps, _⟩ := hU01 s1' hc0 hold
        exact haps r')
      (fun s1' r' hc0 hold => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdc⟩ := hU01 s1' hc0 hold
        exact hdc r')
  -- Step 2: Run U-side b0..b1 on concrete s1
  obtain ⟨hbufS, hv1Shape, st1, envB4, hrel1, hobj1, hst1_sz, hst1_hr, hdisjO, hdisjH, hdisjW,
      henv0_b4, henv1_b4, henv2_b4, henv5_b4, henv7_b4, hblks4, _, _⟩ := hU01 s1 hs1_c0 hs1_old
  have hc1_noObj : ∀ eo ∈ G.objs, eo.cell ≠ s.cells.size + 1 := fun eo heo => by have := objRel_cell_lt hrel.objs heo; omega
  have hc2_noObj : ∀ eo ∈ G.objs, eo.cell ≠ s.cells.size + 2 := fun eo heo => by have := objRel_cell_lt hrel.objs heo; omega
  have hbud1 : st1.heapReq + align32 allocLen < heapBudget := by rw [hst1_hr]; exact hbud
  have herrN_s1 : (arity = 0 ∧ s1.cells[s.cells.size]? = some (some errArgN)) ∨
      (arity = 1 ∧ s1.cells[s.cells.size]? = some (some (.agg #[v0N])) ∧ ScalarEncVal v0U v0N word) := by
    rcases herr with ⟨rfl, _⟩ | ⟨rfl, _, rfl, hsc⟩
    · exact .inl ⟨rfl, hs1_c0⟩
    · exact .inr ⟨rfl, hs1_c0, hsc⟩
  -- Step 3: Run ecN_b3_sound with hU := ecU_b4_sound!
  obtain ⟨G4, sF, w4, st6, e, frFin, nr, hleG4, hspG4, hobjsG4, heInG4, heLen, hwrFin, hcellsKeep,
      hrel6, hoFin, hN_b3, hFinB, hFinW, hFinSs, hFinBr, hFinBlk, hFinSt, hnb3t, hnrVal⟩ :=
    ecN_b3_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (objBlk := st.blocks.size) (c0 := s.cells.size) (c1 := s.cells.size + 1) (c2 := s.cells.size + 2)
      (encU := encU) (errArgN := errArgN) (v0N := v0N) (v0U := v0U) (word := word)
      hn3p1 hn3p2 harity hselLt hnf hnb3 hrt0 hrt1 hrt2
      (newUninitOk_isBody hnuOk) (memBufFieldLoadOk_isBody hptrOk) (setLenOk_isBody hslOk)
      (downcastUncheckedOk_isBody hdcOk) (zeroBytesOk_isBody hzbOk)
      (abiFrameFromRawPartsOk_isBody hfrpOk) (errEncodeOk_isBody hencOk)
      hoffOk hmsOk hencOk herrN_s1
      hB3b hB3blk hB3st hB3w hB3p hB3ss hB3br hB3r hB3sz hrc0 hrc1 hrc2 hsetRts
      hB3_0 hB3_3 hB3_6 hB3_9 hB3_P hs1_c1 hs1_c2 (by omega) (by omega) (by omega) hc1_noObj
      (fun restNu => ecU_b4_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
        (I := I) (c1 := s.cells.size + 1) (c2 := s.cells.size + 2) (restNu := restNu)
        hb4Ok harity hselLt hv1Shape hbufS henv0_b4 henv1_b4 henv2_b4 henv5_b4 henv7_b4
        hnuOk hptrOk hslOk hdcOk hzbOk hfrpOk hrel1 hobj1 (by omega) hdisjO hdisjH hdisjW hbud1
        hs1_c1 hs1_c2 (by omega) hc1_noObj hc2_noObj hblks4)
  have hret : ReturnsTo P (specHost regionLen creations) I gN #[.int selU, errArgN] #[] rest s w
      (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) sF w4 :=
    ⟨fr0, s1, w, frFin, hEnt, hN_to_b3.trans hN_b3, hFinW, hFinSs, hFinBr,
      fun _ => by rw [applyFlags_eq (hFinB ▸ hnf) _]; rfl,
      nb3, some nr, hFinBlk, by rw [hFinSt]; exact Array.getElem?_eq_none (Nat.le_refl _), hnb3t, hnrVal⟩
  have hcellsAll : ∀ id < s.cells.size, (¬ ∃ eo ∈ G.objs, eo.cell = id) → sF.cells[id]? = s.cells[id]? := fun id hid hno =>
    (hcellsKeep id (by omega) (by omega) (by omega) hno).trans (hs1_old id hid)
  exact ⟨G4, sF, w4, st6, e, hleG4, Nat.le_of_eq hspG4, hobjsG4, heInG4, heLen, hwrFin, hcellsAll, hrel6, hoFin, hret⟩


/-! ### Section 4: `encode_error<E>` and top-level `revert_error<E>` soundness -/

private theorem encodeCalldataOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId} {arity : Nat}
    (h : encodeCalldataOk P U gU gN arity = true) : (nBodyOf P gN).isSome = true := by
  unfold encodeCalldataOk at h
  cases hb : bodyOf P gN with
  | none => cases hu : U.func? gU <;> simp [hb] at h
  | some b => exact isSome_of_bodyOf hb

private theorem encodeErrorOk_isBody {P : Program} {U : HModule} {gU : String} {gN : FuncId} {arity : Nat}
    (h : encodeErrorOk P U gU gN arity = true) : (nBodyOf P gN).isSome = true := by
  unfold encodeErrorOk at h
  cases hb : bodyOf P gN with
  | none => cases hu : uSingleBlock? U gU <;> simp [hb] at h
  | some b => exact isSome_of_bodyOf hb

private theorem memBufFieldValOk_isBody {P : Program} {U : HModule} {fidx : Nat} {gU : String} {gN : FuncId}
    (h : memBufFieldValOk P U fidx gU gN = true) : (nBodyOf P gN).isSome = true := by
  unfold memBufFieldValOk at h
  simp only [Bool.and_eq_true] at h
  have hn := h.2
  cases hb : bodyOf P gN with
  | none => simp [hb] at hn
  | some b => exact isSome_of_bodyOf hb

/-- Soundness of `std::evm::effects::encode_error<E>` (`arity = 0` or `1`). -/
private theorem encodeError_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {arity : Nat}
    {vs : List Fe.Sonatina.H.Val} {errArgN : Value} {v0U : Fe.Sonatina.H.Val} {v0N : Value} {word : Nat}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut} {rest : List Frame}
    (hok : encodeErrorOk P S.module gU gN arity = true)
    (harity : arity = 0 ∨ arity = 1)
    (herr : (arity = 0 ∧ vs = []) ∨
            (arity = 1 ∧ vs = [.agg [v0U]] ∧ errArgN = .agg #[v0N] ∧ ScalarEncVal v0U v0N word))
    (hrel : StRel G s w st)
    (hbud : st.heapReq + align32 (if arity = 0 then 32 else 36) < heapBudget)
    (hrun : ExecFunc S I gU vs st o) :
    let headSize : Nat := if arity = 0 then 0 else 32
    let totalLen : Nat := 4 + headSize
    let allocLen : Nat := if arity = 0 then 32 else 36
    ∃ (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧ G'.spent ≤ G.spent + align32 allocLen ∧ G'.objs = G.objs ∧
      e ∈ G'.heap ∧ e.len = allocLen ∧
      (∀ i < totalLen, Written G' e.block i) ∧
      (∀ id < s.cells.size, (¬ ∃ eo ∈ G.objs, eo.cell = id) → s'.cells[id]? = s.cells[id]?) ∧
      StRel G' s' w' st' ∧
      o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[errArgN] #[] rest s w
        (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) s' w' := by
  intro headSize totalLen allocLen
  unfold encodeErrorOk at hok
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at hok
  | some p =>
  rcases p with ⟨uParams, b1⟩
  cases hbN : bodyOf P gN with
  | none => simp [hu, hbN] at hok
  | some b =>
  rw [hu, hbN] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i ecU selU blk huArgEq hblk0
  simp only [Bool.and_eq_true] at hrest
  obtain ⟨_, hsts⟩ := hrest
  split at hsts; swap; · cases hsts
  rename_i sid1 n1 cSel sid2 n2 fn0 sid3 n3 csEc ecN argsEc effsEc nr hstL htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hn1⟩, hn2⟩, hn3⟩, hcSel⟩, hfn0⟩, hargsEc⟩, hnr⟩, hecOk⟩ := hsts
  have hndList : (0 : Nat) ≠ n1 ∧ (0 : Nat) ≠ n2 ∧ (0 : Nat) ≠ n3 ∧ n1 ≠ n2 ∧ n1 ≠ n3 ∧ n2 ≠ n3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1⟩
  have hfl : NoFlags b := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : b.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt : 1 ≤ b.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  -- Extract U-side block shape and selU < 2^32
  have huShape : selU < 2 ^ 32 ∧ ∃ v3 sn3 ecArgsU,
      b1.body = [⟨[(v3, .struct sn3)], .base (.call ecU ecArgsU)⟩] ∧
      b1.term = .base (.ret [.var v3]) ∧
      ((arity = 0 ∧ uParams = [] ∧ ecArgsU = [.imm 32 selU]) ∨
       (arity = 1 ∧ ∃ v0 sn0, uParams = [(v0, .struct sn0)] ∧ ecArgsU = [.imm 32 selU, .var v0])) := by
    split at huArgEq
    · rename_i v3 sn3 ecU' selU' v3' hbd1 htm1
      split at huArgEq; swap; · cases huArgEq
      rename_i hc
      simp only [decide_eq_true_eq] at hc
      injection huArgEq with hp; simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hec, hsel⟩; rcases hc with ⟨hv3, hsl⟩
      subst ecU' selU' v3'
      exact ⟨hsl, v3, sn3, [.imm 32 selU], hbd1, htm1, .inl ⟨rfl, rfl, rfl⟩⟩
    · rename_i v0 sn0 v3 sn3 ecU' selU' a0 v3' hbd1 htm1
      split at huArgEq; swap; · cases huArgEq
      rename_i hc
      simp only [decide_eq_true_eq] at hc
      injection huArgEq with hp; simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hec, hsel⟩; rcases hc with ⟨⟨ha0, hv3⟩, hsl⟩
      subst ecU' selU' a0 v3'
      exact ⟨hsl, v3, sn3, [.imm 32 selU, .var v0], hbd1, htm1, .inr ⟨rfl, v0, sn0, rfl, rfl⟩⟩
    · cases huArgEq
  obtain ⟨hselLt, v3, sn3, ecArgsU, hbd1, htm1, huArgs⟩ := huShape
  -- Step N-side: enter + const cSel + forward fn0
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := errArgN) hbN hsb (fun _ _ hc => by simp at hc)
  let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 errArgN
  have hst0 : blk.statements[0]? = some ⟨sid1, .define n1 (.const cSel)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst1 : blk.statements[1]? = some ⟨sid2, .define n2 (.forward fn0)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst2 : blk.statements[2]? = some ⟨sid3, .define n3 (.call csEc ecN argsEc effsEc)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst3 : blk.statements[3]? = none := by rw [← Array.getElem?_toList, hstL]; rfl
  have hfr0_0 : fr0.env[0]? = some (some errArgN) := by
    simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal, frame0]
  have hat0 : AtStmt fr0 blk ⟨sid1, .define n1 (.const cSel)⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], hst0, rfl⟩
  have hstep0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal n1 (.int selU)).succ :: rest⟩ s w :=
    step_define_const hat0 (sconstU32?_evalExpr hcSel) (by rw [hfr0_sz]; exact hn1)
  let fr1 := (fr0.setVal n1 (.int selU)).succ
  have hfr1_0 : fr1.env[0]? = some (some errArgN) := by
    rw [succ_setVal_env_ne _ hndList.1, hfr0_0]
  have hfr1_n1 : fr1.env[n1]? = some (some (.int selU)) :=
    succ_setVal_env_self _ (by rw [hfr0_sz]; exact hn1)
  have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, hfr0_sz]
  have hat1 : AtStmt fr1 blk ⟨sid2, .define n2 (.forward fn0)⟩ :=
    ⟨hfl, by simp [fr1, fr0, frame0, hentb, hblk0], hst1, rfl⟩
  have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
      ⟨(fr1.setVal n2 errArgN).succ :: rest⟩ s w :=
    step_define_forward hat1 (by rw [hfn0]; exact hfr1_0) (by rw [hfr1_sz]; exact hn2)
  let fr2 := (fr1.setVal n2 errArgN).succ
  have hfr2_n1 : fr2.env[n1]? = some (some (.int selU)) := by
    rw [succ_setVal_env_ne _ hndList.2.2.2.1, hfr1_n1]
  have hfr2_n2 : fr2.env[n2]? = some (some errArgN) :=
    succ_setVal_env_self _ (by rw [hfr1_sz]; exact hn2)
  have hfr2_sz : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, hfr1_sz]
  let restEc : List Frame := { fr2 with work := [], pending := some ⟨.define n3, #[]⟩ } :: rest
  -- Step U-side: uSingleBlock_exec + call ecU
  obtain ⟨f, env0, hfU, hfp, _, hfb1, hph1, hbv, hblks⟩ := uSingleBlock_exec hu hrun
  obtain ⟨envP, bo, henter, hbd', hres⟩ := hblocks_step_phis_re hfb1 hblks
  have henvP : envP = env0 := by simp [Fe.Sonatina.H.enter, bindVals, hph1] at henter; exact henter.symm
  subst envP
  rw [hbd1] at hbd'
  have hevEc : ecArgsU.mapM (evalOp env0) = some (.int 32 selU :: vs) := by
    rcases huArgs with ⟨rfl, _, heca⟩ | ⟨rfl, v0, sn0, hup, heca⟩
    · rcases herr with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
      rw [heca]; simp [evalOp]
    · rcases herr with ⟨h, _⟩ | ⟨_, rfl, _, _⟩; · cases h
      rw [hup] at hbv
      have heq := bindVals_one_insert hbv
      rw [heca, heq]; simp [evalOp]
  obtain ⟨oEc, hcallEc, hcontEc⟩ := hbody_call_re hbd' hevEc
  obtain ⟨G', s', w', st', e, hle, hsp, hobjs, heIn, heLen, hwr, hcells, hrel', hoEc, hretEc⟩ :=
    encodeCalldata_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (v0U := v0U) (v0N := v0N) (word := word) (rest := restEc)
      hecOk harity hselLt herr hrel hbud hcallEc
  rw [hoEc] at hcontEc
  obtain ⟨env1, hbv1, hnil⟩ := hcontEc
  have hcont := hbody_nil_eq hnil; rw [hcont] at hres
  have henv1 : env1[v3]? = some (.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]) := by
    have heq := bindVals_one_insert hbv1
    rw [heq]; simp [totalLen, allocLen, headSize]
  have hoFin : o = .ret [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]] st' := by
    rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htm1] at ht; simp [stepTerm, evalOp, henv1] at ht
    · rw [htm1] at ht; simp [stepTerm, evalOp, henv1] at ht; subst ht; exact ho
    · rw [htm1] at ht; simp [stepTerm, evalOp, henv1] at ht
  -- Step N-side: call ecN + return nr
  have ⟨heffsEc, hargsEcL⟩ : effsEc = #[] ∧ argsEc.toList.map (·.value) = [n1, n2] := by
    unfold callArgsIs at hargsEc
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hargsEc
    exact hargsEc
  subst heffsEc
  have hat2 : AtStmt fr2 blk ⟨sid3, .define n3 (.call csEc ecN argsEc #[])⟩ :=
    ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hblk0], hst2, rfl⟩
  have hargsEv : (argsEc.mapM (fun op => fr2.value op.value) : InterpM Fe.EVM.Env World (Array Value)) =
      pure #[.int selU, errArgN] := by
    cases hL : argsEc.toList with
    | nil => simp [hL] at hargsEcL
    | cons a0 l1 =>
      cases l1 with
      | nil => simp [hL] at hargsEcL
      | cons a1 l2 =>
        cases l2 with
        | cons _ _ => simp [hL] at hargsEcL
        | nil =>
          simp only [hL, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargsEcL
          have hArr : argsEc = #[a0, a1] := by have := congrArg List.toArray hL; simpa using this
          rw [hArr, Array.mapM_eq_mapM_toList]
          simp [Frame.value, hargsEcL.1, hargsEcL.2, hfr2_n1, hfr2_n2]
  have hstep2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w
      ⟨(fr2.setVal n3 (.agg #[.ptr e.addr, .int totalLen, .int allocLen])).succ :: rest⟩ s' w' :=
    steps_call_body_define hat2 hargsEv (encodeCalldataOk_isBody hecOk) (by rw [hfr2_sz]; exact hn3) rfl hretEc
  let fr3 := (fr2.setVal n3 (.agg #[.ptr e.addr, .int totalLen, .int allocLen])).succ
  have hfr3_n3 : fr3.env[nr.value]? = some (some (.agg #[.ptr e.addr, .int totalLen, .int allocLen])) := by
    rw [hnr]; exact succ_setVal_env_self _ (by rw [hfr2_sz]; exact hn3)
  have hretN : ReturnsTo P (specHost regionLen creations) I gN #[errArgN] #[] rest s w
      (.agg #[.ptr e.addr, .int totalLen, .int allocLen]) s' w' :=
    ⟨fr0, s, w, fr3, hEnt,
      .step hstep0 (.step hstep1 hstep2),
      rfl, rfl, rfl,
      fun _ => by rw [applyFlags_eq (fr := fr3) hfl _]; rfl,
      blk, some nr, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
      by simpa [fr3, fr2, fr1, fr0, frame0] using hst3, htmN, hfr3_n3⟩
  exact ⟨G', s', w', st', e, hle, hsp, hobjs, heIn, heLen, hwr, hcells, hrel', hoFin, hretN⟩

/-- `Frame.setVal` preserves `.roots` when the body has 1 local-slot root. -/
private theorem setVal_roots_eq1 {b : Body} {rt0 : RootInfo}
    (hroots : b.roots = #[rt0])
    (hk0 : (match rt0.kind with | .localSlot _ => true | _ => false) = true)
    (fr : Frame) (hb : fr.body = b) (hrts : fr.roots = #[some (.cell c0 [])]) (v : ValueId) (val : Value) :
    (fr.setVal v val).roots = #[some (.cell c0 [])] := by
  dsimp only [Frame.setVal]
  rw [hb, hroots, hrts]
  cases hk0' : rt0.kind <;> first | (simp [hk0'] at hk0; done) | simp [Array.zip, hk0']

/-- `EnterOk` for `revert_error<E>`: 1 value param (`0`), 1 local-slot root (`c0 = s.cells.size`). -/
private theorem revertErrorN_enter {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {errArgN : Value} {effects : Array (Nat × Ref)} {s : InterpState} {w : World}
    {rt0 : RootInfo} {sp0 : AddressSpace} {vi0 : Fe.IR.ValueInfo}
    (hfn : bodyOf P fid = some b)
    (hp : b.paramCount = 1) (hroots : b.roots = #[rt0])
    (hins : b.inputs = #[⟨.param 0 sp0 false, .value 0⟩])
    (hvi0 : b.values[0]? = some vi0)
    (hty0 : P.types[vi0.ty]?.isSome = true) (hcap0 : capTy P vi0.ty = false)
    (hrt0 : (match rt0.kind with | .localSlot _ => true | _ => false) = true)
    (hfl : NoFlags b) :
    let s0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
    let fr0 : Frame := (frame0 fid b effects s.cells.size).setVal 0 errArgN
    EnterOk P host I fid #[errArgN] effects s w fr0 s0 w := by
  intro s0 fr0
  have hnb := hfn
  unfold bodyOf nBodyOf at hnb
  cases hfunc : P.funcs[fid]? with
  | none => simp [hfunc] at hnb
  | some func =>
    rw [hfunc] at hnb
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hnb
    | body owner proj dimpl res body' =>
      simp [hfk] at hnb; subst body'
      have hbrL : b.roots.toList = [rt0] := by rw [hroots]
      have ha0 : allocRoot effects rt0 = true ∧ rootRefAt effects s.cells.size rt0 = some (.cell s.cells.size []) := by
        cases hk : rt0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (simp [hk] at hrt0)
      let frInit := frame0 fid b effects s.cells.size
      have hfrInit :
          Frame.mk fid b b.entry 0 (Array.replicate b.values.size none)
            #[some (.cell s.cells.size [])] #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) = frInit := by
        simp [frInit, frame0, rootsFrom, hbrL, ha0.2]
      have hflEq : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
        applyFlags_eq (fr := frInit) hfl _
      have hmat0 : (materialize P vi0.ty errArgN : InterpM Fe.EVM.Env World Value) = pure errArgN :=
        materialize_nonCap hty0 hcap0
      have h0lt : 0 < b.values.size := (Array.getElem?_eq_some_iff.mp hvi0).1
      have hdef0 : (frInit.define 0 errArgN : InterpM Fe.EVM.Env World Frame) = pure fr0 :=
        define_eq (fr := frInit) (by show 0 < (Array.replicate b.values.size (none : Option Value)).size; simp [h0lt])
      have hmap1 : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
          (#[rt0].mapM f) = (do let a ← f rt0; pure #[a]) := by
        intro f; simp [Array.mapM_eq_mapM_toList]
      have hncRun : ∀ (ty : TypeId) (st : InterpState),
          ((some <$> (Ref.cell · []) <$> newCell ty none : InterpM Fe.EVM.Env World (Option Ref)).run st) =
          pure (some (.cell st.cells.size []), { st with cells := st.cells.push none, tys := st.tys.push ty }) := fun _ _ => rfl
      have hfold1 : ∀ (f : Frame → Input → InterpM Fe.EVM.Env World Frame) (fr : Frame) (i0 : Input),
          (#[i0].foldlM f fr) = f fr i0 := by
        intro f fr i0; simp
      have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
        simp [Frame.valueTy, frInit, frame0, hvi0]
      unfold EnterOk enter
      simp only [hfunc, hfk, hp, show (#[errArgN]).size = 1 from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind,
        hroots, hmap1, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      cases hk0' : rt0.kind <;>
        first | (simp [hk0'] at hrt0; done) |
          (simp only [hncRun, pure_bind, hins, hfold1,
            show (#[errArgN])[0]? = some errArgN from rfl,
            expectSome_some,
            StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure, Fe.M.exec_pure]
           rw [hfrInit, hflEq]
           simp only [StateT.run_pure, ExceptT.run_pure, hvt0, pure_bind]
           cases errArgN with
           | ref r =>
             cases r with
             | host hk => cases hk <;> simp [hmat0, hdef0, Fe.M.exec_pure, s0]
             | _ => simp [hmat0, hdef0, Fe.M.exec_pure, s0]
           | _ => simp [hmat0, hdef0, Fe.M.exec_pure, s0])

/-- Soundness of `std::evm::effects::revert_error<E>` (`arity = 0` or `1`). -/
theorem revertError_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {B : Budgets} {r : FnRec} {fid : FuncId} {nparams : List Class} {unw : Bool}
    {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} {o : FOut} {rest : List Frame}
    (hok : revertErrorOk P S.module B r = true)
    (horig : r.origin = .body fid nparams unw)
    (hbud : G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold revertErrorOk at hok
  rw [horig] at hok; dsimp only at hok
  cases unw with
  | true => cases hok
  | false =>
  dsimp only at hok
  split at hok; swap; · cases hok
  rename_i arity f0 b harityEq hfU hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hrArity, _⟩, hrest⟩ := hok
  cases hu : uSingleBlock? S.module r.symbol with
  | none => simp [hu] at hrest
  | some uP =>
  rcases uP with ⟨uParams, b1⟩
  rw [hu] at hrest; dsimp only at hrest
  split at hrest; swap; · cases hrest
  rename_i eeU ptrU lenU huOkEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbEnt, hbPc⟩, _⟩, hbRts⟩, hbIns⟩, hnfB⟩, _⟩, hrt0Ok⟩, hin0Ok⟩, hblkOk⟩ := hrest
  have hnf : NoFlags b := simpleNoFlags_noFlags hnfB
  cases hrt0 : b.roots[0]? with
  | none => simp [hrt0] at hrt0Ok
  | some rt0 =>
  rw [hrt0] at hrt0Ok; dsimp only at hrt0Ok
  have hrootsEq : b.roots = #[rt0] := by
    apply Array.ext (by simp [hbRts])
    intro i hi _
    match i with
    | 0 =>
      have := Array.getElem?_eq_getElem (show 0 < b.roots.size by omega)
      rw [hrt0] at this; exact (Option.some.inj this).symm
    | n + 1 => omega
  -- Extract inputs and vi0
  have hinInfo : ∃ sp0 vi0, b.inputs = #[⟨.param 0 sp0 false, .value 0⟩] ∧
      b.values[0]? = some vi0 ∧ P.types[vi0.ty]?.isSome = true ∧ capTy P vi0.ty = false := by
    generalize hInL : b.inputs.toList = ins at hin0Ok
    split at hin0Ok; swap; · cases hin0Ok
    rename_i sp0
    cases hvi0 : b.values[0]? with
    | none => simp [hvi0] at hin0Ok
    | some vi0 =>
      rw [hvi0] at hin0Ok; dsimp only at hin0Ok
      cases hti0 : P.types[vi0.ty]? with
      | none => simp [hti0] at hin0Ok
      | some ti0 =>
        rw [hti0] at hin0Ok; dsimp only at hin0Ok
        have hcap0 : capTy P vi0.ty = false := by
          unfold capTy; rw [hti0]; cases htk : ti0.kind <;> simp [htk] at hin0Ok ⊢
        have hinsArr : b.inputs = #[⟨.param 0 sp0 false, .value 0⟩] := by
          have := congrArg List.toArray hInL; simpa using this
        exact ⟨sp0, vi0, hinsArr, rfl, by simp [hti0], hcap0⟩
  obtain ⟨sp0, vi0, hinsEq, hvi0, hty0Is, hcap0⟩ := hinInfo
  -- Extract block 0
  cases hblk0 : b.blocks[0]? with
  | none => simp [hblk0] at hblkOk
  | some blk =>
  rw [hblk0] at hblkOk; dsimp only at hblkOk
  simp only [Bool.and_eq_true] at hblkOk
  obtain ⟨_, hsts⟩ := hblkOk
  split at hsts; swap; · cases hsts
  rename_i sid1 n1 fn0 sid2 n2 csEe eeN argsEe effsEe sid3 n3 fn2
           sid4 pS0 tyS0 op3 sidD2 n2d sid5 n4 pV0a tyV0a sid6 n5 csPtr ptrN argsPtr effsPtr
           sid7 n6 pV0b tyV0b sid8 n7 csLen lenN argsLen effsLen sid9 n8 op7 tyU256
           sid10 n9 csRev revN argsRev effsRev hstL htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, List.all_eq_true] at hsts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hltN⟩, hfn0⟩, hargsEe⟩, hfn2⟩, hpS0⟩, hop3⟩, hn2d⟩, hdropOk⟩,
      hpV0a⟩, hargsPtr⟩, hpV0b⟩, hargsLen⟩, hop7⟩, htyU256⟩, htyN7⟩, hargsRev⟩,
      heeOk⟩, hptrOk⟩, hlenOk⟩, hrevOk⟩ := hsts
  subst hpS0 hpV0a hpV0b n2d
  -- Extract arity, budget, and argument relation from arityEq + ArgsRelB
  have hArgsInfo :
      (arity = 0 ∨ arity = 1) ∧
      align32 (if arity = 0 then 32 else 36) ≤ budgetOf B r.symbol ∧
      ∃ errArgN v0U v0N word,
        args = #[errArgN] ∧
        ((arity = 0 ∧ vs = []) ∨
         (arity = 1 ∧ vs = [.agg [v0U]] ∧ errArgN = .agg #[v0N] ∧ ScalarEncVal v0U v0N word)) := by
    have hargsSz : args.size = 1 := by rw [ha.1, hrArity]
    have hargsEq : args = #[args[0]!] := by
      apply Array.ext (by simp [hargsSz])
      intro i hi _; match i with
      | 0 => exact (getElem!_pos args 0 (by omega)).symm
      | n + 1 => omega
    cases hparams : r.params with
    | nil =>
      rw [hparams] at harityEq; dsimp only at harityEq
      split at harityEq; swap; · cases harityEq
      rename_i h32
      injection harityEq with h0; subst h0
      have hvsNil : vs = [] := by
        have hlen := ha.2.1; rw [hparams] at hlen; exact List.eq_nil_of_length_eq_zero hlen
      exact ⟨.inl rfl, by simpa [align32] using h32, args[0]!, .int 256 0, .int 0, 0, hargsEq, .inl ⟨rfl, hvsNil⟩⟩
    | cons p0 ps =>
      rw [hparams] at harityEq
      rcases p0 with ⟨inp0, cls0⟩
      cases inp0 with
      | effect _ => simp at harityEq
      | param idx =>
        cases idx with
        | succ _ => simp at harityEq
        | zero =>
          cases cls0 with
          | agg fcs =>
            cases fcs with
            | nil => simp at harityEq
            | cons fc fcs' =>
              cases fcs' with
              | cons _ _ => simp at harityEq
              | nil =>
                cases ps with
                | cons _ _ => simp at harityEq
                | nil =>
                  cases hfc64 : (isRevertScalarClass fc && decide (64 ≤ budgetOf B r.symbol)) with
                  | false => simp [hfc64] at harityEq
                  | true =>
                    simp only [hfc64, ↓reduceIte, Option.some.injEq] at harityEq
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfc64
                    obtain ⟨hfc, h64⟩ := hfc64
                    subst arity
                    have hvsLen : vs.length = 1 := by have := ha.2.1; rw [hparams] at this; exact this
                    cases vs with
                    | nil => simp at hvsLen
                    | cons x0 xs =>
                      cases xs with
                      | cons _ _ => simp at hvsLen
                      | nil =>
                        have hin0 : InputRelB G s args effects ⟨.param 0, .agg (.cons fc .nil)⟩ x0 :=
                          ha.2.2.1 0 _ _ (by simp [hparams]) rfl
                        obtain ⟨a0, ha0get, hvRel⟩ := hin0
                        have ha0eq : a0 = args[0]! := by
                          rw [hargsEq] at ha0get; simp at ha0get; exact ha0get.symm
                        subst ha0eq
                        cases hx0 : x0 with
                        | agg fUs =>
                          cases ha0v : args[0]! with
                          | agg fNs =>
                            cases hfl : fNs.toList with
                            | nil => simp [ValRel, FieldsRel, hx0, ha0v, hfl] at hvRel
                            | cons v0N l =>
                              cases l with
                              | cons _ _ => cases fUs <;> simp [ValRel, FieldsRel, hx0, ha0v, hfl] at hvRel
                              | nil =>
                                have hfNsEq : fNs = #[v0N] := by have := congrArg List.toArray hfl; simpa using this
                                cases fUs with
                                | nil => simp [ValRel, FieldsRel, hx0, ha0v, hfl] at hvRel
                                | cons v0U fUs' =>
                                  cases fUs' with
                                  | cons _ _ => simp [ValRel, FieldsRel, hx0, ha0v, hfl] at hvRel
                                  | nil =>
                                    simp only [ValRel, FieldsRel, hx0, ha0v, hfl, and_true] at hvRel
                                    obtain ⟨word, hsc⟩ := valRel_scalarEnc (isRevertScalarClass_to_enc hfc) hvRel
                                    refine ⟨.inr rfl, by simpa [align32] using h64, args[0]!, v0U, v0N, word, hargsEq,
                                      .inr ⟨rfl, rfl, by rw [ha0v, hfNsEq], hsc⟩⟩
                          | _ => simp [ValRel, hx0, ha0v] at hvRel
                        | _ => simp [ValRel, hx0] at hvRel
          | _ => simp at harityEq
  obtain ⟨harity, hbudLe, errArgN, v0U, v0N, word, hargsEq, herr⟩ := hArgsInfo
  let headSize : Nat := if arity = 0 then 0 else 32
  let totalLen : Nat := 4 + headSize
  let allocLen : Nat := if arity = 0 then 32 else 36
  -- Extract U-side block shape
  have huShape : ∃ v2 v3 v4 sn2 eeArgsU,
      b1.body = [⟨[(v2, .struct sn2)], .base (.call eeU eeArgsU)⟩,
                 ⟨[(v3, .int 256)], .base (.call ptrU [.var v2])⟩,
                 ⟨[(v4, .int 256)], .base (.call lenU [.var v2])⟩] ∧
      b1.term = .base (.evmRevert (.var v3) (.var v4)) ∧
      v3 ≠ v2 ∧ v4 ≠ v2 ∧ v4 ≠ v3 ∧
      ((arity = 0 ∧ uParams = [] ∧ eeArgsU = []) ∨
       (arity = 1 ∧ ∃ v0 sn0, uParams = [(v0, .struct sn0)] ∧ eeArgsU = [.var v0])) := by
    split at huOkEq
    · rename_i v2 sn2 eeU' v3 ptrU' a2p v4 lenU' a2l a3 a4 hbd1 htm1
      split at huOkEq; swap; · cases huOkEq
      rename_i hc
      simp only [decide_eq_true_eq] at hc
      injection huOkEq with hp; simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hee, hptr, hlen⟩
      rcases hc with ⟨⟨⟨⟨ha2p, ha2l⟩, ha3⟩, ha4⟩, hndU⟩
      subst eeU' ptrU' lenU' a2p a2l a3 a4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndU
      exact ⟨v2, v3, v4, sn2, [], hbd1, htm1, Ne.symm hndU.1.1, Ne.symm hndU.1.2, Ne.symm hndU.2.1, .inl ⟨rfl, rfl, rfl⟩⟩
    · rename_i v0 sn0 v2 sn2 eeU' a0 v3 ptrU' a2p v4 lenU' a2l a3 a4 hbd1 htm1
      split at huOkEq; swap; · cases huOkEq
      rename_i hc
      simp only [decide_eq_true_eq] at hc
      injection huOkEq with hp; simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hee, hptr, hlen⟩
      rcases hc with ⟨⟨⟨⟨⟨ha0, ha2p⟩, ha2l⟩, ha3⟩, ha4⟩, hndU⟩
      subst eeU' ptrU' lenU' a0 a2p a2l a3 a4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndU
      exact ⟨v2, v3, v4, sn2, [.var v0], hbd1, htm1, Ne.symm hndU.2.1.1, Ne.symm hndU.2.1.2, Ne.symm hndU.2.2.1,
        .inr ⟨rfl, v0, sn0, rfl, rfl⟩⟩
    · cases huOkEq
  obtain ⟨v2, v3, v4, sn2, eeArgsU, hbd1, htm1, hv32, hv42, hv43, huArgs⟩ := huShape
  -- N-side enter + forward fn0
  let s0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
  let fr0 : Frame := (frame0 fid b effects s.cells.size).setVal 0 errArgN
  have hEnt : EnterOk P (specHost regionLen creations) I fid #[errArgN] effects s w fr0 s0 w :=
    revertErrorN_enter hbN hbPc hrootsEq hinsEq hvi0 hty0Is hcap0 hrt0Ok hnf
  have hrel0 : StRel G s0 w hs :=
    StRel.cellsAgree hrel (fun eo heo => by
      have hlt := objRel_cell_lt hrel.objs heo
      simp only [s0, Array.getElem?_push, show eo.cell ≠ s.cells.size by omega, ↓reduceIte])
  -- Helper bounds and distinctness for N-side values
  have hltV : ∀ x ∈ [0, n1, n2, n3, n4, n5, n6, n7, n8, n9], x < b.values.size := fun x hx => by
    have := hltN x hx; simpa using this
  have h0lt : 0 < b.values.size := hltV 0 (by simp)
  have hn1lt : n1 < b.values.size := hltV n1 (by simp)
  have hn2lt : n2 < b.values.size := hltV n2 (by simp)
  have hn3lt : n3 < b.values.size := hltV n3 (by simp)
  have hn4lt : n4 < b.values.size := hltV n4 (by simp)
  have hn5lt : n5 < b.values.size := hltV n5 (by simp)
  have hn6lt : n6 < b.values.size := hltV n6 (by simp)
  have hn7lt : n7 < b.values.size := hltV n7 (by simp)
  have hn8lt : n8 < b.values.size := hltV n8 (by simp)
  have hn9lt : n9 < b.values.size := hltV n9 (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndN
  have hfr0_roots : fr0.roots = #[some (.cell s.cells.size [])] := by
    have ha0 : rootRefAt effects s.cells.size rt0 = some (.cell s.cells.size []) := by
      cases hk : rt0.kind <;> first | (simp [rootRefAt, hk]; done) | (simp [hk] at hrt0Ok)
    have hbrL : b.roots.toList = [rt0] := by rw [hrootsEq]
    have hinitR : (frame0 fid b effects s.cells.size).roots = #[some (.cell s.cells.size [])] := by
      simp [frame0, rootsFrom, hbrL, ha0]
    exact setVal_roots_eq1 hrootsEq hrt0Ok _ rfl hinitR 0 errArgN
  have hfr0_0 : fr0.env[0]? = some (some errArgN) := by
    simp [fr0, Frame.setVal, frame0, h0lt]
  have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal, frame0]
  have hst0 : blk.statements[0]? = some ⟨sid1, .define n1 (.forward fn0)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst1 : blk.statements[1]? = some ⟨sid2, .define n2 (.call csEe eeN argsEe effsEe)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst2 : blk.statements[2]? = some ⟨sid3, .define n3 (.forward fn2)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst3 : blk.statements[3]? = some ⟨sid4, .store ⟨.root 0, #[], tyS0⟩ op3⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst4 : blk.statements[4]? = some ⟨sidD2, .drop (.value n2)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst5 : blk.statements[5]? = some ⟨sid5, .define n4 (.makeView ⟨.root 0, #[], tyV0a⟩ .read)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst6 : blk.statements[6]? = some ⟨sid6, .define n5 (.call csPtr ptrN argsPtr effsPtr)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst7 : blk.statements[7]? = some ⟨sid7, .define n6 (.makeView ⟨.root 0, #[], tyV0b⟩ .read)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst8 : blk.statements[8]? = some ⟨sid8, .define n7 (.call csLen lenN argsLen effsLen)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst9 : blk.statements[9]? = some ⟨sid9, .define n8 (.scalarCast op7 tyU256)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  have hst10 : blk.statements[10]? = some ⟨sid10, .define n9 (.call csRev revN argsRev effsRev)⟩ := by rw [← Array.getElem?_toList, hstL]; rfl
  -- N Step 0: forward fn0 -> n1
  have hat0 : AtStmt fr0 blk ⟨sid1, .define n1 (.forward fn0)⟩ :=
    ⟨hnf, by simp [fr0, frame0, hbEnt, hblk0], hst0, rfl⟩
  have hstep0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s0 w
      ⟨(fr0.setVal n1 errArgN).succ :: rest⟩ s0 w :=
    step_define_forward hat0 (by rw [hfn0]; exact hfr0_0) (by rw [hfr0_sz]; exact hn1lt)
  let fr1 := (fr0.setVal n1 errArgN).succ
  have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, hfr0_sz]
  have hfr1_n1 : fr1.env[n1]? = some (some errArgN) := succ_setVal_env_self _ (by rw [hfr0_sz]; exact hn1lt)
  have hfr1_roots : fr1.roots = #[some (.cell s.cells.size [])] := setVal_roots_eq1 hrootsEq hrt0Ok fr0 rfl hfr0_roots n1 errArgN
  let restEe : List Frame := { fr1 with work := [], pending := some ⟨.define n2, #[]⟩ } :: rest
  -- Step U-side: uSingleBlock_exec
  obtain ⟨f, env0, hfU', hfp, _, hfb1, hph1, hbv, hblks⟩ := uSingleBlock_exec hu hrun
  obtain ⟨envP, bo, henter, hbd', hres⟩ := hblocks_step_phis_re hfb1 hblks
  have henvP : envP = env0 := by simp [Fe.Sonatina.H.enter, bindVals, hph1] at henter; exact henter.symm
  subst envP
  rw [hbd1] at hbd'
  have hevEe : eeArgsU.mapM (evalOp env0) = some vs := by
    rcases huArgs with ⟨rfl, _, heea⟩ | ⟨rfl, v0, sn0, hup, heea⟩
    · rcases herr with ⟨_, rfl⟩ | ⟨h, _⟩; swap; · cases h
      rw [heea]; rfl
    · rcases herr with ⟨h, _⟩ | ⟨_, rfl, _, _⟩; · cases h
      rw [hup] at hbv
      have heq := bindVals_one_insert hbv
      rw [heea, heq]; simp [evalOp]
  -- U Call 1: eeU
  obtain ⟨oEe, hcallEe, hcontEe⟩ := hbody_call_re hbd' hevEe
  have hbudEe : hs.heapReq + align32 allocLen < heapBudget := by
    have hreq := hrel.req
    dsimp only [allocLen]
    omega
  obtain ⟨G1, s1, w1, st1, e, hle1, hsp1, hobjs1, heIn1, heLen1, hwr1, hcells1, hrel1, hoEe, hretEe⟩ :=
    encodeError_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (v0U := v0U) (v0N := v0N) (word := word) (rest := restEe)
      heeOk harity herr hrel0 hbudEe hcallEe
  rw [hoEe] at hcontEe
  obtain ⟨env1, hbv1, hbd2⟩ := hcontEe
  have henv1_v2 : env1[v2]? = some (.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]) := by
    have heq := bindVals_one_insert hbv1; rw [heq]; simp [totalLen, allocLen, headSize]
  -- N Step 1: call eeN [n1] -> n2
  have ⟨heffsEe, hargsEeL⟩ : effsEe = #[] ∧ argsEe.toList.map (·.value) = [n1] := by
    unfold callArgsIs at hargsEe; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hargsEe; exact hargsEe
  subst heffsEe
  have hargsEeEv : (argsEe.mapM (fun op => fr1.value op.value) : InterpM Fe.EVM.Env World (Array Value)) = pure #[errArgN] := by
    cases hL : argsEe.toList with
    | nil => simp [hL] at hargsEeL
    | cons a0 l1 =>
      cases l1 with
      | cons _ _ => simp [hL] at hargsEeL
      | nil =>
        simp only [hL, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargsEeL
        have hArr : argsEe = #[a0] := by have := congrArg List.toArray hL; simpa using this
        rw [hArr, Array.mapM_eq_mapM_toList]
        simp [Frame.value, hargsEeL, hfr1_n1]
  have hat1 : AtStmt fr1 blk ⟨sid2, .define n2 (.call csEe eeN argsEe #[])⟩ :=
    ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hblk0], hst1, rfl⟩
  let mbVal : Value := .agg #[.ptr e.addr, .int totalLen, .int allocLen]
  have hstep1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s0 w
      ⟨(fr1.setVal n2 mbVal).succ :: rest⟩ s1 w1 :=
    steps_call_body_define hat1 hargsEeEv (encodeErrorOk_isBody heeOk) (by rw [hfr1_sz]; exact hn2lt) rfl hretEe
  let fr2 := (fr1.setVal n2 mbVal).succ
  have hfr2_sz : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, hfr1_sz]
  have hfr2_n2 : fr2.env[n2]? = some (some mbVal) := succ_setVal_env_self _ (by rw [hfr1_sz]; exact hn2lt)
  have hfr2_roots : fr2.roots = #[some (.cell s.cells.size [])] := setVal_roots_eq1 hrootsEq hrt0Ok fr1 rfl hfr1_roots n2 mbVal
  -- N Step 2: forward fn2 -> n3
  have hat2 : AtStmt fr2 blk ⟨sid3, .define n3 (.forward fn2)⟩ :=
    ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hblk0], hst2, rfl⟩
  have hstep2 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1 w1
      ⟨(fr2.setVal n3 mbVal).succ :: rest⟩ s1 w1 :=
    step_define_forward hat2 (by rw [hfn2]; exact hfr2_n2) (by rw [hfr2_sz]; exact hn3lt)
  let fr3 := (fr2.setVal n3 mbVal).succ
  have hfr3_sz : fr3.env.size = b.values.size := by simp [fr3, Frame.succ, hfr2_sz]
  have hfr3_n2 : fr3.env[n2]? = some (some mbVal) := by rw [succ_setVal_env_ne _ hndN.2.2.1.1, hfr2_n2]
  have hfr3_n3 : fr3.env[n3]? = some (some mbVal) := succ_setVal_env_self _ (by rw [hfr2_sz]; exact hn3lt)
  have hfr3_roots : fr3.roots = #[some (.cell s.cells.size [])] := setVal_roots_eq1 hrootsEq hrt0Ok fr2 rfl hfr2_roots n3 mbVal
  -- Cell c0 = s.cells.size is still `some none` in s1!
  have hs1_c0 : s1.cells[s.cells.size]? = some none := by
    have h0 := hcells1 s.cells.size (by simp [s0]) (fun ⟨eo, heo, hce⟩ => by
      have := objRel_cell_lt hrel.objs heo; omega)
    rw [h0]; simp [s0]
  -- N Step 3: store (.root 0) <- op3
  have hat3 : AtStmt fr3 blk ⟨sid4, .store ⟨.root 0, #[], tyS0⟩ op3⟩ :=
    ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst3, rfl⟩
  have hstep3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s1 w1
      ⟨fr3.succ :: rest⟩ { s1 with cells := s1.cells.set s.cells.size (some mbVal) (Array.getElem?_eq_some_iff.mp hs1_c0).1 } w1 :=
    steps_store_root hat3 hrt0 (by rw [hfr3_roots]; rfl) (by rw [hop3]; exact hfr3_n3) hs1_c0
  let s2 : InterpState := { s1 with cells := s1.cells.set s.cells.size (some mbVal) (Array.getElem?_eq_some_iff.mp hs1_c0).1 }
  have hs2_c0 : s2.cells[s.cells.size]? = some (some mbVal) := by
    have hlt := (Array.getElem?_eq_some_iff.mp hs1_c0).1
    simp [s2, hlt]
  let fr4 := fr3.succ
  -- N Step 4: drop (.value n2)
  have hat4 : AtStmt fr4 blk ⟨sidD2, .drop (.value n2)⟩ :=
    ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst4, rfl⟩
  have ⟨viN2, hviN2⟩ : ∃ vi, b.values[n2]? = some vi := Option.isSome_iff_exists.mp (by simp [hn2lt])
  have hstep4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s2 w1 ⟨fr4.succ :: rest⟩ s2 w1 :=
    steps_drop_value_noop hat4 hdropOk hviN2 hfr3_n2
  let fr5 := fr4.succ
  -- N Step 5: makeView (.root 0) .read -> n4
  have hat5 : AtStmt fr5 blk ⟨sid5, .define n4 (.makeView ⟨.root 0, #[], tyV0a⟩ .read)⟩ :=
    ⟨hnf, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst5, rfl⟩
  have hstep5 : Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s2 w1
      ⟨(fr5.setVal n4 (.ref (.cell s.cells.size []))).succ :: rest⟩ s2 w1 :=
    steps_makeView_root hat5 hrt0 (by show fr3.roots[0]? = _; rw [hfr3_roots]; rfl) (by rw [show fr5.env.size = b.values.size from hfr3_sz]; exact hn4lt)
  let fr6 := (fr5.setVal n4 (.ref (.cell s.cells.size []))).succ
  have hfr6_sz : fr6.env.size = b.values.size := by simp [fr6, Frame.succ, fr5, fr4, hfr3_sz]
  have hfr6_n4 : fr6.env[n4]? = some (some (.ref (.cell s.cells.size []))) :=
    succ_setVal_env_self _ (by rw [show fr5.env.size = b.values.size from hfr3_sz]; exact hn4lt)
  have hfr6_roots : fr6.roots = #[some (.cell s.cells.size [])] := setVal_roots_eq1 hrootsEq hrt0Ok fr5 rfl hfr3_roots n4 (.ref (.cell s.cells.size []))
  -- U Call 2: ptrU [.var v2] + N Step 6: call ptrN [n4] -> n5
  obtain ⟨oPtr, hcallPtr, hcontPtr⟩ := hbody_call_re (vs := [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]]) hbd2 (by simp [evalOp, henv1_v2])
  let restPtr : List Frame := { fr6 with work := [], pending := some ⟨.define n5, #[]⟩ } :: rest
  obtain ⟨hoPtr, hretPtr⟩ := memBufFieldVal_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (c := s.cells.size) (rest := restPtr) hptrOk (.inl rfl) hs2_c0 (show (#[.ptr e.addr, .int totalLen, .int allocLen] : Array Value)[0]? = some (.ptr e.addr) from rfl) hcallPtr
  simp only [↓reduceIte] at hoPtr
  rw [hoPtr] at hcontPtr
  obtain ⟨env2, hbv2, hbd3⟩ := hcontPtr
  have henv2_v2 : env2[v2]? = some (.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]) := by
    have heq := bindVals_one_insert hbv2; rw [heq, env_insert_ne_re hv32, henv1_v2]
  have henv2_v3 : env2[v3]? = some (.ptr e.block 0) := by
    have heq := bindVals_one_insert hbv2; rw [heq]; simp
  have ⟨heffsPtr, hargsPtrL⟩ : effsPtr = #[] ∧ argsPtr.toList.map (·.value) = [n4] := by
    unfold callArgsIs at hargsPtr; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hargsPtr; exact hargsPtr
  subst heffsPtr
  have hargsPtrEv : (argsPtr.mapM (fun op => fr6.value op.value) : InterpM Fe.EVM.Env World (Array Value)) =
      pure #[.ref (.cell s.cells.size [])] := by
    cases hL : argsPtr.toList with
    | nil => simp [hL] at hargsPtrL
    | cons a0 l1 =>
      cases l1 with
      | cons _ _ => simp [hL] at hargsPtrL
      | nil =>
        simp only [hL, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargsPtrL
        have hArr : argsPtr = #[a0] := by have := congrArg List.toArray hL; simpa using this
        rw [hArr, Array.mapM_eq_mapM_toList]
        simp [Frame.value, hargsPtrL, hfr6_n4]
  have hat6 : AtStmt fr6 blk ⟨sid6, .define n5 (.call csPtr ptrN argsPtr #[])⟩ :=
    ⟨hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst6, rfl⟩
  have hstep6 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s2 w1
      ⟨(fr6.setVal n5 (.ptr e.addr)).succ :: rest⟩ s2 w1 :=
    steps_call_body_define hat6 hargsPtrEv (memBufFieldValOk_isBody hptrOk) (by rw [hfr6_sz]; exact hn5lt) rfl hretPtr
  let fr7 := (fr6.setVal n5 (.ptr e.addr)).succ
  have hfr7_sz : fr7.env.size = b.values.size := by simp [fr7, Frame.succ, hfr6_sz]
  have hfr7_n5 : fr7.env[n5]? = some (some (.ptr e.addr)) := succ_setVal_env_self _ (by rw [hfr6_sz]; exact hn5lt)
  have hfr7_roots : fr7.roots = #[some (.cell s.cells.size [])] := setVal_roots_eq1 hrootsEq hrt0Ok fr6 rfl hfr6_roots n5 (.ptr e.addr)
  -- N Step 7: makeView (.root 0) .read -> n6
  have hat7 : AtStmt fr7 blk ⟨sid7, .define n6 (.makeView ⟨.root 0, #[], tyV0b⟩ .read)⟩ :=
    ⟨hnf, by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst7, rfl⟩
  have hstep7 : Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ s2 w1
      ⟨(fr7.setVal n6 (.ref (.cell s.cells.size []))).succ :: rest⟩ s2 w1 :=
    steps_makeView_root hat7 hrt0 (by rw [hfr7_roots]; rfl) (by rw [hfr7_sz]; exact hn6lt)
  let fr8 := (fr7.setVal n6 (.ref (.cell s.cells.size []))).succ
  have hfr8_sz : fr8.env.size = b.values.size := by simp [fr8, Frame.succ, hfr7_sz]
  have hfr8_n5 : fr8.env[n5]? = some (some (.ptr e.addr)) := by rw [succ_setVal_env_ne _ hndN.2.2.2.2.2.1.1, hfr7_n5]
  have hfr8_n6 : fr8.env[n6]? = some (some (.ref (.cell s.cells.size []))) := succ_setVal_env_self _ (by rw [hfr7_sz]; exact hn6lt)
  -- U Call 3: lenU [.var v2] + N Step 8: call lenN [n6] -> n7
  obtain ⟨oLen, hcallLen, hcontLen⟩ := hbody_call_re (vs := [.agg [.ptr e.block 0, .int 256 totalLen, .int 256 allocLen]]) hbd3 (by simp [evalOp, henv2_v2])
  let restLen : List Frame := { fr8 with work := [], pending := some ⟨.define n7, #[]⟩ } :: rest
  obtain ⟨hoLen, hretLen⟩ := memBufFieldVal_sound (S := S) (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (c := s.cells.size) (rest := restLen) hlenOk (.inr rfl) hs2_c0 (show (#[.ptr e.addr, .int totalLen, .int allocLen] : Array Value)[1]? = some (.int totalLen) from rfl) hcallLen
  simp only [show (1 = 0) ↔ False from by decide, ↓reduceIte] at hoLen
  rw [hoLen] at hcontLen
  obtain ⟨env3, hbv3, hnil⟩ := hcontLen
  have hcont := hbody_nil_eq hnil; rw [hcont] at hres
  have henv3_v3 : env3[v3]? = some (.ptr e.block 0) := by
    have heq := bindVals_one_insert hbv3; rw [heq, env_insert_ne_re hv43, henv2_v3]
  have henv3_v4 : env3[v4]? = some (.int 256 totalLen) := by
    have heq := bindVals_one_insert hbv3; rw [heq]; simp
  have ⟨heffsLen, hargsLenL⟩ : effsLen = #[] ∧ argsLen.toList.map (·.value) = [n6] := by
    unfold callArgsIs at hargsLen; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hargsLen; exact hargsLen
  subst heffsLen
  have hargsLenEv : (argsLen.mapM (fun op => fr8.value op.value) : InterpM Fe.EVM.Env World (Array Value)) =
      pure #[.ref (.cell s.cells.size [])] := by
    cases hL : argsLen.toList with
    | nil => simp [hL] at hargsLenL
    | cons a0 l1 =>
      cases l1 with
      | cons _ _ => simp [hL] at hargsLenL
      | nil =>
        simp only [hL, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargsLenL
        have hArr : argsLen = #[a0] := by have := congrArg List.toArray hL; simpa using this
        rw [hArr, Array.mapM_eq_mapM_toList]
        simp [Frame.value, hargsLenL, hfr8_n6]
  have hat8 : AtStmt fr8 blk ⟨sid8, .define n7 (.call csLen lenN argsLen #[])⟩ :=
    ⟨hnf, by simp [fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst8, rfl⟩
  have hstep8 : Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ s2 w1
      ⟨(fr8.setVal n7 (.int totalLen)).succ :: rest⟩ s2 w1 :=
    steps_call_body_define hat8 hargsLenEv (memBufFieldValOk_isBody hlenOk) (by rw [hfr8_sz]; exact hn7lt) rfl hretLen
  let fr9 := (fr8.setVal n7 (.int totalLen)).succ
  have hfr9_sz : fr9.env.size = b.values.size := by simp [fr9, Frame.succ, hfr8_sz]
  have hfr9_n5 : fr9.env[n5]? = some (some (.ptr e.addr)) := by rw [succ_setVal_env_ne _ hndN.2.2.2.2.2.1.2.1, hfr8_n5]
  have hfr9_n7 : fr9.env[n7]? = some (some (.int totalLen)) := succ_setVal_env_self _ (by rw [hfr8_sz]; exact hn7lt)
  -- N Step 9: scalarCast op7 tyU256 -> n8
  have ⟨tyN7, hsrcN7, htyN7Int⟩ : ∃ tyN7, b.values[n7]?.map (·.ty) = some tyN7 ∧ isIntTy P tyN7 256 false = true := by
    cases h : b.values[n7]? with
    | none => simp [h] at htyN7
    | some vi => rw [h] at htyN7; exact ⟨vi.ty, by simp, htyN7⟩
  have hat9 : AtStmt fr9 blk ⟨sid9, .define n8 (.scalarCast op7 tyU256)⟩ :=
    ⟨hnf, by simp [fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst9, rfl⟩
  have hwrapTL : (Sem.IntTy.mk 256 false).wrap (totalLen : Int) = (totalLen : Int) := by
    rcases harity with rfl | rfl <;> decide
  have hstep9 : StepTo P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s2 w1
      ⟨(fr9.setVal n8 (.int totalLen)).succ :: rest⟩ s2 w1 := by
    rw [← hwrapTL]
    exact step_define_scalarCast_int hat9 (by rw [hop7]; exact hfr9_n7)
      (by rw [hop7]; exact hsrcN7) htyN7Int htyU256 (by rw [hfr9_sz]; exact hn8lt)
  let fr10 := (fr9.setVal n8 (.int totalLen)).succ
  have hfr10_n5 : fr10.env[n5]? = some (some (.ptr e.addr)) := by rw [succ_setVal_env_ne _ hndN.2.2.2.2.2.1.2.2.1, hfr9_n5]
  have hfr10_n8 : fr10.env[n8]? = some (some (.int totalLen)) := succ_setVal_env_self _ (by rw [hfr9_sz]; exact hn8lt)
  -- U Terminator: evmRevert (.var v3) (.var v4) via StRel.revertRange
  have hfit : 0 + totalLen ≤ e.len := by rw [heLen1]; rcases harity with rfl | rfl <;> decide
  have hwrap : 0 + totalLen < 2 ^ 256 := by rcases harity with rfl | rfl <;> decide
  have hwrit0 : ∀ i < totalLen, Written G1 e.block (0 + i) := fun i hi => by simpa using hwr1 i hi
  obtain ⟨htermU, hmemRead⟩ := StRel.revertRange (regionLen := regionLen) (creations := creations)
    hrel1 heIn1 hfit hwrap hwrit0 henv3_v3 henv3_v4
  set bs : ByteArray := w1.memory.readWithPadding (e.addr + 0) totalLen
  have hoHalt : o = .halt (.ends (.error (.revert bs))) := by
    rcases hres with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨out, ht, ho⟩
    · rw [htm1] at ht; rw [htermU] at ht; cases ht
    · rw [htm1] at ht; rw [htermU] at ht; cases ht
    · rw [htm1] at ht; rw [htermU] at ht; cases ht; exact ho
  -- N Step 10: call revN [n5, n8] exits with `.revert bs`
  have ⟨heffsRev, hargsRevL⟩ : effsRev = #[] ∧ argsRev.toList.map (·.value) = [n5, n8] := by
    unfold callArgsIs at hargsRev; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hargsRev; exact hargsRev
  subst heffsRev
  have hargsRevEv : (argsRev.mapM (fun op => fr10.value op.value) : InterpM Fe.EVM.Env World (Array Value)) =
      pure #[.ptr e.addr, .int totalLen] := by
    cases hL : argsRev.toList with
    | nil => simp [hL] at hargsRevL
    | cons a0 l1 =>
      cases l1 with
      | nil => simp [hL] at hargsRevL
      | cons a1 l2 =>
        cases l2 with
        | cons _ _ => simp [hL] at hargsRevL
        | nil =>
          simp only [hL, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargsRevL
          have hArr : argsRev = #[a0, a1] := by have := congrArg List.toArray hL; simpa using this
          rw [hArr, Array.mapM_eq_mapM_toList]
          simp [Frame.value, hargsRevL.1, hargsRevL.2, hfr10_n5, hfr10_n8]
  have hat10 : AtStmt fr10 blk ⟨sid10, .define n9 (.call csRev revN argsRev #[])⟩ :=
    ⟨hnf, by simp [fr10, fr9, fr8, fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hblk0], hst10, rfl⟩
  have hexit : StepExits P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s2 w1 (.revert bs) :=
    step_call_revert_exit hat10 hargsRevEv hrevOk (by omega) (by simpa using hmemRead)
  have hsteps : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s0 w ⟨fr10 :: rest⟩ s2 w1 :=
    .step hstep0 (hstep1.trans (.step hstep2 (hstep3.trans (hstep4.trans (hstep5.trans (hstep6.trans (hstep7.trans (hstep8.trans (.step hstep9 (.refl _ _ _))))))))))
  constructor
  · intro vals hs' hoEq; rw [hoHalt] at hoEq; cases hoEq
  · intro out hoEq
    rw [hoHalt] at hoEq; cases hoEq
    refine ⟨.revert bs, ?_, ⟨.revert bs, rfl, .revert bs⟩⟩
    rw [hargsEq]
    exact .inr ⟨fr0, s0, w, ⟨fr10 :: rest⟩, s2, w1, hEnt, hsteps, hexit⟩
end Fe.Link2.RevertError
