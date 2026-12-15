import Fe.Sonatina.Link2.MappingSlotHelpers

/-!
# Checked stdlib helpers for `mapping_slot` (Part 2b)

Continues `MappingSlotHelpers.lean` with the remaining helpers needed by `mapping_slot`:
- `writeKeyU256Ok` / `writeKeyU256N_sound` / `writeKeyU256_sound`: `<u256 as StorageKey>::write_key`
- `writeKeyStruct1Ok` / `writeKeyStruct1_sound`: 1-field-`u256` struct `write_key` (`Address`, `Wei`, ...)
- `toWordScalarOk` / `writeKeyIntOk` / `writeKeyInt_sound`: `u8`..`u128` & `i8`..`i256` `write_key`
- `writeKeyBoolOk` / `writeKeyBool_sound`: `bool` `write_key`
- `writeKey32Ok` / `writeKey32_sound`: unified dispatcher over single-word `StorageKey` classes
- `sliceFieldLoadOk` / `sliceFieldLoadU_sound` / `sliceFieldLoadN_sound`: `MemSlice<u8>::ptr` & `MemSlice<u8>::len`
- `keccak256Ok` / `keccak256_sound`: `std::evm::crypto::keccak256`
- `fromRawPartsNOk` / `fromRawPartsN_yield_sound` / `fromRawPartsN_end_sound`: N-only `MemSlice<u8>::from_raw_parts#ref`
- `memBufferDropNOk` / `memBufferDropN_sound`: N-only `<MemBuffer as Drop>::drop`
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HInst HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ### Extra small helpers -/



private def hasCapField (P : Program) (b : Body) (carrier fidx : Nat) : Bool :=
  match b.values[carrier]? with
  | some vi =>
    match P.types[vi.ty]? with
    | some ti =>
      match ti.kind with
      | .capability _ target =>
        match P.types[target]? with
        | some sti =>
          match fieldTys sti with
          | some fts => fts[fidx]?.isSome
          | none => false
        | none => false
      | _ => false
    | none => false
  | none => false

private theorem hasCapField_spec {P : Program} {b : Body} {carrier fidx : Nat}
    (h : hasCapField P b carrier fidx = true) :
    ∃ capTy cinfo ck sty sinfo fts fty,
      b.values[carrier]?.map (·.ty) = some capTy ∧
      P.types[capTy]? = some cinfo ∧ cinfo.kind = .capability ck sty ∧
      P.types[sty]? = some sinfo ∧ fieldTys sinfo = some fts ∧ fts[fidx]? = some fty := by
  unfold hasCapField at h
  cases hv : b.values[carrier]? with
  | none => simp [hv] at h
  | some vi =>
    rw [hv] at h; dsimp only at h
    cases ht : P.types[vi.ty]? with
    | none => simp [ht] at h
    | some ti =>
      rw [ht] at h; dsimp only at h
      cases hk : ti.kind with
      | capability ck sty =>
        rw [hk] at h; dsimp only at h
        cases hs : P.types[sty]? with
        | none => simp [hs] at h
        | some sinfo =>
          rw [hs] at h; dsimp only at h
          cases hf : fieldTys sinfo with
          | none => simp [hf] at h
          | some fts =>
            rw [hf] at h; dsimp only at h
            cases hfi : fts[fidx]? with
            | none => simp [hfi] at h
            | some fty => exact ⟨vi.ty, ti, ck, sty, sinfo, fts, fty, by simp, ht, hk, hs, hf, hfi⟩
      | _ => simp [hk] at h

private theorem value_get_append (v : Value) (p1 p2 : List CellStep) :
    v.get (p1 ++ p2) = (v.get p1).bind (fun v' => v'.get p2) := by
  induction p1 generalizing v with
  | nil => rfl
  | cons s ps ih =>
    cases s with
    | field i =>
      cases v with
      | agg fs =>
        simp only [List.cons_append, Value.get]
        cases h : fs[i]? <;> simp [Except.bind, ih]
      | _ => simp [Value.get, Except.bind]
    | index i =>
      cases v with
      | agg fs =>
        simp only [List.cons_append, Value.get]
        cases h : fs[i]? <;> simp [Except.bind, ih]
      | _ => simp [Value.get, Except.bind]
    | variant vi fi =>
      cases v with
      | variant vidx fs =>
        simp only [List.cons_append, Value.get]
        split
        · cases h : fs[fi]? <;> simp [Except.bind, ih]
        · simp [Except.bind]
      | _ => simp [Value.get, Except.bind]

private theorem steps_load_capField_path {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {carrier : ValueId} {fidx : Nat}
    {ty : TypeId} {m : ReadMode} {c : Nat} {path : List CellStep} {rootVal : Value}
    {capTy sty fty : TypeId} {cinfo sinfo : TypeInfo} {ck : CapabilityKind} {fts : Array TypeId}
    {xs : Array Value} {fv : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load ⟨.capabilityTarget carrier, #[.field fidx], ty⟩ m)⟩)
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c path))))
    (hcarTy : fr.body.values[carrier]?.map (·.ty) = some capTy)
    (hcinfo : P.types[capTy]? = some cinfo) (hck : cinfo.kind = .capability ck sty)
    (hsinfo : P.types[sty]? = some sinfo) (hfts : fieldTys sinfo = some fts) (hfi : fts[fidx]? = some fty)
    (hc : s.cells[c]? = some (some rootVal))
    (hpath : rootVal.get path = .ok (.agg xs))
    (hget : xs[fidx]? = some fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure capTy := by
    unfold Frame.valueTy
    cases h : fr.body.values[carrier]? with
    | none => simp [h] at hcarTy
    | some vi => simp [h] at hcarTy; subst hcarTy; simp [expectSome_some]
  have hgetPath : rootVal.get (path ++ [.field fidx]) = .ok fv := by
    rw [value_get_append, hpath]; simp [Except.bind, Value.get, hget]
  have hstTy : (stepTy P sty (.field fidx) : InterpM Fe.EVM.Env World TypeId) = pure fty :=
    stepTy_field hsinfo (by rw [hfts]; simp [hfi])
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hcinfo, hck, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hsinfo, pinRef, afterPlace, loadRef, StateT.run_map, StateT.run_bind,
      readCell_run hc hgetPath, pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
      ⟨(fr.setVal v fv).succ :: rest⟩ s w := stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

/-! ### 1. `<u256 as StorageKey>::write_key` -/

def writeKeyU256UOk (U : HModule) (gU : String) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int 256), (a1, .int 256)], some b0 =>
      (a0 != a1) &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[], .base (.mstore (.var ma0) (.var ma1) (.int 256))⟩], .base (.ret []) =>
            ma0 == a0 && ma1 == a1
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def writeKeyU256NOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 2 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.call _ gMs args eff)⟩], .return none =>
        (v2 < b.values.size) && eff.isEmpty &&
        match args.toList with
        | [a0, a1] =>
          a0.value == 0 && a1.value == 1 &&
          match P.funcs[gMs]? with
          | some fn =>
            match fn.kind with
            | .intrinsic (.builtin .Mstore) ps _ _ =>
              match ps.toList with
              | [pt0, pt1] =>
                P.types[pt0]?.isSome && P.types[pt1]?.isSome &&
                isPtrTy P (unwrapViewTy P pt0) && isIntTy P (unwrapViewTy P pt1) 256 false
              | _ => false
            | _ => false
          | none => false
        | _ => false
      | _, _ => false
    | none => false

def writeKeyU256Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  writeKeyU256UOk U gU && writeKeyU256NOk P gN

theorem intrinsic_mstore {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId}
    {pt0 pt1 : TypeId} {s : InterpState} {w : World} {addr val : Nat}
    (hps : ps = #[pt0, pt1])
    (hs0 : P.types[pt0]?.isSome = true) (hs1 : P.types[pt1]?.isSome = true)
    (hp0 : isPtrTy P (unwrapViewTy P pt0) = true) (hp1 : isIntTy P (unwrapViewTy P pt1) 256 false = true)
    (haddr : addr < UInt256.size) (hval : val < 2 ^ 256) :
    ((intrinsic P (specHost regionLen creations) (.builtin .Mstore) ps res tyArgs #[.ptr addr, .int val]).run s).run.exec I w =
      some (.ok (.ok (unitValue, s), { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory addr 32 })) := by
  subst hps
  have hsc := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
    (p0 := pt0) (p1 := pt1) (v0 := .ptr addr) (v1 := .int val)
    (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) hs0 hs1
  have htw0 := toWord_ptr hp0 (addr := addr)
  have htw1 := toWord_int hp1 (n := val) (by omega)
  unfold intrinsic
  simp only [show (#[pt0, pt1].size != #[Value.ptr addr, Value.int val].size) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
    show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[0]? = some (unwrapViewTy P pt0) from rfl,
    show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[1]? = some (unwrapViewTy P pt1) from rfl,
    show (#[Value.ptr addr, Value.int val])[0]? = some (Value.ptr addr) from rfl,
    show (#[Value.ptr addr, Value.int val])[1]? = some (Value.int val) from rfl,
    htw0, htw1, liftHost, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
    Fe.M.exec_bind]
  dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
  simp only [StateT.run, ExceptT.run, ExceptT.mk, 
    UInt256.toNat_ofNat_of_lt haddr, natBytes_size]
  rfl

theorem writeKeyU256N_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {addr val : Nat} {s : InterpState} {w : World}
    (hnOk : writeKeyU256NOk P gN = true) (haddr : addr < UInt256.size) (hval : val < 2 ^ 256) :
    ∀ rest,
      ReturnsTo P (specHost regionLen creations) I gN #[.ptr addr, .int val] #[] rest s w unitValue s
        { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory addr 32 } := by
  intro rest
  unfold writeKeyU256NOk at hnOk
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblk⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid2 v2 sp2 gMs args eff hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at hst
      obtain ⟨⟨hv2, heff⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a0 a1 hargs
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨ha0, ha1⟩, hms⟩ := hrest
      split at hms; swap; · cases hms
      rename_i fnM hfnM
      split at hms; swap; · cases hms
      rename_i psM resM tyArgsM hfkM
      split at hms; swap; · cases hms
      rename_i pt0 pt1 hpsM
      simp only [Bool.and_eq_true] at hms
      obtain ⟨⟨⟨hs0p, hs1p⟩, hpt0⟩, hpt1⟩ := hms
      have hargsEq : args = #[a0, a1] := by have := congrArg Array.mk hargs; simpa using this
      have hpsEq : psM = #[pt0, pt1] := by have := congrArg Array.mk hpsM; simpa using this
      have hent := enterSimple0_2_nonCap (host := specHost regionLen creations) (I := I) (s := s) (w := w)
        (v0 := .ptr addr) (v1 := .int val) hbN hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv1lt : 1 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hv0lt : 0 < b.values.size := by omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ptr addr)).setVal 1 (.int val)
      let fr1 := (fr0.setVal v2 unitValue).succ
      have h0_0 : blk0.statements[0]? = some ⟨sid2, .define v2 (.call sp2 gMs args #[])⟩ := by
        rw [← heff]; simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 1 := by have := congrArg List.length hs0; simpa using this
      have hsc := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := pt0) (p1 := pt1) (v0 := .ptr addr) (v1 := .int val)
        (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) hs0p hs1p
      have hint := intrinsic_mstore (P := P) (regionLen := regionLen) (creations := creations) (I := I)
        (res := resM) (tyArgs := tyArgsM) (s := s) (w := w) hpsEq hs0p hs1p hpt0 hpt1 haddr hval
      have hstep0 := step_call_builtin_define (blk := blk0) (sid := sid2) (v := v2) (sp := sp2) (g := gMs) (args := args)
        (fr := fr0) (rest := rest)
        ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
        (by
          rw [hargsEq]
          simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, ha1, fr0, Frame.setVal, frame0, hv0lt, hv1lt])
        hfnM hfkM (by decide) (by rw [hpsEq]; exact hsc) hint
        (by simp [fr0, frame0, hv2])
      exact ⟨fr0, s, w, fr1, hent, .single hstep0, atReturn_of hnf
        (by simp [fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr1, fr0, frame0, h0_sz]) ht0 rfl
        (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0]) rfl⟩

theorem writeKeyU256_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {blk off val : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : writeKeyU256Ok P S.module gU gN = true)
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = blk) (hfit : off + 32 ≤ e.len) (hval : val < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr blk off, .int 256 val] st o) :
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells
    let G' : W := { G with written := (blk, off, off + 32) :: G.written }
    G ≤ G' ∧
    o = .ret [] st' ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int val] #[] rest s w unitValue s w') ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' blk (off + j)) := by
  obtain ⟨hrng, _, haddrLt, hG, hrel', hwr⟩ := StRel.mstoreWord hrel he hb hfit hval
  unfold writeKeyU256Ok at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨huOk, hnOk⟩ := hok
  have hoEq : o = .ret [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) := by
    unfold writeKeyU256UOk at huOk
    cases hf : S.module.func? gU with
    | none => simp [hf] at huOk
    | some f =>
      rw [hf] at huOk; dsimp only at huOk
      generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
      split at huOk; swap; · cases huOk
      rename_i a0 a1 b0
      simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at huOk
      obtain ⟨⟨⟨hne, hph0⟩, hbd0⟩, ht0m⟩ := huOk
      split at ht0m; swap; · cases ht0m
      rename_i id1 ht0
      split at ht0m; swap; · cases ht0m
      rename_i b1 hb1
      simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
      obtain ⟨hph1, hm1⟩ := ht0m
      split at hm1; swap; · cases hm1
      rename_i ma0 ma1 hbd1 ht1
      simp only [Bool.and_eq_true, beq_iff_eq] at hm1
      obtain ⟨hma0, hma1⟩ := hm1
      subst ma0; subst ma1
      cases hrun with
      | mk hf' hb0' hp hr =>
        rw [hf] at hf'; cases hf'
        rw [hb0] at hb0'; cases hb0'
        rw [hps] at hp
        have hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.ptr blk off) (.int 256) = true := by simp [Fe.Sonatina.H.Val.fitsIn]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
        have hfit1 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int 256 val) (.int 256) = true := by
          simp [Fe.Sonatina.H.Val.fitsIn]; exact hval
        have hpEq : bindVals S.module.structs {} [(a0, .int 256), (a1, .int 256)] [.ptr blk off, .int 256 val] =
            some ((({} : HEnv).insert a0 (.ptr blk off)).insert a1 (.int 256 val)) := by
          simp [bindVals, hfit0, hfit1]
        rw [hpEq] at hp; cases hp
        let env0 : HEnv := (({} : HEnv).insert a0 (.ptr blk off)).insert a1 (.int 256 val)
        have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
          rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
            ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht; exact hr1
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
          · rw [hbd0] at hbd; cases hbd
        have hms : stepInst S.ctx I env0 st (.base (.mstore (.var a0) (.var a1) (.int 256))) =
            .ok [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) := by
          have ha0 : env0[a0]? = some (.ptr blk off) := by rw [insert_ne (Ne.symm hne)]; simp
          have ha1 : env0[a1]? = some (.int 256 val) := by simp [env0]
          have hmem256 : 256 ∈ Fe.Sonatina.H.widths := by decide
          simp [stepInst, evalOp, ha0, ha1, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.value, hmem256, Fe.Sonatina.H.Val.fits, hrng]; exact hval
        rcases hblocks_step_noPhis hb1 hph1 hr1 with
          ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd1] at hbd
          obtain ⟨_, hbv, hrest⟩ := hbody_inst_ok hbd hms
          cases hbv; cases hrest; rw [ht1] at ht; cases ht
        · rw [hbd1] at hbd
          obtain ⟨_, hbv, hrest⟩ := hbody_inst_ok hbd hms
          cases hbv; cases hrest
          rw [ht1] at ht; simp [stepTerm] at ht; subst ht; exact ho
        · rw [hbd1] at hbd
          obtain ⟨_, hbv, hrest⟩ := hbody_inst_ok hbd hms
          cases hbv; cases hrest; rw [ht1] at ht; cases ht
        · rw [hbd1] at hbd
          obtain ⟨_, hbv, hrest⟩ := hbody_inst_ok hbd hms
          cases hbv; cases hrest
  exact ⟨hG, hoEq, writeKeyU256N_sound hnOk haddrLt hval, hrel', hwr⟩

/-! ### 2. 1-field-`u256` struct `write_key` (`Address`, `Wei`, ...) -/

def writeKeyStruct1UOk (P : Program) (U : HModule) (gU : String) (gN256 : FuncId) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int 256), (a1, .struct sName)], some b0 =>
      (a0 != a1) &&
      (U.structs.lookup sName == some [.int 256]) &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(v4, .int 256)], .extractConst (.var ex1) 0⟩,
             ⟨[], .base (.call gU256 [.var ca0, .var ca1])⟩], .base (.ret []) =>
            ex1 == a1 && ca0 == a0 && ca1 == v4 && (v4 != a0) &&
            writeKeyU256Ok P U gU256 gN256
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def writeKeyStruct1Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 2 (some 1) && hasCapField P b 1 0 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.load ⟨.capabilityTarget 1, path, _⟩ _)⟩,
         ⟨_, .define v3 (.call _ gN256 args eff)⟩], .return none =>
        (v2 < b.values.size) && (v3 < b.values.size) && (v2 != 0) && eff.isEmpty &&
        match path.toList, args.toList with
        | [.field 0], [a0, a2] =>
          a0.value == 0 && a2.value == v2 &&
          writeKeyStruct1UOk P U gU gN256
        | _, _ => false
      | _, _ => false
    | none => false

theorem writeKeyStruct1_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {blk off keyVal c : Nat} {path : List CellStep}
    {rootVal : Value} {xs : Array Value} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : writeKeyStruct1Ok P S.module gU gN = true)
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = blk) (hfit : off + 32 ≤ e.len) (hval : keyVal < 2 ^ 256)
    (hc : s.cells[c]? = some (some rootVal)) (hpath : rootVal.get path = .ok (.agg xs))
    (hxs0 : xs[0]? = some (.int keyVal))
    (hrun : ExecFunc S I gU [.ptr blk off, .agg [.int 256 keyVal]] st o) :
    let w' : World := { w with memory := (Fe.Sem.natBytes keyVal 32).write 0 w.memory (e.addr + off) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 keyVal).cells
    let G' : W := { G with written := (blk, off, off + 32) :: G.written }
    G ≤ G' ∧
    o = .ret [] st' ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .ref (.cell c path)] #[] rest s w unitValue s w') ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' blk (off + j)) := by
  unfold writeKeyStruct1Ok at hok
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hok
  | some b =>
    rw [hbN] at hok; simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hin, hcf⟩, hblk⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid2 v2 pth ty2 m2 sid3 v3 sp3 gN256 args eff hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff] at hst
      obtain ⟨⟨⟨⟨hv2, hv3⟩, hv20⟩, heff⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a0 a2 hpth hargs
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨ha0, ha2⟩, huOk⟩ := hrest
      have hpthEq : pth = #[.field 0] := by have := congrArg Array.mk hpth; simpa using this
      have hargsEq : args = #[a0, a2] := by have := congrArg Array.mk hargs; simpa using this
      unfold writeKeyStruct1UOk at huOk
      cases hf : S.module.func? gU with
      | none => simp [hf] at huOk
      | some f =>
        rw [hf] at huOk; dsimp only at huOk
        generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
        split at huOk; swap; · cases huOk
        rename_i ua0 ua1 sName b0
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.isEmpty_iff] at huOk
        obtain ⟨⟨⟨⟨hune, hstS⟩, hph0⟩, hbd0⟩, ht0m⟩ := huOk
        split at ht0m; swap; · cases ht0m
        rename_i id1 hut0
        split at ht0m; swap; · cases ht0m
        rename_i b1 hb1
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
        obtain ⟨hph1, hm1⟩ := ht0m
        split at hm1; swap; · cases hm1
        rename_i v4 ex1 gU256 ca0 ca1 hbd1 hut1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm1
        obtain ⟨⟨⟨⟨hex1, hca0⟩, hca1⟩, hv40⟩, h256Ok⟩ := hm1
        subst ex1; subst ca0; subst ca1
        have hU : o = .ret [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 keyVal).cells) ∧
            (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int keyVal] #[] rest s w unitValue s
              { w with memory := (Fe.Sem.natBytes keyVal 32).write 0 w.memory (e.addr + off) 32 }) ∧
            (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
             G ≤ G' ∧
             StRel G' s { w with memory := (Fe.Sem.natBytes keyVal 32).write 0 w.memory (e.addr + off) 32 }
               (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 keyVal).cells) ∧
             ∀ j < 32, Written G' blk (off + j)) := by
          cases hrun with
          | mk hf' hb0' hp hr =>
            rw [hf] at hf'; cases hf'
            rw [hb0] at hb0'; cases hb0'
            rw [hps] at hp
            have hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.ptr blk off) (.int 256) = true := by simp [Fe.Sonatina.H.Val.fitsIn]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
            have hfit1 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.agg [.int 256 keyVal]) (.struct sName) = true := by
              simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.Ty.fieldTys, Fe.Sonatina.H.Val.fitsEach, hstS]; exact hval
            have hpEq : bindVals S.module.structs {} [(ua0, .int 256), (ua1, .struct sName)]
                [.ptr blk off, .agg [.int 256 keyVal]] =
                some ((({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.agg [.int 256 keyVal])) := by
              simp [bindVals, hfit0, hfit1]
            rw [hpEq] at hp; cases hp
            let env0 : HEnv := (({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.agg [.int 256 keyVal])
            have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
              rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
                ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht; exact hr1
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd
            have hex : stepInst S.ctx I env0 st (.extractConst (.var ua1) 0) = .ok [.int 256 keyVal] st := by
              simp [stepInst, evalOp, env0]
            have hbd1_go : ∀ {oB}, ExecBody S I env0 b1.body st oB →
                oB = .cont ((env0.insert v4 (.int 256 keyVal))) (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 keyVal).cells) ∧
                (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int keyVal] #[] rest s w unitValue s
                  { w with memory := (Fe.Sem.natBytes keyVal 32).write 0 w.memory (e.addr + off) 32 }) ∧
                (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
                 G ≤ G' ∧
                 StRel G' s { w with memory := (Fe.Sem.natBytes keyVal 32).write 0 w.memory (e.addr + off) 32 }
                   (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 keyVal).cells) ∧
                 ∀ j < 32, Written G' blk (off + j)) := by
              intro oB hbd
              rw [hbd1] at hbd
              obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd hex
              have henv1 := bindVals_one_insert hbv1; subst henv1
              have hevA : [Fe.Sonatina.Operand.var ua0, .var v4].mapM (evalOp (env0.insert v4 (.int 256 keyVal))) =
                  some [.ptr blk off, .int 256 keyVal] := by
                have h0' : (env0.insert v4 (.int 256 keyVal))[ua0]? = some (.ptr blk off) := by
                  rw [insert_ne hv40, insert_ne (Ne.symm hune)]; simp
                simp [evalOp, h0']
              rcases hbody_call_step hrest1 hevA with ⟨vs, st1, _, hcall, hbv2, hrest2⟩ | ⟨_, hcall, _⟩
              · obtain ⟨hG, ho256, hret256, hrel', hwr⟩ :=
                  writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                    h256Ok hrel he hb hfit hval hcall
                cases ho256; cases hbv2; cases hrest2
                exact ⟨rfl, hret256, hG, hrel', hwr⟩
              · obtain ⟨_, ho256, _, _, _⟩ :=
                  writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                    h256Ok hrel he hb hfit hval hcall
                cases ho256
            rcases hblocks_step_noPhis hb1 hph1 hr1 with
              ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
            · obtain ⟨hcont, _, _⟩ := hbd1_go hbd; cases hcont; rw [hut1] at ht; cases ht
            · obtain ⟨hcont, hret256, hG, hrel', hwr⟩ := hbd1_go hbd; cases hcont
              rw [hut1] at ht; simp [stepTerm] at ht; subst ht
              exact ⟨ho, hret256, hG, hrel', hwr⟩
            · obtain ⟨hcont, _, _⟩ := hbd1_go hbd; cases hcont; rw [hut1] at ht; cases ht
            · obtain ⟨hcont, _, _⟩ := hbd1_go hbd; cases hcont
        obtain ⟨hoEq, hret256, hG, hrel', hwr⟩ := hU
        refine ⟨hG, hoEq, ?_, hrel', hwr⟩
        intro rest
        have hent := enterSimple0_2_view1_ref (host := specHost regionLen creations) (I := I) (s := s) (w := w)
          (v0 := .ptr (e.addr + off)) (ref1 := .cell c path) hbN hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv1lt : 1 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hv0lt : 0 < b.values.size := by omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        obtain ⟨capTy, cinfo, ck, sty, sinfo, fts, fty, hcarTy, hcinfo, hck, hsinfo, hfts, hfi⟩ := hasCapField_spec hcf
        have h256Some : (nBodyOf P gN256).isSome = true := by
          unfold writeKeyU256Ok writeKeyU256NOk at h256Ok
          simp only [Bool.and_eq_true] at h256Ok
          cases h : nBodyOf P gN256 <;> simp [h] at h256Ok ⊢
        let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.ref (.cell c path))
        let fr1 := (fr0.setVal v2 (.int keyVal)).succ
        let fr2 := (fr1.setVal v3 unitValue).succ
        have h0_0 : blk0.statements[0]? = some ⟨sid2, .define v2 (.load ⟨.capabilityTarget 1, #[.field 0], ty2⟩ m2)⟩ := by
          rw [← hpthEq]; simp [← Array.getElem?_toList, hs0]
        have h0_1 : blk0.statements[1]? = some ⟨sid3, .define v3 (.call sp3 gN256 args #[])⟩ := by
          rw [← heff]; simp [← Array.getElem?_toList, hs0]
        have h0_sz : blk0.statements.size = 2 := by have := congrArg List.length hs0; simpa using this
        have hs0_0 := steps_load_capField_path (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid2) (v := v2) (carrier := 1) (fidx := 0)
          (ty := ty2) (m := m2) (c := c) (path := path) (rootVal := rootVal) (xs := xs) (fv := .int keyVal)
          (fr := fr0) (rest := rest) (w := w)
          ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
          (by simp [fr0, Frame.setVal, frame0, hv1lt])
          (by simp [fr0, frame0, hcarTy]) hcinfo hck hsinfo hfts hfi hc hpath hxs0
          (by simp [fr0, frame0, hv2])
        have hs0_1 := steps_call_body_define (blk := blk0) (sid := sid3) (vRes := v3) (site := sp3) (callee := gN256) (args := args)
          (fr := fr1) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
          (by
            rw [hargsEq]
            simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, ha2, fr1, fr0, Frame.setVal, frame0, hv0lt, hv2, hv20])
          h256Some (by simp [fr1, fr0, frame0, hv3]) rfl (hret256 _)
        exact ⟨fr0, s, w, fr2, hent, hs0_0.trans hs0_1, atReturn_of hnf
          (by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr2, fr1, fr0, h0_sz]) ht0 rfl
          (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0]) rfl⟩

/-! ### 3. Scalar integer `to_word` & `write_key` (`u8`..`u128`, `i8`..`i256`) -/

def toWordScalarUOk (U : HModule) (gU : String) (bits : Nat) (signed : Bool) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int b0t)], some b0 =>
      (b0t == bits) && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          if bits == 256 then
            b1.body.isEmpty && b1.term == .base (.ret [.var a0])
          else
            match b1.body, b1.term with
            | [⟨[(v2, .int 256)], .base (.cast cop (.var ca0) (.int 256))⟩], .base (.ret [.var r2]) =>
              ca0 == a0 && r2 == v2 &&
              cop == (if signed then .sext else .zext)
            | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def toWordScalarNOk (P : Program) (gN : FuncId) (bits : Nat) (signed : Bool) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      if signed then
        if bits == 256 then
          match blk.statements.toList, blk.terminator with
          | [⟨_, .define v1 (.call _ gBc args eff)⟩], .return (some opRet) =>
            (v1 < b.values.size) && eff.isEmpty && opRet.value == v1 &&
            match args.toList with
            | [a0] => a0.value == 0 &&
              match P.funcs[gBc]? with
              | some fn => match fn.kind with
                | .intrinsic .bitcast ps res _ =>
                  match ps.toList with
                  | [p0] => isIntTy P p0 256 true && isIntTy P res 256 false
                  | _ => false
                | _ => false
              | none => false
            | _ => false
          | _, _ => false
        else
          match blk.statements.toList, blk.terminator with
          | [⟨_, .define v1 (.forward op0)⟩,
             ⟨_, .define v2 (.scalarCast op1 toTy)⟩,
             ⟨_, .define v3 (.call _ gBc args eff)⟩], .return (some opRet) =>
            (v1 < b.values.size) && (v2 < b.values.size) && (v3 < b.values.size) &&
            eff.isEmpty && op0.value == 0 && op1.value == v1 && opRet.value == v3 &&
            (match b.values[v1]? with | some vi => isIntTy P vi.ty bits true | none => false) &&
            isIntTy P toTy 256 true &&
            match args.toList with
            | [a2] => a2.value == v2 &&
              match P.funcs[gBc]? with
              | some fn => match fn.kind with
                | .intrinsic .bitcast ps res _ =>
                  match ps.toList with
                  | [p0] => isIntTy P p0 256 true && isIntTy P res 256 false
                  | _ => false
                | _ => false
              | none => false
            | _ => false
          | _, _ => false
      else
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.forward op0)⟩,
           ⟨_, .define v2 (.scalarCast op1 toTy)⟩], .return (some opRet) =>
          (v1 < b.values.size) && (v2 < b.values.size) &&
          op0.value == 0 && op1.value == v1 && opRet.value == v2 &&
          (match b.values[v1]? with | some vi => isIntTy P vi.ty bits false | none => false) &&
          isIntTy P toTy 256 false
        | _, _ => false
    | none => false

def writeKeyIntUOk (P : Program) (U : HModule) (gU : String) (bits : Nat) (signed : Bool)
    (gToN gN256 : FuncId) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int 256), (a1, .int b1t)], some b0 =>
      (a0 != a1) && (b1t == bits) &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(v3, .int 256)], .base (.call gToU [.var ta1])⟩,
             ⟨[], .base (.call gU256 [.var ca0, .var ca3])⟩], .base (.ret []) =>
            ta1 == a1 && ca0 == a0 && ca3 == v3 && (v3 != a0) &&
            toWordScalarUOk U gToU bits signed && toWordScalarNOk P gToN bits signed &&
            writeKeyU256Ok P U gU256 gN256
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def writeKeyIntOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (bits : Nat) (signed : Bool) : Bool :=
  (bits == 8 || bits == 16 || bits == 32 || bits == 64 || bits == 128 || (signed && bits == 256)) &&
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 2 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.call _ gToN args1 eff1)⟩,
         ⟨_, .define v3 (.call _ gN256 args2 eff2)⟩], .return none =>
        (v2 < b.values.size) && (v3 < b.values.size) && (v2 != 0) &&
        eff1.isEmpty && eff2.isEmpty &&
        match args1.toList, args2.toList with
        | [a1], [a0, a2] =>
          a1.value == 1 && a0.value == 0 && a2.value == v2 &&
          writeKeyIntUOk P U gU bits signed gToN gN256
        | _, _ => false
      | _, _ => false
    | none => false

private theorem castVal_zext_pattern {st : Fe.Sonatina.H.State} {bits : Nat} {n : Int}
    (hbits : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128)
    (hfit : (Fe.Sem.IntTy.mk bits false).fits n = true) :
    let pat := (Fe.Sem.IntTy.mk bits false).pattern n
    Fe.Sonatina.H.castVal st .zext (.int bits pat) (.int 256) = some (.int 256 n.toNat) ∧
    (Fe.Sem.IntTy.mk 256 false).wrap n = n ∧ n.toNat < 2 ^ 256 ∧ (n.toNat : Int) = n := by
  have hle : bits ≤ 128 := by rcases hbits with rfl | rfl | rfl | rfl | rfl <;> omega
  have h256 : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfit
  have hpowC : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
  rw [← hpowC] at hfit
  have hpat : (Fe.Sem.IntTy.mk bits false).pattern n = n.toNat := by
    simp only [Fe.Sem.IntTy.pattern]
    have hm : n % ((2 ^ bits : Nat) : Int) = n := Int.emod_eq_of_lt hfit.1 (by omega)
    omega
  have hlt256 : n.toNat < 2 ^ 256 := by omega
  have hwrap : (Fe.Sem.IntTy.mk 256 false).wrap n = n := by
    simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    have hm : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hfit.1 (by omega)
    rw [hm, Nat.mod_eq_of_lt hlt256]; omega
  refine ⟨?_, hwrap, hlt256, by omega⟩
  have hmem : (Fe.Sonatina.H.widths.contains 256) = true := by decide
  have hltBits : (bits < 256) := by omega
  simp only [hpat, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value, hmem, 
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Fe.Sonatina.Ty.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
    Fe.Sonatina.CastOp.eval, Fe.Sonatina.wrap]
  congr 1; congr 1; omega

private theorem castVal_sext_pattern {st : Fe.Sonatina.H.State} {bits : Nat} {n : Int}
    (hbits : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128)
    (hfit : (Fe.Sem.IntTy.mk bits true).fits n = true) :
    let pat := (Fe.Sem.IntTy.mk bits true).pattern n
    let w256 := (Fe.Sem.IntTy.mk 256 true).pattern n
    Fe.Sonatina.H.castVal st .sext (.int bits pat) (.int 256) = some (.int 256 w256) ∧
    (Fe.Sem.IntTy.mk 256 true).wrap n = n ∧ w256 < 2 ^ 256 := by
  have hge : 1 ≤ bits ∧ bits < 256 := by rcases hbits with rfl | rfl | rfl | rfl | rfl <;> omega
  have h256 : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by omega : 1 < 2) hge.2
  have hhalf : 2 ^ (bits - 1) < 2 ^ 255 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  have hpowB : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    conv_lhs => rw [show bits = (bits - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpow256 : (2 ^ 256 : Nat) = 2 * 2 ^ 255 := by decide
  simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    ↓reduceIte, decide_eq_true_eq] at hfit
  have hpowHC : ((2 ^ (bits - 1) : Nat) : Int) = (2 : Int) ^ (bits - 1) := by push_cast; rfl
  rw [← hpowHC] at hfit
  have hw256_lt : (Fe.Sem.IntTy.mk 256 true).pattern n < 2 ^ 256 := by
    simp only [Fe.Sem.IntTy.pattern]
    have hpos : 0 ≤ n % ((2 ^ 256 : Nat) : Int) := Int.emod_nonneg _ (by positivity)
    have hlt : n % ((2 ^ 256 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hhalfI : ((2 ^ (bits - 1) : Nat) : Int) < ((2 ^ 255 : Nat) : Int) := Int.ofNat_lt.mpr hhalf
  have hwrap256 : (Fe.Sem.IntTy.mk 256 true).wrap n = n := by
    simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Bool.true_and]
    have hmodLt : (Fe.Sem.IntTy.mk 256 true).pattern n % 2 ^ 256 = (Fe.Sem.IntTy.mk 256 true).pattern n :=
      Nat.mod_eq_of_lt hw256_lt
    have hpat256 : (Fe.Sem.IntTy.mk 256 true).pattern n = (n % ((2 ^ 256 : Nat) : Int)).toNat := rfl
    simp only [hpat256] at hmodLt ⊢
    simp only [hmodLt]
    by_cases hn : 0 ≤ n
    · have hm : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hn (by omega)
      simp only [hm, decide_eq_true_eq]; split <;> omega
    · have hm : n % ((2 ^ 256 : Nat) : Int) = n + ((2 ^ 256 : Nat) : Int) := by
        have h1 : (n + ((2 ^ 256 : Nat) : Int)) % ((2 ^ 256 : Nat) : Int) = n + ((2 ^ 256 : Nat) : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [← Int.add_emod_right n ((2 ^ 256 : Nat) : Int)]; exact h1
      simp only [hm, decide_eq_true_eq]; split <;> omega
  have hpat_lt : (Fe.Sem.IntTy.mk bits true).pattern n < 2 ^ bits := by
    simp only [Fe.Sem.IntTy.pattern]
    have hpos : 0 ≤ n % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg _ (by positivity)
    have hlt : n % ((2 ^ bits : Nat) : Int) < ((2 ^ bits : Nat) : Int) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hsgn : Fe.Sonatina.signed bits ((Fe.Sem.IntTy.mk bits true).pattern n) = n := by
    unfold Fe.Sonatina.signed
    have hpowBC : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
    rw [← hpowBC]
    by_cases hn : 0 ≤ n
    · have hpB : (Fe.Sem.IntTy.mk bits true).pattern n = n.toNat := by
        simp only [Fe.Sem.IntTy.pattern]
        have hm : n % ((2 ^ bits : Nat) : Int) = n := Int.emod_eq_of_lt hn (by omega)
        omega
      rw [hpB]; split <;> omega
    · have hpB : (Fe.Sem.IntTy.mk bits true).pattern n = 2 ^ bits - (-n).toNat := by
        simp only [Fe.Sem.IntTy.pattern]
        have hm : n % ((2 ^ bits : Nat) : Int) = n + ((2 ^ bits : Nat) : Int) := by
          have : (n + ((2 ^ bits : Nat) : Int)) % ((2 ^ bits : Nat) : Int) = n + ((2 ^ bits : Nat) : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [← Int.add_emod_right n ((2 ^ bits : Nat) : Int)]; exact this
        omega
      have hneg : 1 ≤ (-n).toNat ∧ (-n).toNat ≤ 2 ^ (bits - 1) := by omega
      rw [hpB]; split <;> omega
  have hsext : Fe.Sonatina.CastOp.eval .sext bits ((Fe.Sem.IntTy.mk bits true).pattern n) 256 =
      (Fe.Sem.IntTy.mk 256 true).pattern n := by
    simp only [Fe.Sonatina.CastOp.eval]; rw [hsgn]; rfl
  refine ⟨?_, hwrap256, hw256_lt⟩
  have hmem : (Fe.Sonatina.H.widths.contains 256) = true := by decide
  have hltBits : bits < 256 := hge.2
  simp only [Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value, hmem, 
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Fe.Sonatina.Ty.bits, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
    hsext]

private theorem intrinsic_bitcast_i256_u256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {p0 : TypeId} {n : Int}
    (hps : ps = #[p0]) (hp0 : isIntTy P p0 256 true = true) (hres : isIntTy P res 256 false = true) :
    (intrinsic P host .bitcast ps res tyArgs #[.int n] : InterpM Fe.EVM.Env World Value) =
      pure (.int ((Fe.Sem.IntTy.mk 256 true).pattern n)) := by
  subst hps
  unfold isIntTy at hp0 hres
  cases hi0 : P.types[p0]? <;> try (simp [hi0] at hp0; done)
  cases hir : P.types[res]? <;> try (simp [hir] at hres; done)
  rename_i ti0 tir
  rw [hi0] at hp0; rw [hir] at hres
  cases hk0 : ti0.kind <;> try (simp [hk0] at hp0; done)
  cases hkr : tir.kind <;> try (simp [hkr] at hres; done)
  rename_i b0 s0 br sr
  simp only [hk0, beq_iff_eq] at hp0
  simp only [hkr, beq_iff_eq] at hres
  rcases hp0 with ⟨rfl, rfl⟩; rcases hres with ⟨rfl, rfl⟩
  have hsc := scalarArgs_1_nonRef (P := P) (host := host) (p0 := p0) (v0 := .int n)
    (by rintro ⟨_, h⟩; cases h) (by simp [hi0])
  have hunw : unwrapViewTy P p0 = p0 := by simp [unwrapViewTy, hi0, hk0]
  have hwlt : (Fe.Sem.IntTy.mk 256 true).pattern n < 2 ^ 256 := by
    simp only [Fe.Sem.IntTy.pattern]
    have hpos : 0 ≤ n % ((2 ^ 256 : Nat) : Int) := Int.emod_nonneg _ (by positivity)
    have hlt : n % ((2 ^ 256 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hwrapU : (Fe.Sem.IntTy.mk 256 false).wrap n = ((Fe.Sem.IntTy.mk 256 true).pattern n : Int) := by
    simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Int.ofNat (Nat.mod_eq_of_lt hwlt)
  have hcv : (castValue P (P.types.size + 1) p0 res (.int n) : InterpM Fe.EVM.Env World Value) =
      pure (.int ((Fe.Sem.IntTy.mk 256 true).pattern n)) := by
    have hcp : Fold.castP P p0 res (.int n) = some (.int ((Fe.Sem.IntTy.mk 256 true).pattern n)) := by
      simp [Fold.castP, Fold.castWrapP, hi0, hir, hk0, hkr, oneField, fieldTys, hwrapU]
    exact Fold.castP_eq hcp (P.types.size + 1)
  unfold intrinsic
  simp only [show (#[p0].size != #[Value.int n].size) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hsc, hunw, pure_bind, expectSome_some,
    Array.getElem?_singleton, Option.orElse_eq_orElse, Option.orElse_some, hcv]

theorem toWordScalar_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {bits : Nat} {signed : Bool} {n : Int}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World}
    (hbits : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128 ∨ (signed = true ∧ bits = 256))
    (huOk : toWordScalarUOk S.module gU bits signed = true)
    (hnOk : toWordScalarNOk P gN bits signed = true)
    (hfit : (Fe.Sem.IntTy.mk bits signed).fits n = true)
    (hrun : ExecFunc S I gU [.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)] st o) :
    let w256 := (Fe.Sem.IntTy.mk 256 signed).pattern n
    w256 < 2 ^ 256 ∧
    o = .ret [.int 256 w256] st ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int w256) s w) := by
  have hpat_lt : (Fe.Sem.IntTy.mk bits signed).pattern n < 2 ^ bits := by
    simp only [Fe.Sem.IntTy.pattern]
    have hpos : 0 ≤ n % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg _ (by positivity)
    have hlt : n % ((2 ^ bits : Nat) : Int) < (2 ^ bits : Nat) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hw256_lt : (Fe.Sem.IntTy.mk 256 signed).pattern n < 2 ^ 256 := by
    simp only [Fe.Sem.IntTy.pattern]
    have hpos : 0 ≤ n % ((2 ^ 256 : Nat) : Int) := Int.emod_nonneg _ (by positivity)
    have hlt : n % ((2 ^ 256 : Nat) : Int) < (2 ^ 256 : Nat) := Int.emod_lt_of_pos _ (by positivity)
    omega
  -- U side
  have hoEq : o = .ret [.int 256 ((Fe.Sem.IntTy.mk 256 signed).pattern n)] st := by
    unfold toWordScalarUOk at huOk
    cases hf : S.module.func? gU with
    | none => simp [hf] at huOk
    | some f =>
      rw [hf] at huOk; dsimp only at huOk
      generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
      split at huOk; swap; · cases huOk
      rename_i a0 b0t b0
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at huOk
      obtain ⟨⟨⟨hb0t, hph0⟩, hbd0⟩, ht0m⟩ := huOk
      subst b0t
      split at ht0m; swap; · cases ht0m
      rename_i id1 ht0
      split at ht0m; swap; · cases ht0m
      rename_i b1 hb1
      simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
      obtain ⟨hph1, hm1⟩ := ht0m
      cases hrun with
      | mk hf' hb0' hp hr =>
        rw [hf] at hf'; cases hf'
        rw [hb0] at hb0'; cases hb0'
        rw [hps] at hp
        have hfitU : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)) (.int bits) = true := by
          simp [Fe.Sonatina.H.Val.fitsIn]; exact hpat_lt
        have hpEq : bindVals S.module.structs {} [(a0, .int bits)] [.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)] =
            some (({} : HEnv).insert a0 (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n))) := by
          simp [bindVals, hfitU]
        rw [hpEq] at hp; cases hp
        let env0 : HEnv := ({} : HEnv).insert a0 (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n))
        have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
          rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
            ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht; exact hr1
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
          · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
          · rw [hbd0] at hbd; cases hbd
        by_cases h256 : bits = 256
        · subst h256
          simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hm1
          obtain ⟨hbd1, ht1⟩ := hm1
          rcases hblocks_step_noPhis hb1 hph1 hr1 with
            ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
          · rw [hbd1] at hbd; cases hbd; rw [ht1] at ht; simp [stepTerm, evalOp, env0] at ht
          · rw [hbd1] at hbd; cases hbd; rw [ht1] at ht; simp [stepTerm, evalOp, env0] at ht; subst ht; exact ho
          · rw [hbd1] at hbd; cases hbd; rw [ht1] at ht; simp [stepTerm, evalOp, env0] at ht
          · rw [hbd1] at hbd; cases hbd
        · simp only [h256, ↓reduceIte] at hm1
          split at hm1; swap; · cases hm1
          rename_i v2 cop ca0 r2 hbd1 ht1
          simp only [Bool.and_eq_true, beq_iff_eq] at hm1
          obtain ⟨⟨hca0, hr2⟩, hcop⟩ := hm1
          subst ca0; subst r2; subst cop
          have hbitsSmall : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128 := by
            rcases hbits with h | h | h | h | h | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact absurd h h256
          have hcast : stepInst S.ctx I env0 st (.base (.cast (if signed then .sext else .zext) (.var a0) (.int 256))) =
              .ok [.int 256 ((Fe.Sem.IntTy.mk 256 signed).pattern n)] st := by
            cases signed
            · obtain ⟨hc, _, _, hnat⟩ := castVal_zext_pattern (st := st) hbitsSmall hfit
              have hp256 : (Fe.Sem.IntTy.mk 256 false).pattern n = n.toNat := by
                simp only [Fe.Sem.IntTy.pattern]
                have hle : bits ≤ 128 := by rcases hbitsSmall with rfl | rfl | rfl | rfl | rfl <;> omega
                have h256p : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
                simp only [Fe.Sem.IntTy.fits, decide_eq_true_eq] at hfit
                have hm : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hfit.1 (by omega)
                omega
              rw [hp256]
              simp [stepInst, evalOp, env0, Fe.Sonatina.H.Val.isScalar, hc]
            · obtain ⟨hc, _, _⟩ := castVal_sext_pattern (st := st) hbitsSmall hfit
              simp [stepInst, evalOp, env0, Fe.Sonatina.H.Val.isScalar, hc]
          rcases hblocks_step_noPhis hb1 hph1 hr1 with
            ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
          · rw [hbd1] at hbd
            obtain ⟨env1, hbv1, hrest⟩ := hbody_inst_ok hbd hcast
            have henv1 := bindVals_one_insert hbv1; subst henv1
            cases hrest; rw [ht1] at ht; simp [stepTerm, evalOp] at ht
          · rw [hbd1] at hbd
            obtain ⟨env1, hbv1, hrest⟩ := hbody_inst_ok hbd hcast
            have henv1 := bindVals_one_insert hbv1; subst henv1
            cases hrest; rw [ht1] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
          · rw [hbd1] at hbd
            obtain ⟨env1, hbv1, hrest⟩ := hbody_inst_ok hbd hcast
            have henv1 := bindVals_one_insert hbv1; subst henv1
            cases hrest; rw [ht1] at ht; simp [stepTerm, evalOp] at ht
          · rw [hbd1] at hbd
            obtain ⟨env1, hbv1, hrest⟩ := hbody_inst_ok hbd hcast
            have henv1 := bindVals_one_insert hbv1; subst henv1; cases hrest
  refine ⟨hw256_lt, hoEq, ?_⟩
  -- N side
  intro rest
  unfold toWordScalarNOk at hnOk
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblk⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .int n) hbN hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
      cases signed
      · -- unsigned (bits ∈ {8,16,32,64,128})
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        have hbitsSmall : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128 := by
          rcases hbits with h | h | h | h | h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · cases h
        obtain ⟨_, hwrap, _, hnat⟩ := castVal_zext_pattern (st := st) hbitsSmall hfit
        have hp256 : ((Fe.Sem.IntTy.mk 256 false).pattern n : Int) = n := by
          simp only [Fe.Sem.IntTy.pattern]
          have hle : bits ≤ 128 := by rcases hbitsSmall with rfl | rfl | rfl | rfl | rfl <;> omega
          have h256p : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
          simp only [Fe.Sem.IntTy.fits, decide_eq_true_eq] at hfit
          have hm : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hfit.1 (by omega)
          omega
        split at hst; swap; · cases hst
        rename_i sid1 v1 op0 sid2 v2 op1 toTy opRet hs0 ht0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        obtain ⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hop0⟩, hop1⟩, hopRet⟩, hty1⟩, htoTy⟩ := hst
        cases hv1i : b.values[v1]? with
        | none => simp [hv1i] at hty1
        | some vi1 =>
          rw [hv1i] at hty1
          let fr1 := (fr0.setVal v1 (.int n)).succ
          let fr2 := (fr1.setVal v2 (.int n)).succ
          have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.forward op0)⟩ := by simp [← Array.getElem?_toList, hs0]
          have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.scalarCast op1 toTy)⟩ := by simp [← Array.getElem?_toList, hs0]
          have h0_sz : blk0.statements.size = 2 := by have := congrArg List.length hs0; simpa using this
          have hs0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid1) (v := v1) (op := op0) (val := .int n) (fr := fr0) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
            (by rw [hop0]; simp [fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, frame0, hv1])
          have hs0_1 := step_define_scalarCast_int (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid2) (v := v2) (op := op1) (dstTy := toTy)
            (srcTy := vi1.ty) (bits1 := bits) (sg1 := false) (bits2 := 256) (sg2 := false) (a := n)
            (fr := fr1) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
            (by rw [hop1]; simp [fr1, fr0, Frame.setVal, frame0, hv1])
            (by rw [hop1]; simp [fr1, fr0, frame0, hv1i]) hty1 htoTy
            (by simp [fr1, fr0, frame0, hv2])
          rw [hwrap] at hs0_1
          rw [hp256]
          exact ⟨fr0, s, w, fr2, hent, .step hs0_0 (.single hs0_1), atReturn_of hnf
            (by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr2, fr1, fr0, h0_sz]) ht0 rfl
            (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0])
            (by simp only [RetVal]; rw [hopRet]; simp [fr2, fr1, fr0, Frame.setVal, frame0, hv2])⟩
      · -- signed
        simp only [↓reduceIte] at hst
        by_cases h256 : bits = 256
        · subst h256
          simp only [beq_self_eq_true, ↓reduceIte] at hst
          split at hst; swap; · cases hst
          rename_i sid1 v1 sp1 gBc args eff opRet hs0 ht0
          simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hst
          obtain ⟨⟨⟨hv1, heff⟩, hopRet⟩, hrest⟩ := hst
          split at hrest; swap; · cases hrest
          rename_i a0 hargs
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨ha0, hbc⟩ := hrest
          split at hbc; swap; · cases hbc
          rename_i fnB hfnB
          split at hbc; swap; · cases hbc
          rename_i psB resB tyArgsB hfkB
          split at hbc; swap; · cases hbc
          rename_i p0 hpsB
          simp only [Bool.and_eq_true] at hbc
          obtain ⟨hp0Ty, hresTy⟩ := hbc
          have hargsEq : args = #[a0] := by have := congrArg Array.mk hargs; simpa using this
          have hpsEq : psB = #[p0] := by have := congrArg Array.mk hpsB; simpa using this
          have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gBc args #[])⟩ := by
            rw [← heff]; simp [← Array.getElem?_toList, hs0]
          have h0_sz : blk0.statements.size = 1 := by have := congrArg List.length hs0; simpa using this
          have hbcStep := step_call_bitcast_define (host := specHost regionLen creations) (I := I)
            (blk := blk0) (sid := sid1) (v := v1) (sp := sp1) (g := gBc)
            (args := args) (argv := #[.int n]) (fr := fr0) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
            (by rw [hargsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, fr0, Frame.setVal, frame0, hv0lt])
            hfnB hfkB (intrinsic_bitcast_i256_u256 (host := specHost regionLen creations) hpsEq hp0Ty hresTy)
            (by simp [fr0, frame0, hv1])
          let fr1 := (fr0.setVal v1 (.int ((Fe.Sem.IntTy.mk 256 true).pattern n))).succ
          exact ⟨fr0, s, w, fr1, hent, .single hbcStep, atReturn_of hnf
            (by simp [fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr1, fr0, frame0, h0_sz]) ht0 rfl
            (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
            (by simp only [RetVal]; rw [hopRet]; simp [fr1, fr0, Frame.setVal, frame0, hv1])⟩
        · simp only [show (bits == 256) = false from beq_false_of_ne h256, Bool.false_eq_true, ↓reduceIte] at hst
          have hbitsSmall : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128 := by
            rcases hbits with h | h | h | h | h | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact absurd h h256
          obtain ⟨_, hwrap256, _⟩ := castVal_sext_pattern (st := st) hbitsSmall hfit
          split at hst; swap; · cases hst
          rename_i sid1 v1 op0 sid2 v2 op1 toTy sid3 v3 sp3 gBc args eff opRet hs0 ht0
          simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hst
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, heff⟩, hop0⟩, hop1⟩, hopRet⟩, hty1⟩, htoTy⟩, hrest⟩ := hst
          split at hrest; swap; · cases hrest
          rename_i a2 hargs
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨ha2, hbc⟩ := hrest
          split at hbc; swap; · cases hbc
          rename_i fnB hfnB
          split at hbc; swap; · cases hbc
          rename_i psB resB tyArgsB hfkB
          split at hbc; swap; · cases hbc
          rename_i p0 hpsB
          simp only [Bool.and_eq_true] at hbc
          obtain ⟨hp0Ty, hresTy⟩ := hbc
          cases hv1i : b.values[v1]? with
          | none => simp [hv1i] at hty1
          | some vi1 =>
            rw [hv1i] at hty1
            have hargsEq : args = #[a2] := by have := congrArg Array.mk hargs; simpa using this
            have hpsEq : psB = #[p0] := by have := congrArg Array.mk hpsB; simpa using this
            let fr1 := (fr0.setVal v1 (.int n)).succ
            let fr2 := (fr1.setVal v2 (.int n)).succ
            let fr3 := (fr2.setVal v3 (.int ((Fe.Sem.IntTy.mk 256 true).pattern n))).succ
            have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.forward op0)⟩ := by simp [← Array.getElem?_toList, hs0]
            have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.scalarCast op1 toTy)⟩ := by simp [← Array.getElem?_toList, hs0]
            have h0_2 : blk0.statements[2]? = some ⟨sid3, .define v3 (.call sp3 gBc args #[])⟩ := by
              rw [← heff]; simp [← Array.getElem?_toList, hs0]
            have h0_sz : blk0.statements.size = 3 := by have := congrArg List.length hs0; simpa using this
            have hs0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid1) (v := v1) (op := op0) (val := .int n) (fr := fr0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
              (by rw [hop0]; simp [fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, frame0, hv1])
            have hs0_1 := step_define_scalarCast_int (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid2) (v := v2) (op := op1) (dstTy := toTy)
              (srcTy := vi1.ty) (bits1 := bits) (sg1 := true) (bits2 := 256) (sg2 := true) (a := n)
              (fr := fr1) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
              (by rw [hop1]; simp [fr1, fr0, Frame.setVal, frame0, hv1])
              (by rw [hop1]; simp [fr1, fr0, frame0, hv1i]) hty1 htoTy
              (by simp [fr1, fr0, frame0, hv2])
            rw [hwrap256] at hs0_1
            have hs0_2 := step_call_bitcast_define (host := specHost regionLen creations) (I := I)
              (blk := blk0) (sid := sid3) (v := v3) (sp := sp3) (g := gBc)
              (args := args) (argv := #[.int n]) (fr := fr2) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0], by simp [fr2, fr1, fr0, frame0, h0_2], rfl⟩
              (by rw [hargsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha2, fr2, fr1, fr0, Frame.setVal, frame0, hv2])
              hfnB hfkB (intrinsic_bitcast_i256_u256 (host := specHost regionLen creations) hpsEq hp0Ty hresTy)
              (by simp [fr2, fr1, fr0, frame0, hv3])
            exact ⟨fr0, s, w, fr3, hent, .step hs0_0 (.step hs0_1 (.single hs0_2)), atReturn_of hnf
              (by simp [fr3, fr2, fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr3, fr2, fr1, fr0, frame0, h0_sz]) ht0 rfl
              (by simp [fr3, fr2, fr1, fr0, frame0]) (by simp [fr3, fr2, fr1, fr0, frame0])
              (by simp only [RetVal]; rw [hopRet]; simp [fr3, fr2, fr1, fr0, Frame.setVal, frame0, hv3])⟩

theorem writeKeyInt_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {bits : Nat} {signed : Bool} {blk off : Nat} {n : Int}
    {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : writeKeyIntOk P S.module gU gN bits signed = true)
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = blk) (hfit : off + 32 ≤ e.len)
    (hnFit : (Fe.Sem.IntTy.mk bits signed).fits n = true)
    (hrun : ExecFunc S I gU [.ptr blk off, .int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)] st o) :
    let w256 := (Fe.Sem.IntTy.mk 256 signed).pattern n
    let w' : World := { w with memory := (Fe.Sem.natBytes w256 32).write 0 w.memory (e.addr + off) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 w256).cells
    let G' : W := { G with written := (blk, off, off + 32) :: G.written }
    G ≤ G' ∧
    o = .ret [] st' ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int n] #[] rest s w unitValue s w') ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' blk (off + j)) := by
  unfold writeKeyIntOk at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨hbitsB, hrest⟩ := hok
  have hbits : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64 ∨ bits = 128 ∨ (signed = true ∧ bits = 256) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbitsB
    rcases hbitsB with ((((h | h) | h) | h) | h) | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hrest
  | some b =>
    rw [hbN] at hrest; simp only [Bool.and_eq_true] at hrest
    obtain ⟨hin, hblk⟩ := hrest
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid2 v2 sp2 gToN args1 eff1 sid3 v3 sp3 gN256 args2 eff2 hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff] at hst
      obtain ⟨⟨⟨⟨⟨hv2, hv3⟩, hv20⟩, heff1⟩, heff2⟩, hrest2⟩ := hst
      split at hrest2; swap; · cases hrest2
      rename_i a1 a0 a2 hargs1 hargs2
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest2
      obtain ⟨⟨⟨ha1, ha0⟩, ha2⟩, huOk⟩ := hrest2
      have hargs1Eq : args1 = #[a1] := by have := congrArg Array.mk hargs1; simpa using this
      have hargs2Eq : args2 = #[a0, a2] := by have := congrArg Array.mk hargs2; simpa using this
      unfold writeKeyIntUOk at huOk
      cases hf : S.module.func? gU with
      | none => simp [hf] at huOk
      | some f =>
        rw [hf] at huOk; dsimp only at huOk
        generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
        split at huOk; swap; · cases huOk
        rename_i ua0 ua1 ub1t b0
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.isEmpty_iff] at huOk
        obtain ⟨⟨⟨⟨hune, hub1t⟩, hph0⟩, hbd0⟩, ht0m⟩ := huOk
        subst ub1t
        split at ht0m; swap; · cases ht0m
        rename_i id1 hut0
        split at ht0m; swap; · cases ht0m
        rename_i b1 hb1
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
        obtain ⟨hph1, hm1⟩ := ht0m
        split at hm1; swap; · cases hm1
        rename_i v3u gToU ta1 gU256 ca0 ca3 hbd1 hut1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm1
        obtain ⟨⟨⟨⟨⟨⟨hta1, hca0⟩, hca3⟩, hv30⟩, htoUOk⟩, htoNOk⟩, h256Ok⟩ := hm1
        subst ta1; subst ca0; subst ca3
        have hpat_lt : (Fe.Sem.IntTy.mk bits signed).pattern n < 2 ^ bits := by
          simp only [Fe.Sem.IntTy.pattern]
          have hpos : 0 ≤ n % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg _ (by positivity)
          have hlt : n % ((2 ^ bits : Nat) : Int) < (2 ^ bits : Nat) := Int.emod_lt_of_pos _ (by positivity)
          omega
        let w256 := (Fe.Sem.IntTy.mk 256 signed).pattern n
        have hU : o = .ret [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 w256).cells) ∧
            (∀ rest, ReturnsTo P (specHost regionLen creations) I gToN #[.int n] #[] rest s w (.int w256) s w) ∧
            (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int w256] #[] rest s w unitValue s
              { w with memory := (Fe.Sem.natBytes w256 32).write 0 w.memory (e.addr + off) 32 }) ∧
            (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
             G ≤ G' ∧
             StRel G' s { w with memory := (Fe.Sem.natBytes w256 32).write 0 w.memory (e.addr + off) 32 }
               (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 w256).cells) ∧
             ∀ j < 32, Written G' blk (off + j)) := by
          cases hrun with
          | mk hf' hb0' hp hr =>
            rw [hf] at hf'; cases hf'
            rw [hb0] at hb0'; cases hb0'
            rw [hps] at hp
            have hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.ptr blk off) (.int 256) = true := by simp [Fe.Sonatina.H.Val.fitsIn]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
            have hfit1 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)) (.int bits) = true := by
              simp [Fe.Sonatina.H.Val.fitsIn]; exact hpat_lt
            have hpEq : bindVals S.module.structs {} [(ua0, .int 256), (ua1, .int bits)]
                [.ptr blk off, .int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)] =
                some ((({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n))) := by
              simp [bindVals, hfit0, hfit1]
            rw [hpEq] at hp; cases hp
            let env0 : HEnv := (({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n))
            have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
              rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
                ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht; exact hr1
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd
            have hbd1_go : ∀ {oB}, ExecBody S I env0 b1.body st oB →
                oB = .cont (env0.insert v3u (.int 256 w256)) (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 w256).cells) ∧
                (∀ rest, ReturnsTo P (specHost regionLen creations) I gToN #[.int n] #[] rest s w (.int w256) s w) ∧
                (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int w256] #[] rest s w unitValue s
                  { w with memory := (Fe.Sem.natBytes w256 32).write 0 w.memory (e.addr + off) 32 }) ∧
                (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
                 G ≤ G' ∧
                 StRel G' s { w with memory := (Fe.Sem.natBytes w256 32).write 0 w.memory (e.addr + off) 32 }
                   (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 w256).cells) ∧
                 ∀ j < 32, Written G' blk (off + j)) := by
              intro oB hbd
              rw [hbd1] at hbd
              have hev1 : [Fe.Sonatina.Operand.var ua1].mapM (evalOp env0) =
                  some [.int bits ((Fe.Sem.IntTy.mk bits signed).pattern n)] := by simp [evalOp, env0]
              rcases hbody_call_step hbd hev1 with ⟨vs1, st1, _, hcall1, hbv1, hrest1⟩ | ⟨_, hcall1, _⟩
              · obtain ⟨hwLt, ho1, hretTo⟩ := toWordScalar_sound (regionLen := regionLen) (creations := creations)
                  hbits htoUOk htoNOk hnFit hcall1
                cases ho1
                have henv1 := bindVals_one_insert hbv1; subst henv1
                have hev2 : [Fe.Sonatina.Operand.var ua0, .var v3u].mapM (evalOp (env0.insert v3u (.int 256 w256))) =
                    some [.ptr blk off, .int 256 w256] := by
                  have h0' : (env0.insert v3u (.int 256 w256))[ua0]? = some (.ptr blk off) := by
                    rw [insert_ne hv30, insert_ne (Ne.symm hune)]; simp
                  simp [evalOp, h0']
                rcases hbody_call_step hrest1 hev2 with ⟨vs2, st2, _, hcall2, hbv2, hrest2⟩ | ⟨_, hcall2, _⟩
                · obtain ⟨hG, ho2, hret256, hrel', hwr⟩ :=
                    writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                      h256Ok hrel he hb hfit hwLt hcall2
                  cases ho2; cases hbv2; cases hrest2
                  exact ⟨rfl, hretTo, hret256, hG, hrel', hwr⟩
                · obtain ⟨_, ho2, _, _, _⟩ :=
                    writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                      h256Ok hrel he hb hfit hwLt hcall2
                  cases ho2
              · obtain ⟨_, ho1, _⟩ := toWordScalar_sound (regionLen := regionLen) (creations := creations) (s := s) (w := w)
                  hbits htoUOk htoNOk hnFit hcall1
                cases ho1
            rcases hblocks_step_noPhis hb1 hph1 hr1 with
              ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
            · obtain ⟨hcont, _, _, _⟩ := hbd1_go hbd; cases hcont; rw [hut1] at ht; cases ht
            · obtain ⟨hcont, hretTo, hret256, hG, hrel', hwr⟩ := hbd1_go hbd; cases hcont
              rw [hut1] at ht; simp [stepTerm] at ht; subst ht
              exact ⟨ho, hretTo, hret256, hG, hrel', hwr⟩
            · obtain ⟨hcont, _, _, _⟩ := hbd1_go hbd; cases hcont; rw [hut1] at ht; cases ht
            · obtain ⟨hcont, _, _, _⟩ := hbd1_go hbd; cases hcont
        obtain ⟨hoEq, hretTo, hret256, hG, hrel', hwr⟩ := hU
        refine ⟨hG, hoEq, ?_, hrel', hwr⟩
        intro rest
        have hent := enterSimple0_2_nonCap (host := specHost regionLen creations) (I := I) (s := s) (w := w)
          (v0 := .ptr (e.addr + off)) (v1 := .int n) hbN hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv1lt : 1 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hv0lt : 0 < b.values.size := by omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have htoSome : (nBodyOf P gToN).isSome = true := by
          unfold toWordScalarNOk at htoNOk; cases h : nBodyOf P gToN <;> simp [h] at htoNOk ⊢
        have h256Some : (nBodyOf P gN256).isSome = true := by
          unfold writeKeyU256Ok writeKeyU256NOk at h256Ok; simp only [Bool.and_eq_true] at h256Ok
          cases h : nBodyOf P gN256 <;> simp [h] at h256Ok ⊢
        let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.int n)
        let fr1 := (fr0.setVal v2 (.int w256)).succ
        let fr2 := (fr1.setVal v3 unitValue).succ
        have h0_0 : blk0.statements[0]? = some ⟨sid2, .define v2 (.call sp2 gToN args1 #[])⟩ := by
          rw [← heff1]; simp [← Array.getElem?_toList, hs0]
        have h0_1 : blk0.statements[1]? = some ⟨sid3, .define v3 (.call sp3 gN256 args2 #[])⟩ := by
          rw [← heff2]; simp [← Array.getElem?_toList, hs0]
        have h0_sz : blk0.statements.size = 2 := by have := congrArg List.length hs0; simpa using this
        have hs0_0 := steps_call_body_define (blk := blk0) (sid := sid2) (vRes := v2) (site := sp2) (callee := gToN) (args := args1)
          (fr := fr0) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
          (by rw [hargs1Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha1, fr0, Frame.setVal, frame0, hv1lt])
          htoSome (by simp [fr0, frame0, hv2]) rfl (hretTo _)
        have hs0_1 := steps_call_body_define (blk := blk0) (sid := sid3) (vRes := v3) (site := sp3) (callee := gN256) (args := args2)
          (argv := #[.ptr (e.addr + off), .int ((Fe.Sem.IntTy.mk 256 signed).pattern n)]) (fr := fr1) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
          (by rw [hargs2Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0, ha2, fr1, fr0, Frame.setVal, frame0, hv0lt, hv2, hv20]; rfl)
          h256Some (by simp [fr1, fr0, frame0, hv3]) rfl (hret256 _)
        exact ⟨fr0, s, w, fr2, hent, hs0_0.trans hs0_1, atReturn_of hnf
          (by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr2, fr1, fr0, h0_sz]) ht0 rfl
          (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0]) rfl⟩

/-! ### 4. `bool` `write_key` -/

def writeKeyBoolUOk (P : Program) (U : HModule) (gU : String) (gN256 : FuncId) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .int 256), (a1, .int 1)], some b0 =>
      (a0 != a1) && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty &&
          match b1.term with
          | .base (.br (.var ba1) id2 id3) =>
            ba1 == a1 && (id2 != id3) &&
            match f.block? id2, f.block? id3 with
            | some b2, some b3 =>
              b2.phis.isEmpty && b2.body.isEmpty &&
              b3.phis.isEmpty && b3.body.isEmpty &&
              match b2.term, b3.term with
              | .base (.jump id4), .base (.jump id4') =>
                id4 == id4' &&
                match f.block? id4 with
                | some b4 =>
                  match b4.phis, b4.body, b4.term with
                  | [⟨v6, .int 256, [(.imm 256 1, p2), (.imm 256 0, p3)]⟩],
                    [⟨[], .base (.call gU256 [.var ca0, .var ca6])⟩],
                    .base (.ret []) =>
                    p2 == id2 && p3 == id3 && ca0 == a0 && ca6 == v6 && (v6 != a0) &&
                    writeKeyU256Ok P U gU256 gN256
                  | [⟨v6, .int 256, [(.imm 256 0, p3), (.imm 256 1, p2)]⟩],
                    [⟨[], .base (.call gU256 [.var ca0, .var ca6])⟩],
                    .base (.ret []) =>
                    p2 == id2 && p3 == id3 && ca0 == a0 && ca6 == v6 && (v6 != a0) &&
                    writeKeyU256Ok P U gU256 gN256
                  | _, _, _ => false
                | none => false
              | _, _ => false
            | _, _ => false
          | _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def writeKeyBoolOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 2 none &&
    match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
    | some blk0, some blk1, some blk2, some blk3 =>
      blk0.params.isEmpty && blk1.params.isEmpty && blk2.params.isEmpty &&
      match blk0.statements.toList, blk0.terminator,
            blk1.statements.toList, blk1.terminator,
            blk2.statements.toList, blk2.terminator,
            blk3.params.toList, blk3.statements.toList, blk3.terminator with
      | [⟨_, .define v3 (.forward op1)⟩], .branch op3 ⟨1, a0t⟩ ⟨2, a0e⟩,
        [⟨_, .define v4 (.const c1)⟩, ⟨_, .define v5 (.forward op4)⟩], .goto ⟨3, a1g⟩,
        [⟨_, .define v6 (.const c0)⟩, ⟨_, .define v7 (.forward op6)⟩], .goto ⟨3, a2g⟩,
        [p3], [⟨_, .define v8 (.call _ gN256 args eff)⟩], .return none =>
        (v3 < b.values.size) && (v4 < b.values.size) && (v5 < b.values.size) &&
        (v6 < b.values.size) && (v7 < b.values.size) && (v8 < b.values.size) &&
        (p3 < b.values.size) &&
        (v3 != 0) && (v4 != 0) && (v5 != 0) && (v6 != 0) && (v7 != 0) && (p3 != 0) &&
        a0t.isEmpty && a0e.isEmpty && eff.isEmpty &&
        op1.value == 1 && op3.value == v3 && op4.value == v4 && op6.value == v6 &&
        sconstIntIs P c1 1 && sconstIntIs P c0 0 &&
        match a1g.toList, a2g.toList, args.toList with
        | [g1], [g2], [ca0, cap3] =>
          g1.value == v5 && g2.value == v7 && ca0.value == 0 && cap3.value == p3 &&
          writeKeyBoolUOk P U gU gN256
        | _, _, _ => false
      | _, _, _, _, _, _, _, _, _ => false
    | _, _, _, _ => false

theorem writeKeyBool_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {blk off : Nat} {bv : Bool}
    {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : writeKeyBoolOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = blk) (hfit : off + 32 ≤ e.len)
    (hrun : ExecFunc S I gU [.ptr blk off, .int 1 (if bv then 1 else 0)] st o) :
    let val : Nat := if bv then 1 else 0
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells
    let G' : W := { G with written := (blk, off, off + 32) :: G.written }
    G ≤ G' ∧
    o = .ret [] st' ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .bool bv] #[] rest s w unitValue s w') ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' blk (off + j)) := by
  let val : Nat := if bv then 1 else 0
  have hvalLt : val < 2 ^ 256 := by cases bv <;> simp [val]
  unfold writeKeyBoolOk at hok
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hok
  | some b =>
    rw [hbN] at hok; simp only [Bool.and_eq_true] at hok
    obtain ⟨hin, hblks⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
    rw [h0] at hblks
    cases h1 : b.blocks[1]? with
    | none => rw [h1] at hblks; cases hblks
    | some blk1 =>
    rw [h1] at hblks
    cases h2 : b.blocks[2]? with
    | none => rw [h2] at hblks; cases hblks
    | some blk2 =>
    rw [h2] at hblks
    cases h3 : b.blocks[3]? with
    | none => rw [h3] at hblks; cases hblks
    | some blk3 =>
    rw [h3] at hblks
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
    obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hst⟩ := hblks
    split at hst; swap; · cases hst
    rename_i sid3 v3 op1 op3 a0t a0e sid4 v4 c1 sid5 v5 op4 a1g sid6 v6 c0 sid7 v7 op6 a2g
      p3 sid8 v8 sp8 gN256 args eff hs0 ht0 hs1 ht1 hs2 ht2 hp3 hs3 ht3
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff, beq_iff_eq] at hst
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv3, hv4⟩, hv5⟩, hv6⟩, hv7⟩, hv8⟩, hvp3⟩,
      hv30⟩, hv40⟩, hv50⟩, hv60⟩, hv70⟩, hp30⟩, ha0t⟩, ha0e⟩, heff⟩, hop1⟩, hop3⟩, hop4⟩, hop6⟩, hc1⟩, hc0⟩, hrest⟩ := hst
    split at hrest; swap; · cases hrest
    rename_i g1 g2 ca0 cap3 ha1g ha2g hargs
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨hg1, hg2⟩, hca0⟩, hcap3⟩, huOk⟩ := hrest
    have ha1gEq : a1g = #[g1] := by have := congrArg Array.mk ha1g; simpa using this
    have ha2gEq : a2g = #[g2] := by have := congrArg Array.mk ha2g; simpa using this
    have hargsEq : args = #[ca0, cap3] := by have := congrArg Array.mk hargs; simpa using this
    -- U side
    have hU : o = .ret [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) ∧
        (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int val] #[] rest s w unitValue s
          { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }) ∧
        (nBodyOf P gN256).isSome = true ∧
        (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
         G ≤ G' ∧
         StRel G' s { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
           (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) ∧
         ∀ j < 32, Written G' blk (off + j)) := by
      unfold writeKeyBoolUOk at huOk
      cases hf : S.module.func? gU with
      | none => simp [hf] at huOk
      | some f =>
        rw [hf] at huOk; dsimp only at huOk
        generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
        split at huOk; swap; · cases huOk
        rename_i ua0 ua1 b0
        simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at huOk
        obtain ⟨⟨⟨hune, hph0⟩, hbd0⟩, ht0m⟩ := huOk
        split at ht0m; swap; · cases ht0m
        rename_i id1 hut0
        split at ht0m; swap; · cases ht0m
        rename_i b1 hb1
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
        obtain ⟨⟨hph1, hbd1⟩, ht1m⟩ := ht0m
        split at ht1m; swap; · cases ht1m
        rename_i ba1 id2 id3 hut1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht1m
        obtain ⟨⟨hba1, h23ne⟩, h23m⟩ := ht1m
        subst ba1
        split at h23m; swap; · cases h23m
        rename_i b2 b3 hb2 hb3
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h23m
        obtain ⟨⟨⟨⟨hph2, hbd2⟩, hph3⟩, hbd3⟩, ht23m⟩ := h23m
        split at ht23m; swap; · cases ht23m
        rename_i id4 id4' hut2 hut3
        simp only [Bool.and_eq_true, beq_iff_eq] at ht23m
        obtain ⟨rfl, hb4m⟩ := ht23m
        split at hb4m; swap; · cases hb4m
        rename_i b4 hb4
        have hcommon : ∀ {v6 : Nat} {gU256 : String},
            v6 ≠ ua0 → writeKeyU256Ok P S.module gU256 gN256 = true →
            b4.body = [⟨[], .base (.call gU256 [.var ua0, .var v6])⟩] →
            b4.term = .base (.ret []) →
            (∀ env0, Fe.Sonatina.H.enter S.module.structs env0 (some (if bv then id2 else id3)) b4 =
              some (env0.insert v6 (.int 256 val))) →
            o = .ret [] (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) ∧
            (∀ rest, ReturnsTo P (specHost regionLen creations) I gN256 #[.ptr (e.addr + off), .int val] #[] rest s w unitValue s
              { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }) ∧
            (nBodyOf P gN256).isSome = true ∧
            (let G' : W := { G with written := (blk, off, off + 32) :: G.written }
             G ≤ G' ∧
             StRel G' s { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
               (st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells) ∧
             ∀ j < 32, Written G' blk (off + j)) := by
          intro v6 gU256 hv60 h256Ok hbd4 hut4 hphi
          have h256Some : (nBodyOf P gN256).isSome = true := by
            unfold writeKeyU256Ok writeKeyU256NOk at h256Ok; simp only [Bool.and_eq_true] at h256Ok
            cases h : nBodyOf P gN256 <;> simp [h] at h256Ok ⊢
          cases hrun with
          | mk hf' hb0' hp hr =>
            rw [hf] at hf'; cases hf'
            rw [hb0] at hb0'; cases hb0'
            rw [hps] at hp
            have hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.ptr blk off) (.int 256) = true := by simp [Fe.Sonatina.H.Val.fitsIn]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
            have hfit1 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int 1 val) (.int 1) = true := by
              cases bv <;> simp [val, Fe.Sonatina.H.Val.fitsIn]
            have hpEq : bindVals S.module.structs {} [(ua0, .int 256), (ua1, .int 1)]
                [.ptr blk off, .int 1 val] =
                some ((({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.int 1 val)) := by
              simp [bindVals, hfit0, hfit1]
            rw [hpEq] at hp; cases hp
            let env0 : HEnv := (({} : HEnv).insert ua0 (.ptr blk off)).insert ua1 (.int 1 val)
            have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
              rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
                ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht; exact hr1
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd
            have hrMid : ExecBlocks S I f env0 (some id1) (if bv then id2 else id3) st o := by
              rcases hblocks_step_noPhis hb1 hph1 hr1 with
                ⟨_, _, _, hbd, ht, hrM⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
              · rw [hbd1] at hbd; cases hbd; rw [hut1] at ht
                cases bv <;> simp [stepTerm, evalOp, env0, val, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht <;>
                  (subst ht; exact hrM)
              · rw [hbd1] at hbd; cases hbd; rw [hut1] at ht
                cases bv <;> simp [stepTerm, evalOp, env0, val, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
              · rw [hbd1] at hbd; cases hbd; rw [hut1] at ht
                cases bv <;> simp [stepTerm, evalOp, env0, val, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
              · rw [hbd1] at hbd; cases hbd
            have hr4 : ExecBlocks S I f env0 (some (if bv then id2 else id3)) id4 st o := by
              cases bv
              · simp only [Bool.false_eq_true, ↓reduceIte] at hrMid ⊢
                rcases hblocks_step_noPhis hb3 hph3 hrMid with
                  ⟨_, _, _, hbd, ht, hr4⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
                · rw [hbd3] at hbd; cases hbd; rw [hut3] at ht; cases ht; exact hr4
                · rw [hbd3] at hbd; cases hbd; rw [hut3] at ht; cases ht
                · rw [hbd3] at hbd; cases hbd; rw [hut3] at ht; cases ht
                · rw [hbd3] at hbd; cases hbd
              · simp only [↓reduceIte] at hrMid ⊢
                rcases hblocks_step_noPhis hb2 hph2 hrMid with
                  ⟨_, _, _, hbd, ht, hr4⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
                · rw [hbd2] at hbd; cases hbd; rw [hut2] at ht; cases ht; exact hr4
                · rw [hbd2] at hbd; cases hbd; rw [hut2] at ht; cases ht
                · rw [hbd2] at hbd; cases hbd; rw [hut2] at ht; cases ht
                · rw [hbd2] at hbd; cases hbd
            cases hr4 with
            | goto hblk4 hph4 hbd ht hrNext =>
              rw [hb4] at hblk4; cases hblk4
              rw [hphi env0] at hph4; cases hph4
              rw [hbd4] at hbd
              have hev : [Fe.Sonatina.Operand.var ua0, .var v6].mapM (evalOp (env0.insert v6 (.int 256 val))) =
                  some [.ptr blk off, .int 256 val] := by
                have h0' : (env0.insert v6 (.int 256 val))[ua0]? = some (.ptr blk off) := by
                  rw [insert_ne hv60, insert_ne (Ne.symm hune)]; simp
                simp [evalOp, h0']
              rcases hbody_call_step hbd hev with ⟨vs, st1, _, hcall, hbv, hrest⟩ | ⟨_, hcall, _⟩
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256; cases hbv; cases hrest; rw [hut4] at ht; cases ht
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256
            | ret hblk4 hph4 hbd ht =>
              rw [hb4] at hblk4; cases hblk4
              rw [hphi env0] at hph4; cases hph4
              rw [hbd4] at hbd
              have hev : [Fe.Sonatina.Operand.var ua0, .var v6].mapM (evalOp (env0.insert v6 (.int 256 val))) =
                  some [.ptr blk off, .int 256 val] := by
                have h0' : (env0.insert v6 (.int 256 val))[ua0]? = some (.ptr blk off) := by
                  rw [insert_ne hv60, insert_ne (Ne.symm hune)]; simp
                simp [evalOp, h0']
              rcases hbody_call_step hbd hev with ⟨vs, st1, _, hcall, hbv, hrest⟩ | ⟨_, hcall, _⟩
              · obtain ⟨hG, ho256, hret256, hrel', hwr⟩ :=
                  writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                    h256Ok hrel he hb hfit hvalLt hcall
                cases ho256; cases hbv; cases hrest
                rw [hut4] at ht; simp [stepTerm] at ht; subst ht
                exact ⟨rfl, hret256, h256Some, hG, hrel', hwr⟩
              · obtain ⟨_, ho256, _, _, _⟩ :=
                  writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                    h256Ok hrel he hb hfit hvalLt hcall
                cases ho256
            | halt hblk4 hph4 hbd ht =>
              rw [hb4] at hblk4; cases hblk4
              rw [hphi env0] at hph4; cases hph4
              rw [hbd4] at hbd
              have hev : [Fe.Sonatina.Operand.var ua0, .var v6].mapM (evalOp (env0.insert v6 (.int 256 val))) =
                  some [.ptr blk off, .int 256 val] := by
                have h0' : (env0.insert v6 (.int 256 val))[ua0]? = some (.ptr blk off) := by
                  rw [insert_ne hv60, insert_ne (Ne.symm hune)]; simp
                simp [evalOp, h0']
              rcases hbody_call_step hbd hev with ⟨vs, st1, _, hcall, hbv, hrest⟩ | ⟨_, hcall, _⟩
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256; cases hbv; cases hrest; rw [hut4] at ht; cases ht
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256
            | bodyHalt hblk4 hph4 hbd =>
              rw [hb4] at hblk4; cases hblk4
              rw [hphi env0] at hph4; cases hph4
              rw [hbd4] at hbd
              have hev : [Fe.Sonatina.Operand.var ua0, .var v6].mapM (evalOp (env0.insert v6 (.int 256 val))) =
                  some [.ptr blk off, .int 256 val] := by
                have h0' : (env0.insert v6 (.int 256 val))[ua0]? = some (.ptr blk off) := by
                  rw [insert_ne hv60, insert_ne (Ne.symm hune)]; simp
                simp [evalOp, h0']
              rcases hbody_call_step hbd hev with ⟨vs, st1, _, hcall, hbv, hrest⟩ | ⟨_, hcall, _⟩
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256; cases hbv; cases hrest
              · obtain ⟨_, ho256, _, _, _⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
                  h256Ok hrel he hb hfit hvalLt hcall
                cases ho256
        split at hb4m
        · rename_i v6 p2 p3 gU256 ca0 ca6 hph4 hbd4 hut4
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb4m
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hv60⟩, h256Ok⟩ := hb4m
          exact hcommon hv60 h256Ok hbd4 hut4 (fun env0 => by
            cases bv <;> simp [Fe.Sonatina.H.enter, hph4, val, h23ne, evalOp, bindVals,
              Fe.Sonatina.H.Val.fitsIn])
        · rename_i v6 p3 p2 gU256 ca0 ca6 hph4 hbd4 hut4
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb4m
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hv60⟩, h256Ok⟩ := hb4m
          exact hcommon hv60 h256Ok hbd4 hut4 (fun env0 => by
            cases bv <;> simp [Fe.Sonatina.H.enter, hph4, val, Ne.symm h23ne, evalOp, bindVals,
              Fe.Sonatina.H.Val.fitsIn])
        · cases hb4m
    obtain ⟨hoEq, hret256, h256Some, hG, hrel', hwr⟩ := hU
    refine ⟨hG, hoEq, ?_, hrel', hwr⟩
    intro rest
    have hent := enterSimple0_2_nonCap (host := specHost regionLen creations) (I := I) (s := s) (w := w)
      (v0 := .ptr (e.addr + off)) (v1 := .bool bv) hbN hin
    have hnf : NoFlags b := by
      unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
      exact simpleNoFlags_noFlags hin.1.1.1.2
    have hv1lt : 1 < b.values.size := by
      unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
    have hv0lt : 0 < b.values.size := by omega
    have hfr0_blk : b.entry = 0 := by
      unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
    let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.bool bv)
    let fr0_1 := (fr0.setVal v3 (.bool bv)).succ
    have h0_0 : blk0.statements[0]? = some ⟨sid3, .define v3 (.forward op1)⟩ := by simp [← Array.getElem?_toList, hs0]
    have h0_sz : blk0.statements.size = 1 := by have := congrArg List.length hs0; simpa using this
    have hs0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid3) (v := v3) (op := op1) (val := .bool bv) (fr := fr0) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
      (by rw [hop1]; simp [fr0, Frame.setVal, frame0, hv1lt]) (by simp [fr0, frame0, hv3])
    have hp3Eq : blk3.params = #[p3] := by have := congrArg Array.mk hp3; simpa using this
    have h3_0 : blk3.statements[0]? = some ⟨sid8, .define v8 (.call sp8 gN256 args #[])⟩ := by
      rw [← heff]; simp [← Array.getElem?_toList, hs3]
    have h3_sz : blk3.statements.size = 1 := by have := congrArg List.length hs3; simpa using this
    cases bv
    · -- bv = false -> bb2 -> bb3
      let fr2 := fr0_1.goto 2
      let fr2_1 := (fr2.setVal v6 (.int 0)).succ
      let fr2_2 := (fr2_1.setVal v7 (.int 0)).succ
      let fr3 := (fr2_2.setVal p3 (.int 0)).goto 3
      let fr3_1 := (fr3.setVal v8 unitValue).succ
      have hs0_T := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_1) (blk := blk0) (blkT := blk2) (bVal := false) (rest := rest) (s := s) (w := w)
        hnf (by simp [fr0_1, fr0, frame0, hfr0_blk, h0]) (by simp [fr0_1, fr0, frame0, h0_sz]) rfl ht0
        (by rw [hop3]; simp [fr0_1, fr0, Frame.setVal, frame0, hv3])
        (by simp [ha0e]) (by simp [fr0_1, fr0, frame0, h2]) hp2
      have h2_0 : blk2.statements[0]? = some ⟨sid6, .define v6 (.const c0)⟩ := by simp [← Array.getElem?_toList, hs2]
      have h2_1 : blk2.statements[1]? = some ⟨sid7, .define v7 (.forward op6)⟩ := by simp [← Array.getElem?_toList, hs2]
      have h2_sz : blk2.statements.size = 2 := by have := congrArg List.length hs2; simpa using this
      have hs2_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (blk := blk2) (sid := sid6) (v := v6) (fr := fr2) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr2, fr0_1, fr0, frame0, h2], by simp [fr2, h2_0], rfl⟩
        (evalExpr_sconstInt (by decide) hc0) (by simp [fr2, fr0_1, fr0, frame0, hv6])
      have hs2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blk2) (sid := sid7) (v := v7) (op := op6) (val := .int 0) (fr := fr2_1) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr2_1, fr2, fr0_1, fr0, frame0, h2], by simp [fr2_1, fr2, h2_1], rfl⟩
        (by rw [hop6]; simp [fr2_1, fr2, fr0_1, fr0, Frame.setVal, frame0, hv6]) (by simp [fr2_1, fr2, fr0_1, fr0, frame0, hv7])
      have hs2_T := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr2_2) (blk := blk2) (blkT := blk3) (argOp := g2) (pId := p3) (val := .int 0) (rest := rest) (s := s) (w := w)
        hnf (by simp [fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, h2]) (by simp [fr2_2, fr2_1, fr2, h2_sz]) rfl
        (by rw [ha2gEq] at ht2; exact ht2) (by simp [fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, h3]) hp3Eq
        (by rw [hg2]; simp [fr2_2, fr2_1, fr2, fr0_1, fr0, Frame.setVal, frame0, hv7])
        (by simp [fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, hvp3])
      have hs3_0 := steps_call_body_define (blk := blk3) (sid := sid8) (vRes := v8) (site := sp8) (callee := gN256) (args := args)
        (fr := fr3) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, h3], by simp [fr3, h3_0], rfl⟩
        (by rw [hargsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, hca0, hcap3,
          fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, Frame.setVal, frame0, hv0lt, hvp3,
          hv30, hv60, hv70, hp30])
        h256Some (by simp [fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, hv8]) rfl (hret256 _)
      exact ⟨fr0, s, w, fr3_1, hent, (Steps.step hs0_0 (.step hs0_T (.step hs2_0 (.step hs2_1 (.single hs2_T))))).trans hs3_0,
        atReturn_of hnf (by simp [fr3_1, fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, frame0, h3])
        (by simp [fr3_1, fr3, h3_sz]) ht3 rfl
        (by simp [fr3_1, fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, frame0])
        (by simp [fr3_1, fr3, fr2_2, fr2_1, fr2, fr0_1, fr0, frame0]) rfl⟩
    · -- bv = true -> bb1 -> bb3
      let fr1 := fr0_1.goto 1
      let fr1_1 := (fr1.setVal v4 (.int 1)).succ
      let fr1_2 := (fr1_1.setVal v5 (.int 1)).succ
      let fr3 := (fr1_2.setVal p3 (.int 1)).goto 3
      let fr3_1 := (fr3.setVal v8 unitValue).succ
      have hs0_T := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_1) (blk := blk0) (blkT := blk1) (bVal := true) (rest := rest) (s := s) (w := w)
        hnf (by simp [fr0_1, fr0, frame0, hfr0_blk, h0]) (by simp [fr0_1, fr0, frame0, h0_sz]) rfl ht0
        (by rw [hop3]; simp [fr0_1, fr0, Frame.setVal, frame0, hv3])
        (by simp [ha0t]) (by simp [fr0_1, fr0, frame0, h1]) hp1
      have h1_0 : blk1.statements[0]? = some ⟨sid4, .define v4 (.const c1)⟩ := by simp [← Array.getElem?_toList, hs1]
      have h1_1 : blk1.statements[1]? = some ⟨sid5, .define v5 (.forward op4)⟩ := by simp [← Array.getElem?_toList, hs1]
      have h1_sz : blk1.statements.size = 2 := by have := congrArg List.length hs1; simpa using this
      have hs1_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (blk := blk1) (sid := sid4) (v := v4) (fr := fr1) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr1, fr0_1, fr0, frame0, h1], by simp [fr1, h1_0], rfl⟩
        (evalExpr_sconstInt (by decide) hc1) (by simp [fr1, fr0_1, fr0, frame0, hv4])
      have hs1_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blk1) (sid := sid5) (v := v5) (op := op4) (val := .int 1) (fr := fr1_1) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr1_1, fr1, fr0_1, fr0, frame0, h1], by simp [fr1_1, fr1, h1_1], rfl⟩
        (by rw [hop4]; simp [fr1_1, fr1, fr0_1, fr0, Frame.setVal, frame0, hv4]) (by simp [fr1_1, fr1, fr0_1, fr0, frame0, hv5])
      have hs1_T := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr1_2) (blk := blk1) (blkT := blk3) (argOp := g1) (pId := p3) (val := .int 1) (rest := rest) (s := s) (w := w)
        hnf (by simp [fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, h1]) (by simp [fr1_2, fr1_1, fr1, h1_sz]) rfl
        (by rw [ha1gEq] at ht1; exact ht1) (by simp [fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, h3]) hp3Eq
        (by rw [hg1]; simp [fr1_2, fr1_1, fr1, fr0_1, fr0, Frame.setVal, frame0, hv5])
        (by simp [fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, hvp3])
      have hs3_0 := steps_call_body_define (blk := blk3) (sid := sid8) (vRes := v8) (site := sp8) (callee := gN256) (args := args)
        (fr := fr3) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, h3], by simp [fr3, h3_0], rfl⟩
        (by rw [hargsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, hca0, hcap3,
          fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, Frame.setVal, frame0, hv0lt, hvp3,
          hv30, hv40, hv50, hp30]; rfl)
        h256Some (by simp [fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, hv8]) rfl (hret256 _)
      exact ⟨fr0, s, w, fr3_1, hent, (Steps.step hs0_0 (.step hs0_T (.step hs1_0 (.step hs1_1 (.single hs1_T))))).trans hs3_0,
        atReturn_of hnf (by simp [fr3_1, fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, frame0, h3])
        (by simp [fr3_1, fr3, h3_sz]) ht3 rfl
        (by simp [fr3_1, fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, frame0])
        (by simp [fr3_1, fr3, fr1_2, fr1_1, fr1, fr0_1, fr0, frame0]) rfl⟩

/-! ### 5. Unified 32-byte `writeKey32Ok` / `writeKey32_sound` -/

def writeKey32Ok (P : Program) (U : HModule) (keyCls : Class) (gU : String) (gN : FuncId) : Bool :=
  match keyCls with
  | .word bits signed =>
    if bits == 256 && !signed then writeKeyU256Ok P U gU gN
    else if bits == 1 && !signed then writeKeyBoolOk P U gU gN
    else writeKeyIntOk P U gU gN bits signed
  | .snap (.agg (.cons (.word b0 s0) .nil)) =>
    if b0 == 256 && !s0 then writeKeyStruct1Ok P U gU gN else false
  | _ => false

theorem writeKey32_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {keyCls : Class} {gU : String} {gN : FuncId} {blk off : Nat}
    {nv : Value} {uv : Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : writeKey32Ok P S.module keyCls gU gN = true)
    (hvr : ValRel G s keyCls nv (some uv))
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = blk) (hfit : off + 32 ≤ e.len)
    (hrun : ExecFunc S I gU [.ptr blk off, uv] st o) :
    ∃ (val : Nat), val < 2 ^ 256 ∧
      let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
      let st' : Fe.Sonatina.H.State := st.write (.at blk off) (Fe.Sonatina.H.Val.int 256 val).cells
      let G' : W := { G with written := (blk, off, off + 32) :: G.written }
      G ≤ G' ∧
      o = .ret [] st' ∧
      (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), nv] #[] rest s w unitValue s w') ∧
      StRel G' s w' st' ∧
      (∀ j < 32, Written G' blk (off + j)) := by
  cases keyCls with
  | word bits signed =>
    by_cases h256 : bits = 256 ∧ signed = false
    · rcases h256 with ⟨rfl, rfl⟩
      unfold writeKey32Ok at hok
      cases nv <;> cases uv <;> try (simp [ValRel] at hvr; done)
      rename_i n ub x
      simp only [ValRel, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
        Fe.Sem.IntTy.pattern, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvr
      obtain ⟨rfl, rfl, _, hge, hlt⟩ := hvr
      have hmod : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hge (by omega)
      have hnat : (n % ((2 ^ 256 : Nat) : Int)).toNat = n.toNat := by omega
      have hltN : n.toNat < 2 ^ 256 := by omega
      have hnEq : (n.toNat : Int) = n := by omega
      rw [hnat] at hrun
      obtain ⟨hG, ho, hret, hrel', hwr⟩ := writeKeyU256_sound (regionLen := regionLen) (creations := creations)
        hok hrel he hb hfit hltN hrun
      refine ⟨n.toNat, hltN, hG, ho, ?_, hrel', hwr⟩
      intro rest; rw [← hnEq]; exact hret rest
    · by_cases h1 : bits = 1 ∧ signed = false
      · rcases h1 with ⟨rfl, rfl⟩
        unfold writeKey32Ok at hok
        cases nv <;> cases uv <;> try (simp [ValRel] at hvr; done)
        rename_i bv ub x
        simp only [ValRel] at hvr
        obtain ⟨_, rfl, rfl⟩ := hvr
        obtain ⟨hG, ho, hret, hrel', hwr⟩ := writeKeyBool_sound (regionLen := regionLen) (creations := creations)
          hok hrel he hb hfit hrun
        exact ⟨if bv then 1 else 0, by cases bv <;> decide, hG, ho, hret, hrel', hwr⟩
      · have hokI : writeKeyIntOk P S.module gU gN bits signed = true := by
          unfold writeKey32Ok at hok
          have h256f : (bits == 256 && !signed) = false := by
            cases signed <;> simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true]
            · exact beq_false_of_ne (fun hb => h256 ⟨hb, rfl⟩)
          have h1f : (bits == 1 && !signed) = false := by
            cases signed <;> simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true]
            · exact beq_false_of_ne (fun hb => h1 ⟨hb, rfl⟩)
          simpa [h256f, h1f] using hok
        cases nv <;> cases uv <;> try (simp [ValRel] at hvr; done)
        · rename_i n ub x
          simp only [ValRel] at hvr
          obtain ⟨rfl, rfl, _, hnFit⟩ := hvr
          obtain ⟨hG, ho, hret, hrel', hwr⟩ := writeKeyInt_sound (regionLen := regionLen) (creations := creations)
            hokI hrel he hb hfit hnFit hrun
          have hwLt : (Fe.Sem.IntTy.mk 256 signed).pattern n < 2 ^ 256 := by
            simp only [Fe.Sem.IntTy.pattern]
            have hpos : 0 ≤ n % ((2 ^ 256 : Nat) : Int) := Int.emod_nonneg _ (by positivity)
            have hlt : n % ((2 ^ 256 : Nat) : Int) < (2 ^ 256 : Nat) := Int.emod_lt_of_pos _ (by positivity)
            omega
          exact ⟨(Fe.Sem.IntTy.mk 256 signed).pattern n, hwLt, hG, ho, hret, hrel', hwr⟩
        · simp only [ValRel] at hvr
          obtain ⟨rfl, _, _⟩ := hvr
          unfold writeKeyIntOk at hokI; simp at hokI
  | snap c =>
    cases c with
    | agg fs =>
      cases fs with
      | cons f0 fr =>
        cases f0 with
        | word b0 s0 =>
          cases fr with
          | nil =>
            by_cases h256 : b0 = 256 ∧ s0 = false
            · rcases h256 with ⟨rfl, rfl⟩
              unfold writeKey32Ok at hok
              cases nv <;> try (simp [ValRel] at hvr)
              rename_i r; cases r <;> try (simp [ValRel] at hvr; done)
              rename_i cid cpath
              simp only [ValRel] at hvr
              obtain ⟨_, rootVal, vAgg, hc, hpath, hvAgg⟩ := hvr
              cases vAgg <;> cases uv <;> try (simp [ValRel] at hvAgg; done)
              rename_i xs hs
              simp only [ValRel] at hvAgg
              cases hxsL : xs.toList with
              | nil => rw [hxsL] at hvAgg; cases hs <;> simp [FieldsRel] at hvAgg
              | cons x0 xr =>
                rw [hxsL] at hvAgg
                cases xr with
                | cons _ _ => cases hs <;> simp [FieldsRel] at hvAgg
                | nil =>
                  cases hs with
                  | nil => simp [FieldsRel] at hvAgg
                  | cons h0 hr =>
                    cases hr with
                    | cons _ _ => simp [FieldsRel] at hvAgg
                    | nil =>
                      simp only [FieldsRel] at hvAgg
                      obtain ⟨hv0, _⟩ := hvAgg
                      cases x0 <;> cases h0 <;> try (simp [ValRel] at hv0; done)
                      rename_i n ub x
                      simp only [ValRel, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
                        Fe.Sem.IntTy.pattern, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hv0
                      obtain ⟨rfl, rfl, _, hge, hlt⟩ := hv0
                      have hmod : n % ((2 ^ 256 : Nat) : Int) = n := Int.emod_eq_of_lt hge (by omega)
                      have hnat : (n % ((2 ^ 256 : Nat) : Int)).toNat = n.toNat := by omega
                      have hltN : n.toNat < 2 ^ 256 := by omega
                      have hnEq : (n.toNat : Int) = n := by omega
                      rw [hnat] at hrun
                      have hxs0 : xs[0]? = some (.int n.toNat) := by
                        rw [← Array.getElem?_toList, hxsL, hnEq]; rfl
                      obtain ⟨hG, ho, hret, hrel', hwr⟩ := writeKeyStruct1_sound (regionLen := regionLen) (creations := creations)
                        hok hrel he hb hfit hltN hc hpath hxs0 hrun
                      exact ⟨n.toNat, hltN, hG, ho, hret, hrel', hwr⟩
            · unfold writeKey32Ok at hok
              have h256f : (b0 == 256 && !s0) = false := by
                cases s0 <;> simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true]
                · exact beq_false_of_ne (fun hb => h256 ⟨hb, rfl⟩)
              simp [h256f] at hok
          | cons _ _ => unfold writeKey32Ok at hok; cases hok
        | _ => unfold writeKey32Ok at hok; cases hok
      | nil => unfold writeKey32Ok at hok; cases hok
    | _ => unfold writeKey32Ok at hok; cases hok
  | _ => unfold writeKey32Ok at hok; cases hok

/-! ### 6. `MemSlice<u8>::ptr` (idx 0) and `MemSlice<u8>::len` (idx 1) -/

def sliceFieldLoadUOk (U : HModule) (gU : String) (fidx : Nat) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .objRef (.struct sName))], some b0 =>
      (U.structs.lookup sName == some [.int 256, .int 256]) &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(v3, .objRef (.int 256))], .objProj (.struct psName) (.var pa0) [.imm 256 pidx]⟩,
             ⟨[(v4, .int 256)], .objLoad (.int 256) (.var la3)⟩],
            .base (.ret [.var ra4]) =>
            psName == sName && pa0 == a0 && pidx == fidx && la3 == v3 && ra4 == v4
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def sliceFieldLoadNOk (P : Program) (gN : FuncId) (fidx : Nat) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 (some 0) && hasCapField P b 0 fidx &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.load ⟨.capabilityTarget 0, path, _⟩ _)⟩], .return (some opRet) =>
        (v1 < b.values.size) && opRet.value == v1 &&
        match path.toList with
        | [.field idx] => idx == fidx
        | _ => false
      | _, _ => false
    | none => false

def sliceFieldLoadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (fidx : Nat) : Bool :=
  sliceFieldLoadUOk U gU fidx && sliceFieldLoadNOk P gN fidx

theorem sliceFieldLoadU_sound {S : HSection} {I : ExecutionEnv}
    {gU : String} {fidx objBlk : Nat} {val : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (huOk : sliceFieldLoadUOk S.module gU fidx = true)
    (hfidx : fidx = 0 ∨ fidx = 1)
    (hobj : ObjBlock st objBlk 64)
    (hwr : (st.cellsAt objBlk (fidx * 32) 32).all MByte.written = true)
    (hld : st.load objBlk (fidx * 32) (.int 256) = some val)
    (_hfit : val.fits (.int 256) = true)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [val] st := by
  unfold sliceFieldLoadUOk at huOk
  cases hf : S.module.func? gU with
  | none => simp [hf] at huOk
  | some f =>
    rw [hf] at huOk; dsimp only at huOk
    generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
    split at huOk; swap; · cases huOk
    rename_i a0 sName b0
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at huOk
    obtain ⟨⟨⟨hstS, hph0⟩, hbd0⟩, ht0m⟩ := huOk
    split at ht0m; swap; · cases ht0m
    rename_i id1 ht0
    split at ht0m; swap; · cases ht0m
    rename_i b1 hb1
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
    obtain ⟨hph1, hm1⟩ := ht0m
    split at hm1; swap; · cases hm1
    rename_i v3 psName pa0 pidx v4 la3 ra4 hbd1 ht1
    simp only [Bool.and_eq_true, beq_iff_eq] at hm1
    obtain ⟨⟨⟨⟨hpsN, hpa0⟩, hpidx⟩, hla3⟩, hra4⟩ := hm1
    subst psName; subst pa0; subst pidx; subst la3; subst ra4
    obtain ⟨blk, hblk, _, hblksz, _, _⟩ := hobj
    cases hrun with
    | mk hf' hb0' hp hr =>
      rw [hf] at hf'; cases hf'
      rw [hb0] at hb0'; cases hb0'
      rw [hps] at hp
      have hpEq : bindVals S.module.structs {} [(a0, .objRef (.struct sName))] [.ptr objBlk 0] =
          some (({} : HEnv).insert a0 (.ptr objBlk 0)) := by
        simp [bindVals, Fe.Sonatina.H.Val.fitsIn]
      rw [hpEq] at hp; cases hp
      let env0 : HEnv := ({} : HEnv).insert a0 (.ptr objBlk 0)
      have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
        rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
          ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht; exact hr1
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
        · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; cases ht
        · rw [hbd0] at hbd; cases hbd
      have hgep : Fe.Sonatina.H.gepOffset S.ctx.structs st.word (.ptr (.struct sName)) [.int 256 0, .int 256 fidx] =
          some (fidx * 32) := by
        have hstC : S.ctx.structs.lookup sName = some [.int 256, .int 256] := hstS
        rcases hfidx with rfl | rfl <;>
          simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hstC,
            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
      have hproj : stepInst S.ctx I env0 st (.objProj (.struct sName) (.var a0) [.imm 256 fidx]) =
          .ok [.ptr objBlk (fidx * 32)] st := by
        have hmod : (0 + fidx * 32) % 2 ^ 256 = fidx * 32 := by rcases hfidx with rfl | rfl <;> decide
        have hfmod : fidx % 2 ^ 256 = fidx := by rcases hfidx with rfl | rfl <;> decide
        simp [stepInst, evalOp, env0, Fe.Sonatina.H.Val.isScalar, hgep]
        rcases hfidx with rfl | rfl <;> decide
      have hload : stepInst S.ctx I (env0.insert v3 (.ptr objBlk (fidx * 32))) st (.objLoad (.int 256) (.var v3)) =
          .ok [val] st := by
        have hrng : st.range (.ptr objBlk (fidx * 32)) 32 = some (.at objBlk (fidx * 32)) := by
          simp only [Fe.Sonatina.H.State.range, hblk, hblksz]
          have hle : fidx * 32 + 32 ≤ 64 := by rcases hfidx with rfl | rfl <;> omega
          have hlt256 : fidx * 32 + 32 < 2 ^ 256 := by rcases hfidx with rfl | rfl <;> decide
          simp [hle]
          rcases hfidx with rfl | rfl <;> decide
        have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := by
          unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.Ty.hType]; decide
        have hsz : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := by
          unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.sizeOf]
        have hldTy : st.loadTy S.ctx.structs objBlk Fe.Sonatina.H.sizeFuel (fidx * 32) (.int 256) = some (val, 32) := by
          unfold Fe.Sonatina.H.sizeFuel
          simp [Fe.Sonatina.H.State.loadTy, hld]
        simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, hht, hsz, hrng, hwr, hldTy]
      rcases hblocks_step_noPhis hb1 hph1 hr1 with
        ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd1] at hbd
        obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd hproj
        have henv1 := bindVals_one_insert hbv1; subst henv1
        obtain ⟨env2, hbv2, hrest2⟩ := hbody_inst_ok hrest1 hload
        have henv2 := bindVals_one_insert hbv2; subst henv2
        cases hrest2; rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · rw [hbd1] at hbd
        obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd hproj
        have henv1 := bindVals_one_insert hbv1; subst henv1
        obtain ⟨env2, hbv2, hrest2⟩ := hbody_inst_ok hrest1 hload
        have henv2 := bindVals_one_insert hbv2; subst henv2
        cases hrest2; rw [ht1] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
      · rw [hbd1] at hbd
        obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd hproj
        have henv1 := bindVals_one_insert hbv1; subst henv1
        obtain ⟨env2, hbv2, hrest2⟩ := hbody_inst_ok hrest1 hload
        have henv2 := bindVals_one_insert hbv2; subst henv2
        cases hrest2; rw [ht1] at ht; simp [stepTerm, evalOp] at ht
      · rw [hbd1] at hbd
        obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd hproj
        have henv1 := bindVals_one_insert hbv1; subst henv1
        obtain ⟨env2, hbv2, hrest2⟩ := hbody_inst_ok hrest1 hload
        have henv2 := bindVals_one_insert hbv2; subst henv2; cases hrest2

theorem sliceFieldLoadN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {fidx c : Nat} {xs : Array Value} {fv : Value}
    {s : InterpState} {w : World}
    (hnOk : sliceFieldLoadNOk P gN fidx = true)
    (hc : s.cells[c]? = some (some (.agg xs))) (hget : xs[fidx]? = some fv) :
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w fv s w := by
  intro rest
  unfold sliceFieldLoadNOk at hnOk
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨⟨hin, hcf⟩, hblk⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid1 v1 pth ty1 m1 opRet hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      obtain ⟨⟨hv1, hopRet⟩, hpth⟩ := hst
      split at hpth; swap; · cases hpth
      rename_i idx hpthL
      simp only [beq_iff_eq] at hpth; rw [hpth] at hpthL
      have hpthEq : pth = #[.field fidx] := by have := congrArg Array.mk hpthL; simpa using this
      have hent := enterSimple0_1_ref (host := specHost regionLen creations) (I := I) (s := s) (w := w)
        (ref := .cell c []) hbN hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      obtain ⟨capTy, cinfo, ck, sty, sinfo, fts, fty, hcarTy, hcinfo, hck, hsinfo, hfts, hfi⟩ := hasCapField_spec hcf
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c []))
      let fr1 := (fr0.setVal v1 fv).succ
      have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.load ⟨.capabilityTarget 0, #[.field fidx], ty1⟩ m1)⟩ := by
        rw [← hpthEq]; simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 1 := by have := congrArg List.length hs0; simpa using this
      have hs0_0 := steps_load_capField_path (host := specHost regionLen creations) (I := I)
        (blk := blk0) (sid := sid1) (v := v1) (carrier := 0) (fidx := fidx)
        (ty := ty1) (m := m1) (c := c) (path := []) (rootVal := .agg xs) (xs := xs) (fv := fv)
        (fr := fr0) (rest := rest) (w := w)
        ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
        (by simp [fr0, Frame.setVal, frame0, hv0lt])
        (by simp [fr0, frame0, hcarTy]) hcinfo hck hsinfo hfts hfi hc rfl hget
        (by simp [fr0, frame0, hv1])
      exact ⟨fr0, s, w, fr1, hent, hs0_0, atReturn_of hnf
        (by simp [fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr1, fr0, frame0, h0_sz]) ht0 rfl
        (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
        (by simp only [RetVal]; rw [hopRet]; simp [fr1, fr0, Frame.setVal, frame0, hv1])⟩

/-! ### 7. `std::evm::crypto::keccak256` -/

def keccak256UOk (P : Program) (U : HModule) (gU : String) (gPtrN gLenN : FuncId) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(a0, .objRef (.struct sName))], some b0 =>
      (U.structs.lookup sName == some [.int 256, .int 256]) &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(v2, .int 256)], .base (.call gPtrU [.var p0])⟩,
             ⟨[(v3, .int 256)], .base (.call gLenU [.var l0])⟩,
             ⟨[(v4, .int 256)], .base (.evm .keccak256 [.var kp, .var kl])⟩],
            .base (.ret [.var r4]) =>
            p0 == a0 && l0 == a0 && kp == v2 && kl == v3 && r4 == v4 &&
            (v2 != a0) && (v3 != v2) &&
            sliceFieldLoadOk P U gPtrU gPtrN 0 &&
            sliceFieldLoadOk P U gLenU gLenN 1
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

def keccak256Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 (some 0) &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ gPtrN args1 eff1)⟩,
         ⟨_, .define v2 (.call _ gLenN args2 eff2)⟩,
         ⟨_, .define v3 (.scalarCast op2 toTy)⟩,
         ⟨_, .define v4 (.call _ gKec args4 eff4)⟩], .return (some opRet) =>
        (v1 < b.values.size) && (v2 < b.values.size) && (v3 < b.values.size) && (v4 < b.values.size) &&
        (v1 != 0) && (v2 != v1) && (v3 != v1) &&
        eff1.isEmpty && eff2.isEmpty && eff4.isEmpty &&
        op2.value == v2 && opRet.value == v4 &&
        isIntTy P toTy 256 false &&
        (match b.values[v2]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
        match args1.toList, args2.toList, args4.toList with
        | [a1], [a2], [ak0, ak1] =>
          a1.value == 0 && a2.value == 0 && ak0.value == v1 && ak1.value == v3 &&
          keccak256UOk P U gU gPtrN gLenN &&
          match P.funcs[gKec]? with
          | some fn =>
            match fn.kind with
            | .intrinsic (.builtin .Keccak256) ps res _ =>
              match ps.toList with
              | [pt0, pt1] =>
                P.types[pt0]?.isSome && P.types[pt1]?.isSome &&
                isPtrTy P (unwrapViewTy P pt0) && isIntTy P (unwrapViewTy P pt1) 256 false &&
                isIntTy P res 256 false
              | _ => false
            | _ => false
          | none => false
        | _, _, _ => false
      | _, _ => false
    | none => false

theorem keccak256_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {objBlk hBlk off len c : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {e : HeapEntry}
    (hok : keccak256Ok P S.module gU gN = true)
    (hrel : StRel G s w st)
    (he : e ∈ G.heap) (hb : e.block = hBlk) (hfit : off + len ≤ e.len)
    (hwr : ∀ j < len, Written G hBlk (off + j))
    (hlen : len < 2 ^ 256)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr hBlk off))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hc : s.cells[c]? = some (some (.agg #[.ptr (e.addr + off), .int len])))
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    let h := fromByteArrayBigEndian (KEC (w.memory.readWithPadding (e.addr + off) len)) % 2 ^ 256
    h < 2 ^ 256 ∧
    o = .ret [.int 256 h] st ∧
    (∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w (.int h) s w) := by
  let bs := w.memory.readWithPadding (e.addr + off) len
  let h := fromByteArrayBigEndian (KEC bs) % 2 ^ 256
  have hhLt : h < 2 ^ 256 := Nat.mod_lt _ (by decide)
  obtain ⟨rH, hrngH, hreadH⟩ := StRel.readHeapBytes hrel he hb hfit hwr
  unfold keccak256Ok at hok
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hok
  | some b =>
    rw [hbN] at hok; dsimp only at hok; simp only [Bool.and_eq_true] at hok
    obtain ⟨hin, hblk⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid1 v1 sp1 gPtrN args1 eff1 sid2 v2 sp2 gLenN args2 eff2
        sid3 v3 op2 toTy sid4 v4 sp4 gKec args4 eff4 opRet hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv10⟩, hv21⟩, hv31⟩,
        heff1⟩, heff2⟩, heff4⟩, hop2⟩, hopRet⟩, htoTy⟩, hty2⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a1 a2 ak0 ak1 ha1 ha2 ha4
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨ha1v, ha2v⟩, hak0v⟩, hak1v⟩, huOk⟩, hkec⟩ := hrest
      split at hkec; swap; · cases hkec
      rename_i fnK hfnK
      split at hkec; swap; · cases hkec
      rename_i psK resK tyArgsK hfkK
      split at hkec; swap; · cases hkec
      rename_i pt0 pt1 hpsK
      simp only [Bool.and_eq_true] at hkec
      obtain ⟨⟨⟨⟨hs0p, hs1p⟩, hpt0⟩, hpt1⟩, hresK⟩ := hkec
      have ha1Eq : args1 = #[a1] := by have := congrArg Array.mk ha1; simpa using this
      have ha2Eq : args2 = #[a2] := by have := congrArg Array.mk ha2; simpa using this
      have ha4Eq : args4 = #[ak0, ak1] := by have := congrArg Array.mk ha4; simpa using this
      have hpsEq : psK = #[pt0, pt1] := by have := congrArg Array.mk hpsK; simpa using this
      -- U side
      unfold keccak256UOk at huOk
      cases hf : S.module.func? gU with
      | none => simp [hf] at huOk
      | some f =>
        rw [hf] at huOk; dsimp only at huOk
        generalize hps : f.params = fps at huOk; generalize hb0 : f.blocks.head? = bh at huOk
        split at huOk; swap; · cases huOk
        rename_i ua0 sName b0
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at huOk
        obtain ⟨⟨⟨hstS, hph0⟩, hbd0⟩, ht0m⟩ := huOk
        split at ht0m; swap; · cases ht0m
        rename_i id1 hut0
        split at ht0m; swap; · cases ht0m
        rename_i b1 hb1
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ht0m
        obtain ⟨hph1, hm1⟩ := ht0m
        split at hm1; swap; · cases hm1
        rename_i uv2 gPtrU up0 uv3 gLenU ul0 uv4 ukp ukl ur4 hbd1 hut1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm1
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hup0, hul0⟩, hukp⟩, hukl⟩, hur4⟩, huv20⟩, huv32⟩, hptrOk⟩, hlenOk⟩ := hm1
        subst up0; subst ul0; subst ukp; subst ukl; subst ur4
        unfold sliceFieldLoadOk at hptrOk hlenOk
        simp only [Bool.and_eq_true] at hptrOk hlenOk
        obtain ⟨hptrUOk, hptrNOk⟩ := hptrOk
        obtain ⟨hlenUOk, hlenNOk⟩ := hlenOk
        have hoEq : o = .ret [.int 256 h] st := by
          cases hrun with
          | mk hf' hb0' hp hr =>
            rw [hf] at hf'; cases hf'
            rw [hb0] at hb0'; cases hb0'
            rw [hps] at hp
            have hpEq : bindVals S.module.structs {} [(ua0, .objRef (.struct sName))] [.ptr objBlk 0] =
                some (({} : HEnv).insert ua0 (.ptr objBlk 0)) := by
              simp [bindVals, Fe.Sonatina.H.Val.fitsIn]
            rw [hpEq] at hp; cases hp
            let env0 : HEnv := ({} : HEnv).insert ua0 (.ptr objBlk 0)
            have hr1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
              rcases hblocks_step_noPhis (hblock_head_eq hb0) hph0 hr with
                ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht; exact hr1
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd; rw [hut0] at ht; cases ht
              · rw [hbd0] at hbd; cases hbd
            have hbd1_go : ∀ {oB}, ExecBody S I env0 b1.body st oB →
                oB = .cont (((env0.insert uv2 (.ptr hBlk off)).insert uv3 (.int 256 len)).insert uv4 (.int 256 h)) st := by
              intro oB hbd
              rw [hbd1] at hbd
              have hev1 : [Fe.Sonatina.Operand.var ua0].mapM (evalOp env0) = some [.ptr objBlk 0] := by simp [evalOp, env0]
              rcases hbody_call_step hbd hev1 with ⟨vs1, st1, _, hcall1, hbv1, hrest1⟩ | ⟨_, hcall1, _⟩
              · have hfitPtr : (Fe.Sonatina.H.Val.ptr hBlk off).fits (.int 256) = true := by simp [Fe.Sonatina.H.Val.fits]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
                have ho1 := sliceFieldLoadU_sound hptrUOk (Or.inl rfl) hobj hwr0 hld0 hfitPtr hcall1
                cases ho1
                have henv1 := bindVals_one_insert hbv1; subst henv1
                have hev2 : [Fe.Sonatina.Operand.var ua0].mapM (evalOp (env0.insert uv2 (.ptr hBlk off))) = some [.ptr objBlk 0] := by
                  have h0' : (env0.insert uv2 (.ptr hBlk off))[ua0]? = some (.ptr objBlk 0) := by
                    rw [insert_ne huv20]; simp [env0]
                  simp [evalOp, h0']
                rcases hbody_call_step hrest1 hev2 with ⟨vs2, st2, _, hcall2, hbv2, hrest2⟩ | ⟨_, hcall2, _⟩
                · have ho2 := sliceFieldLoadU_sound hlenUOk (Or.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; exact hlen) hcall2
                  cases ho2
                  have henv2 := bindVals_one_insert hbv2; subst henv2
                  let env2 := (env0.insert uv2 (.ptr hBlk off)).insert uv3 (.int 256 len)
                  have hkInst : stepInst S.ctx I env2 st (.base (.evm .keccak256 [.var uv2, .var uv3])) =
                      .ok [.int 256 h] st := by
                    have hp2 : env2[uv2]? = some (.ptr hBlk off) := by rw [insert_ne huv32]; simp
                    have hl2 : env2[uv3]? = some (.int 256 len) := by simp [env2]
                    have hmodL : len % 2 ^ 256 = len := Nat.mod_eq_of_lt hlen
                    simp [stepInst, evalOp, hp2, hl2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH,
                      Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
                      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrngH, hreadH, h, bs]
                  obtain ⟨env3, hbv3, hrest3⟩ := hbody_inst_ok hrest2 hkInst
                  have henv3 := bindVals_one_insert hbv3; subst henv3
                  exact hbody_nil_eq hrest3
                · have ho2 := sliceFieldLoadU_sound hlenUOk (Or.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; exact hlen) hcall2
                  cases ho2
              · have hfitPtr : (Fe.Sonatina.H.Val.ptr hBlk off).fits (.int 256) = true := by simp [Fe.Sonatina.H.Val.fits]; have h1 := hrel.heap.inMem e he; have h2 := hrel.heap.memLt; simp [UInt256.size] at h2; omega
                have ho1 := sliceFieldLoadU_sound hptrUOk (Or.inl rfl) hobj hwr0 hld0 hfitPtr hcall1
                cases ho1
            rcases hblocks_step_noPhis hb1 hph1 hr1 with
              ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, ho⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
            · have heq := hbd1_go hbd; cases heq; rw [hut1] at ht; simp [stepTerm, evalOp] at ht
            · have heq := hbd1_go hbd; cases heq; rw [hut1] at ht; simp [stepTerm, evalOp] at ht; subst ht; exact ho
            · have heq := hbd1_go hbd; cases heq; rw [hut1] at ht; simp [stepTerm, evalOp] at ht
            · have := hbd1_go hbd; cases this
        refine ⟨hhLt, hoEq, ?_⟩
        -- N side
        intro rest
        have hent := enterSimple0_1_ref (host := specHost regionLen creations) (I := I) (s := s) (w := w)
          (ref := .cell c []) hbN hin
        have hnf : NoFlags b := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
          exact simpleNoFlags_noFlags hin.1.1.1.2
        have hv0lt : 0 < b.values.size := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
        have hfr0_blk : b.entry = 0 := by
          unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
        have hptrSome : (nBodyOf P gPtrN).isSome = true := by
          unfold sliceFieldLoadNOk at hptrNOk; cases h' : nBodyOf P gPtrN <;> simp [h'] at hptrNOk ⊢
        have hlenSome : (nBodyOf P gLenN).isSome = true := by
          unfold sliceFieldLoadNOk at hlenNOk; cases h' : nBodyOf P gLenN <;> simp [h'] at hlenNOk ⊢
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c []))
        let fr1 := (fr0.setVal v1 (.ptr (e.addr + off))).succ
        let fr2 := (fr1.setVal v2 (.int len)).succ
        let fr3 := (fr2.setVal v3 (.int len)).succ
        let fr4 := (fr3.setVal v4 (.int h)).succ
        have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gPtrN args1 #[])⟩ := by
          rw [← heff1]; simp [← Array.getElem?_toList, hs0]
        have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.call sp2 gLenN args2 #[])⟩ := by
          rw [← heff2]; simp [← Array.getElem?_toList, hs0]
        have h0_2 : blk0.statements[2]? = some ⟨sid3, .define v3 (.scalarCast op2 toTy)⟩ := by
          simp [← Array.getElem?_toList, hs0]
        have h0_3 : blk0.statements[3]? = some ⟨sid4, .define v4 (.call sp4 gKec args4 #[])⟩ := by
          rw [← heff4]; simp [← Array.getElem?_toList, hs0]
        have h0_sz : blk0.statements.size = 4 := by have := congrArg List.length hs0; simpa using this
        have hs0_0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
          (blk := blk0) (sid := sid1) (vRes := v1) (site := sp1) (callee := gPtrN) (args := args1)
          (fr := fr0) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
          (by rw [ha1Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha1v, fr0, Frame.setVal, frame0, hv0lt])
          hptrSome (by simp [fr0, frame0, hv1]) rfl
          (sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I) hptrNOk hc rfl _)
        have hs0_1 := steps_call_body_define (host := specHost regionLen creations) (I := I)
          (blk := blk0) (sid := sid2) (vRes := v2) (site := sp2) (callee := gLenN) (args := args2)
          (fr := fr1) (rest := rest) (s := s) (w := w)
          ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
          (by rw [ha2Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha2v, fr1, fr0, Frame.setVal, frame0, hv0lt, hv10])
          hlenSome (by simp [fr1, fr0, frame0, hv2]) rfl
          (sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I) hlenNOk hc rfl _)
        cases hv2i : b.values[v2]? with
        | none => simp [hv2i] at hty2
        | some vi2 =>
          rw [hv2i] at hty2
          have hs0_2 := step_define_scalarCast_int (host := specHost regionLen creations) (I := I) (blk := blk0) (sid := sid3) (v := v3) (op := op2) (dstTy := toTy)
            (srcTy := vi2.ty) (bits1 := 256) (sg1 := false) (bits2 := 256) (sg2 := false) (a := len)
            (fr := fr2) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0], by simp [fr2, fr1, fr0, frame0, h0_2], rfl⟩
            (by rw [hop2]; simp [fr2, fr1, fr0, Frame.setVal, frame0, hv2])
            (by rw [hop2]; simp [fr2, fr1, fr0, frame0, hv2i]) hty2 htoTy
            (by simp [fr2, fr1, fr0, frame0, hv3])
          have hwrapL : (Fe.Sem.IntTy.mk 256 false).wrap len = len := by
            simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt hlen]
          rw [hwrapL] at hs0_2
          have hsc := scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
            (p0 := pt0) (p1 := pt1) (v0 := .ptr (e.addr + off)) (v1 := .int len)
            (by rintro ⟨_, h'⟩; cases h') (by rintro ⟨_, h'⟩; cases h') hs0p hs1p
          have hintK : ((intrinsic P (specHost regionLen creations) (.builtin .Keccak256) psK resK tyArgsK
              #[.ptr (e.addr + off), .int len]).run s).run.exec I w =
              some (.ok (.ok (.int h, s), w)) := by
            rw [hpsEq]
            have htw0 := toWord_ptr hpt0 (addr := e.addr + off)
            have htw1 := toWord_int hpt1 (n := len) (by omega)
            have hresInt : intTy? P resK = some ⟨256, false⟩ := by
              unfold isIntTy at hresK; unfold intTy?
              cases h' : P.types[resK]? <;> simp [h'] at hresK ⊢
              rename_i ti; rcases ti with ⟨_, k, _, _, _, _, _, _, _⟩
              cases hk : k <;> simp [hk] at hresK ⊢
              rcases hresK with ⟨rfl, rfl⟩; simp
            have how : (ofWord P (P.types.size + 1) resK (fromByteArrayBigEndian (KEC bs)) : InterpM Fe.EVM.Env World Value) =
                pure (.int h) := by
              rw [ofWord_int (P.types.size + 1) (fromByteArrayBigEndian (KEC bs)) hresInt]
              simp [Fe.Sem.IntTy.ofPattern, h]
            unfold intrinsic
            simp only [show (#[pt0, pt1].size != #[Value.ptr (e.addr + off), Value.int len].size) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, Option.orElse_eq_orElse, Option.orElse_some, expectSome_some,
              show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[0]? = some (unwrapViewTy P pt0) from rfl,
              show (#[unwrapViewTy P pt0, unwrapViewTy P pt1])[1]? = some (unwrapViewTy P pt1) from rfl,
              show (#[Value.ptr (e.addr + off), Value.int len])[0]? = some (Value.ptr (e.addr + off)) from rfl,
              show (#[Value.ptr (e.addr + off), Value.int len])[1]? = some (Value.int len) from rfl,
              htw0, htw1, liftHost, StateT.run_bind, ExceptT.run_bind, 
              Fe.M.exec_bind]
            dsimp only [Fe.EVM.specHost]
            simp only [StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_bind, Fe.M.exec_get,
              Fe.M.exec_pure, Fe.M.exec_map, bs, how]
            rfl
          have hs0_3 := step_call_builtin_define (blk := blk0) (sid := sid4) (v := v4) (sp := sp4) (g := gKec) (args := args4)
            (fr := fr3) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hfr0_blk, h0], by simp [fr3, fr2, fr1, fr0, frame0, h0_3], rfl⟩
            (by rw [ha4Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, hak0v, hak1v,
              fr3, fr2, fr1, fr0, Frame.setVal, frame0, hv1, hv3, hv21, hv31])
            hfnK hfkK (by decide) (by rw [hpsEq]; exact hsc) hintK
            (by simp [fr3, fr2, fr1, fr0, frame0, hv4])
          exact ⟨fr0, s, w, fr4, hent, hs0_0.trans (hs0_1.trans (.step hs0_2 (.single hs0_3))),
            atReturn_of hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hfr0_blk, h0])
            (by simp [fr4, fr3, fr2, fr1, fr0, frame0, h0_sz]) ht0 rfl
            (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
            (by simp only [RetVal]; rw [hopRet]; simp [fr4, fr3, fr2, fr1, fr0, Frame.setVal, frame0, hv4, h, bs, Int.natCast_emod])⟩

/-! ### 8. N-only `MemSlice<u8>::from_raw_parts#ref` (projection yield + slide end) -/

def fromRawPartsNOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs1Root2 P b (fun _ => true) &&
    match b.blocks[0]?, b.blocks[1]? with
    | some blk0, some blk1 =>
      blk0.params.isEmpty && blk1.params.isEmpty &&
      match blk0.statements.toList, blk0.terminator, blk1.statements.toList, blk1.terminator with
      | [⟨_, .define v2 (.aggregateMake _ fields)⟩,
         ⟨_, .define v3 (.forward op2)⟩,
         ⟨_, .store ⟨.root 0, pthS, _⟩ op3⟩,
         ⟨_, .define v4 (.borrow ⟨.root 0, pthB, _⟩ .ref _)⟩],
        .yield op4 ⟨1, aY⟩,
        [⟨_, .end acc4⟩], .return none =>
        (v2 < b.values.size) && (v3 < b.values.size) && (v4 < b.values.size) &&
        pthS.isEmpty && pthB.isEmpty && aY.isEmpty &&
        op2.value == v2 && op3.value == v3 && op4.value == v4 && acc4 == v4 &&
        match fields.toList with
        | [f0, f1] => f0.value == 0 && f1.value == 1
        | _ => false
      | _, _, _, _ => false
    | _, _ => false

private theorem frame_setVal_work_succ (fr : Frame) (w : List Item) (v : ValueId) (val : Value) :
    ({ fr with work := w }.setVal v val).succ = (fr.setVal v val).succ := rfl

/-- `fromRawPartsN_sound`, the suspended frame holding no lane copy as well. -/
theorem fromRawPartsN_soundQ {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {addr len : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hnOk : fromRawPartsNOk P gN = true)
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame), frameCopies suspended = #[] ∧
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ptr addr, .int len] #[] s w fr0
          { s with cells := s.cells.push none, tys := s.tys.push rt.ty } w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩
          { s with cells := s.cells.push none, tys := s.tys.push rt.ty } w
          ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  unfold fromRawPartsNOk at hnOk
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; dsimp only at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblks⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
    rw [h0] at hblks
    cases h1 : b.blocks[1]? with
    | none => rw [h1] at hblks; cases hblks
    | some blk1 =>
    rw [h1] at hblks; dsimp only at hblks
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
    obtain ⟨⟨_, hp1⟩, hst⟩ := hblks
    split at hst; swap; · cases hst
    rename_i sid2 v2 tyAgg fields sid3 v3 op2 sidS pthS tyS op3 sid4 v4 pthB tyB provB
      op4 aY sidE acc4 hs0 ht0 hs1 ht1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hst
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv2, hv3⟩, hv4⟩, hpthS⟩, hpthB⟩, haY⟩, hop2⟩, hop3⟩, hop4⟩, hacc4⟩, hflds⟩ := hst
    split at hflds; swap; · cases hflds
    rename_i f0 f1 hfldsL
    simp only [Bool.and_eq_true, beq_iff_eq] at hflds
    obtain ⟨hf0, hf1⟩ := hflds
    have hfldsEq : fields = #[f0, f1] := by have := congrArg Array.mk hfldsL; simpa using this
    obtain ⟨rt, hrt, _, hent⟩ := enterSimple1Root_2 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ptr addr) (v1 := .int len) hbN hin
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    have hnf : NoFlags b := by
      unfold simpleInputs1Root2 at hin; simp only [Bool.and_eq_true] at hin
      exact simpleNoFlags_noFlags hin.1.1.2
    have hv1lt : 1 < b.values.size := by
      unfold simpleInputs1Root2 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
    have hv0lt : 0 < b.values.size := by omega
    have hfr0_blk : b.entry = 0 := by
      unfold simpleInputs1Root2 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1
    have hrtKind : ∃ name, rt.kind = .localSlot name := by
      unfold simpleInputs1Root2 at hin; simp only [Bool.and_eq_true] at hin
      have hri := hin.2; rw [hrt] at hri
      cases hiL : b.inputs.toList with
      | nil => simp [hiL] at hri
      | cons i0 ir =>
        cases ir with
        | nil => simp [hiL] at hri
        | cons i1 ir2 =>
          cases ir2 with
          | cons _ _ => simp [hiL] at hri
          | nil =>
            rw [hiL] at hri; dsimp only at hri; simp only [Bool.and_eq_true] at hri
            cases hrtk : rt.kind <;> simp [hrtk] at hri
            exact ⟨_, rfl⟩
    have hbrEq : b.roots = #[rt] := by have := congrArg Array.mk hrt; simpa using this
    have hrt0 : b.roots[0]? = some rt := by rw [← Array.getElem?_toList, hrt]; rfl
    have hrootKeep : ∀ (fr : Frame) (u : ValueId) (val : Value),
        fr.body = b → fr.roots[0]? = some (some (.cell s.cells.size [])) →
        (fr.setVal u val).roots[0]? = some (some (.cell s.cells.size [])) := by
      intro fr u val hbd hr0
      obtain ⟨name, hname⟩ := hrtKind
      have hz : (fr.roots.zip fr.body.roots)[0]? = some (some (.cell s.cells.size []), rt) :=
        Array.getElem?_zip_eq_some.mpr ⟨hr0, hbd ▸ hrt0⟩
      simp [Frame.setVal, Array.getElem?_map, hz, hname]
    let frInit := frame0 gN b #[] s.cells.size
    let fr0 := (frInit.setVal 0 (.ptr addr)).setVal 1 (.int len)
    have hfrInit_r : frInit.roots[0]? = some (some (.cell s.cells.size [])) := by
      obtain ⟨name, hname⟩ := hrtKind; simp [frInit, frame0, rootsFrom, rootRefAt, hbrEq, hname]
    have hfr0_r : fr0.roots[0]? = some (some (.cell s.cells.size [])) :=
      hrootKeep _ _ _ rfl (hrootKeep _ _ _ rfl hfrInit_r)
    let aggVal : Value := .agg #[.ptr addr, .int len]
    let s0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt.ty }
    let s1 : InterpState := { s with cells := s.cells.push (some aggVal), tys := s.tys.push rt.ty }
    have hs1Eq : { s0 with cells := s0.cells.set! s.cells.size (some aggVal) } = s1 := by
      simp only [s0, s1, Array.set!_eq_setIfInBounds]; congr 1
      apply Array.ext
      · simp
      · intro i hi1 hi2
        simp only [Array.size_push] at hi1 hi2
        by_cases hi : i = s.cells.size
        · subst hi; rw [Array.getElem_setIfInBounds (by simp [Array.size_push])]; simp [Array.getElem_push]
        · have hlt : i < s.cells.size := by omega
          rw [Array.getElem_setIfInBounds (by simp [Array.size_push]; omega)]
          simp [Array.getElem_push, hlt]; omega
    let fr0_1 := (fr0.setVal v2 aggVal).succ
    let fr0_2 := (fr0_1.setVal v3 aggVal).succ
    let fr0_3 := fr0_2.succ
    let fr0_4 := (fr0_3.setVal v4 (.ref (.cell s.cells.size []))).succ
    let suspended : Frame := fr0_4.goto 1
    refine ⟨rt, suspended, by simp [frameCopies, workCopies, sessionsCopies, suspended, fr0_4, fr0_3, fr0_2, fr0_1, fr0,
      frInit, frame0, Frame.setVal, Frame.goto, Frame.succ], ⟨fr0, hent, ?_⟩, ?_⟩
    · -- bb0 -> yield
      have h0_0 : blk0.statements[0]? = some ⟨sid2, .define v2 (.aggregateMake tyAgg fields)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_1 : blk0.statements[1]? = some ⟨sid3, .define v3 (.forward op2)⟩ := by simp [← Array.getElem?_toList, hs0]
      have h0_2 : blk0.statements[2]? = some ⟨sidS, .store ⟨.root 0, #[], tyS⟩ op3⟩ := by
        rw [← hpthS]; simp [← Array.getElem?_toList, hs0]
      have h0_3 : blk0.statements[3]? = some ⟨sid4, .define v4 (.borrow ⟨.root 0, #[], tyB⟩ .ref provB)⟩ := by
        rw [← hpthB]; simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 4 := by have := congrArg List.length hs0; simpa using this
      have hs0_0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s0 w ⟨fr0_1 :: caller :: rest⟩ s0 w :=
        step_define_aggMake (blk := blk0) (sid := sid2) (ty := tyAgg) (ops := fields)
          ⟨hnf, by simp [fr0, frInit, frame0, hfr0_blk, h0], by simp [fr0, frInit, frame0, h0_0], rfl⟩
          (by rw [hfldsEq]; simp [Array.mapM_eq_mapM_toList, Frame.value, hf0, hf1, fr0, frInit, Frame.setVal, frame0, hv0lt, hv1lt])
          (by simp [fr0, frInit, frame0, hv2])
      have hs0_1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: caller :: rest⟩ s0 w ⟨fr0_2 :: caller :: rest⟩ s0 w :=
        step_define_forward (blk := blk0) (sid := sid3) (op := op2)
          ⟨hnf, by simp [fr0_1, fr0, frInit, frame0, hfr0_blk, h0], by simp [fr0_1, fr0, frInit, frame0, h0_1], rfl⟩
          (by rw [hop2]; simp [fr0_1, fr0, frInit, Frame.setVal, frame0, hv2])
          (by simp [fr0_1, fr0, frInit, frame0, hv3])
      have hfr0_2_r : fr0_2.roots[0]? = some (some (.cell s.cells.size [])) := by
        simp only [fr0_2, fr0_1, succ_roots]
        exact hrootKeep _ _ _ (by simp [fr0, frInit, frame0])
          (by simp only [succ_roots]; exact hrootKeep _ _ _ (by simp [fr0, frInit, frame0]) hfr0_r)
      have hs0_2 : Steps P (specHost regionLen creations) I ⟨fr0_2 :: caller :: rest⟩ s0 w ⟨fr0_3 :: caller :: rest⟩ s1 w := by
        rw [← hs1Eq]
        exact steps_store_root0 (blk := blk0) (sid := sidS) (ty := tyS) (op := op3) (rinfo := rt)
          (c := s.cells.size) (old := none)
          ⟨hnf, by simp [fr0_2, fr0_1, fr0, frInit, frame0, hfr0_blk, h0], by simp [fr0_2, fr0_1, fr0, frInit, frame0, h0_2], rfl⟩
          (by simp [fr0_2, fr0_1, fr0, frInit, frame0, hrt0])
          hfr0_2_r
          (by rw [hop3]; simp [fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv3])
          (by simp [s0])
      -- borrow .root 0 .ref (non-mut -> wholeRef (.cell c []) = .cell c [])
      have hs0_3 : Steps P (specHost regionLen creations) I ⟨fr0_3 :: caller :: rest⟩ s1 w ⟨fr0_4 :: caller :: rest⟩ s1 w := by
        have hfr0_3_r : fr0_3.roots[0]? = some (some (.cell s.cells.size [])) := hfr0_2_r
        have hat3 : AtStmt fr0_3 blk0 ⟨sid4, .define v4 (.borrow ⟨.root 0, #[], tyB⟩ .ref provB)⟩ :=
          ⟨hnf, by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hfr0_blk, h0], by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h0_3], rfl⟩
        have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr0_3 :: caller :: rest⟩ s1 w
            ⟨{ fr0_3 with work := [.walk (.cell s.cells.size []) rt.ty [] (.borrow v4 tyB false)] } :: caller :: rest⟩ s1 w := by
          unfold StepTo; rw [step_atStmt P _ hat3]
          simp only [execStatement, statementWork, placeBase,
            show fr0_3.body.roots[0]? = some rt from by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hrt0],
            hfr0_3_r, expectSome_some, pure_bind]
          rfl
        have hstep2 : StepTo P (specHost regionLen creations) I
            ⟨{ fr0_3 with work := [.walk (.cell s.cells.size []) rt.ty [] (.borrow v4 tyB false)] } :: caller :: rest⟩ s1 w
            ⟨{ fr0_3 with work := [.define v4 (.ref (.cell s.cells.size []))] } :: caller :: rest⟩ s1 w := by
          unfold StepTo
          simp only [Sem.step, hat3.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, wholeRef,
            StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
          rfl
        have hfr0_3_sz : fr0_3.env.size = b.values.size := by
          simp only [fr0_3, fr0_2, fr0_1, fr0, frInit, succ_env, Frame.setVal_env_size, frame0, Array.size_replicate]
        have hstep3 : StepTo P (specHost regionLen creations) I
            ⟨{ fr0_3 with work := [.define v4 (.ref (.cell s.cells.size []))] } :: caller :: rest⟩ s1 w
            ⟨fr0_4 :: caller :: rest⟩ s1 w := by
          have h := stepTo_define (P := P) (host := specHost regionLen creations) (I := I)
            (fr := { fr0_3 with work := [.define v4 (.ref (.cell s.cells.size []))] })
            (rest := caller :: rest) (s := s1) (w := w)
            hat3.flags hat3.block hat3.stmt rfl (by simp only [hfr0_3_sz]; exact hv4)
          rw [frame_setVal_work_succ] at h; exact h
        exact .step hstep1 (.step hstep2 (.single hstep3))
      -- yield
      have hs0_T : StepTo P (specHost regionLen creations) I ⟨fr0_4 :: caller :: rest⟩ s1 w
          ⟨(({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ) :: rest⟩ s1 w := by
        obtain ⟨blkC, stC, hblkC', hstC⟩ := hblkC
        unfold StepTo
        have hfr0_4_b : fr0_4.body = b := rfl
        have hfr0_4_blk : fr0_4.block = 0 := hfr0_blk
        have hfr0_4_st : fr0_4.stmt = 4 := rfl
        have hfl1 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := fr0_4) hnf (.beforeTerminator fr0_4.block)
        have hfl2 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := { fr0_4 with block := 1, stmt := 0, work := [] }) hnf (.blockStart 1)
        have hblk4 : fr0_4.body.blocks[fr0_4.block]? = some blk0 := by rw [hfr0_4_b, hfr0_4_blk]; exact h0
        have hst4 : blk0.statements[fr0_4.stmt]? = none := by rw [hfr0_4_st]; simp [h0_sz]
        have hv4v : fr0_4.env[op4.value]? = some (some (.ref (.cell s.cells.size []))) := by
          rw [hop4]; dsimp only [fr0_4]; rw [succ_env, setVal_env_self]
          simp only [fr0_3, fr0_2, fr0_1, fr0, frInit, succ_env, Frame.setVal_env_size, frame0, Array.size_replicate]; exact hv4
        let caller1 : Frame := { caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }
        have hdefC : (caller1.define resV (.ref (.cell s.cells.size [])) : InterpM Fe.EVM.Env World Frame) =
            pure (caller1.setVal resV (.ref (.cell s.cells.size []))) := define_eq hresV
        have hnxtC : ((caller1.setVal resV (.ref (.cell s.cells.size []))).next : InterpM Fe.EVM.Env World Frame) =
            pure (caller1.setVal resV (.ref (.cell s.cells.size []))).succ :=
          next_eq (fr := caller1.setVal resV (.ref (.cell s.cells.size []))) hflC hblkC' hstC
        simp only [Sem.step, hblk4, hst4, show fr0_4.work = [] from rfl, expectSome_some, pure_bind,
          hfl1, execTerminator, ht0, Frame.value, hv4v, hpend, hnoSess, Bool.false_eq_true, ↓reduceIte,
          jump, show fr0_4.body.blocks[1]? = some blk1 from by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1],
          hp1, haY, Array.size_empty, bne_self_eq_false, Array.mapM_empty, ← Array.foldlM_toList,
          Array.toList_zip, Array.toList_empty, List.zip_nil_left, List.foldlM_nil, hfl2]
        change ((do
          let fr' ← caller1.define resV (.ref (.cell s.cells.size []))
          let fr'' ← fr'.next
          pure (Sum.inl ({ frames := fr'' :: rest } : Machine)) : InterpM Fe.EVM.Env World (Machine ⊕ Value)).run s1).run.exec I w = _
        simp only [hdefC, pure_bind, hnxtC, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
      exact .step hs0_0 (.step hs0_1 (hs0_2.trans (hs0_3.trans (.single hs0_T))))
    · -- slide: bb1 (end acc4; return none)
      intro cEnd sE wE restE hpendE hflE ⟨blkE, stE, hblkE, hstE⟩
      have h1_0 : blk1.statements[0]? = some ⟨sidE, .end acc4⟩ := by simp [← Array.getElem?_toList, hs1]
      have h1_sz : blk1.statements.size = 1 := by have := congrArg List.length hs1; simpa using this
      have hnoS : suspended.sessions = #[] := by simp [suspended, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0]
      have hnoB : suspended.borrows = #[] := by simp [suspended, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0]
      let susp1 := suspended.succ
      have hatE : AtStmt suspended blk1 ⟨sidE, .end acc4⟩ :=
        ⟨hnf, by simp [suspended, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1], by simp [suspended, h1_0], rfl⟩
      have hs1_0 : StepTo P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE ⟨susp1 :: cEnd :: restE⟩ sE wE := by
        unfold StepTo; rw [step_atStmt P _ hatE]
        simp only [execStatement, statementWork, hnoS, hnoB, Array.find?_empty,
          next_eq (fr := suspended) hnf hatE.block hatE.stmt, pure_bind]
        rfl
      have hs1_1 : StepTo P (specHost regionLen creations) I ⟨susp1 :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE := by
        unfold StepTo
        have hfl1 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := susp1) hnf (.beforeTerminator susp1.block)
        simp only [Sem.step,
          show susp1.body.blocks[susp1.block]? = some blk1 from by simp [susp1, suspended, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1],
          show blk1.statements[susp1.stmt]? = none from by simp [susp1, suspended, h1_sz],
          show susp1.work = [] from rfl, expectSome_some, pure_bind, hfl1, execTerminator, ht1,
          show susp1.sessions = #[] from hnoS, show susp1.borrows = #[] from hnoB,
          Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hpendE, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      have hs1_2 : StepTo P (specHost regionLen creations) I
          ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE := by
        unfold StepTo
        simp only [Sem.step, hblkE, expectSome_some, pure_bind, stepWork,
          StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        rfl
      have hs1_3 : StepTo P (specHost regionLen creations) I
          ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE :=
        stepTo_finish (P := P) (host := specHost regionLen creations) (I := I) (fr := { cEnd with pending := none, work := [.finish] }) hflE hblkE hstE rfl
      exact .step hs1_0 (.step hs1_1 (.step hs1_2 (.single hs1_3)))

theorem fromRawPartsN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {addr len : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hnOk : fromRawPartsNOk P gN = true)
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ptr addr, .int len] #[] s w fr0
          { s with cells := s.cells.push none, tys := s.tys.push rt.ty } w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩
          { s with cells := s.cells.push none, tys := s.tys.push rt.ty } w
          ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  obtain ⟨rt, suspended, -, h⟩ := fromRawPartsN_soundQ (regionLen := regionLen) (creations := creations) (I := I)
    (addr := addr) (len := len) (s := s) (w := w) (rest := rest) hnOk hpend hnoSess hresV hflC hblkC
  exact ⟨rt, suspended, h⟩

/-! ### 9. N-only `<MemBuffer as Drop>::drop` (and `dealloc<u8>` / `cast<u8, u8>`) -/

def castPtrIdNOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.forward op0)⟩, ⟨_, .define v2 (.forward op1)⟩], .return (some opRet) =>
        (v1 < b.values.size) && (v2 < b.values.size) &&
        op0.value == 0 && op1.value == v1 && opRet.value == v2
      | _, _ => false
    | none => false

def deallocU8NOk (P : Program) (gN : FuncId) : Bool :=
  match nBodyOf P gN with
  | none => false
  | some b =>
    simpleInputs0 P b 1 none &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ gCast args1 eff1)⟩,
         ⟨_, .define v2 (.call _ gFree args2 eff2)⟩], .return none =>
        (v1 < b.values.size) && (v2 < b.values.size) &&
        eff1.isEmpty && eff2.isEmpty &&
        match args1.toList, args2.toList with
        | [a0], [a1] =>
          a0.value == 0 && a1.value == v1 &&
          castPtrIdNOk P gCast &&
          match P.funcs[gFree]? with
          | some fn =>
            match fn.kind with
            | .intrinsic (.builtin .Free) ps _ _ =>
              match ps.toList with
              | [pt0] => P.types[pt0]?.isSome && isPtrTy P (unwrapViewTy P pt0)
              | _ => false
            | _ => false
          | none => false
        | _, _ => false
      | _, _ => false
    | none => false

def memBufferDropNOk (P : Program) (gN : FuncId) (mbTy : TypeId) : Bool :=
  match P.funcs[gN]? with
  | some fn =>
    match fn.kind with
    | .body _ _ true _ b =>
      b.entry == 0 && b.paramCount == 1 && b.roots.isEmpty && b.inputs.size == 1 && (0 < b.values.size) &&
      (match b.drops with
       | some d => d.flags.isEmpty && d.updates.isEmpty
       | none => false) &&
      (match b.inputs[0]?, b.values[0]? with
       | some inp, some vi0 =>
         (match inp.input with | .param 0 _ _ => true | _ => false) &&
         (inp.target == .value 0) &&
         (vi0.ty == mbTy) && (vi0.definition == .entryParam 0) &&
         match P.types[mbTy]? with
         | some ti =>
           (!capTy P mbTy) &&
           match fieldTys ti with
           | some fts => fts.all (fun ft => match P.types[ft]? with | some fti => !fti.dropGlue | none => false)
           | none => false
         | none => false
       | _, _ => false) &&
      match b.blocks[0]?, b.blocks[1]?, b.blocks[3]? with
      | some blk0, some blk1, some blk3 =>
        blk0.params.isEmpty && blk1.params.isEmpty && blk3.params.isEmpty &&
        match blk0.statements.toList, blk0.terminator,
              blk1.statements.toList, blk1.terminator,
              blk3.statements.toList, blk3.terminator with
        | [⟨_, .define v1 (.projectValue op0 pth2)⟩,
           ⟨_, .define v2 (.const c0)⟩,
           ⟨_, .define v3 (.binary (.comp .notEq) op1 op2)⟩],
          .branch op3 ⟨1, a0t⟩ _,
          [⟨_, .define v4 (.projectValue op0' pth0)⟩,
           ⟨_, .define v5 (.call _ gDealloc args1 eff1)⟩,
           ⟨_, .define v6 (.forward op5)⟩],
          .goto ⟨3, a1g⟩,
          [⟨sidD, .drop (.value vd)⟩],
          .return none =>
          (v1 < b.values.size) && (v2 < b.values.size) && (v3 < b.values.size) &&
          (v4 < b.values.size) && (v5 < b.values.size) && (v6 < b.values.size) &&
          (v1 != 0) && (v2 != 0) && (v3 != 0) && (v2 != v1) &&
          a0t.isEmpty && a1g.isEmpty && eff1.isEmpty &&
          op0.value == 0 && op0'.value == 0 && op1.value == v1 && op2.value == v2 &&
          op3.value == v3 && op5.value == v5 && vd == 0 &&
          sconstIntIs P c0 0 &&
          (match b.values[v1]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
          (match b.drops with
           | some d =>
             match d.drops.find? (·.statement == sidD) with
             | some dr =>
               match dr.parts.toList with
               | [pt] => pt.flags.isEmpty && pt.path.isEmpty
               | _ => false
             | none => false
           | none => false) &&
          match pth2.toList, pth0.toList, args1.toList with
          | [.field 2], [.field 0], [ad0] =>
            ad0.value == v4 && deallocU8NOk P gDealloc
          | _, _, _ => false
        | _, _, _, _, _, _ => false
      | _, _, _ => false
    | _ => false
  | none => false

theorem deallocU8N_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {addr : Nat} {s : InterpState} {w : World}
    (hnOk : deallocU8NOk P gN = true) :
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ptr addr] #[] rest s w unitValue s w := by
  intro rest
  unfold deallocU8NOk at hnOk
  cases hbN : nBodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk; simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hin, hblk⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk; cases hblk
    | some blk0 =>
      rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨_, hst⟩ := hblk
      split at hst; swap; · cases hst
      rename_i sid1 v1 sp1 gCast args1 eff1 sid2 v2 sp2 gFree args2 eff2 hs0 ht0
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at hst
      obtain ⟨⟨⟨⟨hv1, hv2⟩, heff1⟩, heff2⟩, hrest⟩ := hst
      split at hrest; swap; · cases hrest
      rename_i a0 a1 ha1 ha2
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨ha0v, ha1v⟩, hcastOk⟩, hfree⟩ := hrest
      split at hfree; swap; · cases hfree
      rename_i fnF hfnF
      split at hfree; swap; · cases hfree
      rename_i psF resF tyArgsF hfkF
      split at hfree; swap; · cases hfree
      rename_i pt0 hpsF
      simp only [Bool.and_eq_true] at hfree
      obtain ⟨hs0p, hpt0⟩ := hfree
      have ha1Eq : args1 = #[a0] := by have := congrArg Array.mk ha1; simpa using this
      have ha2Eq : args2 = #[a1] := by have := congrArg Array.mk ha2; simpa using this
      have hpsEq : psF = #[pt0] := by have := congrArg Array.mk hpsF; simpa using this
      -- Prove castPtrIdNOk returns .ptr addr
      have hcastRet : ∀ r', ReturnsTo P (specHost regionLen creations) I gCast #[.ptr addr] #[] r' s w (.ptr addr) s w := by
        intro r'
        unfold castPtrIdNOk at hcastOk
        cases hbC : nBodyOf P gCast with
        | none => simp [hbC] at hcastOk
        | some bC =>
          rw [hbC] at hcastOk; simp only [Bool.and_eq_true] at hcastOk
          obtain ⟨hinC, hblkC⟩ := hcastOk
          cases hC0 : bC.blocks[0]? with
          | none => rw [hC0] at hblkC; cases hblkC
          | some blkC0 =>
            rw [hC0] at hblkC; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblkC
            obtain ⟨_, hstC⟩ := hblkC
            split at hstC; swap; · cases hstC
            rename_i cs1 cv1 cop0 cs2 cv2 cop1 copRet chs0 cht0
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstC
            obtain ⟨⟨⟨⟨hcv1, hcv2⟩, hcop0⟩, hcop1⟩, hcopRet⟩ := hstC
            have hentC := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .ptr addr) hbC hinC
            have hnfC : NoFlags bC := by
              unfold simpleInputs0 at hinC; simp only [Bool.and_eq_true] at hinC; exact simpleNoFlags_noFlags hinC.1.1.1.2
            have hv0C : 0 < bC.values.size := by
              unfold simpleInputs0 at hinC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinC; omega
            have hblk0C : bC.entry = 0 := by
              unfold simpleInputs0 at hinC; simp only [Bool.and_eq_true, beq_iff_eq] at hinC; exact hinC.1.1.1.1.1.1
            let fc0 := (frame0 gCast bC #[] s.cells.size).setVal 0 (.ptr addr)
            let fc1 := (fc0.setVal cv1 (.ptr addr)).succ
            let fc2 := (fc1.setVal cv2 (.ptr addr)).succ
            have hc0_0 : blkC0.statements[0]? = some ⟨cs1, .define cv1 (.forward cop0)⟩ := by simp [← Array.getElem?_toList, chs0]
            have hc0_1 : blkC0.statements[1]? = some ⟨cs2, .define cv2 (.forward cop1)⟩ := by simp [← Array.getElem?_toList, chs0]
            have hc0_sz : blkC0.statements.size = 2 := by have := congrArg List.length chs0; simpa using this
            have hsC0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blkC0) (sid := cs1) (v := cv1) (op := cop0) (val := .ptr addr) (fr := fc0) (rest := r') (s := s) (w := w)
              ⟨hnfC, by simp [fc0, frame0, hblk0C, hC0], by simp [fc0, frame0, hc0_0], rfl⟩
              (by rw [hcop0]; simp [fc0, Frame.setVal, frame0, hv0C]) (by simp [fc0, frame0, hcv1])
            have hsC1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (blk := blkC0) (sid := cs2) (v := cv2) (op := cop1) (val := .ptr addr) (fr := fc1) (rest := r') (s := s) (w := w)
              ⟨hnfC, by simp [fc1, fc0, frame0, hblk0C, hC0], by simp [fc1, fc0, frame0, hc0_1], rfl⟩
              (by rw [hcop1]; simp [fc1, fc0, Frame.setVal, frame0, hcv1]) (by simp [fc1, fc0, frame0, hcv2])
            exact ⟨fc0, s, w, fc2, hentC, .step hsC0 (.single hsC1), atReturn_of hnfC
              (by simp [fc2, fc1, fc0, frame0, hblk0C, hC0]) (by simp [fc2, fc1, fc0, frame0, hc0_sz]) cht0 rfl
              (by simp [fc2, fc1, fc0, frame0]) (by simp [fc2, fc1, fc0, frame0])
              (by simp only [RetVal]; rw [hcopRet]; simp [fc2, fc1, fc0, Frame.setVal, frame0, hcv2])⟩
      have hcastSome : (nBodyOf P gCast).isSome = true := by
        unfold castPtrIdNOk at hcastOk; cases h' : nBodyOf P gCast <;> simp [h'] at hcastOk ⊢
      have hent := enterSimple0_1 (host := specHost regionLen creations) (I := I) (s := s) (w := w) (v0 := .ptr addr) hbN hin
      have hnf : NoFlags b := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true] at hin
        exact simpleNoFlags_noFlags hin.1.1.1.2
      have hv0lt : 0 < b.values.size := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin; omega
      have hfr0_blk : b.entry = 0 := by
        unfold simpleInputs0 at hin; simp only [Bool.and_eq_true, beq_iff_eq] at hin; exact hin.1.1.1.1.1.1
      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ptr addr)
      let fr1 := (fr0.setVal v1 (.ptr addr)).succ
      let fr2 := (fr1.setVal v2 unitValue).succ
      have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.call sp1 gCast args1 #[])⟩ := by
        rw [← heff1]; simp [← Array.getElem?_toList, hs0]
      have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.call sp2 gFree args2 #[])⟩ := by
        rw [← heff2]; simp [← Array.getElem?_toList, hs0]
      have h0_sz : blk0.statements.size = 2 := by have := congrArg List.length hs0; simpa using this
      have hs0_0 := steps_call_body_define (blk := blk0) (sid := sid1) (vRes := v1) (site := sp1) (callee := gCast) (args := args1)
        (fr := fr0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr0, frame0, hfr0_blk, h0], by simp [fr0, frame0, h0_0], rfl⟩
        (by rw [ha1Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha0v, fr0, Frame.setVal, frame0, hv0lt])
        hcastSome (by simp [fr0, frame0, hv1]) rfl (hcastRet _)
      have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations)
        (p0 := pt0) (v0 := .ptr addr) (by rintro ⟨_, h⟩; cases h) hs0p
      have hintF : ((intrinsic P (specHost regionLen creations) (.builtin .Free) psF resF tyArgsF #[.ptr addr]).run s).run.exec I w =
          some (.ok (.ok (unitValue, s), w)) := by
        rw [hpsEq]; unfold intrinsic
        simp only [show (#[pt0].size != #[Value.ptr addr].size) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
          Array.getElem?_singleton, Option.orElse_eq_orElse, Option.orElse_some,
          StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      have hs0_1 := step_call_builtin_define (blk := blk0) (sid := sid2) (v := v2) (sp := sp2) (g := gFree) (args := args2)
        (fr := fr1) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr1, fr0, frame0, hfr0_blk, h0], by simp [fr1, fr0, frame0, h0_1], rfl⟩
        (by rw [ha2Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, ha1v, fr1, fr0, Frame.setVal, frame0, hv1])
        hfnF hfkF (by decide) (by rw [hpsEq]; exact hsc) hintF
        (by simp [fr1, fr0, frame0, hv2])
      exact ⟨fr0, s, w, fr2, hent, hs0_0.trans (.single hs0_1), atReturn_of hnf
        (by simp [fr2, fr1, fr0, frame0, hfr0_blk, h0]) (by simp [fr2, fr1, fr0, h0_sz]) ht0 rfl
        (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0]) rfl⟩

private theorem steps_destroy_noGlue_list {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {src : DropSrc} {path : List Step}
    {fts : List (Nat × TypeId)} {items : List Item} {rest : List Frame} {s : InterpState} {w : World}
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hng : ∀ p ∈ fts, ∃ ti, P.types[p.2]? = some ti ∧ ti.dropGlue = false) :
    Steps P host I
      ⟨{ fr with work := fts.map (fun p => Item.destroy src (path ++ [.field p.1]) p.2 false) ++ items } :: rest⟩ s w
      ⟨{ fr with work := items } :: rest⟩ s w := by
  induction fts with
  | nil => exact .refl _ _ _
  | cons p ps ih =>
    obtain ⟨ti, hti, hglue⟩ := hng p (List.mem_cons_self)
    have hstep : StepTo P host I
        ⟨{ fr with work := Item.destroy src (path ++ [.field p.1]) p.2 false ::
            (ps.map (fun q => Item.destroy src (path ++ [.field q.1]) q.2 false) ++ items) } :: rest⟩ s w
        ⟨{ fr with work := ps.map (fun q => Item.destroy src (path ++ [.field q.1]) q.2 false) ++ items } :: rest⟩ s w := by
      unfold StepTo
      simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, typeInfo, hti, hglue,
        Bool.not_false, Bool.and_self, ↓reduceIte, List.nil_append,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      rfl
    exact .step hstep (ih (fun q hq => hng q (List.mem_cons_of_mem _ hq)))

private theorem frame_work_succ (fr : Frame) (w : List Item) :
    { fr with work := w }.succ = fr.succ := rfl

theorem memBufferDropN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {mbTy : TypeId} {addr len cap : Nat}
    {s : InterpState} {w : World}
    (hnOk : memBufferDropNOk P gN mbTy = true)
    (hcap : cap ≠ 0) (_hcapLt : cap < 2 ^ 256) :
    ∀ rest,
      ReturnsTo P (specHost regionLen creations) I gN #[.agg #[.ptr addr, .int len, .int cap]] #[] rest s w unitValue s w := by
  intro rest
  unfold memBufferDropNOk at hnOk
  cases hfn : P.funcs[gN]? with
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
        obtain ⟨⟨⟨⟨⟨⟨⟨hent0, hpc⟩, hrtE⟩, hinSz⟩, hv0lt⟩, hdrops⟩, hin0⟩, hblks⟩ := hnOk
        cases hd : b.drops with
        | none => rw [hd] at hdrops; cases hdrops
        | some d =>
          rw [hd] at hdrops; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdrops
          obtain ⟨hdFl, hdUp⟩ := hdrops
          have hnf : NoFlags b := by
            unfold NoFlags; simp [hd, hdUp]
          cases hi0 : b.inputs[0]? with
          | none => rw [hi0] at hin0; cases hin0
          | some inp =>
          rw [hi0] at hin0
          cases hv0i : b.values[0]? with
          | none => rw [hv0i] at hin0; cases hin0
          | some vi0 =>
          rw [hv0i] at hin0; dsimp only at hin0
          simp only [Bool.and_eq_true, beq_iff_eq] at hin0
          obtain ⟨⟨⟨⟨hinP, hinT⟩, hvi0Ty⟩, hvi0Def⟩, hmbInfo⟩ := hin0
          cases hti : P.types[mbTy]? with
          | none => rw [hti] at hmbInfo; cases hmbInfo
          | some ti =>
          rw [hti] at hmbInfo; dsimp only at hmbInfo
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmbInfo
          obtain ⟨hncap, hftsM⟩ := hmbInfo
          cases hfts : fieldTys ti with
          | none => rw [hfts] at hftsM; cases hftsM
          | some fts =>
          rw [hfts] at hftsM
          cases h0 : b.blocks[0]? with
          | none => rw [h0] at hblks; cases hblks
          | some blk0 =>
          rw [h0] at hblks
          cases h1 : b.blocks[1]? with
          | none => rw [h1] at hblks; cases hblks
          | some blk1 =>
          rw [h1] at hblks
          cases h3 : b.blocks[3]? with
          | none => rw [h3] at hblks; cases hblks
          | some blk3 =>
          rw [h3] at hblks; dsimp only at hblks
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨⟨⟨hp0, hp1⟩, hp3⟩, hst⟩ := hblks
          split at hst; swap; · cases hst
          rename_i sid1 v1 op0 pth2 sid2 v2 c0 sid3 v3 op1 op2 op3 a0t a0e
            sid4 v4 op0' pth0 sid5 v5 sp5 gDealloc args1 eff1 sid6 v6 op5 a1g
            sidD vd hs0 ht0 hs1 ht1 hs3 ht3
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff, beq_iff_eq] at hst
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩,
            hv10⟩, hv20⟩, hv30⟩, hv21⟩, ha0t⟩, ha1g⟩, heff1⟩,
            hop0⟩, hop0'⟩, hop1⟩, hop2⟩, hop3⟩, hop5⟩, hvd⟩, hc0⟩, hty1⟩, hdrM⟩, hrest⟩ := hst
          subst hvd
          split at hrest; swap; · cases hrest
          rename_i ad0 hpth2 hpth0 hargs1
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨had0, hdeallocOk⟩ := hrest
          have hargs1Eq : args1 = #[ad0] := by have := congrArg Array.mk hargs1; simpa using this
          have hpth2Eq : pth2 = #[.field 2] := by have := congrArg Array.mk hpth2; simpa using this
          have hpth0Eq : pth0 = #[.field 0] := by have := congrArg Array.mk hpth0; simpa using this
          -- Enter frame
          let mbVal : Value := .agg #[.ptr addr, .int len, .int cap]
          let frInit := frame0 gN b #[] s.cells.size
          let fr0 := frInit.setVal 0 mbVal
          have hent : EnterOk P (specHost regionLen creations) I gN #[mbVal] #[] s w fr0 s w := by
            unfold EnterOk
            have hbiEq : b.inputs = #[inp] := by
              have h1l : b.inputs.toList.length = 1 := by simpa using hinSz
              cases hL : b.inputs.toList with
              | nil => simp [hL] at h1l
              | cons x xs =>
                cases xs with
                | cons _ _ => simp [hL] at h1l
                | nil =>
                  have hx : x = inp := by
                    have := hi0; rw [← Array.getElem?_toList, hL] at this; exact Option.some.inj this
                  subst hx; have := congrArg Array.mk hL; simpa using this
            have hfrInit : (Frame.mk gN b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
              simp [frInit, frame0, rootsFrom, hrtE]
            have hfl := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := frInit) hnf (.blockStart b.entry)
            have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
              simp [Frame.valueTy, frInit, frame0, hv0i, expectSome_some]
            have hmat : (materialize P vi0.ty (.agg #[.ptr addr, .int len, .int cap]) : InterpM Fe.EVM.Env World Value) = pure mbVal := by
              rw [hvi0Ty]
              simp only [materialize, typeInfo, hti, expectSome_some, pure_bind]
              cases htk : ti.kind <;> simp [capTy, hti, htk, mbVal] at hncap ⊢
            have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
            have hinpK : ∃ sc sp, inp.input = .param 0 sc sp := by
              cases hk : inp.input with
              | param idx sc sp =>
                cases idx with
                | zero => exact ⟨sc, sp, rfl⟩
                | succ _ => simp [hk] at hinP
              | _ => simp [hk] at hinP
            obtain ⟨sc0, sp0, hinpEq⟩ := hinpK
            -- hpc : b.paramCount = 1 already in context
            simp only [enter, hfn, hfk, expectSome_some, pure_bind, hpc, List.size_toArray,
              List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hrtE, Array.mapM_empty, hfrInit, hfl, hbiEq, ← Array.foldlM_toList,
              List.foldlM_cons, List.foldlM_nil, hinpEq, Array.getElem?_singleton, mbVal]
            have hinTEq : inp.target = .value 0 := by
              cases htg : inp.target with
              | value v =>
                rw [htg] at hinT
                have hv0 : v = 0 := by simpa [BEq.beq, instBEqInputTarget.beq] using hinT
                rw [hv0]
              | root _ => simp [htg, BEq.beq, instBEqInputTarget.beq] at hinT
            rw [hinTEq]
            simp only [hvt0, hmat, define_eq hdef0, pure_bind, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          -- bb0
          have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.projectValue op0 #[.field 2])⟩ := by
            rw [← hpth2Eq]; simp [← Array.getElem?_toList, hs0]
          have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.const c0)⟩ := by simp [← Array.getElem?_toList, hs0]
          have h0_2 : blk0.statements[2]? = some ⟨sid3, .define v3 (.binary (.comp .notEq) op1 op2)⟩ := by simp [← Array.getElem?_toList, hs0]
          have h0_sz : blk0.statements.size = 3 := by have := congrArg List.length hs0; simpa using this
          let fr0_1 := (fr0.setVal v1 (.int cap)).succ
          let fr0_2 := (fr0_1.setVal v2 (.int 0)).succ
          have hneT : ((cap : Int) != (0 : Int)) = true := by simp [bne_iff_ne]; omega
          let fr0_3 := (fr0_2.setVal v3 (.bool true)).succ
          let fr1 := fr0_3.goto 1
          have hbb0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr1 :: rest⟩ s w := by
            have hs0_0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_1 :: rest⟩ s w :=
              step_define_projField (blk := blk0) (sid := sid1) (op := op0) (idx := 2) (fields := #[.ptr addr, .int len, .int cap])
                ⟨hnf, by simp [fr0, frInit, frame0, hent0, h0], by simp [fr0, frInit, frame0, h0_0], rfl⟩
                (by rw [hop0]; simp [fr0, frInit, Frame.setVal, frame0, hv0lt, mbVal]) rfl (by simp [fr0, frInit, frame0, hv1])
            have hs0_1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: rest⟩ s w ⟨fr0_2 :: rest⟩ s w :=
              step_define_const (blk := blk0) (sid := sid2)
                ⟨hnf, by simp [fr0_1, fr0, frInit, frame0, hent0, h0], by simp [fr0_1, fr0, frInit, frame0, h0_1], rfl⟩
                (evalExpr_sconstInt (by decide) hc0) (by simp [fr0_1, fr0, frInit, frame0, hv2])
            cases hv1i : b.values[v1]? with
            | none => simp [hv1i] at hty1
            | some vi1 =>
              rw [hv1i] at hty1
              have hs0_2 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr0_2) (blk := blk0) (sid := sid3) (v := v3) (cop := .notEq) (lhs := op1) (rhs := op2)
                (a := cap) (b := 0) (ty := vi1.ty) (bits := 256) (sg := false) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [fr0_2, fr0_1, fr0, frInit, frame0, hent0, h0], by simp [fr0_2, fr0_1, fr0, frInit, frame0, h0_2], rfl⟩
                (by rw [hop1]; simp [fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv1, hv21])
                (by rw [hop2]; simp [fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv2])
                (by rw [hop1]; simp [fr0_2, fr0_1, fr0, frInit, frame0, hv1i])
                hty1 (by simp [fr0_2, fr0_1, fr0, frInit, frame0, hv3])
              dsimp only at hs0_2; rw [hneT] at hs0_2
              have hs0_T := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr0_3) (blk := blk0) (blkT := blk1) (bVal := true) (rest := rest) (s := s) (w := w)
                hnf (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hent0, h0])
                (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h0_sz]) rfl ht0
                (by rw [hop3]; simp [fr0_3, fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv3])
                (by simp [ha0t]) (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1]) hp1
              exact .step hs0_0 (.step hs0_1 (.step hs0_2 (.single hs0_T)))
          -- bb1
          have h1_0 : blk1.statements[0]? = some ⟨sid4, .define v4 (.projectValue op0' #[.field 0])⟩ := by
            rw [← hpth0Eq]; simp [← Array.getElem?_toList, hs1]
          have h1_1 : blk1.statements[1]? = some ⟨sid5, .define v5 (.call sp5 gDealloc args1 #[])⟩ := by
            rw [← heff1]; simp [← Array.getElem?_toList, hs1]
          have h1_2 : blk1.statements[2]? = some ⟨sid6, .define v6 (.forward op5)⟩ := by simp [← Array.getElem?_toList, hs1]
          have h1_sz : blk1.statements.size = 3 := by have := congrArg List.length hs1; simpa using this
          have hdeallocSome : (nBodyOf P gDealloc).isSome = true := by
            unfold deallocU8NOk at hdeallocOk; cases h' : nBodyOf P gDealloc <;> simp [h'] at hdeallocOk ⊢
          let fr1_1 := (fr1.setVal v4 (.ptr addr)).succ
          let fr1_2 := (fr1_1.setVal v5 unitValue).succ
          let fr1_3 := (fr1_2.setVal v6 unitValue).succ
          let fr3 := fr1_3.goto 3
          have hbb1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w ⟨fr3 :: rest⟩ s w := by
            have hs1_0 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w ⟨fr1_1 :: rest⟩ s w :=
              step_define_projField (blk := blk1) (sid := sid4) (op := op0') (idx := 0) (fields := #[.ptr addr, .int len, .int cap])
                ⟨hnf, by simp [fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1], by simp [fr1, h1_0], rfl⟩
                (by rw [hop0']; simp [fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv0lt, hv10, hv20, hv30, mbVal])
                rfl (by simp [fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hv4])
            have hs1_1 : Steps P (specHost regionLen creations) I ⟨fr1_1 :: rest⟩ s w ⟨fr1_2 :: rest⟩ s w :=
              steps_call_body_define (blk := blk1) (sid := sid5) (vRes := v5) (site := sp5) (callee := gDealloc) (args := args1)
                ⟨hnf, by simp [fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1], by simp [fr1_1, fr1, h1_1], rfl⟩
                (by rw [hargs1Eq]; simp [Array.mapM_eq_mapM_toList, Frame.value, had0, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, Frame.setVal, Frame.succ, frame0, hv4])
                hdeallocSome (by simp [fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hv5]) rfl
                (deallocU8N_sound (addr := addr) hdeallocOk _)
            have hs1_2 : StepTo P (specHost regionLen creations) I ⟨fr1_2 :: rest⟩ s w ⟨fr1_3 :: rest⟩ s w :=
              step_define_forward (blk := blk1) (sid := sid6) (op := op5)
                ⟨hnf, by simp [fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1], by simp [fr1_2, fr1_1, fr1, h1_2], rfl⟩
                (by rw [hop5]; simp [fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, Frame.setVal, frame0, hv5])
                (by simp [fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, hv6])
            have hs1_T := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr1_3) (blk := blk1) (blkT := blk3) (rest := rest) (s := s) (w := w)
              hnf (by simp [fr1_3, fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h1])
              (by simp [fr1_3, fr1_2, fr1_1, fr1, h1_sz]) rfl
              (by rw [ha1g] at ht1; exact ht1)
              (by simp [fr1_3, fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h3]) hp3
            exact .step hs1_0 (hs1_1.trans (.step hs1_2 (.single hs1_T)))
          -- bb3: drop (value 0) (fieldWise = true, all fields noDropGlue!)
          rw [hd] at hdrM; dsimp only at hdrM
          cases hdr : d.drops.find? (·.statement == sidD) with
          | none => rw [hdr] at hdrM; cases hdrM
          | some dr =>
          rw [hdr] at hdrM; dsimp only at hdrM
          split at hdrM; swap; · cases hdrM
          rename_i pt hptsL
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdrM
          obtain ⟨hptFl, hptPth⟩ := hdrM
          have h3_0 : blk3.statements[0]? = some ⟨sidD, .drop (.value 0)⟩ := by simp [← Array.getElem?_toList, hs3]
          have h3_sz : blk3.statements.size = 1 := by have := congrArg List.length hs3; simpa using this
          let fr3_1 := fr3.succ
          have hfr3_blk : fr3.body.blocks[fr3.block]? = some blk3 := by
            simp [fr3, fr1_3, fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, h3]
          have hfr3_v0 : ∃ v0val, fr3.env[0]? = some (some v0val) := by
            -- Note: v4/v5/v6 could theoretically equal 0? No wait: we only care that fr3.env[0]? = some (some _)
            -- Wait: let's check if fr3.env[0]? is guaranteed `some (some _)`!
            -- After fr0 sets 0 := mbVal, every setVal sets `some _`, so `fr3.env[0]?` is ALWAYS `some (some _)`!
            have hsetSome : ∀ (fr : Frame) (u : ValueId) (val : Value),
                fr.env.size = b.values.size →
                (∃ x, fr.env[0]? = some (some x)) → ∃ x, (fr.setVal u val).env[0]? = some (some x) := by
              intro fr u val hsz ⟨x, hx⟩
              by_cases hu : u = 0
              · subst hu; exact ⟨val, by rw [setVal_env_self (by rw [hsz]; exact hv0lt)]⟩
              · exact ⟨x, by rw [setVal_env_ne (Ne.symm hu)]; exact hx⟩
            have hsz0 : fr0.env.size = b.values.size := by simp [fr0, frInit, frame0]
            have hsz1 : fr0_1.env.size = b.values.size := by dsimp only [fr0_1]; rw [succ_env, Frame.setVal_env_size, hsz0]
            have hsz2 : fr0_2.env.size = b.values.size := by dsimp only [fr0_2]; rw [succ_env, Frame.setVal_env_size, hsz1]
            have hsz3 : fr1.env.size = b.values.size := by dsimp only [fr1, fr0_3]; rw [Frame.goto_env, succ_env, Frame.setVal_env_size, hsz2]
            have hsz4 : fr1_1.env.size = b.values.size := by dsimp only [fr1_1]; rw [succ_env, Frame.setVal_env_size, hsz3]
            have hsz5 : fr1_2.env.size = b.values.size := by dsimp only [fr1_2]; rw [succ_env, Frame.setVal_env_size, hsz4]
            have h0s : ∃ x, fr0.env[0]? = some (some x) := ⟨mbVal, by simp [fr0, frInit, Frame.setVal, frame0, hv0lt]⟩
            have h1s : ∃ x, fr0_1.env[0]? = some (some x) := by dsimp only [fr0_1]; rw [succ_env]; exact hsetSome fr0 v1 (.int cap) hsz0 h0s
            have h2s : ∃ x, fr0_2.env[0]? = some (some x) := by dsimp only [fr0_2]; rw [succ_env]; exact hsetSome fr0_1 v2 (.int 0) hsz1 h1s
            have h3s : ∃ x, fr1.env[0]? = some (some x) := by dsimp only [fr1, fr0_3]; rw [Frame.goto_env, succ_env]; exact hsetSome fr0_2 v3 (.bool true) hsz2 h2s
            have h4s : ∃ x, fr1_1.env[0]? = some (some x) := by dsimp only [fr1_1]; rw [succ_env]; exact hsetSome fr1 v4 (.ptr addr) hsz3 h3s
            have h5s : ∃ x, fr1_2.env[0]? = some (some x) := by dsimp only [fr1_2]; rw [succ_env]; exact hsetSome fr1_1 v5 unitValue hsz4 h4s
            dsimp only [fr3, fr1_3]; rw [Frame.goto_env, succ_env]; exact hsetSome fr1_2 v6 unitValue hsz5 h5s
          obtain ⟨v0val, hv0val⟩ := hfr3_v0
          have hbb3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨fr3_1 :: rest⟩ s w := by
            have hat3 : AtStmt fr3 blk3 ⟨sidD, .drop (.value 0)⟩ :=
              ⟨hnf, hfr3_blk, by simp [fr3, h3_0], rfl⟩
            have hfr3_body : fr3.body = b := rfl
            have hfr3_func : fr3.func = gN := rfl
            have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w
                ⟨{ fr3 with work := [.dropParts (.value v0val) mbTy [pt] true, .finish] } :: rest⟩ s w := by
              unfold StepTo; rw [step_atStmt P _ hat3]
              rcases fn with ⟨fnName, fnMR, fnKind⟩
              dsimp only at hfk; subst hfk
              simp only [execStatement, statementWork, hfr3_body, hfr3_func, hd, hdr, expectSome_some, pure_bind,
                hv0i, hvi0Ty, hfn, Frame.valueTy, Frame.value, hv0val, hptsL,
                Option.map_some, map_pure]
              have hvi0DefEq : vi0.definition = .entryParam 0 := by
                cases hdd : vi0.definition <;> simp [hdd, BEq.beq, instBEqValueDef.beq] at hvi0Def
                rw [hvi0Def]
              rw [hvi0DefEq]
              simp only [
                StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              rfl
            have hstep2 : StepTo P (specHost regionLen creations) I
                ⟨{ fr3 with work := [.dropParts (.value v0val) mbTy [pt] true, .finish] } :: rest⟩ s w
                ⟨{ fr3 with work := [.dropPart ⟨.value v0val, [], mbTy, [], true⟩, .dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w := by
              unfold StepTo
              have hallEmpty : ((#[] : Array Nat).allM fun flag =>
                  (expectSome s!"no drop flag {flag}" fr3.flags[flag]? : InterpM Fe.EVM.Env World Bool)) = pure true := by
                simp [Array.allM]
              have hptEmpty : (partTy P mbTy #[] : InterpM Fe.EVM.Env World TypeId) = pure mbTy := by
                simp [partTy]
              simp only [Sem.step, hfr3_blk, expectSome_some, pure_bind, stepWork,
                hptFl, hptPth, hallEmpty, hptEmpty, Array.toList_empty, List.map_nil, List.length_nil,
                List.range_zero, List.zip_nil_left, List.filterMapM_nil, Array.isEmpty_empty,
                Bool.and_self, ↓reduceIte, List.cons_append, List.nil_append,
                StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              rfl
            have hstep3 : StepTo P (specHost regionLen creations) I
                ⟨{ fr3 with work := [.dropPart ⟨.value v0val, [], mbTy, [], true⟩, .dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w
                ⟨{ fr3 with work := [.destroy (.value v0val) [] mbTy true, .dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w := by
              unfold StepTo
              simp only [Sem.step, hfr3_blk, expectSome_some, pure_bind, stepWork,
                StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              rfl
            have hstep4 : StepTo P (specHost regionLen creations) I
                ⟨{ fr3 with work := [.destroy (.value v0val) [] mbTy true, .dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w
                ⟨{ fr3 with work := ((List.range fts.size).zip fts.toList).map (fun p => Item.destroy (.value v0val) ([] ++ [.field p.1]) p.2 false) ++ [.dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w := by
              unfold StepTo
              simp only [Sem.step, hfr3_blk, expectSome_some, pure_bind, stepWork, typeInfo, hti,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases hdi : ti.dropImpl <;> cases htk : ti.kind <;> try (simp [fieldTys, htk] at hfts; done)
              all_goals simp only [hfts, expectSome_some, pure_bind,
                StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              all_goals rfl
            have hng : ∀ p ∈ ((List.range fts.size).zip fts.toList),
                ∃ fti, P.types[p.2]? = some fti ∧ fti.dropGlue = false := by
              intro p hp
              have hmem : p.2 ∈ fts.toList := List.of_mem_zip hp |>.2
              have hmemA : p.2 ∈ fts := Array.mem_def.mpr hmem
              obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmemA
              have hall := Array.all_eq_true.mp hftsM i hi
              rw [heq] at hall
              cases hft : P.types[p.2]? with
              | none => simp [hft] at hall
              | some fti => rw [hft] at hall; simp only [Bool.not_eq_true'] at hall; exact ⟨fti, rfl, hall⟩
            have hstep5 := steps_destroy_noGlue_list (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr3) (blk := blk3) (src := .value v0val) (path := [])
              (fts := (List.range fts.size).zip fts.toList)
              (items := [.dropParts (.value v0val) mbTy [] true, .finish]) (rest := rest) (s := s) (w := w)
              hfr3_blk hng
            have hstep6 : StepTo P (specHost regionLen creations) I
                ⟨{ fr3 with work := [.dropParts (.value v0val) mbTy [] true, .finish] } :: rest⟩ s w
                ⟨{ fr3 with work := [.finish] } :: rest⟩ s w := by
              unfold StepTo
              simp only [Sem.step, hfr3_blk, expectSome_some, pure_bind, stepWork,
                StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              rfl
            have hstep7 : StepTo P (specHost regionLen creations) I
                ⟨{ fr3 with work := [.finish] } :: rest⟩ s w ⟨fr3_1 :: rest⟩ s w := by
              have h := stepTo_finish (P := P) (host := specHost regionLen creations) (I := I)
                (fr := { fr3 with work := [.finish] }) (st := ⟨sidD, .drop (.value 0)⟩) (rest := rest) (s := s) (w := w)
                hnf hfr3_blk (by simp [fr3, h3_0]) rfl
              rw [frame_work_succ] at h; exact h
            exact .step hstep1 (.step hstep2 (.step hstep3 (.step hstep4 (hstep5.trans (.step hstep6 (.single hstep7))))))
          exact ⟨fr0, s, w, fr3_1, hent, hbb0.trans (hbb1.trans hbb3),
            atReturn_of hnf (by simp [fr3_1, hfr3_blk]) (by simp [fr3_1, fr3, h3_sz]) ht3 rfl
            (by simp [fr3_1, fr3, fr1_3, fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0])
            (by simp [fr3_1, fr3, fr1_3, fr1_2, fr1_1, fr1, fr0_3, fr0_2, fr0_1, fr0, frInit, frame0]) rfl⟩

end Fe.Link2
