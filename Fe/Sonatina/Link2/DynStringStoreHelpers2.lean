import Fe.Sonatina.Link2.DynStringStoreHelpers

/-!
# Link 2 M5b Phase 2: `MemSlice::word_at`, `payload_word`, `DynString::span#ref`, and ptr/be intrinsics

Split out from `DynStringStoreHelpers.lean` for fast parallel compilation.
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Intrinsic call helpers (`PtrOffsetBytes`, `FromBigEndian`, `ReadPaddedWord`) -/

theorem step_call_ptrOffsetBytes_ds {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {offN : FuncId} {args : Array Fe.IR.Operand} {addr off : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs offN args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.ptr addr, .int off])
    (hok : isPtrOffsetBytesN P offN = true)
    (_haddr : addr < 2 ^ 256) (hoff : off < 2 ^ 256)
    (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ptr ((addr + off) % 2 ^ 256))).succ :: rest⟩ s w := by
  unfold isPtrOffsetBytesN at hok
  cases hfn : P.funcs[offN]? with | none => simp [hfn] at hok | some fn =>
  rw [hfn] at hok; dsimp only at hok
  cases hfk : fn.kind with | intrinsic ik ps res tyArgs => _ | _ => simp [hfk] at hok
  rw [hfk] at hok
  cases ik with | builtin bi => _ | _ => simp at hok
  cases bi with | PtrOffsetBytes => _ | _ => simp at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hpsSz, hps0, hps1, hp0Ptr, hp1Int, hresPtr⟩ := hok
  have hpsPair : ∃ p0 p1, ps = #[p0, p1] := by
    cases h : ps.toList with
    | nil => simp [← Array.length_toList, h] at hpsSz
    | cons p0 tl => cases tl with
      | nil => simp [← Array.length_toList, h] at hpsSz
      | cons p1 tl2 => cases tl2 with
        | cons _ _ => simp [← Array.length_toList, h] at hpsSz
        | nil => exact ⟨p0, p1, by have := congrArg List.toArray h; simpa using this⟩
  obtain ⟨p0, p1, rfl⟩ := hpsPair
  have hps0 : P.types[p0]?.isSome = true := by simpa using hps0
  have hps1 : P.types[p1]?.isSome = true := by simpa using hps1
  have hp0Ptr : isPtrTy P (unwrapViewTy P p0) = true := by simpa using hp0Ptr
  have hp1Int : isIntTy P (unwrapViewTy P p1) 256 false = true := by simpa using hp1Int
  have hscal : (scalarArgs P (specHost regionLen creations) false #[p0, p1] #[.ptr addr, .int off] :
      InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1], #[.ptr addr, .int off]) :=
    scalarArgs_pair_nonref hps0 hps1 (fun _ h => by cases h) (fun _ h => by cases h)
  have hw0 : (toWord P (unwrapViewTy P p0) (.ptr addr) : InterpM Env World Nat) = pure addr :=
    toWord_ptr hp0Ptr
  have hw1 : (toWord P (unwrapViewTy P p1) (.int off) : InterpM Env World Nat) = pure off :=
    toWord_int hp1Int hoff
  have hofW : (ofWord P (P.types.size + 1) res ((addr + off) % wordMod) : InterpM Env World Value) =
      pure (.ptr ((addr + off) % 2 ^ 256)) := by
    have := ofWord_ptr (P := P) (w := (addr + off) % 2 ^ 256) hresPtr
    simpa [wordMod, Nat.mod_mod] using this
  have hintOff : (intrinsic P (specHost regionLen creations) (.builtin .PtrOffsetBytes)
      #[p0, p1] res tyArgs #[.ptr addr, .int off] : InterpM Env World Value) =
      pure (.ptr ((addr + off) % 2 ^ 256)) := by
    have hsz2 : (#[p0, p1] : Array TypeId).size = 2 := rfl
    have hargSz2 : (#[Value.ptr addr, Value.int off] : Array Value).size = 2 := rfl
    have ht0 : (#[unwrapViewTy P p0, unwrapViewTy P p1] : Array TypeId)[0] = unwrapViewTy P p0 := rfl
    have ht1 : (#[unwrapViewTy P p0, unwrapViewTy P p1] : Array TypeId)[1] = unwrapViewTy P p1 := rfl
    have hv0 : (#[Value.ptr addr, Value.int off] : Array Value)[0] = .ptr addr := rfl
    have hv1 : (#[Value.ptr addr, Value.int off] : Array Value)[1] = .int off := rfl
    have hor : (some (unwrapViewTy P p0) <|> some res) = some (unwrapViewTy P p0) := rfl
    unfold intrinsic
    simp only [hsz2, hargSz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hscal, pure_bind,
      Array.getElem?_eq_getElem (by simp : 0 < #[unwrapViewTy P p0, unwrapViewTy P p1].size),
      Array.getElem?_eq_getElem (by simp : 1 < #[unwrapViewTy P p0, unwrapViewTy P p1].size),
      Array.getElem?_eq_getElem (by simp : 0 < #[Value.ptr addr, Value.int off].size),
      Array.getElem?_eq_getElem (by simp : 1 < #[Value.ptr addr, Value.int off].size),
      ht0, ht1, hv0, hv1, hor, expectSome_some, hw0, hw1, hofW]
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.ptr ((addr + off) % 2 ^ 256))).succ :: rest⟩ s w := by
    have hdef : (fr.define v (.ptr ((addr + off) % 2 ^ 256)) : InterpM Env World Frame) =
        pure (fr.setVal v (.ptr ((addr + off) % 2 ^ 256))) := define_eq (fr := fr) hv
    have hnxt : ((fr.setVal v (.ptr ((addr + off) % 2 ^ 256))).next : InterpM Env World Frame) =
        pure (fr.setVal v (.ptr ((addr + off) % 2 ^ 256))).succ :=
      next_eq (fr := fr.setVal v (.ptr ((addr + off) % 2 ^ 256))) hat.flags hat.block hat.stmt
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs, hscal, hintOff,
      hdef, hnxt, map_pure]
    rfl
  exact .single hs1

theorem step_call_fromBeU256_ds {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {beN : FuncId} {args : Array Fe.IR.Operand} {val : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs beN args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int val])
    (hok : isFromBeU256N P beN = true)
    (hv : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int val)).succ :: rest⟩ s w := by
  unfold isFromBeU256N at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨htgt, hok⟩ := hok
  cases hfn : P.funcs[beN]? with | none => simp [hfn] at hok | some fn =>
  rw [hfn] at hok; dsimp only at hok
  cases hfk : fn.kind with | intrinsic ik ps res tyArgs => _ | _ => simp [hfk] at hok
  rw [hfk] at hok
  cases ik with | builtin bi => _ | _ => simp at hok
  cases bi with | FromBigEndian => _ | _ => simp at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hpsSz, hps0, _, _⟩ := hok
  have hpsSing : ∃ p0, ps = #[p0] := by
    cases h : ps.toList with | nil => simp [← Array.length_toList, h] at hpsSz | cons p0 tl =>
    cases tl with | cons _ _ => simp [← Array.length_toList, h] at hpsSz | nil =>
    exact ⟨p0, by have := congrArg List.toArray h; simpa using this⟩
  obtain ⟨p0, rfl⟩ := hpsSing
  have hps0 : P.types[p0]?.isSome = true := by simpa using hps0
  have hscal : (scalarArgs P (specHost regionLen creations) false #[p0] #[.int val] :
      InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0], #[.int val]) :=
    scalarArgs_single_nonref hps0 (fun _ h => by cases h)
  have hintBe : (intrinsic P (specHost regionLen creations) (.builtin .FromBigEndian)
      #[p0] res tyArgs #[.int val] : InterpM Env World Value) =
      pure (.int val) := by
    have hsz1 : (#[p0] : Array TypeId).size = 1 := rfl
    have hargSz1 : (#[Value.int val] : Array Value).size = 1 := rfl
    have ht0 : (#[unwrapViewTy P p0] : Array TypeId)[0] = unwrapViewTy P p0 := rfl
    have hv0 : (#[Value.int val] : Array Value)[0] = .int val := rfl
    have hor : (some (unwrapViewTy P p0) <|> some res) = some (unwrapViewTy P p0) := rfl
    unfold intrinsic
    simp only [hsz1, hargSz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hscal, pure_bind,
      Array.getElem?_eq_getElem (by simp : 0 < #[unwrapViewTy P p0].size),
      Array.getElem?_eq_getElem (by simp : 0 < #[Value.int val].size),
      ht0, hv0, hor, expectSome_some, htgt, beq_self_eq_true, ↓reduceIte]
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int val)).succ :: rest⟩ s w := by
    have hdef : (fr.define v (.int val) : InterpM Env World Frame) = pure (fr.setVal v (.int val)) :=
      define_eq (fr := fr) hv
    have hnxt : ((fr.setVal v (.int val)).next : InterpM Env World Frame) = pure (fr.setVal v (.int val)).succ :=
      next_eq (fr := fr.setVal v (.int val)) hat.flags hat.block hat.stmt
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs, hscal, hintBe,
      hdef, hnxt, map_pure]
    rfl
  exact .single hs1

theorem step_call_readPaddedWord_ds {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {cs : String} {rpwN : FuncId} {args : Array Fe.IR.Operand} {addr rem : Nat}
    {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {fn : Func}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call cs rpwN args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.ptr addr, .int rem])
    (hfn : P.funcs[rpwN]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin .ReadPaddedWord) ps res tyArgs)
    (hpsSz : ps.size = 2)
    (hps0 : P.types[ps[0]!]?.isSome = true) (hps1 : P.types[ps[1]!]?.isSome = true)
    (hp0Ptr : isPtrTy P (unwrapViewTy P ps[0]!) = true)
    (hp1Int : isIntTy P (unwrapViewTy P ps[1]!) 256 false = true)
    (hresInt : isIntTy P res 256 false = true)
    (_haddr : addr < 2 ^ 256) (hrem : rem < 2 ^ 256)
    (hmemFit : addr + min rem 32 ≤ w.memory.size)
    (hv : v < fr.env.size) :
    let bs := w.memory.readWithPadding addr (min rem 32)
    let word := Fe.Sem.bytesNat (bs ++ ⟨Array.replicate (32 - bs.size) 0⟩)
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int word)).succ :: rest⟩ s w := by
  intro bs word
  have hpsPair : ∃ p0 p1, ps = #[p0, p1] := by
    cases h : ps.toList with
    | nil => simp [← Array.length_toList, h] at hpsSz
    | cons p0 tl => cases tl with
      | nil => simp [← Array.length_toList, h] at hpsSz
      | cons p1 tl2 => cases tl2 with
        | cons _ _ => simp [← Array.length_toList, h] at hpsSz
        | nil => exact ⟨p0, p1, by have := congrArg List.toArray h; simpa using this⟩
  obtain ⟨p0, p1, rfl⟩ := hpsPair
  have hps0 : P.types[p0]?.isSome = true := by simpa using hps0
  have hps1 : P.types[p1]?.isSome = true := by simpa using hps1
  have hp0Ptr : isPtrTy P (unwrapViewTy P p0) = true := by simpa using hp0Ptr
  have hp1Int : isIntTy P (unwrapViewTy P p1) 256 false = true := by simpa using hp1Int
  have hscal : (scalarArgs P (specHost regionLen creations) false #[p0, p1] #[.ptr addr, .int rem] :
      InterpM Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1], #[.ptr addr, .int rem]) :=
    scalarArgs_pair_nonref hps0 hps1 (fun _ h => by cases h) (fun _ h => by cases h)
  have hw0 : (toWord P (unwrapViewTy P p0) (.ptr addr) : InterpM Env World Nat) = pure addr :=
    toWord_ptr hp0Ptr
  have hw1 : (toWord P (unwrapViewTy P p1) (.int rem) : InterpM Env World Nat) = pure rem :=
    toWord_int hp1Int hrem
  have hszBs : bs.size = min rem 32 := readWithPadding_size_of_le w.memory addr (min rem 32) hmemFit
  have hwordLt : word < 2 ^ 256 := by
    apply bytesNat_lt_256
    rw [byteArray_append_size]
    have hrep : (ByteArray.mk (Array.replicate (32 - bs.size) 0)).size = 32 - bs.size := Array.size_replicate
    omega
  have hofW : (ofWord P (P.types.size + 1) res word : InterpM Env World Value) = pure (.int word) :=
    ofWord_int256 hresInt hwordLt
  have hmemRead : ((specHost regionLen creations).memRead addr (min rem 32)).exec I w = some (.ok (bs, w)) := rfl
  have hrpwExec : ((intrinsic P (specHost regionLen creations) (.builtin .ReadPaddedWord) #[p0, p1] res tyArgs
      #[.ptr addr, .int rem]).run s).run.exec I w = some (.ok (.ok (.int word, s), w)) := by
    have hsz2 : (#[p0, p1] : Array TypeId).size = 2 := rfl
    have hargSz2 : (#[Value.ptr addr, Value.int rem] : Array Value).size = 2 := rfl
    have ht0 : (#[unwrapViewTy P p0, unwrapViewTy P p1] : Array TypeId)[0] = unwrapViewTy P p0 := rfl
    have ht1 : (#[unwrapViewTy P p0, unwrapViewTy P p1] : Array TypeId)[1] = unwrapViewTy P p1 := rfl
    have hv0 : (#[Value.ptr addr, Value.int rem] : Array Value)[0] = .ptr addr := rfl
    have hv1 : (#[Value.ptr addr, Value.int rem] : Array Value)[1] = .int rem := rfl
    have hor : (some (unwrapViewTy P p0) <|> some res) = some (unwrapViewTy P p0) := rfl
    unfold intrinsic
    simp only [hsz2, hargSz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hscal, pure_bind,
      Array.getElem?_eq_getElem (by simp : 0 < #[unwrapViewTy P p0, unwrapViewTy P p1].size),
      Array.getElem?_eq_getElem (by simp : 1 < #[unwrapViewTy P p0, unwrapViewTy P p1].size),
      Array.getElem?_eq_getElem (by simp : 0 < #[Value.ptr addr, Value.int rem].size),
      Array.getElem?_eq_getElem (by simp : 1 < #[Value.ptr addr, Value.int rem].size),
      ht0, ht1, hv0, hv1, hor, expectSome_some, hw0, hw1]
    rw [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hmemRead]
    change (StateT.run (ofWord P (P.types.size + 1) res word) s).run.exec I w =
      some (Except.ok (Except.ok (Value.int ↑word, s), w))
    rw [hofW]; rfl
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int word)).succ :: rest⟩ s w := by
    have hdef : (fr.define v (.int word) : InterpM Env World Frame) = pure (fr.setVal v (.int word)) :=
      define_eq (fr := fr) hv
    have hnxt : ((fr.setVal v (.int word)).next : InterpM Env World Frame) = pure (fr.setVal v (.int word)).succ :=
      next_eq (fr := fr.setVal v (.int word)) hat.flags hat.block hat.stmt
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, hfn, hfk, expectSome_some, pure_bind, hargs, hscal,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      hrpwExec, hdef, hnxt, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
  exact .single hs1

/-! ## Section 2: `memSliceField_sound`, `memSliceWordAt_sound`, `payloadWord_sound`, `dynStringSpanRefN_sound` -/

theorem memSliceField_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {idx : Nat} {gU : String} {gN : FuncId} {objBlk cSl : Nat}
    {xs : Array Value} {val : Value} {hv : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : memSliceFieldOk P S.module idx gU gN = true)
    (hidx : idx = 0 ∨ idx = 1)
    (hobj : ObjBlock st objBlk 64)
    (hwr : (st.cellsAt objBlk (idx * 32) 32).all Fe.Sonatina.H.MByte.written = true)
    (hld : st.load objBlk (idx * 32) (.int 256) = some hv)
    (hfit : hv.fits (.int 256) = true)
    (hcSl : s.cells[cSl]? = some (some (.agg xs)))
    (hget : xs[idx]? = some val)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [hv] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cSl [])] #[] rest s w val s w := by
  unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨Fe.Link2.sliceFieldLoadU_sound hok.1 hidx hobj hwr hld hfit hrun,
         Fe.Link2.sliceFieldLoadN_sound hok.2 hcSl hget rest⟩

/-- Exact padded word read from a `MemSlice` at `(e.addr + baseOff, len)` at byte offset `off`. -/
def memSliceWordAtVal (w : World) (addr len off : Nat) : Nat :=
  if len ≤ off then 0
  else
    let bs := w.memory.readWithPadding (addr + off) (min (len - off) 32)
    Fe.Sem.bytesNat (bs ++ ⟨Array.replicate (32 - bs.size) 0⟩)

theorem memSliceWordAtVal_lt {w : World} {addr len off : Nat}
    (hfit : addr + len ≤ w.memory.size) :
    memSliceWordAtVal w addr len off < 2 ^ 256 := by
  unfold memSliceWordAtVal
  split
  · decide
  · apply bytesNat_lt_256
    rw [byteArray_append_size]
    have hsz : (w.memory.readWithPadding (addr + off) (min (len - off) 32)).size = min (len - off) 32 :=
      readWithPadding_size_of_le w.memory (addr + off) (min (len - off) 32) (by omega)
    have hrep : (ByteArray.mk (Array.replicate (32 - (w.memory.readWithPadding (addr + off) (min (len - off) 32)).size) 0)).size =
        32 - (w.memory.readWithPadding (addr + off) (min (len - off) 32)).size := Array.size_replicate
    omega

private theorem memSliceWordAt_u_tail {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {baseOff len off : Nat} {env6 : HEnv}
    {vAddr vRemU vRaw vBits vSh vShifted vFull vPhi r1 r2 : Nat}
    {bidWork bidShort bidFull bidJS p1 p2 : Nat} {bShort bFull bJoin : HBlock}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : baseOff + len ≤ e.len)
    (hwr : ∀ j < len, Written G e.block (baseOff + j))
    (hge : ¬len ≤ off)
    (hEvAddr : evalOp env6 (.var vAddr) = some (.ptr e.block (baseOff + off)))
    (hEvRemU : evalOp env6 (.var vRemU) = some (.int 256 (len - off)))
    (hbShort : f.block? bidShort = some bShort)
    (hbFull : f.block? bidFull = some bFull)
    (hbShP : bShort.phis = []) (hbFlP : bFull.phis = [])
    (hbShB : bShort.body =
      [⟨[(vRaw, .int 256)], .mloadBytes (.var vAddr) (.var vRemU)⟩,
       ⟨[(vBits, .int 256)], .base (.bin .shl (.imm 256 3) (.var vRemU))⟩,
       ⟨[(vSh, .int 256)], .base (.bin .sub (.imm 256 256) (.var vBits))⟩,
       ⟨[(vShifted, .int 256)], .base (.bin .shl (.var vSh) (.var vRaw))⟩])
    (hbShT : bShort.term = .base (.jump bidJS))
    (hbFlB : bFull.body = [⟨[(vFull, .int 256)], .base (.mload (.var vAddr) (.int 256))⟩])
    (hbFlT : bFull.term = .base (.jump bidJS))
    (hndS : [vRemU, vRaw, vBits, vSh].Nodup)
    (hbidSFNe : bidShort ≠ bidFull)
    (hbJoin : f.block? bidJS = some bJoin)
    (hbJoinB : bJoin.body = [])
    (hbJoinP : bJoin.phis = [⟨vPhi, .int 256, [(.var r1, p1), (.var r2, p2)]⟩])
    (hbJoinT : bJoin.term = .base (.ret [.var vPhi]))
    (hphiMatch : (p1 = bidFull ∧ r1 = vFull ∧ p2 = bidShort ∧ r2 = vShifted) ∨
                 (p2 = bidFull ∧ r2 = vFull ∧ p1 = bidShort ∧ r1 = vShifted))
    (hblksSF : ExecBlocks S I f env6 (some bidWork) (if decide (len - off < 32) then bidShort else bidFull) st o) :
    o = .ret [.int 256 (memSliceWordAtVal w (e.addr + baseOff) len off)] st := by
  let res := memSliceWordAtVal w (e.addr + baseOff) len off
  obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
  have hmemLt := hrel.heap.memLt
  by_cases hsh : len - off < 32
  · simp only [decide_eq_true hsh, ↓reduceIte] at hblksSF
    obtain ⟨boSh, hbmSh, hresSh⟩ := hblocks_step_body hbShort hbShP hblksSF
    rw [hbShB] at hbmSh
    have hstMlb := StRel.mloadBytes_stepInst (c := S.ctx) (I := I) hrel he rfl (by omega)
      (by omega) (fun j hj => by simpa [Nat.add_assoc] using hwr (off + j) (by omega)) hEvAddr hEvRemU
    obtain ⟨envS1, hbvS1, hbmS2⟩ := hbody_step_ok_ds hbmSh hstMlb
    have henvS1 := bindVals_one_eq hbvS1; subst henvS1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndS
    have hbitsVal : (((((len - off) <<< 3 : Nat) : Int) % (2 ^ 256 : Int)).toNat) = 8 * (len - off) := by
      simp only [Nat.shiftLeft_eq]; omega
    obtain ⟨envS2, hbvS2, hbmS3⟩ := hbody_step_ok_ds (vals := [.int 256 (8 * (len - off))]) (st1 := st) hbmS2 (by
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndS.1.1),
        show env6[vRemU]? = some (.int 256 (len - off)) from hEvRemU,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hbitsVal, ↓reduceIte]; rfl)
    have henvS2 := bindVals_one_eq hbvS2; subst henvS2
    have hshVal : (((((256 : Nat) : Int) - ((8 * (len - off) : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = 256 - 8 * (len - off) := by omega
    obtain ⟨envS3, hbvS3, hbmS4⟩ := hbody_step_ok_ds (vals := [.int 256 (256 - 8 * (len - off))]) (st1 := st) hbmS3 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hshVal, ↓reduceIte]; rfl)
    have henvS3 := bindVals_one_eq hbvS3; subst henvS3
    set bs := w.memory.readWithPadding (e.addr + (baseOff + off)) (len - off)
    have hszBs : bs.size = len - off := readWithPadding_size_of_le w.memory _ _ (by omega)
    have hresEqSh : ((((Fe.Sem.bytesNat bs <<< (256 - 8 * (len - off)) : Nat) : Int) % (2 ^ 256 : Int)).toNat) = res := by
      have h1 := readPaddedWord_eq (bs := bs) (by omega)
      simp only [Nat.shiftLeft_eq]
      have hmod : (((Fe.Sem.bytesNat bs * 2 ^ (256 - 8 * (len - off)) : Nat) : Int) % (2 ^ 256 : Int)).toNat =
          (Fe.Sem.bytesNat bs * 2 ^ (256 - 8 * (len - off))) % 2 ^ 256 := by omega
      rw [hmod]
      simp only [res, memSliceWordAtVal, hge, ↓reduceIte, min_eq_left (by omega : len - off ≤ 32),
        Nat.add_assoc]
      simpa [bs, hszBs] using h1
    have hshNotGe : ¬(256 - 8 * (len - off) ≥ 256) := by omega
    obtain ⟨envS4, hbvS4, hbmS5⟩ := hbody_step_ok_ds (vals := [.int 256 res]) (st1 := st) hbmS4 (by
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndS.2.1.2), env_get_ne (Ne.symm hndS.2.1.1), Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap,
        hshNotGe, hresEqSh, ↓reduceIte]; rfl)
    have henvS4 := bindVals_one_eq hbvS4; subst henvS4
    have hboSh := hbody_nil_eq hbmS5; subst hboSh
    dsimp only at hresSh
    have hblksJ := hblocks_jump_next_ds hbShT hresSh
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 (val := .int 256 res) (hrun := hblksJ) hbJoin hbJoinP (by
      rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [beq_eq_false_iff_ne.mpr hbidSFNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
    rw [hbJoinB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ
    dsimp only at hresJ
    exact hblocks_ret_vals_ds hbJoinT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresJ
  · simp only [decide_eq_false hsh] at hblksSF
    obtain ⟨boFl, hbmFl, hresFl⟩ := hblocks_step_body hbFull hbFlP hblksSF
    rw [hbFlB] at hbmFl
    have hstMl := StRel.mloadWord_stepInst (c := S.ctx) (I := I) hrel he rfl
      (by omega) (fun j hj => by simpa [Nat.add_assoc] using hwr (off + j) (by omega)) hEvAddr
    set bs32 := w.memory.readWithPadding (e.addr + (baseOff + off)) 32
    have hszBs32 : bs32.size = 32 := readWithPadding_size_of_le w.memory _ _ (by omega)
    have hresEqFl : Fe.Sem.bytesNat bs32 = res := by
      simp only [res, memSliceWordAtVal, hge, ↓reduceIte, min_eq_right (by omega : 32 ≤ len - off), Nat.add_assoc]
      have hrep : (ByteArray.mk (Array.replicate (32 - bs32.size) 0)) = ByteArray.empty := by
        rw [hszBs32]; rfl
      rw [hrep, ByteArray.append_empty]
    rw [hresEqFl] at hstMl
    obtain ⟨envF1, hbvF1, hbmF2⟩ := hbody_step_ok_ds hbmFl hstMl
    have henvF1 := bindVals_one_eq hbvF1; subst henvF1
    have hboFl := hbody_nil_eq hbmF2; subst hboFl
    dsimp only at hresFl
    have hblksJ := hblocks_jump_next_ds hbFlT hresFl
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_phi1_2 (val := .int 256 res) (hrun := hblksJ) hbJoin hbJoinP (by
      rcases hphiMatch with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      · simp only [beq_eq_false_iff_ne.mpr hbidSFNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
    rw [hbJoinB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ
    dsimp only at hresJ
    exact hblocks_ret_vals_ds hbJoinT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresJ

private theorem memSliceWordAt_n_inbounds {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId} {b : Body}
    {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {objBlk baseOff len off cSl vlf vcmp : Nat} {rest : List Frame}
    {fr0_5 : Frame} {nb0 nb2 nb3 : Block} {cnd0 : Fe.IR.Operand} {t1 t2 : Successor}
    {wtuU1 ptrU : String} {oW1 oPtr oW2 : FOut}
    {sid2_0 vu sid2_1 vuf : Nat} {cu : SConst} {fu : Fe.IR.Operand} {t3 : Successor}
    {sid3_0 vo1 sid3_1 vsub sid3_2 vrem sid3_3 vremF sid3_4 vptrN sid3_5 voffN sid3_6 vaddrN sid3_7 vres : Nat}
    {fo1 ls rs fRem rr3 : Fe.IR.Operand}
    {csW1 csP csW2 csO csR : String} {wtuN1 ptrN wtuN2 offN rpwN : FuncId}
    {aW1 aP aW2 aO aR : Array Fe.IR.Operand} {eW1 eP eW2 eO eR : Array EffectArg}
    {fnR : Func} {psR : Array TypeId} {resR : TypeId} {tyArgsR : Array TypeId}
    (hnf : NoFlags b) (hnb0 : b.blocks[0]? = some nb0)
    (hnb2 : b.blocks[2]? = some nb2) (hnb3 : b.blocks[3]? = some nb3)
    (hp2 : nb2.params = #[]) (hp3 : nb3.params = #[])
    (hSt0End : nb0.statements[5]? = none) (htm0 : nb0.terminator = .branch cnd0 t1 t2)
    (hcnd0V : cnd0.value = vcmp) (ht2B : t2.block = 2) (ht2A : t2.args = #[])
    (htuLf : isU256Val P b vlf = true)
    (h05F : fr0_5.func = gN) (h05B : fr0_5.body = b) (h05Blk : fr0_5.block = 0)
    (h05St : fr0_5.stmt = 5) (h05W : fr0_5.work = []) (h05Pend : fr0_5.pending = none)
    (h05Sz : fr0_5.env.size = b.values.size)
    (h05Sess : fr0_5.sessions = #[]) (h05Bor : fr0_5.borrows = #[])
    (h05_0 : fr0_5.env[0]? = some (some (.ref (.cell cSl []))))
    (h05_1 : fr0_5.env[1]? = some (some (.int off)))
    (h05_lf : fr0_5.env[vlf]? = some (some (.int len)))
    (h05_cmp : fr0_5.env[vcmp]? = some (some (.bool false)))
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hmemHi : e.addr + e.len ≤ w.memory.size) (hmemLt : w.memory.size < 2 ^ 256)
    (hfit : baseOff + len ≤ e.len) (hbaseOff : baseOff + len < 2 ^ 256)
    (hoff : off < 2 ^ 256) (hge : ¬len ≤ off)
    (hcW1 : ExecFunc S I wtuU1 [.int 256 (len - off)] st oW1)
    (hcPtr : ExecFunc S I ptrU [.ptr objBlk 0] st oPtr)
    (hcW2 : ExecFunc S I wtuU1 [.int 256 off] st oW2)
    (hss2 : nb2.statements.toList = [⟨sid2_0, .define vu (.const cu)⟩, ⟨sid2_1, .define vuf (.forward fu)⟩])
    (htm2 : nb2.terminator = .goto t3)
    (hvuLt : vu < b.values.size) (hvufLt : vuf < b.values.size)
    (hnd2 : [0, 1, vlf, vu, vuf].Nodup) (hcu : sconstUnitIs cu = true)
    (hfuV : fu.value = vu) (ht3B : t3.block = 3) (ht3A : t3.args = #[])
    (hss3 : nb3.statements.toList =
      [⟨sid3_0, .define vo1 (.forward fo1)⟩,
       ⟨sid3_1, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
       ⟨sid3_2, .define vrem (.call csW1 wtuN1 aW1 eW1)⟩,
       ⟨sid3_3, .define vremF (.forward fRem)⟩,
       ⟨sid3_4, .define vptrN (.call csP ptrN aP eP)⟩,
       ⟨sid3_5, .define voffN (.call csW2 wtuN2 aW2 eW2)⟩,
       ⟨sid3_6, .define vaddrN (.call csO offN aO eO)⟩,
       ⟨sid3_7, .define vres (.call csR rpwN aR eR)⟩])
    (htm3 : nb3.terminator = .return (some rr3))
    (hvo1Lt : vo1 < b.values.size) (hvsubLt : vsub < b.values.size) (hvremLt : vrem < b.values.size)
    (hvremFLt : vremF < b.values.size) (hvptrNLt : vptrN < b.values.size) (hvoffNLt : voffN < b.values.size)
    (hvaddrNLt : vaddrN < b.values.size) (hvresLt : vres < b.values.size)
    (hnd3 : [0, 1, vlf, vo1, vsub, vrem, vremF, vptrN, voffN, vaddrN, vres].Nodup)
    (hfo1V : fo1.value = 1) (hlsV : ls.value = vlf) (hrsV : rs.value = vo1)
    (haW1 : callArgsIs aW1 eW1 [vsub] = true) (hfRemV : fRem.value = vrem)
    (haP : callArgsIs aP eP [0] = true) (haW2 : callArgsIs aW2 eW2 [1] = true)
    (hoffNOk : isPtrOffsetBytesN P offN = true) (haO : callArgsIs aO eO [vptrN, voffN] = true)
    (hfnR : P.funcs[rpwN]? = some fnR)
    (hfkR : fnR.kind = .intrinsic (.builtin .ReadPaddedWord) psR resR tyArgsR)
    (hpsRSz : psR.size = 2) (hpsR0 : P.types[psR[0]!]?.isSome = true) (hpsR1 : P.types[psR[1]!]?.isSome = true)
    (hpR0Ptr : isPtrTy P (unwrapViewTy P psR[0]!) = true)
    (hpR1Int : isIntTy P (unwrapViewTy P psR[1]!) 256 false = true)
    (hresRInt : isIntTy P resR 256 false = true)
    (haR : callArgsIs aR eR [vaddrN, vremF] = true) (hrr3V : rr3.value = vres)
    (hptrOk : memSliceFieldOk P S.module 0 ptrU ptrN = true)
    (hwtu1Ok : wordToUsizeOk P S.module wtuU1 wtuN1 = true)
    (hwtu2Ok : wordToUsizeOk P S.module wtuU1 wtuN2 = true) :
    let res := memSliceWordAtVal w (e.addr + baseOff) len off
    ∃ fr', Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
      AtReturn fr' (.int res) := by
  intro res
  have hremLt : len - off < 2 ^ 256 := by omega
  have haddrLt : e.addr + baseOff + off < 2 ^ 256 := by omega
  have hbasePtrLt : e.addr + baseOff < 2 ^ 256 := by omega
  have hmemFit : e.addr + baseOff + off + min (len - off) 32 ≤ w.memory.size := by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd2
  have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w
      ⟨{ fr0_5 with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
    have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_5) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := t1) (tF := t2) (cond := false)
      (rest := rest) (s := s) (w := w)
      (h05B ▸ hnf) (by rw [h05B, h05Blk]; exact hnb0) (by rw [h05St]; exact hSt0End) h05W htm0
      (by rw [hcnd0V]; exact h05_cmp) (by simp [h05B, ht2B, hnb2]) hp2 (by simp [ht2A])
    simpa [ht2B] using h
  let fr2_0 : Frame := { fr0_5 with block := 2, stmt := 0, work := [] }
  have hN2_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_0) (rest := rest) (s := s) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2, by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
    hcu (by rw [h05Sz]; exact hvuLt)
  let fr2_1 := (fr2_0.setVal vu unitValue).succ
  have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_1) (rest := rest) (s := s) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2, by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
    (by rw [hfuV]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h05Sz]; exact hvuLt))
    (by rw [succ_setVal_env_size, h05Sz]; exact hvufLt)
  let fr2_2 := (fr2_1.setVal vuf unitValue).succ
  have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_2) (blk := nb2) (tgtBlk := nb3) (tgt := t3)
    (rest := rest) (s := s) (w := w)
    (h05B ▸ hnf) (by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2)
    (by rw [← Array.getElem?_toList, hss2]; rfl) rfl htm2
    (by show fr0_5.body.blocks[t3.block]? = some nb3; rw [h05B, ht3B]; exact hnb3) hp3 ht3A
  let fr3_0_raw : Frame := { fr2_2 with block := t3.block, stmt := 0, work := [] }
  obtain ⟨fr3_0, hfr3_0Eq, h30F, h30B, h30Blk, h30St, h30W, h30Pend, _, h30Sz, h30Env, h30Sess, h30Bor, _⟩ :=
    frame_seal_ds (fr := fr3_0_raw) (f := gN) (b := b) (blk := 3) (st := 0) (rs := fr3_0_raw.roots) (n := b.values.size)
      h05F h05B ht3B rfl rfl h05Pend rfl (by simp [fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Sz])
  have h30_0 : fr3_0.env[0]? = some (some (.ref (.cell cSl []))) := by
    rw [h30Env, succ_setVal_env_ne hnd2.1.2.2.2, succ_setVal_env_ne hnd2.1.2.2.1]; exact h05_0
  have h30_1 : fr3_0.env[1]? = some (some (.int off)) := by
    rw [h30Env, succ_setVal_env_ne hnd2.2.1.2.2, succ_setVal_env_ne hnd2.2.1.2.1]; exact h05_1
  have h30_lf : fr3_0.env[vlf]? = some (some (.int len)) := by
    rw [h30Env, succ_setVal_env_ne hnd2.2.2.1.2, succ_setVal_env_ne hnd2.2.2.1.1]; exact h05_lf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
  have hSt3 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid3_0, .define vo1 (.forward fo1)⟩, ⟨sid3_1, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
        ⟨sid3_2, .define vrem (.call csW1 wtuN1 aW1 eW1)⟩, ⟨sid3_3, .define vremF (.forward fRem)⟩,
        ⟨sid3_4, .define vptrN (.call csP ptrN aP eP)⟩, ⟨sid3_5, .define voffN (.call csW2 wtuN2 aW2 eW2)⟩,
        ⟨sid3_6, .define vaddrN (.call csO offN aO eO)⟩, ⟨sid3_7, .define vres (.call csR rpwN aR eR)⟩][k]? = some st_k) →
      nb3.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
  have hN3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_0) (rest := rest) (s := s) (w := w)
    ⟨h30B ▸ hnf, by rw [h30B, h30Blk]; exact hnb3, by rw [h30St]; exact hSt3 0 _ rfl, h30W⟩
    (by rw [hfo1V]; exact h30_1) (by rw [h30Sz]; exact hvo1Lt)
  let fr3_1 := (fr3_0.setVal vo1 (.int off)).succ
  have hN3_1 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_1) (rest := rest) (s := s) (w := w)
    ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
     by show nb3.statements[fr3_0.stmt + 1]? = _; rw [h30St]; exact hSt3 1 _ rfl, rfl⟩
    (by rw [hlsV, succ_setVal_env_ne hnd3.2.2.1.1]; exact h30_lf)
    (by rw [hrsV]; exact succ_setVal_env_self (fr := fr3_0) (by rw [h30Sz]; exact hvo1Lt))
    (by show isU256Val P fr3_0.body ls.value = true; rw [h30B, hlsV]; exact htuLf)
    (by
      obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuLf
      have hvb : fr3_1.body.values[ls.value]! = vi := by
        show fr3_0.body.values[ls.value]! = vi; rw [h30B, hlsV]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
        simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
        exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
      rw [hvb, binaryValue_u256_subWrap_le (by unfold isIntTy; simp [hti, htk]) (by omega) (by omega)])
    (by rw [succ_setVal_env_size, h30Sz]; exact hvsubLt)
  let fr3_2 := (fr3_1.setVal vsub (.int ((len - off : Nat) : Int))).succ
  obtain ⟨heW1, hmaW1⟩ := mapM_args_1_ds (fr := fr3_2) haW1 (succ_setVal_env_self (fr := fr3_1) (by rw [succ_setVal_env_size, h30Sz]; exact hvsubLt))
  subst heW1
  have hwtu1B : (bodyOf P wtuN1).isSome = true := by unfold wordToUsizeOk at hwtu1Ok; simp only [Bool.and_eq_true] at hwtu1Ok; cases h : bodyOf P wtuN1 <;> simp [h] at hwtu1Ok ⊢
  have hW1Ret := (wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr3_2 with work := [], pending := some ⟨.define vrem, #[]⟩ } :: rest)
    hwtu1Ok hremLt hcW1).2
  have hN3_2 : Steps P (specHost regionLen creations) I ⟨fr3_2 :: rest⟩ s w
      ⟨(fr3_2.setVal vrem (.int ((len - off : Nat) : Int))).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1 + 1]? = _; rw [h30St]; exact hSt3 2 _ rfl, rfl⟩
      hmaW1 hwtu1B (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvremLt) h30Pend hW1Ret
  let fr3_3 := (fr3_2.setVal vrem (.int ((len - off : Nat) : Int))).succ
  have hN3_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_3) (rest := rest) (s := s) (w := w)
    ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
     by show nb3.statements[fr3_0.stmt + 1 + 1 + 1]? = _; rw [h30St]; exact hSt3 3 _ rfl, rfl⟩
    (by rw [hfRemV]; exact succ_setVal_env_self (fr := fr3_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvremLt))
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvremFLt)
  let fr3_4_raw := (fr3_3.setVal vremF (.int ((len - off : Nat) : Int))).succ
  obtain ⟨fr3_4, hfr3_4Eq, h34F, h34B, h34Blk, h34St, h34W, h34Pend, _, h34Sz, h34Env, h34Sess, h34Bor, _⟩ :=
    frame_seal_ds (fr := fr3_4_raw) (f := gN) (b := b) (blk := 3) (st := 4) (rs := fr3_4_raw.roots) (n := b.values.size)
      h30F h30B h30Blk (by show fr3_0.stmt + 1 + 1 + 1 + 1 = 4; omega) rfl h30Pend rfl
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz])
  have h34_0 : fr3_4.env[0]? = some (some (.ref (.cell cSl []))) := by
    rw [h34Env, succ_setVal_env_ne hnd3.1.2.2.2.2.2.1, succ_setVal_env_ne hnd3.1.2.2.2.2.1,
      succ_setVal_env_ne hnd3.1.2.2.2.1, succ_setVal_env_ne hnd3.1.2.2.1]; exact h30_0
  have h34_1 : fr3_4.env[1]? = some (some (.int off)) := by
    rw [h34Env, succ_setVal_env_ne hnd3.2.1.2.2.2.2.1, succ_setVal_env_ne hnd3.2.1.2.2.2.1,
      succ_setVal_env_ne hnd3.2.1.2.2.1, succ_setVal_env_ne hnd3.2.1.2.1]; exact h30_1
  have h34_remF : fr3_4.env[vremF]? = some (some (.int ((len - off : Nat) : Int))) := by
    rw [h34Env]; exact succ_setVal_env_self (fr := fr3_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvremFLt)
  obtain ⟨heP, hmaP⟩ := mapM_args_1_ds (fr := fr3_4) haP h34_0
  subst heP
  have hptrB : (bodyOf P ptrN).isSome = true := by
    unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk Fe.Link2.sliceFieldLoadNOk at hptrOk
    simp only [Bool.and_eq_true] at hptrOk
    have hn := hptrOk.2; cases h : nBodyOf P ptrN <;> simp [h, bodyOf] at hn ⊢
  have hPtrRet := (memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 0) (val := .ptr (e.addr + baseOff)) (hv := .ptr e.block baseOff) (w := w)
    (rest := { fr3_4 with work := [], pending := some ⟨.define vptrN, #[]⟩ } :: rest)
    hptrOk (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcPtr).2
  have hN3_4 : Steps P (specHost regionLen creations) I ⟨fr3_4 :: rest⟩ s w
      ⟨(fr3_4.setVal vptrN (.ptr (e.addr + baseOff))).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨h34B ▸ hnf, by rw [h34B, h34Blk]; exact hnb3, by rw [h34St]; exact hSt3 4 _ rfl, h34W⟩
      hmaP hptrB (by rw [h34Sz]; exact hvptrNLt) h34Pend hPtrRet
  let fr3_5 := (fr3_4.setVal vptrN (.ptr (e.addr + baseOff))).succ
  obtain ⟨heW2, hmaW2⟩ := mapM_args_1_ds (fr := fr3_5) haW2 (by rw [succ_setVal_env_ne hnd3.2.1.2.2.2.2.2.1]; exact h34_1)
  subst heW2
  have hwtu2B : (bodyOf P wtuN2).isSome = true := by unfold wordToUsizeOk at hwtu2Ok; simp only [Bool.and_eq_true] at hwtu2Ok; cases h : bodyOf P wtuN2 <;> simp [h] at hwtu2Ok ⊢
  have hW2Ret := (wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr3_5 with work := [], pending := some ⟨.define voffN, #[]⟩ } :: rest)
    hwtu2Ok hoff hcW2).2
  have hN3_5 : Steps P (specHost regionLen creations) I ⟨fr3_5 :: rest⟩ s w
      ⟨(fr3_5.setVal voffN (.int off)).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1]? = _; rw [h34St]; exact hSt3 5 _ rfl, rfl⟩
      hmaW2 hwtu2B (by rw [succ_setVal_env_size, h34Sz]; exact hvoffNLt) h34Pend hW2Ret
  let fr3_6 := (fr3_5.setVal voffN (.int off)).succ
  obtain ⟨heO, hmaO⟩ := mapM_args_2_ds (fr := fr3_6) haO
    (by rw [succ_setVal_env_ne hnd3.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr3_4) (by rw [h34Sz]; exact hvptrNLt))
    (succ_setVal_env_self (fr := fr3_5) (by rw [succ_setVal_env_size, h34Sz]; exact hvoffNLt))
  subst heO
  have haddrMod : (e.addr + baseOff + off) % 2 ^ 256 = e.addr + baseOff + off := Nat.mod_eq_of_lt (by omega)
  have hN3_6 : Steps P (specHost regionLen creations) I ⟨fr3_6 :: rest⟩ s w
      ⟨(fr3_6.setVal vaddrN (.ptr (e.addr + baseOff + off))).succ :: rest⟩ s w := by
    have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (fr := fr3_6) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1 + 1]? = _; rw [h34St]; exact hSt3 6 _ rfl, rfl⟩
      hmaO hoffNOk hbasePtrLt hoff (by rw [succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvaddrNLt)
    rw [haddrMod] at h; exact h
  let fr3_7 := (fr3_6.setVal vaddrN (.ptr (e.addr + baseOff + off))).succ
  obtain ⟨heR, hmaR⟩ := mapM_args_2_ds (fr := fr3_7) haR
    (succ_setVal_env_self (fr := fr3_6) (by rw [succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvaddrNLt))
    (by rw [succ_setVal_env_ne hnd3.2.2.2.2.2.2.1.2.2.1, succ_setVal_env_ne hnd3.2.2.2.2.2.2.1.2.1, succ_setVal_env_ne hnd3.2.2.2.2.2.2.1.1]; exact h34_remF)
  subst heR
  have hN3_7 : Steps P (specHost regionLen creations) I ⟨fr3_7 :: rest⟩ s w
      ⟨(fr3_7.setVal vres (.int res)).succ :: rest⟩ s w := by
    have h := step_call_readPaddedWord_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (fr := fr3_7) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1 + 1 + 1]? = _; rw [h34St]; exact hSt3 7 _ rfl, rfl⟩
      hmaR hfnR hfkR hpsRSz hpsR0 hpsR1 hpR0Ptr hpR1Int hresRInt haddrLt hremLt hmemFit
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvresLt)
    have hresEq :
        (let bs := w.memory.readWithPadding (e.addr + baseOff + off) (min (len - off) 32)
         Fe.Sem.bytesNat (bs ++ ⟨Array.replicate (32 - bs.size) 0⟩)) = res := by
      simp only [res, memSliceWordAtVal, hge, ↓reduceIte]
    dsimp only at h
    rw [hresEq] at h
    exact h
  have hSt3End : nb3.statements[8]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
  have hN5to30 : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w ⟨fr3_0 :: rest⟩ s w := by
    rw [← hfr3_0Eq]; exact .step hBr2 (.step hN2_0 (.step hN2_1 (.single hG3)))
  have hN30to34 : Steps P (specHost regionLen creations) I ⟨fr3_0 :: rest⟩ s w ⟨fr3_4 :: rest⟩ s w := by
    rw [← hfr3_4Eq]; exact .step hN3_0 (.step hN3_1 (hN3_2.trans (.single hN3_3)))
  refine ⟨(fr3_7.setVal vres (.int res)).succ,
    hN5to30.trans (hN30to34.trans (hN3_4.trans (hN3_5.trans (hN3_6.trans hN3_7)))), ?_⟩
  exact atReturn_some_ds (blk := nb3) (rr := rr3)
    (by simp only [fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34B]; exact hnf)
    (by simp only [fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34B, h34Blk]; exact hnb3)
    (by simp only [fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34St]; exact hSt3End)
    htm3 rfl
    (by simp only [fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34Sess, fr3_4_raw, fr3_3, fr3_2, fr3_1,
      h30Sess, fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Sess])
    (by simp only [fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34Bor, fr3_4_raw, fr3_3, fr3_2, fr3_1,
      h30Bor, fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Bor])
    (by rw [hrr3V]; exact succ_setVal_env_self (fr := fr3_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvresLt))

theorem memSliceWordAt_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {objBlk baseOff len off cSl : Nat} {rest : List Frame}
    (hok : memSliceWordAtOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hfit : baseOff + len ≤ e.len)
    (hwr : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hoff : off < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr objBlk 0, .int 256 off] st o) :
    let res := memSliceWordAtVal w (e.addr + baseOff) len off
    o = .ret [.int 256 res] st ∧
    res < 2 ^ 256 ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cSl []), .int off] #[] rest s w
      (.int res) s w := by
  intro res
  obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
  have hmemLt := hrel.heap.memLt
  have hU256 : UInt256.size = 2 ^ 256 := rfl
  have hresLt : res < 2 ^ 256 := memSliceWordAtVal_lt (by omega)
  unfold memSliceWordAtOk at hok
  split at hok; swap; · cases hok
  rename_i vSl slS vOff b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hok
  obtain ⟨hsb, _, hvSlOff, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vLen lenU aSl0 vLt aOff0 aLen0 vGe aLt0 aGe0 bidZero bidInb hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest
  obtain ⟨haSl0, haOff0, haLen0, haLt0, haGe0, hnd1, hrest2⟩ := hrest
  subst aSl0 aOff0 aLen0 aLt0 aGe0
  split at hrest2; swap; · cases hrest2
  rename_i bZero bInb hbZero hbInb
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_assoc] at hrest2
  obtain ⟨hbZP, hbZB, hbZT, hbInbP, hbInbB, hrest3⟩ := hrest2
  split at hrest3; swap; · cases hrest3
  rename_i bidWork hbInbT
  split at hrest3; swap; · cases hrest3
  rename_i bWork hbWork
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
  obtain ⟨hbWorkP, hrest4⟩ := hrest3
  split at hrest4; swap; · cases hrest4
  rename_i vRem aLen1 aOff1 vRemU wtuU1 aRem vPtr ptrU aSl1 vOffU wtuU2 aOff2 vAddr aPtr aOffU vShort aRemU aShort bidShort bidFull hbWorkB hbWorkT
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hrest4
  obtain ⟨haLen1, haOff1, haRem, haSl1, haOff2, haPtr, haOffU, haRemU, haShort, hndW, hwtuEq, hbidSFNe, hrest5⟩ := hrest4
  subst aLen1 aOff1 aRem aSl1 aOff2 aPtr aOffU aRemU aShort wtuU2
  split at hrest5; swap; · cases hrest5
  rename_i bShort bFull hbShort hbFull
  simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hrest5
  obtain ⟨hbShP, hbFlP, hrest6⟩ := hrest5
  split at hrest6; swap; · cases hrest6
  rename_i vRaw aAddrS aRemS vBits aRemS2 vSh aBits vShifted aSh aRaw bidJS vFull aAddrF bidJF hbShB hbShT hbFlB hbFlT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest6
  obtain ⟨haAddrS, haRemS, haRemS2, haBits, haSh, haRaw, hndS, haAddrF, hbidJ, hrest7⟩ := hrest6
  subst aAddrS aRemS aRemS2 aBits aSh aRaw aAddrF bidJF
  split at hrest7; swap; · cases hrest7
  rename_i bJoin hbJoin
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest7
  obtain ⟨hbJoinB, hrest8⟩ := hrest7
  split at hrest8; swap; · cases hrest8
  rename_i vPhi r1 p1 r2 p2 rPhi hbJoinP hbJoinT
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] at hrest8
  obtain ⟨hrPhi, hphiMatch, hnbOk⟩ := hrest8
  subst rPhi
  split at hnbOk; swap; · cases hnbOk
  rename_i nb0 nb1 nb2 nb3 hnb0 hnb1 hnb2 hnb3
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnbOk
  obtain ⟨hp0, hp1, hp2, hp3, hnb0Ok⟩ := hnbOk
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vln csL lenN aL eL sid1 vl256 sc toTy sid2 vlf fl sid3 vof fo sid4 vcmp lc rc cnd0 t1 t2 hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hvlnLt, hvl256Lt, hvlfLt, hvofLt, hvcmpLt, hnd0, htuLn, htoTy, htu256, htuLf, htuOf,
    haL, hscV, hflV, hfoV, hlcV, hrcV, hcnd0V, ht1B, ht1A, ht2B, ht2A, hlenOk, hnb1Ok, hnb2Ok, hnb3Ok⟩ := hnb0Ok
  -- U side: entry block b1
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 := bindVals_two_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨oLen, hcLen, hbm2⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne hvSlOff.symm, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  have ⟨hoLen, hLenN⟩ := memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (val := .int len) (hv := .int 256 len) (w := w) (rest := [])
    hlenOk (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcLen
  subst hoLen
  obtain ⟨env1, hbv1, hbm3⟩ := hbm2
  have henv1 := bindVals_one_eq hbv1; subst henv1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd1
  obtain ⟨env2, hbv2, hbm4⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (off < len) then 1 else 0)]) (st1 := st) hbm3 (by
    simp only [stepInst, evalOp, env_get_ne (Ne.symm hnd1.2.1.1), Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, ↓reduceIte,
      beq_self_eq_true]; rfl)
  have henv2 := bindVals_one_eq hbv2; subst henv2
  obtain ⟨env3, hbv3, hbm5⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (len ≤ off) then 1 else 0)]) (st1 := st) hbm4 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
      ↓reduceIte]
    by_cases h : off < len <;> simp [h, show (len ≤ off) ↔ ¬(off < len) by omega])
  have henv3 := bindVals_one_eq hbv3; subst henv3
  have hbo1 := hbody_nil_eq hbm5; subst hbo1
  dsimp only at hres1
  have hblksBr := hblocks_br_next_ds (cond := decide (len ≤ off)) hb1T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hres1
  -- N side: entry block nb0
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv1Lt : 1 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody2 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ref (.cell cSl [])) (v1 := .int off) hbn hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell cSl [], rfl⟩)
  let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cSl []))).setVal 1 (.int off)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cSl []))) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int off)) := by simp [fr0, Frame.setVal, frame0, hv1Lt]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vln (.call csL lenN aL eL)⟩, ⟨sid1, .define vl256 (.scalarCast sc toTy)⟩,
        ⟨sid2, .define vlf (.forward fl)⟩, ⟨sid3, .define vof (.forward fo)⟩,
        ⟨sid4, .define vcmp (.binary (.comp .gtEq) lc rc)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  obtain ⟨heL, hmaL⟩ := mapM_args_1_ds (fr := fr0) haL hfr0_0
  subst heL
  have hlenB : (bodyOf P lenN).isSome = true := by
    unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk Fe.Link2.sliceFieldLoadNOk at hlenOk
    simp only [Bool.and_eq_true] at hlenOk
    have hn := hlenOk.2; cases h : nBodyOf P lenN <;> simp [h, bodyOf] at hn ⊢
  have hLenRet := (memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (val := .int len) (hv := .int 256 len) (w := w)
    (rest := { fr0 with work := [], pending := some ⟨.define vln, #[]⟩ } :: rest)
    hlenOk (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcLen).2
  have hN0_0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vln (.int len)).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
      hmaL hlenB (by simp [fr0, frame0, hvlnLt]) rfl hLenRet
  let fr0_1 := (fr0.setVal vln (.int len)).succ
  obtain ⟨viLn, tiLn, hviLn, htiLn, htkLn⟩ := isU256Val_spec htuLn
  have hN0_1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: rest⟩ s w
      ⟨(fr0_1.setVal vl256 (.int len)).succ :: rest⟩ s w :=
    step_define_scalarCast_u256 ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
      (by show isAnyIntVal P b sc.value = true; rw [hscV]; unfold isAnyIntVal; simp [hviLn, htiLn, htkLn])
      htoTy
      (by rw [hscV]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvlnLt]))
      (by omega) (by simp [fr0_1, fr0, frame0, hvl256Lt])
  let fr0_2 := (fr0_1.setVal vl256 (.int len)).succ
  have hN0_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hflV]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hvl256Lt]))
    (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt])
  let fr0_3 := (fr0_2.setVal vlf (.int len)).succ
  have hN0_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_3) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
    (by rw [hfoV, succ_setVal_env_ne hnd0.2.1.2.2.1, succ_setVal_env_ne hnd0.2.1.2.1, succ_setVal_env_ne hnd0.2.1.1]; exact hfr0_1)
    (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvofLt])
  let fr0_4 := (fr0_3.setVal vof (.int off)).succ
  have hN0_4 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_4) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 4 _ rfl, rfl⟩
    (by rw [hlcV]; exact succ_setVal_env_self (fr := fr0_3) (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvofLt]))
    (by rw [hrcV, succ_setVal_env_ne hnd0.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt]))
    (by show isU256Val P b lc.value = true; rw [hlcV]; exact htuOf)
    (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hvcmpLt])
  have hcmpGe : Fe.Sem.IntTy.compare .gtEq (off : Int) (len : Int) = decide (len ≤ off) := by
    simp [Fe.Sem.IntTy.compare]
  rw [hcmpGe] at hN0_4
  let fr0_5_raw := (fr0_4.setVal vcmp (.bool (decide (len ≤ off)))).succ
  obtain ⟨fr0_5, hfr0_5Eq, h05F, h05B, h05Blk, h05St, h05W, h05Pend, _, h05Sz, h05Env, h05Sess, h05Bor, _⟩ :=
    frame_seal_ds (fr := fr0_5_raw) (f := gN) (b := b) (blk := 0) (st := 5) (rs := fr0_5_raw.roots) (n := b.values.size)
      rfl rfl hbEnt rfl rfl rfl rfl (by simp [fr0_5_raw, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0])
  have h05_0 : fr0_5.env[0]? = some (some (.ref (.cell cSl []))) := by
    rw [h05Env, succ_setVal_env_ne hnd0.1.2.2.2.2.2, succ_setVal_env_ne hnd0.1.2.2.2.2.1,
      succ_setVal_env_ne hnd0.1.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.1, succ_setVal_env_ne hnd0.1.2.1]
    exact hfr0_0
  have h05_1 : fr0_5.env[1]? = some (some (.int off)) := by
    rw [h05Env, succ_setVal_env_ne hnd0.2.1.2.2.2.2, succ_setVal_env_ne hnd0.2.1.2.2.2.1,
      succ_setVal_env_ne hnd0.2.1.2.2.1, succ_setVal_env_ne hnd0.2.1.2.1, succ_setVal_env_ne hnd0.2.1.1]
    exact hfr0_1
  have h05_lf : fr0_5.env[vlf]? = some (some (.int len)) := by
    rw [h05Env, succ_setVal_env_ne hnd0.2.2.2.2.1.2, succ_setVal_env_ne hnd0.2.2.2.2.1.1]
    exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt])
  have h05_cmp : fr0_5.env[vcmp]? = some (some (.bool (decide (len ≤ off)))) := by
    rw [h05Env]; exact succ_setVal_env_self (fr := fr0_4) (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hvcmpLt])
  have hSt0End : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hN0to5 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_5 :: rest⟩ s w := by
    rw [← hfr0_5Eq]; exact hN0_0.trans (.step hN0_1 (.step hN0_2 (.step hN0_3 (.single hN0_4))))
  -- Case split on len ≤ off
  by_cases hge : len ≤ off
  · -- Out of bounds: returns 0
    have hres0 : res = 0 := by simp [res, memSliceWordAtVal, hge]
    rw [hres0]
    simp only [decide_eq_true hge, ↓reduceIte] at hblksBr h05_cmp
    obtain ⟨boZ, hbmZ, hresZ⟩ := hblocks_step_body hbZero hbZP hblksBr
    rw [hbZB] at hbmZ; have hboZ := hbody_nil_eq hbmZ; subst hboZ
    have hoRet : o = .ret [.int 256 0] st := hblocks_ret_vals_ds hbZT (by simp [evalOp]) hresZ
    split at hnb1Ok; swap; · cases hnb1Ok
    rename_i sidZ vz cz rz hss1 htm1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb1Ok
    obtain ⟨hvzLt, hcz, hrzV⟩ := hnb1Ok
    have hBr1 : StepTo P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w
        ⟨{ fr0_5 with block := 1, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_5) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := t1) (tF := t2) (cond := true)
        (rest := rest) (s := s) (w := w)
        (h05B ▸ hnf) (by rw [h05B, h05Blk]; exact hnb0) (by rw [h05St]; exact hSt0End) h05W htm0
        (by rw [hcnd0V]; exact h05_cmp) (by simp [h05B, ht1B, hnb1]) hp1 (by simp [ht1A])
      simpa [ht1B] using h
    let fr1_0 : Frame := { fr0_5 with block := 1, stmt := 0, work := [] }
    have hN1_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_0) (rest := rest) (s := s) (w := w)
      ⟨h05B ▸ hnf, by show fr0_5.body.blocks[1]? = _; rw [h05B]; exact hnb1, by rw [← Array.getElem?_toList, hss1]; rfl, rfl⟩
      (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcz) (by rw [h05Sz]; exact hvzLt)
    refine ⟨hoRet, by decide, fr0, s, w, (fr1_0.setVal vz (.int 0)).succ, hEnt,
      hN0to5.trans (.step hBr1 (.single hN1_0)),
      atReturn_some_ds (blk := nb1) (rr := rz) (h05B ▸ hnf) (by show fr0_5.body.blocks[1]? = _; rw [h05B]; exact hnb1)
        (by rw [← Array.getElem?_toList, hss1]; rfl) htm1 rfl (by show fr0_5.sessions = #[]; rw [h05Sess]; rfl) (by show fr0_5.borrows = #[]; rw [h05Bor]; rfl)
        (by rw [hrzV]; exact succ_setVal_env_self (fr := fr1_0) (by rw [h05Sz]; exact hvzLt))⟩
  · -- In bounds (off < len): U computes rem = len - off, ptr + off, branches rem < 32 vs rem ≥ 32
    have hltOff : off < len := by omega
    have hremLt : len - off < 2 ^ 256 := by omega
    simp only [decide_eq_false hge] at hblksBr h05_cmp
    obtain ⟨boInb, hbmInb, hresInb⟩ := hblocks_step_body hbInb hbInbP hblksBr
    rw [hbInbB] at hbmInb; have hboInb := hbody_nil_eq hbmInb; subst hboInb
    dsimp only at hresInb
    have hblksWork := hblocks_jump_next_ds hbInbT hresInb
    obtain ⟨boWork, hbmWork, hresWork⟩ := hblocks_step_body hbWork hbWorkP hblksWork
    rw [hbWorkB] at hbmWork
    let envBase : HEnv := ((((({} : HEnv).insert vSl (.ptr objBlk 0)).insert vOff (.int 256 off)).insert vLen (.int 256 len)).insert
      vLt (.int 1 (if decide (off < len) then 1 else 0))).insert vGe (.int 1 (if false = true then 1 else 0))
    have hEvLen3 : evalOp envBase (.var vLen) = some (.int 256 len) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.2.2.1.2), env_get_ne (Ne.symm hnd1.2.2.1.1), Std.TreeMap.getElem?_insert_self]
    have hEvOff3 : evalOp envBase (.var vOff) = some (.int 256 off) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.2.1.2.2), env_get_ne (Ne.symm hnd1.2.1.2.1), env_get_ne (Ne.symm hnd1.2.1.1), Std.TreeMap.getElem?_insert_self]
    have hEvSl3 : evalOp envBase (.var vSl) = some (.ptr objBlk 0) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.1.2.2.2), env_get_ne (Ne.symm hnd1.1.2.2.1), env_get_ne (Ne.symm hnd1.1.2.1), env_get_ne (Ne.symm hnd1.1.1), Std.TreeMap.getElem?_insert_self]
    have hsubInt : (((len : Int) - (off : Int)) % (2 ^ 256 : Int)).toNat = len - off := by omega
    obtain ⟨envW1, hbvW1, hbmW2⟩ := hbody_step_ok_ds (vals := [.int 256 (len - off)]) (st1 := st) hbmWork (by
      show stepInst S.ctx I envBase st _ = _
      simp only [stepInst, hEvLen3, hEvOff3, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
        Fe.Sonatina.wrap, hsubInt, ↓reduceIte]; rfl)
    have henvW1 := bindVals_one_eq hbvW1; subst henvW1
    -- Unpack nb2 and nb3 ONCE in memSliceWordAt_sound!
    split at hnb2Ok; swap; · cases hnb2Ok
    rename_i sid2_0 vu cu sid2_1 vuf fu t3 hss2 htm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2Ok
    obtain ⟨hvuLt, hvufLt, hnd2, hcu, hfuV, ht3B, ht3A⟩ := hnb2Ok
    split at hnb3Ok; swap; · cases hnb3Ok
    rename_i sid3_0 vo1 fo1 sid3_1 vsub ls rs sid3_2 vrem csW1 wtuN1 aW1 eW1 sid3_3 vremF fRem
      sid3_4 vptrN csP ptrN aP eP sid3_5 voffN csW2 wtuN2 aW2 eW2 sid3_6 vaddrN csO offN aO eO
      sid3_7 vres csR rpwN aR eR rr3 hss3 htm3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb3Ok
    obtain ⟨hvo1Lt, hvsubLt, hvremLt, hvremFLt, hvptrNLt, hvoffNLt, hvaddrNLt, hvresLt, hnd3,
      _, _, hfo1V, hlsV, hrsV, haW1, hfRemV, haP, haW2, hoffNOk, haO, hrpw, haR, hrr3V,
      hptrOk, hwtu1Ok, hwtu2Ok⟩ := hnb3Ok
    cases hfnR : P.funcs[rpwN]? with | none => simp [hfnR] at hrpw | some fnR =>
    simp only [hfnR] at hrpw
    cases hfkR : fnR.kind with | intrinsic ikR psR resR tyArgsR => _ | _ => simp [hfkR] at hrpw
    simp only [hfkR] at hrpw
    cases ikR with | builtin biR => _ | _ => simp at hrpw
    cases biR with | ReadPaddedWord => _ | _ => simp at hrpw
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hrpw
    obtain ⟨hpsRSz, hpsR0, hpsR1, hpR0Ptr, hpR1Int, hresRInt⟩ := hrpw
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndW
    obtain ⟨oW1, hcW1, hbmW3⟩ := hbody_call_out_ds (vs := [.int 256 (len - off)]) hbmW2 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoW1, _⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hwtu1Ok hremLt hcW1
    subst hoW1
    obtain ⟨envW2, hbvW2, hbmW4⟩ := hbmW3
    have henvW2 := bindVals_one_eq hbvW2; subst henvW2
    obtain ⟨oPtr, hcPtr, hbmW5⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0]) hbmW4 (by
      show ([Fe.Sonatina.Operand.var vSl].mapM (evalOp ((envBase.insert vRem _).insert vRemU _))) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndW.1.2.2.1), env_get_ne (Ne.symm hndW.1.2.1),
        show envBase[vSl]? = some (.ptr objBlk 0) from hEvSl3, pure_bind]; rfl)
    have ⟨hoPtr, _⟩ := memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
      (idx := 0) (val := .ptr (e.addr + baseOff)) (hv := .ptr e.block baseOff) (w := w) (rest := [])
      hptrOk (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcPtr
    subst hoPtr
    obtain ⟨envW3, hbvW3, hbmW6⟩ := hbmW5
    have henvW3 := bindVals_one_eq hbvW3; subst henvW3
    obtain ⟨oW2, hcW2, hbmW7⟩ := hbody_call_out_ds (vs := [.int 256 off]) hbmW6 (by
      show ([Fe.Sonatina.Operand.var vOff].mapM (evalOp (((envBase.insert vRem _).insert vRemU _).insert vPtr _))) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndW.2.1.2.2.1), env_get_ne (Ne.symm hndW.2.1.2.1),
        env_get_ne (Ne.symm hndW.2.1.1), show envBase[vOff]? = some (.int 256 off) from hEvOff3, pure_bind]; rfl)
    have ⟨hoW2, _⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hwtu2Ok hoff hcW2
    subst hoW2
    obtain ⟨envW4, hbvW4, hbmW8⟩ := hbmW7
    have henvW4 := bindVals_one_eq hbvW4; subst henvW4
    let envW4s : HEnv := (((envBase.insert vRem (.int 256 (len - off))).insert vRemU (.int 256 (len - off))).insert vPtr (.ptr e.block baseOff)).insert vOffU (.int 256 off)
    have haddPtr : stepInst S.ctx I envW4s st (.base (.bin .add (.var vPtr) (.var vOffU))) =
        .ok [.ptr e.block (baseOff + off)] st := by
      have hboLt : baseOff + off < 2 ^ 256 := by omega
      simp only [envW4s, stepInst, evalOp, env_get_ne (Ne.symm hndW.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin, Nat.mod_eq_of_lt hboLt,
        Option.getD_some, ↓reduceIte]; rfl
    have hbmW8' : ExecBody S I envW4s
        [⟨[(vAddr, .int 256)], .base (.bin .add (.var vPtr) (.var vOffU))⟩,
         ⟨[(vShort, .int 1)], .base (.cmp .lt (.var vRemU) (.imm 256 32))⟩] st boWork := hbmW8
    obtain ⟨envW5, hbvW5, hbmW9⟩ := hbody_step_ok_ds hbmW8' haddPtr
    have henvW5 := bindVals_one_eq hbvW5; subst henvW5
    obtain ⟨envW6, hbvW6, hbmW10⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (len - off < 32) then 1 else 0)]) (st1 := st) hbmW9 (by
      simp only [envW4s, stepInst, evalOp, env_get_ne (Ne.symm hndW.2.2.2.1.2.2.1),
        env_get_ne (Ne.symm hndW.2.2.2.1.2.1), env_get_ne (Ne.symm hndW.2.2.2.1.1),
        Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval,
        ↓reduceIte, beq_self_eq_true]; rfl)
    have henvW6 := bindVals_one_eq hbvW6; subst henvW6
    have hboWork := hbody_nil_eq hbmW10; subst hboWork
    dsimp only at hresWork
    have hblksSF := hblocks_br_next_ds (cond := decide (len - off < 32)) hbWorkT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hresWork
    have hEvAddr6 : ∀ bVal, evalOp ((envW4s.insert vAddr (.ptr e.block (baseOff + off))).insert vShort bVal) (.var vAddr) = some (.ptr e.block (baseOff + off)) := by
      intro bVal; simp only [evalOp, env_get_ne (Ne.symm hndW.2.2.2.2.2.2.1), Std.TreeMap.getElem?_insert_self]
    have hEvRemU6 : ∀ bVal, evalOp ((envW4s.insert vAddr (.ptr e.block (baseOff + off))).insert vShort bVal) (.var vRemU) = some (.int 256 (len - off)) := by
      intro bVal; simp only [envW4s, evalOp, env_get_ne (Ne.symm hndW.2.2.2.1.2.2.2),
        env_get_ne (Ne.symm hndW.2.2.2.1.2.2.1), env_get_ne (Ne.symm hndW.2.2.2.1.2.1),
        env_get_ne (Ne.symm hndW.2.2.2.1.1), Std.TreeMap.getElem?_insert_self]
    -- Compute U return value in both rem < 32 and rem ≥ 32 cases -> equals res!
    have hoRet : o = .ret [.int 256 res] st :=
      memSliceWordAt_u_tail hrel he hfit hwr hge
        (hEvAddr6 (.int 1 (if decide (len - off < 32) then 1 else 0)))
        (hEvRemU6 (.int 1 (if decide (len - off < 32) then 1 else 0)))
        hbShort hbFull hbShP hbFlP hbShB hbShT hbFlB hbFlT hndS hbidSFNe
        hbJoin hbJoinB hbJoinP hbJoinT hphiMatch hblksSF
    -- N side: branch -> nb2 -> goto nb3 -> ReadPaddedWord -> res!
    obtain ⟨fr', hN5toEnd, hAtRet⟩ := memSliceWordAt_n_inbounds (regionLen := regionLen) (creations := creations)
      hnf hnb0 hnb2 hnb3 hp2 hp3 hSt0End htm0 hcnd0V ht2B ht2A htuLf
      h05F h05B h05Blk h05St h05W h05Pend h05Sz h05Sess h05Bor h05_0 h05_1 h05_lf h05_cmp
      hobj hwr0 hld0 hcSl hmemHi hmemLt hfit hbaseOff hoff hge hcW1 hcPtr hcW2
      hss2 htm2 hvuLt hvufLt hnd2 hcu hfuV ht3B ht3A
      hss3 htm3 hvo1Lt hvsubLt hvremLt hvremFLt hvptrNLt hvoffNLt hvaddrNLt hvresLt hnd3
      hfo1V hlsV hrsV haW1 hfRemV haP haW2 hoffNOk haO
      hfnR hfkR hpsRSz hpsR0 hpsR1 hpR0Ptr hpR1Int hresRInt haR hrr3V hptrOk hwtu1Ok hwtu2Ok
    exact ⟨hoRet, hresLt, fr0, s, w, fr', hEnt, hN0to5.trans hN5toEnd, hAtRet⟩

/-- Exact payload word value computed by `weth9::sol_string::payload_word(slice, off)`. -/
def payloadWordVal (w : World) (addr len off : Nat) : Nat :=
  if len ≤ off then 0
  else solStringLeadingBytes (memSliceWordAtVal w addr len off) (len - off)

theorem payloadWord_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {objBlk baseOff len off cSl : Nat} {rest : List Frame}
    (hok : payloadWordOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hfit : baseOff + len ≤ e.len)
    (hwr : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hoff : off < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr objBlk 0, .int 256 off] st o) :
    let res := payloadWordVal w (e.addr + baseOff) len off
    o = .ret [.int 256 res] st ∧
    res < 2 ^ 256 ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cSl []), .int off] #[] rest s w
      (.int res) s w := by
  intro res
  obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
  have hmemLt := hrel.heap.memLt
  have hU256 : UInt256.size = 2 ^ 256 := rfl
  unfold payloadWordOk at hok
  split at hok; swap; · cases hok
  rename_i vSl slS vOff b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hok
  obtain ⟨hsb, _, hvSlOff, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vLen lenU aSl0 vLt aOff0 aLen0 vGe aLt0 aGe0 bidZero bidInb hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest
  obtain ⟨haSl0, haOff0, haLen0, haLt0, haGe0, hnd1, hrest2⟩ := hrest
  subst aSl0 aOff0 aLen0 aLt0 aGe0
  split at hrest2; swap; · cases hrest2
  rename_i bZero bInb hbZero hbInb
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_assoc] at hrest2
  obtain ⟨hbZP, hbZB, hbZT, hbInbP, hbInbB, hrest3⟩ := hrest2
  split at hrest3; swap; · cases hrest3
  rename_i bidWork hbInbT
  split at hrest3; swap; · cases hrest3
  rename_i bWork hbWork
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
  obtain ⟨hbWorkP, hrest4⟩ := hrest3
  split at hrest4; swap; · cases hrest4
  rename_i vWord waU aSl1 aOff1 vRem aLen1 aOff2 vLead lbU aWord aRem rLead hbWorkB hbWorkT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest4
  obtain ⟨haSl1, haOff1, haLen1, haOff2, haWord, haRem, hrLead, hndW, hnbOk⟩ := hrest4
  subst aSl1 aOff1 aLen1 aOff2 aWord aRem rLead
  split at hnbOk; swap; · cases hnbOk
  rename_i nb0 nb1 nb2 nb3 hnb0 hnb1 hnb2 hnb3
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnbOk
  obtain ⟨hp0, hp1, hp2, hp3, hnb0Ok⟩ := hnbOk
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vln csL lenN aL eL sid1 vl256 sc toTy sid2 vlf fl sid3 vof fo sid4 vcmp lc rc cnd0 t1 t2 hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hvlnLt, hvl256Lt, hvlfLt, hvofLt, hvcmpLt, hnd0, htuLn, htoTy, htu256, htuLf, htuOf,
    haL, hscV, hflV, hfoV, hlcV, hrcV, hcnd0V, ht1B, ht1A, ht2B, ht2A, hlenOk, hnb1Ok, hnb2Ok, hnb3Ok⟩ := hnb0Ok
  -- U entry block
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 := bindVals_two_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨oLen, hcLen, hbm2⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne hvSlOff.symm, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  have ⟨hoLen, _⟩ := memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (val := .int len) (hv := .int 256 len) (w := w) (rest := [])
    hlenOk (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcLen
  subst hoLen
  obtain ⟨env1, hbv1, hbm3⟩ := hbm2
  have henv1 := bindVals_one_eq hbv1; subst henv1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd1
  obtain ⟨env2, hbv2, hbm4⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (off < len) then 1 else 0)]) (st1 := st) hbm3 (by
    simp only [stepInst, evalOp, env_get_ne (Ne.symm hnd1.2.1.1), Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, ↓reduceIte,
      beq_self_eq_true]; rfl)
  have henv2 := bindVals_one_eq hbv2; subst henv2
  obtain ⟨env3, hbv3, hbm5⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (len ≤ off) then 1 else 0)]) (st1 := st) hbm4 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
      ↓reduceIte]
    by_cases h : off < len <;> simp [h, show (len ≤ off) ↔ ¬(off < len) by omega])
  have henv3 := bindVals_one_eq hbv3; subst henv3
  have hbo1 := hbody_nil_eq hbm5; subst hbo1
  dsimp only at hres1
  have hblksBr := hblocks_br_next_ds (cond := decide (len ≤ off)) hb1T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hres1
  -- N entry block
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv1Lt : 1 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody2 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ref (.cell cSl [])) (v1 := .int off) hbn hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell cSl [], rfl⟩)
  let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cSl []))).setVal 1 (.int off)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cSl []))) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int off)) := by simp [fr0, Frame.setVal, frame0, hv1Lt]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vln (.call csL lenN aL eL)⟩, ⟨sid1, .define vl256 (.scalarCast sc toTy)⟩,
        ⟨sid2, .define vlf (.forward fl)⟩, ⟨sid3, .define vof (.forward fo)⟩,
        ⟨sid4, .define vcmp (.binary (.comp .gtEq) lc rc)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  obtain ⟨heL, hmaL⟩ := mapM_args_1_ds (fr := fr0) haL hfr0_0
  subst heL
  have hlenB : (bodyOf P lenN).isSome = true := by
    unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk Fe.Link2.sliceFieldLoadNOk at hlenOk
    simp only [Bool.and_eq_true] at hlenOk
    have hn := hlenOk.2; cases h : nBodyOf P lenN <;> simp [h, bodyOf] at hn ⊢
  have hLenRet := (memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (val := .int len) (hv := .int 256 len) (w := w)
    (rest := { fr0 with work := [], pending := some ⟨.define vln, #[]⟩ } :: rest)
    hlenOk (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcSl rfl hcLen).2
  have hN0_0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vln (.int len)).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
      hmaL hlenB (by simp [fr0, frame0, hvlnLt]) rfl hLenRet
  let fr0_1 := (fr0.setVal vln (.int len)).succ
  obtain ⟨viLn, tiLn, hviLn, htiLn, htkLn⟩ := isU256Val_spec htuLn
  have hN0_1 : StepTo P (specHost regionLen creations) I ⟨fr0_1 :: rest⟩ s w
      ⟨(fr0_1.setVal vl256 (.int len)).succ :: rest⟩ s w :=
    step_define_scalarCast_u256 ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
      (by show isAnyIntVal P b sc.value = true; rw [hscV]; unfold isAnyIntVal; simp [hviLn, htiLn, htkLn])
      htoTy
      (by rw [hscV]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvlnLt]))
      (by omega) (by simp [fr0_1, fr0, frame0, hvl256Lt])
  let fr0_2 := (fr0_1.setVal vl256 (.int len)).succ
  have hN0_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hflV]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hvl256Lt]))
    (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt])
  let fr0_3 := (fr0_2.setVal vlf (.int len)).succ
  have hN0_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_3) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
    (by rw [hfoV, succ_setVal_env_ne hnd0.2.1.2.2.1, succ_setVal_env_ne hnd0.2.1.2.1, succ_setVal_env_ne hnd0.2.1.1]; exact hfr0_1)
    (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvofLt])
  let fr0_4 := (fr0_3.setVal vof (.int off)).succ
  have hN0_4 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_4) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 4 _ rfl, rfl⟩
    (by rw [hlcV]; exact succ_setVal_env_self (fr := fr0_3) (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvofLt]))
    (by rw [hrcV, succ_setVal_env_ne hnd0.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt]))
    (by show isU256Val P b lc.value = true; rw [hlcV]; exact htuOf)
    (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hvcmpLt])
  have hcmpGe : Fe.Sem.IntTy.compare .gtEq (off : Int) (len : Int) = decide (len ≤ off) := by
    simp [Fe.Sem.IntTy.compare]
  rw [hcmpGe] at hN0_4
  let fr0_5_raw := (fr0_4.setVal vcmp (.bool (decide (len ≤ off)))).succ
  obtain ⟨fr0_5, hfr0_5Eq, h05F, h05B, h05Blk, h05St, h05W, h05Pend, _, h05Sz, h05Env, h05Sess, h05Bor, _⟩ :=
    frame_seal_ds (fr := fr0_5_raw) (f := gN) (b := b) (blk := 0) (st := 5) (rs := fr0_5_raw.roots) (n := b.values.size)
      rfl rfl hbEnt rfl rfl rfl rfl (by simp [fr0_5_raw, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0])
  have h05_0 : fr0_5.env[0]? = some (some (.ref (.cell cSl []))) := by
    rw [h05Env, succ_setVal_env_ne hnd0.1.2.2.2.2.2, succ_setVal_env_ne hnd0.1.2.2.2.2.1,
      succ_setVal_env_ne hnd0.1.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.1, succ_setVal_env_ne hnd0.1.2.1]; exact hfr0_0
  have h05_1 : fr0_5.env[1]? = some (some (.int off)) := by
    rw [h05Env, succ_setVal_env_ne hnd0.2.1.2.2.2.2, succ_setVal_env_ne hnd0.2.1.2.2.2.1,
      succ_setVal_env_ne hnd0.2.1.2.2.1, succ_setVal_env_ne hnd0.2.1.2.1, succ_setVal_env_ne hnd0.2.1.1]; exact hfr0_1
  have h05_lf : fr0_5.env[vlf]? = some (some (.int len)) := by
    rw [h05Env, succ_setVal_env_ne hnd0.2.2.2.2.1.2, succ_setVal_env_ne hnd0.2.2.2.2.1.1]
    exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvlfLt])
  have h05_cmp : fr0_5.env[vcmp]? = some (some (.bool (decide (len ≤ off)))) := by
    rw [h05Env]; exact succ_setVal_env_self (fr := fr0_4) (by simp [fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0, hvcmpLt])
  have hSt0End : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hN0to5 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_5 :: rest⟩ s w := by
    rw [← hfr0_5Eq]; exact hN0_0.trans (.step hN0_1 (.step hN0_2 (.step hN0_3 (.single hN0_4))))
  by_cases hge : len ≤ off
  · have hres0 : res = 0 := by simp [res, payloadWordVal, hge]
    rw [hres0]
    simp only [decide_eq_true hge, ↓reduceIte] at hblksBr h05_cmp
    obtain ⟨boZ, hbmZ, hresZ⟩ := hblocks_step_body hbZero hbZP hblksBr
    rw [hbZB] at hbmZ; have hboZ := hbody_nil_eq hbmZ; subst hboZ
    have hoRet : o = .ret [.int 256 0] st := hblocks_ret_vals_ds hbZT (by simp [evalOp]) hresZ
    split at hnb1Ok; swap; · cases hnb1Ok
    rename_i sidZ vz cz rz hss1 htm1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb1Ok
    obtain ⟨hvzLt, hcz, hrzV⟩ := hnb1Ok
    have hBr1 : StepTo P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w
        ⟨{ fr0_5 with block := 1, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_5) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := t1) (tF := t2) (cond := true)
        (rest := rest) (s := s) (w := w)
        (h05B ▸ hnf) (by rw [h05B, h05Blk]; exact hnb0) (by rw [h05St]; exact hSt0End) h05W htm0
        (by rw [hcnd0V]; exact h05_cmp) (by simp [h05B, ht1B, hnb1]) hp1 (by simp [ht1A])
      simpa [ht1B] using h
    let fr1_0 : Frame := { fr0_5 with block := 1, stmt := 0, work := [] }
    have hN1_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_0) (rest := rest) (s := s) (w := w)
      ⟨h05B ▸ hnf, by show fr0_5.body.blocks[1]? = _; rw [h05B]; exact hnb1, by rw [← Array.getElem?_toList, hss1]; rfl, rfl⟩
      (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcz) (by rw [h05Sz]; exact hvzLt)
    refine ⟨hoRet, by decide, fr0, s, w, (fr1_0.setVal vz (.int 0)).succ, hEnt,
      hN0to5.trans (.step hBr1 (.single hN1_0)),
      atReturn_some_ds (blk := nb1) (rr := rz) (h05B ▸ hnf) (by show fr0_5.body.blocks[1]? = _; rw [h05B]; exact hnb1)
        (by rw [← Array.getElem?_toList, hss1]; rfl) htm1 rfl (by show fr0_5.sessions = #[]; rw [h05Sess]; rfl) (by show fr0_5.borrows = #[]; rw [h05Bor]; rfl)
        (by rw [hrzV]; exact succ_setVal_env_self (fr := fr1_0) (by rw [h05Sz]; exact hvzLt))⟩
  · have hresInb : res = solStringLeadingBytes (memSliceWordAtVal w (e.addr + baseOff) len off) (len - off) := by
      simp [res, payloadWordVal, hge]
    rw [hresInb]
    simp only [decide_eq_false hge] at hblksBr h05_cmp
    obtain ⟨boInb, hbmInb, hresInb⟩ := hblocks_step_body hbInb hbInbP hblksBr
    rw [hbInbB] at hbmInb; have hboInb := hbody_nil_eq hbmInb; subst hboInb
    dsimp only at hresInb
    have hblksWork := hblocks_jump_next_ds hbInbT hresInb
    obtain ⟨boWork, hbmWork, hresWork⟩ := hblocks_step_body hbWork hbWorkP hblksWork
    rw [hbWorkB] at hbmWork
    split at hnb3Ok; swap; · cases hnb3Ok
    rename_i sid3_0 vwa csWa waN aWa eWa sid3_1 vof2 fo2 sid3_2 vsub ls rs sid3_3 vlb csLb lbN aLb eLb rr3 hss3 htm3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb3Ok
    obtain ⟨hvwaLt, hvof2Lt, hvsubLt, hvlbLt, hnd3, _, _, haWa, hfo2V, hlsV, hrsV, haLb, hrr3V, hwaOk, hlbOk⟩ := hnb3Ok
    let envBase : HEnv := ((((({} : HEnv).insert vSl (.ptr objBlk 0)).insert vOff (.int 256 off)).insert vLen (.int 256 len)).insert
      vLt (.int 1 (if decide (off < len) then 1 else 0))).insert vGe (.int 1 (if false = true then 1 else 0))
    have hEvLen3 : evalOp envBase (.var vLen) = some (.int 256 len) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.2.2.1.2), env_get_ne (Ne.symm hnd1.2.2.1.1), Std.TreeMap.getElem?_insert_self]
    have hEvOff3 : evalOp envBase (.var vOff) = some (.int 256 off) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.2.1.2.2), env_get_ne (Ne.symm hnd1.2.1.2.1), env_get_ne (Ne.symm hnd1.2.1.1), Std.TreeMap.getElem?_insert_self]
    have hEvSl3 : evalOp envBase (.var vSl) = some (.ptr objBlk 0) := by
      simp only [envBase, evalOp, env_get_ne (Ne.symm hnd1.1.2.2.2), env_get_ne (Ne.symm hnd1.1.2.2.1), env_get_ne (Ne.symm hnd1.1.2.1), env_get_ne (Ne.symm hnd1.1.1), Std.TreeMap.getElem?_insert_self]
    obtain ⟨oWa, hcWa, hbmW2⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0, .int 256 off]) hbmWork (by
      show ([Fe.Sonatina.Operand.var vSl, .var vOff].mapM (evalOp envBase)) = _
      simp only [List.mapM_cons, List.mapM_nil, hEvSl3, hEvOff3, pure_bind]; rfl)
    have ⟨hoWa, hwaLt, _⟩ := memSliceWordAt_sound (regionLen := regionLen) (creations := creations) (I := I)
      (rest := []) hwaOk hrel he hobj hwr0 hwr1 hld0 hld1 hcSl hfit hwr hbaseOff hoff hcWa
    subst hoWa
    obtain ⟨envW1, hbvW1, hbmW3⟩ := hbmW2
    have henvW1 := bindVals_one_eq hbvW1; subst henvW1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndW
    have hsubInt : (((len : Int) - (off : Int)) % (2 ^ 256 : Int)).toNat = len - off := by omega
    obtain ⟨envW2, hbvW2, hbmW4⟩ := hbody_step_ok_ds (vals := [.int 256 (len - off)]) (st1 := st) hbmW3 (by
      show stepInst S.ctx I (envBase.insert vWord _) st _ = _
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndW.2.2.1.1), env_get_ne (Ne.symm hndW.2.1.2.1),
        show envBase[vLen]? = some (.int 256 len) from hEvLen3, show envBase[vOff]? = some (.int 256 off) from hEvOff3,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hsubInt,
        ↓reduceIte]; rfl)
    have henvW2 := bindVals_one_eq hbvW2; subst henvW2
    obtain ⟨oLb, hcLb, hbmW5⟩ := hbody_call_out_ds (vs := [.int 256 (memSliceWordAtVal w (e.addr + baseOff) len off), .int 256 (len - off)]) hbmW4 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndW.2.2.2.1), Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoLb, hlbLt, _⟩ := leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hlbOk hwaLt (by omega) hcLb
    subst hoLb
    obtain ⟨envW3, hbvW3, hbmW6⟩ := hbmW5
    have henvW3 := bindVals_one_eq hbvW3; subst henvW3
    have hboWork := hbody_nil_eq hbmW6; subst hboWork
    dsimp only at hresWork
    have hoRet : o = .ret [.int 256 (solStringLeadingBytes (memSliceWordAtVal w (e.addr + baseOff) len off) (len - off))] st :=
      hblocks_ret_vals_ds hbWorkT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresWork
    -- N side: nb2 -> nb3
    split at hnb2Ok; swap; · cases hnb2Ok
    rename_i sid2_0 vu cu sid2_1 vuf fu t3 hss2 htm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2Ok
    obtain ⟨hvuLt, hvufLt, hnd2, hcu, hfuV, ht3B, ht3A⟩ := hnb2Ok
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd2
    have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w
        ⟨{ fr0_5 with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_5) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := t1) (tF := t2) (cond := false)
        (rest := rest) (s := s) (w := w)
        (h05B ▸ hnf) (by rw [h05B, h05Blk]; exact hnb0) (by rw [h05St]; exact hSt0End) h05W htm0
        (by rw [hcnd0V]; exact h05_cmp) (by simp [h05B, ht2B, hnb2]) hp2 (by simp [ht2A])
      simpa [ht2B] using h
    let fr2_0 : Frame := { fr0_5 with block := 2, stmt := 0, work := [] }
    have hN2_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_0) (rest := rest) (s := s) (w := w)
      ⟨h05B ▸ hnf, by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2, by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
      hcu (by rw [h05Sz]; exact hvuLt)
    let fr2_1 := (fr2_0.setVal vu unitValue).succ
    have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_1) (rest := rest) (s := s) (w := w)
      ⟨h05B ▸ hnf, by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2, by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
      (by rw [hfuV]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h05Sz]; exact hvuLt))
      (by rw [succ_setVal_env_size, h05Sz]; exact hvufLt)
    let fr2_2 := (fr2_1.setVal vuf unitValue).succ
    have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_2) (blk := nb2) (tgtBlk := nb3) (tgt := t3)
      (rest := rest) (s := s) (w := w)
      (h05B ▸ hnf) (by show fr0_5.body.blocks[2]? = _; rw [h05B]; exact hnb2)
      (by rw [← Array.getElem?_toList, hss2]; rfl) rfl htm2
      (by show fr0_5.body.blocks[t3.block]? = some nb3; rw [h05B, ht3B]; exact hnb3) hp3 ht3A
    let fr3_0_raw : Frame := { fr2_2 with block := t3.block, stmt := 0, work := [] }
    obtain ⟨fr3_0, hfr3_0Eq, h30F, h30B, h30Blk, h30St, h30W, h30Pend, _, h30Sz, h30Env, h30Sess, h30Bor, _⟩ :=
      frame_seal_ds (fr := fr3_0_raw) (f := gN) (b := b) (blk := 3) (st := 0) (rs := fr3_0_raw.roots) (n := b.values.size)
        h05F h05B ht3B rfl rfl h05Pend rfl (by simp [fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Sz])
    have h30_0 : fr3_0.env[0]? = some (some (.ref (.cell cSl []))) := by
      rw [h30Env, succ_setVal_env_ne hnd2.1.2.2.2, succ_setVal_env_ne hnd2.1.2.2.1]; exact h05_0
    have h30_1 : fr3_0.env[1]? = some (some (.int off)) := by
      rw [h30Env, succ_setVal_env_ne hnd2.2.1.2.2, succ_setVal_env_ne hnd2.2.1.2.1]; exact h05_1
    have h30_lf : fr3_0.env[vlf]? = some (some (.int len)) := by
      rw [h30Env, succ_setVal_env_ne hnd2.2.2.1.2, succ_setVal_env_ne hnd2.2.2.1.1]; exact h05_lf
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
    have hSt3 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid3_0, .define vwa (.call csWa waN aWa eWa)⟩, ⟨sid3_1, .define vof2 (.forward fo2)⟩,
          ⟨sid3_2, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
          ⟨sid3_3, .define vlb (.call csLb lbN aLb eLb)⟩][k]? = some st_k) → nb3.statements[k]? = some st_k := by
      intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
    obtain ⟨heWa, hmaWa⟩ := mapM_args_2_ds (fr := fr3_0) haWa h30_0 h30_1
    subst heWa
    have hwaB : (bodyOf P waN).isSome = true := by
      cases h : bodyOf P waN with | none => unfold memSliceWordAtOk at hwaOk; simp [h] at hwaOk | some _ => rfl
    have hWaRet := (memSliceWordAt_sound (regionLen := regionLen) (creations := creations) (I := I)
      (rest := { fr3_0 with work := [], pending := some ⟨.define vwa, #[]⟩ } :: rest)
      hwaOk hrel he hobj hwr0 hwr1 hld0 hld1 hcSl hfit hwr hbaseOff hoff hcWa).2.2
    have hN3_0 : Steps P (specHost regionLen creations) I ⟨fr3_0 :: rest⟩ s w
        ⟨(fr3_0.setVal vwa (.int (memSliceWordAtVal w (e.addr + baseOff) len off))).succ :: rest⟩ s w :=
      steps_call_body_define ⟨h30B ▸ hnf, by rw [h30B, h30Blk]; exact hnb3, by rw [h30St]; exact hSt3 0 _ rfl, h30W⟩
        hmaWa hwaB (by rw [h30Sz]; exact hvwaLt) h30Pend hWaRet
    let fr3_1 := (fr3_0.setVal vwa (.int (memSliceWordAtVal w (e.addr + baseOff) len off))).succ
    have hN3_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_1) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1]? = _; rw [h30St]; exact hSt3 1 _ rfl, rfl⟩
      (by rw [hfo2V, succ_setVal_env_ne hnd3.2.1.2.1]; exact h30_1) (by rw [succ_setVal_env_size, h30Sz]; exact hvof2Lt)
    let fr3_2 := (fr3_1.setVal vof2 (.int off)).succ
    have hN3_2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_2) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1 + 1]? = _; rw [h30St]; exact hSt3 2 _ rfl, rfl⟩
      (by rw [hlsV, succ_setVal_env_ne hnd3.2.2.1.2.1, succ_setVal_env_ne hnd3.2.2.1.1]; exact h30_lf)
      (by rw [hrsV]; exact succ_setVal_env_self (fr := fr3_1) (by rw [succ_setVal_env_size, h30Sz]; exact hvof2Lt))
      (by show isU256Val P fr3_0.body ls.value = true; rw [h30B, hlsV]; exact htuLf)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuLf
        have hvb : fr3_2.body.values[ls.value]! = vi := by
          show fr3_0.body.values[ls.value]! = vi; rw [h30B, hlsV]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        rw [hvb, binaryValue_u256_subWrap_le (by unfold isIntTy; simp [hti, htk]) (by omega) (by omega)])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvsubLt)
    let fr3_3 := (fr3_2.setVal vsub (.int ((len - off : Nat) : Int))).succ
    obtain ⟨heLb, hmaLb⟩ := mapM_args_2_ds (fr := fr3_3) haLb
      (by rw [succ_setVal_env_ne hnd3.2.2.2.1.2.1, succ_setVal_env_ne hnd3.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr3_0) (by rw [h30Sz]; exact hvwaLt))
      (succ_setVal_env_self (fr := fr3_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvsubLt))
    subst heLb
    have hlbB : (bodyOf P lbN).isSome = true := by
      cases h : bodyOf P lbN with | none => unfold leadingBytesOk at hlbOk; simp [h] at hlbOk | some _ => rfl
    have hLbRet := (leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := { fr3_3 with work := [], pending := some ⟨.define vlb, #[]⟩ } :: rest)
      hlbOk hwaLt (by omega) hcLb).2.2
    have hN3_3 : Steps P (specHost regionLen creations) I ⟨fr3_3 :: rest⟩ s w
        ⟨(fr3_3.setVal vlb (.int (solStringLeadingBytes (memSliceWordAtVal w (e.addr + baseOff) len off) (len - off)))).succ :: rest⟩ s w :=
      steps_call_body_define
        ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
         by show nb3.statements[fr3_0.stmt + 1 + 1 + 1]? = _; rw [h30St]; exact hSt3 3 _ rfl, rfl⟩
        hmaLb hlbB (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvlbLt) h30Pend hLbRet
    have hSt3End : nb3.statements[4]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
    have hN5to30 : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s w ⟨fr3_0 :: rest⟩ s w := by
      rw [← hfr3_0Eq]; exact .step hBr2 (.step hN2_0 (.step hN2_1 (.single hG3)))
    refine ⟨hoRet, hlbLt, fr0, s, w,
      (fr3_3.setVal vlb (.int (solStringLeadingBytes (memSliceWordAtVal w (e.addr + baseOff) len off) (len - off)))).succ, hEnt,
      hN0to5.trans (hN5to30.trans (hN3_0.trans (.step hN3_1 (.step hN3_2 hN3_3)))),
      atReturn_some_ds (blk := nb3) (rr := rr3) (h30B ▸ hnf) (by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3)
        (by show nb3.statements[fr3_0.stmt + 1 + 1 + 1 + 1]? = none; rw [h30St]; exact hSt3End) htm3 rfl
        (by simp only [fr3_3, fr3_2, fr3_1, Frame.setVal, Frame.succ, h30Sess, fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Sess, fr0_5_raw, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by simp only [fr3_3, fr3_2, fr3_1, Frame.setVal, Frame.succ, h30Bor, fr3_0_raw, fr2_2, fr2_1, fr2_0, h05Bor, fr0_5_raw, fr0_4, fr0_3, fr0_2, fr0_1, fr0, frame0])
        (by rw [hrr3V]; exact succ_setVal_env_self (fr := fr3_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvlbLt))⟩

private theorem yield_step_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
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

private theorem return_slide_steps_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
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

/-- Projection yield lemma for `core::abi::DynString::span#ref`: yields `MemSlice(ptr + 32, len)`
    in a fresh cell `s.cells.size` and a slide-ready suspended session. -/
theorem dynStringSpanRefN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {c0 addr len enc : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynStringSpanRefNOk P gN = true)
    (haddrLt : addr + 32 < 2 ^ 256)
    (hc0 : s.cells[c0]? = some (some (.agg #[.ptr addr, .int len, .int enc])))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  unfold dynStringSpanRefNOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hbody⟩ := hok
  cases hbN : bodyOf P gN with | none => simp [hbN] at hbody | some body =>
  rw [hbN] at hbody; dsimp only at hbody
  simp only [Bool.and_eq_true, beq_iff_eq] at hbody
  obtain ⟨⟨hsb, _⟩, hblks⟩ := hbody
  cases h0 : body.blocks[0]? with | none => simp [h0] at hblks | some nb0 =>
  cases h1 : body.blocks[1]? with | none => simp [h0, h1] at hblks | some nb1 =>
  rw [h0, h1] at hblks; dsimp only at hblks
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
  obtain ⟨⟨_, hp1⟩, hnb⟩ := hblks
  split at hnb; swap; · cases hnb
  rename_i sid0 vPtr pl0 m0 sid1 v32 c32 sid2 vOff csOff offN aOff eOff
    sid3 vLen pl1 m1 sid4 vSl csFrp frpN aFrp eFrp yv resT sidE acc hss0 htm0 hss1 htm1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff, and_assoc] at hnb
  obtain ⟨hvPtrLt, hv32Lt, hvOffLt, hvLenLt, hvSlLt, hvPtr0, hv320, hv32Ptr, hvOff0, hvOffPtr,
    hvLen0, hvLenOff, hvSl0, hcap0, hcap1, hpl0B, hpl0P, hc32, hoffOk, haOff,
    hpl1B, hpl1P, hfrpOk, haFrp, hyvV, hresB, hresA, haccV⟩ := hnb
  subst acc
  have hfl : NoFlags body := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < body.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody1 (P := P) (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := .ref (.cell c0 [])) hbN hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c0 [], rfl⟩)
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c0 []))
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell c0 []))) := by simp [fr0, Frame.setVal, frame0, hv0Lt]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vPtr (.load pl0 m0)⟩, ⟨sid1, .define v32 (.const c32)⟩,
        ⟨sid2, .define vOff (.call csOff offN aOff eOff)⟩, ⟨sid3, .define vLen (.load pl1 m1)⟩,
        ⟨sid4, .define vSl (.call csFrp frpN aFrp eFrp)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  obtain ⟨viC0, tiC0, siC0, ck0, sty0, flds0, fty0, hviC0, htiC0, htkC0, hsiC0, hskC0, hfld0⟩ := hasCapFieldDS_spec hcap0
  have hpl0B' : pl0.base = .capabilityTarget 0 := by
    cases hb : pl0.base with
    | capabilityTarget k =>
      have hk : k = 0 := beq_iff_eq.mp (by rw [hb] at hpl0B; exact hpl0B)
      rw [hk]
    | _ => rw [hb] at hpl0B; cases hpl0B
  have hpl0P' : pl0.path = #[.field 0] := by
    unfold projFieldIs at hpl0P
    cases h : pl0.path.toList with
    | nil => rw [h] at hpl0P; cases hpl0P
    | cons st tl =>
      cases tl with
      | cons _ _ => rw [h] at hpl0P; simp [] at hpl0P
      | nil =>
        cases st with
        | field k =>
          rw [h] at hpl0P
          have hk : k = 0 := beq_iff_eq.mp (by simpa [List.beq, BEq.beq, instBEqStep.beq] using hpl0P)
          exact Array.toList_inj.mp (by rw [h, hk])
        | _ => rw [h] at hpl0P; simp [List.beq, BEq.beq, instBEqStep.beq] at hpl0P
  have hS0 : Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w
      ⟨(fr0.setVal vPtr (.ptr addr)).succ :: caller :: rest⟩ s w :=
    steps_load_capField_ds (fields := #[.ptr addr, .int len, .int enc]) (fv := .ptr addr)
      ⟨hfl, by simp [fr0, frame0, hentb, h0], hSt0 0 _ rfl, rfl⟩
      hpl0B' hpl0P' hfr0_0 hviC0 htiC0 htkC0 hsiC0 hskC0 hfld0 hc0 rfl (by simp [fr0, frame0, hvPtrLt])
  let fr1 := (fr0.setVal vPtr (.ptr addr)).succ
  have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: caller :: rest⟩ s w
      ⟨(fr1.setVal v32 (.int 32)).succ :: caller :: rest⟩ s w :=
    step_define_constInt ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], hSt0 1 _ rfl, rfl⟩
      (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr1, fr0, frame0, hv32Lt])
  let fr2 := (fr1.setVal v32 (.int 32)).succ
  obtain ⟨heOff, hmaOff⟩ := mapM_args_2_ds (fr := fr2) haOff
    (by rw [succ_setVal_env_ne hv32Ptr.symm]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvPtrLt]))
    (succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hv32Lt]))
  subst heOff
  have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: caller :: rest⟩ s w
      ⟨(fr2.setVal vOff (.ptr (addr + 32))).succ :: caller :: rest⟩ s w := by
    have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (fr := fr2) (rest := caller :: rest) (s := s) (w := w)
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], hSt0 2 _ rfl, rfl⟩
      hmaOff hoffOk (by omega) (by decide) (by simp [fr2, fr1, fr0, frame0, hvOffLt])
    rw [Nat.mod_eq_of_lt haddrLt] at h; exact h
  let fr3 := (fr2.setVal vOff (.ptr (addr + 32))).succ
  obtain ⟨viC1, tiC1, siC1, ck1, sty1, flds1, fty1, hviC1, htiC1, htkC1, hsiC1, hskC1, hfld1⟩ := hasCapFieldDS_spec hcap1
  have hpl1B' : pl1.base = .capabilityTarget 0 := by
    cases hb : pl1.base with
    | capabilityTarget k =>
      have hk : k = 0 := beq_iff_eq.mp (by rw [hb] at hpl1B; exact hpl1B)
      rw [hk]
    | _ => rw [hb] at hpl1B; cases hpl1B
  have hpl1P' : pl1.path = #[.field 1] := by
    unfold projFieldIs at hpl1P
    cases h : pl1.path.toList with
    | nil => rw [h] at hpl1P; cases hpl1P
    | cons st tl =>
      cases tl with
      | cons _ _ => rw [h] at hpl1P; simp [] at hpl1P
      | nil =>
        cases st with
        | field k =>
          rw [h] at hpl1P
          have hk : k = 1 := beq_iff_eq.mp (by simpa [List.beq, BEq.beq, instBEqStep.beq] using hpl1P)
          exact Array.toList_inj.mp (by rw [h, hk])
        | _ => rw [h] at hpl1P; simp [List.beq, BEq.beq, instBEqStep.beq] at hpl1P
  have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: caller :: rest⟩ s w
      ⟨(fr3.setVal vLen (.int len)).succ :: caller :: rest⟩ s w :=
    steps_load_capField_ds (fields := #[.ptr addr, .int len, .int enc]) (fv := .int len)
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], hSt0 3 _ rfl, rfl⟩
      hpl1B' hpl1P' (by rw [succ_setVal_env_ne hvOff0.symm, succ_setVal_env_ne hv320.symm, succ_setVal_env_ne hvPtr0.symm]; exact hfr0_0)
      hviC1 htiC1 htkC1 hsiC1 hskC1 hfld1 hc0 rfl (by simp [fr3, fr2, fr1, fr0, frame0, hvLenLt])
  let fr4_raw := (fr3.setVal vLen (.int len)).succ
  obtain ⟨fr4, hfr4Eq, _, h4B, h4Blk, h4St, h4W, _, _, h4Sz, h4Env, h4Sess, h4Bor, _⟩ :=
    frame_seal_ds (fr := fr4_raw) (f := gN) (b := body) (blk := 0) (st := 4) (rs := fr4_raw.roots) (n := body.values.size)
      rfl rfl hentb rfl rfl rfl rfl (by simp only [fr4_raw, fr3, fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate])
  have h4SessE : fr4.sessions = #[] := by rw [h4Sess]; rfl
  have h4BorE : fr4.borrows = #[] := by rw [h4Bor]; rfl
  obtain ⟨heFrp, hmaFrp⟩ := mapM_args_2_ds (fr := fr4) haFrp
    (by rw [h4Env, succ_setVal_env_ne hvLenOff.symm]; exact succ_setVal_env_self (fr := fr2) (by simp only [fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvOffLt))
    (by rw [h4Env]; exact succ_setVal_env_self (fr := fr3) (by simp only [fr3, fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvLenLt))
  subst heFrp
  have hfrpBodySome : (nBodyOf P frpN).isSome = true := by
    unfold memSliceFromRawPartsRefOk Fe.Link2.fromRawPartsNOk at hfrpOk
    cases hbn : nBodyOf P frpN <;> simp [hbn] at hfrpOk ⊢
  obtain ⟨rt, suspFrp, ⟨frFrp0, hentFrp, hstepsFrp⟩, hslideFrp⟩ :=
    Fe.Link2.fromRawPartsN_sound (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (caller := { fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ }) (resV := vSl)
      (addr := addr + 32) (len := len) (s := s) (w := w) (rest := caller :: rest)
      hfrpOk rfl (by simp [h4SessE]) (by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).env.size = fr4.env.size from rfl, h4Sz]; exact hvSlLt)
      (h4B ▸ hfl) ⟨nb0, _, by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).body = body from h4B, show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).block = 0 from h4Blk]; exact h0, by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).stmt = 4 from h4St]; exact hSt0 4 _ rfl⟩
  have hS4 := steps_call_proj_yield
    ⟨h4B ▸ hfl, by rw [h4B, h4Blk]; exact h0, by rw [h4St]; exact hSt0 4 _ rfl, h4W⟩
    hmaFrp hfrpBodySome hentFrp hstepsFrp
  let fr5 : Frame := ({ fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] }.setVal vSl (.ref (.cell s.cells.size []))).succ
  have hfr5Eq : ({ { fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } with
      pending := none, sessions := ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ }).sessions.push (vSl, suspFrp, #[]) }.setVal vSl (.ref (.cell s.cells.size []))).succ = fr5 := by
    simp only [fr5, h4SessE]; rfl
  rw [hfr5Eq] at hS4
  have hresTEq : resT = ⟨1, #[]⟩ := by cases resT; simp only [Successor.mk.injEq]; exact ⟨hresB, hresA⟩
  have hSt0End : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hyield := yield_step_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5) (caller := caller) (blk := nb0) (nb1 := nb1) (yv := yv)
    (val := .ref (.cell s.cells.size [])) (resV := resV) (rest := rest)
    (s := { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty }) (w := w)
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B]; exact hfl) hflC
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B, h4Blk, h0])
    (by simp only [fr5, Frame.setVal, Frame.succ, h4St]; exact hSt0End) rfl (by rw [htm0, hresTEq])
    (by rw [hyvV]; exact succ_setVal_env_self (fr := { fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] }) (by rw [show ({ fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] } : Frame).env.size = fr4.env.size from rfl, h4Sz]; exact hvSlLt))
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B, h1]) hp1 hpend hnoSess hresV hblkC
  have hS03 : Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨fr4 :: caller :: rest⟩ s w := by
    rw [← hfr4Eq]; exact hS0.trans (.step hS1 (hS2.trans hS3))
  refine ⟨rt, { fr5 with block := 1, stmt := 0, work := [] },
    ⟨fr0, hent0, hS03.trans (hS4.trans (.single hyield))⟩, ?_⟩
  intro cEnd sE wE restE hpEnd hflE hblkE
  let suspSpan : Frame := { fr5 with block := 1, stmt := 0, work := [] }
  have hSt1_0 : nb1.statements[0]? = some ⟨sidE, .end vSl⟩ := by rw [← Array.getElem?_toList, hss1]; rfl
  have hSt1End : nb1.statements[1]? = none := by rw [← Array.getElem?_toList, hss1]; rfl
  have hspB : suspSpan.body = body := by simp only [suspSpan, fr5, Frame.setVal, Frame.succ, h4B]
  have hatEnd : AtStmt suspSpan nb1 ⟨sidE, .end vSl⟩ :=
    ⟨hspB ▸ hfl, by rw [hspB]; exact h1, hSt1_0, rfl⟩
  have hstEnd := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
    hatEnd (by simp only [suspSpan, fr5, Frame.setVal, Frame.succ])
    (hslideFrp { suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } sE wE (cEnd :: restE) rfl
      (by rw [show ({ suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).body = body from hspB]; exact hfl)
      ⟨nb1, _, by rw [show ({ suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).body = body from hspB]; exact h1, hSt1_0⟩)
  let suspDone : Frame := { suspSpan with sessions := #[], pending := none, work := [] }.succ
  have hretSlide := return_slide_steps_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := suspDone) (cEnd := cEnd) (blk := nb1) (rest := restE) (s := sE) (w := wE)
    (by simp only [suspDone, Frame.succ, hspB]; exact hfl) hflE
    (by simp only [suspDone, Frame.succ, hspB]; exact h1)
    hSt1End rfl rfl (by simp only [suspDone, suspSpan, fr5, Frame.setVal, Frame.succ, h4BorE])
    htm1 hpEnd hblkE
  exact hstEnd.trans hretSlide

end Fe.Link2.DynString
