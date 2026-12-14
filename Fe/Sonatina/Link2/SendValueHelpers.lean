import Fe.Sonatina.Link2.SendValueCheck
import Fe.Sonatina.Link2.EventsBodyHelpers

/-!
# Link 2 M5a: Soundness of `send_value` helper functions

Kernel-verified helper soundness proofs composing M3/M4 primitives with `SendValueCheck`:
- `followEmptyJumps_exec`, `enterInputsShape`, `steps_store_capField`
- `castId_sound`, `withCapacity_sound`, `memBufEmpty_sound`, `memSliceEmptyN_sound`
- `asWei_sound`, `memBufFieldLoadU_sound`, `memBufFieldLoad_sound`
- `setLen_sound`, `finishRawCall_sound`
-/

namespace Fe.Link2.SendValue

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## 1. H control-flow and SpecIR stepping utilities -/

theorem hblock_id_eq {f : HFunc} {id : Nat} {b : HBlock} (h : f.block? id = some b) : b.id = id := by
  unfold Fe.Sonatina.H.HFunc.block? at h
  have := List.find?_some h
  simpa using this

theorem execBlocks_block? {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {id : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (h : ExecBlocks S I f env prev id st o) : ∃ b, f.block? id = some b := by
  cases h with
  | goto hb _ _ _ _ => exact ⟨_, hb⟩
  | ret hb _ _ _ => exact ⟨_, hb⟩
  | halt hb _ _ _ => exact ⟨_, hb⟩
  | bodyHalt hb _ _ => exact ⟨_, hb⟩

theorem uSingleBlock_ret {S : HSection} {I : ExecutionEnv} {gU : String}
    {params : List (Nat × Fe.Sonatina.Ty)} {b1 : HBlock}
    {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State} {o : FOut}
    {r}
    (hu : uSingleBlock? S.module gU = some (params, b1))
    (htm : b1.term = .base (.ret r))
    (hrun : ExecFunc S I gU vs st o) :
    ∃ env0, bindVals S.module.structs {} params vs = some env0 ∧
      ((∃ env2 st2 vals, ExecBody S I env0 b1.body st (.cont env2 st2) ∧
          stepTerm I env2 st2 (.base (.ret r)) = .ret vals ∧ o = .ret vals st2) ∨
       (∃ out, ExecBody S I env0 b1.body st (.halt out) ∧ o = .halt out)) := by
  obtain ⟨f, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  refine ⟨env0, hbind, ?_⟩
  cases hblks with
  | goto hb' _ _ ht _ =>
    rw [hb1] at hb'; cases hb'; rw [htm] at ht; simp [stepTerm] at ht
    split at ht <;> cases ht
  | ret hb' hent hbd ht =>
    rw [hb1] at hb'; cases hb'
    unfold Fe.Sonatina.H.enter at hent; simp [hph1, bindVals] at hent; subst hent
    rw [htm] at ht
    exact .inl ⟨_, _, _, hbd, ht, rfl⟩
  | halt hb' _ _ ht =>
    rw [hb1] at hb'; cases hb'; rw [htm] at ht; simp [stepTerm] at ht
    split at ht <;> cases ht
  | bodyHalt hb' hent hbd =>
    rw [hb1] at hb'; cases hb'
    unfold Fe.Sonatina.H.enter at hent; simp [hph1, bindVals] at hent; subst hent
    exact .inr ⟨_, hbd, rfl⟩

theorem followEmptyJumps_exec {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut} {bDest : HBlock} :
    ∀ {fuel id : Nat},
      followEmptyJumps f fuel id = some bDest →
      ExecBlocks S I f env prev id st o →
      ∃ prev', ExecBlocks S I f env prev' bDest.id st o
  | 0, id, hf, hrun => by
    unfold followEmptyJumps at hf
    have hid : bDest.id = id := hblock_id_eq hf
    exact ⟨prev, hid ▸ hrun⟩
  | fuel + 1, id, hf, hrun => by
    unfold followEmptyJumps at hf
    obtain ⟨b, hb⟩ := execBlocks_block? hrun
    rw [hb] at hf; dsimp only at hf
    split at hf
    · next hemp =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
      obtain ⟨hphis, hbody⟩ := hemp
      cases htm : b.term with
      | base t =>
        cases t with
        | jump nxt =>
          rw [htm] at hf
          cases hrun with
          | goto hb' hent hbd ht hrec =>
            rw [hb] at hb'; cases hb'
            rw [hbody] at hbd; cases hbd
            unfold Fe.Sonatina.H.enter at hent; simp [hphis, bindVals] at hent; subst hent
            rw [htm] at ht
            simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht
            subst ht
            exact followEmptyJumps_exec hf hrec
          | ret hb' _ _ ht =>
            rw [hb] at hb'; cases hb'; rw [htm] at ht; simp [stepTerm] at ht
          | halt hb' _ _ ht =>
            rw [hb] at hb'; cases hb'; rw [htm] at ht; simp [stepTerm] at ht
          | bodyHalt hb' _ hbd =>
            rw [hb] at hb'; cases hb'; rw [hbody] at hbd; cases hbd
        | _ =>
          rw [htm] at hf; cases hf
          have hid : bDest.id = id := hblock_id_eq hb
          exact ⟨prev, hid ▸ hrun⟩
      | _ =>
        rw [htm] at hf; cases hf
        have hid : bDest.id = id := hblock_id_eq hb
        exact ⟨prev, hid ▸ hrun⟩
    · cases hf
      have hid : bDest.id = id := hblock_id_eq hb
      exact ⟨prev, hid ▸ hrun⟩

theorem followEmptyJumps_block? {f : HFunc} {bDest : HBlock} :
    ∀ {fuel id : Nat}, followEmptyJumps f fuel id = some bDest → f.block? bDest.id = some bDest
  | 0, id, hf => by
    unfold followEmptyJumps at hf
    have hid := hblock_id_eq hf; exact hid ▸ hf
  | fuel + 1, id, hf => by
    unfold followEmptyJumps at hf
    cases hb : f.block? id with
    | none => simp [hb] at hf
    | some b =>
      rw [hb] at hf; dsimp only at hf
      split at hf
      · cases htm : b.term with
        | base t =>
          cases t with
          | jump nxt => rw [htm] at hf; exact followEmptyJumps_block? hf
          | _ => rw [htm] at hf; cases hf; exact hblock_id_eq hb ▸ hb
        | _ => rw [htm] at hf; cases hf; exact hblock_id_eq hb ▸ hb
      · cases hf; exact hblock_id_eq hb ▸ hb

theorem hasCapTarget_spec {P : Program} {b : Body} {v : ValueId} (h : hasCapTarget P b v = true) :
    ∃ info ti ck T, b.values[v]? = some info ∧ P.types[info.ty]? = some ti ∧ ti.kind = .capability ck T := by
  unfold hasCapTarget at h
  cases hv : b.values[v]? with
  | none => simp [hv] at h
  | some info =>
    rw [hv] at h; dsimp only at h
    cases ht : P.types[info.ty]? with
    | none => simp [ht] at h
    | some ti =>
      rw [ht] at h; dsimp only at h
      cases hk : ti.kind with
      | capability ck T => exact ⟨info, ti, ck, T, rfl, by simp [ht], hk⟩
      | _ => simp [hk] at h

theorem hasCapField_spec {P : Program} {b : Body} {v fidx : Nat} (h : hasCapField P b v fidx = true) :
    ∃ info ci ck sty si fs, b.values[v]? = some info ∧ P.types[info.ty]? = some ci ∧
      ci.kind = .capability ck sty ∧ P.types[sty]? = some si ∧ si.kind = .struct fs ∧ fidx < fs.size := by
  unfold hasCapField at h
  cases hv : b.values[v]? with
  | none => simp [hv] at h
  | some info =>
    rw [hv] at h; dsimp only at h
    cases hc : P.types[info.ty]? with
    | none => simp [hc] at h
    | some ci =>
      rw [hc] at h; dsimp only at h
      cases hck : ci.kind with
      | capability ck sty =>
        rw [hck] at h; dsimp only at h
        cases hs : P.types[sty]? with
        | none => simp [hs] at h
        | some si =>
          rw [hs] at h; dsimp only at h
          cases hsk : si.kind with
          | struct fs =>
            rw [hsk] at h; dsimp only at h
            exact ⟨info, ci, ck, sty, si, fs, rfl, by simp [hc], hck, by simp [hs], hsk, of_decide_eq_true h⟩
          | _ => simp [hsk] at h
      | _ => simp [hck] at h

theorem hasViewField_spec {P : Program} {b : Body} {v fidx : Nat} (h : hasViewField P b v fidx = true) :
    ∃ info ci sty si fs, b.values[v]? = some info ∧ P.types[info.ty]? = some ci ∧
      ci.kind = .capability .view sty ∧ P.types[sty]? = some si ∧ si.kind = .struct fs ∧ fidx < fs.size := by
  unfold hasViewField at h
  cases hv : b.values[v]? with
  | none => simp [hv] at h
  | some info =>
    rw [hv] at h; dsimp only at h
    cases hc : P.types[info.ty]? with
    | none => simp [hc] at h
    | some ci =>
      rw [hc] at h; dsimp only at h
      cases hck : ci.kind with
      | capability ck sty =>
        cases ck with
        | view =>
          rw [hck] at h; dsimp only at h
          cases hs : P.types[sty]? with
          | none => simp [hs] at h
          | some si =>
            rw [hs] at h; dsimp only at h
            cases hsk : si.kind with
            | struct fs =>
              rw [hsk] at h; dsimp only at h
              exact ⟨info, ci, sty, si, fs, rfl, by simp [hc], hck, by simp [hs], hsk, of_decide_eq_true h⟩
            | _ => simp [hsk] at h
        | _ => simp [hck] at h
      | _ => simp [hck] at h

private theorem foldlM_indexed {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List α) (f : β → α → m β) (g : Nat → β → β) (P : β → Prop) (off : Nat)
    (hstep : ∀ (i : Nat) (x : α) (b : β), xs[i]? = some x → P b →
      f b x = pure (g (off + i) b) ∧ P (g (off + i) b))
    (b0 : β) (hp0 : P b0) :
    xs.foldlM f b0 = pure ((List.range xs.length).foldl (fun b i => g (off + i) b) b0) := by
  induction xs generalizing off b0 with
  | nil => simp
  | cons x rest ih =>
    have h0 := hstep 0 x b0 rfl hp0
    have hrest := ih (off + 1) (fun i y b hy hb => by
      have := hstep (i + 1) y b hy hb
      simpa [Nat.add_assoc, Nat.add_comm 1] using this) (g (off + 0) b0) h0.2
    simp only [List.foldlM_cons, h0.1, pure_bind, hrest, List.length_cons, List.range_succ_eq_map,
      List.foldl_cons, List.foldl_map]
    congr 1; congr 1; funext acc i; simp [Nat.add_assoc, Nat.add_comm 1]

/-- `EnterOk` for any root-free body checked by `inputsShapeOk P b preds`, when every `isCapTy` arg is a `.ref`. -/
theorem enterInputsShape {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {func : Func} {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body}
    {preds : List (TypeInfo → Bool)} {args : Array Value} {s : InterpState} {w : World}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (hin : inputsShapeOk P b preds = true)
    (hargsSz : args.size = preds.length)
    (hcapRef : ∀ (i : Nat) (pred : TypeInfo → Bool) (ti : TypeInfo),
      preds[i]? = some pred → pred ti = true →
      (∃ ck T, ti.kind = .capability ck T) → ∃ r, args[i]? = some (Value.ref r)) :
    ∃ fr0 : Frame,
      EnterOk P host I fid args #[] s w fr0 s w ∧
      NoFlags b ∧
      fr0.body = b ∧ fr0.block = 0 ∧ fr0.stmt = 0 ∧ fr0.work = [] ∧
      fr0.sessions = #[] ∧ fr0.borrows = #[] ∧ fr0.pending = none ∧
      fr0.env.size = b.values.size ∧
      (∀ i < preds.length, fr0.env[i]? = some args[i]?) := by
  unfold inputsShapeOk at hin
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, List.all_eq_true] at hin
  obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hinSz⟩, hvalSz⟩, hnf⟩, hpreds⟩ := hin
  have hnoFlags : NoFlags b := simpleNoFlags_noFlags hnf
  have hrootsL : b.roots.toList = [] := by simp [hroots]
  let frInit := frame0 fid b #[] s.cells.size
  have hfrInit : Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
      ((b.drops.map (·.flags)).getD #[]) = frInit := by
    simp [frInit, frame0, rootsFrom, hrootsL]
  have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
    applyFlags_eq (fr := frInit) hnoFlags _
  have hlenIn : b.inputs.toList.length = preds.length := by simp [hinSz]
  have hentOk : EnterOk P host I fid args #[] s w
      ((List.range preds.length).foldl (fun fr i => fr.setVal i (args[i]?.getD default)) frInit) s w := by
    unfold EnterOk
    simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hargsSz, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl, ← Array.foldlM_toList]
    rw [foldlM_indexed (m := InterpM Fe.EVM.Env World) (xs := b.inputs.toList)
      (g := fun i fr => fr.setVal i (args[i]?.getD default))
      (P := fun fr => fr.body = b ∧ fr.env.size = b.values.size) (off := 0)]
    · simp [hlenIn, frInit, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    · intro i x fr hx ⟨hfb, hfsz⟩
      have hilt : i < preds.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1; omega
      have hmem : (preds[i], i) ∈ preds.zipIdx := by
        rw [List.mem_iff_getElem?]; exact ⟨i, by simp [hilt]⟩
      have hp := hpreds (preds[i], i) hmem
      have hget : b.inputs[i]? = some x := by rw [← Array.getElem?_toList]; exact hx
      rw [hget] at hp
      cases hv : b.values[i]? with
      | none => simp [hv] at hp
      | some vi =>
        rw [hv] at hp
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨hpk, htgt⟩, htiP⟩ := hp
        cases htiK : P.types[vi.ty]? with
        | none => simp [htiK] at htiP
        | some ti =>
          rw [htiK] at htiP
          rcases x with ⟨ik, it⟩
          cases ik with
          | effect _ => simp at hpk
          | param idx sp sc =>
            cases sc with
            | true => simp at hpk
            | false =>
              simp only [beq_iff_eq] at hpk; subst idx
              cases it with
              | root _ => simp [BEq.beq, instBEqInputTarget.beq] at htgt
              | value dst =>
                simp only [BEq.beq, instBEqInputTarget.beq, decide_eq_true_eq] at htgt; subst dst
                have hltArg : i < args.size := by omega
                have hdef : i < fr.env.size := by omega
                have haEq : args[i]? = some (args[i]'hltArg) := Array.getElem?_eq_getElem hltArg
                have hmat : (materialize P vi.ty (args[i]'hltArg) : InterpM Fe.EVM.Env World Value) = pure (args[i]'hltArg) := by
                  cases htik : ti.kind with
                  | capability ck T =>
                    obtain ⟨r, hr⟩ := hcapRef i preds[i] ti (List.getElem?_eq_getElem hilt) htiP ⟨ck, T, htik⟩
                    rw [haEq] at hr; rw [Option.some.inj hr]
                    unfold materialize; simp [Fold.typeInfo_eq htiK, htik]
                  | _ =>
                    unfold materialize; simp [Fold.typeInfo_eq htiK, htik]
                have hvt : (fr.valueTy i : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by simp [Frame.valueTy, hfb, hv]
                refine ⟨?_, hfb, by rw [setVal_env_size, hfsz]⟩
                simp only [Nat.zero_add, hvt, haEq, expectSome_some, pure_bind, Option.getD_some]
                cases ha : args[i]'hltArg with
                | ref r =>
                  rw [ha] at hmat
                  cases r with
                  | host sp' _ _ => cases sp' <;> simp only [hmat, pure_bind, define_eq hdef]
                  | _ => simp only [hmat, pure_bind, define_eq hdef]
                | _ =>
                  rw [ha] at hmat
                  simp only [hmat, pure_bind, define_eq hdef]
    · exact ⟨rfl, by simp [frInit, frame0]⟩
  have hfoldProps : ∀ k ≤ preds.length,
      let frk := (List.range k).foldl (fun fr i => fr.setVal i (args[i]?.getD default)) frInit
      frk.body = b ∧ frk.block = 0 ∧ frk.stmt = 0 ∧ frk.work = [] ∧
      frk.sessions = #[] ∧ frk.borrows = #[] ∧ frk.pending = none ∧
      frk.env.size = b.values.size ∧
      (∀ i < k, frk.env[i]? = some args[i]?) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rfl, by simp [frInit, frame0, hent], rfl, rfl, rfl, rfl, rfl, by simp [frInit, frame0], fun i hi => by omega⟩
    | succ k ih =>
      intro hkLe
      obtain ⟨hbd, hb0, hs0, hw0, hss, hbr, hpn, hsz0, hget0⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨hbd, hb0, hs0, hw0, hss, hbr, hpn, by rw [setVal_env_size, hsz0], ?_⟩
      intro i hi
      by_cases hik : i = k
      · subst hik
        have hltA : i < args.size := by omega
        have hltV : i < ((List.range i).foldl (fun fr j => fr.setVal j (args[j]?.getD default)) frInit).env.size := by omega
        rw [setVal_env_self hltV, Array.getElem?_eq_getElem hltA, Option.getD_some]
      · rw [setVal_env_ne hik, hget0 i (by omega)]
  obtain ⟨hbd, hb0, hs0, hw0, hss, hbr, hpn, hsz0, hget0⟩ := hfoldProps preds.length (Nat.le_refl _)
  exact ⟨_, hentOk, hnoFlags, hbd, hb0, hs0, hw0, hss, hbr, hpn, hsz0, hget0⟩

/-! ## 2. `store (capabilityTarget c) [.field idx] <- op` step lemma -/

theorem steps_store_capField {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid c fidx : Nat} {pty : TypeId} {op : Operand}
    {cinfo : ValueInfo} {ci si : TypeInfo} {ck : CapabilityKind} {sty : TypeId} {fs : Array FieldInfo}
    {cid : Nat} {xs : Array Value} {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.capabilityTarget c, #[.field fidx], pty⟩ op⟩)
    (hc : fr.env[c]? = some (some (.ref (.cell cid []))))
    (hval : fr.env[op.value]? = some (some val))
    (hvi : fr.body.values[c]? = some cinfo)
    (hci : P.types[cinfo.ty]? = some ci) (hck : ci.kind = .capability ck sty)
    (hsi : P.types[sty]? = some si) (hsk : si.kind = .struct fs) (hfi : fidx < fs.size)
    (hcell : s.cells[cid]? = some (some (.agg xs)))
    (hxs : fidx < xs.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩
      { s with cells := s.cells.set cid (some (.agg (xs.set fidx val hxs))) (Array.getElem?_eq_some_iff.mp hcell).1 } w := by
  have hcid : cid < s.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
  have hcellGet : s.cells[cid] = some (.agg xs) := by
    have := Array.getElem?_eq_getElem hcid; rw [hcell] at this; exact Option.some.inj this.symm
  let s' : InterpState := { s with cells := s.cells.set cid (some (.agg (xs.set fidx val hxs))) hcid }
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell cid []) sty [.field fidx] (.store pty val)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, Frame.value, hval, placeBase, hc, Frame.valueTy, hvi,
      expectSome_some, map_pure, pure_bind, selectAccess, Fold.typeInfo_eq hci, hck]
    rfl
  have hsetVal : Value.set (.agg xs) [.field fidx] val = .ok (.agg (xs.set fidx val hxs)) := by
    simp [Value.set, Array.setIfInBounds, hxs]
  have hwrRun : ((writeCell cid [.field fidx] val : InterpM Fe.EVM.Env World Unit).run s) = pure ((), s') := by
    simp only [writeCell, getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind,
      hcid, ↓reduceDIte, hcellGet, hsetVal]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell cid []) sty [.field fidx] (.store pty val)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ s' w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      walkPlain, refStep, stepTy, Fold.typeInfo_eq hsi, hsk, Array.getElem?_eq_getElem hfi,
      pinRef, afterPlace, storeRef, List.nil_append, StateT.run_map, StateT.run_bind, StateT.run_pure,
      pure_bind, hwrRun, map_pure]
    rfl
  have hs3 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩ s' w ⟨fr.succ :: rest⟩ s' w :=
    stepTo_finish P host I (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt rfl
  exact .step hs1 (.step hs2 (.single hs3))

/-! ## 3. `cast<u8, u8>` (`castId_sound`) -/

theorem value_get_append : ∀ (p q : List CellStep) (v y : Value),
    v.get p = .ok y → v.get (p ++ q) = y.get q
  | [], _, _, _, h => by simp [Value.get] at h; subst h; rfl
  | stp :: p, q, v, y, h => by
    cases v with
    | agg fields =>
      cases stp with
      | field i =>
        simp only [Value.get, List.cons_append] at h ⊢
        cases hf : fields[i]? with
        | none => rw [hf] at h; cases h
        | some f => rw [hf] at h; exact value_get_append p q f y h
      | index i =>
        simp only [Value.get, List.cons_append] at h ⊢
        cases hf : fields[i]? with
        | none => rw [hf] at h; cases h
        | some f => rw [hf] at h; exact value_get_append p q f y h
      | variant _ _ => simp [Value.get] at h
    | variant idx fields =>
      cases stp with
      | variant tv i =>
        simp only [Value.get, List.cons_append] at h ⊢
        by_cases heq : (idx == tv) = true
        · simp only [heq, ↓reduceIte] at h ⊢
          cases hf : fields[i]? with
          | none => rw [hf] at h; cases h
          | some f => rw [hf] at h; exact value_get_append p q f y h
        · simp [heq] at h
      | field _ => simp [Value.get] at h
      | index _ => simp [Value.get] at h
    | _ => cases stp <;> simp [Value.get] at h

theorem sconstInt?_to_is {P : Program} {c : SConst} {k : Nat} (h : sconstInt? P c = some k) :
    sconstIntIs P c k = true := by
  unfold sconstInt? at h
  split at h
  · rename_i ty lit
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h; simp only [sconstIntIs, hc.1, Bool.true_and, beq_iff_eq]; omega
    · cases h
  · rename_i _ _ ty lit
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h; simp only [sconstIntIs, hc.1, Bool.true_and, beq_iff_eq]; omega
    · cases h
  · cases h

theorem simpleBody_props {P : Program} {b : Body} {n : Nat} {capIdxs : List Nat}
    (hsb : simpleBody P b n capIdxs = true) :
    NoFlags b ∧ b.entry = 0 ∧ n ≤ b.values.size := by
  unfold simpleBody at hsb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsb
  exact ⟨simpleNoFlags_noFlags hsb.1.1.2, hsb.1.1.1.1.1.1, hsb.1.2⟩

theorem simpleInputs0_props {P : Program} {b : Body} {n : Nat} {capIdx : Option Nat}
    (hin : simpleInputs0 P b n capIdx = true) :
    NoFlags b ∧ b.entry = 0 ∧ n ≤ b.values.size := by
  unfold simpleInputs0 at hin
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
  exact ⟨simpleNoFlags_noFlags hin.1.1.1.2, hin.1.1.1.1.1.1, hin.1.2⟩

theorem castIdN_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {M : HModule} {x : Value}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : castIdOk P M gU gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[x] #[] rest s w x s w := by
  unfold castIdOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hn⟩ := hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hn
  | some b =>
    rw [hbN] at hn; simp only [Bool.and_eq_true, beq_iff_eq] at hn
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hn
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hsts⟩ := hblk0
      split at hsts; swap; · cases hsts
      rename_i sid1 v1 f0 sid2 v2 f1 nr hstEq htermEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
      obtain ⟨⟨⟨⟨hv1, hv2⟩, hf0⟩, hf1⟩, hnr⟩ := hsts
      obtain ⟨hnf, hent0, hvsz⟩ := simpleBody_props hsb
      have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (v0 := x) (s := s) (w := w) hbN hsb (by simp)
      let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 x
      have hblkF : fr0.block = 0 := by simp [fr0, frame0, Frame.setVal, hent0]
      have hstF : fr0.stmt = 0 := rfl
      have hszF : fr0.env.size = b.values.size := by simp [fr0, setVal_env_size, frame0]
      have hget0 : fr0.env[0]? = some (some x) := by unfold fr0; exact Fe.Link2.setVal_env_self (by simp [frame0]; exact hvsz)
      have hw0 : fr0.work = [] := rfl
      have hss0 : fr0.sessions = #[] := rfl
      have hbr0 : fr0.borrows = #[] := rfl
      have hst0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.forward f0)⟩ := by
        rw [← Array.getElem?_toList, hstEq]; rfl
      have hst1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.forward f1)⟩ := by
        rw [← Array.getElem?_toList, hstEq]; rfl
      have hst2 : blk0.statements[2]? = none := by
        rw [← Array.getElem?_toList, hstEq]; rfl
      have hat0 : AtStmt fr0 blk0 ⟨sid1, .define v1 (.forward f0)⟩ := ⟨hnf, hblkF ▸ h0, hstF ▸ hst0, hw0⟩
      have hs1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) hat0 (by rw [hf0]; exact hget0) (by rw [hszF]; omega) (rest := rest) (s := s) (w := w)
      let fr1 := (fr0.setVal v1 x).succ
      have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, setVal_env_size, hszF]
      have hat1 : AtStmt fr1 blk0 ⟨sid2, .define v2 (.forward f1)⟩ := ⟨hnf, hblkF ▸ h0, hst1, rfl⟩
      have hget1 : fr1.env[f1.value]? = some (some x) := by
        rw [hf1]; exact Fe.Link2.setVal_env_self (by rw [hszF]; omega)
      have hs2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) hat1 hget1 (by rw [hsz1]; omega)
        (rest := rest) (s := s) (w := w)
      let fr2 := (fr1.setVal v2 x).succ
      have hret : AtReturn fr2 x :=
        atReturn_of hnf (hblkF ▸ h0) hst2 htermEq rfl rfl rfl
          (by dsimp only [RetVal, fr2, Frame.succ]; rw [hnr]; exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega))
      exact ⟨fr0, s, w, fr2, hent, .step hs1 (.single hs2), hret⟩

theorem castId_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {v : Fe.Sonatina.H.Val} {x : Value}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : castIdOk P S.module gU gN = true)
    (hrun : ExecFunc S I gU [v] st o) :
    o = .ret [v] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[x] #[] rest s w x s w := by
  have hu : Events.idWordUOk S.module gU = true := by
    unfold castIdOk at hok; exact (Bool.and_eq_true _ _ |>.mp hok).1
  exact ⟨Events.idWordU_sound hu hrun, castIdN_sound hok⟩

/-! ## 4. `MemBuffer::with_capacity` and `MemBuffer::empty` -/

theorem withCapacity_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : withCapacityOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hn : n < 2 ^ 64)
    (hbud : st.heapReq + align32 n < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧
      G' = { G with heap := e :: G.heap, spent := G.spent + align32 n } ∧
      (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
      e.addr = w.memory.size ∧ e.len = n ∧ e.block = st.blocks.size ∧
      st'.heapReq = st.heapReq + align32 n ∧
      o = .ret [.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 n]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w
        (.agg #[.ptr e.addr, .int 0, .int n]) s w' ∧
      StRel G' s w' st' := by
  unfold withCapacityOk at hok
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at hok
  | some pU =>
    cases hbN : bodyOf P gN with
    | none => simp [hu, hbN] at hok
    | some b =>
      rw [hu, hbN] at hok
      rcases pU with ⟨paramsU, b1⟩
      cases paramsU with
      | nil => simp at hok
      | cons p0 restP =>
        cases restP with
        | cons _ _ => simp at hok
        | nil =>
          rcases p0 with ⟨a0, t0⟩
          cases t0 with
          | int bits =>
            by_cases hbits : bits = 256
            · subst hbits
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨⟨hsb, _⟩, hmatch⟩ := hok
              split at hmatch; swap; · cases hmatch
              rename_i v2 allocU pa0 v4 sName msName mv2 ma0 rv4 blk0 hb1Body hb1Term h0
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff] at hmatch
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbufS, hmsEq⟩, hndU⟩, hpa0⟩, hmv2⟩, hma0⟩, hrv4⟩, _⟩, hsts⟩ := hmatch
              subst msName pa0 mv2 ma0 rv4
              split at hsts; swap; · cases hsts
              rename_i sid1 n1 csA allocN argsA effA sid2 n2 c0 sid3 n3 f0 sid4 n4 aggTy fields nret hstEq htermEq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hcallA⟩, hc0⟩, hf0⟩, hfields⟩, hnret⟩, hallocOk⟩ := hsts
              have hv2a0 : v2 ≠ a0 := by simp [List.nodup_cons] at hndU; exact Ne.symm hndU.1.1
              -- U execution
              obtain ⟨env0, henv0, hcase⟩ := uSingleBlock_ret hu hb1Term hrun
              have h1 := bindVals_empty_one henv0; subst h1
              have hargsU : ([Fe.Sonatina.Operand.var a0]).mapM (evalOp (({} : HEnv).insert a0 (.int 256 n))) = some [.int 256 n] := by
                simp [evalOp]
              have hlookup : S.ctx.structs.lookup sName = some [.int 256, .int 256, .int 256] := by
                unfold isBufStruct at hbufS; exact beq_iff_eq.mp hbufS
              have haggInst : ∀ stX, stepInst S.ctx I ((({} : HEnv).insert a0 (.int 256 n)).insert v2 (.ptr st.blocks.size 0)) stX
                  (.aggMake (.struct sName) [.op (.var v2), .op (.imm 256 0), .op (.var a0)]) =
                  .ok [.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 n]] stX := by
                intro stX
                have ha0' : ((({} : HEnv).insert a0 (.int 256 n)).insert v2 (.ptr st.blocks.size 0))[a0]? = some (.int 256 n) := by
                  rw [Std.TreeMap.getElem?_insert]; simp [hv2a0]
                have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.struct sName) = true := by
                  unfold Fe.Sonatina.H.sizeFuel
                  simp [Fe.Sonatina.H.Ty.hType, hlookup, Fe.Sonatina.H.widths]
                have hfits : Fe.Sonatina.H.Val.fitsIn S.ctx.structs (.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 n]) (.struct sName) = true := by
                  rw [Fe.Sonatina.H.Val.fitsIn_agg_of_ne_enum (by simp)]
                  simp only [Fe.Sonatina.Ty.fieldTys, hlookup]
                  change ((Fe.Sonatina.H.Val.ptr st.blocks.size 0).fitsIn S.ctx.structs (.int 256) &&
                    ((Fe.Sonatina.H.Val.int 256 0).fitsIn S.ctx.structs (.int 256) &&
                      ((Fe.Sonatina.H.Val.int 256 n).fitsIn S.ctx.structs (.int 256) && true))) = true
                  simp only [Fe.Sonatina.H.Val.fitsIn, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by decide, by decide, by omega⟩
                have hmapAgg : ([Fe.Sonatina.H.AggArg.op (.var v2), .op (.imm 256 0), .op (.var a0)]).mapM
                    (Fe.Sonatina.H.evalAggArg S.ctx ((({} : HEnv).insert a0 (.int 256 n)).insert v2 (.ptr st.blocks.size 0))) =
                    some [.ptr st.blocks.size 0, .int 256 0, .int 256 n] := by
                  simp only [List.mapM_cons, List.mapM_nil, Fe.Sonatina.H.evalAggArg, evalOp, Option.pure_def]
                  rw [Std.TreeMap.getElem?_insert_self, ha0']
                  simp
                simp [stepInst, hmapAgg, hht, hfits]
              have hcallStep : ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
                  G ≤ G' ∧ G' = { G with heap := e :: G.heap, spent := G.spent + align32 n } ∧
                  (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
                  e.addr = w.memory.size ∧ e.len = n ∧ e.block = st.blocks.size ∧
                  st'.heapReq = st.heapReq + align32 n ∧
                  o = .ret [.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 n]] st' ∧
                  ReturnsTo P (specHost regionLen creations) I allocN #[.int n] #[]
                    ({ (frame0 gN b #[] s.cells.size).setVal 0 (.int n) with work := [], pending := some ⟨.define n1, #[]⟩ } :: rest) s w (.ptr e.addr) s w' ∧
                  StRel G' s w' st' := by
                rcases hcase with ⟨env2, st2, vals, hbd1, ht1, hoEq⟩ | ⟨out, hbd1, _⟩
                · rw [hb1Body] at hbd1
                  rcases hbody_call_step hbd1 hargsU with ⟨valsA, st1, env1, hcallU, hbv1, hrest1⟩ | ⟨outA, hcallU, hbad⟩
                  · obtain ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretA, hretN, hrel'⟩ :=
                      allocBytes_sound (regionLen := regionLen) (creations := creations)
                        (rest := { (frame0 gN b #[] s.cells.size).setVal 0 (.int n) with work := [], pending := some ⟨.define n1, #[]⟩ } :: rest)
                        hallocOk hrel hn hbud hcallU
                    cases hretA
                    have henv1 := bindVals_one_insert hbv1; subst henv1
                    obtain ⟨env2', hbv2, hrest2⟩ := hbody_inst_ok hrest1 (haggInst st1)
                    have henv2 := bindVals_one_insert hbv2; subst henv2
                    have hnil := hbody_nil_eq hrest2; cases hnil
                    simp [stepTerm, evalOp] at ht1; subst ht1
                    exact ⟨G', w', st2, e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hoEq, hretN, hrel'⟩
                  · cases hbad
                · rw [hb1Body] at hbd1
                  rcases hbody_call_step hbd1 hargsU with ⟨valsA, st1, env1, hcallU, hbv1, hrest1⟩ | ⟨outA, hcallU, _⟩
                  · obtain ⟨_, _, st', _, _, _, _, _, _, _, _, hretA, _, _⟩ :=
                      allocBytes_sound (regionLen := regionLen) (creations := creations) (rest := []) hallocOk hrel hn hbud hcallU
                    cases hretA
                    have henv1 := bindVals_one_insert hbv1; subst henv1
                    obtain ⟨_, _, hrest2⟩ := hbody_inst_ok hrest1 (haggInst st1)
                    exact absurd (hbody_nil_eq hrest2) (by simp)
                  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hretA, _, _⟩ :=
                      allocBytes_sound (regionLen := regionLen) (creations := creations) (rest := []) hallocOk hrel hn hbud hcallU
                    cases hretA
              obtain ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretO, hretN, hrel'⟩ := hcallStep
            -- N execution
              obtain ⟨hnf, hent0, hvsz⟩ := simpleBody_props hsb
              have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (v0 := .int n) (s := s) (w := w) hbN hsb (by simp)
              let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
              have hblkF : fr0.block = 0 := by simp [fr0, frame0, Frame.setVal, hent0]
              have hstF : fr0.stmt = 0 := rfl
              have hszF : fr0.env.size = b.values.size := by simp [fr0, setVal_env_size, frame0]
              have hget0 : fr0.env[0]? = some (some (.int n)) := by unfold fr0; exact Fe.Link2.setVal_env_self (by simp [frame0]; exact hvsz)
              have hw0 : fr0.work = [] := rfl
              have hss0 : fr0.sessions = #[] := rfl
              have hbr0 : fr0.borrows = #[] := rfl
              obtain ⟨aA, rfl, rfl, haA⟩ := callArgsIs_1 hcallA
              have hst0 : blk0.statements[0]? = some ⟨sid1, .define n1 (.call csA allocN #[aA] #[])⟩ := by
                rw [← Array.getElem?_toList, hstEq]; rfl
              have hst1 : blk0.statements[1]? = some ⟨sid2, .define n2 (.const c0)⟩ := by
                rw [← Array.getElem?_toList, hstEq]; rfl
              have hst2 : blk0.statements[2]? = some ⟨sid3, .define n3 (.forward f0)⟩ := by
                rw [← Array.getElem?_toList, hstEq]; rfl
              have hst3 : blk0.statements[3]? = some ⟨sid4, .define n4 (.aggregateMake aggTy fields)⟩ := by
                rw [← Array.getElem?_toList, hstEq]; rfl
              have hst4 : blk0.statements[4]? = none := by
                rw [← Array.getElem?_toList, hstEq]; rfl
              have hallocBody : (nBodyOf P allocN).isSome = true := by
                unfold allocBytesOk allocBytesNOk at hallocOk
                simp only [Bool.and_eq_true] at hallocOk
                cases hbA : nBodyOf P allocN with
                | none => simp [hbA] at hallocOk
                | some _ => rfl
              have hmapA : (#[aA] : Array Operand).mapM (fun o => fr0.value o.value) =
                  (pure #[.int n] : InterpM Fe.EVM.Env World (Array Value)) := by
                simp [Frame.value, haA, hget0]
              have hat0 : AtStmt fr0 blk0 ⟨sid1, .define n1 (.call csA allocN #[aA] #[])⟩ :=
                ⟨hnf, hblkF ▸ h0, hstF ▸ hst0, hw0⟩
              have hs1 := steps_call_body_define hat0 hmapA hallocBody (by rw [hszF]; omega) rfl hretN
              let fr1 := (fr0.setVal n1 (.ptr e.addr)).succ
              have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, setVal_env_size, hszF]
              have hat1 : AtStmt fr1 blk0 ⟨sid2, .define n2 (.const c0)⟩ := ⟨hnf, hblkF ▸ h0, hst1, rfl⟩
              have hs2 := step_define_const (host := specHost regionLen creations) (I := I) hat1
                (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc0)) (by rw [hsz1]; omega)
                (rest := rest) (s := s) (w := w')
              let fr2 := (fr1.setVal n2 (.int 0)).succ
              have hsz2 : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, setVal_env_size, hsz1]
              have hat2 : AtStmt fr2 blk0 ⟨sid3, .define n3 (.forward f0)⟩ := ⟨hnf, hblkF ▸ h0, hst2, rfl⟩
              simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
              have hget2_0 : fr2.env[f0.value]? = some (some (.int n)) := by
                rw [hf0]
                simp [fr2, fr1, Frame.succ, setVal_env_ne hndN.1.2.1, setVal_env_ne hndN.1.1, hget0]
              have hs3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) hat2 hget2_0
                (by rw [hsz2]; omega) (rest := rest) (s := s) (w := w')
              let fr3 := (fr2.setVal n3 (.int n)).succ
              have hsz3 : fr3.env.size = b.values.size := by simp [fr3, Frame.succ, setVal_env_size, hsz2]
              have hat3 : AtStmt fr3 blk0 ⟨sid4, .define n4 (.aggregateMake aggTy fields)⟩ :=
                ⟨hnf, hblkF ▸ h0, hst3, rfl⟩
              obtain ⟨o1, o2, o3, rfl, ho1, ho2, ho3⟩ := argVals_eq_3 hfields
              have hmapF : (#[o1, o2, o3] : Array Operand).mapM (fun o => fr3.value o.value) =
                  (pure #[.ptr e.addr, .int 0, .int n] : InterpM Fe.EVM.Env World (Array Value)) := by
                have hg1 : fr3.env[o1.value]? = some (some (.ptr e.addr)) := by
                  rw [ho1]; dsimp only [fr3, fr2, fr1, Frame.succ]
                  rw [setVal_env_ne hndN.2.1.2.1, setVal_env_ne hndN.2.1.1]
                  exact Fe.Link2.setVal_env_self (by rw [hszF]; omega)
                have hg2 : fr3.env[o2.value]? = some (some (.int 0)) := by
                  rw [ho2]; dsimp only [fr3, fr2, Frame.succ]
                  rw [setVal_env_ne hndN.2.2.1.1]
                  exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega)
                have hg3 : fr3.env[o3.value]? = some (some (.int n)) := by
                  rw [ho3]; dsimp only [fr3, Frame.succ]
                  exact Fe.Link2.setVal_env_self (by rw [hsz2]; omega)
                simp [Frame.value, hg1, hg2, hg3]
              have hs4 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I) hat3 hmapF
                (by rw [hsz3]; omega) (rest := rest) (s := s) (w := w')
              let fr4 := (fr3.setVal n4 (.agg #[.ptr e.addr, .int 0, .int n])).succ
              have hret : AtReturn fr4 (.agg #[.ptr e.addr, .int 0, .int n]) :=
                atReturn_of hnf (hblkF ▸ h0) hst4 htermEq rfl rfl rfl
                  (by dsimp only [RetVal, fr4, Frame.succ]; rw [hnret]; exact Fe.Link2.setVal_env_self (by rw [hsz3]; omega))
              exact ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretO,
                ⟨fr0, s, w, fr4, hent, hs1.trans (.step hs2 (.step hs3 (.single hs4))), hret⟩, hrel'⟩

            · simp [hbits] at hok
          | _ => simp at hok

theorem memBufEmpty_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv} {gU : String} {gN : FuncId} {st : Fe.Sonatina.H.State} {o : FOut}
  {G : W} {s : InterpState} {w : World} {rest : List Frame}
  (hok : memBufEmptyOk P S.module gU gN = true)
  (hrel : StRel G s w st)
    (hbud : st.heapReq < heapBudget)
    (hrun : ExecFunc S I gU [] st o) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
      G ≤ G' ∧
      G' = { G with heap := e :: G.heap, spent := G.spent } ∧
      (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
      e.addr = w.memory.size ∧ e.len = 0 ∧ e.block = st.blocks.size ∧
      st'.heapReq = st.heapReq ∧
      o = .ret [.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 0]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[] #[] rest s w
        (.agg #[.ptr e.addr, .int 0, .int 0]) s w' ∧
      StRel G' s w' st' := by
  unfold memBufEmptyOk at hok
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at hok
  | some pU =>
    cases hbN : bodyOf P gN with
    | none => simp [hu, hbN] at hok
    | some b =>
      rw [hu, hbN] at hok
      rcases pU with ⟨paramsU, b1⟩
      cases paramsU with
      | cons _ _ => simp at hok
      | nil =>
        dsimp only at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨hsb, _⟩, hmatch⟩ := hok
        split at hmatch; swap; · cases hmatch
        rename_i v1 sName wcU rv1 blk0 hb1Body hb1Term h0
        simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hmatch
        obtain ⟨⟨⟨_, hrv1⟩, _⟩, hsts⟩ := hmatch
        subst hrv1
        split at hsts; swap; · cases hsts
        rename_i sid0 n0 c0 sid1 n1 csW wcN argsW effW nret hstEq htermEq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
        obtain ⟨⟨⟨⟨⟨hn0, hn1⟩, hc0⟩, hcallW⟩, hnret⟩, hwcOk⟩ := hsts
        -- U execution
        obtain ⟨env0, henv0, hcase⟩ := uSingleBlock_ret hu hb1Term hrun
        have henv0' : env0 = {} := by
          unfold bindVals at henv0; simp at henv0; exact henv0.symm
        subst henv0'
        have hargsU : ([Fe.Sonatina.Operand.imm 256 0]).mapM (evalOp ({} : HEnv)) = some [.int 256 0] := by
          simp [evalOp]
        have hbud0 : st.heapReq + align32 0 < heapBudget := by simpa [align32] using hbud
        have hcallStep : ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry),
            G ≤ G' ∧ G' = { G with heap := e :: G.heap, spent := G.spent } ∧
            (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
            e.addr = w.memory.size ∧ e.len = 0 ∧ e.block = st.blocks.size ∧
            st'.heapReq = st.heapReq ∧
            o = .ret [.agg [.ptr st.blocks.size 0, .int 256 0, .int 256 0]] st' ∧
            ReturnsTo P (specHost regionLen creations) I wcN #[.int 0] #[]
              ({ ((frame0 gN b #[] s.cells.size).setVal n0 (.int 0)).succ with work := [], pending := some ⟨.define n1, #[]⟩ } :: rest) s w
              (.agg #[.ptr e.addr, .int 0, .int 0]) s w' ∧
            StRel G' s w' st' := by
          rcases hcase with ⟨env2, st2, vals, hbd1, ht1, hoEq⟩ | ⟨out, hbd1, _⟩
          · rw [hb1Body] at hbd1
            rcases hbody_call_step hbd1 hargsU with ⟨valsW, st1, env1, hcallU, hbv1, hrest1⟩ | ⟨outW, hcallU, hbad⟩
            · obtain ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretW, hretN, hrel'⟩ :=
                withCapacity_sound (regionLen := regionLen) (creations := creations)
                  (rest := { ((frame0 gN b #[] s.cells.size).setVal n0 (.int 0)).succ with work := [], pending := some ⟨.define n1, #[]⟩ } :: rest)
                  hwcOk hrel (by decide) hbud0 hcallU
              cases hretW
              have henv1 := bindVals_one_insert hbv1; subst henv1
              have hnil := hbody_nil_eq hrest1; cases hnil
              simp [stepTerm, evalOp] at ht1; subst ht1
              exact ⟨G', w', st2, e, hGle, by simpa [align32] using hGeq, hblksEq, haddr, by simpa [align32] using hlen, hblkE,
                by simpa [align32] using hreq', hoEq, hretN, hrel'⟩
            · cases hbad
          · rw [hb1Body] at hbd1
            rcases hbody_call_step hbd1 hargsU with ⟨valsW, st1, env1, hcallU, hbv1, hrest1⟩ | ⟨outW, hcallU, _⟩
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hretW, _, _⟩ :=
                withCapacity_sound (regionLen := regionLen) (creations := creations) (rest := []) hwcOk hrel (by decide) hbud0 hcallU
              cases hretW
              exact absurd (hbody_nil_eq hrest1) (by simp)
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hretW, _, _⟩ :=
                withCapacity_sound (regionLen := regionLen) (creations := creations) (rest := []) hwcOk hrel (by decide) hbud0 hcallU
              cases hretW
        obtain ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretO, hretN, hrel'⟩ := hcallStep
          -- N execution
        obtain ⟨hnf, hent0, hvsz⟩ := simpleBody_props hsb
        have hent := enterSimpleBody (host := specHost regionLen creations) (I := I) (args := #[]) (s := s) (w := w) hbN hsb rfl (by simp)
        let fr0 : Frame := frame0 gN b #[] s.cells.size
        have hblkF : fr0.block = 0 := by simp [fr0, frame0, hent0]
        have hstF : fr0.stmt = 0 := rfl
        have hszF : fr0.env.size = b.values.size := by simp [fr0, frame0]
        have hw0 : fr0.work = [] := rfl
        have hss0 : fr0.sessions = #[] := rfl
        have hbr0 : fr0.borrows = #[] := rfl
        obtain ⟨aW, rfl, rfl, haW⟩ := callArgsIs_1 hcallW
        have hst0 : blk0.statements[0]? = some ⟨sid0, .define n0 (.const c0)⟩ := by
          rw [← Array.getElem?_toList, hstEq]; rfl
        have hst1 : blk0.statements[1]? = some ⟨sid1, .define n1 (.call csW wcN #[aW] #[])⟩ := by
          rw [← Array.getElem?_toList, hstEq]; rfl
        have hst2 : blk0.statements[2]? = none := by
          rw [← Array.getElem?_toList, hstEq]; rfl
        have hwcBody : (nBodyOf P wcN).isSome = true := by
          unfold withCapacityOk bodyOf at hwcOk
          cases huW : uSingleBlock? S.module wcU <;> cases hbW : nBodyOf P wcN <;> simp [huW, hbW] at hwcOk
          rfl
        have hat0 : AtStmt fr0 blk0 ⟨sid0, .define n0 (.const c0)⟩ := ⟨hnf, hblkF ▸ h0, hstF ▸ hst0, hw0⟩
        have hs1 := step_define_const (host := specHost regionLen creations) (I := I) hat0
          (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc0)) (by rw [hszF]; omega)
          (rest := rest) (s := s) (w := w)
        let fr1 := (fr0.setVal n0 (.int 0)).succ
        have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, setVal_env_size, hszF]
        have hat1 : AtStmt fr1 blk0 ⟨sid1, .define n1 (.call csW wcN #[aW] #[])⟩ := ⟨hnf, hblkF ▸ h0, hst1, rfl⟩
        have hmapW : (#[aW] : Array Operand).mapM (fun o => fr1.value o.value) =
            (pure #[.int 0] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hg0 : fr1.env[aW.value]? = some (some (.int 0)) := by
            rw [haW]; exact Fe.Link2.setVal_env_self (by rw [hszF]; omega)
          simp [Frame.value, hg0]
        have hs2 := steps_call_body_define hat1 hmapW hwcBody (by rw [hsz1]; omega) rfl hretN
        let fr2 := (fr1.setVal n1 (.agg #[.ptr e.addr, .int 0, .int 0])).succ
        have hret : AtReturn fr2 (.agg #[.ptr e.addr, .int 0, .int 0]) :=
          atReturn_of hnf (hblkF ▸ h0) hst2 htermEq rfl rfl rfl
            (by dsimp only [RetVal, fr2, Frame.succ]; rw [hnret]; exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega))
        exact ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretO,
          ⟨fr0, s, w, fr2, hent, .step hs1 hs2, hret⟩, hrel'⟩
/-! ## 5. `MemSlice<u8>::empty` (N projection) vs U `alloc_bytes 0; cast` -/

/-- Clean slide-resume lemma for a suspended projection frame whose slide block is `[end acc]; return none`. -/
theorem steps_slide_end1 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {sFr suspInner cEnd : Frame} {blk1 : Block} {sid5 acc : Nat}
    {sE : InterpState} {wE : World} {restE : List Frame}
    (hnf : NoFlags sFr.body)
    (hblk : sFr.body.blocks[sFr.block]? = some blk1)
    (hstmt0 : blk1.statements[sFr.stmt]? = some ⟨sid5, .«end» acc⟩)
    (hstmt1 : blk1.statements[sFr.stmt + 1]? = none)
    (htm1 : blk1.terminator = .return none)
    (hwk : sFr.work = [])
    (hbr : sFr.borrows = #[])
    (hsess : sFr.sessions = #[(acc, suspInner, #[])])
    (hpendE : cEnd.pending = some ⟨.slide, #[]⟩)
    (hflE : NoFlags cEnd.body)
    (hblkE : ∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st)
    (hresumeInner : Steps P host I
      ⟨suspInner :: { sFr with sessions := #[], pending := some ⟨.slide, #[]⟩ } :: cEnd :: restE⟩ sE wE
      ⟨{ sFr with sessions := #[], pending := none, work := [] }.succ :: cEnd :: restE⟩ sE wE) :
    Steps P host I ⟨sFr :: cEnd :: restE⟩ sE wE
      ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE := by
  have hatEnd : AtStmt sFr blk1 ⟨sid5, .«end» acc⟩ := ⟨hnf, hblk, hstmt0, hwk⟩
  have hsEnd := steps_end_session hatEnd hsess hresumeInner
  let frEnd := { sFr with sessions := #[], pending := none, work := [] }.succ
  obtain ⟨blkCE, stCE, hblkCE, hstCE⟩ := hblkE
  have hsRet1 : StepTo P host I ⟨frEnd :: cEnd :: restE⟩ sE wE
      ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE := by
    unfold StepTo
    have hflE1 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := frEnd) hnf (.beforeTerminator frEnd.block)
    simp only [Sem.step, show frEnd.body.blocks[frEnd.block]? = some blk1 from hblk,
      show blk1.statements[frEnd.stmt]? = none from hstmt1, show frEnd.work = [] from rfl,
      expectSome_some, pure_bind, hflE1, execTerminator, htm1,
      show frEnd.sessions = #[] from rfl, show frEnd.borrows = #[] from hbr,
      Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpendE,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hsRet2 : StepTo P host I
      ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE
      ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE := by
    unfold StepTo
    simp only [Sem.step, hblkCE, expectSome_some, pure_bind, stepWork,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hsRet3 : StepTo P host I
      ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE
      ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE :=
    stepTo_finish (P := P) (host := host) (I := I) (fr := { cEnd with pending := none, work := [.finish] }) hflE hblkCE hstCE rfl
  exact hsEnd.trans (.step hsRet1 (.step hsRet2 (.single hsRet3)))

theorem memSliceEmpty_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {allocU castU : String} {gN : FuncId}
    {caller : Frame} {resV : ValueId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {oA oC : FOut} {rest : List Frame}
    (hok : memSliceEmptyNOk P S.module allocU castU gN = true)
    (hrel : StRel G s w st)
    (hbud : st.heapReq < heapBudget)
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st)
    (hrunA : ExecFunc S I allocU [.int 256 0] st oA) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry) (rt : RootInfo) (suspended : Frame),
      G ≤ G' ∧
      G' = { G with heap := e :: G.heap, spent := G.spent } ∧
      (∀ b < st.blocks.size, st'.blocks[b]? = st.blocks[b]?) ∧
      e.addr = w.memory.size ∧ e.len = 0 ∧ e.block = st.blocks.size ∧
      st'.heapReq = st.heapReq ∧
      oA = .ret [.ptr st.blocks.size 0] st' ∧
      (ExecFunc S I castU [.ptr st.blocks.size 0] st' oC → oC = .ret [.ptr st.blocks.size 0] st') ∧
      (let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr e.addr, .int 0])), tys := s.tys.push rt.ty }
       let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
       (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[] #[] s w fr0 s w ∧
         Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w') ∧
       (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
         cEnd.pending = some ⟨.slide, #[]⟩ →
         NoFlags cEnd.body →
         (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
         Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
           ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) ∧
       StRel G' s1 w' st') := by
  unfold memSliceEmptyNOk at hok
  cases hfn : P.funcs[gN]? with
  | none => simp [hfn] at hok
  | some fn =>
    rw [hfn] at hok; dsimp only at hok
    cases hfk : fn.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hok
    | body ow pr dr res b =>
      cases pr with
      | false => simp [hfk] at hok
      | true =>
        cases dr with
        | true => simp [hfk] at hok
        | false =>
          rw [hfk] at hok; dsimp only at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
          cases h0 : b.blocks[0]? with
          | none => simp [h0] at hblks
          | some blk0 =>
            cases h1 : b.blocks[1]? with
            | none => simp [h0, h1] at hblks
            | some blk1 =>
              rw [h0, h1] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
              obtain ⟨⟨_, hblk1Par⟩, hsts⟩ := hblks
              split at hsts; swap; · cases hsts
              rename_i sid0 n0 c0 sid1 n1 csA allocN argsA effA sid2 n2 csC castN argsC effC
                sid3 n3 c3 sid4 n4 csF frpN argsF effF opY aY sid5 acc4 hst0Eq htm0Eq hst1Eq htm1Eq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hsts
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, hn0⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hc0⟩, hcallA⟩, hcallC⟩, hc3⟩, hcallF⟩,
                hopY⟩, haY⟩, hacc4⟩, hallocOk⟩, hcastOk⟩, hfrpOk⟩ := hsts
              obtain ⟨aA, rfl, rfl, haA⟩ := callArgsIs_1 hcallA
              obtain ⟨aC, rfl, rfl, haC⟩ := callArgsIs_1 hcallC
              obtain ⟨aF0, aF1, rfl, rfl, haF0, haF1⟩ := callArgsIs_2 hcallF
              obtain ⟨hnf, hent0, hvsz⟩ := simpleBody_props hsb
              have hbodyOf : bodyOf P gN = some b := by unfold bodyOf nBodyOf; simp [hfn, hfk]
              have hent := enterSimpleBody (host := specHost regionLen creations) (I := I) (args := #[]) (s := s) (w := w) hbodyOf hsb rfl (by simp)
              let fr0 : Frame := frame0 gN b #[] s.cells.size
              have hblkF : fr0.block = 0 := by simp [fr0, frame0, hent0]
              have hstF : fr0.stmt = 0 := rfl
              have hszF : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hw0 : fr0.work = [] := rfl
              have hpe0 : fr0.pending = none := rfl
              have hss0 : fr0.sessions = #[] := rfl
              have hbr0 : fr0.borrows = #[] := rfl
              have hst0' : blk0.statements[0]? = some ⟨sid0, .define n0 (.const c0)⟩ := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hst1' : blk0.statements[1]? = some ⟨sid1, .define n1 (.call csA allocN #[aA] #[])⟩ := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hst2' : blk0.statements[2]? = some ⟨sid2, .define n2 (.call csC castN #[aC] #[])⟩ := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hst3' : blk0.statements[3]? = some ⟨sid3, .define n3 (.const c3)⟩ := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hst4' : blk0.statements[4]? = some ⟨sid4, .define n4 (.call csF frpN #[aF0, aF1] #[])⟩ := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hst5' : blk0.statements[5]? = none := by
                rw [← Array.getElem?_toList, hst0Eq]; rfl
              have hallocBody : (nBodyOf P allocN).isSome = true := by
                unfold allocBytesOk allocBytesNOk at hallocOk
                simp only [Bool.and_eq_true] at hallocOk
                cases hbA : nBodyOf P allocN with
                | none => simp [hbA] at hallocOk
                | some _ => rfl
              have hcastBody : (nBodyOf P castN).isSome = true := by
                unfold castIdOk bodyOf at hcastOk
                simp only [Bool.and_eq_true] at hcastOk
                cases hbC : nBodyOf P castN with
                | none => simp [hbC] at hcastOk
                | some _ => rfl
              have hfrpBody : (nBodyOf P frpN).isSome = true := by
                unfold fromRawPartsNOk at hfrpOk
                cases hbF : nBodyOf P frpN with
                | none => simp [hbF] at hfrpOk
                | some _ => rfl
              -- Step 0: const 0 -> n0
              have hat0 : AtStmt fr0 blk0 ⟨sid0, .define n0 (.const c0)⟩ := ⟨hnf, hblkF ▸ h0, hstF ▸ hst0', hw0⟩
              have hs0 := step_define_const (host := specHost regionLen creations) (I := I) hat0
                (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc0)) (by rw [hszF]; omega)
                (rest := caller :: rest) (s := s) (w := w)
              let fr1 := (fr0.setVal n0 (.int 0)).succ
              have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, setVal_env_size, hszF]
              have hbud0 : st.heapReq + align32 0 < heapBudget := by simpa [align32] using hbud
              obtain ⟨G', w', st', e, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretA, hretNA, hrel'⟩ :=
                allocBytes_sound (regionLen := regionLen) (creations := creations)
                  (rest := { fr1 with work := [], pending := some ⟨.define n1, #[]⟩ } :: caller :: rest)
                  hallocOk hrel (by decide) hbud0 hrunA
              have hcastU : ExecFunc S I castU [.ptr st.blocks.size 0] st' oC → oC = .ret [.ptr st.blocks.size 0] st' :=
                fun hc => Events.idWordU_sound (by unfold castIdOk at hcastOk; exact (Bool.and_eq_true _ _ |>.mp hcastOk).1) hc
              have hcastN : ∀ restC, ReturnsTo P (specHost regionLen creations) I castN #[.ptr e.addr] #[] restC s w' (.ptr e.addr) s w' :=
                fun _ => castIdN_sound (regionLen := regionLen) (creations := creations) hcastOk
              -- Step 1: call allocN [n0] -> n1
              have hat1 : AtStmt fr1 blk0 ⟨sid1, .define n1 (.call csA allocN #[aA] #[])⟩ := ⟨hnf, hblkF ▸ h0, hst1', rfl⟩
              have hmapA : (#[aA] : Array Operand).mapM (fun o => fr1.value o.value) =
                  (pure #[.int 0] : InterpM Fe.EVM.Env World (Array Value)) := by
                simp [Frame.value, haA, fr1, Frame.succ, Fe.Link2.setVal_env_self (by rw [hszF]; omega)]
              have hs1 := steps_call_body_define hat1 hmapA hallocBody (by rw [hsz1]; omega) rfl hretNA
              let fr2 := (fr1.setVal n1 (.ptr e.addr)).succ
              have hsz2 : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, setVal_env_size, hsz1]
              -- Step 2: call castN [n1] -> n2
              have hat2 : AtStmt fr2 blk0 ⟨sid2, .define n2 (.call csC castN #[aC] #[])⟩ := ⟨hnf, hblkF ▸ h0, hst2', rfl⟩
              have hmapC : (#[aC] : Array Operand).mapM (fun o => fr2.value o.value) =
                  (pure #[.ptr e.addr] : InterpM Fe.EVM.Env World (Array Value)) := by
                have hg1 : fr2.env[aC.value]? = some (some (.ptr e.addr)) := by
                  rw [haC]; exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega)
                simp [Frame.value, hg1]
              have hs2 := steps_call_body_define hat2 hmapC hcastBody (by rw [hsz2]; omega) rfl
                (hcastN ({ fr2 with work := [], pending := some ⟨.define n2, #[]⟩ } :: caller :: rest))
              let fr3 := (fr2.setVal n2 (.ptr e.addr)).succ
              have hsz3 : fr3.env.size = b.values.size := by simp [fr3, Frame.succ, setVal_env_size, hsz2]
              -- Step 3: const 0 -> n3
              have hat3 : AtStmt fr3 blk0 ⟨sid3, .define n3 (.const c3)⟩ := ⟨hnf, hblkF ▸ h0, hst3', rfl⟩
              have hs3 := step_define_const (host := specHost regionLen creations) (I := I) hat3
                (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc3)) (by rw [hsz3]; omega)
                (rest := caller :: rest) (s := s) (w := w')
              simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
              have hPre4 : ∃ fr4 : Frame,
                  Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨fr4 :: caller :: rest⟩ s w' ∧
                  fr4.body = b ∧ fr4.block = 0 ∧ fr4.stmt = 4 ∧ fr4.work = [] ∧
                  fr4.sessions = #[] ∧ fr4.borrows = #[] ∧ fr4.env.size = b.values.size ∧
                  fr4.env[aF0.value]? = some (some (.ptr e.addr)) ∧
                  fr4.env[aF1.value]? = some (some (.int 0)) := by
                refine ⟨(fr3.setVal n3 (.int 0)).succ, .step hs0 (hs1.trans (hs2.trans (.single hs3))),
                  rfl, by simp [fr3, fr2, fr1, Frame.succ, hblkF], rfl, rfl, rfl, rfl,
                  by simp [Frame.succ, setVal_env_size, hsz3], ?_, ?_⟩
                · rw [haF0]; dsimp only [fr3, Frame.succ]
                  rw [setVal_env_ne hnd.2.2.1.1]; exact Fe.Link2.setVal_env_self (by rw [hsz2]; omega)
                · rw [haF1]; dsimp only [Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz3]; omega)
              obtain ⟨fr4, hsPre4, hfr4_b, hfr4_blk, hfr4_st, hfr4_wk, hfr4_ss, hfr4_br, hsz4, hfr4_a0, hfr4_a1⟩ := hPre4
              -- Step 4: call frpN [n2, n3] -> n4 (projection yield!)
              have hat4 : AtStmt fr4 blk0 ⟨sid4, .define n4 (.call csF frpN #[aF0, aF1] #[])⟩ :=
                ⟨hfr4_b ▸ hnf, by rw [hfr4_b, hfr4_blk]; exact h0, by rw [hfr4_st]; exact hst4', hfr4_wk⟩
              have hmapF : (#[aF0, aF1] : Array Operand).mapM (fun o => fr4.value o.value) =
                  (pure #[.ptr e.addr, .int 0] : InterpM Fe.EVM.Env World (Array Value)) := by
                simp [Frame.value, hfr4_a0, hfr4_a1]
              let fr4Call : Frame := { fr4 with work := [], pending := some ⟨.define n4, #[]⟩ }
              have hnoSess4 : fr4Call.sessions.any (·.1 == n4) = false := by simp [fr4Call, hfr4_ss]
              obtain ⟨rt, suspFrp, ⟨frFrp0, hentFrp, hstepsFrp⟩, hresumeFrp⟩ :=
                fromRawPartsN_sound (regionLen := regionLen) (creations := creations) (I := I)
                  (caller := fr4Call) (resV := n4) (addr := e.addr) (len := 0) (s := s) (w := w') (rest := caller :: rest)
                  hfrpOk rfl hnoSess4 (by simp [fr4Call, hsz4]; omega) (hfr4_b ▸ hnf)
                  ⟨blk0, _, by rw [show fr4Call.body = b from hfr4_b, show fr4Call.block = 0 from hfr4_blk]; exact h0,
                    by rw [show fr4Call.stmt = 4 from hfr4_st]; exact hst4'⟩
              have hs4 : Steps P (specHost regionLen creations) I ⟨fr4 :: caller :: rest⟩ s w'
                  ⟨({ fr4Call with pending := none, sessions := fr4Call.sessions.push (n4, suspFrp, #[]) }.setVal n4 (.ref (.cell s.cells.size []))).succ :: caller :: rest⟩
                  { s with cells := s.cells.push (some (.agg #[.ptr e.addr, .int 0])), tys := s.tys.push rt.ty } w' :=
                steps_call_proj_yield hat4 hmapF hfrpBody hentFrp hstepsFrp
              -- Step 5: yield n4 to caller!
              let fr5 := ({ fr4Call with pending := none, sessions := fr4Call.sessions.push (n4, suspFrp, #[]) }.setVal n4 (.ref (.cell s.cells.size []))).succ
              let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr e.addr, .int 0])), tys := s.tys.push rt.ty }
              let suspSelf : Frame := { fr5 with block := 1, stmt := 0, work := [] }
              have hfr5Sess : fr5.sessions = #[(n4, suspFrp, #[])] := by simp [fr5, Frame.succ, Frame.setVal, fr4Call, hfr4_ss]
              have hfr5Val : fr5.env[opY.value]? = some (some (.ref (.cell s.cells.size []))) := by
                rw [hopY]; dsimp only [fr5, Frame.succ]; exact Fe.Link2.setVal_env_self (by simp [fr4Call, hsz4]; omega)
              have hst10 : blk1.statements[0]? = some ⟨sid5, .«end» acc4⟩ := by rw [← Array.getElem?_toList, hst1Eq]; rfl
              have hst11 : blk1.statements[1]? = none := by rw [← Array.getElem?_toList, hst1Eq]; rfl
              have hsYield : StepTo P (specHost regionLen creations) I ⟨fr5 :: caller :: rest⟩ s1 w'
                  ⟨({ caller with pending := none, sessions := caller.sessions.push (resV, suspSelf, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ :: rest⟩ s1 w' := by
                obtain ⟨blkC, stC, hblkC', hstC'⟩ := hblkC
                unfold StepTo
                have hfr5_b : fr5.body = b := hfr4_b
                have hfr5_blk : fr5.block = 0 := hfr4_blk
                have hfr5_st : fr5.stmt = 5 := by simp [fr5, Frame.succ, fr4Call, hfr4_st]
                have hbl5 : fr5.body.blocks[fr5.block]? = some blk0 := by rw [hfr5_b, hfr5_blk]; exact h0
                have hst5 : blk0.statements[fr5.stmt]? = none := by rw [hfr5_st]; exact hst5'
                have hfl1 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := fr5) (hfr5_b ▸ hnf) (.beforeTerminator fr5.block)
                have hfl2 := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := { fr5 with block := 1, stmt := 0, work := [] }) (hfr5_b ▸ hnf) (.blockStart 1)
                let caller1 : Frame := { caller with pending := none, sessions := caller.sessions.push (resV, suspSelf, #[]) }
                have hdefC : (caller1.define resV (.ref (.cell s.cells.size [])) : InterpM Fe.EVM.Env World Frame) =
                    pure (caller1.setVal resV (.ref (.cell s.cells.size []))) := define_eq hresV
                have hnxtC : ((caller1.setVal resV (.ref (.cell s.cells.size []))).next : InterpM Fe.EVM.Env World Frame) =
                    pure (caller1.setVal resV (.ref (.cell s.cells.size []))).succ :=
                  next_eq (fr := caller1.setVal resV (.ref (.cell s.cells.size []))) hflC hblkC' hstC'
                simp only [Sem.step, hbl5, hst5, show fr5.work = [] from rfl, expectSome_some, pure_bind,
                  hfl1, execTerminator, htm0Eq, Frame.value, hfr5Val, hpend, hnoSess, Bool.false_eq_true, ↓reduceIte,
                  jump, show fr5.body.blocks[1]? = some blk1 from hfr5_b ▸ h1,
                  hblk1Par, haY, Array.size_empty, bne_self_eq_false, Array.mapM_empty, ← Array.foldlM_toList,
                  Array.toList_zip, Array.toList_empty, List.zip_nil_left, List.foldlM_nil, hfl2]
                change ((do
                  let fr' ← caller1.define resV (.ref (.cell s.cells.size []))
                  let fr'' ← fr'.next
                  pure (Sum.inl ({ frames := fr'' :: rest } : Machine)) : InterpM Fe.EVM.Env World (Machine ⊕ Value)).run s1).run.exec I w' = _
                simp only [hdefC, pure_bind, hnxtC, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
              -- Resume lemma for suspSelf (opaque fr4 -> tiny depth!)
              have hresumeSelf : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
                  cEnd.pending = some ⟨.slide, #[]⟩ →
                  NoFlags cEnd.body →
                  (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
                  Steps P (specHost regionLen creations) I ⟨suspSelf :: cEnd :: restE⟩ sE wE
                    ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE := by
                intro cEnd sE wE restE hpendE hflE hblkE'
                have hst10' : blk1.statements[0]? = some ⟨sid5, .«end» n4⟩ := hacc4 ▸ hst10
                exact steps_slide_end1 (sFr := suspSelf) (hfr4_b ▸ hnf) (hfr4_b ▸ h1) hst10' hst11 htm1Eq rfl hfr4_br hfr5Sess
                  hpendE hflE hblkE'
                  (hresumeFrp { suspSelf with sessions := #[], pending := some ⟨.slide, #[]⟩ } sE wE (cEnd :: restE)
                    rfl (hfr4_b ▸ hnf) ⟨blk1, _, hfr4_b ▸ h1, hst10⟩)
              -- StRel preserved by pushing fresh cell into s
              have hrel1 : StRel G' s1 w' st' := hrel'.cellsAgree (fun e' he' => by
                obtain ⟨_, hxc, -⟩ := hrel'.objs.cell e' he'
                have hlt := (Array.getElem?_eq_some_iff.mp hxc).1
                simp [s1, Array.getElem?_push_lt hlt])
              have ha0z : align32 0 = 0 := rfl
              rw [ha0z, Nat.add_zero] at hGeq hreq'
              exact ⟨G', w', st', e, rt, suspSelf, hGle, hGeq, hblksEq, haddr, hlen, hblkE, hreq', hretA, hcastU,
                ⟨fr0, hent, hsPre4.trans (hs4.trans (.single hsYield))⟩,
                hresumeSelf, hrel1⟩

/-! ## 6. `Wei::as_wei` and `MemBuffer` field loads (`ptr`, `capacity`) -/

theorem asWei_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {wei cid : Nat} {path : List CellStep} {x : Value}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : asWeiOk P S.module gU gN = true)
    (_hwei : wei < 2 ^ 256)
    (hcell : s.cells[cid]? = some (some x))
    (hget : x.get path = .ok (.agg #[.int wei]))
    (hrun : ExecFunc S I gU [.agg [.int 256 wei]] st o) :
    o = .ret [.int 256 wei] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cid path)] #[] rest s w (.int wei) s w := by
  unfold asWeiOk at hok
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at hok
  | some pU =>
    cases hbN : bodyOf P gN with
    | none => simp [hu, hbN] at hok
    | some b =>
      rw [hu, hbN] at hok
      rcases pU with ⟨paramsU, b1⟩
      cases paramsU with
      | nil => simp at hok
      | cons p0 restP =>
        cases restP with
        | cons _ _ => simp at hok
        | nil =>
          rcases p0 with ⟨a0, t0⟩
          cases t0 with
          | struct sName =>
            dsimp only at hok; simp only [Bool.and_eq_true] at hok
            obtain ⟨hs1, hmatch⟩ := hok
            split at hmatch; swap; · cases hmatch
            rename_i v3 ea0 rv3 hb1Body hb1Term
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨⟨hea0, hrv3⟩, hflN⟩, hvf⟩ := hmatch
            subst ea0 rv3
            -- U execution
            obtain ⟨env0, henv0, hcase⟩ := uSingleBlock_ret hu hb1Term hrun
            have h1 := bindVals_empty_one henv0; subst h1
            have hext : stepInst S.ctx I (({} : HEnv).insert a0 (.agg [.int 256 wei])) st
                (.extractConst (.var a0) 0) = .ok [.int 256 wei] st := by
              simp [stepInst, evalOp]
            have hretO : o = .ret [.int 256 wei] st := by
              rcases hcase with ⟨env2, st2, vals, hbd1, ht1, hoEq⟩ | ⟨out, hbd1, _⟩
              · rw [hb1Body] at hbd1
                obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd1 hext
                have henv1 := bindVals_one_insert hbv1; subst henv1
                have hnil := hbody_nil_eq hrest1; cases hnil
                simp [stepTerm, evalOp] at ht1; subst ht1; exact hoEq
              · rw [hb1Body] at hbd1
                obtain ⟨_, _, hrest1⟩ := hbody_inst_ok hbd1 hext
                exact absurd (hbody_nil_eq hrest1) (by simp)
            refine ⟨hretO, ?_⟩
            -- N execution (works for arbitrary path!)
            unfold sliceFieldLoadNOk at hflN
            unfold bodyOf at hbN
            rw [hbN] at hflN; simp only [Bool.and_eq_true] at hflN
            obtain ⟨⟨hin, _⟩, hblk⟩ := hflN
            cases h0 : b.blocks[0]? with
            | none => simp [h0] at hblk
            | some blk0 =>
              rw [h0] at hblk; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
              obtain ⟨_, hsts⟩ := hblk
              split at hsts; swap; · cases hsts
              rename_i sid0 v1 pth0 pty0 mode0 opRet hstEq htermEq
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsts
              obtain ⟨⟨hv1, hopRet⟩, hpth⟩ := hsts
              cases hpL : pth0.toList with
              | nil => simp [hpL] at hpth
              | cons step0 restS =>
                cases restS with
                | cons _ _ => simp [hpL] at hpth
                | nil =>
                  cases step0 with
                  | field fidx =>
                    simp [hpL] at hpth; subst hpth
                    have hpthArr : pth0 = #[.field 0] := Array.toList_inj.mp hpL
                    subst hpthArr
                    obtain ⟨hnf, hent0, hvsz⟩ := simpleInputs0_props hin
                    have hent := enterSimple0_1_ref (host := specHost regionLen creations) (I := I) (ref := .cell cid path) (s := s) (w := w) hbN hin
                    let fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cid path))
                    have hblkF : fr0.block = 0 := by simp [fr0, frame0, Frame.setVal, hent0]
                    have hstF : fr0.stmt = 0 := rfl
                    have hszF : fr0.env.size = b.values.size := by simp [fr0, setVal_env_size, frame0]
                    have hget0 : fr0.env[0]? = some (some (.ref (.cell cid path))) := by unfold fr0; exact Fe.Link2.setVal_env_self (by simp [frame0]; exact hvsz)
                    have hw0 : fr0.work = [] := rfl
                    have hss0 : fr0.sessions = #[] := rfl
                    have hbr0 : fr0.borrows = #[] := rfl
                    obtain ⟨cinfo, ci, sty, si, fs, hvi0, hci0, hck0, hsi0, hsk0, hfi0⟩ := hasViewField_spec hvf
                    have hst0 : blk0.statements[0]? = some ⟨sid0, .define v1 (.load ⟨.capabilityTarget 0, #[.field 0], pty0⟩ mode0)⟩ := by
                      rw [← Array.getElem?_toList, hstEq]; rfl
                    have hst1 : blk0.statements[1]? = none := by
                      rw [← Array.getElem?_toList, hstEq]; rfl
                    have hat0 : AtStmt fr0 blk0 ⟨sid0, .define v1 (.load ⟨.capabilityTarget 0, #[.field 0], pty0⟩ mode0)⟩ :=
                      ⟨hnf, hblkF ▸ h0, hstF ▸ hst0, hw0⟩
                    have hft0 : (fieldTys si).bind (·[0]?) = some fs[0].ty := by
                      simp [fieldTys, hsk0, Array.getElem?_eq_getElem hfi0]
                    have hgetF : x.get (path ++ [.field 0]) = .ok (.int wei) := by
                      rw [value_get_append path [.field 0] x (.agg #[.int wei]) hget]; rfl
                    have hstep := steps_loadView1 (P := P) (host := specHost regionLen creations) (I := I) hat0 hget0 hvi0 hci0 hck0
                      hsi0 hft0 hcell hgetF (by rw [hszF]; omega) (rest := rest) (w := w)
                    let fr1 := (fr0.setVal v1 (.int wei)).succ
                    have hret : AtReturn fr1 (.int wei) :=
                      atReturn_of hnf (hblkF ▸ h0) hst1 htermEq rfl rfl rfl
                        (by dsimp only [RetVal, fr1, Frame.succ]; rw [hopRet]; exact Fe.Link2.setVal_env_self (by rw [hszF]; omega))
                    exact ⟨fr0, s, w, fr1, hent, hstep, hret⟩
                  | _ => simp [hpL] at hpth
          | _ => simp at hok

theorem memBufFieldLoadU_sound {S : HSection} {I : ExecutionEnv}
    {gU : String} {fidx objBlk : Nat} {val : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (huOk : memBufFieldLoadUOk S.module gU fidx = true)
    (hfidx : fidx = 0 ∨ fidx = 1 ∨ fidx = 2)
    (hobj : ObjBlock st objBlk 96)
    (hwr : (st.cellsAt objBlk (fidx * 32) 32).all MByte.written = true)
    (hld : st.load objBlk (fidx * 32) (.int 256) = some val)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [val] st := by
  unfold memBufFieldLoadUOk at huOk
  cases hu : uSingleBlock? S.module gU with
  | none => simp [hu] at huOk
  | some pU =>
    rw [hu] at huOk
    rcases pU with ⟨paramsU, b1⟩
    cases paramsU with
    | nil => simp at huOk
    | cons p0 restP =>
      cases restP with
      | cons _ _ => simp at huOk
      | nil =>
        rcases p0 with ⟨a0, t0⟩
        cases t0 with
        | objRef rt =>
          cases rt with
          | struct sName =>
            dsimp only at huOk; simp only [Bool.and_eq_true] at huOk
            obtain ⟨hbufS, hmatch⟩ := huOk
            split at hmatch; swap; · cases hmatch
            rename_i v3 psName pa0 pidx v4 la3 ra4 hb1Body hb1Term
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨⟨⟨hps, hpa⟩, hpidx⟩, hla⟩, hra⟩ := hmatch
            subst psName pa0 pidx la3 ra4
            obtain ⟨env0, henv0, hcase⟩ := uSingleBlock_ret hu hb1Term hrun
            have h1 := bindVals_empty_one henv0; subst h1
            have hlookup : S.ctx.structs.lookup sName = some [.int 256, .int 256, .int 256] := by
              unfold isBufStruct at hbufS; exact beq_iff_eq.mp hbufS
            have hgep : Fe.Sonatina.H.gepOffset S.ctx.structs st.word (.ptr (.struct sName)) [.int 256 0, .int 256 fidx] =
                some (fidx * 32) := by
              rcases hfidx with rfl | rfl | rfl <;>
                simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlookup,
                  Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
            obtain ⟨blk, hblk, hkind, hsz, _, _⟩ := hobj
            have hproj : stepInst S.ctx I (({} : HEnv).insert a0 (.ptr objBlk 0)) st
                (.objProj (.struct sName) (.var a0) [.imm 256 fidx]) = .ok [.ptr objBlk (fidx * 32)] st := by
              simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, hgep]
              rcases hfidx with rfl | rfl | rfl <;> decide
            have hload : stepInst S.ctx I ((({} : HEnv).insert a0 (.ptr objBlk 0)).insert v3 (.ptr objBlk (fidx * 32))) st
                (.objLoad (.int 256) (.var v3)) = .ok [val] st := by
              have hrng : st.range (.ptr objBlk (fidx * 32)) 32 = some (.at objBlk (fidx * 32)) := by
                simp only [Fe.Sonatina.H.State.range, hblk, hsz]
                have hle : fidx * 32 + 32 ≤ 96 := by rcases hfidx with rfl | rfl | rfl <;> omega
                simp [hle]
                rcases hfidx with rfl | rfl | rfl <;> decide
              have hht : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := by
                unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.Ty.hType]; decide
              have hsz32 : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := by
                unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.sizeOf]
              have hloadTy : st.loadTy S.ctx.structs objBlk Fe.Sonatina.H.sizeFuel (fidx * 32) (.int 256) = some (val, 32) := by
                unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.State.loadTy, hld]
              simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, hht, hsz32, hrng, hwr, hloadTy]
            rcases hcase with ⟨env2, st2, vals, hbd1, ht1, hoEq⟩ | ⟨out, hbd1, _⟩
            · rw [hb1Body] at hbd1
              obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd1 hproj
              have henv1 := bindVals_one_insert hbv1; subst henv1
              obtain ⟨env2', hbv2, hrest2⟩ := hbody_inst_ok hrest1 hload
              have henv2 := bindVals_one_insert hbv2; subst henv2
              have hnil := hbody_nil_eq hrest2; cases hnil
              simp [stepTerm, evalOp] at ht1; subst ht1; exact hoEq
            · rw [hb1Body] at hbd1
              obtain ⟨env1, hbv1, hrest1⟩ := hbody_inst_ok hbd1 hproj
              have henv1 := bindVals_one_insert hbv1; subst henv1
              obtain ⟨_, _, hrest2⟩ := hbody_inst_ok hrest1 hload
              exact absurd (hbody_nil_eq hrest2) (by simp)
          | _ => simp at huOk
        | _ => simp at huOk

theorem memBufFieldLoad_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {fidx objBlk c : Nat}
    {val : Fe.Sonatina.H.Val} {xs : Array Value} {fv : Value}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World}
    (hok : memBufFieldLoadOk P S.module gU gN fidx = true)
    (hfidx : fidx = 0 ∨ fidx = 1 ∨ fidx = 2)
    (hobj : ObjBlock st objBlk 96)
    (hwr : (st.cellsAt objBlk (fidx * 32) 32).all MByte.written = true)
    (hld : st.load objBlk (fidx * 32) (.int 256) = some val)
    (hc : s.cells[c]? = some (some (.agg xs))) (hget : xs[fidx]? = some fv)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    o = .ret [val] st ∧
    ∀ rest, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c [])] #[] rest s w fv s w := by
  unfold memBufFieldLoadOk at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨memBufFieldLoadU_sound hok.1 hfidx hobj hwr hld hrun,
    sliceFieldLoadN_sound hok.2 hc hget⟩

/-! ## 7. `MemBuffer::set_len` (`setLen_sound`) and `finish_raw_call` (`finishRawCall_sound`) -/

/-- Helper: storing a 256-bit word at field 1 (offset 32) of a 96-byte `ObjBlock` preserves `ObjBlock`,
    preserves fields 0 and 2, marks field 1 written, and preserves `StRel` when `objBlk` is not tracked in `G.objs`/`G.heap`. -/
theorem objStore_buf_field1 {st : Fe.Sonatina.H.State} {objBlk newLen : Nat} {G : W} {s : InterpState} {w : World}
    (hrel : StRel G s w st)
    (hobj : ObjBlock st objBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk) :
    let st' := st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 newLen).cells
    ObjBlock st' objBlk 96 ∧
    st'.blocks.size = st.blocks.size ∧
    (∀ b ≠ objBlk, st'.blocks[b]? = st.blocks[b]?) ∧
    st'.heapReq = st.heapReq ∧
    StRel G s w st' := by
  obtain ⟨blk, hblk, hkind, hsz, hbytesSz, hszLt⟩ := hobj
  let cs := (Fe.Sonatina.H.Val.int 256 newLen).cells
  have hwriteSz : (st.write (.at objBlk 32) cs).blocks.size = st.blocks.size :=
    Fe.Sonatina.H.write_blocks_size st objBlk 32 cs
  have hwriteNe : ∀ b ≠ objBlk, (st.write (.at objBlk 32) cs).blocks[b]? = st.blocks[b]? := by
    intro b hne
    rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b]? <;> simp [hne]
  have hobj' : ObjBlock (st.write (.at objBlk 32) cs) objBlk 96 := by
    rw [ObjBlock]
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hsz, by rw [Fe.Sonatina.H.foldl_set_size, hbytesSz], hszLt⟩
  refine ⟨hobj', hwriteSz, hwriteNe, rfl, StRel.writeUnrelated hrel hnoObj hnoHeap hnoWr⟩

theorem setLen_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {objBlk cid newLen cap : Nat} {ptrVal oldLenVal : Value}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : setLenOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hobj : ObjBlock st objBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk)
    (hwr2 : (st.cellsAt objBlk 64 32).all MByte.written = true)
    (hld2 : st.load objBlk 64 (.int 256) = some (.int 256 cap))
    (hle : newLen ≤ cap) (hcapLt : cap < 2 ^ 256)
    (hcell : s.cells[cid]? = some (some (.agg #[ptrVal, oldLenVal, .int cap])))
    (hrun : ExecFunc S I gU [.ptr objBlk 0, .int 256 newLen] st o) :
    let st' := st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 newLen).cells
    let s' : InterpState := { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int newLen, .int cap])) (Array.getElem?_eq_some_iff.mp hcell).1 }
    o = .ret [] st' ∧
    ObjBlock st' objBlk 96 ∧
    (∀ b ≠ objBlk, st'.blocks[b]? = st.blocks[b]?) ∧
    st'.heapReq = st.heapReq ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cid []), .int newLen] #[] rest s w unitValue s' w ∧
    StRel G s w st' := by
  unfold setLenOk at hok
  cases hfU : S.module.func? gU with
  | none => simp [hfU] at hok
  | some f =>
    cases hbN : bodyOf P gN with
    | none => simp [hfU, hbN] at hok
    | some b =>
      rw [hfU, hbN] at hok; dsimp only at hok
      cases hfp : f.params with
      | nil => simp [hfp] at hok
      | cons p0 rest0 =>
        cases rest0 with
        | nil => simp [hfp] at hok
        | cons p1 rest1 =>
          cases rest1 with
          | cons _ _ => simp [hfp] at hok
          | nil =>
            rcases p0 with ⟨a0, t0⟩; rcases p1 with ⟨a1, t1⟩
            cases t0 with
            | objRef rt =>
              cases rt with
              | struct sName =>
                cases t1 with
                | int bits =>
                  by_cases h256 : bits = 256
                  · subst h256
                    cases hhd : f.blocks.head? with
                    | none => simp [hfp, hhd] at hok
                    | some b0 =>
                      rw [hfp, hhd] at hok
                      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
                      obtain ⟨⟨⟨⟨⟨⟨⟨hbufS, hb0P⟩, hb0B⟩, hU⟩, hInN⟩, hcf2⟩, hcf1⟩, hNblks⟩ := hok
                      -- U execution
                      cases hrun with
                      | mk hfU' hhd' hbv hblksU =>
                        rw [hfU] at hfU'; cases hfU'
                        rw [hhd] at hhd'; cases hhd'
                        rw [hfp] at hbv
                        have henv0 := bindVals_empty_two hbv; subst henv0
                        cases hb0t : b0.term with
                        | base t =>
                          cases t with
                          | jump id1 =>
                            rw [hb0t] at hU; dsimp only at hU
                            cases hfb1 : f.block? id1 with
                            | none => simp [hfb1] at hU
                            | some b1 =>
                              rw [hfb1] at hU; simp only [Bool.and_eq_true, List.isEmpty_iff] at hU
                              obtain ⟨hb1P, hb1M⟩ := hU
                              split at hb1M; swap; · cases hb1M
                              rename_i v5 ps5 pa5 v6 lv5 v7 ca1 cv6 br7 id2 id3 hb1Body hb1Term
                              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1M
                              obtain ⟨⟨⟨⟨⟨⟨⟨hnd1, hps5⟩, hpa5⟩, hlv5⟩, hca1⟩, hcv6⟩, hbr7⟩, hf4⟩ := hb1M
                              subst ps5 pa5 lv5 ca1 cv6 br7
                              cases hfol : followEmptyJumps f 2 id3 with
                              | none => simp [hfol] at hf4
                              | some b4 =>
                                rw [hfol] at hf4; simp only [Bool.and_eq_true, List.isEmpty_iff] at hf4
                                obtain ⟨hb4P, hb4M⟩ := hf4
                                split at hb4M; swap; · cases hb4M
                                rename_i v11 ps11 pa11 sv11 sa1 hb4Body hb4Term
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb4M
                                obtain ⟨⟨⟨⟨hnd4, hps11⟩, hpa11⟩, hsv11⟩, hsa1⟩ := hb4M
                                subst ps11 pa11 sv11 sa1
                                have hlookup : S.ctx.structs.lookup sName = some [.int 256, .int 256, .int 256] := by
                                  unfold isBufStruct at hbufS; exact beq_iff_eq.mp hbufS
                                have ⟨blk, hblk, hkind, hsz, _, _⟩ := hobj
                                -- Step b0 -> b1
                                have hblks1 : ExecBlocks S I f ((({} : HEnv).insert a0 (.ptr objBlk 0)).insert a1 (.int 256 newLen)) (some b0.id) id1 st o := by
                                  rcases hblocks_step_noPhis (hblock_head_eq hhd) hb0P hblksU with
                                    ⟨_, _, _, hbd0, ht0, hr1⟩ | ⟨_, _, _, hbd0, ht0, _⟩ | ⟨_, _, _, hbd0, ht0, _⟩ | ⟨_, hbd0, _⟩
                                  · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0; exact hr1
                                  · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0
                                  · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0
                                  · rw [hb0B] at hbd0; cases hbd0
                                -- Step b1 -> b3
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hnd1
                                let env0 : HEnv := (({} : HEnv).insert a0 (.ptr objBlk 0)).insert a1 (.int 256 newLen)
                                have ha0e : env0[a0]? = some (.ptr objBlk 0) := by
                                  simp only [env0]; rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.1.1]
                                have hgep2 : Fe.Sonatina.H.gepOffset S.ctx.structs st.word (.ptr (.struct sName)) [.int 256 0, .int 256 2] = some 64 := by
                                  simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlookup,
                                    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
                                have hproj2 : stepInst S.ctx I env0 st (.objProj (.struct sName) (.var a0) [.imm 256 2]) =
                                    .ok [.ptr objBlk 64] st := by
                                  simp [stepInst, evalOp, ha0e, Fe.Sonatina.H.Val.isScalar, hgep2]
                                have hht256 : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := by
                                  unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.widths]
                                have hsz32 : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := by
                                  unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.sizeOf]
                                have hload2 : stepInst S.ctx I (env0.insert v5 (.ptr objBlk 64)) st (.objLoad (.int 256) (.var v5)) =
                                    .ok [.int 256 cap] st := by
                                  have hrng : st.range (.ptr objBlk 64) 32 = some (.at objBlk 64) := by
                                    simp [Fe.Sonatina.H.State.range, hblk, hsz]
                                  have hldTy : st.loadTy S.ctx.structs objBlk Fe.Sonatina.H.sizeFuel 64 (.int 256) = some (.int 256 cap, 32) := by
                                    unfold Fe.Sonatina.H.sizeFuel; simp [Fe.Sonatina.H.State.loadTy, hld2]
                                  simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, hht256, hsz32, hrng, hwr2, hldTy]
                                have ha1_1b : ((env0.insert v5 (.ptr objBlk 64)).insert v6 (.int 256 cap))[a1]? = some (.int 256 newLen) := by
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.2.1.2.1]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.2.1.1]
                                  simp [env0]
                                have hgt0 : stepInst S.ctx I ((env0.insert v5 (.ptr objBlk 64)).insert v6 (.int 256 cap)) st
                                    (.base (.cmp .gt (.var a1) (.var v6))) = .ok [.int 1 0] st := by
                                  have hcmpF : Fe.Sonatina.CmpOp.eval .gt 256 newLen cap = false := by
                                    simp [Fe.Sonatina.CmpOp.eval]; omega
                                  simp [stepInst, evalOp, ha1_1b, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                                    Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, hcmpF]
                                let env1c : HEnv := (((env0.insert v5 (.ptr objBlk 64)).insert v6 (.int 256 cap)).insert v7 (.int 1 0))
                                have hblks3 : ExecBlocks S I f env1c (some b1.id) id3 st o := by
                                  rcases hblocks_step_noPhis hfb1 hb1P hblks1 with
                                    ⟨_, _, _, hbd1, ht1, hr3⟩ | ⟨_, _, _, hbd1, ht1, _⟩ | ⟨_, _, _, hbd1, ht1, _⟩ | ⟨_, hbd1, _⟩
                                  · rw [hb1Body] at hbd1
                                    obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hproj2
                                    have := bindVals_one_insert hbv1a; subst this
                                    obtain ⟨_, hbv1b, hrest1b⟩ := hbody_inst_ok hrest1a hload2
                                    have := bindVals_one_insert hbv1b; subst this
                                    obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hgt0
                                    have := bindVals_one_insert hbv1c; subst this
                                    have hnil1 := hbody_nil_eq hrest1c; cases hnil1
                                    rw [hb1Term] at ht1
                                    simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                                      Fe.Sonatina.H.Val.word] at ht1
                                    subst ht1; exact hblock_id_eq hfb1 ▸ hr3
                                  · rw [hb1Body] at hbd1
                                    obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hproj2
                                    have := bindVals_one_insert hbv1a; subst this
                                    obtain ⟨_, hbv1b, hrest1b⟩ := hbody_inst_ok hrest1a hload2
                                    have := bindVals_one_insert hbv1b; subst this
                                    obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hgt0
                                    have := bindVals_one_insert hbv1c; subst this
                                    have hnil1 := hbody_nil_eq hrest1c; cases hnil1
                                    rw [hb1Term] at ht1
                                    simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                                      Fe.Sonatina.H.Val.word] at ht1
                                  · rw [hb1Body] at hbd1
                                    obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hproj2
                                    have := bindVals_one_insert hbv1a; subst this
                                    obtain ⟨_, hbv1b, hrest1b⟩ := hbody_inst_ok hrest1a hload2
                                    have := bindVals_one_insert hbv1b; subst this
                                    obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hgt0
                                    have := bindVals_one_insert hbv1c; subst this
                                    have hnil1 := hbody_nil_eq hrest1c; cases hnil1
                                    rw [hb1Term] at ht1
                                    simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                                      Fe.Sonatina.H.Val.word] at ht1
                                  · rw [hb1Body] at hbd1
                                    obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hproj2
                                    have := bindVals_one_insert hbv1a; subst this
                                    obtain ⟨_, hbv1b, hrest1b⟩ := hbody_inst_ok hrest1a hload2
                                    have := bindVals_one_insert hbv1b; subst this
                                    obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hgt0
                                    exact absurd (hbody_nil_eq hrest1c) (by simp)
                                obtain ⟨prev4, hblks4⟩ := followEmptyJumps_exec hfol hblks3
                                have hfb4 : f.block? b4.id = some b4 := followEmptyJumps_block? hfol
                                have ha0_1c : env1c[a0]? = some (.ptr objBlk 0) := by
                                  simp only [env1c]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.1.2.2.2.1]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.1.2.2.1]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.1.2.1]
                                  exact ha0e
                                have hgep1 : Fe.Sonatina.H.gepOffset S.ctx.structs st.word (.ptr (.struct sName)) [.int 256 0, .int 256 1] = some 32 := by
                                  simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlookup,
                                    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
                                have hproj1 : stepInst S.ctx I env1c st (.objProj (.struct sName) (.var a0) [.imm 256 1]) =
                                    .ok [.ptr objBlk 32] st := by
                                  simp [stepInst, evalOp, ha0_1c, Fe.Sonatina.H.Val.isScalar, hgep1]
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hnd4
                                let env4a : HEnv := env1c.insert v11 (.ptr objBlk 32)
                                have ha1_4a : env4a[a1]? = some (.int 256 newLen) := by
                                  simp only [env4a, env1c]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd4.2.1.1]
                                  rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hnd1.2.1.2.2.1]
                                  exact ha1_1b
                                have hstore1 : stepInst S.ctx I env4a st (.objStore (.int 256) (.var v11) (.var a1)) =
                                    .ok [] (st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 newLen).cells) := by
                                  have hrng : st.range (.ptr objBlk 32) 32 = some (.at objBlk 32) := by
                                    simp [Fe.Sonatina.H.State.range, hblk, hsz]
                                  have hfits : Fe.Sonatina.H.Val.fitsIn S.ctx.structs (.int 256 newLen) (.int 256) = true := by
                                    simp only [Fe.Sonatina.H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true (by omega : newLen < 2 ^ 256)]
                                  have hv11e : env4a[v11]? = some (.ptr objBlk 32) := by simp [env4a]
                                  simp [stepInst, evalOp, hv11e, ha1_4a, Fe.Sonatina.H.Val.isScalar, hht256, hfits, hsz32, hrng]
                                have hretO : o = .ret [] (st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 newLen).cells) := by
                                  rcases hblocks_step_noPhis hfb4 hb4P hblks4 with
                                    ⟨_, _, _, hbd4, ht4, _⟩ | ⟨_, _, _, hbd4, ht4, ho4⟩ | ⟨_, _, _, hbd4, ht4, _⟩ | ⟨_, hbd4, _⟩
                                  · rw [hb4Body] at hbd4
                                    obtain ⟨_, hbv4a, hrest4a⟩ := hbody_inst_ok hbd4 hproj1
                                    have := bindVals_one_insert hbv4a; subst this
                                    obtain ⟨_, hbv4b, hrest4b⟩ := hbody_inst_ok hrest4a hstore1
                                    have := bindVals_nil_keep hbv4b; subst this
                                    have hnil4 := hbody_nil_eq hrest4b; cases hnil4
                                    rw [hb4Term] at ht4; simp [stepTerm] at ht4
                                  · rw [hb4Body] at hbd4
                                    obtain ⟨_, hbv4a, hrest4a⟩ := hbody_inst_ok hbd4 hproj1
                                    have := bindVals_one_insert hbv4a; subst this
                                    obtain ⟨_, hbv4b, hrest4b⟩ := hbody_inst_ok hrest4a hstore1
                                    have := bindVals_nil_keep hbv4b; subst this
                                    have hnil4 := hbody_nil_eq hrest4b; cases hnil4
                                    rw [hb4Term] at ht4; simp [stepTerm] at ht4; subst ht4; exact ho4
                                  · rw [hb4Body] at hbd4
                                    obtain ⟨_, hbv4a, hrest4a⟩ := hbody_inst_ok hbd4 hproj1
                                    have := bindVals_one_insert hbv4a; subst this
                                    obtain ⟨_, hbv4b, hrest4b⟩ := hbody_inst_ok hrest4a hstore1
                                    have := bindVals_nil_keep hbv4b; subst this
                                    have hnil4 := hbody_nil_eq hrest4b; cases hnil4
                                    rw [hb4Term] at ht4; simp [stepTerm] at ht4
                                  · rw [hb4Body] at hbd4
                                    obtain ⟨_, hbv4a, hrest4a⟩ := hbody_inst_ok hbd4 hproj1
                                    have := bindVals_one_insert hbv4a; subst this
                                    obtain ⟨_, hbv4b, hrest4b⟩ := hbody_inst_ok hrest4a hstore1
                                    exact absurd (hbody_nil_eq hrest4b) (by simp)
                                obtain ⟨hobj', hsz', hne', hreq', hrel'⟩ := objStore_buf_field1 hrel hobj hnoObj hnoHeap hnoWr
                                refine ⟨hretO, hobj', hne', hreq', ?_, hrel'⟩
                                -- N execution of set_len
                                cases h0N : b.blocks[0]? with
                                | none => simp [h0N] at hNblks
                                | some blk0N =>
                                  cases h2N : b.blocks[2]? with
                                  | none => simp [h0N, h2N] at hNblks
                                  | some blk2N =>
                                    cases h3N : b.blocks[3]? with
                                    | none => simp [h0N, h2N, h3N] at hNblks
                                    | some blk3N =>
                                      rw [h0N, h2N, h3N] at hNblks
                                      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hNblks
                                      obtain ⟨⟨⟨_, hblk2Par⟩, hblk3Par⟩, hstsN⟩ := hNblks
                                      split at hstsN; swap; · cases hstsN
                                      rename_i sid2 n2 f1 sid3 n3 pth2 pty2 m3 sid4 n4 opL opR opCond tThen a2
                                        sid6 n6 sid7 n7 f6 a3 sid8 n8 f1' sidS pth1 pty1 opVal sid9 n9
                                        hst0N htm0N hst2N htm2N hst3N htm3N
                                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hstsN
                                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd0N, hn2⟩, hn3⟩, hn4⟩, hn6⟩, hn7⟩, hn8⟩, hn9⟩,
                                        hf1⟩, hn2Ty⟩, hpth2⟩, hopL⟩, hopR⟩, hopCond⟩, ha2⟩, hf6⟩, ha3⟩, hf1'⟩, hpth1⟩, hopVal⟩ := hstsN
                                      have hpth2' := projFieldIs_eq hpth2; subst hpth2'
                                      have hpth1' := projFieldIs_eq hpth1; subst hpth1'
                                      unfold bodyOf nBodyOf at hbN
                                      cases hfn : P.funcs[gN]? with
                                      | none => simp [hfn] at hbN
                                      | some func =>
                                        rw [hfn] at hbN; dsimp only at hbN
                                        cases hfk : func.kind with
                                        | intrinsic _ _ _ _ => simp [hfk] at hbN
                                        | body ow pr dr res b' =>
                                          rw [hfk] at hbN; simp at hbN; subst hbN
                                          obtain ⟨fr0, hent, hnf, hfr0_body, hblk0, hst0, hw0, hfr0_ss, hfr0_br, _, hsz0, hget0⟩ :=
                                            enterInputsShape (host := specHost regionLen creations) (I := I) hfn hfk hInN
                                              (args := #[.ref (.cell cid []), .int newLen]) rfl (by
                                                intro i pred ti hpi hpt hcap
                                                match i with
                                                | 0 => exact ⟨.cell cid [], rfl⟩
                                                | 1 =>
                                                  simp at hpi; subst hpi
                                                  rcases hcap with ⟨ck, T, hck⟩
                                                  simp [isNonCapTy, hck] at hpt
                                                | i + 2 => simp at hpi)
                                          have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cid []))) := hget0 0 (by decide)
                                          have hfr0_1 : fr0.env[1]? = some (some (.int newLen)) := hget0 1 (by decide)
                                          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd0N
                                          -- Block 0 -> Block 2 (abstracted to opaque frB2!)
                                          have hToB2 : ∃ frB2 : Frame,
                                              Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB2 :: rest⟩ s w ∧
                                              frB2.body = b' ∧ frB2.block = 2 ∧ frB2.stmt = 0 ∧ frB2.work = [] ∧
                                              frB2.sessions = #[] ∧ frB2.borrows = #[] ∧ frB2.env.size = b'.values.size ∧
                                              frB2.env[0]? = some (some (.ref (.cell cid []))) ∧
                                              frB2.env[1]? = some (some (.int newLen)) := by
                                            have hs0_0 : blk0N.statements[0]? = some ⟨sid2, .define n2 (.forward f1)⟩ := by rw [← Array.getElem?_toList, hst0N]; rfl
                                            have hs0_1 : blk0N.statements[1]? = some ⟨sid3, .define n3 (.load ⟨.capabilityTarget 0, #[.field 2], pty2⟩ m3)⟩ := by rw [← Array.getElem?_toList, hst0N]; rfl
                                            have hs0_2 : blk0N.statements[2]? = some ⟨sid4, .define n4 (.binary (.comp .gt) opL opR)⟩ := by rw [← Array.getElem?_toList, hst0N]; rfl
                                            have hs0_3 : blk0N.statements[3]? = none := by rw [← Array.getElem?_toList, hst0N]; rfl
                                            have hat0 : AtStmt fr0 blk0N ⟨sid2, .define n2 (.forward f1)⟩ :=
                                              ⟨hfr0_body ▸ hnf, by rw [hfr0_body, hblk0]; exact h0N, by rw [hst0]; exact hs0_0, hw0⟩
                                            have hStep0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                              hat0 (by rw [hf1]; exact hfr0_1) (by rw [hsz0]; omega) (rest := rest) (s := s) (w := w)
                                            let fr1 := (fr0.setVal n2 (.int newLen)).succ
                                            have hsz1 : fr1.env.size = b'.values.size := by simp [fr1, Frame.succ, setVal_env_size, hsz0]
                                            have hat1 : AtStmt fr1 blk0N ⟨sid3, .define n3 (.load ⟨.capabilityTarget 0, #[.field 2], pty2⟩ m3)⟩ :=
                                              ⟨hfr0_body ▸ hnf, by simp [fr1, Frame.succ, hfr0_body, hblk0, h0N], by simp [fr1, Frame.succ, hst0, hs0_1], rfl⟩
                                            obtain ⟨cinfo2, ci2, ck2, sty2, si2, fs2, hvi2, hci2, hck2, hsi2, hsk2, hfi2⟩ := hasCapField_spec hcf2
                                            have hft2 : (fieldTys si2).bind (·[2]?) = some fs2[2].ty := by
                                              simp [fieldTys, hsk2, Array.getElem?_eq_getElem hfi2]
                                            have hfr1_0 : fr1.env[0]? = some (some (.ref (.cell cid []))) := by
                                              dsimp only [fr1, Frame.succ]; rw [setVal_env_ne hnd0N.1.2.1]; exact hfr0_0
                                            have hStep1 := steps_loadView1 (P := P) (host := specHost regionLen creations) (I := I)
                                              hat1 hfr1_0 (hfr0_body ▸ hvi2) hci2 hck2 hsi2 hft2 hcell (by rfl) (by rw [hsz1]; omega) (rest := rest) (w := w)
                                            let fr2 := (fr1.setVal n3 (.int cap)).succ
                                            have hsz2 : fr2.env.size = b'.values.size := by simp [fr2, Frame.succ, setVal_env_size, hsz1]
                                            have hat2 : AtStmt fr2 blk0N ⟨sid4, .define n4 (.binary (.comp .gt) opL opR)⟩ :=
                                              ⟨hfr0_body ▸ hnf, by simp [fr2, fr1, Frame.succ, hfr0_body, hblk0, h0N], by simp [fr2, fr1, Frame.succ, hst0, hs0_2], rfl⟩
                                            have hfr2_L : fr2.env[opL.value]? = some (some (.int newLen)) := by
                                              rw [hopL]; dsimp only [fr2, fr1, Frame.succ]
                                              rw [setVal_env_ne hnd0N.2.2.1.1]; exact Fe.Link2.setVal_env_self (by rw [hsz0]; omega)
                                            have hfr2_R : fr2.env[opR.value]? = some (some (.int cap)) := by
                                              rw [hopR]; dsimp only [fr2, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega)
                                            obtain ⟨viN2, hviN2, htyN2⟩ : ∃ vi, b'.values[n2]? = some vi ∧ Fe.Link2.isIntTy P vi.ty 256 false = true := by
                                              cases hv : b'.values[n2]? with
                                              | none => simp [hv] at hn2Ty
                                              | some vi => simp [hv] at hn2Ty; exact ⟨vi, rfl, hn2Ty⟩
                                            have hStep2 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
                                              hat2 hfr2_L hfr2_R (by simp [fr2, fr1, Frame.succ, hfr0_body, hopL, hviN2]) htyN2 (by rw [hsz2]; omega)
                                              (rest := rest) (s := s) (w := w)
                                            let fr3 := (fr2.setVal n4 (.bool (decide ((newLen : Int) > (cap : Int))))).succ
                                            have hcondFalse : decide ((newLen : Int) > (cap : Int)) = false := decide_eq_false (by omega)
                                            have hfr3_C : fr3.env[opCond.value]? = some (some (.bool false)) := by
                                              rw [hopCond, ← hcondFalse]; dsimp only [fr3, Frame.succ]
                                              exact Fe.Link2.setVal_env_self (by rw [hsz2]; omega)
                                            have hStepBr := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                                              (hfr0_body ▸ hnf) (by simp [fr3, fr2, fr1, Frame.succ, hfr0_body, hblk0, h0N])
                                              (by simp [fr3, fr2, fr1, Frame.succ, hst0, hs0_3]) rfl htm0N hfr3_C
                                              (by simp [ha2]) (by simp [fr3, fr2, fr1, Frame.succ, hfr0_body, h2N]) hblk2Par
                                              (rest := rest) (s := s) (w := w)
                                            refine ⟨fr3.goto 2, .step hStep0 (hStep1.trans (.step hStep2 (.single hStepBr))),
                                              hfr0_body, rfl, rfl, rfl, hfr0_ss, hfr0_br,
                                              by simp [Frame.goto, fr3, Frame.succ, setVal_env_size, hsz2], ?_, ?_⟩
                                            · dsimp only [Frame.goto, fr3, fr2, fr1, Frame.succ]
                                              rw [setVal_env_ne hnd0N.1.2.2.2.1, setVal_env_ne hnd0N.1.2.2.1, setVal_env_ne hnd0N.1.2.1]
                                              exact hfr0_0
                                            · dsimp only [Frame.goto, fr3, fr2, fr1, Frame.succ]
                                              rw [setVal_env_ne hnd0N.2.1.2.2.1, setVal_env_ne hnd0N.2.1.2.1, setVal_env_ne hnd0N.2.1.1]
                                              exact hfr0_1
                                          obtain ⟨frB2, hsToB2, hB2_b, hB2_blk, hB2_st, hB2_wk, hB2_ss, hB2_br, hszB2, hB2_0, hB2_1⟩ := hToB2
                                          -- Block 2 -> Block 3 (abstracted to opaque frB3!)
                                          have hToB3 : ∃ frB3 : Frame,
                                              Steps P (specHost regionLen creations) I ⟨frB2 :: rest⟩ s w ⟨frB3 :: rest⟩ s w ∧
                                              frB3.body = b' ∧ frB3.block = 3 ∧ frB3.stmt = 0 ∧ frB3.work = [] ∧
                                              frB3.sessions = #[] ∧ frB3.borrows = #[] ∧ frB3.env.size = b'.values.size ∧
                                              frB3.env[0]? = some (some (.ref (.cell cid []))) ∧
                                              frB3.env[1]? = some (some (.int newLen)) := by
                                            have hs2_0 : blk2N.statements[0]? = some ⟨sid6, .define n6 (.const (.value .unit))⟩ := by rw [← Array.getElem?_toList, hst2N]; rfl
                                            have hs2_1 : blk2N.statements[1]? = some ⟨sid7, .define n7 (.forward f6)⟩ := by rw [← Array.getElem?_toList, hst2N]; rfl
                                            have hs2_2 : blk2N.statements[2]? = none := by rw [← Array.getElem?_toList, hst2N]; rfl
                                            have hStepB2_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                              (AtStmt.mk (hB2_b ▸ hnf) (by rw [hB2_b, hB2_blk]; exact h2N) (by rw [hB2_st]; exact hs2_0) hB2_wk)
                                              (evalExpr_sconstUnit rfl) (by rw [hszB2]; omega) (rest := rest) (s := s) (w := w)
                                            let frB2_1 := (frB2.setVal n6 unitValue).succ
                                            have hszB2_1 : frB2_1.env.size = b'.values.size := by simp [frB2_1, Frame.succ, setVal_env_size, hszB2]
                                            have hStepB2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                              (AtStmt.mk (fr := frB2_1) (hB2_b ▸ hnf) (by simp [frB2_1, Frame.succ, hB2_b, hB2_blk]; exact h2N) (by simp [frB2_1, Frame.succ, hB2_st]; exact hs2_1) rfl)
                                              (by rw [hf6]; dsimp only [frB2_1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB2]; omega))
                                              (by rw [hszB2_1]; omega) (rest := rest) (s := s) (w := w)
                                            let frB2_2 := (frB2_1.setVal n7 unitValue).succ
                                            have hStepG3 := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I) (fr := frB2_2)
                                              (hB2_b ▸ hnf) (by simp [frB2_2, frB2_1, Frame.succ, hB2_b, hB2_blk]; exact h2N)
                                              (by simpa [frB2_2, frB2_1, Frame.succ, hB2_st] using hs2_2) rfl
                                              (by rw [htm2N, ha3]) (by simp [frB2_2, frB2_1, Frame.succ, hB2_b]; exact h3N) hblk3Par
                                              (rest := rest) (s := s) (w := w)
                                            refine ⟨frB2_2.goto 3, .step hStepB2_0 (.step hStepB2_1 (.single hStepG3)),
                                              hB2_b, rfl, rfl, rfl, hB2_ss, hB2_br,
                                              by simp [Frame.goto, frB2_2, Frame.succ, setVal_env_size, hszB2_1], ?_, ?_⟩
                                            · dsimp only [Frame.goto, frB2_2, frB2_1, Frame.succ]
                                              rw [setVal_env_ne hnd0N.1.2.2.2.2.2.1, setVal_env_ne hnd0N.1.2.2.2.2.1]; exact hB2_0
                                            · dsimp only [Frame.goto, frB2_2, frB2_1, Frame.succ]
                                              rw [setVal_env_ne hnd0N.2.1.2.2.2.2.1, setVal_env_ne hnd0N.2.1.2.2.2.1]; exact hB2_1
                                          obtain ⟨frB3, hsToB3, hB3_b, hB3_blk, hB3_st, hB3_wk, hB3_ss, hB3_br, hszB3, hB3_0, hB3_1⟩ := hToB3
                                          -- Block 3: forward 1 -> n8; store cap 0 field 1 <- n8; const unit -> n9; return none
                                          have hs3_0 : blk3N.statements[0]? = some ⟨sid8, .define n8 (.forward f1')⟩ := by rw [← Array.getElem?_toList, hst3N]; rfl
                                          have hs3_1 : blk3N.statements[1]? = some ⟨sidS, .store ⟨.capabilityTarget 0, #[.field 1], pty1⟩ opVal⟩ := by rw [← Array.getElem?_toList, hst3N]; rfl
                                          have hs3_2 : blk3N.statements[2]? = some ⟨sid9, .define n9 (.const (.value .unit))⟩ := by rw [← Array.getElem?_toList, hst3N]; rfl
                                          have hs3_3 : blk3N.statements[3]? = none := by rw [← Array.getElem?_toList, hst3N]; rfl
                                          have hStepB3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                            (AtStmt.mk (hB3_b ▸ hnf) (by rw [hB3_b, hB3_blk]; exact h3N) (by rw [hB3_st]; exact hs3_0) hB3_wk)
                                            (by rw [hf1']; exact hB3_1) (by rw [hszB3]; omega) (rest := rest) (s := s) (w := w)
                                          let frB3_1 := (frB3.setVal n8 (.int newLen)).succ
                                          have hszB3_1 : frB3_1.env.size = b'.values.size := by simp [frB3_1, Frame.succ, setVal_env_size, hszB3]
                                          have hfrB3_1_0 : frB3_1.env[0]? = some (some (.ref (.cell cid []))) := by
                                            dsimp only [frB3_1, Frame.succ]; rw [setVal_env_ne hnd0N.1.2.2.2.2.2.2.1]; exact hB3_0
                                          have hfrB3_1_v : frB3_1.env[opVal.value]? = some (some (.int newLen)) := by
                                            rw [hopVal]; dsimp only [frB3_1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB3]; omega)
                                          obtain ⟨cinfo1, ci1, ck1, sty1, si1, fs1, hvi1, hci1, hck1, hsi1, hsk1, hfi1⟩ := hasCapField_spec hcf1
                                          have hStepB3_1 := steps_store_capField (P := P) (host := specHost regionLen creations) (I := I)
                                            (AtStmt.mk (fr := frB3_1) (hB3_b ▸ hnf) (by simp [frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N) (by simp [frB3_1, Frame.succ, hB3_st]; exact hs3_1) rfl)
                                            hfrB3_1_0 hfrB3_1_v (hB3_b ▸ hvi1) hci1 hck1 hsi1 hsk1 hfi1 hcell (by simp)
                                            (rest := rest) (w := w)
                                          let frB3_2 := frB3_1.succ
                                          let s' : InterpState := { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int newLen, .int cap])) (Array.getElem?_eq_some_iff.mp hcell).1 }
                                          have hsetArr : (#[ptrVal, oldLenVal, .int cap] : Array Value).set 1 (.int newLen) (by simp) =
                                              #[ptrVal, .int newLen, .int cap] := rfl
                                          rw [hsetArr] at hStepB3_1
                                          have hStepB3_2 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                                            (AtStmt.mk (fr := frB3_2) (hB3_b ▸ hnf) (by simp [frB3_2, frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N) (by simp [frB3_2, frB3_1, Frame.succ, hB3_st]; exact hs3_2) rfl)
                                            (evalExpr_sconstUnit rfl) (by simp [frB3_2, Frame.succ, hszB3_1]; omega)
                                            (rest := rest) (s := s') (w := w)
                                          let frB3_3 := (frB3_2.setVal n9 unitValue).succ
                                          have hretN : AtReturn frB3_3 unitValue :=
                                            atReturn_of (hB3_b ▸ hnf)
                                              (by simp [frB3_3, frB3_2, frB3_1, Frame.succ, hB3_b, hB3_blk, h3N])
                                              (by simp [frB3_3, frB3_2, frB3_1, Frame.succ, hB3_st, hs3_3]) htm3N rfl hB3_ss hB3_br rfl
                                          exact ⟨fr0, s, w, frB3_3, hent,
                                            hsToB2.trans (hsToB3.trans (.step hStepB3_0 (hStepB3_1.trans (.single hStepB3_2)))),
                                            hretN⟩
                          | _ => simp [hb0t] at hU
                        | _ => simp [hb0t] at hU
                  · simp [hfp, h256] at hok
                | _ => simp [hfp] at hok
              | _ => simp [hfp] at hok
            | _ => simp [hfp] at hok

end Fe.Link2.SendValue
