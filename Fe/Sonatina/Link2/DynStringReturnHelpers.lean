import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.DynStringMem
import Fe.Sonatina.Link2.DynStringLit
import Fe.Sonatina.Link2.EventsEncode
import Fe.Sonatina.Link2.EventsEncode2
import Fe.Sonatina.Link2.EventsEncode4
import Fe.Sonatina.Link2.EventsBodyHelpers
import Fe.Sonatina.Link2.SendValueHelpers

/-!
# Link 2 M5b: Helper soundness lemmas for dynamic ABI return (`return_value<Sol, DynString>`)

Proves soundness for all callees beneath `encode_field<Sol, DynString>` / `return_value<Sol, DynString>`:
- Panic-65 branches for `alloc_bytes` and `MemBuffer::new_uninit` when `n ≥ 2 ^ 64`,
- `StRel.zeroMem`, `zeroBytesN_sound`, and `memBufferNewN_sound` for arbitrary `n < 2 ^ 256`,
- `dynStringEncodedSize_sound`, `dynStringPayloadSize_sound`, `abiFieldSizeDyn_sound`,
  `abiSingleRootSizeDyn_sound`,
- `abiFrameLen_sound`, `copyRaw_sound`, `copySlice_sound`, `abiFrameCopyFrom_sound`,
- `dynStringEncodedSpanN_sound`, `dynStringEncode_sound`,
- `abiSingleRootHeadSize32N_sound`, `returnData_sound`, `returnBytes_sound`.
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events Fe.Link2.SendValue
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-! ### Section 1: Small shared step & structural helpers -/

theorem isTripleI256Struct_spec {U : HModule} {ty : Fe.Sonatina.Ty}
    (h : isTripleI256Struct U ty = true) :
    ∃ sName, ty = .struct sName ∧ U.structs.lookup sName = some [.int 256, .int 256, .int 256] := by
  unfold isTripleI256Struct at h
  cases ty with
  | struct sName =>
    dsimp only at h
    cases hl : U.structs.lookup sName with
    | none => simp [hl] at h
    | some fs =>
      rw [hl] at h
      rcases fs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩
      all_goals first
        | (cases t0 <;> cases t1 <;> cases t2 <;> simp at h;
           obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨sName, rfl, hl⟩)
        | simp at h
  | _ => simp at h

theorem isPairI256Struct_spec {U : HModule} {ty : Fe.Sonatina.Ty}
    (h : isPairI256Struct U ty = true) :
    ∃ sName, ty = .struct sName ∧ U.structs.lookup sName = some [.int 256, .int 256] := by
  unfold isPairI256Struct at h
  cases ty with
  | struct sName =>
    dsimp only at h
    cases hl : U.structs.lookup sName with
    | none => simp [hl] at h
    | some fs =>
      rw [hl] at h
      rcases fs with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩
      all_goals first
        | (cases t0 <;> cases t1 <;> simp at h;
           obtain ⟨rfl, rfl⟩ := h; exact ⟨sName, rfl, hl⟩)
        | simp at h
  | _ => simp at h

theorem pairI256_info {structs : List (String × List Fe.Sonatina.Ty)} {sName : String}
    (hl : structs.lookup sName = some [.int 256, .int 256]) :
    Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel (.struct sName) = true ∧
    Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel (.struct sName) = some 64 ∧
    (∀ v0 v1 : Fe.Sonatina.H.Val,
      v0.fitsIn structs (.int 256) = true → v1.fitsIn structs (.int 256) = true →
      (Fe.Sonatina.H.Val.agg [v0, v1]).fitsIn structs (.struct sName) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.Ty.hType, hl, Fe.Sonatina.H.widths]
  · simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.sizeOf, hl]
  · intro v0 v1 h0 h1
    simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hl, h0, h1]

theorem hasCapFieldDS_spec {P : Program} {b : Body} {v fidx : Nat}
    (h : hasCapFieldDS P b v fidx = true) :
    ∃ (vi : ValueInfo) (ti si : TypeInfo) (ck : CapabilityKind) (sty : TypeId)
      (fs : Array FieldInfo) (fi : FieldInfo),
      b.values[v]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .capability ck sty ∧
      P.types[sty]? = some si ∧ si.kind = .struct fs ∧ fs[fidx]? = some fi := by
  unfold hasCapFieldDS at h
  cases hvi : b.values[v]? with
  | none => simp [hvi] at h
  | some vi =>
    rw [hvi] at h; dsimp only at h
    cases hti : P.types[vi.ty]? with
    | none => simp [hti] at h
    | some ti =>
      rw [hti] at h; dsimp only at h
      cases htk : ti.kind with
      | capability ck sty =>
        rw [htk] at h; dsimp only at h
        cases hsi : P.types[sty]? with
        | none => simp [hsi] at h
        | some si =>
          rw [hsi] at h; dsimp only at h
          cases hsk : si.kind with
          | struct fs =>
            rw [hsk] at h; dsimp only at h
            simp only [decide_eq_true_eq] at h
            exact ⟨vi, ti, si, ck, sty, fs, fs[fidx], rfl, hti, htk, hsi, hsk, Array.getElem?_eq_getElem h⟩
          | _ => simp [hsk] at h
      | _ => simp [htk] at h

theorem steps_load_capField_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier fidx : ValueId} {pl : Fe.IR.Place} {md : ReadMode}
    {c : Nat} {vi : ValueInfo} {ti si : TypeInfo} {ck : CapabilityKind} {sty : TypeId}
    {fs : Array FieldInfo} {fi : FieldInfo} {fields : Array Value} {fv : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load pl md)⟩)
    (hplB : pl.base = .capabilityTarget carrier)
    (hplP : pl.path = #[.field fidx])
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c []))))
    (hvi : fr.body.values[carrier]? = some vi)
    (hti : P.types[vi.ty]? = some ti) (htk : ti.kind = .capability ck sty)
    (hsi : P.types[sty]? = some si) (hsk : si.kind = .struct fs) (hfi : fs[fidx]? = some fi)
    (hc : s.cells[c]? = some (some (.agg fields)))
    (hfv : fields[fidx]? = some fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  rcases pl with ⟨pb, pp, pty⟩
  dsimp only at hplB hplP; subst hplB hplP
  have hfts : fieldTys si = some (fs.map (·.ty)) := by simp [fieldTys, hsk]
  have hft : (fs.map (·.ty))[fidx]? = some fi.ty := by simp [hfi]
  exact steps_load_capField_gen hat hcar (by simp [hvi]) hti htk hc hsi hfts hft hfv hv

theorem hasCapTargetDS_spec {P : Program} {b : Body} {v : ValueId}
    (h : hasCapTargetDS P b v = true) :
    ∃ vi ti ck sty, b.values[v]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .capability ck sty := by
  unfold hasCapTargetDS at h
  cases hvi : b.values[v]? with
  | none => simp [hvi] at h
  | some vi =>
    rw [hvi] at h; dsimp only at h
    cases hti : P.types[vi.ty]? with
    | none => simp [hti] at h
    | some ti =>
      rw [hti] at h; dsimp only at h
      cases htk : ti.kind with
      | capability ck sty => exact ⟨vi, ti, ck, sty, rfl, hti, htk⟩
      | _ => simp [htk] at h

theorem isU256Val_spec {P : Program} {b : Body} {v : ValueId}
    (h : isU256Val P b v = true) :
    ∃ vi ti, b.values[v]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .int 256 false := by
  unfold isU256Val at h
  cases hvi : b.values[v]? with
  | none => simp [hvi] at h
  | some vi =>
    rw [hvi] at h; dsimp only at h
    obtain ⟨ti, hti, htk⟩ := Events.isIntTy_spec h
    exact ⟨vi, ti, rfl, hti, htk⟩

theorem isAnyIntVal_spec {P : Program} {b : Body} {v : ValueId}
    (h : isAnyIntVal P b v = true) :
    ∃ vi ti bits signed, b.values[v]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .int bits signed := by
  unfold isAnyIntVal at h
  cases hvi : b.values[v]? with
  | none => simp [hvi] at h
  | some vi =>
    rw [hvi] at h; dsimp only at h
    cases hti : P.types[vi.ty]? with
    | none => simp [hti] at h
    | some ti =>
      rw [hti] at h; dsimp only at h
      cases htk : ti.kind with
      | int bits signed => exact ⟨vi, ti, bits, signed, rfl, hti, htk⟩
      | _ => simp [htk] at h

theorem env_get_ne {env : HEnv} {v w : Nat} {x : Fe.Sonatina.H.Val} (hne : v ≠ w) :
    (env.insert v x)[w]? = env[w]? := by
  rw [Std.TreeMap.getElem?_insert]; simp [hne]

theorem bindVals_one_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {v : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val}
    (hbv : bindVals structs env [(v, ty)] [x] = some env') :
    env' = env.insert v x := by
  unfold bindVals at hbv
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hbv
  split at hbv; swap; · cases hbv
  simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv
  exact hbv.symm

theorem bindVals_two_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {v0 v1 : Nat} {ty0 ty1 : Fe.Sonatina.Ty} {x0 x1 : Fe.Sonatina.H.Val}
    (hbv : bindVals structs env [(v0, ty0), (v1, ty1)] [x0, x1] = some env') :
    env' = (env.insert v0 x0).insert v1 x1 := by
  unfold bindVals at hbv
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hbv
  split at hbv; swap; · cases hbv
  simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv
  exact hbv.symm

theorem bindVals_three_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {v0 v1 v2 : Nat} {ty0 ty1 ty2 : Fe.Sonatina.Ty} {x0 x1 x2 : Fe.Sonatina.H.Val}
    (hbv : bindVals structs env [(v0, ty0), (v1, ty1), (v2, ty2)] [x0, x1, x2] = some env') :
    env' = ((env.insert v0 x0).insert v1 x1).insert v2 x2 := by
  unfold bindVals at hbv
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hbv
  split at hbv; swap; · cases hbv
  simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv
  exact hbv.symm

theorem bindVals_nil_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    (hbv : bindVals structs env [] [] = some env') : env' = env := by
  simp [bindVals] at hbv
  exact hbv.symm

theorem hbody_nil_eq {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {bo : BOut}
    (h : ExecBody S I env [] st bo) : bo = .cont env st := by
  cases h; rfl

theorem hbody_inst_step {S : HSection} {I : ExecutionEnv} {env : HEnv} {st st1 : Fe.Sonatina.H.State}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {inst : HInst} {rest : List HStmt}
    {vals : List Fe.Sonatina.H.Val} {bo : BOut}
    (h : ExecBody S I env (⟨dsts, inst⟩ :: rest) st bo)
    (hi : stepInst S.ctx I env st inst = .ok vals st1)
    (hns : ¬ (∃ t, inst = .base (.alloca t)) ∧ ¬ (∃ t, inst = .objAlloc t) ∧
           ¬ (∃ o, inst = .base (.malloc o)) ∧ ¬ (∃ g as, inst = .base (.call g as))) :
    ∃ env1, bindVals S.module.structs env dsts vals = some env1 ∧ ExecBody S I env1 rest st1 bo := by
  cases h with
  | step hi' hbv hr => rw [hi] at hi'; cases hi'; exact ⟨_, hbv, hr⟩
  | exit hi' => rw [hi] at hi'; cases hi'
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hsi _ _ _ _ _ => exact absurd ⟨_, hsi⟩ hns.1
  | objAlloc hsi _ _ _ _ _ => exact absurd ⟨_, hsi⟩ hns.2.1
  | malloc hsi _ _ _ _ _ _ _ => exact absurd ⟨_, hsi⟩ hns.2.2.1
  | exhausted hsi _ _ _ => exact absurd ⟨_, hsi⟩ hns.2.2.1
  | call hsi _ _ _ _ => exact absurd ⟨_, _, hsi⟩ hns.2.2.2
  | callHalt hsi _ _ => exact absurd ⟨_, _, hsi⟩ hns.2.2.2

theorem hbody_call_step {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {vs : List Fe.Sonatina.H.Val} {rest : List HStmt} {bo : BOut}
    (h : ExecBody S I env (⟨dsts, .base (.call g ops)⟩ :: rest) st bo)
    (hev : ops.mapM (evalOp env) = some vs) :
    (∃ vals st1 env1, ExecFunc S I g vs st (.ret vals st1) ∧
      bindVals S.module.structs env dsts vals = some env1 ∧ ExecBody S I env1 rest st1 bo) ∨
    (∃ out, ExecFunc S I g vs st (.halt out) ∧ bo = .halt out) := by
  cases h with
  | step hi _ _ => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hsi _ _ _ _ _ => cases hsi
  | objAlloc hsi _ _ _ _ _ => cases hsi
  | malloc hsi _ _ _ _ _ _ _ => cases hsi
  | exhausted hsi _ _ _ => cases hsi
  | call hsi hev' hfc hbv hr =>
    cases hsi; rw [hev] at hev'; cases hev'
    exact .inl ⟨_, _, _, hfc, hbv, hr⟩
  | callHalt hsi hev' hfc =>
    cases hsi; rw [hev] at hev'; cases hev'
    exact .inr ⟨_, hfc, rfl⟩

theorem hbody_objAlloc_step {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {ty : Fe.Sonatina.Ty} {n : Nat} {rest : List HStmt} {bo : BOut}
    (h : ExecBody S I env (⟨dsts, .objAlloc ty⟩ :: rest) st bo)
    (hsz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n) :
    ∃ addr fresh env1, fresh.length = n ∧
      bindVals S.module.structs env dsts [.ptr st.blocks.size 0] = some env1 ∧
      ExecBody S I env1 rest (st.allocObj n addr fresh) bo := by
  cases h with
  | step hi _ _ => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hsi _ _ _ _ _ => cases hsi
  | malloc hsi _ _ _ _ _ _ _ => cases hsi
  | exhausted hsi _ _ _ => cases hsi
  | call hsi _ _ _ _ => cases hsi
  | callHalt hsi _ _ => cases hsi
  | objAlloc hsi hn _ hf hbv hr =>
    cases hsi; rw [hsz] at hn; cases hn
    exact ⟨_, _, _, hf, hbv, hr⟩

private theorem blocks_write_at_ne (st : Fe.Sonatina.H.State) (b o : Nat) (cs : List MByte) (k : Nat) (hne : b ≠ k) :
    (st.write (.at b o) cs).blocks[k]? = st.blocks[k]? := by
  simp [Fe.Sonatina.H.State.write, Array.getElem?_modify, hne]

theorem scalarArgs_3_nonRef {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {p0 p1 p2 : TypeId} {v0 v1 v2 : Value}
    (hnr0 : ¬ ∃ r, v0 = .ref r) (hnr1 : ¬ ∃ r, v1 = .ref r) (hnr2 : ¬ ∃ r, v2 = .ref r)
    (hp0 : P.types[p0]?.isSome = true) (hp1 : P.types[p1]?.isSome = true) (hp2 : P.types[p2]?.isSome = true) :
    (scalarArgs P host false #[p0, p1, p2] #[v0, v1, v2] :
        InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P p0, unwrapViewTy P p1, unwrapViewTy P p2], #[v0, v1, v2]) := by
  have h1 : ∀ (p : TypeId) (v : Value), (¬ ∃ r, v = .ref r) → P.types[p]?.isSome = true →
      (do
        match (← typeInfo P p).kind, v with
        | .capability _ target, .ref r =>
          if false then pure (target, v) else pure (target, ← loadRef P host r target)
        | .capability _ target, arg => pure (target, arg)
        | _, arg => pure (p, arg) : InterpM Fe.EVM.Env World (TypeId × Value)) =
      pure (unwrapViewTy P p, v) := by
    intro p v hnr hp
    cases h : P.types[p]? with
    | none => simp [h] at hp
    | some ti =>
      simp only [typeInfo, h, expectSome_some, pure_bind]
      cases hk : ti.kind with
      | capability ck target =>
        cases v with
        | ref r => exact absurd ⟨r, rfl⟩ hnr
        | _ => simp [unwrapViewTy, h, hk]
      | _ => simp [unwrapViewTy, h, hk]
  have hzip : ∀ (f : TypeId × Value → InterpM Fe.EVM.Env World (TypeId × Value)) (l : List (TypeId × Value)),
      (∀ x ∈ l, f x = pure (unwrapViewTy P x.1, x.2)) →
      l.mapM f = pure (l.map fun x => (unwrapViewTy P x.1, x.2)) := by
    intro f l; induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hall
      simp only [List.mapM_cons, hall hd List.mem_cons_self, pure_bind,
        ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)), List.map_cons]
  unfold scalarArgs
  rw [Array.mapM_eq_mapM_toList]
  have hz : (#[p0, p1, p2].zip #[v0, v1, v2]).toList = [(p0, v0), (p1, v1), (p2, v2)] := by
    simp []
  rw [hz, hzip]
  · simp [map_pure]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1 p0 v0 hnr0 hp0
    · exact h1 p1 v1 hnr1 hp1
    · exact h1 p2 v2 hnr2 hp2

theorem step_call_panicCode {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {sp : String} {pcN : FuncId}
    {a0 : Fe.IR.Operand} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId} {fn : Func}
    {code : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call sp pcN #[a0] #[])⟩)
    (hfn : P.funcs[pcN]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin .PanicCode) ps res ta)
    (hpsz : ps.size = 1) (hp0 : isIntTy P (unwrapViewTy P ps[0]!) 256 false = true)
    (ha0 : fr.env[a0.value]? = some (some (.int code)))
    (hcode : code < 2 ^ 256) :
    StepExits P (specHost regionLen creations) I ⟨fr :: rest⟩ s w (.panic code) := by
  have hps0 : ps = #[ps[0]!] := array_eq_singleton hpsz (array_getElem?_bang (a := ps) (i := 0) (by omega))
  have hwt : wordTy? P ps[0]! = some (unwrapViewTy P ps[0]!) := by
    have hscT : scalarTy? P (unwrapViewTy P ps[0]!) = true := by
      obtain ⟨ti, hti, htk⟩ := Events.isIntTy_spec hp0
      simp [scalarTy?, hti, htk]
    cases h : P.types[ps[0]!]? with
    | none =>
      have hne := isIntTy_unwrap_isSome hp0
      simp [h] at hne
    | some ti =>
      cases hk : ti.kind with
      | capability ck tg =>
        have huw : unwrapViewTy P ps[0]! = tg := by simp [unwrapViewTy, h, hk]
        rw [huw] at hscT ⊢
        simp [wordTy?, h, hk, hscT]
      | _ =>
        have huw : unwrapViewTy P ps[0]! = ps[0]! := by simp [unwrapViewTy, h, hk]
        rw [huw] at hscT ⊢
        simp [wordTy?, h, hk, hscT]
  have hmod : ((code : Int) % (wordMod : Int)).toNat = code := by
    have hw : (wordMod : Int) = (2 ^ 256 : Nat) := rfl
    rw [hw, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hcode)]
    exact Int.toNat_natCast _
  rw [← hmod]
  exact stepExits_panicCode P (specHost regionLen creations) I hat hfn (hps0 ▸ hfk) hwt ha0

theorem step_call_mcopy {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {sp : String} {mcN : FuncId}
    {a0 a1 a2 : Fe.IR.Operand} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId} {fn : Func}
    {dst src len : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call sp mcN #[a0, a1, a2] #[])⟩)
    (hfn : P.funcs[mcN]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin .Mcopy) ps res ta)
    (hpsz : ps.size = 3)
    (hp0 : isPtrTy P (unwrapViewTy P ps[0]!) = true)
    (hp1 : isPtrTy P (unwrapViewTy P ps[1]!) = true)
    (hp2 : isIntTy P (unwrapViewTy P ps[2]!) 256 false = true)
    (ha0 : fr.env[a0.value]? = some (some (.ptr dst)))
    (ha1 : fr.env[a1.value]? = some (some (.ptr src)))
    (ha2 : fr.env[a2.value]? = some (some (.int len)))
    (hdst : dst < 2 ^ 256) (_hsrc : src < 2 ^ 256) (hlen : len < 2 ^ 256)
    (hfit : src + len ≤ w.memory.size)
    (hv : v < fr.env.size) :
    let bs := w.memory.readWithPadding src len
    let w' : World := { w with memory := bs.write 0 w.memory dst len }
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v .unit).succ :: rest⟩ s w' := by
  intro bs w'
  have hpsEq : ps = #[ps[0]!, ps[1]!, ps[2]!] := by
    rcases ps with ⟨l⟩
    rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hpsz ⊢
  have hargs : (#[a0, a1, a2] : Array Fe.IR.Operand).mapM (fun o => fr.value o.value) =
      (pure #[.ptr dst, .ptr src, .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
    rw [Array.mapM_eq_mapM_toList]
    simp [List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1, ha2]
  have hsc : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!, ps[2]!] #[.ptr dst, .ptr src, .int len] :
      InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!, unwrapViewTy P ps[2]!],
            #[.ptr dst, .ptr src, .int len]) :=
    scalarArgs_3_nonRef (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      (isPtrTy_unwrap_isSome hp0) (isPtrTy_unwrap_isSome hp1) (isIntTy_unwrap_isSome hp2)
  have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := dst) hp0
  have htw1 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[1]!) (addr := src) hp1
  have htw2 := toWord_int (P := P) (ty := unwrapViewTy P ps[2]!) (n := len) hp2 hlen
  have hbsSz : bs.size = len := readWithPadding_size_of_le w.memory src len hfit
  have hmcExec :
      ((intrinsic P (specHost regionLen creations) (.builtin .Mcopy) ps res ta
          #[.ptr dst, .ptr src, .int len]).run s).run.exec I w =
      some (.ok (.ok (unitValue, s), w')) := by
    unfold intrinsic
    rw [hpsEq]
    have hmr : ((specHost regionLen creations).memRead src len).exec I w = some (.ok (bs, w)) := by
      dsimp only [specHost]
      simp [Fe.M.exec_get, bs]
    have hmw : ((specHost regionLen creations).memWrite dst bs).exec I w = some (.ok ((), w')) := by
      dsimp only [specHost, Fe.EVM.mstoreBytes]
      simp [Fe.M.exec_modify, UInt256.toNat_ofNat_of_lt hdst, hbsSz, w']
    simp only [show (#[ps[0]!, ps[1]!, ps[2]!].size != #[Value.ptr dst, Value.ptr src, Value.int len].size) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
      show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!, unwrapViewTy P ps[2]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
      show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!, unwrapViewTy P ps[2]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
      show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!, unwrapViewTy P ps[2]!])[2]? = some (unwrapViewTy P ps[2]!) from rfl,
      show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
      
      
      show (#[Value.ptr dst, Value.ptr src, Value.int len])[0]? = some (.ptr dst) from rfl,
      show (#[Value.ptr dst, Value.ptr src, Value.int len])[1]? = some (.ptr src) from rfl,
      show (#[Value.ptr dst, Value.ptr src, Value.int len])[2]? = some (.int len) from rfl,
      htw0, htw1, htw2, go_bind, go_liftHost, go_pure, Fe.M.exec_bind, hmr, Fe.M.exec_pure, hmw, unitValue]
  have hsc' : (scalarArgs P (specHost regionLen creations) false ps #[.ptr dst, .ptr src, .int len] :
      InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!, unwrapViewTy P ps[2]!],
            #[.ptr dst, .ptr src, .int len]) := by
    conv_lhs => rw [hpsEq]
    exact hsc
  have hnh : Fe.IR.Builtin.Mcopy ≠ .ReturnData ∧ Fe.IR.Builtin.Mcopy ≠ .ReturnWord ∧
      Fe.IR.Builtin.Mcopy ≠ .Stop ∧ Fe.IR.Builtin.Mcopy ≠ .SelfDestruct ∧ Fe.IR.Builtin.Mcopy ≠ .Clear :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact step_call_builtin_define hat hargs hfn hfk hnh hsc' hmcExec hv

theorem step_define_scalarCast_u256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {op : Fe.IR.Operand} {dstTy : TypeId}
    {n : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.scalarCast op dstTy)⟩)
    (hsrc : isAnyIntVal P fr.body op.value = true)
    (hdst : isIntTy P dstTy 256 false = true)
    (hop : fr.env[op.value]? = some (some (.int n)))
    (hn : n < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int n)).succ :: rest⟩ s w := by
  obtain ⟨vi, tiS, bitsS, sgnS, hvi, htiS, htkS⟩ := isAnyIntVal_spec hsrc
  obtain ⟨tiD, htiD, htkD⟩ := Events.isIntTy_spec hdst
  have hwrap : (Sem.IntTy.mk 256 false).wrap (n : Int) = (n : Int) := by
    simp [Sem.IntTy.wrap, Sem.IntTy.pattern, Sem.IntTy.ofPattern]
    omega
  have hvt : (fr.valueTy op.value : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hcastP : Fold.castP P vi.ty dstTy (.int n) = some (.int n) := by
    simp [Fold.castP, Fold.castWrapP, htiS, htkS, htiD, htkD, oneField, fieldTys, hwrap]
  have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
  have hdef : (fr.define v (.int n) : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.int n)) :=
    define_eq hv
  have hnxt : ((fr.setVal v (.int n)).next : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.int n)).succ :=
    next_eq hat.flags hat.block hat.stmt
  unfold StepTo
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hop, 
    hvt, pure_bind, hcast, hdef, hnxt]
  rfl

theorem step_define_projectValue0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {op : Fe.IR.Operand}
    {pth : Array Step} {v0 v1 : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.projectValue op pth)⟩)
    (hpth : projFieldIs pth 0 = true)
    (hop : fr.env[op.value]? = some (some (.agg #[v0, v1])))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v v0).succ :: rest⟩ s w := by
  have hp0 := projFieldIs_eq hpth
  have hdef : (fr.define v v0 : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v v0) :=
    define_eq hv
  have hnxt : ((fr.setVal v v0).next : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v v0).succ :=
    next_eq hat.flags hat.block hat.stmt
  have hproj : (#[Step.field 0].foldlM (projectValue fr) (.agg #[v0, v1]) : InterpM Fe.EVM.Env World Value) = pure v0 := by
    simp [projectValue, expectSome_some]
  unfold StepTo
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hop, 
    hp0, pure_bind, hproj, hdef, hnxt]
  rfl

theorem step_define_notTrue {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {op : Fe.IR.Operand}
    {vi : ValueInfo} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.unary .not op)⟩)
    (hvi : fr.body.values[op.value]? = some vi)
    (hop : fr.env[op.value]? = some (some (.bool true)))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool false)).succ :: rest⟩ s w := by
  have hvt : (fr.valueTy op.value : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hdef : (fr.define v (.bool false) : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.bool false)) :=
    define_eq hv
  have hnxt : ((fr.setVal v (.bool false)).next : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.bool false)).succ :=
    next_eq hat.flags hat.block hat.stmt
  unfold StepTo
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hop, 
    hvt, unaryValue, Bool.not_true, pure_bind, hdef, hnxt]
  rfl

theorem step_define_checkedAdd256 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {oL oR : Fe.IR.Operand}
    {a b : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .checked) oL oR)⟩)
    (hty : isU256Val P fr.body oL.value = true)
    (hL : fr.env[oL.value]? = some (some (.int a)))
    (hR : fr.env[oR.value]? = some (some (.int b)))
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hv : v < fr.env.size) :
    (a + b < 2 ^ 256 →
      StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a + b : Nat))).succ :: rest⟩ s w) ∧
    (2 ^ 256 ≤ a + b →
      StepExits P host I ⟨fr :: rest⟩ s w (.panic 17)) := by
  obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_spec hty
  have hvt : (fr.valueTy oL.value : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have hiti : (intTyOf P vi.ty : InterpM Fe.EVM.Env World Sem.IntTy) = pure ⟨256, false⟩ := by
    cases ti; dsimp only at htk; subst htk
    simp [intTyOf, intTy?, hti, expectSome_some]
  constructor
  · intro hlt
    have har : (Sem.IntTy.mk 256 false).arith (.add .checked) (a : Int) (b : Int) = .ok ((a + b : Nat) : Int) := by
      simp only [Sem.IntTy.arith, Sem.IntTy.checked, Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max,
        Bool.false_eq_true, ↓reduceIte, Nat.cast_add, decide_eq_true_eq]
      split
      · rfl
      · omega
    have hdef : (fr.define v (.int (a + b : Nat)) : InterpM Fe.EVM.Env World Frame) =
        pure (fr.setVal v (.int (a + b : Nat))) := define_eq hv
    have hnxt : ((fr.setVal v (.int (a + b : Nat))).next : InterpM Fe.EVM.Env World Frame) =
        pure (fr.setVal v (.int (a + b : Nat))).succ := next_eq hat.flags hat.block hat.stmt
    unfold StepTo
    rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, evalExpr, Frame.value, hL, hR, hvt,
      pure_bind, binaryValue, hiti, har, liftOp, map_pure, hdef, hnxt]
    rfl
  · intro hge
    have har : (Sem.IntTy.mk 256 false).arith (.add .checked) (a : Int) (b : Int) = .error (.panic 17) := by
      simp only [Sem.IntTy.arith, Sem.IntTy.checked, Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      split
      · omega
      · rfl
    unfold StepExits
    rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, evalExpr, Frame.value, hL, hR, hvt,
      pure_bind, binaryValue, hiti, har, liftOp]
    simp only [go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_panic]

theorem step_define_constBool {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {c : SConst} {bv : Bool}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hc : sconstBool? c = some bv) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool bv)).succ :: rest⟩ s w := by
  have hev : (evalExpr P host fr (.const c) : InterpM Fe.EVM.Env World (Value × Frame)) = pure (.bool bv, fr) := by
    cases c with
    | value cv =>
      cases cv with
      | bool _ b => simp [sconstBool?] at hc; subst hc; simp [evalExpr, constValue]
      | _ => simp [sconstBool?] at hc
    | ref _ _ cv =>
      cases cv with
      | none => simp [sconstBool?] at hc
      | some cv =>
        cases cv with
        | bool _ b => simp [sconstBool?] at hc; subst hc; simp [evalExpr, constValue]
        | _ => simp [sconstBool?] at hc
    | _ => simp [sconstBool?] at hc
  have hdef : (fr.define v (.bool bv) : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.bool bv)) :=
    define_eq hv
  have hnxt : ((fr.setVal v (.bool bv)).next : InterpM Fe.EVM.Env World Frame) = pure (fr.setVal v (.bool bv)).succ :=
    next_eq hat.flags hat.block hat.stmt
  unfold StepTo
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, hev, pure_bind, hdef, hnxt]
  rfl

theorem step_define_constInt {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {c : SConst} {k : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hk : k < 2 ^ 256) (hc : sconstIntIs P c k = true) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int k)).succ :: rest⟩ s w :=
  step_define_const hat (evalExpr_sconstInt hk hc) hv

theorem steps_returnData_exits {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {sp : String} {rdN : FuncId}
    {a0 a1 : Fe.IR.Operand} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId} {fn : Func}
    {addr len : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call sp rdN #[a0, a1] #[])⟩)
    (hfn : P.funcs[rdN]? = some fn)
    (hfk : fn.kind = .intrinsic (.builtin .ReturnData) ps res ta)
    (hpsz : ps.size = 2)
    (hp0 : isPtrTy P (unwrapViewTy P ps[0]!) = true)
    (hp1 : isIntTy P (unwrapViewTy P ps[1]!) 256 false = true)
    (ha0 : fr.env[a0.value]? = some (some (.ptr addr)))
    (ha1 : fr.env[a1.value]? = some (some (.int len)))
    (_haddr : addr < 2 ^ 256) (hlen : len < 2 ^ 256)
    (hfc : frameCopies fr = #[]) (hq : QuietB rest) :
    let bs := w.memory.readWithPadding addr len
    ∃ m, Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s w ∧
      StepExits P (specHost regionLen creations) I m s w (.stop bs w) := by
  intro bs
  have hpsEq := array_eq_pair hpsz (array_getElem?_bang (a := ps) (i := 0) (by omega))
    (array_getElem?_bang (a := ps) (i := 1) (by omega))
  have hsc : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr addr, .int len] :
      InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int len]) :=
    scalarArgs_2_nonRef (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      (isPtrTy_unwrap_isSome hp0) (isIntTy_unwrap_isSome hp1)
  have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := addr) hp0
  have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := len) hp1 hlen
  have hargs : (#[a0, a1] : Array Fe.IR.Operand).mapM (fun o => fr.value o.value) =
      (pure #[.ptr addr, .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
    rw [Array.mapM_eq_mapM_toList]
    simp [List.mapM_cons, List.mapM_nil, Frame.value, ha0, ha1]
  have hfk' : fn.kind = .intrinsic (.builtin .ReturnData) #[ps[0]!, ps[1]!] res ta := hpsEq ▸ hfk
  have h1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.storeBacks [], .unwind (.inl (addr, len)) none] } :: rest⟩ s w := by
    unfold StepTo
    rw [step_atStmt P (specHost regionLen creations) hat]
    simp only [execStatement, statementWork, hfn, expectSome_some, pure_bind, hargs, hfk',
      hsc, show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
      show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
      show (#[Value.ptr addr, Value.int len])[0]? = some (.ptr addr) from rfl,
      show (#[Value.ptr addr, Value.int len])[1]? = some (.int len) from rfl,
      htw0, htw1, heldCopies_empty fr hfc]
    split
    · next hany =>
      exfalso
      obtain ⟨c, hc', hw⟩ := List.any_eq_true.mp hany
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [hat.work] at hw; simp at hw
      · have hwc := (hq c hc').1
        simp only [List.all_eq_true, Bool.not_eq_true'] at hwc
        obtain ⟨it, hit, huw⟩ := List.any_eq_true.mp hw
        have hni := hwc it hit
        cases it <;> simp at hni huw
    · rfl
  have h2 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.storeBacks [], .unwind (.inl (addr, len)) none] } :: rest⟩ s w
      ⟨{ fr with work := [.unwind (.inl (addr, len)) none] } :: rest⟩ s w :=
    stepTo_storeBacksNil P (specHost regionLen creations) I hat.block
  have hmemR : ((specHost regionLen creations).memRead addr len).exec I w = some (.ok (bs, w)) := by
    dsimp only [specHost]
    simp [Fe.M.exec_get, 
      bs]
  cases rest with
  | nil =>
    refine ⟨_, .step h1 (.single h2), ?_⟩
    unfold StepExits
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, halt,
      go_map, go_bind, go_liftHost, Fe.M.exec_bind, hmemR, Fe.M.exec_pure, Fe.M.exec_stop]
  | cons c rest' =>
    obtain ⟨-, hcc, hcb⟩ := hq c List.mem_cons_self
    obtain ⟨cblk, hcblk⟩ := Option.isSome_iff_exists.mp hcb
    have h3 : StepTo P (specHost regionLen creations) I
        ⟨{ fr with work := [.unwind (.inl (addr, len)) none] } :: c :: rest'⟩ s w
        ⟨{ c with work := [.storeBacks [], .unwind (.inr bs) none], pending := none } :: rest'⟩ s w := by
      unfold StepTo
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
        heldCopies_empty c hcc, go_map, go_bind, go_liftHost, Fe.M.exec_bind, hmemR, Fe.M.exec_pure, go_pure]
    have h4 : StepTo P (specHost regionLen creations) I
        ⟨{ c with work := [.storeBacks [], .unwind (.inr bs) none], pending := none } :: rest'⟩ s w
        ⟨{ c with work := [.unwind (.inr bs) none], pending := none } :: rest'⟩ s w :=
      stepTo_storeBacksNil P (specHost regionLen creations) I
        (fr := { c with work := [.storeBacks [], .unwind (.inr bs) none], pending := none })
        (items := [.unwind (.inr bs) none]) hcblk
    obtain ⟨m, hst, hx⟩ := steps_unwindB (P := P) (host := specHost regionLen creations) (I := I)
      (data := bs) (s := s) (w := w) (rest := rest') (fr := { c with pending := none })
      (fun c' hc' => hq c' (List.mem_cons_of_mem _ hc')) hcb
    exact ⟨m, .step h1 (.step h2 (.step h3 (.step h4 hst))), hx⟩

/-! ### Section 2: Panic-65 branches (`alloc_bytes`, `MemBuffer::new_uninit`) and general `zero_bytes` / `MemBuffer::new` -/

theorem allocBytes_panic65 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World}
    {rest : List Frame}
    (hok : Fe.Link2.allocBytesOk P S.module gU gN = true)
    (hp65 : allocBytesPanic65Ok P S.module gU gN = true)
    (hnGe : 2 ^ 64 ≤ n) (hnLt : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .halt (.ends (.error (.revert (panicData 65)))) ∧
    ExitsWith P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.panic 65) := by
  unfold allocBytesPanic65Ok at hp65
  split at hp65; swap; · cases hp65
  rename_i v0 b1 fU bN huSingle hfU hbN
  split at hp65; swap; · cases hp65
  rename_i vGt a0 maxA aGt bidOom bidOk hb1Body hb1Term
  simp only [Bool.and_eq_true, beq_iff_eq] at hp65
  obtain ⟨⟨⟨ha0, haGt⟩, hmaxA⟩, hOomMatch⟩ := hp65
  subst a0 aGt maxA
  split at hOomMatch; swap; · cases hOomMatch
  rename_i bOom nb0 nb1 hbOom hnb0 hnb1
  simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, beq_iff_eq] at hOomMatch
  obtain ⟨⟨⟨⟨⟨hbOomPh, hbOomBd⟩, hbOomTm⟩, hnb1P⟩, hnb0Br⟩, hnb1Ok⟩ := hOomMatch
  split at hnb0Br; swap; · cases hnb0Br
  rename_i cnd0 tT0 eT0 hnb0Term
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hnb0Br
  obtain ⟨htTBlk, htTArgs⟩ := hnb0Br
  split at hnb1Ok; swap; · cases hnb1Ok
  rename_i sid4 v4 c65 sid5 v5 sp5 pcN aPc ePc hnb1Stmts hnb1Term
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb1Ok
  obtain ⟨⟨⟨⟨hv4Lt, hv5Lt⟩, hc65⟩, hcaPc⟩, hpcFn⟩ := hnb1Ok
  obtain ⟨oPc, rfl, rfl, hoPc⟩ := callArgsIs_1 hcaPc
  cases hfnPc : P.funcs[pcN]? with
  | none => simp [hfnPc] at hpcFn
  | some fnPc =>
    rw [hfnPc] at hpcFn; dsimp only at hpcFn
    split at hpcFn; swap; · cases hpcFn
    rename_i psPc resPc taPc hfkPc
    simp only [Bool.and_eq_true, beq_iff_eq] at hpcFn
    obtain ⟨hpszPc, hp0Pc⟩ := hpcFn
    -- U side via uSingleBlock_exec
    have hoU : o = .halt (.ends (.error (.revert (panicData 65)))) := by
      obtain ⟨fU', env0, hfU', _, _, hb1Find, hph1, hbind, hblks⟩ := uSingleBlock_exec huSingle hrun
      rw [hfU] at hfU'; cases hfU'
      have henv0 := bindVals_one_eq hbind; subst henv0
      obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1Find hph1 hblks
      rw [hb1Body] at hbm1
      have hgt1 : stepInst S.ctx I (({} : HEnv).insert v0 (.int 256 n)) st
          (.base (.cmp .gt (.var v0) (.imm 256 (2 ^ 64 - 1)))) = .ok [.int 1 1] st := by
        have hcond : decide (n > 2 ^ 64 - 1) = true := by simp; omega
        simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
          Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, Fe.Sonatina.CmpOp.eval]
        omega
      obtain ⟨env1, hbv1, hbm1'⟩ := hbody_inst_step hbm1 hgt1 ⟨by simp, by simp, by simp, by simp⟩
      have henv1 := bindVals_one_eq hbv1; subst henv1
      have hbo1 := hbody_nil_eq hbm1'; subst hbo1
      rcases hres1 with ⟨tgt, ht1, hrOom⟩ | ⟨_, ht1, _⟩ | ⟨_, ht1, _⟩
      · rw [hb1Term] at ht1
        simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
        subst ht1
        have hbidOom := hblock_id_eq hbOom
        obtain ⟨boO, hbmO, hresO⟩ := hblocks_step_body (hbidOom ▸ hbOom) hbOomPh (hbidOom ▸ hrOom)
        rw [hbOomBd] at hbmO; have hboO := hbody_nil_eq hbmO; subst hboO
        rcases hresO with ⟨_, htO, _⟩ | ⟨_, htO, _⟩ | ⟨outO, htO, rfl⟩
        · rw [hbOomTm] at htO; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at htO
        · rw [hbOomTm] at htO; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at htO
        · rw [hbOomTm] at htO
          simp only [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at htO
          cases htO
          exact congrArg (fun d => FOut.halt (.ends (.error (.revert d)))) (revertWordData_panic 65)
      · rw [hb1Term] at ht1; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
      · rw [hb1Term] at ht1; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht1
    refine ⟨hoU, ?_⟩
    -- N side
    unfold Fe.Link2.allocBytesOk Fe.Link2.allocBytesNOk at hok
    simp only [Bool.and_eq_true] at hok
    have hnOk := hok.2
    have hnbEq : nBodyOf P gN = some bN := hbN
    rw [hnbEq] at hnOk; dsimp only at hnOk
    simp only [Bool.and_eq_true] at hnOk
    obtain ⟨hsi0, hblks⟩ := hnOk
    rw [hnb0] at hblks
    split at hblks; swap; · cases hblks
    rename_i blk0' nb2 nb3 hblk0Eq hnb2 hnb3
    cases hblk0Eq
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
    obtain ⟨⟨⟨_, _⟩, _⟩, hmt⟩ := hblks
    split at hmt; swap; · cases hmt
    rename_i sid1 v1 op0 sid2 v2 cMax sid3 v3 op1 op2 op3 tT0_1 tT0_2 a0e sid6 v6 cU sid7 v7 op6 a2g sid8 v8 sp8 gMalloc args3 eff3 opRet hnb0Stmts hnb0Term' _ _ _ _
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Array.isEmpty_iff] at hmt
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1Lt, hv2Lt⟩, hv3Lt⟩, _⟩, _⟩, _⟩, hv1Ne2⟩, hv10⟩, hv20⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hargs3M⟩ := hmt
    have hv2Ne1 : v2 ≠ v1 := hv1Ne2.symm
    split at hargs3M; swap; · cases hargs3M
    simp only [Bool.and_eq_true, beq_iff_eq] at hargs3M
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hop0, hcMax⟩, hop1⟩, hop2⟩, hop3⟩, hv1U256⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hargs3M
    rw [hnb0Term] at hnb0Term'
    injection hnb0Term' with hcndEq htTEq heTEq
    subst hcndEq
    have hsiProps := simpleInputs0_props hsi0
    obtain ⟨hfl, hent0, hvsz1⟩ := hsiProps
    let fr0 := (frame0 gN bN #[] s.cells.size).setVal 0 (.int n)
    have hentN : EnterOk P (specHost regionLen creations) I gN #[.int n] #[] s w fr0 s w :=
      enterSimple0_1 (host := specHost regionLen creations) (I := I) (v0 := .int n) hbN hsi0
    have hfr0_0 : fr0.env[0]? = some (some (.int n)) := by
      simp [fr0, Frame.setVal, frame0, show 0 < bN.values.size by omega]
    have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
      intro k st hk; rw [← Array.getElem?_toList]; exact hk
    have hnb1_stmt : ∀ (k : Nat) st, nb1.statements.toList[k]? = some st → nb1.statements[k]? = some st := by
      intro k st hk; rw [← Array.getElem?_toList]; exact hk
    have hat0 : AtStmt fr0 nb0 ⟨sid1, .define v1 (.forward op0)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hent0, hnb0],
       by simp [fr0, frame0]; exact hnb0_stmt 0 _ (by rw [hnb0Stmts]; rfl), rfl⟩
    have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat0 (by rw [hop0]; exact hfr0_0) (by simp [fr0, frame0, hv1Lt])
    let fr1 := (fr0.setVal v1 (.int n)).succ
    have hat1 : AtStmt fr1 nb0 ⟨sid2, .define v2 (.const cMax)⟩ :=
      ⟨hfl, by simp [fr1, fr0, frame0, hent0, hnb0],
       by simp [fr1, fr0, frame0]; exact hnb0_stmt 1 _ (by rw [hnb0Stmts]; rfl), rfl⟩
    have hst1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat1 (by decide : 2 ^ 64 - 1 < 2 ^ 256) hcMax (by simp [fr1, fr0, frame0, hv2Lt])
    let fr2 := (fr1.setVal v2 (.int (2 ^ 64 - 1 : Nat))).succ
    have hat2 : AtStmt fr2 nb0 ⟨sid3, .define v3 (.binary (.comp .gt) op1 op2)⟩ :=
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hent0, hnb0],
       by simp [fr2, fr1, fr0, frame0]; exact hnb0_stmt 2 _ (by rw [hnb0Stmts]; rfl), rfl⟩
    have hfr2_1 : fr2.env[op1.value]? = some (some (.int n)) := by
      rw [hop1]; simp only [fr2, Frame.succ_env, setVal_env_ne hv2Ne1.symm]
      simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int n) (by simp [fr0, frame0, hv1Lt])
    have hfr2_2 : fr2.env[op2.value]? = some (some (.int (2 ^ 64 - 1 : Nat))) := by
      rw [hop2]
      exact setVal_env_self (fr := fr1) (v := v2) (x := .int (2 ^ 64 - 1 : Nat)) (by simp [fr1, fr0, frame0, hv2Lt])
    have hgtT : decide ((n : Int) > ((2 ^ 64 - 1 : Nat) : Int)) = true := by simp; omega
    obtain ⟨vi1, ti1, hvi1, hti1, htk1⟩ : ∃ vi1 ti1, bN.values[v1]? = some vi1 ∧ P.types[vi1.ty]? = some ti1 ∧ ti1.kind = .int 256 false := by
      cases hv : bN.values[v1]? with
      | none => simp [hv] at hv1U256
      | some vi1 =>
        rw [hv] at hv1U256; dsimp only at hv1U256
        obtain ⟨ti1, hti1, htk1⟩ := Events.isIntTy_spec hv1U256
        exact ⟨vi1, ti1, rfl, hti1, htk1⟩
    have hv1Int : Fe.Link2.isIntTy P vi1.ty 256 false = true := by
      rw [hvi1] at hv1U256; exact hv1U256
    have hst2 := Fe.Link2.step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat2 hfr2_1 hfr2_2
      (by rw [hop1]; simp [fr2, fr1, fr0, frame0, hvi1]) hv1Int
      (by simp [fr2, fr1, fr0, frame0, hv3Lt])
    rw [hgtT] at hst2
    let fr3 := (fr2.setVal v3 (.bool true)).succ
    let frB1 := fr3.goto 1
    have hbr : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨frB1 :: rest⟩ s w := by
      have hstNone : nb0.statements[fr3.stmt]? = none := by
        rw [show fr3.stmt = 3 by simp [fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hnb0Stmts]; rfl
      have hfr3_c : fr3.env[cnd0.value]? = some (some (.bool true)) := by
        rw [hop3]
        simpa [fr3] using setVal_env_self (fr := fr2) (v := v3) (x := .bool true) (by simp [fr2, fr1, fr0, frame0, hv3Lt])
      have hgt := stepTo_branch (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr3) (blk := nb0) (blkT := nb1) (bb := true) (vs := []) (rest := rest) (s := s) (w := w)
        ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hnb0], hstNone, rfl⟩
        hnb0Term hfr3_c (by simp [fr3, fr2, fr1, fr0, frame0, htTBlk, hnb1])
        (by simp [hnb1P, htTArgs]) (by intro v hv; simp [hnb1P] at hv)
        (by simp [htTArgs]) (by intro _ _ _ _ h; cases h)
      simpa [Frame.jumpArgs, Frame.goto, hnb1P, htTBlk, frB1] using hgt
    have hatB1_0 : AtStmt frB1 nb1 ⟨sid4, .define v4 (.const c65)⟩ :=
      ⟨hfl, by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hnb1],
       by simp [frB1, Frame.goto]; exact hnb1_stmt 0 _ (by rw [hnb1Stmts]; rfl), rfl⟩
    have hstB1_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hatB1_0 (by decide : 65 < 2 ^ 256)
      (sconstInt?_to_is hc65) (by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hv4Lt])
    let frB1_1 := (frB1.setVal v4 (.int 65)).succ
    have hatB1_1 : AtStmt frB1_1 nb1 ⟨sid5, .define v5 (.call sp5 pcN #[oPc] #[])⟩ :=
      ⟨hfl, by simp [frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hnb1],
       by simp [frB1_1, frB1, Frame.goto]; exact hnb1_stmt 1 _ (by rw [hnb1Stmts]; rfl), rfl⟩
    have hfrB1_1_4 : frB1_1.env[oPc.value]? = some (some (.int 65)) := by
      rw [hoPc]; simpa [frB1_1] using setVal_env_self (fr := frB1) (v := v4) (x := .int 65)
        (by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hv4Lt])
    have hexB1 := step_call_panicCode (regionLen := regionLen) (creations := creations) (I := I)
      (rest := rest) (s := s) (w := w)
      hatB1_1 hfnPc hfkPc hpszPc hp0Pc hfrB1_1_4 (by decide)
    exact .inr ⟨fr0, s, w, ⟨frB1_1 :: rest⟩, s, w, hentN,
      .step hst0 (.step hst1 (.step hst2 (.step hbr (.single hstB1_0)))), hexB1⟩

theorem newUninit_panic65 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World}
    {rest : List Frame}
    (hok : Fe.Link2.Events.newUninitOk P S.module gU gN = true)
    (hp65 : newUninitPanic65Ok P S.module gU gN = true)
    (hnGe : 2 ^ 64 ≤ n) (hnLt : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .halt (.ends (.error (.revert (panicData 65)))) ∧
    ExitsWith P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.panic 65) := by
  unfold newUninitPanic65Ok at hp65
  split at hp65; swap; · cases hp65
  rename_i p0 b1 bN hus hbN
  split at hp65; swap; · cases hp65
  rename_i v2 gAllocU a0 b1Rest nb0 hb1Bd hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp65
  obtain ⟨⟨ha0, _⟩, hnb0M⟩ := hp65
  subst a0
  split at hnb0M; swap; · cases hnb0M
  rename_i sid1 v1 sp1 gAllocN args1 eff1 stRest hnb0Stmts
  have hAllocP65 : allocBytesPanic65Ok P S.module gAllocU gAllocN = true := hnb0M
  -- Extract allocBytesOk, simpleInputs0, and args1/eff1 from hok
  unfold Fe.Link2.Events.newUninitOk Fe.Link2.newUninitOk at hok
  obtain ⟨fU, env0, hfU, hfUp, _, hb1Find, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hnbN' : nBodyOf P gN = some bN := hbN
  rw [hfU, hnbN'] at hok; dsimp only at hok
  split at hok; swap; · cases hok
  rename_i p0' b0 hfUp' hb0H
  rw [hfUp] at hfUp'; cases hfUp'
  split at hok; swap; · cases hok
  rename_i id1 hb0Ph hb0Bd hb0Tm
  split at hok; swap; · cases hok
  rename_i b1' hb1Find'
  have hb1Eq : b1' = b1 := by
    have h1 := hblock_id_eq hb1Find
    unfold uSingleBlock? at hus
    rw [hfU] at hus; simp only [Option.bind_eq_bind, Option.bind_some, hb0H, hb0Ph, hb0Bd, hb0Tm,
      List.isEmpty_nil, Bool.not_true, Bool.or_self, hb1Find'] at hus
    split at hus; · cases hus
    split at hus; · cases hus
    simp at hus; exact hus.2.2
  subst hb1Eq
  split at hok; swap; · cases hok
  rename_i v2' gAllocU' a0' v3 sName sName2 p l c r _ hb1Bd' _
  rw [hb1Bd] at hb1Bd'; cases hb1Bd'
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨_, hsi0⟩, hnb0Ok⟩ := hok
  rw [hnb0] at hnb0Ok; dsimp only at hnb0Ok
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnb0Ok
  obtain ⟨_, hnb0St⟩ := hnb0Ok
  rw [hnb0Stmts] at hnb0St
  split at hnb0St; swap; · cases hnb0St
  rename_i sid1' v1' sp1' gAllocN' args1' eff1' sid2 v2N aggTy fields2 sid3 v3N op3 opRet hstEq _
  simp only [List.cons.injEq] at hstEq
  obtain ⟨hst1Eq, _⟩ := hstEq
  cases hst1Eq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnb0St
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, heff1⟩, hMatch⟩ := hnb0St
  split at hMatch; swap; · cases hMatch
  rename_i an0 fo0 fo1 fo2 hargs1L _
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  have han0 : an0.value = 0 := hMatch.1.1.1.1.1.1.1
  have hAllocOk := hMatch.2
  -- Invert U call on gAllocU
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1Find hph1 hblks
  rw [hb1Bd] at hbm1
  rcases hbody_call_step (vs := [.int 256 n]) hbm1 (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨_, _, _, hcallA, _, _⟩ | ⟨out, hcallA, hbo1⟩
  · have ⟨hc, _⟩ := allocBytes_panic65 (regionLen := regionLen) (creations := creations)
      (s := s) (w := w) (rest := rest) hAllocOk hAllocP65 hnGe hnLt hcallA
    cases hc
  · subst hbo1
    have hoEqOut : o = .halt out := hres1
    subst hoEqOut
    -- N side: enter new_uninit and call gAllocN -> ExitsWith (.panic 65)
    have hsiProps := simpleInputs0_props hsi0
    obtain ⟨hfl, hent0, hvsz1⟩ := hsiProps
    let fr0 := (frame0 gN bN #[] s.cells.size).setVal 0 (.int n)
    have hentN : EnterOk P (specHost regionLen creations) I gN #[.int n] #[] s w fr0 s w :=
      enterSimple0_1 (host := specHost regionLen creations) (I := I) (v0 := .int n) hbN hsi0
    have hfr0_0 : fr0.env[0]? = some (some (.int n)) := by
      simp [fr0, Frame.setVal, frame0, show 0 < bN.values.size by omega]
    have heff1E : eff1 = #[] := by simpa [Array.isEmpty_iff] using heff1
    subst heff1E
    have hargs1Eq : args1 = #[an0] := by
      rcases args1 with ⟨l⟩; simp at hargs1L; subst hargs1L; rfl
    have hArgs1 : (args1.mapM (fun o => fr0.value o.value) : InterpM Fe.EVM.Env World (Array Value)) =
        pure #[.int n] := by
      rw [hargs1Eq, Array.mapM_eq_mapM_toList]
      simp [List.mapM_cons, List.mapM_nil, Frame.value, han0, hfr0_0]
    have hat0 : AtStmt fr0 nb0 ⟨sid1, .define v1 (.call sp1 gAllocN args1 #[])⟩ :=
      ⟨hfl, by simp [fr0, frame0, hent0, hnb0],
       by simp [fr0, frame0, ← Array.getElem?_toList, hnb0Stmts], rfl⟩
    have hAllocBodySome : (nBodyOf P gAllocN).isSome = true := by
      unfold Fe.Link2.allocBytesOk Fe.Link2.allocBytesNOk at hAllocOk
      simp only [Bool.and_eq_true] at hAllocOk
      cases hbn : nBodyOf P gAllocN with
      | none => have h2 := hAllocOk.2; rw [hbn] at h2; cases h2
      | some _ => rfl
    obtain ⟨hoEq, hExAlloc⟩ := allocBytes_panic65 (regionLen := regionLen) (creations := creations)
      (s := s) (w := w) (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
      hAllocOk hAllocP65 hnGe hnLt hcallA
    obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exit hat0 hArgs1 hAllocBodySome hExAlloc
    exact ⟨hoEq, .inr ⟨fr0, s, w, m, sm, wm, hentN, hstEx, hExit⟩⟩

/-- General `StRel` preservation for zeroing `n` bytes in a tracked heap block. -/
theorem StRel.zeroMem {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b o n : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b) (hfit : o + n ≤ e.len) :
    let bs : ByteArray := ⟨Array.replicate n 0⟩
    let r : Fe.Sonatina.H.Range := if n = 0 then .empty else .at b o
    let w' : World := { w with memory := bs.write 0 w.memory (e.addr + o) n }
    let st' : Fe.Sonatina.H.State := st.write r (List.replicate n (MByte.byte 0))
    let G' : W := { G with written := (b, o, o + n) :: G.written }
    st.range (.ptr b o) n = some r ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < n, Written G' b (o + j) := by
  intro bs r w' st' G'
  have hbsSz : bs.size = n := by simp [bs, ByteArray.size]
  have hfit' : o + bs.size ≤ e.len := by rw [hbsSz]; exact hfit
  have hmap : bs.data.toList.map MByte.byte = List.replicate n (MByte.byte 0) := by
    simp [bs, Array.toList_replicate, List.map_replicate]
  have hw := StRel.writeHeapBytes hrel he hb hfit'
  rw [hbsSz, hmap] at hw
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- `core::ptr::zero_bytes(ptr, n)` for arbitrary `n` fitting in a tracked heap block. -/
theorem zeroBytesN_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {b off n : Nat} {rest : List Frame}
    (hok : zeroBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : off + n ≤ e.len) (hnLt : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr b off, .int 256 n] st o) :
    let bs : ByteArray := ⟨Array.replicate n 0⟩
    let r : Fe.Sonatina.H.Range := if n = 0 then .empty else .at b off
    let w' : World := { w with memory := bs.write 0 w.memory (e.addr + off) n }
    let st' : Fe.Sonatina.H.State := st.write r (List.replicate n (MByte.byte 0))
    let G' : W := { G with written := (b, off, off + n) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < n, Written G' b (off + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int n] #[] rest s w .unit s w' := by
  intro bs r w' st' G'
  obtain ⟨hrange, hGle, hRel', hwr'⟩ := StRel.zeroMem hrel he hb hfit
  have haddrLt : e.addr + off < 2 ^ 256 := by
    have hmem := hrel.heap.inMem e he
    have hmsz := hrel.heap.memLt
    have h256 : UInt256.size = 2 ^ 256 := rfl
    omega
  unfold zeroBytesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨huOk, hnOk⟩ := hok
  have hoU : o = .ret [] st' := by
    split at huOk; swap; · cases huOk
    rename_i v0 v1 b1 hu
    split at huOk; swap; · cases huOk
    rename_i a0 a1 hb1Bd hb1Tm
    simp only [Bool.and_eq_true, beq_iff_eq] at huOk
    obtain ⟨ha0, ha1⟩ := huOk
    rw [ha0, ha1] at hb1Bd
    obtain ⟨fU, env0, _, _, hnd, hb1Find, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
    have hv01 : v0 ≠ v1 := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h => hnd.1 (.inl h)
    have henv0 := bindVals_two_eq hbind; subst henv0
    obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1Find hph1 hblks
    rw [hb1Bd] at hbm1
    have hStep : stepInst S.ctx I ((({} : HEnv).insert v0 (.ptr b off)).insert v1 (.int 256 n)) st
        (.base (.memzero (.var v0) (.var v1))) = .ok [] st' := by
      have hEv0 : evalOp ((({} : HEnv).insert v0 (.ptr b off)).insert v1 (.int 256 n)) (.var v0) = some (.ptr b off) := by
        simp only [evalOp, env_get_ne hv01.symm, Std.TreeMap.getElem?_insert_self]
      have hEv1 : evalOp ((({} : HEnv).insert v0 (.ptr b off)).insert v1 (.int 256 n)) (.var v1) = some (.int 256 n) := by
        simp [evalOp]
      have htoList : (ByteArray.mk (Array.replicate n 0)).toList = List.replicate n 0 := by
        rw [ba_toList_eq_data_toList]; simp
      simp [stepInst, hEv0, hEv1, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, hrange, st', r, Fe.Sonatina.H.State.writeBytes, htoList, List.map_replicate]
    obtain ⟨env1, hbv1, hbm1'⟩ := hbody_inst_step hbm1 hStep ⟨by simp, by simp, by simp, by simp⟩
    have hbo1 := hbody_nil_eq hbm1'; subst hbo1
    rcases hres1 with ⟨_, ht1, _⟩ | ⟨vals, ht1, rfl⟩ | ⟨_, ht1, _⟩
    · rw [hb1Tm] at ht1; simp [stepTerm] at ht1
    · rw [hb1Tm] at ht1; simp [stepTerm] at ht1; subst ht1; rfl
    · rw [hb1Tm] at ht1; simp [stepTerm] at ht1
  refine ⟨hoU, hGle, hRel', hwr', ?_⟩
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hnOk
  | some body =>
    rw [hbN] at hnOk; dsimp only at hnOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hnOk
    cases h0 : body.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      rename_i sid0 v2 sp zm args effs hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      obtain ⟨⟨hv2lt, hca⟩, hzm⟩ := hst
      obtain ⟨a0, a1, rfl, rfl, ha0, ha1⟩ := callArgsIs_2 hca
      cases hfn : P.funcs[zm]? with
      | none => simp [hfn] at hzm
      | some fn =>
        rw [hfn] at hzm; dsimp only at hzm
        split at hzm; swap; · cases hzm
        rename_i ps res tyArgs hfk
        simp only [Bool.and_eq_true, beq_iff_eq] at hzm
        obtain ⟨⟨hpsz, hp0Ty⟩, hp1Ty⟩ := hzm
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .ptr (e.addr + off)) (v1 := .int n) hbN hsb (fun _ _ h => by simp at h)
        let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.int n)
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
        have hvlt : 2 ≤ body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
        have hfr0_0 : fr0.env[0]? = some (some (.ptr (e.addr + off))) := by
          simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
        have hfr0_1 : fr0.env[1]? = some (some (.int n)) := by
          simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
        have hstmts : blk.statements = #[⟨sid0, .define v2 (.call sp zm #[a0, a1] #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid0, .define v2 (.call sp zm #[a0, a1] #[])⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hargs : (#[a0, a1] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
            (pure #[.ptr (e.addr + off), .int n] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, ha0, ha1, hfr0_0, hfr0_1]
        have hps0 := array_getElem?_bang (a := ps) (i := 0) (by omega)
        have hps1 := array_getElem?_bang (a := ps) (i := 1) (by omega)
        have hpsEq := array_eq_pair hpsz hps0 hps1
        have hsc : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr (e.addr + off), .int n] :
            InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
            pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr (e.addr + off), .int n]) :=
          scalarArgs_2_nonRef (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
            (isPtrTy_unwrap_isSome hp0Ty) (isIntTy_unwrap_isSome hp1Ty)
        have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := e.addr + off) hp0Ty
        have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := n) hp1Ty hnLt
        have hzmExec :
            ((intrinsic P (specHost regionLen creations) (.builtin .ZeroMem) ps res tyArgs
                #[.ptr (e.addr + off), .int n]).run s).run.exec I w =
            some (.ok (.ok (unitValue, s), w')) := by
          unfold intrinsic
          rw [hpsEq]
          simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr (e.addr + off), Value.int n].size) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
            show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
            show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
            show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
            
            show (#[Value.ptr (e.addr + off), Value.int n])[0]? = some (.ptr (e.addr + off)) from rfl,
            show (#[Value.ptr (e.addr + off), Value.int n])[1]? = some (.int n) from rfl,
            htw0, htw1, liftHost, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
            Fe.M.exec_bind]
          dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
          simp only [StateT.run, ExceptT.run, ExceptT.mk, UInt256.toNat_ofNat_of_lt haddrLt,
            unitValue, ByteArray.size, Array.size_replicate, w', bs]
          rfl
        have hnh : Fe.IR.Builtin.ZeroMem ≠ .ReturnData ∧ Fe.IR.Builtin.ZeroMem ≠ .ReturnWord ∧
            Fe.IR.Builtin.ZeroMem ≠ .Stop ∧ Fe.IR.Builtin.ZeroMem ≠ .SelfDestruct ∧ Fe.IR.Builtin.ZeroMem ≠ .Clear :=
          ⟨by decide, by decide, by decide, by decide, by decide⟩
        have hsc' : (scalarArgs P (specHost regionLen creations) false ps #[.ptr (e.addr + off), .int n] :
            InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
            pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr (e.addr + off), .int n]) := by
          conv_lhs => rw [hpsEq]
          exact hsc
        have hStepN := step_call_builtin_define (rest := rest) hat0 hargs hfn hfk hnh hsc' hzmExec (by simp [fr0, frame0, hv2lt])
        let fr1 := (fr0.setVal v2 .unit).succ
        have hRet : AtReturn fr1 .unit := by
          refine ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
            blk, none, by simp [fr1, fr0, frame0, hentb, h0],
            by simp [fr1, fr0, frame0, hstmts], htm, rfl⟩
        exact ⟨fr0, s, w, fr1, hent0, .single hStepN, hRet⟩

/-- `core::ptr::MemBuffer::new(n)` for arbitrary `n < 2 ^ 256`:
    returns allocated zeroed buffer when `n < 2 ^ 64`, halts with Panic 65 when `n ≥ 2 ^ 64`. -/
theorem memBufferNewN_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {n : Nat} {rest : List Frame}
    (hok : memBufferNewOk P S.module gU gN = true)
    (hp65 : memBufferNewPanic65Ok P S.module gU gN = true)
    (hrel : StRel G s w st) (hnLt : n < 2 ^ 256)
    (hbud : n < 2 ^ 64 → st.heapReq + align32 n < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    (n < 2 ^ 64 →
      ∃ (b : Nat) (e : HeapEntry) (w' : World) (st' : Fe.Sonatina.H.State) (G' : W),
        o = .ret [.agg [.ptr b 0, .int 256 n, .int 256 n]] st' ∧
        st.blocks.size ≤ b ∧
        e ∈ G'.heap ∧ e.block = b ∧ e.len = n ∧
        st'.heapReq = st.heapReq + align32 n ∧
        G'.spent = G.spent + align32 n ∧
        G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
        (∀ k < st.blocks.size, st'.blocks[k]? = st.blocks[k]?) ∧
        G ≤ G' ∧ StRel G' s w' st' ∧
        (∀ j < n, Written G' b j) ∧
        ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w
          (.agg #[.ptr e.addr, .int n, .int n]) s w') ∧
    (2 ^ 64 ≤ n →
      o = .halt (.ends (.error (.revert (panicData 65)))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.panic 65)) := by
  unfold memBufferNewOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vBuf bufSn nuU a0 vPtr vBuf1 zbU vPtr' a1 vBuf2 blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨ha0, hvBuf1⟩, hvPtr'⟩, ha1⟩, hvBuf2⟩, _⟩, hstN⟩ := hrest
  rw [ha0, hvBuf1, hvPtr', ha1] at hbdU; rw [hvBuf2] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 sp1 nuN args1 effs1 sid2 v2 nf sidD vd sid3 v3 pv pvPath sid4 v4 sp4 zbN args4 effs4 nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hv3lt⟩, hv4lt⟩, hv10⟩, hv20⟩, hv30⟩, hv32⟩, hv42⟩,
    hnoop⟩, hca1⟩, hnf⟩, hvd⟩, hpv⟩, hpath⟩, hca4⟩, hnr⟩, hnuOk⟩, hzbOk⟩ := hstN
  have hnuP65 : newUninitPanic65Ok P S.module nuU nuN = true := by
    unfold memBufferNewPanic65Ok at hp65
    rw [hus, hbN] at hp65; simp only at hp65
    rw [hbdU, hblk0] at hp65; simp only at hp65
    rw [hssN] at hp65
    simp only [Bool.and_eq_true] at hp65; exact hp65.2
  obtain ⟨na0, rfl, rfl, hna0⟩ := callArgsIs_1 hca1
  obtain ⟨np, nl, rfl, rfl, hnp, hnl⟩ := callArgsIs_2 hca4
  have hpvPath := projFieldIs_eq hpath; subst hpvPath
  have hnuBodySome : (nBodyOf P nuN).isSome = true := by
    unfold Fe.Link2.Events.newUninitOk Fe.Link2.newUninitOk at hnuOk
    cases h : nBodyOf P nuN <;> simp [h] at hnuOk ⊢
  have hzbBodySome : (nBodyOf P zbN).isSome = true := by
    unfold zeroBytesOk bodyOf at hzbOk
    cases h : nBodyOf P zbN <;> simp [h] at hzbOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.int n)
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.int n] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .int n) hbN hsb (fun _ _ h => by simp at h)
  have hfr0_0 : fr0.env[0]? = some (some (.int n)) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hblk_stmt : ∀ (k : Nat) st, blk.statements.toList[k]? = some st → blk.statements[k]? = some st := by
    intro k st hk; rw [← Array.getElem?_toList]; exact hk
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.call sp1 nuN #[na0] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0],
     by simp [fr0, frame0]; exact hblk_stmt 0 _ (by rw [hssN]; rfl), rfl⟩
  have hargs1N : (#[na0] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.int n] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hna0, hfr0_0]
  -- U execution
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hvBuf0 : vBuf ≠ v0 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h.symm)
  have hvPtr0 : vPtr ≠ v0 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inr (Or.inl h.symm))
  have hvPtrBuf : vPtr ≠ vBuf := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.2.1 (Or.inl h.symm)
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨boU, hbodyU, hresU⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbodyU
  constructor
  · intro hn64
    have hbud' := hbud hn64
    rcases hbody_call_step (vs := [.int 256 n]) hbodyU (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
      ⟨vals1, st1, env1, hcallNu, hbind1, hbody2⟩ | ⟨out, hcallNu, _⟩
    swap
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hretNu, _, _⟩ :=
        newUninit_sound (P := P) (regionLen := regionLen) (creations := creations)
          (rest := []) (s := s) (w := w) hnuOk hrel hn64 hbud' hcallNu
      cases hretNu
    obtain ⟨G1, w1, st1', e, hGle1, hG1Eq, hblks1, _, helen, hbe, hreq1, hretNu, hretN1, hrel1⟩ :=
      newUninit_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
        (s := s) (w := w) hnuOk hrel hn64 hbud' hcallNu
    cases hretNu
    have he1 : e ∈ G1.heap := by rw [hG1Eq]; simp
    have henv1 := bindVals_one_eq hbind1; subst henv1
    have hsi2 : stepInst S.ctx I ((({} : HEnv).insert v0 (.int 256 n)).insert vBuf (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n])) st1
        (.extractConst (.var vBuf) 0) = .ok [.ptr st.blocks.size 0] st1 := by
      simp [stepInst, evalOp]
    obtain ⟨env2, hbind2, hbody3⟩ := hbody_inst_step hbody2 hsi2 ⟨by simp, by simp, by simp, by simp⟩
    have henv2 := bindVals_one_eq hbind2; subst henv2
    have hevPtr : evalOp (((({} : HEnv).insert v0 (.int 256 n)).insert vBuf (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n])).insert vPtr (.ptr st.blocks.size 0)) (.var vPtr) =
        some (.ptr st.blocks.size 0) := by simp [evalOp]
    have hevLen : evalOp (((({} : HEnv).insert v0 (.int 256 n)).insert vBuf (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n])).insert vPtr (.ptr st.blocks.size 0)) (.var v0) =
        some (.int 256 n) := by
      simp only [evalOp, env_get_ne hvPtr0, env_get_ne hvBuf0, Std.TreeMap.getElem?_insert_self]
    let mbVal : Value := .agg #[.ptr e.addr, .int n, .int n]
    let fr1 := (fr0.setVal v1 mbVal).succ
    let fr2 := (fr1.setVal v2 mbVal).succ
    let fr3 := fr2.succ
    let fr4 := (fr3.setVal v3 (.ptr e.addr)).succ
    rcases hbody_call_step (vs := [.ptr st.blocks.size 0, .int 256 n]) hbody3
        (by simp [List.mapM_cons, List.mapM_nil, hevPtr, hevLen]) with
      ⟨vals3, st3, env3, hcallZb, hbind3, hbody4⟩ | ⟨out, hcallZb, _⟩
    swap
    · obtain ⟨hretZb, _, _, _, _⟩ :=
        zeroBytesN_sound (P := P) (regionLen := regionLen) (creations := creations)
          (rest := []) (s := s) (w := w1) hzbOk hrel1 he1 hbe (by omega) hnLt hcallZb
      cases hretZb
    let stZ := st1.write (if n = 0 then .empty else .at st.blocks.size 0) (List.replicate n (MByte.byte 0))
    obtain ⟨hretZb, hGle2, hrel2, hwr2, hretN2⟩ :=
      zeroBytesN_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := { fr4 with work := [], pending := some ⟨.define v4, #[]⟩ } :: rest)
        (s := s) (w := w1) hzbOk hrel1 he1 hbe (by omega) hnLt hcallZb
    cases hretZb
    have henv3 := bindVals_nil_eq hbind3; subst henv3
    have hbo4 := hbody_nil_eq hbody4; subst hbo4
    have hevBufFinal : evalOp (((({} : HEnv).insert v0 (.int 256 n)).insert vBuf (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n])).insert vPtr (.ptr st.blocks.size 0)) (.var vBuf) =
        some (.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n]) := by
      simp only [evalOp, env_get_ne hvPtrBuf, Std.TreeMap.getElem?_insert_self]
    have hoRet : o = .ret [.agg [.ptr st.blocks.size 0, .int 256 n, .int 256 n]] stZ := by
      rcases hresU with ⟨_, htU, _⟩ | ⟨vals, htU, rfl⟩ | ⟨_, htU, _⟩
      · rw [htmU] at htU; simp [stepTerm, hevBufFinal] at htU
      · rw [htmU] at htU; simp [stepTerm, hevBufFinal] at htU; subst htU; rfl
      · rw [htmU] at htU; simp [stepTerm, hevBufFinal] at htU
    -- Step N across the 5 statements of MemBuffer::new
    have hS0 := steps_call_body_define hat0 hargs1N hnuBodySome (by simp [fr0, frame0, hv1lt]) rfl hretN1
    have hat1 : AtStmt fr1 blk ⟨sid2, .define v2 (.forward nf)⟩ :=
      ⟨hfl, by simp [fr1, fr0, frame0, hentb, hblk0],
       by simp [fr1, fr0, frame0]; exact hblk_stmt 1 _ (by rw [hssN]; rfl), rfl⟩
    have hfr1_nf : fr1.env[nf.value]? = some (some mbVal) := by
      rw [hnf]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := mbVal) (by simp [fr0, frame0, hv1lt])
    have hS1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w1) hat1 hfr1_nf (by simp [fr1, fr0, frame0, hv2lt])
    have hat2 : AtStmt fr2 blk ⟨sidD, .drop (.value vd)⟩ :=
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hblk0],
       by simp [fr2, fr1, fr0, frame0]; exact hblk_stmt 2 _ (by rw [hssN]; rfl), rfl⟩
    have hvalD : fr2.env[vd]? = some (some mbVal) := by
      rw [hvd]
      by_cases h12 : v1 = v2
      · subst h12; simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv1lt]
      · simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, Ne.symm h12, hv1lt]
    have htyD : ∃ tyD, fr2.body.values[vd]?.map (·.ty) = some tyD := by
      rw [hvd]
      have hlt : v1 < fr2.body.values.size := by simp [fr2, Frame.succ, fr1, fr0, frame0, hv1lt]
      exact ⟨(fr2.body.values[v1]'hlt).ty, by simp [Array.getElem?_eq_getElem hlt]⟩
    obtain ⟨tyD, htyD⟩ := htyD
    have hS2 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w1) hat2 hvalD htyD (by simpa [fr2, Frame.succ, fr1, fr0, frame0] using hnoop)
    have hat3 : AtStmt fr3 blk ⟨sid3, .define v3 (.projectValue pv #[.field 0])⟩ :=
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
       by simp [fr3, fr2, fr1, fr0, frame0]; exact hblk_stmt 3 _ (by rw [hssN]; rfl), rfl⟩
    have hfr3_pv : fr3.env[pv.value]? = some (some mbVal) := by
      rw [hpv]; change fr2.env[v2]? = some (some mbVal)
      simpa [fr2] using setVal_env_self (fr := fr1) (v := v2) (x := mbVal) (by simp [fr1, fr0, frame0, hv2lt])
    have hS3 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w1 ⟨fr4 :: rest⟩ s w1 := by
      have hdef : (fr3.define v3 (.ptr e.addr) : InterpM Fe.EVM.Env World Frame) = pure (fr3.setVal v3 (.ptr e.addr)) :=
        define_eq (by simp [fr3, fr2, fr1, fr0, frame0, hv3lt])
      have hnxt : ((fr3.setVal v3 (.ptr e.addr)).next : InterpM Fe.EVM.Env World Frame) = pure fr4 :=
        next_eq hat3.flags hat3.block hat3.stmt
      have hproj : (#[Step.field 0].foldlM (projectValue fr3) mbVal : InterpM Fe.EVM.Env World Value) = pure (.ptr e.addr) := by
        simp [mbVal, projectValue, expectSome_some]
      unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat3]
      simp only [execStatement, statementWork, evalExpr, Frame.value, hfr3_pv, 
        pure_bind, hproj, hdef, hnxt]
      rfl
    have hat4 : AtStmt fr4 blk ⟨sid4, .define v4 (.call sp4 zbN #[np, nl] #[])⟩ :=
      ⟨hfl, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
       by simp [fr4, fr3, fr2, fr1, fr0, frame0]; exact hblk_stmt 4 _ (by rw [hssN]; rfl), rfl⟩
    have hfr4_np : fr4.env[np.value]? = some (some (.ptr e.addr)) := by
      rw [hnp]; simpa [fr4] using setVal_env_self (fr := fr3) (v := v3) (x := .ptr e.addr) (by simp [fr3, fr2, fr1, fr0, frame0, hv3lt])
    have hfr4_nl : fr4.env[nl.value]? = some (some (.int n)) := by
      rw [hnl]
      simp only [fr4, fr3, fr2, fr1, Frame.succ_env, setVal_env_ne hv30.symm, setVal_env_ne hv20.symm,
        setVal_env_ne hv10.symm, hfr0_0]
    have hargs4N : (#[np, nl] : Array Fe.IR.Operand).mapM (fun o => fr4.value o.value) =
        (pure #[.ptr (e.addr + 0), .int n] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hfr4_np, hfr4_nl]
    have hS4 := steps_call_body_define hat4 hargs4N hzbBodySome (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hv4lt]) rfl hretN2
    let fr5 := (fr4.setVal v4 .unit).succ
    have hfr5_nr : fr5.env[nr.value]? = some (some mbVal) := by
      rw [hnr]
      simp only [fr5, fr4, fr3, Frame.succ_env, setVal_env_ne hv42.symm, setVal_env_ne hv32.symm]
      simpa [fr2] using setVal_env_self (fr := fr1) (v := v2) (x := mbVal) (by simp [fr1, fr0, frame0, hv2lt])
    have hAtRet : AtReturn fr5 mbVal := by
      refine ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr5) hfl]; rfl,
        blk, some nr, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
        by rw [show fr5.stmt = 5 by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hssN]; rfl,
        htmN, by simp [RetVal, hfr5_nr]⟩
    have hblks3 : ∀ k < st.blocks.size, stZ.blocks[k]? = st.blocks[k]? := by
      intro k hk
      have hwrNe : stZ.blocks[k]? = st1.blocks[k]? := by
        by_cases hn0 : n = 0
        · simp [stZ, hn0, Fe.Sonatina.H.State.write]
        · simp only [stZ, hn0, ↓reduceIte]
          exact blocks_write_at_ne st1 st.blocks.size 0 _ k (by omega)
      rw [hwrNe, hblks1 k hk]
    have hreq3 : stZ.heapReq = st.heapReq + align32 n := by
      by_cases hn0 : n = 0
      · simpa [stZ, hn0, Fe.Sonatina.H.State.write] using hreq1
      · simpa [stZ, hn0, Fe.Sonatina.H.State.write] using hreq1
    refine ⟨st.blocks.size, e, _, stZ, _, hoRet, Nat.le_refl _,
      by simp [hG1Eq], hbe, helen, hreq3, by simp [hG1Eq], by simp [hG1Eq], by simp [hG1Eq],
      hblks3, W.le_trans hGle1 hGle2, hrel2, by simpa using hwr2,
      ⟨fr0, s, w, fr5, hent0, hS0.trans (.step hS1 (hS2.trans (.step hS3 hS4))), hAtRet⟩⟩
  · intro hnGe
    rcases hbody_call_step (vs := [.int 256 n]) hbodyU (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
      ⟨_, _, _, hcallNu, _, _⟩ | ⟨out, hcallNu, hbo⟩
    · have ⟨hc, _⟩ := newUninit_panic65 (regionLen := regionLen) (creations := creations)
        (s := s) (w := w) (rest := rest) hnuOk hnuP65 hnGe hnLt hcallNu
      cases hc
    · subst hbo
      have hoEqOut : o = .halt out := hresU
      subst hoEqOut
      obtain ⟨hoEq, hExNu⟩ := newUninit_panic65 (regionLen := regionLen) (creations := creations)
        (s := s) (w := w) (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
        hnuOk hnuP65 hnGe hnLt hcallNu
      obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exit hat0 hargs1N hnuBodySome hExNu
      exact ⟨hoEq, .inr ⟨fr0, s, w, m, sm, wm, hent0, hstEx, hExit⟩⟩

/-! ### Section 3: `DynString` size & `AbiFrame::len` helpers -/

theorem dynStringEncodedSize_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {v0U v1U : Fe.Sonatina.H.Val} {encU : Nat} {v0N v1N : Value} {cStr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynStringEncodedSizeOk P S.module gU gN = true)
    (hc : s.cells[cStr]? = some (some (.agg #[v0N, v1N, .int encU])))
    (hrun : ExecFunc S I gU [.agg [v0U, v1U, .int 256 encU]] st o) :
    o = .ret [.int 256 encU] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.int encU) s w := by
  unfold dynStringEncodedSizeOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vSz a0 rSz blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨ha0, hrSz⟩, _⟩, hstN⟩ := hrest
  rw [ha0] at hbdU; rw [hrSz] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 pl md nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨⟨hv1lt, hcf⟩, hplB⟩, hplP⟩, hnr⟩ := hstN
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  have hStep : stepInst S.ctx I (({} : HEnv).insert v0 (.agg [v0U, v1U, .int 256 encU])) st
      (.extractConst (.var v0) 2) = .ok [.int 256 encU] st := by
    simp [stepInst, evalOp]
  obtain ⟨env1, hbv1, hbm1'⟩ := hbody_inst_step hbm1 hStep ⟨by simp, by simp, by simp, by simp⟩
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm1'; subst hbo1
  have hoU : o = .ret [.int 256 encU] st := by
    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; rfl
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
  refine ⟨hoU, ?_⟩
  -- N side
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  obtain ⟨vi0, ti0, si0, ck0, sty0, fs0, fi2, hvi0, hti0, htk0, hsi0, hsk0, hfi2⟩ := hasCapFieldDS_spec hcf
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cStr []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cStr [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hstmts : blk.statements = #[⟨sid1, .define v1 (.load pl md)⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hplB' : pl.base = .capabilityTarget 0 := by
    cases hb' : pl.base with
    | capabilityTarget k =>
      rw [hb'] at hplB; simp only [BEq.beq] at hplB
      change (k == 0) = true at hplB; rw [beq_iff_eq] at hplB; subst hplB; rfl
    | _ => rw [hb'] at hplB; cases hplB
  have hplP' := projFieldIs_eq hplP
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.load pl md)⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hS0 := steps_load_capField_ds (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w)
    hat0 hplB' hplP' hfr0_0 hvi0 hti0 htk0 hsi0 hsk0 hfi2 hc rfl
    (by simp [fr0, frame0, hv1lt])
  let fr1 := (fr0.setVal v1 (.int encU)).succ
  have hfr1_r : fr1.env[nr.value]? = some (some (.int encU)) := by
    rw [hnr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int encU) (by simp [fr0, frame0, hv1lt])
  have hAtRet : AtReturn fr1 (.int encU) :=
    ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
     blk, some nr, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0, hstmts],
     htmN, by simp [RetVal, hfr1_r]⟩
  exact ⟨fr0, s, w, fr1, hent0, hS0, hAtRet⟩

theorem dynStringPayloadSize_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {v0U v1U : Fe.Sonatina.H.Val} {encU : Nat} {v0N v1N : Value} {cStr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynStringPayloadSizeOk P S.module gU gN = true)
    (hc : s.cells[cStr]? = some (some (.agg #[v0N, v1N, .int encU])))
    (hrun : ExecFunc S I gU [.agg [v0U, v1U, .int 256 encU]] st o) :
    o = .ret [.int 256 encU] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.int encU) s w := by
  unfold dynStringPayloadSizeOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vSz esU a0 rSz blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨rfl, rfl⟩, _⟩, hstN⟩ := hrest
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 sp1 esN args effs nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨hv1lt, hca⟩, hnr⟩, hesOk⟩ := hstN
  obtain ⟨a0N, rfl, rfl, ha0N⟩ := callArgsIs_1 hca
  have hesBodySome : (nBodyOf P esN).isSome = true := by
    unfold dynStringEncodedSizeOk bodyOf at hesOk
    cases h : nBodyOf P esN <;> cases hu' : uSingleBlock? S.module esU <;> simp [h, hu'] at hesOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cStr []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cStr [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hstmts : blk.statements = #[⟨sid1, .define v1 (.call sp1 esN #[a0N] #[])⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.call sp1 esN #[a0N] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargsN : (#[a0N] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cStr [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ha0N, hfr0_0]
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  rcases hbody_call_step (vs := [.agg [v0U, v1U, .int 256 encU]]) hbm1
      (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallEs, hbv1, hbm1'⟩ | ⟨out, hcallEs, _⟩
  swap
  · obtain ⟨hretEs, _⟩ := dynStringEncodedSize_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hesOk hc hcallEs
    cases hretEs
  obtain ⟨hretEs, hretN⟩ := dynStringEncodedSize_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
    (s := s) (w := w) hesOk hc hcallEs
  cases hretEs
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm1'; subst hbo1
  have hoU : o = .ret [.int 256 encU] st := by
    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; rfl
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
  refine ⟨hoU, ?_⟩
  have hS0 := steps_call_body_define hat0 hargsN hesBodySome (by simp [fr0, frame0, hv1lt]) rfl hretN
  let fr1 := (fr0.setVal v1 (.int encU)).succ
  have hfr1_r : fr1.env[nr.value]? = some (some (.int encU)) := by
    rw [hnr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int encU) (by simp [fr0, frame0, hv1lt])
  have hAtRet : AtReturn fr1 (.int encU) :=
    ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
     blk, some nr, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0, hstmts],
     htmN, by simp [RetVal, hfr1_r]⟩
  exact ⟨fr0, s, w, fr1, hent0, hS0, hAtRet⟩

theorem abiFieldSizeDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {v0U v1U : Fe.Sonatina.H.Val} {encU : Nat} {v0N v1N : Value} {cStr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiFieldSizeDynOk P S.module gU gN = true)
    (hencLt : encU < 2 ^ 256)
    (hc : s.cells[cStr]? = some (some (.agg #[v0N, v1N, .int encU])))
    (hrun : ExecFunc S I gU [.agg [v0U, v1U, .int 256 encU]] st o) :
    (32 + encU < 2 ^ 256 →
      o = .ret [.int 256 (32 + encU)] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.int (32 + encU : Nat)) s w) ∧
    (2 ^ 256 ≤ 32 + encU →
      o = .halt (.ends (.error (.revert (panicData 17)))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.panic 17)) := by
  unfold abiFieldSizeDynOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 fU body hus hfU hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vPs psU a0 bidDyn bidElse hbd1 htm1
  simp only [Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨ha0, hdyn⟩ := hrest
  rw [ha0] at hbd1
  split at hdyn; swap; · cases hdyn
  rename_i bDyn hbDyn
  split at hdyn; swap; · cases hdyn
  rename_i vAdd vOvf aPs aOvf bidPan bidRet hbDynBd hbDynTm
  simp only [Bool.and_eq_true, beq_iff_eq] at hdyn
  obtain ⟨⟨haPs, haOvf⟩, hpan⟩ := hdyn
  rw [haPs] at hbDynBd; rw [haOvf] at hbDynTm
  split at hpan; swap; · cases hpan
  rename_i bPan bRet nb0 nb1 hbPan hbRet hnb0 hnb1
  simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, beq_iff_eq, bne_iff_ne] at hpan
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbDynPh, hbPanPh⟩, hbPanBd⟩, hvAddOvf⟩, hbPanTm⟩, hbRetPh⟩, hbRetBd⟩, hbRetTm⟩, hnb0P⟩, hnb1P⟩, hnb0M⟩ := hpan
  split at hnb0M; swap; · cases hnb0M
  rename_i sid1 v1 sp1 psN args effs sid2 v2 f1 sid3 vDyn cDyn cnd tT eT hnb0Stmts hnb0Term
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hnb0M
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hvDynLt⟩, hvDyn2⟩, hca⟩, hf1⟩, hcDyn⟩, hcnd⟩, htTBlk⟩, htTArgs⟩, hpsOk⟩, hnb1M⟩ := hnb0M
  split at hnb1M; swap; · cases hnb1M
  rename_i sid4 v32 c32 sid5 vRes lAdd rAdd rr hnb1Stmts hnb1Term
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hnb1M
  obtain ⟨⟨⟨⟨⟨⟨⟨hv32Lt, hvResLt⟩, hv32_2⟩, hv32U256⟩, hc32⟩, hlAdd⟩, hrAdd⟩, hrr⟩ := hnb1M
  obtain ⟨a0N, rfl, rfl, ha0N⟩ := callArgsIs_1 hca
  have hpsBodySome : (nBodyOf P psN).isSome = true := by
    unfold dynStringPayloadSizeOk bodyOf at hpsOk
    cases h : nBodyOf P psN <;> cases hu' : uSingleBlock? S.module psU <;> simp [h, hu'] at hpsOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  -- Common U prefix: call psU -> jump bDyn -> uaddo 32 encU
  obtain ⟨fU', env0, hfU', _, _, hb1Find, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [hfU] at hfU'; cases hfU'
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1Find hph1 hblks
  rw [hbd1] at hbm1
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cStr []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cStr [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
    intro k st hk; rw [← Array.getElem?_toList]; exact hk
  have hnb1_stmt : ∀ (k : Nat) st, nb1.statements.toList[k]? = some st → nb1.statements[k]? = some st := by
    intro k st hk; rw [← Array.getElem?_toList]; exact hk
  have hat0 : AtStmt fr0 nb0 ⟨sid1, .define v1 (.call sp1 psN #[a0N] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0]; exact hnb0_stmt 0 _ (by rw [hnb0Stmts]; rfl), rfl⟩
  have hargsN : (#[a0N] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cStr [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ha0N, hfr0_0]
  rcases hbody_call_step (vs := [.agg [v0U, v1U, .int 256 encU]]) hbm1
      (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallPs, hbv1, hbm1'⟩ | ⟨out, hcallPs, _⟩
  swap
  · obtain ⟨hretPs, _⟩ := dynStringPayloadSize_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hpsOk hc hcallPs
    cases hretPs
  obtain ⟨hretPs, hretN⟩ := dynStringPayloadSize_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
    (s := s) (w := w) hpsOk hc hcallPs
  cases hretPs
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm1'; subst hbo1
  have hrDyn : ExecBlocks S I fU (({} : HEnv).insert v0 (.agg [v0U, v1U, .int 256 encU]) |>.insert vPs (.int 256 encU))
      (some b1.id) bidDyn st o := by
    rcases hres1 with ⟨tgt, ht, hnext⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
    · rw [htm1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
      subst ht; exact hnext
    · rw [htm1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
    · rw [htm1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
  have hbidDyn := hblock_id_eq hbDyn
  obtain ⟨boDyn, hbmDyn, hresDyn⟩ := hblocks_step_body (hbidDyn ▸ hbDyn) hbDynPh (hbidDyn ▸ hrDyn)
  rw [hbDynBd] at hbmDyn
  -- Common N prefix up to nb1 stmt 1 (checked add)
  have hS0 := steps_call_body_define hat0 hargsN hpsBodySome (by simp [fr0, frame0, hv1lt]) rfl hretN
  let fr1 := (fr0.setVal v1 (.int encU)).succ
  have hat1 : AtStmt fr1 nb0 ⟨sid2, .define v2 (.forward f1)⟩ :=
    ⟨hfl, by simp [fr1, fr0, frame0, hentb, hnb0], by simp [fr1, fr0, frame0]; exact hnb0_stmt 1 _ (by rw [hnb0Stmts]; rfl), rfl⟩
  have hfr1_f1 : fr1.env[f1.value]? = some (some (.int encU)) := by
    rw [hf1]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int encU) (by simp [fr0, frame0, hv1lt])
  have hS1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat1 hfr1_f1 (by simp [fr1, fr0, frame0, hv2lt])
  let fr2 := (fr1.setVal v2 (.int encU)).succ
  have hat2 : AtStmt fr2 nb0 ⟨sid3, .define vDyn (.const cDyn)⟩ :=
    ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hnb0], by simp [fr2, fr1, fr0, frame0]; exact hnb0_stmt 2 _ (by rw [hnb0Stmts]; rfl), rfl⟩
  have hS2 := step_define_constBool (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat2 hcDyn (by simp [fr2, fr1, fr0, frame0, hvDynLt])
  let fr3 := (fr2.setVal vDyn (.bool true)).succ
  let frB1 := fr3.goto 1
  have hbr : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨frB1 :: rest⟩ s w := by
    have hstNone : nb0.statements[fr3.stmt]? = none := by
      rw [show fr3.stmt = 3 by simp [fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hnb0Stmts]; rfl
    have hfr3_c : fr3.env[cnd.value]? = some (some (.bool true)) := by
      rw [hcnd]; simpa [fr3] using setVal_env_self (fr := fr2) (v := vDyn) (x := .bool true) (by simp [fr2, fr1, fr0, frame0, hvDynLt])
    have hgt := stepTo_branch (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3) (blk := nb0) (blkT := nb1) (bb := true) (vs := []) (rest := rest) (s := s) (w := w)
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hnb0], hstNone, rfl⟩
      hnb0Term hfr3_c (by simp [fr3, fr2, fr1, fr0, frame0, htTBlk, hnb1])
      (by simp [hnb1P, htTArgs]) (by intro v hv; simp [hnb1P] at hv)
      (by simp [htTArgs]) (by intro _ _ _ _ h; cases h)
    simpa [Frame.jumpArgs, Frame.goto, hnb1P, htTBlk, frB1] using hgt
  have hatB1_0 : AtStmt frB1 nb1 ⟨sid4, .define v32 (.const c32)⟩ :=
    ⟨hfl, by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hnb1],
     by simp [frB1, Frame.goto]; exact hnb1_stmt 0 _ (by rw [hnb1Stmts]; rfl), rfl⟩
  have hS3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hatB1_0 (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32)
    (by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hv32Lt])
  let frB1_1 := (frB1.setVal v32 (.int 32)).succ
  have hatB1_1 : AtStmt frB1_1 nb1 ⟨sid5, .define vRes (.binary (.add .checked) lAdd rAdd)⟩ :=
    ⟨hfl, by simp [frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hnb1],
     by simp [frB1_1, frB1, Frame.goto]; exact hnb1_stmt 1 _ (by rw [hnb1Stmts]; rfl), rfl⟩
  have hfrB1_1_l : frB1_1.env[lAdd.value]? = some (some (.int 32)) := by
    rw [hlAdd]; simpa [frB1_1] using setVal_env_self (fr := frB1) (v := v32) (x := .int 32)
      (by simp [frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hv32Lt])
  have hfrB1_1_r : frB1_1.env[rAdd.value]? = some (some (.int encU)) := by
    rw [hrAdd]
    simp only [frB1_1, Frame.succ_env, setVal_env_ne hv32_2.symm, frB1, Frame.goto, fr3,
      setVal_env_ne hvDyn2.symm]
    simpa [fr2] using setVal_env_self (fr := fr1) (v := v2) (x := .int encU) (by simp [fr1, fr0, frame0, hv2lt])
  have hAddN := step_define_checkedAdd256 (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hatB1_1 (by simp [frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hlAdd, hv32U256])
    hfrB1_1_l hfrB1_1_r (by decide) hencLt (by simp [frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hvResLt])
  have hPreN : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB1_1 :: rest⟩ s w :=
    hS0.trans (.step hS1 (.step hS2 (.step hbr (.single hS3))))
  constructor
  · intro hlt
    have huadd : stepInst S.ctx I (({} : HEnv).insert v0 (.agg [v0U, v1U, .int 256 encU]) |>.insert vPs (.int 256 encU)) st
        (.base (.ovf .uaddo (.imm 256 32) (.var vPs))) = .ok [.int 256 (32 + encU), .int 1 0] st := by
      have hcond : decide (32 + encU ≥ 2 ^ 256) = false := by simp; omega
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap]
      omega
    obtain ⟨env2, hbv2, hbmDyn'⟩ := hbody_inst_step hbmDyn huadd ⟨by simp, by simp, by simp, by simp⟩
    have henv2 := bindVals_two_eq hbv2; subst henv2
    have hboDyn := hbody_nil_eq hbmDyn'; subst hboDyn
    have hoU : o = .ret [.int 256 (32 + encU)] st := by
      rcases hresDyn with ⟨tgt, ht, hnext⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hbDynTm] at ht
        simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
        subst ht
        have hbidRet := hblock_id_eq hbRet
        obtain ⟨boR, hbmR, hresR⟩ := hblocks_step_body (hbidRet ▸ hbRet) hbRetPh (hbidRet ▸ hnext)
        rw [hbRetBd] at hbmR; have hboR := hbody_nil_eq hbmR; subst hboR
        have hevAdd : evalOp (((({} : HEnv).insert v0 (.agg [v0U, v1U, .int 256 encU])).insert vPs (.int 256 encU)).insert vAdd (.int 256 (32 + encU)) |>.insert vOvf (.int 1 0)) (.var vAdd) =
            some (.int 256 (32 + encU)) := by
          simp only [evalOp, env_get_ne hvAddOvf.symm, Std.TreeMap.getElem?_insert_self]
        rcases hresR with ⟨_, htR, _⟩ | ⟨vals, htR, rfl⟩ | ⟨_, htR, _⟩
        · rw [hbRetTm] at htR; simp [stepTerm, hevAdd] at htR
        · rw [hbRetTm] at htR; simp [stepTerm, hevAdd] at htR; subst htR; rfl
        · rw [hbRetTm] at htR; simp [stepTerm, hevAdd] at htR
      · rw [hbDynTm] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
      · rw [hbDynTm] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
    refine ⟨hoU, ?_⟩
    let frB1_2 := (frB1_1.setVal vRes (.int (32 + encU : Nat))).succ
    have hfrB1_2_r : frB1_2.env[rr.value]? = some (some (.int (32 + encU : Nat))) := by
      rw [hrr]; simpa [frB1_2] using setVal_env_self (fr := frB1_1) (v := vRes) (x := .int (32 + encU : Nat))
        (by simp [frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hvResLt])
    have hAtRet : AtReturn frB1_2 (.int (32 + encU : Nat)) :=
      ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := frB1_2) hfl]; rfl,
       nb1, some rr, by simp [frB1_2, frB1_1, frB1, Frame.goto, fr3, fr2, fr1, fr0, frame0, hnb1],
       by rw [show frB1_2.stmt = 2 by simp [frB1_2, frB1_1, frB1, Frame.goto], ← Array.getElem?_toList, hnb1Stmts]; rfl,
       hnb1Term, by simp [RetVal, hfrB1_2_r]⟩
    exact ⟨fr0, s, w, frB1_2, hent0, hPreN.trans (.single (hAddN.1 hlt)), hAtRet⟩
  · intro hge
    have huadd : stepInst S.ctx I (({} : HEnv).insert v0 (.agg [v0U, v1U, .int 256 encU]) |>.insert vPs (.int 256 encU)) st
        (.base (.ovf .uaddo (.imm 256 32) (.var vPs))) = .ok [.int 256 ((32 + encU) % 2 ^ 256), .int 1 1] st := by
      have hcond : decide (32 + encU ≥ 2 ^ 256) = true := by simp; omega
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap]
      omega
    obtain ⟨env2, hbv2, hbmDyn'⟩ := hbody_inst_step hbmDyn huadd ⟨by simp, by simp, by simp, by simp⟩
    have henv2 := bindVals_two_eq hbv2; subst henv2
    have hboDyn := hbody_nil_eq hbmDyn'; subst hboDyn
    have hoU : o = .halt (.ends (.error (.revert (panicData 17)))) := by
      rcases hresDyn with ⟨tgt, ht, hnext⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hbDynTm] at ht
        simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
        subst ht
        have hbidPan := hblock_id_eq hbPan
        obtain ⟨boP, hbmP, hresP⟩ := hblocks_step_body (hbidPan ▸ hbPan) hbPanPh (hbidPan ▸ hnext)
        rw [hbPanBd] at hbmP; have hboP := hbody_nil_eq hbmP; subst hboP
        rcases hresP with ⟨_, htP, _⟩ | ⟨_, htP, _⟩ | ⟨outP, htP, rfl⟩
        · rw [hbPanTm] at htP; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at htP
        · rw [hbPanTm] at htP; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at htP
        · rw [hbPanTm] at htP
          simp only [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
            Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at htP
          cases htP
          exact congrArg (fun d => FOut.halt (.ends (.error (.revert d)))) (revertWordData_panic 17)
      · rw [hbDynTm] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
      · rw [hbDynTm] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
    exact ⟨hoU, .inr ⟨fr0, s, w, ⟨frB1_1 :: rest⟩, s, w, hent0, hPreN, hAddN.2 hge⟩⟩

theorem abiSingleRootSizeDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {v0U v1U : Fe.Sonatina.H.Val} {encU : Nat} {v0N v1N : Value} {cStr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiSingleRootSizeDynOk P S.module gU gN = true)
    (hencLt : encU < 2 ^ 256)
    (hc : s.cells[cStr]? = some (some (.agg #[v0N, v1N, .int encU])))
    (hrun : ExecFunc S I gU [.agg [v0U, v1U, .int 256 encU]] st o) :
    (32 + encU < 2 ^ 256 →
      o = .ret [.int 256 (32 + encU)] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.int (32 + encU : Nat)) s w) ∧
    (2 ^ 256 ≤ 32 + encU →
      o = .halt (.ends (.error (.revert (panicData 17)))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] rest s w (.panic 17)) := by
  unfold abiSingleRootSizeDynOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vSz afsU a0 rSz blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨rfl, rfl⟩, _⟩, hstN⟩ := hrest
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 sp1 afsN args effs nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨hv1lt, hca⟩, hnr⟩, hafsOk⟩ := hstN
  obtain ⟨a0N, rfl, rfl, ha0N⟩ := callArgsIs_1 hca
  have hafsBodySome : (nBodyOf P afsN).isSome = true := by
    unfold abiFieldSizeDynOk bodyOf at hafsOk
    cases h : nBodyOf P afsN <;> cases hu' : uSingleBlock? S.module afsU <;>
    cases hf' : S.module.func? afsU <;> simp [h, hu', hf'] at hafsOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cStr []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cStr [])] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cStr [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hstmts : blk.statements = #[⟨sid1, .define v1 (.call sp1 afsN #[a0N] #[])⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.call sp1 afsN #[a0N] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargsN : (#[a0N] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cStr [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ha0N, hfr0_0]
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  constructor
  · intro hlt
    rcases hbody_call_step (vs := [.agg [v0U, v1U, .int 256 encU]]) hbm1
        (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
      ⟨vals1, st1, env1, hcallA, hbv1, hbm1'⟩ | ⟨out, hcallA, _⟩
    swap
    · have ⟨hretA, _⟩ := (abiFieldSizeDyn_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := []) (s := s) (w := w) hafsOk hencLt hc hcallA).1 hlt
      cases hretA
    obtain ⟨hretA, hretN⟩ := (abiFieldSizeDyn_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
      (s := s) (w := w) hafsOk hencLt hc hcallA).1 hlt
    cases hretA
    have henv1 := bindVals_one_eq hbv1; subst henv1
    have hbo1 := hbody_nil_eq hbm1'; subst hbo1
    have hoU : o = .ret [.int 256 (32 + encU)] st := by
      rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; rfl
      · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    refine ⟨hoU, ?_⟩
    have hS0 := steps_call_body_define hat0 hargsN hafsBodySome (by simp [fr0, frame0, hv1lt]) rfl hretN
    let fr1 := (fr0.setVal v1 (.int (32 + encU : Nat))).succ
    have hfr1_r : fr1.env[nr.value]? = some (some (.int (32 + encU : Nat))) := by
      rw [hnr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int (32 + encU : Nat)) (by simp [fr0, frame0, hv1lt])
    have hAtRet : AtReturn fr1 (.int (32 + encU : Nat)) :=
      ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
       blk, some nr, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0, hstmts],
       htmN, by simp [RetVal, hfr1_r]⟩
    exact ⟨fr0, s, w, fr1, hent0, hS0, hAtRet⟩
  · intro hge
    rcases hbody_call_step (vs := [.agg [v0U, v1U, .int 256 encU]]) hbm1
        (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
      ⟨_, _, _, hcallA, _, _⟩ | ⟨out, hcallA, hbo1⟩
    · have ⟨hretA, _⟩ := (abiFieldSizeDyn_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := []) (s := s) (w := w) hafsOk hencLt hc hcallA).2 hge
      cases hretA
    · subst hbo1
      have hoEq : o = .halt out := hres1; subst hoEq
      obtain ⟨hretA, hExA⟩ := (abiFieldSizeDyn_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
        (s := s) (w := w) hafsOk hencLt hc hcallA).2 hge
      obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exit hat0 hargsN hafsBodySome hExA
      exact ⟨hretA, .inr ⟨fr0, s, w, m, sm, wm, hent0, hstEx, hExit⟩⟩

theorem abiFrameLen_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {v0U : Fe.Sonatina.H.Val} {lenU : Nat} {v0N : Value} {cFrm : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiFrameLenOk P S.module gU gN = true)
    (hc : s.cells[cFrm]? = some (some (.agg #[v0N, .int lenU])))
    (hrun : ExecFunc S I gU [.agg [v0U, .int 256 lenU]] st o) :
    o = .ret [.int 256 lenU] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cFrm [])] #[] rest s w (.int lenU) s w := by
  unfold abiFrameLenOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vLen a0 rLen blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨ha0, hrLen⟩, _⟩, hstN⟩ := hrest
  rw [ha0] at hbdU; rw [hrLen] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 pl md nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨⟨hv1lt, hcf⟩, hplB⟩, hplP⟩, hnr⟩ := hstN
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  have hStep : stepInst S.ctx I (({} : HEnv).insert v0 (.agg [v0U, .int 256 lenU])) st
      (.extractConst (.var v0) 1) = .ok [.int 256 lenU] st := by
    simp [stepInst, evalOp]
  obtain ⟨env1, hbv1, hbm1'⟩ := hbody_inst_step hbm1 hStep ⟨by simp, by simp, by simp, by simp⟩
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm1'; subst hbo1
  have hoU : o = .ret [.int 256 lenU] st := by
    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht; subst ht; rfl
    · rw [htmU] at ht; simp [stepTerm, evalOp] at ht
  refine ⟨hoU, ?_⟩
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt1 : 1 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  obtain ⟨vi0, ti0, si0, ck0, sty0, fs0, fi1, hvi0, hti0, htk0, hsi0, hsk0, hfi1⟩ := hasCapFieldDS_spec hcf
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cFrm []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cFrm [])] #[] s w fr0 s w :=
    enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell cFrm [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cFrm []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hstmts : blk.statements = #[⟨sid1, .define v1 (.load pl md)⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hplB' : pl.base = .capabilityTarget 0 := by
    cases hb' : pl.base with
    | capabilityTarget k =>
      rw [hb'] at hplB; simp only [BEq.beq] at hplB
      change (k == 0) = true at hplB; rw [beq_iff_eq] at hplB; subst hplB; rfl
    | _ => rw [hb'] at hplB; cases hplB
  have hplP' := projFieldIs_eq hplP
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.load pl md)⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hS0 := steps_load_capField_ds (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w)
    hat0 hplB' hplP' hfr0_0 hvi0 hti0 htk0 hsi0 hsk0 hfi1 hc rfl
    (by simp [fr0, frame0, hv1lt])
  let fr1 := (fr0.setVal v1 (.int lenU)).succ
  have hfr1_r : fr1.env[nr.value]? = some (some (.int lenU)) := by
    rw [hnr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int lenU) (by simp [fr0, frame0, hv1lt])
  have hAtRet : AtReturn fr1 (.int lenU) :=
    ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
     blk, some nr, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0, hstmts],
     htmN, by simp [RetVal, hfr1_r]⟩
  exact ⟨fr0, s, w, fr1, hent0, hS0, hAtRet⟩

/-! ### Section 4: `copy_raw`, `copy`, `AbiFrame::copy_from`, `DynString::encoded_span`, `DynString::encode` -/

theorem copyRaw_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {dst src : HeapEntry} {dstOff srcOff len : Nat} {rest : List Frame}
    (hok : copyRawOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hdFit : dstOff + len ≤ dst.len) (hsFit : srcOff + len ≤ src.len)
    (hsrcWr : ∀ j < len, Written G src.block (srcOff + j))
    (hlenLt : len < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr dst.block dstOff, .ptr src.block srcOff, .int 256 len] st o) :
    let bs := w.memory.readWithPadding (src.addr + srcOff) len
    let rd : Fe.Sonatina.H.Range := if len = 0 then .empty else .at dst.block dstOff
    let w' : World := { w with memory := bs.write 0 w.memory (dst.addr + dstOff) len }
    let st' : Fe.Sonatina.H.State := st.write rd (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (dst.block, dstOff, dstOff + len) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < len, Written G' dst.block (dstOff + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN
      #[.ptr (dst.addr + dstOff), .ptr (src.addr + srcOff), .int len] #[] rest s w .unit s w' := by
  intro bs rd w' st' G'
  obtain ⟨hevm, _, hGle, hRel', hwr'⟩ := StRel.mcopyRange (I := I) hrel hdst hsrc hdFit hsFit hsrcWr
  have hdstLt : dst.addr + dstOff < 2 ^ 256 := by
    have := hrel.heap.inMem dst hdst; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega
  have hsrcLt : src.addr + srcOff < 2 ^ 256 := by
    have := hrel.heap.inMem src hsrc; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega
  unfold copyRawOk at hok
  split at hok; swap; · cases hok
  rename_i vDst vSrc vLen b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i aD aS aL blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨hvDS, hvDL⟩, hvSL⟩, haD⟩, haS⟩, haL⟩, _⟩, hstN⟩ := hrest
  rw [haD, haS, haL] at hbdU
  split at hstN; swap; · cases hstN
  rename_i sid0 vMc sp0 mcN args effs hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstN
  obtain ⟨⟨hvMcLt, hca⟩, hmcFn⟩ := hstN
  obtain ⟨na0, na1, na2, rfl, rfl, hna0, hna1, hna2⟩ := callArgsIs_3 hca
  cases hfn : P.funcs[mcN]? with
  | none => simp [hfn] at hmcFn
  | some fn =>
    rw [hfn] at hmcFn; dsimp only at hmcFn
    split at hmcFn; swap; · cases hmcFn
    rename_i ps res ta hfk
    simp only [Bool.and_eq_true, beq_iff_eq] at hmcFn
    obtain ⟨⟨⟨hpsz, hp0⟩, hp1⟩, hp2⟩ := hmcFn
    -- U side
    obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have henv0 := bindVals_three_eq hbind; subst henv0
    obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbdU] at hbm1
    have hEvD : evalOp (((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vDst) =
        some (.ptr dst.block dstOff) := by
      simp only [evalOp, env_get_ne hvDL.symm, env_get_ne hvDS.symm, Std.TreeMap.getElem?_insert_self]
    have hEvS : evalOp (((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vSrc) =
        some (.ptr src.block srcOff) := by
      simp only [evalOp, env_get_ne hvSL.symm, Std.TreeMap.getElem?_insert_self]
    have hEvL : evalOp (((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vLen) =
        some (.int 256 len) := by simp [evalOp]
    have hStep : stepInst S.ctx I (((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) st
        (.base (.evm .mcopy [.var vDst, .var vSrc, .var vLen])) = .ok [] st' := by
      simp [stepInst, List.mapM_cons, List.mapM_nil, hEvD, hEvS, hEvL, Fe.Sonatina.H.Val.isScalar, hevm, st', rd, bs]
    obtain ⟨env1, hbv1, hbm1'⟩ := hbody_inst_step hbm1 hStep ⟨by simp, by simp, by simp, by simp⟩
    have hbo1 := hbody_nil_eq hbm1'; subst hbo1
    have hoU : o = .ret [] st' := by
      rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
      · rw [htmU] at ht; simp [stepTerm] at ht
      · rw [htmU] at ht; simp [stepTerm] at ht; subst ht; rfl
      · rw [htmU] at ht; simp [stepTerm] at ht
    refine ⟨hoU, hGle, hRel', hwr', ?_⟩
    -- N side
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
    have hvlt3 : 3 ≤ body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
    let fr0 := (((frame0 gN body #[] s.cells.size).setVal 0 (.ptr (dst.addr + dstOff))).setVal 1 (.ptr (src.addr + srcOff))).setVal 2 (.int len)
    have hent0 : EnterOk P (specHost regionLen creations) I gN
        #[.ptr (dst.addr + dstOff), .ptr (src.addr + srcOff), .int len] #[] s w fr0 s w :=
      enterSimpleBody3 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) hbN hsb (fun _ _ h => by simp at h)
    have hfr0_0 : fr0.env[0]? = some (some (.ptr (dst.addr + dstOff))) := by
      simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
    have hfr0_1 : fr0.env[1]? = some (some (.ptr (src.addr + srcOff))) := by
      simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
    have hfr0_2 : fr0.env[2]? = some (some (.int len)) := by
      simp [fr0, Frame.setVal, frame0, show 2 < body.values.size by omega]
    have hstmts : blk.statements = #[⟨sid0, .define vMc (.call sp0 mcN #[na0, na1, na2] #[])⟩] := by
      have := congrArg Array.mk hssN; simpa using this
    have hat0 : AtStmt fr0 blk ⟨sid0, .define vMc (.call sp0 mcN #[na0, na1, na2] #[])⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
    have hStepN := step_call_mcopy (regionLen := regionLen) (creations := creations) (I := I)
      (rest := rest) (s := s) (w := w)
      hat0 hfn hfk hpsz hp0 hp1 hp2 (by rw [hna0]; exact hfr0_0) (by rw [hna1]; exact hfr0_1)
      (by rw [hna2]; exact hfr0_2) hdstLt hsrcLt hlenLt
      (Nat.le_trans (by omega) (hrel.heap.inMem src hsrc).2) (by simp [fr0, frame0, hvMcLt])
    let fr1 := (fr0.setVal vMc .unit).succ
    have hAtRet : AtReturn fr1 .unit :=
      ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
       blk, none, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0, hstmts],
       htmN, rfl⟩
    exact ⟨fr0, s, w, fr1, hent0, .single hStepN, hAtRet⟩

theorem copySlice_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {dst src : HeapEntry} {dstOff srcOff len objBlk cSl : Nat} {rest : List Frame}
    (hok : copySliceOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hdFit : dstOff + len ≤ dst.len) (hsFit : srcOff + len ≤ src.len)
    (hsrcWr : ∀ j < len, Written G src.block (srcOff + j))
    (hlenLt : len < 2 ^ 256)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr src.block srcOff))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len])))
    (hrun : ExecFunc S I gU [.ptr dst.block dstOff, .ptr objBlk 0] st o) :
    let bs := w.memory.readWithPadding (src.addr + srcOff) len
    let rd : Fe.Sonatina.H.Range := if len = 0 then .empty else .at dst.block dstOff
    let w' : World := { w with memory := bs.write 0 w.memory (dst.addr + dstOff) len }
    let st' : Fe.Sonatina.H.State := st.write rd (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (dst.block, dstOff, dstOff + len) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < len, Written G' dst.block (dstOff + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN
      #[.ptr (dst.addr + dstOff), .ref (.cell cSl [])] #[] rest s w .unit s w' := by
  intro bs rd w' st' G'
  unfold copySliceOk at hok
  split at hok; swap; · cases hok
  rename_i vDst vSl slSn b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vSrc ptrU aSl0 vLen lenU aSl1 crU aDst aSrc aLen blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvDSl, hvSSl⟩, hvSD⟩, hvLD⟩, hvLS⟩, haSl0⟩, haSl1⟩, haDst⟩, haSrc⟩, haLen⟩, _⟩, hstN⟩ := hrest
  rw [haSl0, haSl1, haDst, haSrc, haLen] at hbdU
  split at hstN; swap; · cases hstN
  rename_i sid0 vP sp0 ptrN aP eP sid1 vL sp1 lenN aL eL sid2 vC sp2 crN aC eC hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPLt, hvLLt⟩, hvCLt⟩, hvP0⟩, hvP1⟩, hvL0⟩, hvLP⟩, hcaP⟩, hcaL⟩, hcaC⟩, hptrOk⟩, hlenOk⟩, hcrOk⟩ := hstN
  obtain ⟨oP, rfl, rfl, hoP⟩ := callArgsIs_1 hcaP
  obtain ⟨oL, rfl, rfl, hoL⟩ := callArgsIs_1 hcaL
  obtain ⟨oC0, oC1, oC2, rfl, rfl, hoC0, hoC1, hoC2⟩ := callArgsIs_3 hcaC
  unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk at hptrOk hlenOk
  simp only [Bool.and_eq_true] at hptrOk hlenOk
  obtain ⟨hptrU, hptrN⟩ := hptrOk
  obtain ⟨hlenU, hlenN⟩ := hlenOk
  have hptrBodySome : (nBodyOf P ptrN).isSome = true := by
    unfold Fe.Link2.sliceFieldLoadNOk at hptrN; cases h : nBodyOf P ptrN <;> simp [h] at hptrN ⊢
  have hlenBodySome : (nBodyOf P lenN).isSome = true := by
    unfold Fe.Link2.sliceFieldLoadNOk at hlenN; cases h : nBodyOf P lenN <;> simp [h] at hlenN ⊢
  have hcrBodySome : (nBodyOf P crN).isSome = true := by
    unfold copyRawOk bodyOf at hcrOk; cases h : nBodyOf P crN <;> cases hu' : uSingleBlock? S.module crU <;> simp [h, hu'] at hcrOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt2 : 2 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr (dst.addr + dstOff))).setVal 1 (.ref (.cell cSl []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ptr (dst.addr + dstOff), .ref (.cell cSl [])] #[] s w fr0 s w :=
    enterSimpleBody2 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) hbN hsb (fun i hi h => by
        cases i with
        | zero => simp at h
        | succ j => cases j with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
  have hfr0_0 : fr0.env[0]? = some (some (.ptr (dst.addr + dstOff))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cSl []))) := by
    simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
  have hblk_stmt : ∀ (k : Nat) st, blk.statements.toList[k]? = some st → blk.statements[k]? = some st := by
    intro k st hk; rw [← Array.getElem?_toList]; exact hk
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_two_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm1
      (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallP, hbv1, hbm2⟩ | ⟨out, hcallP, _⟩
  swap
  · have hretP := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; have := hrel.heap.inMem src hsrc; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega) hcallP
    cases hretP
  have hretP := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; have := hrel.heap.inMem src hsrc; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega) hcallP
  cases hretP
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hEvSl1 : evalOp (((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSl (.ptr objBlk 0)).insert vSrc (.ptr src.block srcOff)) (.var vSl) =
      some (.ptr objBlk 0) := by
    simp only [evalOp, env_get_ne hvSSl, Std.TreeMap.getElem?_insert_self]
  rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm2
      (by simp [List.mapM_cons, List.mapM_nil, hEvSl1]) with
    ⟨vals2, st2, env2, hcallL, hbv2, hbm3⟩ | ⟨out, hcallL, _⟩
  swap
  · have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
    cases hretL
  have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
  cases hretL
  have henv2 := bindVals_one_eq hbv2; subst henv2
  have hEvD2 : evalOp ((((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSl (.ptr objBlk 0)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vDst) =
      some (.ptr dst.block dstOff) := by
    simp only [evalOp, env_get_ne hvLD, env_get_ne hvSD, env_get_ne hvDSl.symm, Std.TreeMap.getElem?_insert_self]
  have hEvS2 : evalOp ((((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSl (.ptr objBlk 0)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vSrc) =
      some (.ptr src.block srcOff) := by
    simp only [evalOp, env_get_ne hvLS, Std.TreeMap.getElem?_insert_self]
  have hEvL2 : evalOp ((((({} : HEnv).insert vDst (.ptr dst.block dstOff)).insert vSl (.ptr objBlk 0)).insert vSrc (.ptr src.block srcOff)).insert vLen (.int 256 len)) (.var vLen) =
      some (.int 256 len) := by simp [evalOp]
  -- N frames
  let fr1 := (fr0.setVal vP (.ptr (src.addr + srcOff))).succ
  let fr2 := (fr1.setVal vL (.int len)).succ
  rcases hbody_call_step (vs := [.ptr dst.block dstOff, .ptr src.block srcOff, .int 256 len]) hbm3
      (by simp [List.mapM_cons, List.mapM_nil, hEvD2, hEvS2, hEvL2]) with
    ⟨vals3, st3, env3, hcallC, hbv3, hbm4⟩ | ⟨out, hcallC, _⟩
  swap
  · obtain ⟨hretC, _, _, _, _⟩ := copyRaw_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hcrOk hrel hdst hsrc hdFit hsFit hsrcWr hlenLt hcallC
    cases hretC
  obtain ⟨hretC, hGle, hRel', hwr', hretCN⟩ := copyRaw_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr2 with work := [], pending := some ⟨.define vC, #[]⟩ } :: rest)
    (s := s) (w := w) hcrOk hrel hdst hsrc hdFit hsFit hsrcWr hlenLt hcallC
  cases hretC
  have hbo4 := hbody_nil_eq hbm4; subst hbo4
  have hoU : o = .ret [] st' := by
    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm] at ht
    · rw [htmU] at ht; simp [stepTerm] at ht; subst ht; rfl
    · rw [htmU] at ht; simp [stepTerm] at ht
  refine ⟨hoU, hGle, hRel', hwr', ?_⟩
  -- Step N across ptr, len, copy_raw
  have hat0 : AtStmt fr0 blk ⟨sid0, .define vP (.call sp0 ptrN #[oP] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0]; exact hblk_stmt 0 _ (by rw [hssN]; rfl), rfl⟩
  have hargsP : (#[oP] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoP, hfr0_1]
  have hretPN := Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := { fr0 with work := [], pending := some ⟨.define vP, #[]⟩ } :: rest) (w := w) hptrN hcSl rfl
  have hS0 := steps_call_body_define hat0 hargsP hptrBodySome (by simp [fr0, frame0, hvPLt]) rfl hretPN
  have hat1 : AtStmt fr1 blk ⟨sid1, .define vL (.call sp1 lenN #[oL] #[])⟩ :=
    ⟨hfl, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0]; exact hblk_stmt 1 _ (by rw [hssN]; rfl), rfl⟩
  have hfr1_1 : fr1.env[1]? = some (some (.ref (.cell cSl []))) := by
    simp only [fr1, Frame.succ_env, setVal_env_ne hvP1.symm, hfr0_1]
  have hargsL : (#[oL] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
      (pure #[.ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoL, hfr1_1]
  have hretLN := Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := { fr1 with work := [], pending := some ⟨.define vL, #[]⟩ } :: rest) (w := w) hlenN hcSl rfl
  have hS1 := steps_call_body_define hat1 hargsL hlenBodySome (by simp [fr1, fr0, frame0, hvLLt]) rfl hretLN
  have hat2 : AtStmt fr2 blk ⟨sid2, .define vC (.call sp2 crN #[oC0, oC1, oC2] #[])⟩ :=
    ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hblk0], by simp [fr2, fr1, fr0, frame0]; exact hblk_stmt 2 _ (by rw [hssN]; rfl), rfl⟩
  have hfr2_0 : fr2.env[0]? = some (some (.ptr (dst.addr + dstOff))) := by
    simp only [fr2, fr1, Frame.succ_env, setVal_env_ne hvL0.symm, setVal_env_ne hvP0.symm, hfr0_0]
  have hfr2_P : fr2.env[vP]? = some (some (.ptr (src.addr + srcOff))) := by
    simp only [fr2, Frame.succ_env, setVal_env_ne hvLP.symm]
    simpa [fr1] using setVal_env_self (fr := fr0) (v := vP) (x := .ptr (src.addr + srcOff)) (by simp [fr0, frame0, hvPLt])
  have hfr2_L : fr2.env[vL]? = some (some (.int len)) := by
    simpa [fr2] using setVal_env_self (fr := fr1) (v := vL) (x := .int len) (by simp [fr1, fr0, frame0, hvLLt])
  have hargsC : (#[oC0, oC1, oC2] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
      (pure #[.ptr (dst.addr + dstOff), .ptr (src.addr + srcOff), .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoC0, hoC1, hoC2, hfr2_0, hfr2_P, hfr2_L]
  have hS2 := steps_call_body_define hat2 hargsC hcrBodySome (by simp [fr2, fr1, fr0, frame0, hvCLt]) rfl hretCN
  let fr3 := (fr2.setVal vC .unit).succ
  have hAtRet : AtReturn fr3 .unit :=
    ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr3) hfl]; rfl,
     blk, none, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
     by rw [show fr3.stmt = 3 by simp [fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hssN]; rfl,
     htmN, rfl⟩
  exact ⟨fr0, s, w, fr3, hent0, hS0.trans (hS1.trans hS2), hAtRet⟩

theorem abiFrameCopyFrom_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {dst src : HeapEntry} {baseOff flen off srcOff len objBlk cFrm cSl : Nat} {rest : List Frame}
    (hok : abiFrameCopyFromOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hfitFrame : off + len ≤ flen) (hflen : flen < 2 ^ 256)
    (hdFit : baseOff + off + len ≤ dst.len) (hsFit : srcOff + len ≤ src.len)
    (hsrcWr : ∀ j < len, Written G src.block (srcOff + j))
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr src.block srcOff))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcFrm : s.cells[cFrm]? = some (some (.agg #[.ptr (dst.addr + baseOff), .int flen])))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len])))
    (hrun : ExecFunc S I gU [.agg [.ptr dst.block baseOff, .int 256 flen], .int 256 off, .ptr objBlk 0] st o) :
    let bs := w.memory.readWithPadding (src.addr + srcOff) len
    let rd : Fe.Sonatina.H.Range := if len = 0 then .empty else .at dst.block (baseOff + off)
    let w' : World := { w with memory := bs.write 0 w.memory (dst.addr + baseOff + off) len }
    let st' : Fe.Sonatina.H.State := st.write rd (bs.data.toList.map MByte.byte)
    let G' : W := { G with written := (dst.block, baseOff + off, baseOff + off + len) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < len, Written G' dst.block (baseOff + off + j)) ∧
    ReturnsTo P (specHost regionLen creations) I gN
      #[.ref (.cell cFrm []), .int off, .ref (.cell cSl [])] #[] rest s w .unit s w' := by
  intro bs rd w' st' G'
  have hlenLt : len < 2 ^ 256 := by omega
  have hmemDst := hrel.heap.inMem dst hdst
  have hmsz := hrel.heap.memLt
  have h256 : UInt256.size = 2 ^ 256 := rfl
  have hboffLt : baseOff + off < 2 ^ 256 := by omega
  have haddrLt : dst.addr + baseOff + off < 2 ^ 256 := by omega
  unfold abiFrameCopyFromOk at hok
  split at hok; swap; · cases hok
  rename_i vFrm frmTy vOff vSl slSn b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vLen lenU aSl0 vSub subTy sliceU aFrm aOff aLen vDst aSub copyU aDst aSl1 blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hvFO⟩, hvFSl⟩, hvOSl⟩, hvLF⟩, hvLO⟩, hvLSl⟩, hvSubSl⟩, hvDstSl⟩,
    haSl0⟩, haFrm⟩, haOff⟩, haLen⟩, haSub⟩, haDst⟩, haSl1⟩, _⟩, hstN⟩ := hrest
  rw [haSl0, haFrm, haOff, haLen, haSub, haDst, haSl1] at hbdU
  split at hstN; swap; · cases hstN
  rename_i sid0 vL sp0 lenN aL eL sid1 vL256 sc dstTy sid2 vSubN sp2 sliceN aS eS sid3 vSubF fSub sid4 vDstN pv pth sid5 vC sp5 copyN aC eC hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvLLt, hvL256Lt⟩, hvSubNLt⟩, hvSubFLt⟩, hvDstNLt⟩, hvCLt⟩,
    hvL0⟩, hvL1⟩, hvL2⟩, hvL256_0⟩, hvL256_1⟩, hvL256_2⟩, hvSubN2⟩, hvSubF2⟩, hvDstN2⟩, hvLInt⟩, hdstTy⟩,
    hcaL⟩, hsc⟩, hcaS⟩, hfSub⟩, hpv⟩, hpth⟩, hcaC⟩, hlenOk⟩, hsliceOk⟩, hcopyOk⟩ := hstN
  obtain ⟨oL, rfl, rfl, hoL⟩ := callArgsIs_1 hcaL
  obtain ⟨oS0, oS1, oS2, rfl, rfl, hoS0, hoS1, hoS2⟩ := callArgsIs_3 hcaS
  obtain ⟨oC0, oC1, rfl, rfl, hoC0, hoC1⟩ := callArgsIs_2 hcaC
  unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk at hlenOk
  simp only [Bool.and_eq_true] at hlenOk
  obtain ⟨hlenU, hlenN⟩ := hlenOk
  have hlenBodySome : (nBodyOf P lenN).isSome = true := by
    unfold Fe.Link2.sliceFieldLoadNOk at hlenN; cases h : nBodyOf P lenN <;> simp [h] at hlenN ⊢
  have hsliceBodySome : (nBodyOf P sliceN).isSome = true := by
    unfold abiFrameSliceOk bodyOf at hsliceOk
    cases h : nBodyOf P sliceN <;> cases hu' : uSingleBlock? S.module sliceU <;>
    cases hf' : S.module.func? sliceU <;> simp [h, hu', hf'] at hsliceOk ⊢
  have hcopyBodySome : (nBodyOf P copyN).isSome = true := by
    unfold copySliceOk bodyOf at hcopyOk
    cases h : nBodyOf P copyN <;> cases hu' : uSingleBlock? S.module copyU <;> simp [h, hu'] at hcopyOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt3 : 3 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := (((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cFrm []))).setVal 1 (.int off)).setVal 2 (.ref (.cell cSl []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cFrm []), .int off, .ref (.cell cSl [])] #[] s w fr0 s w :=
    enterSimpleBody3 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) hbN hsb (fun i hi h => by
        cases i with
        | zero => exact ⟨_, rfl⟩
        | succ j =>
          cases j with
          | zero => simp at h
          | succ k => cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cFrm []))) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int off)) := by
    simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
  have hfr0_2 : fr0.env[2]? = some (some (.ref (.cell cSl []))) := by
    simp [fr0, Frame.setVal, frame0, show 2 < body.values.size by omega]
  have hblk_stmt : ∀ (k : Nat) st, blk.statements.toList[k]? = some st → blk.statements[k]? = some st := by
    intro k st hk; rw [← Array.getElem?_toList]; exact hk
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_three_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm1
      (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallL, hbv1, hbm2⟩ | ⟨out, hcallL, _⟩
  swap
  · have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
    cases hretL
  have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
  cases hretL
  have henv1 := bindVals_one_eq hbv1
  have hEvF1 : evalOp env1 (.var vFrm) = some (.agg [.ptr dst.block baseOff, .int 256 flen]) := by
    rw [henv1]; simp only [evalOp, env_get_ne hvLF, env_get_ne hvFSl.symm, env_get_ne hvFO.symm, Std.TreeMap.getElem?_insert_self]
  have hEvO1 : evalOp env1 (.var vOff) = some (.int 256 off) := by
    rw [henv1]; simp only [evalOp, env_get_ne hvLO, env_get_ne hvOSl.symm, Std.TreeMap.getElem?_insert_self]
  have hEvL1 : evalOp env1 (.var vLen) = some (.int 256 len) := by
    rw [henv1]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
  -- N frames up to slice
  let fr1 := (fr0.setVal vL (.int len)).succ
  let fr2 := (fr1.setVal vL256 (.int len)).succ
  rcases hbody_call_step (vs := [.agg [.ptr dst.block baseOff, .int 256 flen], .int 256 off, .int 256 len]) hbm2
      (by simp [List.mapM_cons, List.mapM_nil, hEvF1, hEvO1, hEvL1]) with
    ⟨vals2, st2, env2, hcallS, hbv2, hbm3⟩ | ⟨out, hcallS, _⟩
  swap
  · obtain ⟨hretS, _⟩ := abiFrameSlice_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hsliceOk hfitFrame hflen hboffLt haddrLt hcFrm hcallS
    cases hretS
  obtain ⟨hretS, hretSN⟩ := abiFrameSlice_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr2 with work := [], pending := some ⟨.define vSubN, #[]⟩ } :: rest)
    (s := s) (w := w) hsliceOk hfitFrame hflen hboffLt haddrLt hcFrm hcallS
  cases hretS
  have henv2 := bindVals_one_eq hbv2
  have hStep3 : stepInst S.ctx I env2 st (.extractConst (.var vSub) 0) = .ok [.ptr dst.block (baseOff + off)] st := by
    have hEvSub : evalOp env2 (.var vSub) = some (.agg [.ptr dst.block (baseOff + off), .int 256 len]) := by
      rw [henv2]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
    simp [stepInst, hEvSub]
  obtain ⟨env3, hbv3, hbm4⟩ := hbody_inst_step hbm3 hStep3 ⟨by simp, by simp, by simp, by simp⟩
  have henv3 := bindVals_one_eq hbv3
  have hEvD3 : evalOp env3 (.var vDst) = some (.ptr dst.block (baseOff + off)) := by
    rw [henv3]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
  have hEvSl3 : evalOp env3 (.var vSl) = some (.ptr objBlk 0) := by
    rw [henv3, henv2, henv1]
    simp only [evalOp, env_get_ne hvDstSl, env_get_ne hvSubSl, env_get_ne hvLSl, Std.TreeMap.getElem?_insert_self]
  let subVal : Value := .agg #[.ptr (dst.addr + baseOff + off), .int len]
  let fr3 := (fr2.setVal vSubN subVal).succ
  let fr4 := (fr3.setVal vSubF subVal).succ
  let fr5 := (fr4.setVal vDstN (.ptr (dst.addr + baseOff + off))).succ
  rcases hbody_call_step (vs := [.ptr dst.block (baseOff + off), .ptr objBlk 0]) hbm4
      (by simp [List.mapM_cons, List.mapM_nil, hEvD3, hEvSl3]) with
    ⟨vals4, st4, env4, hcallC, hbv4, hbm5⟩ | ⟨out, hcallC, _⟩
  swap
  · obtain ⟨hretC, _, _, _, _⟩ := copySlice_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hcopyOk hrel hdst hsrc hdFit hsFit hsrcWr hlenLt hobj hwr0 hwr1 hld0 hld1 hcSl hcallC
    cases hretC
  obtain ⟨hretC, hGle, hRel', hwr', hretCN⟩ := copySlice_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr5 with work := [], pending := some ⟨.define vC, #[]⟩ } :: rest)
    (s := s) (w := w) hcopyOk hrel hdst hsrc hdFit hsFit hsrcWr hlenLt hobj hwr0 hwr1 hld0 hld1 hcSl hcallC
  cases hretC
  have hbo5 := hbody_nil_eq hbm5; subst hbo5
  have hoU : o = .ret [] st' := by
    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, rfl⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm] at ht
    · rw [htmU] at ht; simp [stepTerm] at ht; subst ht; rfl
    · rw [htmU] at ht; simp [stepTerm] at ht
  have haddAssoc : dst.addr + (baseOff + off) = dst.addr + baseOff + off := (Nat.add_assoc _ _ _).symm
  rw [haddAssoc] at hretCN hRel'
  refine ⟨hoU, hGle, hRel', hwr', ?_⟩
  -- Step N across the 6 statements (with clear_value checkpoint at fr3)
  have hat0 : AtStmt fr0 blk ⟨sid0, .define vL (.call sp0 lenN #[oL] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0]; exact hblk_stmt 0 _ (by rw [hssN]; rfl), rfl⟩
  have hargsL : (#[oL] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoL, hfr0_2]
  have hretLN := Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := { fr0 with work := [], pending := some ⟨.define vL, #[]⟩ } :: rest) (w := w) hlenN hcSl rfl
  have hS0 := steps_call_body_define hat0 hargsL hlenBodySome (by simp [fr0, frame0, hvLLt]) rfl hretLN
  have hat1 : AtStmt fr1 blk ⟨sid1, .define vL256 (.scalarCast sc dstTy)⟩ :=
    ⟨hfl, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0]; exact hblk_stmt 1 _ (by rw [hssN]; rfl), rfl⟩
  have hfr1_L : fr1.env[sc.value]? = some (some (.int len)) := by
    rw [hsc]; simpa [fr1] using setVal_env_self (fr := fr0) (v := vL) (x := .int len) (by simp [fr0, frame0, hvLLt])
  have hS1 := step_define_scalarCast_u256 (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat1 (by simp [fr1, fr0, frame0, hsc, hvLInt]) hdstTy hfr1_L hlenLt
    (by simp [fr1, fr0, frame0, hvL256Lt])
  have hat2 : AtStmt fr2 blk ⟨sid2, .define vSubN (.call sp2 sliceN #[oS0, oS1, oS2] #[])⟩ :=
    ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hblk0], by simp [fr2, fr1, fr0, frame0]; exact hblk_stmt 2 _ (by rw [hssN]; rfl), rfl⟩
  have hfr2_0 : fr2.env[0]? = some (some (.ref (.cell cFrm []))) := by
    simp only [fr2, fr1, Frame.succ_env, setVal_env_ne hvL256_0.symm, setVal_env_ne hvL0.symm, hfr0_0]
  have hfr2_1 : fr2.env[1]? = some (some (.int off)) := by
    simp only [fr2, fr1, Frame.succ_env, setVal_env_ne hvL256_1.symm, setVal_env_ne hvL1.symm, hfr0_1]
  have hfr2_L : fr2.env[vL256]? = some (some (.int len)) := by
    simpa [fr2] using setVal_env_self (fr := fr1) (v := vL256) (x := .int len) (by simp [fr1, fr0, frame0, hvL256Lt])
  have hargsS : (#[oS0, oS1, oS2] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
      (pure #[.ref (.cell cFrm []), .int off, .int len] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoS0, hoS1, hoS2, hfr2_0, hfr2_1, hfr2_L]
  have hS2 := steps_call_body_define hat2 hargsS hsliceBodySome (by simp [fr2, fr1, fr0, frame0, hvSubNLt]) rfl hretSN
  have hS0_3 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3 :: rest⟩ s w :=
    hS0.trans (.step hS1 hS2)
  have hfr3_2 : fr3.env[2]? = some (some (.ref (.cell cSl []))) := by
    simp only [fr3, fr2, fr1, Frame.succ_env, setVal_env_ne hvSubN2.symm, setVal_env_ne hvL256_2.symm,
      setVal_env_ne hvL2.symm, hfr0_2]
  have hfr3_Sub : fr3.env[vSubN]? = some (some subVal) := by
    simpa [fr3] using setVal_env_self (fr := fr2) (v := vSubN) (x := subVal) (by simp [fr2, fr1, fr0, frame0, hvSubNLt])
  have hfr3_b : fr3.body = body := rfl
  have hfr3_bl : fr3.block = 0 := hentb
  have hfr3_st : fr3.stmt = 3 := rfl
  have hfr3_sz : fr3.env.size = body.values.size := by simp [fr3, fr2, fr1, fr0, frame0]
  have hat3 : AtStmt fr3 blk ⟨sid3, .define vSubF (.forward fSub)⟩ :=
    ⟨by rw [hfr3_b]; exact hfl, by rw [hfr3_b, hfr3_bl]; exact hblk0,
     by rw [hfr3_st]; exact hblk_stmt 3 _ (by rw [hssN]; rfl), rfl⟩
  have hS3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat3 (by rw [hfSub]; exact hfr3_Sub) (by rw [hfr3_sz]; exact hvSubFLt)
  have hat4 : AtStmt fr4 blk ⟨sid4, .define vDstN (.projectValue pv pth)⟩ :=
    ⟨by simp [fr4, hfr3_b, hfl], by simp [fr4, hfr3_b, hfr3_bl, hblk0],
     by simp [fr4, hfr3_st]; exact hblk_stmt 4 _ (by rw [hssN]; rfl), rfl⟩
  have hfr4_pv : fr4.env[pv.value]? = some (some subVal) := by
    rw [hpv]; simpa [fr4] using setVal_env_self (fr := fr3) (v := vSubF) (x := subVal) (by rw [hfr3_sz]; exact hvSubFLt)
  have hS4 := step_define_projectValue0 (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s) (w := w) hat4 hpth hfr4_pv (by simp [fr4, hfr3_sz, hvDstNLt])
  have hat5 : AtStmt fr5 blk ⟨sid5, .define vC (.call sp5 copyN #[oC0, oC1] #[])⟩ :=
    ⟨by simp [fr5, fr4, hfr3_b, hfl], by simp [fr5, fr4, hfr3_b, hfr3_bl, hblk0],
     by simp [fr5, fr4, hfr3_st]; exact hblk_stmt 5 _ (by rw [hssN]; rfl), rfl⟩
  have hfr5_D : fr5.env[vDstN]? = some (some (.ptr (dst.addr + baseOff + off))) := by
    simpa [fr5] using setVal_env_self (fr := fr4) (v := vDstN) (x := .ptr (dst.addr + baseOff + off)) (by simp [fr4, hfr3_sz, hvDstNLt])
  have hfr5_2 : fr5.env[2]? = some (some (.ref (.cell cSl []))) := by
    simp only [fr5, fr4, Frame.succ_env, setVal_env_ne hvDstN2.symm, setVal_env_ne hvSubF2.symm, hfr3_2]
  have hargsC : (#[oC0, oC1] : Array Fe.IR.Operand).mapM (fun o => fr5.value o.value) =
      (pure #[.ptr (dst.addr + baseOff + off), .ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hoC0, hoC1, hfr5_D, hfr5_2]
  have hS5 := steps_call_body_define hat5 hargsC hcopyBodySome (by simp [fr5, fr4, hfr3_sz, hvCLt]) rfl hretCN
  let fr6 := (fr5.setVal vC .unit).succ
  have hAtRet : AtReturn fr6 .unit :=
    ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr6) hfl]; rfl,
     blk, none, by simp [fr6, fr5, fr4, hfr3_b, hfr3_bl, hblk0],
     by rw [show fr6.stmt = 6 by simp [fr6, fr5, fr4, hfr3_st], ← Array.getElem?_toList, hssN]; rfl,
     htmN, rfl⟩
  exact ⟨fr0, s, w, fr6, hent0, hS0_3.trans (.step hS3 (.step hS4 hS5)), hAtRet⟩

/-- Projection yield lemma for `core::abi::DynString::encoded_span`: twin of `memBufferSpanRef_sound`. -/
theorem dynStringEncodedSpanN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {c0 addr len enc : Nat}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynStringEncodedSpanNOk P gN = true)
    (hencLt : enc < 2 ^ 256)
    (hc0 : s.cells[c0]? = some (some (.agg #[.ptr addr, .int len, .int enc])))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int enc])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (s' : InterpState) (w' : World) (callerEnd : Frame) (rest' : List Frame),
        callerEnd.pending = some ⟨.slide, #[]⟩ →
        (∃ blkEnd stEnd, callerEnd.body.blocks[callerEnd.block]? = some blkEnd ∧ blkEnd.statements[callerEnd.stmt]? = some stEnd) →
        NoFlags callerEnd.body →
        Steps P (specHost regionLen creations) I
          ⟨suspended :: callerEnd :: rest'⟩ s' w' ⟨{ callerEnd with pending := none, work := [] }.succ :: rest'⟩ s' w') := by
  unfold dynStringEncodedSpanNOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hbodyM⟩ := hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hbodyM
  | some body =>
    rw [hbN] at hbodyM; dsimp only at hbodyM
    simp only [Bool.and_eq_true, beq_iff_eq] at hbodyM
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hbodyM
    cases h0 : body.blocks[0]? with
    | none => simp [h0] at hblks
    | some nb0 =>
      cases h1 : body.blocks[1]? with
      | none => simp [h0, h1] at hblks
      | some nb1 =>
        rw [h0, h1] at hblks; dsimp only at hblks
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
        obtain ⟨⟨hnb0P, hnb1P⟩, hmt⟩ := hblks
        split at hmt; swap; · cases hmt
        rename_i sid0 vPtr pl0 md0 sid1 vEnc pl2 md2 sid2 vUsz sp2 wtuN aW eW sid3 vSl sp3 frpN aF eF yv resB sidE acc hss0 htm0 hss1 htm1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hmt
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPtrLt, hvEncLt⟩, hvUszLt⟩, hvSlLt⟩,
          hvPtr0⟩, hvEncPtr⟩, hvUszPtr⟩, hvSlPtr⟩, hcf0⟩, hcf2⟩, hpl0B⟩, hpl0P⟩,
          hpl2B⟩, hpl2P⟩, hwtuOk⟩, hcaW⟩, hfrpOk⟩, hcaF⟩, hyv⟩, hresBlk⟩, hresArgs⟩, hacc⟩ := hmt
        obtain ⟨oW, rfl, rfl, hoW⟩ := callArgsIs_1 hcaW
        obtain ⟨oF0, oF1, rfl, rfl, hoF0, hoF1⟩ := callArgsIs_2 hcaF
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
        have hvlt1 : 1 ≤ body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
        obtain ⟨vi0, ti0, si0, ck0, sty0, fs0, fi0, hvi0, hti0, htk0, hsi0, hsk0, hfi0⟩ := hasCapFieldDS_spec hcf0
        obtain ⟨vi0', ti0', si0', ck0', sty0', fs0', fi2, hvi0', hti0', htk0', hsi0', hsk0', hfi2⟩ := hasCapFieldDS_spec hcf2
        have hwtuBodySome : (nBodyOf P wtuN).isSome = true := by
          unfold wordToUsizeNOk bodyOf at hwtuOk
          cases h : nBodyOf P wtuN <;> simp [h] at hwtuOk ⊢
        have hfrpBodySome : (nBodyOf P frpN).isSome = true := by
          unfold memSliceFromRawPartsRefOk Fe.Link2.fromRawPartsNOk at hfrpOk
          cases h : nBodyOf P frpN <;> simp [h] at hfrpOk ⊢
        let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c0 []))
        have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 [])] #[] s w fr0 s w :=
          enterSimpleBody1 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ref (.cell c0 [])) hbN hsb (fun i hi _ => by cases Nat.lt_one_iff.mp hi; exact ⟨_, rfl⟩)
        have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell c0 []))) := by
          simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
        have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
          intro k st hk; rw [← Array.getElem?_toList]; exact hk
        have hpl0B' : pl0.base = .capabilityTarget 0 := by
          cases hb' : pl0.base with
          | capabilityTarget k =>
            rw [hb'] at hpl0B; simp only [BEq.beq] at hpl0B
            change (k == 0) = true at hpl0B; rw [beq_iff_eq] at hpl0B; subst hpl0B; rfl
          | _ => rw [hb'] at hpl0B; cases hpl0B
        have hpl2B' : pl2.base = .capabilityTarget 0 := by
          cases hb' : pl2.base with
          | capabilityTarget k =>
            rw [hb'] at hpl2B; simp only [BEq.beq] at hpl2B
            change (k == 0) = true at hpl2B; rw [beq_iff_eq] at hpl2B; subst hpl2B; rfl
          | _ => rw [hb'] at hpl2B; cases hpl2B
        -- Stmt 0: load field 0 (.ptr addr)
        have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vPtr (.load pl0 md0)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0]; exact hnb0_stmt 0 _ (by rw [hss0]; rfl), rfl⟩
        have hS0 := steps_load_capField_ds (P := P) (host := specHost regionLen creations) (I := I)
          (rest := caller :: rest) (s := s) (w := w)
          hat0 hpl0B' (projFieldIs_eq hpl0P) hfr0_0 hvi0 hti0 htk0 hsi0 hsk0 hfi0 hc0 rfl
          (by simp [fr0, frame0, hvPtrLt])
        let fr1 := (fr0.setVal vPtr (.ptr addr)).succ
        -- Stmt 1: load field 2 (.int enc)
        have hat1 : AtStmt fr1 nb0 ⟨sid1, .define vEnc (.load pl2 md2)⟩ :=
          ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0]; exact hnb0_stmt 1 _ (by rw [hss0]; rfl), rfl⟩
        have hfr1_0 : fr1.env[0]? = some (some (.ref (.cell c0 []))) := by
          simp only [fr1, Frame.succ_env, setVal_env_ne hvPtr0.symm, hfr0_0]
        have hS1 := steps_load_capField_ds (P := P) (host := specHost regionLen creations) (I := I)
          (rest := caller :: rest) (s := s) (w := w)
          hat1 hpl2B' (projFieldIs_eq hpl2P) hfr1_0 hvi0' hti0' htk0' hsi0' hsk0' hfi2 hc0 rfl
          (by simp [fr1, fr0, frame0, hvEncLt])
        let fr2 := (fr1.setVal vEnc (.int enc)).succ
        -- Stmt 2: call word_to_usize [vEnc]
        have hat2 : AtStmt fr2 nb0 ⟨sid2, .define vUsz (.call sp2 wtuN #[oW] #[])⟩ :=
          ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], by simp [fr2, fr1, fr0, frame0]; exact hnb0_stmt 2 _ (by rw [hss0]; rfl), rfl⟩
        have hfr2_Enc : fr2.env[oW.value]? = some (some (.int enc)) := by
          rw [hoW]; simpa [fr2] using setVal_env_self (fr := fr1) (v := vEnc) (x := .int enc) (by simp [fr1, fr0, frame0, hvEncLt])
        have hargsW : (#[oW] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
            (pure #[.int enc] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, hfr2_Enc]
        have hretW := wordToUsizeN_sound (P := P) (regionLen := regionLen) (creations := creations) (I := I)
          (rest := { fr2 with work := [], pending := some ⟨.define vUsz, #[]⟩ } :: caller :: rest)
          (s := s) (w := w) hwtuOk hencLt
        have hS2 := steps_call_body_define hat2 hargsW hwtuBodySome (by simp [fr2, fr1, fr0, frame0, hvUszLt]) rfl hretW
        let fr3 := (fr2.setVal vUsz (.int enc)).succ
        -- Stmt 3: call MemSlice::from_raw_parts#ref [vPtr, vUsz] (projection yield!)
        have hat3 : AtStmt fr3 nb0 ⟨sid3, .define vSl (.call sp3 frpN #[oF0, oF1] #[])⟩ :=
          ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], by simp [fr3, fr2, fr1, fr0, frame0]; exact hnb0_stmt 3 _ (by rw [hss0]; rfl), rfl⟩
        have hfr3_Ptr : fr3.env[oF0.value]? = some (some (.ptr addr)) := by
          rw [hoF0]
          simp only [fr3, fr2, Frame.succ_env, setVal_env_ne hvUszPtr.symm, setVal_env_ne hvEncPtr.symm]
          simpa [fr1] using setVal_env_self (fr := fr0) (v := vPtr) (x := .ptr addr) (by simp [fr0, frame0, hvPtrLt])
        have hfr3_Usz : fr3.env[oF1.value]? = some (some (.int enc)) := by
          rw [hoF1]; simpa [fr3] using setVal_env_self (fr := fr2) (v := vUsz) (x := .int enc) (by simp [fr2, fr1, fr0, frame0, hvUszLt])
        have hargsF : (#[oF0, oF1] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
            (pure #[.ptr addr, .int enc] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, hfr3_Ptr, hfr3_Usz]
        obtain ⟨rt, suspFrp, ⟨frFrp0, hentFrp, hstepsFrp⟩, hslideFrp⟩ :=
          Fe.Link2.fromRawPartsN_sound (P := P) (regionLen := regionLen) (creations := creations) (I := I)
            (caller := { fr3 with work := [], pending := some ⟨.define vSl, #[]⟩ }) (resV := vSl)
            (addr := addr) (len := enc) (s := s) (w := w) (rest := caller :: rest)
            hfrpOk rfl (by simp [fr3, fr2, fr1, fr0, frame0]) (by simp [fr3, fr2, fr1, fr0, frame0, hvSlLt]) hfl
            ⟨nb0, ⟨sid3, .define vSl (.call sp3 frpN #[oF0, oF1] #[])⟩,
             by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0],
             by simp [fr3, fr2, fr1, fr0, frame0]; exact hnb0_stmt 3 _ (by rw [hss0]; rfl)⟩
        have hS3 := steps_call_proj_yield hat3 hargsF hfrpBodySome hentFrp hstepsFrp
        let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int enc])), tys := s.tys.push rt.ty }
        let fr4 : Frame := ({ fr3 with pending := none, sessions := #[(vSl, suspFrp, #[])] }.setVal vSl (.ref (.cell s.cells.size []))).succ
        -- Yield from nb0 to caller, leaving suspended frame at nb1
        let suspOuter : Frame := fr4.goto 1
        refine ⟨rt, suspOuter, ?_, ?_⟩
        · have hstNone : nb0.statements[fr4.stmt]? = none := by
            rw [show fr4.stmt = 4 by simp [fr4, fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hss0]; rfl
          have hfr4_yv : fr4.env[yv.value]? = some (some (.ref (.cell s.cells.size []))) := by
            rw [hyv]; simpa [fr4] using setVal_env_self (fr := { fr3 with pending := none, sessions := #[(vSl, suspFrp, #[])] })
              (v := vSl) (x := .ref (.cell s.cells.size [])) (by simp [fr3, fr2, fr1, fr0, frame0, hvSlLt])
          have hfr4_b0 : fr4.body.blocks[fr4.block]? = some nb0 := by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, h0]
          have hfr4_b1 : fr4.body.blocks[1]? = some nb1 := by simp [fr4, fr3, fr2, fr1, fr0, frame0, h1]
          have hfr4_w : fr4.work = [] := rfl
          have hfl4 : (fr4.applyFlags (.beforeTerminator fr4.block) : InterpM Fe.EVM.Env World Frame) = pure fr4 :=
            applyFlags_eq (fr := fr4) hfl _
          have hflSusp : ((fr4.goto 1).applyFlags (.blockStart 1) : InterpM Fe.EVM.Env World Frame) = pure (fr4.goto 1) :=
            applyFlags_eq (fr := fr4.goto 1) hfl _
          have hyield : StepTo P (specHost regionLen creations) I ⟨fr4 :: caller :: rest⟩ s1 w
              ⟨({ caller with pending := none, sessions := caller.sessions.push (resV, suspOuter, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ :: rest⟩ s1 w := by
            obtain ⟨blkC, stC, hblkC1, hstC1⟩ := hblkC
            have hresB_eq : resB = ⟨1, #[]⟩ := by
              rcases resB with ⟨rb, ra⟩; simp at hresBlk hresArgs; subst hresBlk hresArgs; rfl
            change StepTo P (specHost regionLen creations) I ⟨fr4 :: caller :: rest⟩ s1 w
              ⟨({ caller with pending := none, sessions := caller.sessions.push (resV, fr4.goto 1, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ :: rest⟩ s1 w
            generalize fr4 = f4 at hfr4_b0 hfr4_b1 hfr4_w hstNone hfl4 hfr4_yv hflSusp ⊢
            have hdefC : ({ caller with pending := none, sessions := caller.sessions.push (resV, f4.goto 1, #[]) }.define resV (.ref (.cell s.cells.size [])) : InterpM Fe.EVM.Env World Frame) =
                pure ({ caller with pending := none, sessions := caller.sessions.push (resV, f4.goto 1, #[]) }.setVal resV (.ref (.cell s.cells.size []))) :=
              define_eq (by simpa using hresV)
            have hnxtC : (({ caller with pending := none, sessions := caller.sessions.push (resV, f4.goto 1, #[]) }.setVal resV (.ref (.cell s.cells.size []))).next : InterpM Fe.EVM.Env World Frame) =
                pure ({ caller with pending := none, sessions := caller.sessions.push (resV, f4.goto 1, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ :=
              next_eq hflC hblkC1 hstC1
            dsimp only [Frame.goto] at hflSusp hdefC hnxtC ⊢
            unfold StepTo
            simp only [Sem.step, hfr4_b0, expectSome_some, pure_bind, hfr4_w, hstNone, hfl4,
              execTerminator, htm0, hresB_eq, jump,
              Frame.value, hfr4_yv, hfr4_b1, hnb1P, Array.size_empty, 
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              
              Array.mapM_empty, 
              show (#[] : Array ValueId).zip (#[] : Array Value) = #[] by simp, Array.foldlM_empty,
              hflSusp, hpend, hnoSess, hdefC, hnxtC]
            rfl
          exact ⟨fr0, hent0, hS0.trans (hS1.trans (hS2.trans (hS3.trans (.single hyield))))⟩
        · intro s' w' callerEnd rest' hpendCE hblkCE hflCE
          have hnb1Stmts : nb1.statements = #[⟨sidE, .«end» acc⟩] := by
            have := congrArg Array.mk hss1; simpa using this
          have hsb1 : suspOuter.body.blocks[suspOuter.block]? = some nb1 := by
            simp [suspOuter, Frame.goto, fr4, fr3, fr2, fr1, fr0, frame0, h1]
          have hss1_0 : nb1.statements[suspOuter.stmt]? = some ⟨sidE, .«end» acc⟩ := by
            simp [suspOuter, Frame.goto, hnb1Stmts]
          have hss1_1 : nb1.statements[suspOuter.stmt + 1]? = none := by
            simp [suspOuter, Frame.goto, hnb1Stmts]
          have hsessS : suspOuter.sessions = #[(acc, suspFrp, #[])] := by
            simp [suspOuter, Frame.goto, fr4, hacc]
          have hwS : suspOuter.work = [] := rfl
          have hbrS : suspOuter.borrows = #[] := rfl
          have hflS : NoFlags suspOuter.body := hfl
          generalize suspOuter = sOut at hflS hsb1 hss1_0 hss1_1 hwS hbrS hsessS ⊢
          have hresumeInner := hslideFrp
            { sOut with sessions := #[], pending := some ⟨.slide, #[]⟩ } s' w' (callerEnd :: rest')
            rfl hflS ⟨nb1, ⟨sidE, .«end» acc⟩, hsb1, hss1_0⟩
          exact steps_slide_end1
            (sFr := sOut) (suspInner := suspFrp) (cEnd := callerEnd) (blk1 := nb1)
            (sid5 := sidE) (acc := acc)
            hflS hsb1 hss1_0 hss1_1 htm1 hwS hbrS hsessS
            hpendCE hflCE hblkCE hresumeInner

theorem StRel.pushCell_fresh {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {val : Option Value} {ty : TypeId} (hrel : StRel G s w st) :
    StRel G { s with cells := s.cells.push val, tys := s.tys.push ty } w st :=
  { world := hrel.world
    objs := {
      inj := hrel.objs.inj
      cellFree := hrel.objs.cellFree
      tyMatch := hrel.objs.tyMatch
      frags := hrel.objs.frags
      block := hrel.objs.block
      cell := fun e he => by
        obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he
        have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
        refine ⟨x, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx, ?_⟩
        cases x with
        | none => exact hrest
        | some v =>
          obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
          exact ⟨n, hv, hn, hall, hld, ValRel.cells e.cls (hrel.objs.cellFree e he) hvr⟩ }
    heap := hrel.heap
    writtenLt := hrel.writtenLt
    objWritten := hrel.objWritten
    req := hrel.req
    sum := hrel.sum }

theorem dynStringEncode_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {dst src : HeapEntry} {baseOff flen srcOff len enc cStr cFrm : Nat} {rest : List Frame}
    (hok : dynStringEncodeOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hfitFrame : enc ≤ flen) (hflen : flen < 2 ^ 256)
    (hdFit : baseOff + enc ≤ dst.len) (hsFit : srcOff + enc ≤ src.len)
    (hsrcWr : ∀ j < enc, Written G src.block (srcOff + j))
    (hsrcOffLt : srcOff < 2 ^ 256)
    (hcStr : s.cells[cStr]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])))
    (hcFrm : s.cells[cFrm]? = some (some (.agg #[.ptr (dst.addr + baseOff), .int flen])))
    (hrun : ExecFunc S I gU
      [.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc],
       .agg [.ptr dst.block baseOff, .int 256 flen]] st o) :
    let bs := w.memory.readWithPadding (src.addr + srcOff) enc
    let w' : World := { w with memory := bs.write 0 w.memory (dst.addr + baseOff) enc }
    let G' : W := { G with written := (dst.block, baseOff, baseOff + enc) :: G.written }
    ∃ (st' : Fe.Sonatina.H.State) (s' : InterpState),
      s.cells.size ≤ s'.cells.size ∧
      (∀ id < s.cells.size, s'.cells[id]? = s.cells[id]?) ∧
      o = .ret [] st' ∧
      st'.heapReq = st.heapReq ∧
      (∀ k < st.blocks.size, k ≠ dst.block → st'.blocks[k]? = st.blocks[k]?) ∧
      G ≤ G' ∧
      StRel G' s' w' st' ∧
      (∀ j < enc, Written G' dst.block (baseOff + j)) ∧
      ReturnsTo P (specHost regionLen creations) I gN
        #[.ref (.cell cStr []), .ref (.cell cFrm [])] #[] rest s w .unit s' w' := by
  intro bs w' G'
  have hencLt : enc < 2 ^ 256 := by omega
  unfold dynStringEncodeOk at hok
  split at hok; swap; · cases hok
  rename_i fU body hfU hbN
  split at hok; swap; · cases hok
  rename_i vStr strTy vFrm frmTy b0 hfUp hb0H
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hsb⟩, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vObj slTy slTy' bid1 hb0Bd hb0Tm
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at hrest
  obtain ⟨⟨⟨⟨⟨⟨hb0Ph, hvSF⟩, hvOS⟩, hvOF⟩, hslPair⟩, rfl⟩, h1⟩ := hrest
  split at h1; swap; · cases h1
  rename_i b1 hb1
  split at h1; swap; · cases h1
  rename_i bid3 hb1Bd hb1Tm
  split at h1; swap; · cases h1
  rename_i b3 hb3
  split at h1; swap; · cases h1
  rename_i vPtr aStr0 vEnc aStr2 vUsz wtuU aEnc bid5 hb3Bd hb3Tm
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb1Ph, hb3Ph⟩, hvPtrStr⟩, hvPtrObj⟩, hvPtrFrm⟩, hvEncPtr⟩,
    hvEncObj⟩, hvEncFrm⟩, hvUszObj⟩, hvUszPtr⟩, hvUszFrm⟩, haStr0⟩, haStr2⟩, haEnc⟩, h5⟩ := h1
  rw [haStr0, haStr2, haEnc] at hb3Bd
  split at h5; swap; · cases h5
  rename_i b5 hb5
  split at h5; swap; · cases h5
  rename_i vSl slTy2 slTy3 aPtr aUsz slTy4 aObj aSl bid4 hb5Bd hb5Tm
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl2, hsl3⟩, hsl4⟩, hb5Ph⟩, hvSlObj⟩, hvSlFrm⟩, haPtr⟩, haUsz⟩, haObj⟩, haSl⟩, h4⟩ := h5
  rw [hsl2, hsl3, hsl4, haPtr, haUsz, haObj, haSl] at hb5Bd
  split at h4; swap; · cases h4
  rename_i b4 hb4
  split at h4; swap; · cases h4
  rename_i bid2 hb4Bd hb4Tm
  split at h4; swap; · cases h4
  rename_i b2 hb2
  split at h4; swap; · cases h4
  rename_i cfU aFrm aObj2 bid7 hb2Bd hb2Tm
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h4
  obtain ⟨⟨⟨⟨⟨hb4Ph, hb2Ph⟩, haFrm⟩, haObj2⟩, hreach7⟩, hnb0M⟩ := h4
  rw [haFrm, haObj2] at hb2Bd
  split at hnb0M; swap; · cases hnb0M
  rename_i nb0 hnb0
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnb0M
  obtain ⟨_, hstN⟩ := hnb0M
  split at hstN; swap; · cases hstN
  rename_i sid0 vZ cZ sid1 vSp sp1 spN aSp eSp sid2 vMv plV sid3 vCf sp3 cfN aCf eCf sid4 acc hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvZLt, hvSpLt⟩, hvMvLt⟩, hvCfLt⟩,
    hvZ0⟩, hvZ1⟩, hvSp1⟩, hvSpZ⟩, hvMv1⟩, hvMvZ⟩, hvMvSp⟩, hcZ⟩, hcaSp⟩, hcapSp⟩, hplVB⟩, hplVP⟩,
    hcaCf⟩, hacc⟩, hspOk⟩, hcfOk⟩, hwtuOk⟩ := hstN
  obtain ⟨slSn, rfl, hslLookup⟩ := isPairI256Struct_spec hslPair
  obtain ⟨hslHType, hslSize, hslFits⟩ := pairI256_info hslLookup
  obtain ⟨oSp, rfl, rfl, hoSp⟩ := callArgsIs_1 hcaSp
  obtain ⟨oCf0, oCf1, oCf2, rfl, rfl, hoCf0, hoCf1, hoCf2⟩ := callArgsIs_3 hcaCf
  have hcfBodySome : (nBodyOf P cfN).isSome = true := by
    unfold abiFrameCopyFromOk bodyOf at hcfOk
    cases h : nBodyOf P cfN <;> cases hu' : uSingleBlock? S.module cfU <;> simp [h, hu'] at hcfOk ⊢
  have hspBodySome : (nBodyOf P spN).isSome = true := by
    unfold dynStringEncodedSpanNOk bodyOf at hspOk
    cases h : nBodyOf P spN <;> simp [h] at hspOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt2 : 2 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  -- U side
  have hb0Find : fU.block? b0.id = some b0 := by
    cases hblks : fU.blocks with
    | nil => simp [hblks] at hb0H
    | cons bh bt =>
      rw [hblks] at hb0H; simp at hb0H; subst hb0H
      simp [Fe.Sonatina.H.HFunc.block?, hblks]
  cases hrun with
  | mk hf' hb0' hbind hblks =>
    rw [hfU] at hf'; cases hf'
    rw [hb0H] at hb0'; cases hb0'
    rw [hfUp] at hbind
    have henv0 := bindVals_two_eq hbind; subst henv0
    obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body hb0Find hb0Ph hblks
    rw [hb0Bd] at hbm0
    obtain ⟨addrSl, freshSl, env1, hfreshSl, hbv1, hbm0'⟩ := hbody_objAlloc_step hbm0 hslSize
    have henv1 := bindVals_one_eq hbv1
    have hbo0 := hbody_nil_eq hbm0'; subst hbo0
    set objBlk := st.blocks.size
    set st1 := st.allocObj 64 addrSl freshSl
    have hrel1 : StRel G s w st1 :=
      StRel.keepBlocks hrel rfl rfl (by simp [st1, Fe.Sonatina.H.State.allocObj])
        (fun b hb => by simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hb])
    have hr1 : ExecBlocks S I fU env1 (some b0.id) bid1 st1 o := by
      rcases hres0 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb0Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb0Tm] at ht; simp [stepTerm] at ht
      · rw [hb0Tm] at ht; simp [stepTerm] at ht
    have hbid1 := hblock_id_eq hb1
    obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body (hbid1 ▸ hb1) hb1Ph (hbid1 ▸ hr1)
    rw [hb1Bd] at hbm1; have hbo1 := hbody_nil_eq hbm1; subst hbo1
    have hr3 : ExecBlocks S I fU env1 (some b1.id) bid3 st1 o := by
      rcases hres1 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb1Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb1Tm] at ht; simp [stepTerm] at ht
      · rw [hb1Tm] at ht; simp [stepTerm] at ht
    have hbid3 := hblock_id_eq hb3
    obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body (hbid3 ▸ hb3) hb3Ph (hbid3 ▸ hr3)
    rw [hb3Bd] at hbm3
    have hEvStr1 : evalOp env1 (.var vStr) = some (.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]) := by
      rw [henv1]; simp only [evalOp, env_get_ne hvOS, env_get_ne hvSF.symm, Std.TreeMap.getElem?_insert_self]
    have hStep3a : stepInst S.ctx I env1 st1 (.extractConst (.var vStr) 0) = .ok [.ptr src.block srcOff] st1 := by
      simp [stepInst, hEvStr1]
    obtain ⟨env2, hbv2, hbm3b⟩ := hbody_inst_step hbm3 hStep3a ⟨by simp, by simp, by simp, by simp⟩
    have henv2 := bindVals_one_eq hbv2
    have hEvStr2 : evalOp env2 (.var vStr) = some (.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]) := by
      rw [henv2]; simp only [evalOp, env_get_ne hvPtrStr]; exact hEvStr1
    have hStep3b : stepInst S.ctx I env2 st1 (.extractConst (.var vStr) 2) = .ok [.int 256 enc] st1 := by
      simp [stepInst, hEvStr2]
    obtain ⟨env3, hbv3, hbm3c⟩ := hbody_inst_step hbm3b hStep3b ⟨by simp, by simp, by simp, by simp⟩
    have henv3 := bindVals_one_eq hbv3
    have hEvEnc3 : evalOp env3 (.var vEnc) = some (.int 256 enc) := by
      rw [henv3]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
    rcases hbody_call_step (vs := [.int 256 enc]) hbm3c
        (by simp [List.mapM_cons, List.mapM_nil, hEvEnc3]) with
      ⟨valsW, stW, env4, hcallW, hbv4, hbm3d⟩ | ⟨_, hcallW, _⟩
    swap
    · have hretW := idWordU_sound hwtuOk hcallW; cases hretW
    have hretW := idWordU_sound hwtuOk hcallW; cases hretW
    have henv4 := bindVals_one_eq hbv4
    have hbo3 := hbody_nil_eq hbm3d; subst hbo3
    have hr5 : ExecBlocks S I fU env4 (some b3.id) bid5 st1 o := by
      rcases hres3 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb3Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb3Tm] at ht; simp [stepTerm] at ht
      · rw [hb3Tm] at ht; simp [stepTerm] at ht
    have hbid5 := hblock_id_eq hb5
    obtain ⟨bo5, hbm5, hres5⟩ := hblocks_step_body (hbid5 ▸ hb5) hb5Ph (hbid5 ▸ hr5)
    rw [hb5Bd] at hbm5
    have hEvPtr4 : evalOp env4 (.var vPtr) = some (.ptr src.block srcOff) := by
      rw [henv4, henv3, henv2]; simp only [evalOp, env_get_ne hvUszPtr, env_get_ne hvEncPtr, Std.TreeMap.getElem?_insert_self]
    have hEvUsz4 : evalOp env4 (.var vUsz) = some (.int 256 enc) := by
      rw [henv4]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
    have hFitsSl : (Fe.Sonatina.H.Val.agg [.ptr src.block srcOff, .int 256 enc]).fitsIn S.module.structs (.struct slSn) = true :=
      hslFits (.ptr src.block srcOff) (.int 256 enc) (by simp [Fe.Sonatina.H.Val.fitsIn]; exact hsrcOffLt) (by simp [Fe.Sonatina.H.Val.fitsIn]; exact hencLt)
    have hStep5a : stepInst S.ctx I env4 st1 (.aggMake (.struct slSn) [.op (.var vPtr), .op (.var vUsz)]) =
        .ok [.agg [.ptr src.block srcOff, .int 256 enc]] st1 := by
      simp [stepInst, HSection.ctx, Fe.Sonatina.H.evalAggArg, hEvPtr4, hEvUsz4, hslHType, hFitsSl]
    obtain ⟨env5, hbv5, hbm5b⟩ := hbody_inst_step hbm5 hStep5a ⟨by simp, by simp, by simp, by simp⟩
    have henv5 := bindVals_one_eq hbv5
    have hObj1 : ObjBlock st1 objBlk 64 :=
      ⟨{ size := 64, bytes := (freshSl.map MByte.unw).toArray, addr := addrSl, kind := .obj },
       by simp [st1, objBlk, Fe.Sonatina.H.State.allocObj], rfl, rfl, by simp [hfreshSl], by decide⟩
    have hRange1 : st1.range (.ptr objBlk 0) 64 = some (.at objBlk 0) := by
      simp [Fe.Sonatina.H.State.range, st1, objBlk, Fe.Sonatina.H.allocObj_get?]
    set st2 := st1.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [.ptr src.block srcOff, .int 256 enc]).cells
    have hEvObj5 : evalOp env5 (.var vObj) = some (.ptr objBlk 0) := by
      rw [henv5, henv4, henv3, henv2, henv1]
      simp only [evalOp, env_get_ne hvSlObj, env_get_ne hvUszObj, env_get_ne hvEncObj, env_get_ne hvPtrObj,
        Std.TreeMap.getElem?_insert_self]
    have hEvSl5 : evalOp env5 (.var vSl) = some (.agg [.ptr src.block srcOff, .int 256 enc]) := by
      rw [henv5]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
    have hStep5b : stepInst S.ctx I env5 st1 (.objStore (.struct slSn) (.var vObj) (.var vSl)) = .ok [] st2 := by
      simp [stepInst, HSection.ctx, hEvObj5, hEvSl5, Fe.Sonatina.H.Val.isScalar, hslHType, hFitsSl, hslSize, hRange1, st2]
    obtain ⟨env6, hbv6, hbm5c⟩ := hbody_inst_step hbm5b hStep5b ⟨by simp, by simp, by simp, by simp⟩
    have henv6 := bindVals_nil_eq hbv6
    rw [henv6] at hbm5c
    have hbo5 := hbody_nil_eq hbm5c; subst hbo5
    obtain ⟨hObj2, hwr0_2, hwr1_2, hld0_2, hld1_2⟩ :=
      tempSlice_store_loads (b := src.block) (o := srcOff) (len := enc) hObj1 hsrcOffLt hencLt
    have hrel2 : StRel G s w st2 := by
      have hneH : ∀ e ∈ G.heap, e.block ≠ objBlk := by
        intro e he; obtain ⟨blk, hget, _, _, _⟩ := hrel.heap.block e he
        have := (Array.getElem?_eq_some_iff.mp hget).1; omega
      have hneO : ∀ e ∈ G.objs, e.block ≠ objBlk := by
        intro e he; obtain ⟨n, _, blk, hget, _, _, _, _⟩ := hrel.objs.block e he
        have := (Array.getElem?_eq_some_iff.mp hget).1; omega
      have hneW : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk := by
        intro b' lo hi hmem; have := hrel.writtenLt b' lo hi hmem; omega
      exact StRel.writeUnrelated hrel1 hneO hneH hneW
    have hr4 : ExecBlocks S I fU env5 (some b5.id) bid4 st2 o := by
      rcases hres5 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb5Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb5Tm] at ht; simp [stepTerm] at ht
      · rw [hb5Tm] at ht; simp [stepTerm] at ht
    have hbid4 := hblock_id_eq hb4
    obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body (hbid4 ▸ hb4) hb4Ph (hbid4 ▸ hr4)
    rw [hb4Bd] at hbm4; have hbo4 := hbody_nil_eq hbm4; subst hbo4
    have hr2 : ExecBlocks S I fU env5 (some b4.id) bid2 st2 o := by
      rcases hres4 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb4Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb4Tm] at ht; simp [stepTerm] at ht
      · rw [hb4Tm] at ht; simp [stepTerm] at ht
    have hbid2 := hblock_id_eq hb2
    obtain ⟨bo2, hbm2, hres2⟩ := hblocks_step_body (hbid2 ▸ hb2) hb2Ph (hbid2 ▸ hr2)
    rw [hb2Bd] at hbm2
    have hEvFrm5 : evalOp env5 (.var vFrm) = some (.agg [.ptr dst.block baseOff, .int 256 flen]) := by
      rw [henv5, henv4, henv3, henv2, henv1]
      simp only [evalOp, env_get_ne hvSlFrm, env_get_ne hvUszFrm, env_get_ne hvEncFrm, env_get_ne hvPtrFrm,
        env_get_ne hvOF, Std.TreeMap.getElem?_insert_self]
    -- N side setup up to call copy_from
    let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell cStr []))).setVal 1 (.ref (.cell cFrm []))
    have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.cell cStr []), .ref (.cell cFrm [])] #[] s w fr0 s w :=
      enterSimpleBody2 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) hbN hsb (fun i hi _ => by
          cases i with
          | zero => exact ⟨_, rfl⟩
          | succ j => cases j with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by
      simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
    have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cFrm []))) := by
      simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
    have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
      intro k st hk; rw [← Array.getElem?_toList]; exact hk
    -- N stmt 0: vZ = const 0
    have hat0 : AtStmt fr0 nb0 ⟨sid0, .define vZ (.const cZ)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, hnb0], by simp [fr0, frame0]; exact hnb0_stmt 0 _ (by rw [hssN]; rfl), rfl⟩
    have hS0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat0 (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcZ) (by simp [fr0, frame0, hvZLt])
    let fr1 := (fr0.setVal vZ (.int 0)).succ
    -- N stmt 1: vSp = call encoded_span [0] (projection yield -> pushes s1 cell cSl = s.cells.size!)
    have hat1 : AtStmt fr1 nb0 ⟨sid1, .define vSp (.call sp1 spN #[oSp] #[])⟩ :=
      ⟨hfl, by simp [fr1, fr0, frame0, hentb, hnb0], by simp [fr1, fr0, frame0]; exact hnb0_stmt 1 _ (by rw [hssN]; rfl), rfl⟩
    have hfr1_0 : fr1.env[oSp.value]? = some (some (.ref (.cell cStr []))) := by
      rw [hoSp]; simp only [fr1, Frame.succ_env, setVal_env_ne hvZ0.symm, hfr0_0]
    have hargsSp : (#[oSp] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
        (pure #[.ref (.cell cStr [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hfr1_0]
    obtain ⟨rtSl, suspSp, ⟨frSp0, hentSp, hstepsSp⟩, hslideSp⟩ :=
      dynStringEncodedSpanN_sound (P := P) (regionLen := regionLen) (creations := creations) (I := I)
        (caller := { fr1 with work := [], pending := some ⟨.define vSp, #[]⟩ }) (resV := vSp)
        (s := s) (w := w) (rest := rest) hspOk hencLt hcStr rfl (by simp [fr1, fr0, frame0])
        (by simp [fr1, fr0, frame0, hvSpLt]) hfl
        ⟨nb0, ⟨sid1, .define vSp (.call sp1 spN #[oSp] #[])⟩, by simp [fr1, fr0, frame0, hentb, hnb0],
         by simp [fr1, fr0, frame0]; exact hnb0_stmt 1 _ (by rw [hssN]; rfl)⟩
    have hS1 := steps_call_proj_yield hat1 hargsSp hspBodySome hentSp hstepsSp
    set s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int enc])), tys := s.tys.push rtSl.ty }
    set cSl := s.cells.size
    have hcSl1 : s1.cells[cSl]? = some (some (.agg #[.ptr (src.addr + srcOff), .int enc])) := by
      simp [s1, cSl]
    have hrel2_s1 : StRel G s1 w st2 := StRel.pushCell_fresh hrel2
    have hcFrm1 : s1.cells[cFrm]? = some (some (.agg #[.ptr (dst.addr + baseOff), .int flen])) := by
      have hlt : cFrm < s.cells.size := (Array.getElem?_eq_some_iff.mp hcFrm).1
      simp only [s1, Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
      exact hcFrm
    let fr2 : Frame := ({ fr1 with pending := none, sessions := #[(vSp, suspSp, #[])] }.setVal vSp (.ref (.cell cSl []))).succ
    -- N stmt 2: vMv = makeView (capabilityTarget vSp) .read
    have hplVB' : plV.base = .capabilityTarget vSp := by
      cases hb' : plV.base with
      | capabilityTarget k =>
        rw [hb'] at hplVB; simp only [BEq.beq] at hplVB
        change (k == vSp) = true at hplVB; rw [beq_iff_eq] at hplVB; subst hplVB; rfl
      | _ => rw [hb'] at hplVB; cases hplVB
    obtain ⟨viSp, ciSp, ckSp, innerSp, hviSp, hciSp, hckSp⟩ := hasCapTargetDS_spec hcapSp
    have hplVP' : plV.path = #[] := hplVP
    have hplVEq : plV = ⟨.capabilityTarget vSp, #[], plV.ty⟩ := by
      rcases plV with ⟨pb, pp, pt⟩; dsimp only at hplVB' hplVP'; subst hplVB' hplVP'; rfl
    have hat2 : AtStmt fr2 nb0 ⟨sid2, .define vMv (.makeView ⟨.capabilityTarget vSp, #[], plV.ty⟩ .read)⟩ :=
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hnb0],
       by simp [fr2, fr1, fr0, frame0]; rw [← hplVEq]; exact hnb0_stmt 2 _ (by rw [hssN]; rfl), rfl⟩
    have hfr2_Sp : fr2.env[vSp]? = some (some (.ref (.cell cSl []))) := by
      simpa [fr2] using setVal_env_self (fr := { fr1 with pending := none, sessions := #[(vSp, suspSp, #[])] })
        (v := vSp) (x := .ref (.cell cSl [])) (by simp [fr1, fr0, frame0, hvSpLt])
    have hS2 := steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s1) (w := w) hat2 (by simpa [fr2, fr1, fr0, frame0] using hviSp) hciSp hckSp
      hfr2_Sp (by simp [fr2, fr1, fr0, frame0, hvMvLt])
    let fr3 := (fr2.setVal vMv (.ref (.cell cSl []))).succ
    -- Now call copy_from on U and N!
    rcases hbody_call_step (vs := [.agg [.ptr dst.block baseOff, .int 256 flen], .int 256 0, .ptr objBlk 0]) hbm2
        (by simp only [List.mapM_cons, List.mapM_nil, hEvFrm5, hEvObj5]; simp [evalOp]) with
      ⟨valsCf, st3, env7, hcallCf, hbv7, hbm2'⟩ | ⟨_, hcallCf, _⟩
    swap
    · obtain ⟨hretCf, _, _, _, _⟩ := abiFrameCopyFrom_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := []) (s := s1) (w := w) hcfOk hrel2_s1 hdst hsrc (by omega) hflen (by omega) hsFit hsrcWr
        hObj2 hwr0_2 hwr1_2 hld0_2 hld1_2 hcFrm1 hcSl1 hcallCf
      cases hretCf
    let st3' := st2.write (if enc = 0 then .empty else .at dst.block (baseOff + 0))
      ((w.memory.readWithPadding (src.addr + srcOff) enc).data.toList.map MByte.byte)
    obtain ⟨hretCf, hGle, hRel3, hwr3, hretCfN⟩ := abiFrameCopyFrom_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := { fr3 with work := [], pending := some ⟨.define vCf, #[]⟩ } :: rest)
      (s := s1) (w := w) hcfOk hrel2_s1 hdst hsrc (by omega) hflen (by omega) hsFit hsrcWr
      hObj2 hwr0_2 hwr1_2 hld0_2 hld1_2 hcFrm1 hcSl1 hcallCf
    cases hretCf
    have henv7 := bindVals_nil_eq hbv7
    rw [henv7] at hbm2'
    have hbo2 := hbody_nil_eq hbm2'; subst hbo2
    have hr7 : ExecBlocks S I fU env5 (some b2.id) bid7 st3' o := by
      rcases hres2 with ⟨tgt, ht, hn⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
      · rw [hb2Tm] at ht; simp [stepTerm] at ht; subst ht; exact hn
      · rw [hb2Tm] at ht; simp [stepTerm] at ht
      · rw [hb2Tm] at ht; simp [stepTerm] at ht
    have hoU : o = .ret [] st3' := reachesEmptyRet_exec hreach7 hr7
    -- N stmt 3: call copy_from [1, vZ, vMv]
    have hat3 : AtStmt fr3 nb0 ⟨sid3, .define vCf (.call sp3 cfN #[oCf0, oCf1, oCf2] #[])⟩ :=
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hnb0], by simp [fr3, fr2, fr1, fr0, frame0]; exact hnb0_stmt 3 _ (by rw [hssN]; rfl), rfl⟩
    have hfr3_1 : fr3.env[1]? = some (some (.ref (.cell cFrm []))) := by
      simp only [fr3, fr2, fr1, Frame.succ_env, setVal_env_ne hvMv1.symm, setVal_env_ne hvSp1.symm,
        setVal_env_ne hvZ1.symm, hfr0_1]
    have hfr3_Z : fr3.env[vZ]? = some (some (.int 0)) := by
      simp only [fr3, fr2, Frame.succ_env, setVal_env_ne hvMvZ.symm, setVal_env_ne hvSpZ.symm]
      simpa [fr1] using setVal_env_self (fr := fr0) (v := vZ) (x := .int 0) (by simp [fr0, frame0, hvZLt])
    have hfr3_Mv : fr3.env[vMv]? = some (some (.ref (.cell cSl []))) := by
      simpa [fr3] using setVal_env_self (fr := fr2) (v := vMv) (x := .ref (.cell cSl [])) (by simp [fr2, fr1, fr0, frame0, hvMvLt])
    have hargsCf : (#[oCf0, oCf1, oCf2] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
        (pure #[.ref (.cell cFrm []), .int 0, .ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hoCf0, hoCf1, hoCf2, hfr3_1, hfr3_Z, hfr3_Mv]
    have hS3 := steps_call_body_define hat3 hargsCf hcfBodySome (by simp [fr3, fr2, fr1, fr0, frame0, hvCfLt]) rfl hretCfN
    let fr4 := (fr3.setVal vCf .unit).succ
    -- N stmt 4: end acc (= vSp) -> slide suspSp -> fr4' = { fr4 with sessions := #[], borrows := #[] }.succ
    have hat4 : AtStmt fr4 nb0 ⟨sid4, .«end» acc⟩ :=
      ⟨hfl, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, hnb0], by simp [fr4, fr3, fr2, fr1, fr0, frame0]; exact hnb0_stmt 4 _ (by rw [hssN]; rfl), rfl⟩
    have hsess4 : fr4.sessions = #[(acc, suspSp, #[])] := by simp [fr4, fr3, fr2, hacc]
    have hS4b := hslideSp s1 w' { fr4 with sessions := #[], pending := some ⟨.slide, #[]⟩ } rest rfl
      ⟨nb0, ⟨sid4, .«end» acc⟩, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hentb, hnb0],
       by simp [fr4, fr3, fr2, fr1, fr0, frame0]; exact hnb0_stmt 4 _ (by rw [hssN]; rfl)⟩ hfl
    have hS4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s1 w'
        ⟨({ fr4 with sessions := #[], pending := none, work := [] }).succ :: rest⟩ s1 w' := by
      generalize fr4 = f4 at hat4 hsess4 hS4b ⊢
      exact steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
        (rest := rest) (s := s1) (w := w') hat4 hsess4 hS4b
    let fr5 := ({ fr4 with sessions := #[], pending := none, work := [] }).succ
    have hAtRet : AtReturn fr5 .unit :=
      ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr5) hfl]; rfl,
       nb0, none, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hentb, hnb0],
       by rw [show fr5.stmt = 5 by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0], ← Array.getElem?_toList, hssN]; rfl,
       htmN, rfl⟩
    have hblks3 : ∀ k < st.blocks.size, k ≠ dst.block → st3'.blocks[k]? = st.blocks[k]? := by
      intro k hk hne
      have hk1 : st1.blocks[k]? = st.blocks[k]? := by
        simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk]
      have hk2 : st2.blocks[k]? = st1.blocks[k]? :=
        blocks_write_at_ne st1 objBlk 0 _ k (by omega)
      have hk3 : st3'.blocks[k]? = st2.blocks[k]? := by
        by_cases h0 : enc = 0
        · simp [st3', h0, Fe.Sonatina.H.State.write]
        · simp only [st3', h0, ↓reduceIte]
          exact blocks_write_at_ne st2 dst.block (baseOff + 0) _ k hne.symm
      rw [hk3, hk2, hk1]
    have hreq3 : st3'.heapReq = st.heapReq := by
      by_cases h0 : enc = 0
      · simp [st3', h0, st2, st1, Fe.Sonatina.H.State.write, Fe.Sonatina.H.State.allocObj]
      · simp [st3', h0, st2, st1, Fe.Sonatina.H.State.write, Fe.Sonatina.H.State.allocObj]
    have hRel3' : StRel G' s1 w' st3' := by simpa [G', w', st3'] using hRel3
    have hwr3' : ∀ j < enc, Written G' dst.block (baseOff + j) := by simpa [G'] using hwr3
    have hretN' : ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cStr []), .ref (.cell cFrm [])] #[] rest s w .unit s1 w' := by
      refine ⟨fr0, s, w, fr5, hent0, ?_, hAtRet⟩
      have hpre := (Steps.single hS0).trans (hS1.trans (hS2.trans (by simpa [w'] using hS3)))
      exact hpre.trans hS4
    exact ⟨st3', s1, by simp [s1, cSl], fun id hid => by simp [s1, Array.getElem?_push_lt hid],
      hoU, hreq3, hblks3, by simpa [G'] using hGle, hRel3', hwr3', hretN'⟩

/-! ### Section 5: `abiSingleRootHeadSize32N_sound`, `returnData_sound`, `returnBytes_sound` -/

theorem abiSingleRootHeadSize32N_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN : FuncId}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiSingleRootHeadSize32NOk P gN = true) :
    ReturnsTo P (specHost regionLen creations) I gN #[] #[] rest s w (.int 32) s w := by
  unfold abiSingleRootHeadSize32NOk at hok
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hok
  | some b =>
    rw [hbN] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk0
    | some nb0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hmt⟩ := hblk0
      have hfl : NoFlags b := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
      have hentb : b.entry = 0 := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
      let fr0 := frame0 gN b #[] s.cells.size
      have hent0 : EnterOk P (specHost regionLen creations) I gN #[] #[] s w fr0 s w := by
        have h := enterSimpleBody (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (n := 0) (capIdxs := []) (args := #[]) hbN hsb rfl (fun _ _ h => by simp at h)
        simpa [fr0] using h
      split at hmt
      · rename_i sid1 v1 c32 r hss htm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmt
        obtain ⟨⟨hv1lt, hc32⟩, hr⟩ := hmt
        have hstmts : nb0.statements = #[⟨sid1, .define v1 (.const c32)⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 nb0 ⟨sid1, .define v1 (.const c32)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hS0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
          (rest := rest) (s := s) (w := w) hat0 (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr0, frame0, hv1lt])
        let fr1 := (fr0.setVal v1 (.int 32)).succ
        have hfr1_r : fr1.env[r.value]? = some (some (.int 32)) := by
          rw [hr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int 32) (by simp [fr0, frame0, hv1lt])
        exact ⟨fr0, s, w, fr1, hent0, .single hS0,
          ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
           nb0, some r, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts],
           htm, by simp [RetVal, hfr1_r]⟩⟩
      · rename_i sid1 v1 sp1 hN args effs r hss htm
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hmt
        obtain ⟨⟨⟨⟨hv1lt, hargsE⟩, heffsE⟩, hr⟩, hb2M⟩ := hmt
        subst hargsE heffsE
        cases hb2 : bodyOf P hN with
        | none => simp [hb2] at hb2M
        | some b2 =>
          rw [hb2] at hb2M; dsimp only at hb2M
          simp only [Bool.and_eq_true] at hb2M
          obtain ⟨hsb2, hblks2⟩ := hb2M
          cases h20 : b2.blocks[0]? with
          | none => simp [h20] at hblks2
          | some nb20 =>
            cases h21 : b2.blocks[1]? with
            | none => simp [h20, h21] at hblks2
            | some nb21 =>
              rw [h20, h21] at hblks2; dsimp only at hblks2
              simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks2
              obtain ⟨⟨_, hnb21P⟩, hmt2⟩ := hblks2
              split at hmt2; swap; · cases hmt2
              rename_i sidD vDyn cDyn cnd tT eT sid32 v32 c32 r2 hss20 htm20 hss21 htm21
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hmt2
              obtain ⟨⟨⟨⟨⟨⟨⟨hvDynLt, hv32Lt⟩, hcDyn⟩, hcnd⟩, htTBlk⟩, htTArgs⟩, hc32⟩, hr2⟩ := hmt2
              have hfl2 : NoFlags b2 := by
                unfold simpleBody at hsb2; simp only [Bool.and_eq_true] at hsb2; exact simpleNoFlags_noFlags hsb2.1.1.2
              have hentb2 : b2.entry = 0 := by
                unfold simpleBody at hsb2; simp only [Bool.and_eq_true, beq_iff_eq] at hsb2; exact hsb2.1.1.1.1.1.1
              let fr2_0 := frame0 hN b2 #[] s.cells.size
              have hent2 : EnterOk P (specHost regionLen creations) I hN #[] #[] s w fr2_0 s w := by
                have h := enterSimpleBody (host := specHost regionLen creations) (I := I)
                  (s := s) (w := w) (n := 0) (capIdxs := []) (args := #[]) hb2 hsb2 rfl (fun _ _ h => by simp at h)
                simpa [fr2_0] using h
              have hstmts20 : nb20.statements = #[⟨sidD, .define vDyn (.const cDyn)⟩] := by
                have := congrArg Array.mk hss20; simpa using this
              have hstmts21 : nb21.statements = #[⟨sid32, .define v32 (.const c32)⟩] := by
                have := congrArg Array.mk hss21; simpa using this
              have hat2_0 : AtStmt fr2_0 nb20 ⟨sidD, .define vDyn (.const cDyn)⟩ :=
                ⟨hfl2, by simp [fr2_0, frame0, hentb2, h20], by simp [fr2_0, frame0, hstmts20], rfl⟩
              have hS2_0 := step_define_constBool (P := P) (host := specHost regionLen creations) (I := I)
                (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest) (s := s) (w := w)
                hat2_0 hcDyn (by simp [fr2_0, frame0, hvDynLt])
              let fr2_1 := (fr2_0.setVal vDyn (.bool true)).succ
              let fr2_B1 := fr2_1.goto 1
              have hbr2 : StepTo P (specHost regionLen creations) I
                  ⟨fr2_1 :: { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest⟩ s w
                  ⟨fr2_B1 :: { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest⟩ s w := by
                have hfr2_1_c : fr2_1.env[cnd.value]? = some (some (.bool true)) := by
                  rw [hcnd]; simpa [fr2_1] using setVal_env_self (fr := fr2_0) (v := vDyn) (x := .bool true) (by simp [fr2_0, frame0, hvDynLt])
                have hgt := stepTo_branch (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := fr2_1) (blk := nb20) (blkT := nb21) (bb := true) (vs := [])
                  (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest) (s := s) (w := w)
                  ⟨hfl2, by simp [fr2_1, fr2_0, frame0, hentb2, h20], by simp [fr2_1, fr2_0, frame0, hstmts20], rfl⟩
                  htm20 hfr2_1_c (by simp [fr2_1, fr2_0, frame0, htTBlk, h21])
                  (by simp [hnb21P, htTArgs]) (by intro v hv; simp [hnb21P] at hv)
                  (by simp [htTArgs]) (by intro _ _ _ _ h; cases h)
                simpa [Frame.jumpArgs, Frame.goto, hnb21P, htTBlk, fr2_B1] using hgt
              have hat2_1 : AtStmt fr2_B1 nb21 ⟨sid32, .define v32 (.const c32)⟩ :=
                ⟨hfl2, by simp [fr2_B1, Frame.goto, fr2_1, fr2_0, frame0, h21], by simp [fr2_B1, Frame.goto, hstmts21], rfl⟩
              have hS2_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
                (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest) (s := s) (w := w)
                hat2_1 (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr2_B1, Frame.goto, fr2_1, fr2_0, frame0, hv32Lt])
              let fr2_2 := (fr2_B1.setVal v32 (.int 32)).succ
              have hfr2_2_r : fr2_2.env[r2.value]? = some (some (.int 32)) := by
                rw [hr2]; simpa [fr2_2] using setVal_env_self (fr := fr2_B1) (v := v32) (x := .int 32)
                  (by simp [fr2_B1, Frame.goto, fr2_1, fr2_0, frame0, hv32Lt])
              have hRet2 : ReturnsTo P (specHost regionLen creations) I hN #[] #[]
                  ({ fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest) s w (.int 32) s w :=
                ⟨fr2_0, s, w, fr2_2, hent2, .step hS2_0 (.step hbr2 (.single hS2_1)),
                 ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr2_2) hfl2]; rfl,
                  nb21, some r2, by simp [fr2_2, fr2_B1, Frame.goto, fr2_1, fr2_0, frame0, h21],
                  by simp [fr2_2, fr2_B1, Frame.goto, hstmts21], htm21, by simp [RetVal, hfr2_2_r]⟩⟩
              have hstmts0 : nb0.statements = #[⟨sid1, .define v1 (.call sp1 hN #[] #[])⟩] := by
                have := congrArg Array.mk hss; simpa using this
              have hat0 : AtStmt fr0 nb0 ⟨sid1, .define v1 (.call sp1 hN #[] #[])⟩ :=
                ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts0], rfl⟩
              have hS0 := steps_call_body_define hat0 (by simp) (by simp [show nBodyOf P hN = some b2 from hb2])
                (by simp [fr0, frame0, hv1lt]) rfl hRet2
              let fr1 := (fr0.setVal v1 (.int 32)).succ
              have hfr1_r : fr1.env[r.value]? = some (some (.int 32)) := by
                rw [hr]; simpa [fr1] using setVal_env_self (fr := fr0) (v := v1) (x := .int 32) (by simp [fr0, frame0, hv1lt])
              exact ⟨fr0, s, w, fr1, hent0, hS0,
                ⟨rfl, rfl, rfl, fun s' => by rw [applyFlags_eq (fr := fr1) hfl]; rfl,
                 nb0, some r, by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts0],
                 htm, by simp [RetVal, hfr1_r]⟩⟩
      · cases hmt

theorem returnData_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {off len objBlk cSl : Nat} {evmRef : Ref} {rest : List Frame}
    (hok : returnDataOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + len ≤ e.len) (hwr : ∀ i < len, Written G e.block (off + i))
    (hlenLt : len < 2 ^ 256)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block off))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + off), .int len])))
    (hq : QuietB rest)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    let bs := w.memory.readWithPadding (e.addr + off) len
    o = .halt (.ends (.error (.stop bs st.world))) ∧
    ExitsWith P (specHost regionLen creations) I gN #[.ref evmRef, .ref (.cell cSl [])] #[] rest s w (.stop bs w) ∧
    WorldEq w st.world := by
  intro bs
  have haddrLt : e.addr + off < 2 ^ 256 := by
    have := hrel.heap.inMem e he; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega
  unfold returnDataOk at hok
  split at hok; swap; · cases hok
  rename_i vSl slSn b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vPtr ptrU aSl0 vLen lenU aSl1 aPtr aLen blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨hvPtrSl, hvLenPtr⟩, haSl0⟩, haSl1⟩, haPtr⟩, haLen⟩, _⟩, hstN⟩ := hrest
  rw [haSl0, haSl1] at hbdU; rw [haPtr, haLen] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid0 vP sp0 ptrN aP eP sid1 vL sp1 lenN aL eL sid2 vL256 sc dstTy sid3 vRd sp3 rdN aR eR hssN _
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPLt, hvLLt⟩, hvL256Lt⟩, hvRdLt⟩, hvP1⟩, hvLP⟩, hvL256P⟩, hvLInt⟩, hdstTy⟩,
    hcaP⟩, hcaL⟩, hsc⟩, hcaR⟩, hrdFn⟩, hptrOk⟩, hlenOk⟩ := hstN
  obtain ⟨oP, rfl, rfl, hoP⟩ := callArgsIs_1 hcaP
  obtain ⟨oL, rfl, rfl, hoL⟩ := callArgsIs_1 hcaL
  obtain ⟨oR0, oR1, rfl, rfl, hoR0, hoR1⟩ := callArgsIs_2 hcaR
  cases hfnRd : P.funcs[rdN]? with
  | none => simp [hfnRd] at hrdFn
  | some fnRd =>
    rw [hfnRd] at hrdFn; dsimp only at hrdFn
    split at hrdFn; swap; · cases hrdFn
    rename_i psRd resRd taRd hfkRd
    simp only [Bool.and_eq_true, beq_iff_eq] at hrdFn
    obtain ⟨⟨hpszRd, hp0Rd⟩, hp1Rd⟩ := hrdFn
    unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk at hptrOk hlenOk
    simp only [Bool.and_eq_true] at hptrOk hlenOk
    obtain ⟨hptrU, hptrN⟩ := hptrOk
    obtain ⟨hlenU, hlenN⟩ := hlenOk
    have hptrBodySome : (nBodyOf P ptrN).isSome = true := by
      unfold Fe.Link2.sliceFieldLoadNOk at hptrN; cases h : nBodyOf P ptrN <;> simp [h] at hptrN ⊢
    have hlenBodySome : (nBodyOf P lenN).isSome = true := by
      unfold Fe.Link2.sliceFieldLoadNOk at hlenN; cases h : nBodyOf P lenN <;> simp [h] at hlenN ⊢
    -- U side
    obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have henv0 := bindVals_one_eq hbind; subst henv0
    obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbdU] at hbm1
    rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm1
        (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
      ⟨vals1, st1, env1, hcallP, hbv1, hbm2⟩ | ⟨out, hcallP, _⟩
    swap
    · have hretP := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; have := hrel.heap.inMem e he; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega) hcallP
      cases hretP
    have hretP := Fe.Link2.sliceFieldLoadU_sound hptrU (.inl rfl) hobj hwr0 hld0 (by simp [Fe.Sonatina.H.Val.fits]; have := hrel.heap.inMem e he; have := hrel.heap.memLt; have : UInt256.size = 2 ^ 256 := rfl; omega) hcallP
    cases hretP
    have henv1 := bindVals_one_eq hbv1
    have hEvSl1 : evalOp env1 (.var vSl) = some (.ptr objBlk 0) := by
      rw [henv1]; simp only [evalOp, env_get_ne hvPtrSl, Std.TreeMap.getElem?_insert_self]
    rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm2
        (by simp [List.mapM_cons, List.mapM_nil, hEvSl1]) with
      ⟨vals2, st2, env2, hcallL, hbv2, hbm3⟩ | ⟨out, hcallL, _⟩
    swap
    · have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
      cases hretL
    have hretL := Fe.Link2.sliceFieldLoadU_sound hlenU (.inr rfl) hobj hwr1 hld1 (by simp [Fe.Sonatina.H.Val.fits]; omega) hcallL
    cases hretL
    have henv2 := bindVals_one_eq hbv2
    have hbo3 := hbody_nil_eq hbm3; subst hbo3
    have hEvPtr2 : evalOp env2 (.var vPtr) = some (.ptr e.block off) := by
      rw [henv2, henv1]; simp only [evalOp, env_get_ne hvLenPtr, Std.TreeMap.getElem?_insert_self]
    have hEvLen2 : evalOp env2 (.var vLen) = some (.int 256 len) := by
      rw [henv2]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
    obtain ⟨htermU, _, hweq⟩ := StRel.returnRange (regionLen := regionLen) (creations := creations)
      (I := I) hrel he hfit hwr hEvPtr2 hEvLen2
    have hoU : o = .halt (.ends (.error (.stop bs st.world))) := by
      rcases hres1 with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨out, ht, rfl⟩
      · rw [htmU, htermU] at ht; cases ht
      · rw [htmU, htermU] at ht; cases ht
      · rw [htmU, htermU] at ht; cases ht; rfl
    refine ⟨hoU, ?_, hweq⟩
    -- N side
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
    have hvlt2 : 2 ≤ body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
    let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref evmRef)).setVal 1 (.ref (.cell cSl []))
    have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref evmRef, .ref (.cell cSl [])] #[] s w fr0 s w :=
      enterSimpleBody2 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) hbN hsb (fun i hi _ => by
          cases i with
          | zero => exact ⟨_, rfl⟩
          | succ j => cases j with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cSl []))) := by
      simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
    have hblk_stmt : ∀ (k : Nat) st, blk.statements.toList[k]? = some st → blk.statements[k]? = some st := by
      intro k st hk; rw [← Array.getElem?_toList]; exact hk
    have hat0 : AtStmt fr0 blk ⟨sid0, .define vP (.call sp0 ptrN #[oP] #[])⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0]; exact hblk_stmt 0 _ (by rw [hssN]; rfl), rfl⟩
    have hargsP : (#[oP] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
        (pure #[.ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hoP, hfr0_1]
    have hretPN := Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I)
      (rest := { fr0 with work := [], pending := some ⟨.define vP, #[]⟩ } :: rest) (w := w) hptrN hcSl rfl
    have hS0 := steps_call_body_define hat0 hargsP hptrBodySome (by simp [fr0, frame0, hvPLt]) rfl hretPN
    let fr1 := (fr0.setVal vP (.ptr (e.addr + off))).succ
    have hat1 : AtStmt fr1 blk ⟨sid1, .define vL (.call sp1 lenN #[oL] #[])⟩ :=
      ⟨hfl, by simp [fr1, fr0, frame0, hentb, hblk0], by simp [fr1, fr0, frame0]; exact hblk_stmt 1 _ (by rw [hssN]; rfl), rfl⟩
    have hfr1_1 : fr1.env[1]? = some (some (.ref (.cell cSl []))) := by
      simp only [fr1, Frame.succ_env, setVal_env_ne hvP1.symm, hfr0_1]
    have hargsL : (#[oL] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
        (pure #[.ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
      simp [Frame.value, hoL, hfr1_1]
    have hretLN := Fe.Link2.sliceFieldLoadN_sound (regionLen := regionLen) (creations := creations) (I := I)
      (rest := { fr1 with work := [], pending := some ⟨.define vL, #[]⟩ } :: rest) (w := w) hlenN hcSl rfl
    have hS1 := steps_call_body_define hat1 hargsL hlenBodySome (by simp [fr1, fr0, frame0, hvLLt]) rfl hretLN
    let fr2 := (fr1.setVal vL (.int len)).succ
    have hat2 : AtStmt fr2 blk ⟨sid2, .define vL256 (.scalarCast sc dstTy)⟩ :=
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, hblk0], by simp [fr2, fr1, fr0, frame0]; exact hblk_stmt 2 _ (by rw [hssN]; rfl), rfl⟩
    have hfr2_L : fr2.env[sc.value]? = some (some (.int len)) := by
      rw [hsc]; simpa [fr2] using setVal_env_self (fr := fr1) (v := vL) (x := .int len) (by simp [fr1, fr0, frame0, hvLLt])
    have hS2 := step_define_scalarCast_u256 (P := P) (host := specHost regionLen creations) (I := I)
      (rest := rest) (s := s) (w := w) hat2 (by simp [fr2, fr1, fr0, frame0, hsc, hvLInt]) hdstTy hfr2_L hlenLt
      (by simp [fr2, fr1, fr0, frame0, hvL256Lt])
    let fr3 := (fr2.setVal vL256 (.int len)).succ
    have hat3 : AtStmt fr3 blk ⟨sid3, .define vRd (.call sp3 rdN #[oR0, oR1] #[])⟩ :=
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, hblk0], by simp [fr3, fr2, fr1, fr0, frame0]; exact hblk_stmt 3 _ (by rw [hssN]; rfl), rfl⟩
    have hfr3_P : fr3.env[oR0.value]? = some (some (.ptr (e.addr + off))) := by
      rw [hoR0]
      simp only [fr3, fr2, Frame.succ_env, setVal_env_ne hvL256P.symm, setVal_env_ne hvLP.symm]
      simpa [fr1] using setVal_env_self (fr := fr0) (v := vP) (x := .ptr (e.addr + off)) (by simp [fr0, frame0, hvPLt])
    have hfr3_L : fr3.env[oR1.value]? = some (some (.int len)) := by
      rw [hoR1]; simpa [fr3] using setVal_env_self (fr := fr2) (v := vL256) (x := .int len) (by simp [fr2, fr1, fr0, frame0, hvL256Lt])
    obtain ⟨m, hstEx, hExit⟩ := steps_returnData_exits (regionLen := regionLen) (creations := creations)
      hat3 hfnRd hfkRd hpszRd hp0Rd hp1Rd hfr3_P hfr3_L haddrLt hlenLt
      (by simp [frameCopies, fr3, fr2, fr1, fr0, frame0, Frame.setVal, Frame.succ, workCopies, sessionsCopies]) hq
    exact .inr ⟨fr0, s, w, m, s, w, hent0, hS0.trans (hS1.trans (.step hS2 hstEx)), hExit⟩

theorem returnBytes_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {off len objBlk cSl : Nat} {evmRef : Ref} {rest : List Frame}
    (hok : returnBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : off + len ≤ e.len) (hwr : ∀ i < len, Written G e.block (off + i))
    (hlenLt : len < 2 ^ 256)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block off))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl : s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + off), .int len])))
    (hq : QuietB rest)
    (hrun : ExecFunc S I gU [.ptr objBlk 0] st o) :
    let bs := w.memory.readWithPadding (e.addr + off) len
    o = .halt (.ends (.error (.stop bs st.world))) ∧
    ExitsWith P (specHost regionLen creations) I gN #[.ref evmRef, .ref (.cell cSl [])] #[] rest s w (.stop bs w) ∧
    WorldEq w st.world := by
  intro bs
  unfold returnBytesOk at hok
  split at hok; swap; · cases hok
  rename_i vSl slSn b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i rdU aSl blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨rfl, _⟩, hstN⟩ := hrest
  split at hstN; swap; · cases hstN
  rename_i sid0 vRd sp0 rdN args effs hssN _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstN
  obtain ⟨⟨hvRdLt, hca⟩, hrdOk⟩ := hstN
  obtain ⟨o0, o1, rfl, rfl, ho0, ho1⟩ := callArgsIs_2 hca
  have hrdBodySome : (nBodyOf P rdN).isSome = true := by
    unfold returnDataOk bodyOf at hrdOk
    cases h : nBodyOf P rdN <;> cases hu' : uSingleBlock? S.module rdU <;> simp [h, hu'] at hrdOk ⊢
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hvlt2 : 2 ≤ body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ref evmRef)).setVal 1 (.ref (.cell cSl []))
  have hent0 : EnterOk P (specHost regionLen creations) I gN #[.ref evmRef, .ref (.cell cSl [])] #[] s w fr0 s w :=
    enterSimpleBody2 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) hbN hsb (fun i hi h => by
        cases i with
        | zero => exact ⟨_, rfl⟩
        | succ j => cases j with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
  have hfr0_0 : fr0.env[0]? = some (some (.ref evmRef)) := by
    simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cSl []))) := by
    simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
  have hstmts : blk.statements = #[⟨sid0, .define vRd (.call sp0 rdN #[o0, o1] #[])⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid0, .define vRd (.call sp0 rdN #[o0, o1] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargsN : (#[o0, o1] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.ref evmRef, .ref (.cell cSl [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ho0, ho1, hfr0_0, hfr0_1]
  have hq' : QuietB ({ fr0 with work := [], pending := some ⟨.define vRd, #[]⟩ } :: rest) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl, by simp [frameCopies, fr0, frame0, workCopies, sessionsCopies], by simp [fr0, frame0, hentb, hblk0]⟩
    · exact hq c hc
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_one_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbm1
  rcases hbody_call_step (vs := [.ptr objBlk 0]) hbm1
      (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨_, _, _, hcallRd, _, _⟩ | ⟨out, hcallRd, hbo1⟩
  · obtain ⟨hretRd, _, _⟩ := returnData_sound (P := P) (regionLen := regionLen) (creations := creations)
      (evmRef := evmRef) (rest := []) hrdOk hrel he hfit hwr hlenLt hobj hwr0 hwr1 hld0 hld1 hcSl
      (fun _ h => by cases h) hcallRd
    cases hretRd
  · subst hbo1
    have hoEq : o = .halt out := hres1; subst hoEq
    obtain ⟨hoU, hExRd, hweq⟩ := returnData_sound (P := P) (regionLen := regionLen) (creations := creations)
      (evmRef := evmRef) (rest := { fr0 with work := [], pending := some ⟨.define vRd, #[]⟩ } :: rest)
      hrdOk hrel he hfit hwr hlenLt hobj hwr0 hwr1 hld0 hld1 hcSl hq' hcallRd
    obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exit hat0 hargsN hrdBodySome hExRd
    exact ⟨hoU, .inr ⟨fr0, s, w, m, sm, wm, hent0, hstEx, hExit⟩, hweq⟩

end Fe.Link2.DynString
