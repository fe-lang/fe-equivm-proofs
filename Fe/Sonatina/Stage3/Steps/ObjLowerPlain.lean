import Fe.Sonatina.Stage3.Steps.ObjLowerCtx
import Fe.Sonatina.Cfg.ObjPoisonHStep

/-!
# The statements the pass leaves (`s3/enumtier`, step 3)

A statement that names no reference and no enum has the same step in the output's context as in the input's: the two struct
tables agree on its types (`ObjLowerCtx`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg (ops_domAt)

/-- A type of a kept statement: live, with no enum, and not changed by the lowering. -/
structure PlainTy (c : H.Ctx) (em : EnumMap) (dead : List String) (T : Ty) : Prop where
  live : Ty.live c.structs em dead sizeFuel T = true
  enumFree : Ty.enumFree c.structs sizeFuel T = true
  lt : lowerTyE em T = T

theorem stepInst_mload_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {ty : Ty} (hp : PlainTy c em dead ty) (I : ExecutionEnv)
    (env : HEnv) (st : H.State) (a : Operand) :
    H.stepInst c' I env st (.base (.mload a ty)) = H.stepInst c I env st (.base (.mload a ty)) := by
  have hs := sizeOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hh := hType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hz := zeroOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  rw [hp.lt] at hs hh hz
  have hld : ∀ b o, st.loadTy c'.structs b sizeFuel o ty = st.loadTy c.structs b sizeFuel o ty := fun b o => by
    have := loadTy_lt_eq hT st b sizeFuel o ty hp.live hp.enumFree
    rwa [hp.lt] at this
  simp only [H.stepInst, hs, hh, hz, hld]

theorem stepInst_mstore_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {ty : Ty} (hp : PlainTy c em dead ty) (I : ExecutionEnv)
    (env : HEnv) (st : H.State) (a v : Operand) :
    H.stepInst c' I env st (.base (.mstore a v ty)) = H.stepInst c I env st (.base (.mstore a v ty)) := by
  have hs := sizeOf_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hh := hType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hf := fun y => fitsIn_lowerTyE hT sizeFuel ty y hp.live hp.enumFree
  rw [hp.lt] at hs hh hf
  simp only [H.stepInst, hs, hh, hf]

/-- The base instructions that name no enum and no reference step alike in the two contexts. -/
theorem stepInst_base_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (hsym : c'.symbol = c.symbol) (i : Inst)
    (hty : ∀ T ∈ i.tys, PlainTy c em dead T) (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    H.stepInst c' I env st (.base i) = H.stepInst c I env st (.base i) := by
  cases i <;> first | rfl | skip
  case mload a ty => exact stepInst_mload_transfer hT (hty ty (by simp [Inst.tys])) I env st a
  case mstore a v ty => exact stepInst_mstore_transfer hT (hty ty (by simp [Inst.tys])) I env st a v
  case symAddr s => simp [H.stepInst, hsym]
  case symSize s => simp [H.stepInst, hsym]

/-! ## Kept statements -/

theorem Inst.mapTy_id' {em : EnumMap} {i : Inst} (h : ∀ T ∈ i.tys, lowerTyE em T = T) : i.mapTy (lowerTyE em) = i := by
  cases i <;> simp_all [Inst.mapTy, Inst.tys]

theorem AggArg.mapTy_id' {em : EnumMap} {a : AggArg} (h : ∀ T, a = .zero T → lowerTyE em T = T) :
    a.mapTy (lowerTyE em) = a := by
  cases a with
  | op o => rfl
  | zero T => simp [AggArg.mapTy, h T rfl]

theorem HInst.mapTy_id' {em : EnumMap} {i : HInst} (h : ∀ T ∈ i.tys, lowerTyE em T = T) :
    i.mapTy (lowerTyE em) = i := by
  cases i with
  | base i => simp only [HInst.mapTy, HInst.base.injEq]; exact Inst.mapTy_id' (by simpa [HInst.tys] using h)
  | aggMake ty args =>
    simp only [HInst.tys, List.mem_cons, forall_eq_or_imp] at h
    have hargs : args.map (AggArg.mapTy (lowerTyE em)) = args := by
      conv_rhs => rw [← List.map_id args]
      refine List.map_congr_left fun a ha => ?_
      exact AggArg.mapTy_id' (fun T hT => h.2 T (List.mem_filterMap.mpr ⟨a, ha, by rw [hT]⟩))
    simp only [HInst.mapTy, hargs, h.1]
  | _ => simp_all [HInst.mapTy, HInst.tys]

theorem AggArg.mapTy_mapOp' (g : Ty → Ty) (h : Operand → Operand) (a : AggArg) :
    (a.mapOp h).mapTy g = (a.mapTy g).mapOp h := by
  cases a <;> rfl

theorem HInst.mapTy_mapOps' (g : Ty → Ty) (h : Operand → Operand) (i : HInst) :
    (i.mapOps h).mapTy g = (i.mapTy g).mapOps h := by
  cases i with
  | base i => cases i <;> rfl
  | aggMake ty args =>
    simp only [HInst.mapOps, HInst.mapTy, HInst.aggMake.injEq, true_and, List.map_map]
    exact List.map_congr_left fun a _ => AggArg.mapTy_mapOp' g h a
  | _ => rfl

theorem HInst.mapOps_ne_call' {g : Operand → Operand} {i : HInst}
    (h : ∀ n as, i ≠ .base (.call n as)) : ∀ n as, i.mapOps g ≠ .base (.call n as) := by
  intro n as hh
  cases i with
  | base i => cases i <;> simp_all [HInst.mapOps, Inst.mapOps]
  | _ => simp [HInst.mapOps] at hh

/-- The kinds of instruction whose step does not read the struct table in a way the transfer needs to look into. -/
def _root_.Fe.Sonatina.H.HInst.CtxFree : HInst → Prop
  | .base _ | .mloadBytes .. | .truncNuw .. | .extractConst .. | .divOvf .. | .bswap .. => True
  | _ => False

theorem stepInst_transfer_free {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (hsym : c'.symbol = c.symbol) {i : HInst} (hk : i.CtxFree)
    (hty : ∀ T ∈ i.tys, PlainTy c em dead T) (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    H.stepInst c' I env st i = H.stepInst c I env st i := by
  cases i <;> first | rfl | exact (hk : False).elim | skip
  case base j => exact stepInst_base_transfer hT hsym j (by simpa [HInst.tys] using hty) I env st

theorem hstep_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (hsym : c'.symbol = c.symbol) {I : ExecutionEnv} {env : HEnv}
    {st : H.State} {s : HStmt} {r : SRes H.Val H.State H.Outcome} (hk : s.inst.CtxFree)
    (hty : ∀ T ∈ s.inst.tys, PlainTy c em dead T) (h : HStep c' I env st s r) : HStep c I env st s r := by
  cases h with
  | ok hi => exact .ok ((stepInst_transfer_free hT hsym hk hty I env st).symm.trans hi)
  | exit hi => exact .exit ((stepInst_transfer_free hT hsym hk hty I env st).symm.trans hi)
  | ub hi => exact .ub ((stepInst_transfer_free hT hsym hk hty I env st).symm.trans hi)
  | @alloca _ ty _ _ _ hs hn ha hf =>
    have hp := hty ty (by rw [hs]; simp [HInst.tys, Inst.tys])
    have := sizeOf_lt_eq hT sizeFuel _ hp.live hp.enumFree
    rw [hp.lt] at this
    exact .alloca hs (by rw [← this]; exact hn) ha hf
  | objAlloc hs => rw [hs] at hk; exact (hk : False).elim
  | malloc hs hv hsc hbud ha hf => exact .malloc hs hv hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted hs hv hsc hbud

theorem VTs_refl_plain {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (ds : List (Nat × Ty)) (vs : List H.Val), (∀ d ∈ ds, PlainTy c em dead d.2) → ds.length = vs.length →
      (∀ z ∈ (ds.map (lowerDst em)).zip vs, z.2.fitsIn c'.structs z.1.2 = true) → VTs c' c em les ds vs vs
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | d :: ds, v :: vs, hp, hl, hf => by
    have hpd := hp d (List.mem_cons_self ..)
    have hfd : v.fitsIn c'.structs (lowerTyE em d.2) = true := hf (lowerDst em d, v) (by simp)
    rw [fitsIn_lowerTyE hT sizeFuel d.2 v hpd.live hpd.enumFree] at hfd
    exact .cons (VT_refl sizeFuel d.2 v hpd.enumFree hfd)
      (VTs_refl_plain hT ds vs (fun d' hd' => hp d' (List.mem_cons_of_mem _ hd')) (by simpa using hl)
        (fun z hz => hf z (by
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
          exact Or.inr hz)))

theorem isObj_false' {i : HInst} (h : HInst.isObj i = false) :
    (∀ ty, i ≠ .objAlloc ty) ∧ (∀ ty o, i ≠ .objLoad ty o) ∧ (∀ ty o, i ≠ .objMaterializeStack ty o) ∧
      (∀ n o, i ≠ .enumGetTag n o) ∧ (∀ n o v, i ≠ .enumAssertVariantRef n o v) ∧ (∀ ty o v, i ≠ .objStoreV ty o v) := by
  cases i <;> simp_all [HInst.isObj]

/-- A kept statement of a kind the transfer covers: the output's step is matched by the input's. -/
theorem stepSim_plain {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (hsym : c'.symbol = c.symbol) {I : ExecutionEnv}
    {env' env : HEnv} {st' st : H.State} {s : HStmt} {g : Operand → Operand} (hk : s.inst.CtxFree)
    (hty : ∀ T ∈ s.inst.tys, PlainTy c em dead T) (hdp : ∀ d ∈ s.dsts, PlainTy c em dead d.2)
    (hag : ∀ o ∈ s.inst.ops, H.evalOp env' (g o) = H.evalOp env o) (hno : HInst.isObj s.inst = false)
    (hS : StP st' st) : StepSim c' c em les I env' env st' st s (s.mapOps g) := by
  intro r' h
  obtain ⟨hna, hnl, -, hnt, hnv, hns⟩ := isObj_false' hno
  obtain ⟨r, hst, hrel⟩ := hstep_P hS hna hnl hnt hnv hns (hstep_transfer hT hsym hk hty (hstep_mapOps hag h))
  cases r with
  | halt x =>
    cases x with
    | ub => exact .inl ⟨.ub, Or.inl rfl, hst⟩
    | _ =>
      cases r' with
      | ok _ _ => exact hrel.elim
      | halt x' =>
        have h2 : _ = x' := hrel
        subst h2
        exact .inr ⟨.halt _, hst, rfl⟩
  | ok vs st1 =>
    cases r' with
    | halt _ => exact hrel.elim
    | ok vs' st1' =>
      obtain ⟨rfl, hS1⟩ := hrel
      exact .inr ⟨.ok vs st1, hst, fun hl hf => VTs_refl_plain hT s.dsts _ hdp hl.symm hf, hS1⟩

theorem lowerStmt_plain {em : EnumMap} {ren : List (Nat × Nat)} {c : H.Ctx} {dead : List String} {s : HStmt}
    (hty : ∀ T ∈ s.inst.tys, PlainTy c em dead T) (hdp : ∀ d ∈ s.dsts, PlainTy c em dead d.2) :
    lowerStmt em ren s = s.mapOps (renOp (S11a.renId ren)) := by
  have hdd : s.dsts.map (lowerDst em) = s.dsts := by
    conv_rhs => rw [← List.map_id s.dsts]
    exact List.map_congr_left fun d hd => by simp [lowerDst, (hdp d hd).lt]
  have hid : s.inst.mapTy (lowerTyE em) = s.inst := HInst.mapTy_id' fun T hT => (hty T hT).lt
  simp only [lowerStmt, HStmt.mapOps, HInst.mapTy_mapOps', hid, hdd]

/-- A kept statement the transfer covers. -/
theorem win_plain_free {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} {rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hno : HInst.isObj s.inst = false) (hnc : ∀ g as, s.inst ≠ .base (.call g as)) (hkf : s.inst.CtxFree)
    (hty : ∀ T ∈ s.inst.tys, PlainTy c tb.em tb.dead T) (hdp : ∀ d ∈ s.dsts, PlainTy c tb.em tb.dead d.2)
    (hag : ∀ o ∈ s.inst.ops, H.evalOp env' ((mkCx tb f f').rn o) = H.evalOp env o)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (lowerStmt tb.em (mkCx tb f f').ren s :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  have hlow := lowerStmt_plain (em := tb.em) (ren := (mkCx tb f f').ren) hty hdp
  have hdd : s.dsts.map (lowerDst tb.em) = s.dsts := by
    conv_rhs => rw [← List.map_id s.dsts]
    exact List.map_congr_left fun d hd => by simp [lowerDst, (hdp d hd).lt]
  rw [hlow] at hrun
  have hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true) := by
    intro h; cases hi : s.inst <;> simp_all [HInst.isObj, HInst.isAlias, HInst.isFresh]
  refine win_one T hb hr hs hnk (tier_dsts T hb hs) hE hEF hff (by simp [HStmt.mapOps, hdd])
    (HInst.mapOps_ne_call' hnc) ?_ hrun ?_
  · intro ty o v h
    cases hi : s.inst <;> simp_all [HStmt.mapOps, HInst.mapOps, HInst.isObj]
  · exact stepSim_plain T.hT T.hsym hkf hty hdp hag hno hS

theorem stepInst_select_cases (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (x a b : Operand) :
    (∃ vs, H.stepInst c I env st (.base (.select x a b)) = .ok vs st) ∨
      ∃ w, H.stepInst c I env st (.base (.select x a b)) = .stuck w := by
  simp only [H.stepInst]
  (repeat' split) <;> first | (left; exact ⟨_, rfl⟩) | (right; exact ⟨_, rfl⟩)

/-- `select` of related values: the output's pick is the input's. -/
theorem stepSim_select {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {I : ExecutionEnv}
    {env' env : HEnv} {st' st : H.State} {v : Nat} {D : Ty} {cnd cnd' a a' b b' : Operand}
    {x va va' vb vb' : H.Val} (hx : H.evalOp env cnd = some x) (hx' : H.evalOp env' cnd' = some x)
    (ha : H.evalOp env a = some va) (ha' : H.evalOp env' a' = some va') (hb : H.evalOp env b = some vb)
    (hb' : H.evalOp env' b' = some vb') (hVa : VT c' c em les D va' va) (hVb : VT c' c em les D vb' vb)
    (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, D)], .base (.select cnd a b)⟩
      ⟨[(v, lowerTyE em D)], .base (.select cnd' a' b')⟩ := by
  intro r' h
  have hsa := VT_isScalar hVa
  have hsb := VT_isScalar hVb
  cases h with
  | ok hi =>
    simp only [H.stepInst, hx', ha', hb', hS.word] at hi
    split at hi
    · rename_i hxs
      split at hi
      · rename_i has
        split at hi
        · rename_i hbs
          simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hin : H.stepInst c I env st (.base (.select cnd a b)) =
              .ok [if st.word x != 0 then va else vb] st := by
            simp only [H.stepInst, hx, ha, hb, hxs, if_true]
            rw [hsa] at has; rw [hsb] at hbs
            simp [has, hbs]
          refine .inr ⟨.ok [if st.word x != 0 then va else vb] st, .ok hin, fun _ _ => ?_, hS⟩
          refine .cons ?_ .nil
          by_cases hz : (st.word x != 0) = true
          · simp [hz, hVa]
          · simp [hz, hVb]
        · simp at hi
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_select_cases c' I env' st' cnd' a' b' with ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | ub hi =>
    rcases stepInst_select_cases c' I env' st' cnd' a' b' with ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-- A `select` of two values of one declared type, whose condition is no reference. -/
theorem win_select {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {D : Ty} {cnd a bb : Operand} {rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, D)], .base (.select cnd a bb)⟩)
    (ha : (mkCx tb f f').opTy' a = some D) (hbb : (mkCx tb f f').opTy' bb = some D)
    (hc : (mkCx tb f f').refOp cnd = false)
    (hnf : (mkCx tb f f').noFold (HInst.base (.select cnd a bb)).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C'  env'
      (lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, D)], .base (.select cnd a bb)⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, D)], .base (.select cnd a bb)⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨xc, xc', hxc, hxc', h1, -⟩ := hrel cnd (by simp [HInst.ops, Inst.args])
  obtain ⟨va, va', hva, hva', -, hVa⟩ := hrel a (by simp [HInst.ops, Inst.args])
  obtain ⟨vb, vb', hvb, hvb', -, hVb⟩ := hrel bb (by simp [HInst.ops, Inst.args])
  have hx : xc' = xc := h1 hc
  subst hx
  have hlow : lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, D)], .base (.select cnd a bb)⟩ =
      ⟨[(v, lowerTyE tb.em D)], .base (.select ((mkCx tb f f').rn cnd) ((mkCx tb f f').rn a)
        ((mkCx tb f f').rn bb))⟩ := rfl
  rw [hlow] at hrun
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  exact stepSim_select hxc hxc' hva hva' hvb hvb' (hVa D ha) (hVb D hbb) hS

/-- `extract_value` of an aggregate whose fields are related. -/
theorem stepSim_extract {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {I : ExecutionEnv}
    {env' env : HEnv} {st' st : H.State} {v k : Nat} {F T : Ty} {ftys : List Ty} {a a' : Operand} {va va' : H.Val}
    (hva : H.evalOp env a = some va) (hva' : H.evalOp env' a' = some va') (hVa : VT c' c em les T va' va)
    (hft : T.fieldTys c.structs = some ftys) (hk : ftys[k]? = some F) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, F)], .extractConst a k⟩
      ⟨[(v, lowerTyE em F)], .extractConst a' k⟩ := by
  intro r' h
  cases hVa with
  | agg _ hF hl' hl hrel =>
    rename_i tys fs' fs
    rw [hft] at hF
    obtain rfl := Option.some.inj hF
    have hkl : k < ftys.length := (List.getElem?_eq_some_iff.mp hk).1
    have hx : fs[k]? = some (fs[k]'(by omega)) := List.getElem?_eq_getElem _
    have hx' : fs'[k]? = some (fs'[k]'(by omega)) := List.getElem?_eq_getElem _
    have hin : H.stepInst c I env st (.extractConst a k) = .ok [fs[k]'(by omega)] st := by
      simp [H.stepInst, hva, hx]
    have hout : H.stepInst c' I env' st' (.extractConst a' k) = .ok [fs'[k]'(by omega)] st' := by
      simp [H.stepInst, hva', hx']
    cases h with
    | ok hi =>
      rw [hout] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact .inr ⟨.ok _ st, .ok hin, fun _ _ => .cons (hrel k F _ _ hk hx' hx) .nil, hS⟩
    | exit hi => rw [hout] at hi; cases hi
    | ub hi => rw [hout] at hi; cases hi
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | exhausted hs => cases hs
  | _ => simp [Ty.fieldTys] at hft

/-- An `extract_value` of an aggregate that holds no reference. -/
theorem win_extract {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k n : Nat}
    {blk : HBlock} {v : Nat} {F T0 : Ty} {ftys : List Ty} {a : Operand} {rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨[(v, F)], .extractConst a n⟩)
    (hty : (mkCx tb f f').opTy' a = some T0) (hft : T0.fieldTys (mkCx tb f f').structs = some ftys)
    (hn : ftys[n]? = some F) (hnf : (mkCx tb f f').noFold (HInst.extractConst a n).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, F)], .extractConst a n⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, F)], .extractConst a n⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨va, va', hva, hva', -, hVa⟩ := hrel a (by simp [HInst.ops])
  have hlow : lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, F)], .extractConst a n⟩ =
      ⟨[(v, lowerTyE tb.em F)], .extractConst ((mkCx tb f f').rn a) n⟩ := rfl
  rw [hlow] at hrun
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  exact stepSim_extract hva hva' (hVa T0 hty) (by rw [T.hc]; exact hft) hn hS

theorem gepOffset_ptr_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {P : Ty}
    (hP : PlainTy c em dead P) {w : H.Val → Nat} (hw : ∀ b k, w (.int b k) = k) {env : HEnv} {j₀ : Operand}
    {rest : List Operand} (hpath : cx.pathOk sizeFuel P rest = true) {is : List H.Val}
    (hm : (j₀ :: rest).mapM (H.evalOp env) = some is) :
    gepOffset c'.structs w (.ptr P) is = gepOffset c.structs w (.ptr P) is := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
  obtain ⟨x, hx, xs, hxs, rfl⟩ := hm
  have hs := sizeOf_lt_eq hT sizeFuel P hP.live hP.enumFree
  have ht := gepOffset_lt_eq hT hcx hw sizeFuel le_rfl P rest xs hP.live hP.enumFree hpath hxs
  rw [hP.lt] at hs ht
  simp only [gepOffset, hs, ht]

theorem stepInst_gep_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {baseTy : Ty}
    {base : Operand} {idxs : List Operand}
    (hg : ∀ P j rest, baseTy = .ptr P → idxs = j :: rest → PlainTy c em dead P ∧ cx.pathOk sizeFuel P rest = true)
    (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    H.stepInst c' I env st (.gep baseTy base idxs) = H.stepInst c I env st (.gep baseTy base idxs) := by
  have hw : ∀ b k, st.word (.int b k) = k := fun b k => rfl
  cases baseTy with
  | ptr P =>
    cases idxs with
    | nil => cases hb : H.evalOp env base <;> simp [H.stepInst, hb, gepOffset]
    | cons j rest =>
      obtain ⟨hP, hpath'⟩ := hg P j rest rfl rfl
      cases hm : (j :: rest).mapM (H.evalOp env) with
      | none => simp [H.stepInst, hm]
      | some is =>
        have hgo := gepOffset_ptr_lt_eq hT hcx hP hw hpath' hm
        cases hb : H.evalOp env base <;> simp [H.stepInst, hb, hm, hgo]
  | _ => simp [H.stepInst]

theorem hstep_transfer_gep {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {I : ExecutionEnv}
    {env : HEnv} {st : H.State} {baseTy : Ty} {base : Operand} {idxs : List Operand} {dsts : List (Nat × Ty)}
    {r : SRes H.Val H.State H.Outcome}
    (hg : ∀ P j rest, baseTy = .ptr P → idxs = j :: rest → PlainTy c em dead P ∧ cx.pathOk sizeFuel P rest = true)
    (h : HStep c' I env st ⟨dsts, .gep baseTy base idxs⟩ r) : HStep c I env st ⟨dsts, .gep baseTy base idxs⟩ r := by
  have hsi := stepInst_gep_transfer (base := base) hT hcx hg I env st
  cases h with
  | ok hi => exact .ok (hsi.symm.trans hi)
  | exit hi => exact .exit (hsi.symm.trans hi)
  | ub hi => exact .ub (hsi.symm.trans hi)
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-- A kept `gep`. -/
theorem win_gep {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {dsts : List (Nat × Ty)} {P : Ty} {base : Operand} {idxs : List Operand} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨dsts, .gep (.ptr P) base idxs⟩)
    (hP : PlainTy c tb.em tb.dead P)
    (hpath : ∀ j rest, idxs = j :: rest → (mkCx tb f f').pathOk sizeFuel P rest = true)
    (hdp : ∀ d ∈ dsts, PlainTy c tb.em tb.dead d.2)
    (hag : ∀ o ∈ (HInst.gep (.ptr P) base idxs).ops, H.evalOp env' ((mkCx tb f f').rn o) = H.evalOp env o)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (lowerStmt tb.em (mkCx tb f f').ren ⟨dsts, .gep (.ptr P) base idxs⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .gep (.ptr P) base idxs⟩] rest env st bo := by
  have hty : ∀ T ∈ (HInst.gep (.ptr P) base idxs).tys, PlainTy c tb.em tb.dead T := by
    intro T0 hT0
    simp only [HInst.tys, List.mem_singleton] at hT0
    subst hT0
    exact ⟨by simp [Ty.live], by simp [Ty.enumFree], by simp [lowerTyE, hP.lt]⟩
  have hlow := lowerStmt_plain (em := tb.em) (ren := (mkCx tb f f').ren) (s := ⟨dsts, .gep (.ptr P) base idxs⟩)
    hty hdp
  have hdd : dsts.map (lowerDst tb.em) = dsts := by
    conv_rhs => rw [← List.map_id dsts]
    exact List.map_congr_left fun d hd => by simp [lowerDst, (hdp d hd).lt]
  rw [hlow] at hrun
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff
    (by simp [HStmt.mapOps, hdd]) (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  intro r' h
  have h1 := hstep_mapOps hag h
  have h2 := hstep_transfer_gep T.hT (mkCx_agrees T).structs
    (fun P' j rest' hP' hi' => by
      obtain rfl := Ty.ptr.inj hP'
      exact ⟨hP, hpath j rest' hi'⟩) h1
  obtain ⟨r, hst, hrel⟩ := hstep_P hS (by intro ty h; cases h) (by intro ty o h; cases h) (by intro n o h; cases h)
    (by intro n o v h; cases h) (by intro ty o v h; cases h) h2
  cases r with
  | halt x =>
    cases x with
    | ub => exact .inl ⟨.ub, Or.inl rfl, hst⟩
    | _ =>
      cases r' with
      | ok _ _ => exact hrel.elim
      | halt x' =>
        have h2 : _ = x' := hrel
        subst h2
        exact .inr ⟨.halt _, hst, rfl⟩
  | ok vs st1 =>
    cases r' with
    | halt _ => exact hrel.elim
    | ok vs' st1' =>
      obtain ⟨rfl, hS1⟩ := hrel
      exact .inr ⟨.ok vs st1, hst, fun hl hf => VTs_refl_plain T.hT dsts _ hdp hl.symm (by simpa [hdd] using hf), hS1⟩

/-- The arguments of an `agg.make` the output evaluates are the input's, related at the fields' types. -/
theorem agg_args_back {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {env' env : HEnv}
    {g : Operand → Operand}
    (ops : List Operand)
    (hops : ∀ x ∈ ops, ∀ (F : Ty), cx.opTy' x = some F → ∃ vx vx', H.evalOp env x = some vx ∧
      H.evalOp env' (g x) = some vx' ∧ VT c' c em les F vx' vx) :
    ∀ (args : List AggArg) (ftys : List Ty) (vals' : List H.Val), (∀ x, AggArg.op x ∈ args → x ∈ ops) →
      args.length = ftys.length →
      (∀ p ∈ args.zip ftys, cx.argOk p.2 p.1 = true) → (∀ F ∈ ftys, Ty.live c.structs em dead sizeFuel F = true) →
      (args.map fun a => (a.mapOp g).mapTy (lowerTyE em)).mapM (H.evalAggArg c' env') = some vals' →
      ∃ vals, args.mapM (H.evalAggArg c env) = some vals ∧ vals.length = vals'.length ∧
        ∀ (i : Nat) (F : Ty) (x' x : H.Val), ftys[i]? = some F → vals'[i]? = some x' → vals[i]? = some x →
          VT c' c em les F x' x
  | [], [], vals', _, _, _, _, h => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, fun i F x' x h1 => by simp at h1⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: args, F :: ftys, vals', hsub, hl, hok, hlive, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x', hx', rest', hrest', rfl⟩ := h
    have hok1 : cx.argOk F a = true := hok (a, F) (by simp)
    obtain ⟨vals, hvals, hlen, hrel⟩ := agg_args_back hT hcx ops hops args ftys rest' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (by simpa using hl)
      (fun p hp => hok p (List.mem_cons_of_mem _ hp)) (fun F' hF' => hlive F' (List.mem_cons_of_mem _ hF')) hrest'
    have hFl := hlive F (List.mem_cons_self ..)
    have hhead : ∃ x, H.evalAggArg c env a = some x ∧ VT c' c em les F x' x := by
      cases a with
      | op o =>
        simp only [Cx.argOk, beq_iff_eq] at hok1
        obtain ⟨vx, vx', hvx, hvx', hVT⟩ := hops o (hsub o (by simp)) F hok1
        simp only [AggArg.mapOp, AggArg.mapTy, H.evalAggArg, hvx'] at hx'
        obtain rfl := Option.some.inj hx'
        exact ⟨vx, by simp [H.evalAggArg, hvx], hVT⟩
      | zero t =>
        simp only [Cx.argOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok1
        obtain ⟨⟨rfl, hen⟩, hrf⟩ := hok1
        rw [hcx] at hen hrf
        have hef := Ty.enumFree_of_hasEnum c.structs sizeFuel t hen
        simp only [AggArg.mapOp, AggArg.mapTy, H.evalAggArg] at hx'
        have hnv : Ty.value (lowerTyE em t) = false ∧ Ty.isObjRef (lowerTyE em t) = false := by
          by_contra hc
          simp only [not_and_or] at hc
          rcases hc with hc | hc
          · simp [Bool.not_eq_false] at hc
            simp [hc] at hx'
          · simp [Bool.not_eq_false] at hc
            simp [hc] at hx'
        have hvt : Ty.value t = false := by
          by_contra hc
          have := Ty.value_lowerTyE (em := em) (by simpa using hc)
          rw [hnv.1] at this; cases this
        have hot : Ty.isObjRef t = false := by
          cases t <;> simp_all [Ty.isObjRef, hasRef]
        simp only [hnv.1, hnv.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hx'
        rw [zeroOf_lt_eq hT sizeFuel t hFl hef] at hx'
        refine ⟨x', by simp [H.evalAggArg, hvt, hot, hx'], ?_⟩
        exact VT_refl sizeFuel t x' hef (Val.zeroOf_fitsIn c.structs sizeFuel t x' hx')
    obtain ⟨x, hx, hVT⟩ := hhead
    refine ⟨x :: vals, by simp [List.mapM_cons, hx, hvals], by simp [hlen], fun i F' x1 x2 hF hx1 hx2 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hF hx1 hx2
      subst hF; subst hx1; subst hx2; exact hVT
    | succ i => exact hrel i F' x1 x2 (by simpa using hF) (by simpa using hx1) (by simpa using hx2)

theorem aggMake_ok_fits {c' : H.Ctx} {I : ExecutionEnv} {env' : HEnv} {st' : H.State} {T' : Ty} {args' : List AggArg}
    {vals' : List H.Val} (hm : args'.mapM (H.evalAggArg c' env') = some vals') {vs : List H.Val} {st₁ : H.State}
    (hi : H.stepInst c' I env' st' (.aggMake T' args') = .ok vs st₁) :
    (H.Val.agg vals').fitsIn c'.structs T' = true ∧ vs = [.agg vals'] ∧ st₁ = st' := by
  simp only [H.stepInst, hm] at hi
  split at hi
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [IRes.ok.injEq] at hi
    exact ⟨hc.2, hi.1.symm, hi.2.symm⟩
  · split at hi
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [IRes.ok.injEq] at hi
      exact ⟨hc.2, hi.1.symm, hi.2.symm⟩
    · cases hi

/-- `agg.make` of an aggregate with no reference: the output makes the lowered aggregate from the lowered arguments. -/
theorem stepSim_aggMake {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {I : ExecutionEnv}
    {env' env : HEnv} {st' st : H.State} {v : Nat} {T : Ty} {ftys : List Ty} {args : List AggArg}
    {g : Operand → Operand} (hF : T.fieldTys c.structs = some ftys)
    (hl : Ty.live c.structs em dead sizeFuel T = true) (hvt : Ty.vType c.structs sizeFuel T = true)
    (hlen : args.length = ftys.length) (hok : ∀ p ∈ args.zip ftys, cx.argOk p.2 p.1 = true)
    (ops : List Operand) (hsub : ∀ x, AggArg.op x ∈ args → x ∈ ops)
    (hops : ∀ x ∈ ops, ∀ (F : Ty), cx.opTy' x = some F → ∃ vx vx', H.evalOp env x = some vx ∧
      H.evalOp env' (g x) = some vx' ∧ VT c' c em les F vx' vx) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, T)], .aggMake T args⟩
      ⟨[(v, lowerTyE em T)], .aggMake (lowerTyE em T) (args.map fun a => (a.mapOp g).mapTy (lowerTyE em))⟩ := by
  intro r' h
  obtain ⟨g0, hg0⟩ : ∃ g0, sizeFuel = g0 + 1 := ⟨sizeFuel - 1, by simp [sizeFuel]⟩
  have hl' := hl
  rw [hg0] at hl'
  have hlive : ∀ F ∈ ftys, Ty.live c.structs em dead sizeFuel F = true := fun F hF' =>
    live_mono g0 F sizeFuel (by omega) (Ty.live_children hF hl' F hF')
  have hFt := lower_fieldTys hT hF hl'
  cases h with
  | ok hi =>
    cases hm : (args.map fun a => (a.mapOp g).mapTy (lowerTyE em)).mapM (H.evalAggArg c' env') with
    | none => simp [H.stepInst, hm] at hi
    | some vals' =>
      obtain ⟨hfit', rfl, rfl⟩ := aggMake_ok_fits hm hi
      obtain ⟨vals, hvals, hlenv, hrel⟩ := agg_args_back hT hcx ops hops args ftys vals' hsub hlen hok hlive hm
      have hf' := hfit'
      rw [H.Val.fitsIn_agg_of_fieldTys hFt] at hf'
      obtain ⟨hl1, -⟩ := fitsEach_getElem hf'
      have hl1' : ftys.length = vals'.length := by simpa using hl1
      have hVT : VT c' c em les T (.agg vals') (.agg vals) :=
        .agg T hF (by omega) (by omega) hrel
      have hfit := fitsIn_of_VT hT hVT sizeFuel hl hfit'
      have hin : H.stepInst c I env st (.aggMake T args) = .ok [.agg vals] st := by
        simp only [H.stepInst, hvals]
        by_cases hh : Ty.hType c.structs sizeFuel T = true
        · simp [hh, hfit]
        · simp [hh, hvt, hfit]
      exact .inr ⟨.ok [.agg vals] st, .ok hin, fun _ _ => .cons hVT .nil, hS⟩
  | exit hi =>
    cases hm : (args.map fun a => (a.mapOp g).mapTy (lowerTyE em)).mapM (H.evalAggArg c' env') with
    | none => simp [H.stepInst, hm] at hi
    | some vals' =>
      simp only [H.stepInst, hm] at hi
      split at hi <;> (try split at hi) <;> simp at hi
  | ub hi =>
    cases hm : (args.map fun a => (a.mapOp g).mapTy (lowerTyE em)).mapM (H.evalAggArg c' env') with
    | none => simp [H.stepInst, hm] at hi
    | some vals' =>
      simp only [H.stepInst, hm] at hi
      split at hi <;> (try split at hi) <;> simp at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-- An `agg.make` of a struct or an array with no reference. -/
theorem win_aggMake {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {T0 : Ty} {ftys : List Ty} {args : List AggArg} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨[(v, T0)], .aggMake T0 args⟩)
    (hF : T0.fieldTys (mkCx tb f f').structs = some ftys) (hvt : Ty.vType (mkCx tb f f').structs sizeFuel T0 = true)
    (hok : (mkCx tb f f').argsOk args ftys = true)
    (hnf : (mkCx tb f f').noFold (HInst.aggMake T0 args).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, T0)], .aggMake T0 args⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, T0)], .aggMake T0 args⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  have hlive : Ty.live c.structs tb.em tb.dead sizeFuel T0 = true :=
    live_of_tierTy (tier_dsts T hb hs (v, T0) (by simp))
  simp only [Cx.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have hlow : lowerStmt tb.em (mkCx tb f f').ren ⟨[(v, T0)], .aggMake T0 args⟩ =
      ⟨[(v, lowerTyE tb.em T0)], .aggMake (lowerTyE tb.em T0)
        (args.map fun a => (a.mapOp (mkCx tb f f').rn).mapTy (lowerTyE tb.em))⟩ := by
    simp [lowerStmt, lowerDst, HInst.mapOps, HInst.mapTy, List.map_map, Function.comp]
    exact fun a _ => rfl
  rw [hlow] at hrun
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  refine stepSim_aggMake T.hT (cx := mkCx tb f f') hag.structs (by rw [T.hc]; exact hF) hlive
    (by rw [T.hc]; exact hvt) hok.1 hok.2 (args.filterMap AggArg.operand?) ?_ ?_ hS
  · intro x hx
    exact List.mem_filterMap.mpr ⟨.op x, hx, rfl⟩
  · intro x hx F hF'
    obtain ⟨vx, vx', hvx, hvx', -, hV⟩ := hrel x (by simpa [HInst.ops] using hx)
    exact ⟨vx, vx', hvx, hvx', hV F hF'⟩

theorem evalAggArg_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (env : HEnv) :
    ∀ (args : List AggArg), (∀ t, AggArg.zero t ∈ args → PlainTy c em dead t) →
      args.mapM (H.evalAggArg c' env) = args.mapM (H.evalAggArg c env)
  | [], _ => rfl
  | a :: args, h => by
    have ha : H.evalAggArg c' env a = H.evalAggArg c env a := by
      cases a with
      | op o => rfl
      | zero t =>
        have hp := h t (by simp)
        have hz := zeroOf_lt_eq hT sizeFuel t hp.live hp.enumFree
        rw [hp.lt] at hz
        simp only [H.evalAggArg, hz]
    simp only [List.mapM_cons, ha, evalAggArg_transfer hT env args fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem stepInst_aggMake_transfer {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {ty : Ty} {args : List AggArg}
    (hty : ∀ T ∈ (HInst.aggMake ty args).tys, PlainTy c em dead T) (I : ExecutionEnv) (env : HEnv)
    (st : H.State) :
    H.stepInst c' I env st (.aggMake ty args) = H.stepInst c I env st (.aggMake ty args) := by
  have hp := hty ty (by simp [HInst.tys])
  have hargs := evalAggArg_transfer hT env args fun t ht => hty t (by
    simp only [HInst.tys, List.mem_cons]
    exact Or.inr (List.mem_filterMap.mpr ⟨.zero t, ht, rfl⟩))
  have hh := hType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  have hf := fun y => fitsIn_lowerTyE hT sizeFuel ty y hp.live hp.enumFree
  have hv := vType_lt_eq hT sizeFuel ty hp.live hp.enumFree
  rw [hp.lt] at hh hf hv
  simp only [H.stepInst, hargs, hh, hf, hv]

/-- A step of the output of a kept statement is the input's, once the instruction steps alike in the two contexts. -/
theorem hstep_transfer' {c' c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {r : SRes H.Val H.State H.Outcome} (hsi : H.stepInst c' I env st s.inst = H.stepInst c I env st s.inst)
    (hal : ∀ ty, s.inst = .base (.alloca ty) → ∀ n, H.sizeOf c'.structs sizeFuel ty = some n →
      H.sizeOf c.structs sizeFuel ty = some n)
    (hobj : ∀ ty, s.inst ≠ .objAlloc ty) (h : HStep c' I env st s r) : HStep c I env st s r := by
  cases h with
  | ok hi => exact .ok (hsi.symm.trans hi)
  | exit hi => exact .exit (hsi.symm.trans hi)
  | ub hi => exact .ub (hsi.symm.trans hi)
  | @alloca _ ty _ _ _ hs hn ha hf => exact .alloca hs (hal ty hs _ hn) ha hf
  | objAlloc hs => exact absurd hs (hobj _)
  | malloc hs hv hsc hbud ha hf => exact .malloc hs hv hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted hs hv hsc hbud

/-- A kept statement whose instruction steps alike in the two contexts (`htr`), with no object instruction. -/
theorem win_plain_gen {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} {rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hno : HInst.isObj s.inst = false) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (htr : ∀ (env : HEnv) (st : H.State), H.stepInst c' I env st s.inst = H.stepInst c I env st s.inst)
    (hal : ∀ ty, s.inst = .base (.alloca ty) → ∀ n, H.sizeOf c'.structs sizeFuel ty = some n →
      H.sizeOf c.structs sizeFuel ty = some n)
    (hty : ∀ T ∈ s.inst.tys, PlainTy c tb.em tb.dead T) (hdp : ∀ d ∈ s.dsts, PlainTy c tb.em tb.dead d.2)
    (hag : ∀ o ∈ s.inst.ops, H.evalOp env' ((mkCx tb f f').rn o) = H.evalOp env o)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (lowerStmt tb.em (mkCx tb f f').ren s :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  have hlow := lowerStmt_plain (em := tb.em) (ren := (mkCx tb f f').ren) hty hdp
  have hdd : s.dsts.map (lowerDst tb.em) = s.dsts := by
    conv_rhs => rw [← List.map_id s.dsts]
    exact List.map_congr_left fun d hd => by simp [lowerDst, (hdp d hd).lt]
  rw [hlow] at hrun
  have hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true) := by
    intro h; cases hi : s.inst <;> simp_all [HInst.isObj, HInst.isAlias, HInst.isFresh]
  refine win_one T hb hr hs hnk (tier_dsts T hb hs) hE hEF hff (by simp [HStmt.mapOps, hdd])
    (HInst.mapOps_ne_call' hnc) ?_ hrun ?_
  · intro ty o v h
    cases hi : s.inst <;> simp_all [HStmt.mapOps, HInst.mapOps, HInst.isObj]
  · intro r' h
    obtain ⟨hna, hnl, -, hnt, hnv, hns⟩ := isObj_false' hno
    obtain ⟨r, hst, hrel⟩ := hstep_P hS hna hnl hnt hnv hns
      (hstep_transfer' (htr env st') hal hna (hstep_mapOps hag h))
    cases r with
    | halt x =>
      cases x with
      | ub => exact .inl ⟨.ub, Or.inl rfl, hst⟩
      | _ =>
        cases r' with
        | ok _ _ => exact hrel.elim
        | halt x' =>
          have h2 : _ = x' := hrel
          subst h2
          exact .inr ⟨.halt _, hst, rfl⟩
    | ok vs st1 =>
      cases r' with
      | halt _ => exact hrel.elim
      | ok vs' st1' =>
        obtain ⟨rfl, hS1⟩ := hrel
        exact .inr ⟨.ok vs st1, hst, fun hl hf => VTs_refl_plain T.hT s.dsts _ hdp hl.symm hf, hS1⟩

/-- A type that names no reference and no enum, and is live, is plain. -/
theorem plainTy_of_refTy {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {ty : Ty}
    (hl : Ty.live c.structs tb.em tb.dead sizeFuel ty = true) (hr : (mkCx tb f f').refTy ty = false) :
    PlainTy c tb.em tb.dead ty := by
  simp only [Cx.refTy, Bool.or_eq_false_iff] at hr
  have hr1 : hasRef c.structs sizeFuel ty = false := by rw [T.hc]; exact hr.1
  have hr2 : mentionsEnum c.structs sizeFuel ty = false := by rw [T.hc]; exact hr.2
  exact ⟨hl, Ty.enumFree_of_hasEnum c.structs sizeFuel ty (hasEnum_of_mentionsEnum c.structs sizeFuel ty hr2),
    lowerTyE_of_mentions sizeFuel ty (mentionsRef_of_hasRef c.structs sizeFuel ty hr1) hr2⟩

/-- The pointee of a pointer type that names no reference and no enum, and is live, is plain. -/
theorem plainTy_of_ptr {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {P : Ty}
    (hl : Ty.live c.structs tb.em tb.dead sizeFuel P = true) (hr : (mkCx tb f f').refTy (.ptr P) = false) :
    PlainTy c tb.em tb.dead P := by
  simp only [Cx.refTy, Bool.or_eq_false_iff] at hr
  obtain ⟨g0, hg0⟩ : ∃ g0, sizeFuel = g0 + 1 := ⟨sizeFuel - 1, by simp [sizeFuel]⟩
  have hr1 : mentionsRef P = false := by simpa [hasRef] using hr.1
  have hr2 : mentionsEnum c.structs g0 P = false := by
    have h3 : mentionsEnum tb.structs (g0 + 1) (.ptr P) = false := by rw [← hg0]; exact hr.2
    rw [T.hc]
    simpa [mentionsEnum] using h3
  exact ⟨hl, enumFree_mono g0 P sizeFuel (by omega)
    (Ty.enumFree_of_hasEnum c.structs g0 P (hasEnum_of_mentionsEnum c.structs g0 P hr2)),
    lowerTyE_of_mentions g0 P hr1 hr2⟩

theorem live_of_liveTy {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {ty : Ty}
    (hl : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel ty = true) :
    Ty.live c.structs tb.em tb.dead sizeFuel ty = true := by
  rw [T.hc, ← liveTy_eq]; exact hl

/-- A kept statement: one the checker does not look into (its types are plain), or a `select`, an `agg.make` or an
    `extract_value` it accepts. -/
theorem winSim_plain {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} {rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hno : HInst.isObj s.inst = false) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (hinv : (mkCx tb f f').needsCheck s = true → (mkCx tb f f').refStmtOk s = .ok ())
    (hlive : (mkCx tb f f').needsCheck s = false → ∀ T ∈ s.inst.tys,
      liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel T = true)
    (hgep : ∀ P base i rest', s.inst = .gep (.ptr P) base (i :: rest') →
      liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel P = true ∧
        (mkCx tb f f').pathOk sizeFuel P rest' = true)
    (hnconst : ∀ ty g, s.inst ≠ .constRef ty g) (hnconst2 : ∀ ty o i, s.inst ≠ .constProj ty o i)
    (hnconst3 : ∀ ty o i, s.inst ≠ .constIndex ty o i) (hnconst4 : ∀ ty o, s.inst ≠ .constLoad ty o)
    (hnf : (mkCx tb f f').noFold s.inst.ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (lowerStmt tb.em (mkCx tb f f').ren s :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  have hag := mkCx_agrees T
  by_cases hnc' : (mkCx tb f f').needsCheck s = true
  · have hok := hinv hnc'
    obtain ⟨dsts, inst⟩ := s
    rcases refStmtOk_shape hok with ⟨g, as, hsd, -⟩ | ⟨cnd, a, bb, D, v, hsd, hdsts, ha, hbb, hc⟩ |
      ⟨T0, args, v, ftys, hsd, hdsts, hF, hrf, hvt, hok', -⟩ | ⟨a, n, v, F, T0, ftys, hsd, hdsts, hty, hft, hrf, hn⟩
    · exact absurd hsd (hnc g as)
    · simp only at hsd hdsts
      subst hsd; subst hdsts
      exact win_select T hb hr hs ha hbb hc hnf hE hEF hpi hff hS hrun
    · simp only at hsd hdsts
      subst hsd; subst hdsts
      exact win_aggMake T hb hr hs hF hvt hok' hnf hE hEF hpi hff hS hrun
    · simp only at hsd hdsts
      subst hsd; subst hdsts
      exact win_extract T hb hr hs hty hft hn hnf hE hEF hpi hff hS hrun
  · have hnc0 : (mkCx tb f f').needsCheck s = false := by simpa using hnc'
    have hinv0 : (mkCx tb f f').involved s = false := by
      simp only [Cx.needsCheck, Bool.or_eq_false_iff] at hnc0; exact hnc0.1
    obtain ⟨hdr, hopr, htyr⟩ := involved_false hinv0
    have hlv := hlive hnc0
    have hty : ∀ T0 ∈ s.inst.tys, PlainTy c tb.em tb.dead T0 := fun T0 hT0 =>
      plainTy_of_refTy T (live_of_liveTy T (hlv T0 hT0)) (htyr T0 hT0)
    have hdp : ∀ d ∈ s.dsts, PlainTy c tb.em tb.dead d.2 := fun d hd =>
      plainTy_of_refTy T (live_of_tierTy (tier_dsts T hb hs d hd)) (hdr d hd)
    have hag' : ∀ o ∈ s.inst.ops, H.evalOp env' ((mkCx tb f f').rn o) = H.evalOp env o := by
      intro o ho
      obtain ⟨vx, vx', hvx, hvx', h1, -⟩ := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi o ho
      rw [Cx.rn, hvx', hvx, h1 (hopr o ho)]
    have hal : ∀ ty, s.inst = .base (.alloca ty) → ∀ n, H.sizeOf c'.structs sizeFuel ty = some n →
        H.sizeOf c.structs sizeFuel ty = some n := by
      intro ty hty' n hn
      have hp := hty ty (by rw [hty']; simp [HInst.tys, Inst.tys])
      have := sizeOf_lt_eq T.hT sizeFuel ty hp.live hp.enumFree
      rw [hp.lt] at this
      rw [← this]; exact hn
    obtain ⟨dsts, inst⟩ := s
    cases inst with
    | base i =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | mloadBytes a l =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | truncNuw a ty =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | extractConst a n =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | divOvf op a b' =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | bswap a =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_transfer_free T.hT T.hsym (by simp [HInst.CtxFree]) hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | aggMake ty args =>
      exact win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_aggMake_transfer T.hT hty I env st)
        hal hty hdp hag' hE hEF hff hS hrun
    | gep baseTy base idxs =>
      refine win_plain_gen T hb hr hs hno hnc (fun env st => stepInst_gep_transfer T.hT hag.structs
        (cx := mkCx tb f f') (fun P j rest' hP hj => ?_) I env st) hal hty hdp hag' hE hEF hff hS hrun
      subst hP; subst hj
      obtain ⟨hl1, hl2⟩ := hgep P base j rest' rfl
      exact ⟨plainTy_of_ptr T (live_of_liveTy T hl1) (htyr _ (by simp [HInst.tys])), hl2⟩
    | constRef ty g => exact absurd rfl (hnconst ty g)
    | constProj ty o i => exact absurd rfl (hnconst2 ty o i)
    | constIndex ty o i => exact absurd rfl (hnconst3 ty o i)
    | constLoad ty o => exact absurd rfl (hnconst4 ty o)
    | _ => simp [HInst.isObj] at hno

/-- A deleted `enum.assert_variant_ref`: the input's reference is the output's, or the input is `ub`. -/
theorem win_enumAssertVariantRef {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {vR vO V : Nat} {E : String} {vss : List (List Ty)} {rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(vR, .objRef (.enum E))], .enumAssertVariantRef E (.var vO) V⟩)
    (hvs : enumVariants (mkCx tb f f').structs E = some vss)
    (hd : (mkCx tb f f').decls.lookup vO = some (.objRef (.enum E)))
    (hren : (mkCx tb f f').ren.lookup vR = some (S11a.renId (mkCx tb f f').ren vO))
    (hnf : (mkCx tb f f').noFold (HInst.enumAssertVariantRef E (.var vO) V).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' rest st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k
      [⟨[(vR, .objRef (.enum E))], .enumAssertVariantRef E (.var vO) V⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  have hD : f.Decl vO (.objRef (.enum E)) := decl_of_lookup (by rw [← hag.decls]; exact hd)
  obtain ⟨val, hval, hfit⟩ := stmt_uses hP hb hr hs hpi (.var vO)
    (by simp [H.HInst.args, H.HInst.skel, Inst.args])
  have hfit' := hfit vO (.objRef (.enum E)) rfl hD
  obtain ⟨tb', vs, htb, -⟩ := enumVariants_spec (by rw [T.hc]; exact hvs : enumVariants c.structs E = some vss)
  have hsc : val.isScalar = true := by
    cases val <;> simp_all [H.Val.fitsIn, H.Val.isScalar, Ty.fieldTys]
  have hx : env[vO]? = some val := hval
  have hbind : H.bindVals c.structs env [(vR, .objRef (.enum E))] [val] = some (env.insert vR val) := by
    refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
    intro z hz
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
    subst hz
    exact hfit'
  cases hr' : st.enumTagAt tb' vs.length val with
  | none =>
    exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub (by simp [H.stepInst, hval, hsc, htb, hr']))⟩
  | some t =>
    by_cases hV : t == V
    · have hst : H.stepInst c I env st (.enumAssertVariantRef E (.var vO) V) = .ok [val] st := by
        simp [H.stepInst, hval, hsc, htb, hr', hV]
      have hE₁ := EnvT.alias (hPre_declUnique hP) hP T.G.renNodup hb hs (hsd := rfl) hren hD
        (ops_domAt hP hb hr hs (.var vO) (by simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl)
        (not_folded_of_noFold hag (Cx.noFold_of_mem hnf (o := .var vO) (by simp [HInst.ops]))) hE hx
        (fun v' h => h)
      exact .inr (.inr ⟨env', env.insert vR val, st, st', fun post o' hex => ExecBodyO.step (.ok hst) hbind hex,
        hE₁, hEF, hS, hff, hrun⟩)
    · exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub (by simp [H.stepInst, hval, hsc, htb, hr', hV]))⟩

end Fe.Sonatina.Stage3.Place.ObjLower
