import Fe.Sonatina.Stage3.Steps.ObjLowerCtx
import Fe.Sonatina.Cfg.ObjPoisonHStep

/-!
# The statements the pass leaves (`s3/enumtier`, step 3)

A statement that names no reference and no enum has the same step in the output's context as in the input's: the two struct
tables agree on its types (`ObjLowerCtx`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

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

end Fe.Sonatina.Stage3.Place.ObjLower
