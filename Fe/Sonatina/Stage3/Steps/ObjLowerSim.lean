import Fe.Sonatina.Stage3.Steps.ObjLowerSpec
import Fe.Sonatina.Stage3.Steps.ObjLowerInv
import Fe.Sonatina.Cfg.ObjFragFit
import Fe.Sonatina.Cfg.ObjPoisonHStep

/-!
# The simulation of the object lowering (`s3/s4d`, `s3/enumtier`)

The relation `objR` (the output in the struct table `structs'`, the input in `structs`; values equal where no
convention relates them, states related by `StP` and `FragFit`, halting outcomes equal) and the conventions `objK` of
the functions of the section, typed by the input's signatures (`VTw` at each parameter and result type).  `body_sim`
runs the output's body against the input's, window by window; `func_sim` is the per-function simulation of
`secRefinesH_of_conv`.

The windows themselves (`Win` and `WinFold`) are the one thing this file does not prove: `WinSim` and `FoldSim` state what
the body simulation takes of one, and `body_sim` takes them as hypotheses (`hW`).  A call, and the statements that
do not stand for a window, are proved here.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

/-! ## The relation and the conventions -/

/-- A value of the output related to the input's at `T`, or the two equal at a type that holds no reference and no
    enum (the case the convention keeps for values the callee has not checked against its type). -/
def VTw (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (T : Ty) (v' v : H.Val) : Prop :=
  VT c' c em les T v' v ∨ (Ty.plain c.structs sizeFuel T = true ∧ v' = v)

/-- Values related at each type of the list. -/
inductive VTl (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) : List Ty → List H.Val → List H.Val → Prop
  | nil : VTl c' c em les [] [] []
  | cons {T : Ty} {Ts : List Ty} {v' v : H.Val} {vs' vs : List H.Val} :
      VTw c' c em les T v' v → VTl c' c em les Ts vs' vs → VTl c' c em les (T :: Ts) (v' :: vs') (v :: vs)

section vtl

variable {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum}

theorem VTs.toVTl {ds : List (Nat × Ty)} {vs' vs : List H.Val} (h : VTs c' c em les ds vs' vs) :
    VTl c' c em les (ds.map (·.2)) vs' vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (.inl h1) ih

theorem VTl.length_eq {Ts : List Ty} {vs' vs : List H.Val} (h : VTl c' c em les Ts vs' vs) :
    vs'.length = Ts.length ∧ vs.length = Ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

theorem VTl.eq_of_plain : ∀ {Ts : List Ty} {vs' vs : List H.Val}, VTl c' c em les Ts vs' vs →
    (∀ T ∈ Ts, Ty.plain c.structs sizeFuel T = true) → vs' = vs
  | _, _, _, .nil, _ => rfl
  | T :: Ts, v' :: vs', v :: vs, .cons h1 h2, hn => by
    have e : v' = v := by
      rcases h1 with h1 | ⟨-, h1⟩
      · exact VT_eq_of_plain sizeFuel T v' v (hn T (List.mem_cons_self ..)) h1
      · exact h1
    rw [e, VTl.eq_of_plain h2 (fun T' hT' => hn T' (List.mem_cons_of_mem _ hT'))]

theorem VTl.refl_plain : ∀ {Ts : List Ty} {vs : List H.Val}, (∀ T ∈ Ts, Ty.plain c.structs sizeFuel T = true) →
    vs.length = Ts.length → VTl c' c em les Ts vs vs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | T :: Ts, v :: vs, hp, h =>
    .cons (.inr ⟨hp T (List.mem_cons_self ..), rfl⟩)
      (VTl.refl_plain (fun T' hT' => hp T' (List.mem_cons_of_mem _ hT')) (by simpa using h))

/-- Values related weakly at the declared types, and fitting the output's lowered types, are related. -/
theorem VTl.strong {dead : List String} (hT : TableOk c.structs c'.structs em dead les) :
    ∀ {ds : List (Nat × Ty)} {vs' vs : List H.Val}, VTl c' c em les (ds.map (·.2)) vs' vs →
      (∀ d ∈ ds, tierTy c.structs em dead d.2 = true) →
      (∀ z ∈ (ds.map (lowerDst em)).zip vs', z.2.fitsIn c'.structs z.1.2 = true) → VTs c' c em les ds vs' vs
  | [], _, _, h, _, _ => by
    simp only [List.map_nil] at h
    cases h
    exact .nil
  | d :: ds, _, _, h, ht, hf => by
    simp only [List.map_cons] at h
    cases h with
    | @cons T Ts v' v vs' vs h1 h2 =>
      refine .cons ?_ (VTl.strong hT h2 (fun d' hd' => ht d' (List.mem_cons_of_mem _ hd'))
        (fun z hz => hf z (by simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hz)))
      rcases h1 with h1 | ⟨hp, heq⟩
      · exact h1
      · have hl := live_of_tierTy (ht d (List.mem_cons_self ..))
        have hfv := hf (lowerDst em d, v') (by simp)
        simp only [lowerDst] at hfv
        rw [fitsIn_lowerTyE hT sizeFuel d.2 v' hl (Ty.enumFree_of_plain _ _ _ hp)] at hfv
        rw [← heq]
        exact VT_refl sizeFuel d.2 v' (Ty.enumFree_of_plain _ _ _ hp) hfv

end vtl

/-- The relation of a pass that changes no value but the cells an enum's inactive words hold: values equal where a
    convention does not say otherwise, the output's state `StP` of the input's and no out-of-range fragment, halting
    outcomes equal. -/
def objR (c' c : H.Ctx) (I : ExecutionEnv) : Rel2 (HLang c' I) (HLang c I) where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ := Eq
  st _ st' st := StP st' st ∧ st'.FragFit
  halt := Eq
  env _ _ _ := True
  val_mono _ h := h

/-- The calling convention of `g`: the arguments and results related at the input's declared types, the states by
    `StP`; a function the section does not have is called with equal arguments. -/
def objK (S : HSection) (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (I : ExecutionEnv) (g : String) :
    Conv (objR c' c I) where
  pre _ cl := (match S.module.func? g with
      | some fg => VTl c' c em les (fg.params.map (·.2)) cl.args' cl.args
      | none => cl.args' = cl.args) ∧ StP cl.st' cl.st ∧ cl.st'.FragFit
  rv _ _ _ r := match S.module.func? g with
    | some fg => VTl c' c em les fg.rets r.vals' r.vals
    | none => r.vals' = r.vals

theorem sigsOf_lookup (S : HSection) (g : String) :
    (sigsOf S).lookup g = (S.module.func? g).map fun f => (f.params.map (·.2), f.rets) := by
  unfold sigsOf HModule.func?
  induction S.module.funcs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases h : f.name = g
    · subst h; simp
    · have h' : ¬ g = f.name := fun hh => h hh.symm
      have e1 : (g == f.name) = false := by simp [h']
      have e2 : (f.name == g) = false := by simp [h]
      simp only [e1, e2]
      exact ih

/-! ## What the checker's acceptance gives a simulation -/

/-- The tables of the checker are the two contexts', the signatures are the section's, and the pair `(f, f')` is
    accepted: all that the simulation of one function takes. -/
structure Setup (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) : Prop where
  G : Good tb f f'
  hT : TableOk c.structs c'.structs tb.em tb.dead tb.les
  hc : c.structs = tb.structs
  hc' : c'.structs = tb.structs'
  hsigs : tb.sigs = sigsOf S
  hC : CallLeConv (objK S c' c tb.em tb.les I) C' C

/-! ## Calls -/

/-- What `callOk` says: the callee is not in the section, and no argument or result holds a reference; or
    it is, with as many arguments as parameters, and the arguments and results have the declared types
    of the callee's, or hold no reference with the callee's types holding none. -/
def CallFacts (cx : Cx) (s : HStmt) (g : String) (args : List Operand) : Prop :=
  (cx.sigs.lookup g = none ∧ (∀ o ∈ args, cx.refOp o = false) ∧ ∀ d ∈ s.dsts, cx.refTy d.2 = false) ∨
  ∃ ps rs, cx.sigs.lookup g = some (ps, rs) ∧ args.length = ps.length ∧
    ((∀ p ∈ args.zip ps, cx.opTy' p.1 = some p.2) ∧ s.dsts.map (·.2) = rs ∨
      (∀ o ∈ args, cx.refOp o = false) ∧ (∀ p ∈ ps, cx.refTy p = false) ∧ (∀ r ∈ rs, cx.refTy r = false) ∧
        ∀ d ∈ s.dsts, cx.refTy d.2 = false)

theorem callOk_spec {cx : Cx} {s : HStmt} {g : String} {args : List Operand}
    (h : cx.callOk s g args = .ok ()) : CallFacts cx s g args := by
  unfold Cx.callOk at h
  rw [lookupN_eq] at h
  rcases hl : cx.sigs.lookup g with _ | ⟨ps, rs⟩
  · rw [hl] at h
    by_cases hc : (args.any cx.refOp || s.dsts.any (cx.refTy ·.2)) = true
    · simp [hc] at h
    · left
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at hc
      exact ⟨hl, fun o ho => by simpa using hc.1 o ho, fun d hd => by simpa using hc.2 d hd⟩
  · rw [hl] at h
    right
    refine ⟨ps, rs, hl, ?_⟩
    by_cases hc : (args.any cx.refOp || s.dsts.any (cx.refTy ·.2) || ps.any cx.refTy || rs.any cx.refTy) = true
    · simp only [hc, if_true] at h
      by_cases hd : (args.length == ps.length && (args.zip ps).all (fun (a, p) => cx.opTy' a == some p) &&
          s.dsts.map (·.2) == rs) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hd
        exact ⟨hd.1.1, Or.inl ⟨fun p hp => by simpa using hd.1.2 p hp, hd.2⟩⟩
      · simp [hd] at h
    · simp only [hc, Bool.false_eq_true, if_false] at h
      by_cases hn : (args.length == ps.length) = true
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at hc
        refine ⟨by simpa using hn, Or.inr ⟨fun o ho => by simpa using hc.1.1.1 o ho,
          fun p hp => by simpa using hc.1.2 p hp, fun r hr => by simpa using hc.2 r hr,
          fun d hd => by simpa using hc.1.1.2 d hd⟩⟩
      · simp [hn] at h

/-! ## Operands -/

/-- The checker's context agrees with the two contexts and the function. -/
theorem mkCx_agrees {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) :
    (mkCx tb f f').Agrees f c' c tb.em tb.les :=
  ⟨T.hc.symm, T.hc'.symm, rfl, rfl, rfl, rfl⟩

/-- Each operand a statement reads is bound in both environments, to related values. -/
theorem stmt_ops_rel {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {cx : Cx} {f : HFunc}
    (hag : cx.Agrees f c' c em les) (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hnf : cx.noFold s.inst.ops = true) {env' env : HEnv} (hE : EnvT c' c em les f cx.ren b k env' env)
    (hpi : PointInv f c.structs b k env) :
    ∀ o ∈ s.inst.ops, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧
      (cx.refOp o = false → v' = v) ∧ ∀ T, cx.opTy' o = some T → VT c' c em les T v' v := by
  intro o ho
  have ho' : o ∈ s.inst.args := by rw [← MemLeg.HInst.ops_eq_args]; exact ho
  obtain ⟨v, hv, -⟩ := stmt_uses hP hb hr hs hpi o ho'
  obtain ⟨v', h1, h2, h3⟩ := hE.eval_op' (hPre_declUnique hP) hag
    (o := o) (fun x hx => ops_domAt hP hb hr hs o ho' x hx) (Cx.noFold_of_mem hnf ho) hv
  exact ⟨v, v', hv, h1, h2, h3⟩

/-- A type that holds no reference and names no enum is plain. -/
theorem plain_of_refTy {cx : Cx} {c : H.Ctx} (hc : cx.structs = c.structs) {T : Ty} (h : cx.refTy T = false) :
    Ty.plain c.structs sizeFuel T = true := by
  simp only [Cx.refTy, Bool.or_eq_false_iff] at h
  rw [hc] at h
  exact Ty.plain_of_hasRef _ _ _ h.1 (hasEnum_of_mentionsEnum _ _ _ h.2)

/-- The arguments of a call, related at the callee's parameter types. -/
theorem argsVTl {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {cx : Cx} {env' env : HEnv}
    {g : Operand → Operand} (hc : cx.structs = c.structs) :
    ∀ (as : List Operand) (ps : List Ty), as.length = ps.length →
      (∀ p ∈ as.zip ps, cx.opTy' p.1 = some p.2 ∨ (cx.refOp p.1 = false ∧ cx.refTy p.2 = false)) →
      (∀ o ∈ as, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (g o) = some v' ∧
        (cx.refOp o = false → v' = v) ∧ ∀ T, cx.opTy' o = some T → VT c' c em les T v' v) →
      ∃ vs vs', as.mapM (H.evalOp env) = some vs ∧ (as.map g).mapM (H.evalOp env') = some vs' ∧
        VTl c' c em les ps vs' vs
  | [], [], _, _, _ => ⟨[], [], rfl, rfl, .nil⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, p :: ps, hl, hz, hrel => by
    obtain ⟨v, v', hv, hv', h1, h2⟩ := hrel a (List.mem_cons_self ..)
    obtain ⟨vs, vs', hvs, hvs', hrest⟩ := argsVTl hc as ps (by simpa using hl)
      (fun q hq => hz q (List.mem_cons_of_mem _ hq)) (fun o ho => hrel o (List.mem_cons_of_mem _ ho))
    refine ⟨v :: vs, v' :: vs', ?_, ?_, .cons ?_ hrest⟩
    · simp [List.mapM_cons, hv, hvs]
    · simp [List.mapM_cons, hv', hvs']
    · rcases hz (a, p) (by simp) with ht | ⟨hr1, hr2⟩
      · exact .inl (h2 p ht)
      · exact .inr ⟨plain_of_refTy hc hr2, h1 hr1⟩

/-! ## Calls -/

/-- What the body simulation takes of a call. -/
def CallRes (c' c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I))
    (em : EnumMap) (les : List LoweredEnum) (f : HFunc) (ren : List (Nat × Nat)) (b k : Nat) (s : HStmt)
    (g : String) (as : List Operand) (rest : List HStmt) (env : HEnv) (st : H.State)
    (bo : (HLang c' I).BO) : Prop :=
  (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ as.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
  (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ as.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
  ∃ (vs rs : List H.Val) (st₁ st₁' : H.State) (env₁ env₁' : HEnv), as.mapM (H.evalOp env) = some vs ∧
    C g vs st (.ret rs st₁) ∧ H.bindVals c.structs env s.dsts rs = some env₁ ∧
    EnvT c' c em les f ren b (k + 1) env₁' env₁ ∧ EnvFit env₁' ∧ StP st₁' st₁ ∧ st₁'.FragFit ∧
    ExecBodyO (HLang c' I) C' env₁' rest st₁' bo

/-- A call of the input and the output's call of the same callee. -/
theorem win_call {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {f f' : HFunc} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock}
    {s : HStmt} {g : String} {as : List Operand} {rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) (hsd : s.inst = .base (.call g as))
    (hnf : (mkCx tb f f').noFold s.inst.ops = true) (hcall : CallFacts (mkCx tb f f') s g as)
    (htier : ∀ d ∈ s.dsts, tierTy c.structs tb.em tb.dead d.2 = true) {env' env : HEnv} {st' st : H.State}
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hst : StP st' st) (hff : st'.FragFit) {bo : (HLang c' I).BO}
    (hrun : ExecBodyO (HLang c' I) C' env' (lowerStmt tb.em (mkCx tb f f').ren s :: rest) st' bo) :
    CallRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k s g as rest env st bo := by
  have hP := T.G.hP
  have hag := mkCx_agrees T
  have hlow : lowerStmt tb.em (mkCx tb f f').ren s =
      ⟨s.dsts.map (lowerDst tb.em), .base (.call g (as.map (renOp (S11a.renId (mkCx tb f f').ren))))⟩ := by
    obtain ⟨d, i⟩ := s
    simp only at hsd
    subst hsd
    rfl
  rw [hlow] at hrun
  obtain ⟨vs', hvs', hres⟩ := ConvTests.execBodyO_call.mp hrun
  have hrel := stmt_ops_rel hag hP hb hr hs hnf hE hpi
  have hops := fun o (ho : o ∈ as) => hrel o (by rw [hsd]; simpa [HInst.ops, Inst.args] using ho)
  have hU := hPre_declUnique hP
  obtain ⟨vs, hvs, hpre, hret⟩ : ∃ vs, as.mapM (H.evalOp env) = some vs ∧
      (objK S c' c tb.em tb.les I g).pre () ⟨vs', st', vs, st⟩ ∧
      ∀ rs' rs : List H.Val, (match S.module.func? g with
        | some fg => VTl c' c tb.em tb.les fg.rets rs' rs
        | none => rs' = rs) → rs'.length = s.dsts.length →
        VTl c' c tb.em tb.les (s.dsts.map (·.2)) rs' rs := by
    rcases hcall with ⟨hl, hnr, hdr⟩ | ⟨ps, rs, hl, hlen, hty⟩
    · have hf : S.module.func? g = none := by
        have := hl
        simp only [mkCx, T.hsigs, sigsOf_lookup, Option.map_eq_none_iff] at this
        exact this
      have hag' : ∀ o ∈ as, H.evalOp env' (renOp (S11a.renId (mkCx tb f f').ren) o) = H.evalOp env o := by
        intro o ho
        obtain ⟨v, v', hv, hv', h1, -⟩ := hops o ho
        rw [hv', hv, h1 (hnr o ho)]
      rw [mapM_agree _ _ _ as hag'] at hvs'
      refine ⟨vs', hvs', ⟨by simp only [objK, hf], hst, hff⟩, fun rs' rs h hl' => ?_⟩
      rw [hf] at h
      subst h
      exact VTl.refl_plain (fun T hT => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
        exact plain_of_refTy hag.structs (hdr d hd)) (by simpa using hl')
    · have hf : ∃ fg, S.module.func? g = some fg ∧ fg.params.map (·.2) = ps ∧ fg.rets = rs := by
        have := hl
        simp only [mkCx, T.hsigs, sigsOf_lookup, Option.map_eq_some_iff] at this
        obtain ⟨fg, hfg, h2⟩ := this
        simp only [Prod.mk.injEq] at h2
        exact ⟨fg, hfg, h2.1, h2.2⟩
      obtain ⟨fg, hfg, hps, hrs⟩ := hf
      have hz : ∀ p ∈ as.zip ps, (mkCx tb f f').opTy' p.1 = some p.2 ∨
          ((mkCx tb f f').refOp p.1 = false ∧ (mkCx tb f f').refTy p.2 = false) := by
        intro p hp
        rcases hty with ⟨ht, -⟩ | ⟨hnr, hnp, -, -⟩
        · exact Or.inl (ht p hp)
        · exact Or.inr ⟨hnr p.1 (List.of_mem_zip hp).1, hnp p.2 (List.of_mem_zip hp).2⟩
      obtain ⟨vs, vs'', hvs0, hvs'0, hv⟩ := argsVTl (cx := mkCx tb f f') (em := tb.em) (les := tb.les) hag.structs
        as ps hlen hz hops
      rw [hvs'0] at hvs'
      obtain rfl := Option.some.inj hvs'
      refine ⟨vs, hvs0, ⟨by simp only [objK, hfg, hps]; exact hv, hst, hff⟩, fun rs' rs₁ h hl' => ?_⟩
      rw [hfg] at h
      simp only at h
      rcases hty with ⟨-, hd⟩ | ⟨-, -, hnr, hnd⟩
      · rw [hd, ← hrs]; exact h
      · have := h.eq_of_plain (fun T hT => plain_of_refTy hag.structs (hnr T (hrs ▸ hT)))
        subst this
        exact VTl.refl_plain (fun T hT => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
          exact plain_of_refTy hag.structs (hnd d hd)) (by simpa using hl')
  have hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true) := by
    intro h
    rw [hsd] at h
    simp [HInst.isAlias, HInst.isFresh] at h
  rcases hres with ⟨rs', st₁', env₁', hC', hbind', hrest⟩ | ⟨x, hC', rfl⟩
  · obtain ⟨o, hCo, hrefo⟩ := T.hC g () ⟨vs', st', vs, st⟩ (.ret rs' st₁') hpre hC'
    rcases hrefo with ⟨x, rfl, hx⟩ | hpost
    · exact .inl ⟨vs, x, hx, hvs, hCo⟩
    · cases o with
      | halt x => exact hpost.elim
      | ret rs st₁ =>
        simp only [Conv.post] at hpost
        obtain ⟨_, -, hst₁, hrv⟩ := hpost
        have hl := (Cfg.AdceH.bindVals_iff.mp hbind').1
        rw [List.length_map] at hl
        have hVTl := hret rs' rs (by simpa [objK] using hrv) hl.symm
        have hVT := VTl.strong T.hT hVTl htier (Cfg.AdceH.bindVals_iff.mp hbind').2.1
        obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind T.hT hU T.G.renOk hP hb hr hs hnk htier hE hVT hbind'
        exact .inr (.inr ⟨vs, rs, st₁, st₁', env₁, env₁', hvs, hCo, hbind, hE₁, bindVals_envFit hbind' hEF,
          hst₁.1, hst₁.2, hrest⟩)
  · obtain ⟨o, hCo, hrefo⟩ := T.hC g () ⟨vs', st', vs, st⟩ (.halt x) hpre hC'
    rcases hrefo with ⟨x₁, rfl, hx⟩ | hpost
    · exact .inl ⟨vs, x₁, hx, hvs, hCo⟩
    · cases o with
      | ret rs st₁ => exact hpost.elim
      | halt x₂ =>
        have h2 : x = x₂ := hpost
        subst h2
        exact .inr (.inl ⟨vs, x, rfl, hvs, hCo⟩)

/-! ## The statements -/

theorem refStmtOk_call {cx : Cx} {s : HStmt} {g : String} {as : List Operand} (hsd : s.inst = .base (.call g as))
    (h : cx.refStmtOk s = .ok ()) : cx.callOk s g as = .ok () := by
  obtain ⟨d, i⟩ := s
  simp only at hsd
  subst hsd
  exact h

theorem Win.of_call {cx : Cx} {fresh : Nat → Prop} {s : HStmt} {out rest : List HStmt}
    (hw : Win cx fresh s out rest) {g : String} {as : List Operand} (hsd : s.inst = .base (.call g as)) :
    out = lowerStmt cx.em cx.ren s :: rest ∧ (cx.needsCheck s = true → cx.refStmtOk s = .ok ()) := by
  cases hw <;> first | exact ⟨rfl, ‹_›⟩ | (simp at hsd; done)

/-- What the body simulation takes of the window of the input statements `ws`: the input halts (`ub` excuses), or
    the output halts as it does, or both go on, the input's run of `ws` continued by anything the run from `env₁`
    gives, the environments related, the states related. -/
def WinRes (c' c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I))
    (em : EnumMap) (les : List LoweredEnum) (f : HFunc) (ren : List (Nat × Nat)) (b k : Nat) (ws rest : List HStmt)
    (env : HEnv) (st : H.State) (bo : (HLang c' I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ∀ post, ExecBodyO (HLang c I) C env (ws ++ post) st (.halt x)) ∨
  (∃ x, bo = .halt x ∧ ∀ post, ExecBodyO (HLang c I) C env (ws ++ post) st (.halt x)) ∨
  ∃ (env₁' env₁ : HEnv) (st₁ st₁' : H.State),
    (∀ post o, ExecBodyO (HLang c I) C env₁ post st₁ o → ExecBodyO (HLang c I) C env (ws ++ post) st o) ∧
    EnvT c' c em les f ren b (k + ws.length) env₁' env₁ ∧ EnvFit env₁' ∧ StP st₁' st₁ ∧ st₁'.FragFit ∧
    ExecBodyO (HLang c' I) C' env₁' rest st₁' bo

/-- What the simulation of the statements `ss` from the point `(b, k)` gives. -/
def BodyRes (c' c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (em : EnumMap) (les : List LoweredEnum)
    (f : HFunc) (ren : List (Nat × Nat)) (b k : Nat) (ss : List HStmt) (env : HEnv) (st : H.State)
    (bo : (HLang c' I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  ∃ (env₂' env₂ : HEnv) (st₂ st₂' : H.State), bo = .cont env₂' st₂' ∧
    ExecBodyO (HLang c I) C env ss st (.cont env₂ st₂) ∧ EnvT c' c em les f ren b (k + ss.length) env₂' env₂ ∧
    EnvFit env₂' ∧ StP st₂' st₂ ∧ st₂'.FragFit

/-- The windows of the input's statements, run on the output's: what the body simulation needs of `Win` (a window
    that is no call).  It is the content of the per-window lemmas. -/
def WinSim (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) : Prop :=
  Setup tb S c' c I f f' C' C →
    ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {out rest : List HStmt} {env' env : HEnv} {st' st : H.State}
      {bo : (HLang c' I).BO}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true →
      blk.body[k]? = some s → Win (mkCx tb f f') (mkCx tb f f').FreshP s out rest →
      (∀ g as, s.inst ≠ .base (.call g as)) → (mkCx tb f f').noFold s.inst.ops = true →
      EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env → EnvFit env' →
      PointInv f c.structs b k env → StP st' st → st'.FragFit →
      ExecBodyO (HLang c' I) C' env' out st' bo →
      WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo

/-- The same for the folded `enum.make; obj.store`. -/
def FoldSim (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) : Prop :=
  Setup tb S c' c I f f' C' C →
    ∀ {b k : Nat} {blk : HBlock} {s s₂ : HStmt} {out rest : List HStmt} {env' env : HEnv} {st' st : H.State}
      {bo : (HLang c' I).BO}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true →
      blk.body[k]? = some s → blk.body[k + 1]? = some s₂ →
      WinFold (mkCx tb f f') (mkCx tb f f').FreshP s s₂ out rest → (mkCx tb f f').noFold s.inst.ops = true →
      EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env → EnvFit env' →
      PointInv f c.structs b k env → StP st' st → st'.FragFit →
      ExecBodyO (HLang c' I) C' env' out st' bo →
      WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s, s₂] rest env st bo

theorem cont_winres {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {em : EnumMap} {les : List LoweredEnum} {f : HFunc} {ren : List (Nat × Nat)} {b k : Nat} {blk : HBlock}
    {ws ss rest : List HStmt} {env : HEnv} {st : H.State} {bo : (HLang c' I).BO} (hP : hPre f = true)
    (hb : f.block? b = some blk) (hbody : blk.body.drop k = ws ++ ss) (hpi : PointInv f c.structs b k env)
    (ih : ∀ {env₁' env₁ : HEnv} {st₁ st₁' : H.State} {bo : (HLang c' I).BO},
      EnvT c' c em les f ren b (k + ws.length) env₁' env₁ → EnvFit env₁' →
      PointInv f c.structs b (k + ws.length) env₁ → StP st₁' st₁ → st₁'.FragFit →
      ExecBodyO (HLang c' I) C' env₁' rest st₁' bo → BodyRes c' c I C em les f ren b (k + ws.length) ss env₁ st₁ bo)
    (hwin : WinRes c' c I C' C em les f ren b k ws rest env st bo) :
    BodyRes c' c I C em les f ren b k (ws ++ ss) env st bo := by
  rcases hwin with ⟨x, hx, hst⟩ | ⟨x, rfl, hst⟩ | ⟨env₁', env₁, st₁, st₁', htr, hE₁, hEF₁, hS₁, hF₁, hrest⟩
  · exact .inl ⟨x, hx, hst ss⟩
  · exact .inr (.inl ⟨x, rfl, hst ss⟩)
  · have hpre : ExecBodyO (HLang c I) C env ws st (.cont env₁ st₁) := by
      simpa using htr [] _ .nil
    have hpi₁ := execBody_inv hP hb hpre hbody hpi
    rcases ih hE₁ hEF₁ hpi₁ hS₁ hF₁ hrest with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', rfl, hex, hE₂, hEF₂, hS₂, hF₂⟩
    · exact .inl ⟨x, hx, htr ss _ hex⟩
    · exact .inr (.inl ⟨x, rfl, htr ss _ hex⟩)
    · refine .inr (.inr ⟨e₂', e₂, st₂, st₂', rfl, htr ss _ hex, ?_, hEF₂, hS₂, hF₂⟩)
      have : k + (ws ++ ss).length = k + ws.length + ss.length := by simp; omega
      rw [this]
      exact hE₂

theorem cont_callres {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {em : EnumMap} {les : List LoweredEnum} {f : HFunc} {ren : List (Nat × Nat)} {b k : Nat} {blk : HBlock}
    {s : HStmt} {g : String} {as : List Operand} {ss rest : List HStmt} {env : HEnv} {st : H.State}
    {bo : (HLang c' I).BO} (hP : hPre f = true) (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hsd : s.inst = .base (.call g as)) (hpi : PointInv f c.structs b k env)
    (ih : ∀ {env₁' env₁ : HEnv} {st₁ st₁' : H.State} {bo : (HLang c' I).BO},
      EnvT c' c em les f ren b (k + 1) env₁' env₁ → EnvFit env₁' → PointInv f c.structs b (k + 1) env₁ →
      StP st₁' st₁ → st₁'.FragFit → ExecBodyO (HLang c' I) C' env₁' rest st₁' bo →
      BodyRes c' c I C em les f ren b (k + 1) ss env₁ st₁ bo)
    (hres : CallRes c' c I C' C em les f ren b k s g as rest env st bo) :
    BodyRes c' c I C em les f ren b k (s :: ss) env st bo := by
  have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsd
  rcases hres with ⟨vs, x, hx, hvs, hc⟩ | ⟨vs, x, rfl, hvs, hc⟩ |
    ⟨vs, rs, st₁, st₁', env₁, env₁', hvs, hc, hbind, hE₁, hEF₁, hS₁, hF₁, hrest⟩
  · exact .inl ⟨x, hx, .callHalt hcs hvs hc⟩
  · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hc⟩)
  · have hpi₁ := point_succ hP hb hs hpi hbind
    rcases ih hE₁ hEF₁ hpi₁ hS₁ hF₁ hrest with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ |
      ⟨e₂', e₂, st₂, st₂', rfl, hex, hE₂, hEF₂, hS₂, hF₂⟩
    · exact .inl ⟨x, hx, .call hcs hvs hc hbind hex⟩
    · exact .inr (.inl ⟨x, rfl, .call hcs hvs hc hbind hex⟩)
    · refine .inr (.inr ⟨e₂', e₂, st₂, st₂', rfl, .call hcs hvs hc hbind hex, ?_, hEF₂, hS₂, hF₂⟩)
      have : k + (s :: ss).length = k + 1 + ss.length := by simp; omega
      rw [this]
      exact hE₂

theorem body_sim {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C)
    (hW : WinSim tb S c' c I f f' C' C) (hF : FoldSim tb S c' c I f f' C' C) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ {ss out : List HStmt}, BodyOk (mkCx tb f f') (mkCx tb f f').FreshP ss out →
      ∀ {k : Nat}, blk.body.drop k = ss → ∀ {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO},
        EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env → EnvFit env' →
        PointInv f c.structs b k env → StP st' st → st'.FragFit →
        ExecBodyO (HLang c' I) C' env' out st' bo →
        BodyRes c' c I C tb.em tb.les f (mkCx tb f f').ren b k ss env st bo := by
  intro ss out hbo
  induction hbo with
  | nil =>
    intro k hss env' env st' st bo hE hEF hpi hst hff hrun
    have h := ConvTests.execBodyO_nil.mp hrun
    subst h
    exact .inr (.inr ⟨env', env, st, st', rfl, .nil, by simpa using hE, hEF, hst, hff⟩)
  | @cons s ss out rest hw hnf hrest ih =>
    intro k hss env' env st' st bo hE hEF hpi hst hff hrun
    have hP := T.G.hP
    have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hs : blk.body[k]? = some s := by
      have := congrArg List.head? hss
      simpa [List.head?_drop] using this
    have hss' : blk.body.drop (k + 1) = ss := by
      have h : (blk.body.drop k).drop 1 = blk.body.drop (k + 1) := by
        first | simp [List.drop_drop] | (rw [List.drop_drop]; congr 1; omega) | simp [List.drop_add]
      rw [hss] at h
      simpa using h.symm
    have htier : ∀ d ∈ s.dsts, tierTy c.structs tb.em tb.dead d.2 = true := by
      intro d hd
      have hD := decl_dst hmem (List.mem_of_getElem? hs) hd
      rw [T.hc]
      exact T.G.tier d.2 (by
        simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨(d.1, d.2), hD, rfl⟩)
    by_cases hcl : ∃ g as, s.inst = .base (.call g as)
    · obtain ⟨g, as, hsd⟩ := hcl
      obtain ⟨hout, hinv⟩ := hw.of_call hsd
      subst hout
      have hcl' : Cx.isCall s = true := by
        obtain ⟨d, i⟩ := s
        simp only at hsd
        subst hsd
        rfl
      have hfacts : CallFacts (mkCx tb f f') s g as :=
        callOk_spec (refStmtOk_call hsd (hinv (by simp [Cx.needsCheck, hcl'])))
      exact cont_callres hP hb hs hsd hpi
        (fun hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁ => ih hss' hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁)
        (win_call T hb hr hs hsd hnf hfacts htier hE hEF hpi hst hff hrun)
    · have hnc : ∀ g as, s.inst ≠ .base (.call g as) := fun g as h => hcl ⟨g, as, h⟩
      exact cont_winres (ws := [s]) hP hb (by simpa using hss) hpi
        (fun hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁ => ih (by simpa using hss') hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁)
        (hW T hb hr hs hw hnc hnf hE hEF hpi hst hff hrun)
  | @fold s s₂ ss out rest hw hnf hrest ih =>
    intro k hss env' env st' st bo hE hEF hpi hst hff hrun
    have hP := T.G.hP
    have hs : blk.body[k]? = some s := by
      have := congrArg List.head? hss
      simpa [List.head?_drop] using this
    have hs₂ : blk.body[k + 1]? = some s₂ := by
      have := congrArg (fun l => l[1]?) hss
      simpa [List.getElem?_drop, Nat.add_comm] using this
    have hss' : blk.body.drop (k + 2) = ss := by
      have h : (blk.body.drop k).drop 2 = blk.body.drop (k + 2) := by
        first | simp [List.drop_drop] | (rw [List.drop_drop]; congr 1; omega) | simp [List.drop_add]
      rw [hss] at h
      simpa using h.symm
    exact cont_winres (ws := [s, s₂]) hP hb (by simpa using hss) hpi
      (fun hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁ => ih (by simpa using hss') hE₁ hEF₁ hpi₁ hst₁ hff₁ hrun₁)
      (hF T hb hr hs hs₂ hw hnf hE hEF hpi hst hff hrun)
