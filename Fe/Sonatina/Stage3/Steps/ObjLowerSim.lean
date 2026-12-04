import Fe.Sonatina.Stage3.Steps.ObjLowerExec

/-!
# The simulation of the object lowering (`s3/s4d`)

The relation `objR` (one world; values equal, states related by `erase`, halting outcomes equal) and
the conventions `objK` of the functions of the section, typed by the input's signatures (`VT` at each
parameter and result type).  `body_sim` runs the output's body against the input's, window by window;
`func_sim` is the per-function simulation of `secRefinesH_of_conv`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

/-- Values related at each type of the list. -/
inductive VTl : List Ty → List H.Val → List H.Val → Prop
  | nil : VTl [] [] []
  | cons {T : Ty} {Ts : List Ty} {v' v : H.Val} {vs' vs : List H.Val} :
      VT T v' v → VTl Ts vs' vs → VTl (T :: Ts) (v' :: vs') (v :: vs)

theorem VTs.toVTl {ds : List (Nat × Ty)} {vs' vs : List H.Val} (h : VTs ds vs' vs) :
    VTl (ds.map (·.2)) vs' vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem VTl.toVTs : ∀ {ds : List (Nat × Ty)} {vs' vs : List H.Val},
    VTl (ds.map (·.2)) vs' vs → VTs ds vs' vs
  | [], _, _, h => by
    simp only [List.map_nil] at h
    cases h
    exact .nil
  | d :: ds, _, _, h => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 => exact .cons h1 (VTl.toVTs h2)

theorem VTl.length_eq {Ts : List Ty} {vs' vs : List H.Val} (h : VTl Ts vs' vs) :
    vs'.length = Ts.length ∧ vs.length = Ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

theorem VTl.refl_of_lt {Ts : List Ty} {vs : List H.Val} (h : Ts.length = vs.length) : VTl Ts vs vs := by
  induction Ts generalizing vs with
  | nil => cases vs with
    | nil => exact .nil
    | cons _ _ => simp at h
  | cons T Ts ih => cases vs with
    | nil => simp at h
    | cons v vs => exact .cons (VT_refl v) (ih (by simpa using h))

/-- The relation of a pass that changes no value but the unwritten cells: one world, equal values, the
    output's state the erased input's. -/
def objR (c : H.Ctx) (I : ExecutionEnv) : Rel2 (HLang c I) (HLang c I) where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ := Eq
  st _ st' st := st' = st.erase
  halt := Eq
  env _ _ _ := True
  val_mono _ h := h

/-- The calling convention of `g`: the arguments and results related at the input's declared types, the
    states by `erase`; a function the section does not have is called with equal arguments. -/
def objK (S : HSection) (c : H.Ctx) (I : ExecutionEnv) (g : String) : Conv (objR c I) where
  pre _ cl := (match S.module.func? g with
      | some fg => VTl (fg.params.map (·.2)) cl.args' cl.args
      | none => cl.args' = cl.args) ∧ cl.st' = cl.st.erase
  rv _ _ _ r := match S.module.func? g with
    | some fg => VTl fg.rets r.vals' r.vals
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

/-- Each operand a statement reads is bound in both environments, to related values. -/
theorem stmt_ops_rel {c : H.Ctx} {sigs : List (String × (List Ty × List Ty))} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {env' env : HEnv}
    (hE : EnvT f (inferRen f) b k env' env) (hpi : PointInv f c.structs b k env) :
    ∀ o ∈ s.inst.ops, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = some v' ∧
      ((mkCx c.structs sigs f).refOp o = false → v' = v) ∧
      ∀ T, (mkCx c.structs sigs f).opTy' o = some T → VT T v' v := by
  intro o ho
  have ho' : o ∈ s.inst.args := by rw [← MemLeg.HInst.ops_eq_args]; exact ho
  obtain ⟨v, hv, -⟩ := stmt_uses hP hb hr hs hpi o ho'
  obtain ⟨v', h1, h2, h3⟩ := hE.eval_op (structs := c.structs) (sigs := sigs) (hPre_declUnique hP)
    (o := o) (fun x hx => ops_domAt hP hb hr hs o ho' x hx) hv
  exact ⟨v, v', hv, h1, h2, h3⟩

/-- The arguments of a call, related at the callee's parameter types. -/
theorem argsVTl {cx : Cx} {env' env : HEnv} {g : Operand → Operand} :
    ∀ (as : List Operand) (ps : List Ty), as.length = ps.length →
      (∀ p ∈ as.zip ps, cx.opTy' p.1 = some p.2 ∨ (cx.refOp p.1 = false ∧ cx.refTy p.2 = false)) →
      (∀ o ∈ as, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (g o) = some v' ∧
        (cx.refOp o = false → v' = v) ∧ ∀ T, cx.opTy' o = some T → VT T v' v) →
      ∃ vs vs', as.mapM (H.evalOp env) = some vs ∧ (as.map g).mapM (H.evalOp env') = some vs' ∧
        VTl ps vs' vs
  | [], [], _, _, _ => ⟨[], [], rfl, rfl, .nil⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, p :: ps, hl, hz, hrel => by
    obtain ⟨v, v', hv, hv', h1, h2⟩ := hrel a (List.mem_cons_self ..)
    obtain ⟨vs, vs', hvs, hvs', hrest⟩ := argsVTl as ps (by simpa using hl)
      (fun q hq => hz q (List.mem_cons_of_mem _ hq)) (fun o ho => hrel o (List.mem_cons_of_mem _ ho))
    refine ⟨v :: vs, v' :: vs', ?_, ?_, .cons ?_ hrest⟩
    · simp [List.mapM_cons, hv, hvs]
    · simp [List.mapM_cons, hv', hvs']
    · rcases hz (a, p) (by simp) with ht | ⟨hr1, -⟩
      · exact h2 p ht
      · rw [h1 hr1]; exact VT_refl v

/-- What the body simulation takes of a call. -/
def CallRes (c : H.Ctx) (I : ExecutionEnv) (C' C : CallRel (HLang c I)) (f : HFunc) (b k : Nat) (s : HStmt)
    (g : String) (as : List Operand) (rest : List HStmt) (env : HEnv) (st : H.State)
    (bo : (HLang c I).BO) : Prop :=
  (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ as.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
  (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ as.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
  ∃ (vs rs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv), as.mapM (H.evalOp env) = some vs ∧
    C g vs st (.ret rs st₁) ∧ H.bindVals c.structs env s.dsts rs = some env₁ ∧
    EnvT f (inferRen f) b (k + 1) env₁' env₁ ∧ ExecBodyO (HLang c I) C' env₁' rest st₁.erase bo

theorem VTl.eq_of_nonref : ∀ {Ts : List Ty} {vs' vs : List H.Val}, VTl Ts vs' vs →
    (∀ T ∈ Ts, ∀ U, T ≠ .objRef U) → vs' = vs
  | _, _, _, .nil, _ => rfl
  | T :: Ts, v' :: vs', v :: vs, .cons h1 h2, hn => by
    rw [(VT_eq (hn T (List.mem_cons_self ..))).mp h1,
      VTl.eq_of_nonref h2 (fun T' hT' => hn T' (List.mem_cons_of_mem _ hT'))]

theorem ne_objRef_of_refTy {structs : List (String × List Ty)} {T : Ty} (h : hasRef structs sizeFuel T = false) :
    ∀ U, T ≠ .objRef U := by
  intro U hU
  subst hU
  simp [hasRef] at h

/-- A call of the input and the output's call of the same callee. -/
theorem win_call {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {S : HSection} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {g : String} {as : List Operand}
    {rest : List HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hsd : s.inst = .base (.call g as))
    (hcall : CallFacts (mkCx c.structs (sigsOf S) f) s g as)
    (htier : ∀ d ∈ s.dsts, tierTy c.structs d.2 = true) (hC : CallLeConv (objK S c I) C' C)
    {env' env : HEnv} {st : H.State} (hE : EnvT f (inferRen f) b k env' env)
    (hpi : PointInv f c.structs b k env) {bo : (HLang c I).BO}
    (hrun : ExecBodyO (HLang c I) C' env' (lowerStmt (inferRen f) s :: rest) st.erase bo) :
    CallRes c I C' C f b k s g as rest env st bo := by
  have hlow : lowerStmt (inferRen f) s =
      ⟨s.dsts.map lowerDst, .base (.call g (as.map (renOp (S11a.renId (inferRen f)))))⟩ := by
    obtain ⟨d, i⟩ := s
    simp only at hsd
    subst hsd
    rfl
  rw [hlow] at hrun
  obtain ⟨vs', hvs', hres⟩ := ConvTests.execBodyO_call.mp hrun
  have hrel := stmt_ops_rel (sigs := sigsOf S) hP hb hr hs hE hpi
  have hops := fun o (ho : o ∈ as) => hrel o (by rw [hsd]; simpa [HInst.ops, Inst.args] using ho)
  obtain ⟨vs, hvs, hpre, hret⟩ : ∃ vs, as.mapM (H.evalOp env) = some vs ∧
      (objK S c I g).pre () ⟨vs', st.erase, vs, st⟩ ∧
      ∀ rs' rs : List H.Val, (match S.module.func? g with
        | some fg => VTl fg.rets rs' rs
        | none => rs' = rs) → rs'.length = s.dsts.length → VTs s.dsts rs' rs := by
    rcases hcall with ⟨hl, hnr, hdr⟩ | ⟨ps, rs, hl, hlen, hty⟩
    · have hf : S.module.func? g = none := by
        have := hl
        simp only [mkCx, sigsOf_lookup, Option.map_eq_none_iff] at this
        exact this
      have hag : ∀ o ∈ as, H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = H.evalOp env o := by
        intro o ho
        obtain ⟨v, v', hv, hv', h1, -⟩ := hops o ho
        rw [hv', hv, h1 (hnr o ho)]
      rw [mapM_agree _ _ _ as hag] at hvs'
      refine ⟨vs', hvs', ⟨by simp only [objK, hf], rfl⟩, fun rs' rs h hl' => ?_⟩
      rw [hf] at h
      subst h
      exact VTs_refl _ _ hl'.symm
    · have hf : ∃ fg, S.module.func? g = some fg ∧ fg.params.map (·.2) = ps ∧ fg.rets = rs := by
        have := hl
        simp only [mkCx, sigsOf_lookup, Option.map_eq_some_iff] at this
        obtain ⟨fg, hfg, h2⟩ := this
        simp only [Prod.mk.injEq] at h2
        exact ⟨fg, hfg, h2.1, h2.2⟩
      obtain ⟨fg, hfg, hps, hrs⟩ := hf
      have hz : ∀ p ∈ as.zip ps, (mkCx c.structs (sigsOf S) f).opTy' p.1 = some p.2 ∨
          ((mkCx c.structs (sigsOf S) f).refOp p.1 = false ∧ (mkCx c.structs (sigsOf S) f).refTy p.2 = false) := by
        intro p hp
        rcases hty with ⟨ht, -⟩ | ⟨hnr, hnp, -, -⟩
        · exact Or.inl (ht p hp)
        · exact Or.inr ⟨hnr p.1 (List.of_mem_zip hp).1, hnp p.2 (List.of_mem_zip hp).2⟩
      obtain ⟨vs, vs'', hvs0, hvs'0, hv⟩ := argsVTl (cx := mkCx c.structs (sigsOf S) f) as ps hlen hz hops
      rw [hvs'0] at hvs'
      obtain rfl := Option.some.inj hvs'
      refine ⟨vs, hvs0, ⟨by simp only [objK, hfg, hps]; exact hv, rfl⟩, fun rs' rs₁ h hl' => ?_⟩
      rw [hfg] at h
      rcases hty with ⟨-, hd⟩ | ⟨-, -, hnr, hnd⟩
      · exact VTl.toVTs (by rw [hd, ← hrs]; exact h)
      · have := h.eq_of_nonref (fun T hT U => ne_objRef_of_refTy (structs := c.structs)
          (by simpa [mkCx, Cx.refTy, hrs] using hnr T (hrs ▸ hT)) U)
        subst this
        exact VTs_refl _ _ hl'.symm
  rcases hres with ⟨rs', st₁', env₁', hC', hbind', hrest⟩ | ⟨x, hC', rfl⟩
  · obtain ⟨o, hCo, hrefo⟩ := hC g () ⟨vs', st.erase, vs, st⟩ (.ret rs' st₁') hpre hC'
    rcases hrefo with ⟨x, rfl, hx⟩ | hpost
    · exact .inl ⟨vs, x, hx, hvs, hCo⟩
    · cases o with
      | halt x => exact hpost.elim
      | ret rs st₁ =>
        simp only [Conv.post] at hpost
        obtain ⟨_, -, hst, hrv⟩ := hpost
        have hst' : st₁' = st₁.erase := hst
        subst hst'
        have hl := (Cfg.AdceH.bindVals_iff.mp hbind').1
        rw [List.length_map] at hl
        have hVT := hret rs' rs (by simpa [objK] using hrv) hl.symm
        obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind (b := b) (k := k) hP hb hr hs
          (by intro ty o h; rw [hsd] at h; cases h) htier hE hVT hbind'
        exact .inr (.inr ⟨vs, rs, st₁, env₁, env₁', hvs, hCo, hbind, hE₁, hrest⟩)
  · obtain ⟨o, hCo, hrefo⟩ := hC g () ⟨vs', st.erase, vs, st⟩ (.halt x) hpre hC'
    rcases hrefo with ⟨x₁, rfl, hx⟩ | hpost
    · exact .inl ⟨vs, x₁, hx, hvs, hCo⟩
    · cases o with
      | ret rs st₁ => exact hpost.elim
      | halt x₂ =>
        have h2 : x = x₂ := hpost
        subst h2
        exact .inr (.inl ⟨vs, x, rfl, hvs, hCo⟩)

/-! ## The statements with references -/

theorem refStmtOk_cases {cx : Cx} {s : HStmt} (h : cx.refStmtOk s = .ok ()) :
    (∃ g as, s.inst = .base (.call g as) ∧ cx.callOk s g as = .ok ()) ∨
    ∃ cnd a b D v, s.inst = .base (.select cnd a b) ∧ s.dsts = [(v, D)] ∧ cx.opTy' a = some D ∧
      cx.opTy' b = some D ∧ cx.refOp cnd = false := by
  obtain ⟨dsts, inst⟩ := s
  unfold Cx.refStmtOk at h
  cases inst with
  | base i =>
    cases i with
    | call g as => exact Or.inl ⟨g, as, rfl, h⟩
    | select cnd a b =>
      right
      simp only at h
      rcases hD : cx.opTy' a with _ | D
      · rw [hD] at h; simp at h
      · rw [hD] at h
        simp only [] at h
        by_cases hc : (!cx.refOp cnd && cx.opTy' b == some D && dsts.map (·.2) == [D]) = true
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨h1, h2⟩, h3⟩ := hc
          obtain ⟨v, hv⟩ : ∃ v, dsts = [(v, D)] := by
            cases dsts with
            | nil => simp at h3
            | cons d ds =>
              cases ds with
              | nil => simp at h3; exact ⟨d.1, by rw [← h3]⟩
              | cons d' ds' => simp at h3
          exact ⟨cnd, a, b, D, v, rfl, hv, hD, h2, h1⟩
        · simp [hc] at h
    | _ => simp at h
  | _ => simp at h

theorem isCall_iff {s : HStmt} : Cx.isCall s = true ↔ ∃ g as, s.inst = .base (.call g as) := by
  obtain ⟨d, i⟩ := s
  cases i with
  | base i => cases i <;> simp [Cx.isCall]
  | _ => simp [Cx.isCall]

/-! ## The body -/

/-- What the simulation of the statements `ss` from the point `(b, k)` gives. -/
def BodyRes (c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (f : HFunc) (b k : Nat)
    (ss : List HStmt) (env : HEnv) (st : H.State) (bo : (HLang c I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  ∃ (env₂' env₂ : HEnv) (st₂ : H.State), bo = .cont env₂' st₂.erase ∧
    ExecBodyO (HLang c I) C env ss st (.cont env₂ st₂) ∧
    EnvT f (inferRen f) b (k + ss.length) env₂' env₂

/-- What the checker's acceptance of a pair and the conventions give a simulation. -/
structure Setup (S : HSection) (c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' C : CallRel (HLang c I)) : Prop where
  G : Good c.structs (sigsOf S) f f'
  hC : CallLeConv (objK S c I) C' C

theorem cont_winres {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {ss rest : List HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {env : HEnv} {st : H.State}
    {bo : (HLang c I).BO} (hpi : PointInv f c.structs b k env)
    (ih : ∀ {env₁' env₁ : HEnv} {st₁ : H.State} {bo : (HLang c I).BO},
      EnvT f (inferRen f) b (k + 1) env₁' env₁ → PointInv f c.structs b (k + 1) env₁ →
      ExecBodyO (HLang c I) C' env₁' rest st₁.erase bo → BodyRes c I C f b (k + 1) ss env₁ st₁ bo)
    (hwin : WinRes c I C' f b k s rest env st bo) : BodyRes c I C f b k (s :: ss) env st bo := by
  rcases hwin with ⟨x, hx, hst⟩ | ⟨x, rfl, hst⟩ | ⟨vs, st₁, env₁, env₁', hst, hbind, hE₁, hrest⟩
  · exact .inl ⟨x, hx, .halt hst⟩
  · exact .inr (.inl ⟨x, rfl, .halt hst⟩)
  · have hpi₁ := point_succ hP hb hs hpi hbind
    rcases ih hE₁ hpi₁ hrest with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, rfl, hex, hE₂⟩
    · exact .inl ⟨x, hx, .step hst hbind hex⟩
    · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
    · refine .inr (.inr ⟨e₂', e₂, st₂, rfl, .step hst hbind hex, ?_⟩)
      have : k + (s :: ss).length = k + 1 + ss.length := by simp; omega
      rw [this]
      exact hE₂

theorem cont_callres {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} {g : String} {as : List Operand}
    {ss rest : List HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hsd : s.inst = .base (.call g as)) {env : HEnv} {st : H.State} {bo : (HLang c I).BO}
    (hpi : PointInv f c.structs b k env)
    (ih : ∀ {env₁' env₁ : HEnv} {st₁ : H.State} {bo : (HLang c I).BO},
      EnvT f (inferRen f) b (k + 1) env₁' env₁ → PointInv f c.structs b (k + 1) env₁ →
      ExecBodyO (HLang c I) C' env₁' rest st₁.erase bo → BodyRes c I C f b (k + 1) ss env₁ st₁ bo)
    (hres : CallRes c I C' C f b k s g as rest env st bo) : BodyRes c I C f b k (s :: ss) env st bo := by
  have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsd
  rcases hres with ⟨vs, x, hx, hvs, hc⟩ | ⟨vs, x, rfl, hvs, hc⟩ | ⟨vs, rs, st₁, env₁, env₁', hvs, hc, hbind, hE₁, hrest⟩
  · exact .inl ⟨x, hx, .callHalt hcs hvs hc⟩
  · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hc⟩)
  · have hpi₁ := point_succ hP hb hs hpi hbind
    rcases ih hE₁ hpi₁ hrest with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, rfl, hex, hE₂⟩
    · exact .inl ⟨x, hx, .call hcs hvs hc hbind hex⟩
    · exact .inr (.inl ⟨x, rfl, .call hcs hvs hc hbind hex⟩)
    · refine .inr (.inr ⟨e₂', e₂, st₂, rfl, .call hcs hvs hc hbind hex, ?_⟩)
      have : k + (s :: ss).length = k + 1 + ss.length := by simp; omega
      rw [this]
      exact hE₂

theorem idx_val {structs : List (String × List Ty)} {f : HFunc} {cx : Cx} {env : HEnv} {idx : Operand}
    {w : Nat} (hw : w < 256) (hT : cx.opTy' idx = some (.int w)) (hi : cx.idxOk idx w = true)
    (hok : OperandOk f structs env idx) (hD : ∀ x, idx = .var x → f.Decl x (.int w)) :
    ∃ n, H.evalOp env idx = some (.int w n) ∧ n < 2 ^ w := by
  obtain ⟨val, hval, hfit⟩ := hok
  cases idx with
  | imm w' n =>
    simp only [Cx.opTy', opTy, Option.some.injEq, Ty.int.injEq] at hT
    subst hT
    simp only [Cx.idxOk, decide_eq_true_eq] at hi
    exact ⟨n, rfl, hi⟩
  | var x =>
    have := hfit x (.int w) rfl (hD x rfl)
    cases val with
    | int bits n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨rfl, hn⟩ := this
      exact ⟨n, hval, hn⟩
    | ptr bb o =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at this
      omega
    | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at this
    | cref t g p => simp [H.Val.fitsIn] at this

theorem decl_of_opTy {cx : Cx} {f : HFunc} (hc : cx.decls = f.decls) {o : Operand} {T : Ty}
    (h : cx.opTy' o = some T) : ∀ x, o = .var x → f.Decl x T := by
  intro x hx
  subst hx
  simp only [Cx.opTy', opTy, hc] at h
  exact decl_of_lookup h

theorem mem_args_of_ops {i : HInst} {o : Operand} (h : o ∈ i.ops) : o ∈ i.args := by
  rw [← MemLeg.HInst.ops_eq_args]; exact h

theorem involved_false {cx : Cx} {s : HStmt} (h : cx.involved s = false) :
    (∀ d ∈ s.dsts, cx.refTy d.2 = false) ∧ (∀ o ∈ s.inst.ops, cx.refOp o = false) ∧
      ∀ T ∈ s.inst.tys, cx.refTy T = false := by
  simp only [Cx.involved, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
  exact ⟨fun d hd => by simpa using h.1.1 d hd, fun o ho => by simpa using h.1.2 o ho,
    fun T hT => by simpa using h.2 T hT⟩

theorem body_sim {S : HSection} {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {C' C : CallRel (HLang c I)}
    (T : Setup S c I f f' C' C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ {ss out : List HStmt}, BodyOk (mkCx c.structs (sigsOf S) f) (Fresh f) ss out →
      ∀ {k : Nat}, blk.body.drop k = ss → ∀ {env' env : HEnv} {st : H.State} {bo : (HLang c I).BO},
        EnvT f (inferRen f) b k env' env → PointInv f c.structs b k env →
        ExecBodyO (HLang c I) C' env' out st.erase bo → BodyRes c I C f b k ss env st bo := by
  intro ss out hbo
  induction hbo with
  | nil =>
    intro k hss env' env st bo hE hpi hrun
    have h := ConvTests.execBodyO_nil.mp hrun
    subst h
    exact .inr (.inr ⟨env', env, st, rfl, .nil, by simpa using hE⟩)
  | @cons s ss out rest hw hrest ih =>
    intro k hss env' env st bo hE hpi hrun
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
    have htier : ∀ d ∈ s.dsts, tierTy c.structs d.2 = true := by
      intro d hd
      have hD := decl_dst hmem (List.mem_of_getElem? hs) hd
      exact T.G.tier d.2 (by
        simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨(d.1, d.2), hD, rfl⟩)
    have ih' : ∀ {env₁' env₁ : HEnv} {st₁ : H.State} {bo : (HLang c I).BO},
        EnvT f (inferRen f) b (k + 1) env₁' env₁ → PointInv f c.structs b (k + 1) env₁ →
        ExecBodyO (HLang c I) C' env₁' rest st₁.erase bo → BodyRes c I C f b (k + 1) ss env₁ st₁ bo :=
      fun hE₁ hpi₁ hrun₁ => ih hss' hE₁ hpi₁ hrun₁
    have hrel := stmt_ops_rel (sigs := sigsOf S) hP hb hr hs hE hpi
    cases hw with
    | alloc =>
      exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE rfl
        (by intro g as h; cases h) hrun stepSim_alloc)
    | @proj baseTy R base idxs v rest' hbT hi hm =>
      obtain ⟨vb, vb', hvb, hvb', -, h3⟩ := hrel base (by simp [HInst.ops])
      have hag : ∀ o ∈ idxs, H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = H.evalOp env o := by
        intro o ho
        obtain ⟨v, v', hv, hv', h1, -⟩ := hrel o (by simp [HInst.ops, ho])
        rw [hv', hv, h1 (by simpa using List.any_eq_false.mp hi o ho)]
      obtain ⟨is, his⟩ := ExpandAbi.mapM_exists_of_forall (f := H.evalOp env) (l := idxs) (fun o ho => by
        obtain ⟨v, v', hv, -⟩ := hrel o (by simp [HInst.ops, ho])
        exact ⟨v, hv⟩)
      have his' : (idxs.map (renOp (S11a.renId (inferRen f)))).mapM (H.evalOp env') = some is := by
        rw [mapM_agree _ _ _ idxs hag]; exact his
      exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE rfl
        (by intro g as h; cases h) hrun (stepSim_proj hm hvb hvb' (h3 _ hbT) his his'))
    | @index e E len base idx v rest' hbT hwT =>
      obtain ⟨vb, vb', hvb, hvb', -, h3⟩ := hrel base (by simp [HInst.ops])
      obtain ⟨vi, vi', hvi, hvi', -, h4⟩ := hrel idx (by simp [HInst.ops])
      have hvi'' : vi' = vi := (VT_eq (T := .int 256) (by intro U hU; cases hU)).mp (h4 _ hwT)
      subst hvi''
      exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE rfl
        (by intro g as h; cases h) hrun (stepSim_index hvb hvb' (h3 _ hbT) hvi hvi' rfl rfl))
    | @indexNarrow e E len w base idx v z rest' hbT hwT hw256 hidx hz =>
      obtain ⟨vb, vb', hvb, hvb', -, h3⟩ := hrel base (by simp [HInst.ops])
      have hok := stmt_uses hP hb hr hs hpi idx (mem_args_of_ops (by simp [HInst.ops]))
      obtain ⟨n, hvin, hn⟩ := idx_val hw256 hwT hidx hok (decl_of_opTy rfl hwT)
      exact cont_winres hP hb hs hpi ih' (win_narrow hP hb hr hs hE hz (decl_of_opTy rfl hbT)
        (decl_of_opTy rfl hwT)
        (fun x hx => ops_domAt hP hb hr hs base (mem_args_of_ops (by simp [HInst.ops])) x hx)
        (fun x hx => ops_domAt hP hb hr hs idx (mem_args_of_ops (by simp [HInst.ops])) x hx)
        hvb hvin hn hw256 hrun)
    | @load ty obj v rest' hoT hc hsz =>
      obtain ⟨n, hn, hpos⟩ : ∃ n, H.sizeOf c.structs sizeFuel ty = some n ∧ 0 < n := by
        cases h : H.sizeOf c.structs sizeFuel ty with
        | none => simp [Cx.sizePos, mkCx, h] at hsz
        | some n => simp [Cx.sizePos, mkCx, h] at hsz; exact ⟨n, rfl, hsz⟩
      obtain ⟨vo, vo', hvo, hvo', -, h3⟩ := hrel obj (by simp [HInst.ops])
      have hty : lowerTy ty = ty := lowerTy_of_hasRef (by simpa [Cx.refTy, mkCx] using hc)
      exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE
        (by simp [lowerDst, hty]) (by intro g as h; cases h) hrun (stepSim_load hn hpos hvo hvo' (h3 _ hoT)))
    | @store ty obj val rest' hoT hvT hc hsz =>
      obtain ⟨n, hn, hpos⟩ : ∃ n, H.sizeOf c.structs sizeFuel ty = some n ∧ 0 < n := by
        cases h : H.sizeOf c.structs sizeFuel ty with
        | none => simp [Cx.sizePos, mkCx, h] at hsz
        | some n => simp [Cx.sizePos, mkCx, h] at hsz; exact ⟨n, rfl, hsz⟩
      obtain ⟨vo, vo', hvo, hvo', -, h3⟩ := hrel obj (by simp [HInst.ops])
      obtain ⟨vv, vv', hvv, hvv', -, h4⟩ := hrel val (by simp [HInst.ops])
      have hne := ne_objRef_of_refTy (structs := c.structs) (T := ty) (by simpa [Cx.refTy, mkCx] using hc)
      have hvv'' : vv' = vv := (VT_eq hne).mp (h4 _ hvT)
      subst hvv''
      exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE rfl
        (by intro g as h; cases h) hrun (stepSim_store hn hpos hvo hvo' (h3 _ hoT) hvv hvv'))
    | @materialize ty vO vR out' hd hc hrenl =>
      have hmem' : (vR, vO) ∈ inferRen f := Steps.mem_of_lookup hrenl
      exact cont_winres hP hb hs hpi ih' (win_mat hP hb hr hs hmem' T.G.renNodup
        (decl_of_lookup hd) (T.G.renTargets _ hmem') hE hpi hrun)
    | @plain _ _ hno hinv =>
      by_cases hcl : Cx.isCall s = true
      · obtain ⟨g, as, hsd⟩ := isCall_iff.mp hcl
        have hok := hinv (by simp [Cx.needsCheck, hcl])
        have hfacts : CallFacts (mkCx c.structs (sigsOf S) f) s g as := by
          rcases refStmtOk_cases hok with ⟨g', as', hsd', hco⟩ | ⟨cnd, a, b', D, v, hsel, -⟩
          · rw [hsd] at hsd'
            cases hsd'
            exact callOk_spec hco
          · rw [hsd] at hsel; cases hsel
        exact cont_callres hP hb hs hsd hpi ih' (win_call hP hb hr hs hsd hfacts htier T.hC hE hpi hrun)
      · have hnc : ∀ g as, s.inst ≠ .base (.call g as) := by
          intro g as h; exact hcl (isCall_iff.mpr ⟨g, as, h⟩)
        by_cases hinvd : (mkCx c.structs (sigsOf S) f).involved s = true
        · have hok := hinv (by simp [Cx.needsCheck, hinvd])
          rcases refStmtOk_cases hok with ⟨g', as', hsd', -⟩ | ⟨cnd, a, b', D, v, hsel, hdst, hoa, hob, hrc⟩
          · exact absurd hsd' (hnc g' as')
          · obtain ⟨dsts, inst0⟩ := s
            simp only at hsel hdst
            subst hsel hdst
            obtain ⟨vc, vc', hvc, hvc', h1c, -⟩ := hrel cnd (by simp [HInst.ops, Inst.args])
            obtain ⟨va, va', hva, hva', -, h3a⟩ := hrel a (by simp [HInst.ops, Inst.args])
            obtain ⟨vb, vb', hvb, hvb', -, h3b⟩ := hrel b' (by simp [HInst.ops, Inst.args])
            have hcc : vc' = vc := h1c hrc
            subst hcc
            exact cont_winres hP hb hs hpi ih' (win_one hP hb hr hs (by intro ty o h; cases h) htier hE rfl
              (by intro g as h; cases h) hrun
              (stepSim_select hvc hvc' hva hva' hvb hvb' (h3a _ hoa) (h3b _ hob)))
        · have hinvd' : (mkCx c.structs (sigsOf S) f).involved s = false := by simpa using hinvd
          obtain ⟨hdr, hopr, htyr⟩ := involved_false hinvd'
          have hdd : s.dsts.map lowerDst = s.dsts := by
            conv_rhs => rw [← List.map_id s.dsts]
            exact List.map_congr_left fun d hd => by
              simp [lowerDst, lowerTy_of_hasRef (structs := c.structs) (by simpa [Cx.refTy, mkCx] using hdr d hd)]
          have hty : s.inst.mapTy lowerTy = s.inst :=
            HInst.mapTy_id (fun U hU => lowerTy_of_hasRef (structs := c.structs)
              (by simpa [Cx.refTy, mkCx] using htyr U hU))
          have hag : ∀ o ∈ s.inst.ops,
              H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = H.evalOp env o := by
            intro o ho
            obtain ⟨v, v', hv, hv', h1, -⟩ := hrel o ho
            rw [hv', hv, h1 (hopr o ho)]
          exact cont_winres hP hb hs hpi ih' (win_plain hP hb hr hs hno hnc htier hdd hty hE hag hrun)

/-! ## Terminators -/

theorem stepTerm_not_ret (I : ExecutionEnv) (env : HEnv) (st : H.State) {t : HTerm}
    (h : ∀ ops, t ≠ .base (.ret ops)) (vs : List H.Val) : H.stepTerm I env st t ≠ .ret vs := by
  cases t with
  | base t' =>
    cases t' with
    | ret os => exact absurd rfl (h os)
    | _ => simp only [H.stepTerm]; (repeat' split) <;> simp
  | returnCode o l => simp only [H.stepTerm]; (repeat' split) <;> simp
  | revertWord a w => simp only [H.stepTerm]; (repeat' split) <;> simp
  | returnWord w => simp only [H.stepTerm]; (repeat' split) <;> simp
  | revertBareWord w => simp only [H.stepTerm]; (repeat' split) <;> simp

/-- The output's terminator result against the input's. -/
def TermRel (rets : List Ty) (st₂ : H.State) :
    TRes H.Val H.State H.Outcome → TRes H.Val H.State H.Outcome → Prop
  | .goto d' st', .goto d st => d' = d ∧ st' = st₂.erase ∧ st = st₂
  | .ret vs' st', .ret vs st => (vs'.length = rets.length ∧ VTl rets vs' vs) ∧ st' = st₂.erase ∧ st = st₂
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem term_ops_rel {c : H.Ctx} {sigs : List (String × (List Ty × List Ty))} {f : HFunc}
    (hP : hPre f = true) {b : Nat} {bb : HBlock} (hb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) {env' env : HEnv}
    (hE : EnvT f (inferRen f) b bb.body.length env' env) (hpi : PointInv f c.structs b bb.body.length env) :
    ∀ o ∈ bb.term.ops, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = some v' ∧
      ((mkCx c.structs sigs f).refOp o = false → v' = v) ∧
      ∀ T, (mkCx c.structs sigs f).opTy' o = some T → VT T v' v := by
  intro o ho
  have ho' : o ∈ bb.term.args := by rw [← MemLeg.HTerm.ops_eq_args]; exact ho
  obtain ⟨v, hv, -⟩ := term_uses hP hb hr hpi o ho'
  obtain ⟨v', h1, h2, h3⟩ := hE.eval_op (structs := c.structs) (sigs := sigs) (hPre_declUnique hP)
    (o := o) (fun x hx => MemLeg.term_ops_domAt hP hb hr o ho x hx) hv
  exact ⟨v, v', hv, h1, h2, h3⟩

theorem term_sim {S : HSection} {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {C' C : CallRel (HLang c I)}
    (T : Setup S c I f f' C' C) {b : Nat} {bb ob : HBlock} (hb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hBO : BlockOk (mkCx c.structs (sigsOf S) f) (Fresh f) bb ob) {env₂' env₂ : HEnv} {st₂ : H.State}
    {r' : TRes H.Val H.State H.Outcome} (hE : EnvT f (inferRen f) b bb.body.length env₂' env₂)
    (hpi : PointInv f c.structs b bb.body.length env₂)
    (ht : (HLang c I).term env₂' st₂.erase ob.term r') :
    ∃ r, (HLang c I).term env₂ st₂ bb.term r ∧ TermRel f.rets st₂ r' r := by
  have hP := T.G.hP
  have hrel := term_ops_rel (sigs := sigsOf S) hP hb hr hE hpi
  rw [hBO.term] at ht
  have ht' : hTRes st₂.erase (H.stepTerm I env₂' st₂.erase (bb.term.mapOps (renOp (S11a.renId (inferRen f))))) =
      some r' := ht
  by_cases hret : ∃ ops, bb.term = .base (.ret ops)
  · obtain ⟨ops, hops⟩ := hret
    rw [hops] at ht' hrel
    have hmap : (HTerm.base (.ret ops)).mapOps (renOp (S11a.renId (inferRen f))) =
        .base (.ret (ops.map (renOp (S11a.renId (inferRen f))))) := rfl
    rw [hmap] at ht'
    obtain ⟨vs', hvs', rfl⟩ := (ConvTests.term_ret I _ env₂' st₂.erase r').mp ht'
    have hops' : ∀ o ∈ ops, ∃ v v', H.evalOp env₂ o = some v ∧
        H.evalOp env₂' (renOp (S11a.renId (inferRen f)) o) = some v' ∧
        ((mkCx c.structs (sigsOf S) f).refOp o = false → v' = v) ∧
        ∀ T, (mkCx c.structs (sigsOf S) f).opTy' o = some T → VT T v' v :=
      fun o ho => hrel o (by simp [HTerm.ops, Term.args, ho])
    have hlen := hBO.retLen ops hops
    have hz : ∀ p ∈ ops.zip f.rets, (mkCx c.structs (sigsOf S) f).opTy' p.1 = some p.2 ∨
        ((mkCx c.structs (sigsOf S) f).refOp p.1 = false ∧ (mkCx c.structs (sigsOf S) f).refTy p.2 = false) := by
      intro p hp
      rcases hBO.retTy ops hops with ⟨hn1, hn2⟩ | ht2
      · exact Or.inr ⟨hn1 p.1 (List.of_mem_zip hp).1, hn2 p.2 (List.of_mem_zip hp).2⟩
      · exact Or.inl (ht2 p hp)
    obtain ⟨vs, vs'', hvs, hvs'', hv⟩ := argsVTl (cx := mkCx c.structs (sigsOf S) f) (env := env₂)
      (env' := env₂') ops f.rets hlen hz hops'
    rw [hvs''] at hvs'
    obtain rfl := Option.some.inj hvs'
    refine ⟨.ret vs st₂, ?_, ⟨⟨?_, hv⟩, rfl, rfl⟩⟩
    · rw [hops]
      exact (ConvTests.term_ret I ops env₂ st₂ _).mpr ⟨vs, hvs, rfl⟩
    · exact (VTl.length_eq hv).1
  · have hne : ∀ ops, bb.term ≠ .base (.ret ops) := fun ops h => hret ⟨ops, h⟩
    have hplain := hBO.termPlain hne
    have hag : ∀ o ∈ bb.term.ops, H.evalOp env₂' (renOp (S11a.renId (inferRen f)) o) = H.evalOp env₂ o := by
      intro o ho
      obtain ⟨v, v', hv, hv', h1, -⟩ := hrel o ho
      rw [hv', hv, h1 (by simpa using List.any_eq_false.mp hplain o ho)]
    have hstep := stepTerm_mapOps I st₂.erase (renOp (S11a.renId (inferRen f))) bb.term hag
    rw [hstep, stepTerm_erase] at ht'
    have hnr := stepTerm_not_ret I env₂ st₂ hne
    rcases hx : H.stepTerm I env₂ st₂ bb.term with d | vs | o | w | _
    · rw [hx] at ht'
      simp only [hTRes, Option.some.injEq] at ht'
      subst ht'
      exact ⟨.goto d st₂, by simp [hTRes, hx], rfl, rfl, rfl⟩
    · exact absurd hx (hnr vs)
    · rw [hx] at ht'
      simp only [hTRes, Option.some.injEq] at ht'
      subst ht'
      exact ⟨.halt o, by simp [hTRes, hx], rfl⟩
    · rw [hx] at ht'; simp [hTRes] at ht'
    · rw [hx] at ht'; simp [hTRes] at ht'

/-! ## The blocks -/

theorem block_aligned {cx : Cx} {fresh : Nat → Prop} :
    ∀ {bs bs' : List HBlock}, List.Forall₂ (BlockOk cx fresh) bs bs' → ∀ {id : Nat} {ob : HBlock},
      bs'.find? (·.id == id) = some ob → ∃ bb, bs.find? (·.id == id) = some bb ∧ BlockOk cx fresh bb ob
  | _, _, .nil, _, _, h => by simp at h
  | b :: bs, b' :: bs', .cons hb hrest, id, ob, h => by
    simp only [List.find?_cons] at h ⊢
    have hid : (b.id == id) = (b'.id == id) := by rw [hb.id]
    by_cases hc : (b'.id == id) = true
    · simp only [hc] at h
      obtain rfl := Option.some.inj h
      simp only [hid, hc]
      exact ⟨b, rfl, hb⟩
    · have hc' : (b'.id == id) = false := by simpa using hc
      simp only [hc'] at h
      simp only [hid, hc']
      exact block_aligned hrest h

theorem enter_nil_phis' {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {prev : Option Nat} {b : HBlock}
    (h : b.phis = []) : (HLang c I).enter env prev b = some env := by
  rw [← enter_eq c I env prev b, enter_phiVals, h]
  simp [phiVals, H.bindVals]

theorem enter_none_phis {structs : List (String × List Ty)} {env : HEnv} {ob : HBlock} {env₁ : HEnv}
    (h : H.enter structs env none ob = some env₁) : ob.phis = [] ∧ env₁ = env := by
  rw [enter_phiVals] at h
  cases hp : ob.phis with
  | nil =>
    rw [hp] at h
    simp [phiVals, H.bindVals] at h
    exact ⟨rfl, h.symm⟩
  | cons φ φs =>
    rw [hp] at h
    simp [phiVals, phiVal] at h

/-- The block states of the input and the output: the same block, entered from the same block, the output's
    state the erased input's, the input's environment as the run of its function reaches it, and the
    environments related at the end of the predecessor (at the first point of the entry block). -/
def QRel (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) :
    (HLang c I).BState → (HLang c I).BState → Prop
  | (env', prev', id', st'), (env, prev, id, st) =>
    prev' = prev ∧ id' = id ∧ st' = st.erase ∧ BlockInv f c.structs env prev id ∧
      (match prev with
        | none => EnvT f (inferRen f) id 0 env' env
        | some p => ∃ pblk, f.block? p = some pblk ∧ EnvT f (inferRen f) p pblk.body.length env' env)

/-- The functions' results: related values and erased states, or equal halts. -/
def FRel (rets : List Ty) : (HLang c I).FO → (HLang c I).FO → Prop
  | .ret vs' st', .ret vs st => (vs'.length = rets.length ∧ VTl rets vs' vs) ∧ st' = st.erase
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem sim_step {S : HSection} {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {C' C : CallRel (HLang c I)}
    (T : Setup S c I f f' C' C) :
    Sim2 (HLang c I) (HLang c I) C' C f' f (QRel c I f) (FRel f.rets) := by
  rintro ⟨env', prev', id', st'⟩ ⟨env, prev, id, st⟩ n' ⟨hprev, hid, hst, hbi, hrelE⟩ h₁
  subst hprev hid hst
  have hP := T.G.hP
  have hr := hbi.reach
  obtain ⟨ob, env₁', hob, he, hrest'⟩ := h₁.parts
  obtain ⟨bb, hbb, hBO⟩ := block_aligned T.G.blocks hob
  have hbb' : f.block? id' = some bb := hbb
  have hmem : bb ∈ f.blocks := List.mem_of_find?_eq_some hbb
  have htierφ : ∀ φ ∈ bb.phis, tierTy c.structs φ.ty = true := by
    intro φ hφ
    exact T.G.tier φ.ty (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨(φ.dst, φ.ty), decl_phi hmem hφ, rfl⟩)
  obtain ⟨env₁, he₁, hE₁⟩ : ∃ env₁, (HLang c I).enter env prev' bb = some env₁ ∧
      EnvT f (inferRen f) id' 0 env₁' env₁ := by
    cases prev' with
    | none =>
      obtain ⟨hph, rfl⟩ := enter_none_phis ((enter_eq c I env' none ob).trans he)
      have hbph : bb.phis = [] := by
        have := hBO.phis
        rw [hph] at this
        simpa using this.symm
      exact ⟨env, enter_nil_phis' hbph, hrelE⟩
    | some p =>
      obtain ⟨pblk, hpb, hEp⟩ := hrelE
      obtain ⟨env₁, he₁, hE₁⟩ := EnvT.enter hP hpb hbb' hbi hEp hBO htierφ
        ((enter_eq c I env' (some p) ob).trans he)
      exact ⟨env₁, (enter_eq c I env (some p) bb).symm.trans he₁, hE₁⟩
  have hpi := point_zero hP hbi hbb' he₁
  rcases hrest' with ⟨x, hbody, rfl⟩ | ⟨env₂', st₂', r', hbody, ht, rfl⟩
  · rcases body_sim T hbb' hr hBO.body (k := 0) (by simp) hE₁ hpi hbody with
      ⟨x', hx, hex⟩ | ⟨x', hxx, hex⟩ | ⟨_, _, _, h, -⟩
    · exact .inl ⟨x', hx, .done (.bodyHalt hbb' he₁ hex)⟩
    · cases hxx
      exact .inr ⟨.halt x, .done (.bodyHalt hbb' he₁ hex), rfl⟩
    · cases h
  · rcases body_sim T hbb' hr hBO.body (k := 0) (by simp) hE₁ hpi hbody with
      ⟨x', hx, hex⟩ | ⟨x', hh, -⟩ | ⟨env₂'', env₂, st₂, hbo, hex, hE₂⟩
    · exact .inl ⟨x', hx, .done (.bodyHalt hbb' he₁ hex)⟩
    · cases hh
    · cases hbo
      have hE₂' : EnvT f (inferRen f) id' bb.body.length env₂' env₂ := by simpa using hE₂
      have hpi₂ := body_inv hP hbb' hex hpi
      obtain ⟨r, hterm, hrel⟩ := term_sim T hbb' hr hBO hE₂' hpi₂ ht
      cases r' <;> cases r <;> simp only [TermRel] at hrel
      · obtain ⟨rfl, rfl, hst3⟩ := hrel
        rw [hst3] at hterm
        have hin : OneBlock (HLang c I) C f (env, prev', id', st) (.next (env₂, some id', _, st₂)) :=
          .goto hbb' he₁ hex hterm
        exact .inr ⟨(env₂, some id', _, st₂), ⟨rfl, rfl, rfl, oneBlock_inv hP hbi hin, bb, hbb', hE₂'⟩,
          fun o ho => .next hin ho⟩
      · obtain ⟨hv, rfl, hst3⟩ := hrel
        rw [hst3] at hterm
        exact .inr ⟨.ret _ st₂, .done (.ret hbb' he₁ hex hterm), hv, rfl⟩
      · obtain rfl := hrel
        exact .inr ⟨.halt _, .done (.halt hbb' he₁ hex hterm), rfl⟩

/-! ## The function -/

theorem func_sim {S : HSection} {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {g : String}
    (hG : Good c.structs (sigsOf S) f f') (hf : S.module.func? g = some f) :
    FuncSimConv (objK S c I) g (ExecFunc (HLang c I) S.module.func?) f' f := by
  intro C' hC ρ cl o' hpre ⟨e', env₀', he', hp', hr'⟩
  have T : Setup S c I f f' C' (ExecFunc (HLang c I) S.module.func?) := ⟨hG, hC⟩
  have hP := hG.hP
  simp only [objK, hf] at hpre
  obtain ⟨hargs, hst⟩ := hpre
  have he'' : f'.blocks.head? = some e' := he'
  obtain ⟨e, hhead, hBOe⟩ : ∃ e, f.blocks.head? = some e ∧
      BlockOk (mkCx c.structs (sigsOf S) f) (Fresh f) e e' := by
    have h := hG.blocks
    cases hb : f'.blocks with
    | nil => rw [hb] at he''; simp at he''
    | cons x xs =>
      rw [hb] at he'' h
      simp only [List.head?_cons, Option.some.injEq] at he''
      subst he''
      obtain ⟨y, ys, hx, -, hl⟩ := List.forall₂_cons_right_iff.mp h
      exact ⟨y, by rw [hl]; rfl, hx⟩
  have hhead' : (hSyn.blocks f).head? = some e := hhead
  have hargs' : VTs f.params cl.args' cl.args := VTl.toVTs hargs
  have hp'' : H.bindVals c.structs {} (f.params.map lowerDst) cl.args' = some env₀' := by
    have := hp'
    simp only [HLang, hSyn] at this
    rw [hG.params] at this
    exact this
  obtain ⟨env₀, hp₀, hE₀⟩ := EnvT.entry hP hhead hargs'
    (fun d hd => hG.tier d.2 (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨d, hd, rfl⟩))) hp''
  have hQ : QRel c I f (env₀', none, hSyn.bid e', cl.st') (env₀, none, hSyn.bid e, cl.st) := by
    refine ⟨rfl, ?_, hst, entry_inv hP hhead hp₀, ?_⟩
    · exact hBOe.id
    · have : e'.id = e.id := hBOe.id
      simpa [hSyn, this] using hE₀
  obtain ⟨o, hex, hrel⟩ := Sim2.run (sim_step T) hr' (env₀, none, hSyn.bid e, cl.st) hQ
  refine ⟨o, ⟨e, env₀, hhead', hp₀, hex⟩, ?_⟩
  rcases hrel with hx | hrel
  · exact .inl hx
  · refine .inr ?_
    cases o' <;> cases o <;> simp only [FRel] at hrel
    · obtain ⟨hv, hst'⟩ := hrel
      exact ⟨(), trivial, hst', by simp only [objK, hf]; exact hv.2⟩
    · exact hrel

end Fe.Sonatina.Stage3.Place.ObjLower
