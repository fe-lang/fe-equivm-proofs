import Fe.Sonatina.Stage3.Steps.ObjByvalRFold

/-!
# The simulation of a body (`s3/s4b`)

The output's statements against the input's, window by window: a statement the pass keeps (`step_kept`), a
call of a function it does not plan (`step_ucall`), a call of one it does (`step_pcall`, through
`win_pcall`), the allocation and the store of an entry fold (`win_falloc`, `win_fstore`).  `body_sim` runs the input's statements from the output's `out`, leaving the statements
`rest` that the walk did not consume (the stores of a `return`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

theorem ops_forall₂ {env' env : HEnv} {inj : Inj} (rn : Operand → Operand) :
    ∀ (l : List Operand), (∀ o ∈ l, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (rn o) = some v' ∧
        ValRel inj v' v) →
      ∃ vs ys, l.mapM (H.evalOp env) = some vs ∧
        List.Forall₂ (fun a y => H.evalOp env' (rn a) = some y) l ys ∧ List.Forall₂ (ValRel inj) ys vs
  | [], _ => ⟨[], [], rfl, .nil, .nil⟩
  | o :: l, h => by
    obtain ⟨v, v', hv, hv', hr⟩ := h o (List.mem_cons_self ..)
    obtain ⟨vs, ys, h1, h2, h3⟩ := ops_forall₂ rn l (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨v :: vs, v' :: ys, ?_, .cons hv' h2, .cons hr h3⟩
    simp only [List.mapM_cons, hv, h1]; rfl

section steps

theorem FnFacts.hid_fresh {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)} {f f' : HFunc}
    {cx : Cx} {a : Nat} {zs us : List Nat} (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ x ∈ cx.hid, ∀ T, ¬ f.Decl x T := fun x hx T =>
  ObjLower.not_decl_of_lookup_none (F.extraFresh x (by simp [extraOf, hx])) T

theorem FnFacts.hid_not_zs {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)} {f f' : HFunc}
    {cx : Cx} {a : Nat} {zs us : List Nat} (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ x ∈ cx.hid, x ∉ zs := by
  intro x hx hxz
  have := F.extraNd
  simp only [extraOf, List.nodup_append] at this
  exact this.2.2 x (List.mem_append.mpr (Or.inl hx)) x hxz rfl

variable {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {sigMap : List (String × SigPlan)}
  {f f' : HFunc} {cx : Cx} {a : Nat} {zs us : List Nat}

/-- A statement the pass keeps, other than a call. -/
theorem step_kept (F : FnFacts c.structs sigMap f f' cx a zs us) {outBs : List Nat} {outTys : List Ty}
    {b k : Nat} {blk : HBlock} {s : HStmt} {out r1 : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hnc : ∀ g as, s.inst ≠ .base (.call g as)) (hout : out = s.mapOps cx.rn :: r1)
    (hnone : ∀ d ∈ s.dsts, cx.ren.lookup d.1 = none)
    (hnf : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hnofold : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = G.ia ∨ k = G.is)))
    (hnr : ∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia))
    {env' env : HEnv} {st' st : H.State} {w : InjW}
    {bo : (HLang c I).BO} (hs₀ : StRelW w st' st) (hid : HidInv c.structs (rfBlocks cx outBs) outBs outTys w st')
    (hE : EnvC f cx us w b k env' env) (hFA : FoldsAt c cx outBs w b k env' env st' st)
    (hpi : PointInv f c.structs b k env) (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ x, bo = .halt x ∧ HStep c I env st s (.halt x)) ∨
    ∃ (vs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      HStep c I env st s (.ok vs st₁) ∧ H.bindVals c.structs env s.dsts vs = some env₁ ∧
      InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧ HidInv c.structs (rfBlocks cx outBs) outBs outTys w₁ st₁' ∧
      EnvC f cx us w₁ b (k + 1) env₁' env₁ ∧ (∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]?) ∧
      FoldsAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' st₁ ∧ ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hnofold' : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is) :=
    fun G hG h => hnofold G hG ⟨h.1, Or.inr h.2⟩
  have hops := stmt_ops_rel F hb hr hs hpi hE hnf (F.hact_stmt hb hs hnofold')
  rw [hout] at hrun
  rcases win_kept (S11a.renId cx.ren) hnc hs₀ hops hrun with
    ⟨x, rfl, hst⟩ | ⟨vs, vs', st₁, st₁', env₁', w₁, hst, hle, hpr, hnL, hnR, hv, hs₁, hfr, hfi, hbind', hrest⟩
  · exact .inl ⟨x, rfl, hst⟩
  · have hbind := bindVals_rel_in (env := env) hv hbind'
    have hkeep : ∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]? := fun x hx =>
      (bindVals_get hbind').1 x (fun hm => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact F.keep_fresh _ hx _ (decl_dst hmem (List.mem_of_getElem? hs) hd))
    refine .inr ⟨vs, st₁, _, env₁', st₁', w₁, hst, hbind, hle, hs₁, hid.frame_all hpr hfr, ?_, hkeep, ?_, hrest⟩
    · exact ((hE.mono hle).bind hv (fun d hd => F.dst_ne (decl_dst hmem (List.mem_of_getElem? hs) hd)
        (hnone d hd)) hbind' hbind).succ (F.hna hnofold')
    · refine FoldsAt.keep hnofold hFA hle hpr hnL hnR hfr hfi (fun G hG => hkeep G.q (F.keep_q hG))
        (fun G hG => ⟨(bindVals_get hbind).1 G.p (fun hm => ?_), (bindVals_get hbind).1 G.r (fun hm => ?_)⟩)
        (fun R hR => (bindVals_get hbind).1 R.r (fun hm => ?_))
        (fun R hR => hkeep R.h (Cx.keepIds_hid (F.rfoldH_mem hR)))
      · obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
        exact (F.dsts_fold hb hs hnone d hd G hG).2 hdx
      · obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
        exact (F.dsts_fold hb hs hnone d hd G hG).1 hdx
      · obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
        exact F.dsts_rfold hb hs hnr d hd R hR hdx

/-- A call of a function the pass does not plan. -/
theorem step_ucall (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    {outBs : List Nat} {outTys : List Ty} {b k : Nat} {blk : HBlock} {s : HStmt} {g : String}
    {args : List Operand} {out r1 : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hsi : s.inst = .base (.call g args)) (hg : sigMap.lookup g = none)
    (hout : out = s.mapOps cx.rn :: r1) (hnone : ∀ d ∈ s.dsts, cx.ren.lookup d.1 = none)
    (hnf : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hnofold : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = G.ia ∨ k = G.is)))
    (hnr : ∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia))
    {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO} (hs₀ : StRelW w st' st)
    (hid : HidInv c.structs (rfBlocks cx outBs) outBs outTys w st') (hE : EnvC f cx us w b k env' env)
    (hFA : FoldsAt c cx outBs w b k env' env st' st)
    (hpi : PointInv f c.structs b k env) (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    ∃ (vs rs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧
      H.bindVals c.structs env s.dsts rs = some env₁ ∧ InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧
      HidInv c.structs (rfBlocks cx outBs) outBs outTys w₁ st₁' ∧ EnvC f cx us w₁ b (k + 1) env₁' env₁ ∧
      (∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]?) ∧ FoldsAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' st₁ ∧
      ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hnofold' : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is) :=
    fun G hG h => hnofold G hG ⟨h.1, Or.inr h.2⟩
  have hops := stmt_ops_rel F hb hr hs hpi hE hnf (F.hact_stmt hb hs hnofold')
  rw [hout] at hrun
  have hops' : ∀ o ∈ args, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ ValRel w.inj v' v :=
    fun o ho => hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
  rcases win_ucall hC hsi hg (S11a.renId cx.ren) hs₀ (S := storedBs (rfBlocks cx outBs) outBs) hid.sizes hops' hrun with
    ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
    ⟨vs, rs, rs', st₁, st₁', env₁', w₁, hvs, hCo, hle, hpr, hs₁, hfr, hv, hbind', hrest⟩
  · exact .inl ⟨vs, x, hx, hvs, hCo⟩
  · exact .inr (.inl ⟨vs, x, rfl, hvs, hCo⟩)
  · have hbind := bindVals_rel_in (env := env) hv hbind'
    have hkeep : ∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]? := fun x hx =>
      (bindVals_get hbind').1 x (fun hm => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact F.keep_fresh _ hx _ (decl_dst hmem (List.mem_of_getElem? hs) hd))
    refine .inr (.inr ⟨vs, rs, st₁, _, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁,
      hid.frame hpr (fun b' hb' hnp => hfr b' (mem_storedBs.mpr ⟨hb', hnp⟩)), ?_, hkeep, ?_, hrest⟩)
    · exact ((hE.mono hle).bind hv (fun d hd => F.dst_ne (decl_dst hmem (List.mem_of_getElem? hs) hd)
        (hnone d hd)) hbind' hbind).succ (F.hna hnofold')
    · have hRA' : RAt c cx outBs w₁ b (k + 1) env₁' _ st₁' :=
        RAt.call F hb hs hsi hFA.2 hle (fun R hR => (bindVals_get hbind).1 R.r (fun hm => by
            obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
            exact F.dsts_rfold hb hs hnr d hd R hR hdx))
          (fun R hR => hkeep R.h (Cx.keepIds_hid (F.rfoldH_mem hR)))
      by_cases hbe : b = cx.entry
      · exact FoldsAt.after hFA (F.call_after hb hs ⟨g, args, hsi⟩ hnofold' hbe)
          (fun G hG => hkeep G.q (F.keep_q hG)) hRA'
      · exact ⟨fun hb' => absurd hb' hbe, hRA'⟩

/-- A call of a function with a plan. -/
theorem step_pcall (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    {gp : SigPlan} (hplan : PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty} {b k : Nat}
    {blk : HBlock} {s : HStmt} {g : String} {args : List Operand} {hh : CallHint} {out r1 : List HStmt}
    {a₁ : Nat} {z₁ u₁ : List Nat} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hsi : s.inst = .base (.call g args)) (hg : sigMap.lookup g = some gp)
    (hwin : cx.callWin s g args gp hh out = .ok (r1, a₁, z₁, u₁)) (hzn : z₁.Nodup)
    (hzsub : ∀ x ∈ z₁, x ∈ zs) (hug : ∀ x ∈ u₁, x ∈ goneOf cx us)
    (hnofold : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = G.ia ∨ k = G.is)))
    (hnr : ∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia))
    {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO} (hs₀ : StRelW w st' st)
    (hid : HidInv c.structs (rfBlocks cx outBs) outBs outTys w st') (hE : EnvC f cx us w b k env' env)
    (hFA : FoldsAt c cx outBs w b k env' env st' st)
    (hpi : PointInv f c.structs b k env) (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    ∃ (vs rs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧
      H.bindVals c.structs env s.dsts rs = some env₁ ∧ InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧
      HidInv c.structs (rfBlocks cx outBs) outBs outTys w₁ st₁' ∧ EnvC f cx us w₁ b (k + 1) env₁' env₁ ∧
      (∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]?) ∧ FoldsAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' st₁ ∧
      ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hnofold' : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is) :=
    fun G hG h => hnofold G hG ⟨h.1, Or.inr h.2⟩
  obtain ⟨cps, newArgs, lds, al, hcp, hres, hout, hzs, -, hdt, hargl, hosl, hdsl, hdsn, hI2, hnfa⟩ :=
    callWin_spec hwin
  have hops := stmt_ops_rel F hb hr hs hpi hE
    (fun o ho x hx => hnfa o (by rw [hsi] at ho; simpa [HInst.ops, Inst.args] using ho) x hx)
    (F.hact_stmt hb hs hnofold')
  have hops' : ∀ o ∈ args, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (cx.rn o) = some v' ∧ ValRel w.inj v' v :=
    fun o ho => hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
  obtain ⟨vs, ys, hvs, hys, hrel⟩ := ops_forall₂ cx.rn args hops'
  have hzmem : ∀ x, x ∈ hh.os ++ hh.cs ++ hh.ds' ++ hh.ls → x ∈ z₁ := fun x hx => by rw [hzs]; exact hx
  have hfresh : ∀ x ∈ hh.os ++ hh.cs ++ hh.ds' ++ hh.ls, ∀ T, ¬ f.Decl x T := fun x hx T =>
    ObjLower.not_decl_of_lookup_none (F.extraFresh x (by
      simp only [extraOf, List.mem_append]; exact Or.inr (hzsub x (hzmem x hx)))) T
  have hfr : ∀ a' ∈ args, ∀ x ∈ (cx.rn a').ids, x ∉ hh.os ++ hh.cs := by
    intro a' ha' x hx hxm
    cases a' with
    | imm n v => simp [Cx.rn, renOp, Operand.ids] at hx
    | var y =>
      by_cases hy : ∃ p ∈ cx.ren, p.1 = y
      · obtain ⟨p, hp, hpy⟩ := hy
        have hrn : cx.rn (.var y) = .var p.2 := by
          show renOp (S11a.renId cx.ren) (.var y) = _
          simp only [renOp]
          rw [show S11a.renId cx.ren y = p.2 from rnId_some F.domNd hp hpy]
        rw [hrn] at hx
        simp only [Operand.ids, List.mem_singleton] at hx
        subst hx
        exact hI2 _ hxm p hp rfl
      · have hn : S11a.renId cx.ren y = y := rnId_none (fun p hp hpy => hy ⟨p, hp, hpy⟩)
        have hrn : cx.rn (.var y) = .var y := by
          show renOp (S11a.renId cx.ren) (.var y) = _
          simp only [renOp]
          rw [hn]
        rw [hrn] at hx
        simp only [Operand.ids, List.mem_singleton] at hx
        subst hx
        have hym : Operand.var x ∈ s.inst.args := by
          rw [← MemLeg.HInst.ops_eq_args, hsi]; simpa [HInst.ops, Inst.args] using ha'
        obtain ⟨T, hT⟩ := ObjLower.domAt_decl (ops_domAt F.hP hb hr hs (.var x) hym x rfl)
        exact hfresh x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hxm)))) T hT
  rcases win_pcall hC cx F.structs_eq hg hplan hwin hzn hs₀ (S := storedBs (rfBlocks cx outBs) outBs) hid.sizes hys hrel hfr hrun with
    ⟨x, hx, hCo⟩ | ⟨x, rfl, hCo⟩ |
    ⟨rs, st₁, w₁, env₃, st₁', lds', al', hCo, hle, hpr, hs₁, hfin, henv, hres', hfit, hlen, halias, hexec⟩
  · exact .inl ⟨vs, x, hx, hvs, hCo⟩
  · exact .inr (.inl ⟨vs, x, rfl, hvs, hCo⟩)
  · have hbind := bindVals_of_fitsEach (env := env) hlen hfit
    obtain ⟨f1, f2, f3, f4, f5⟩ := resultStmts_facts cx _ _ _ _ _ _ _ hres'
    have hdl : s.dsts.length = gp.rets.length := by
      have := congrArg List.length hdt
      simpa [SigPlan.inRets] using this
    have hdn' : ((s.dsts.zip gp.rets).map (·.1.1)) = s.dsts.map (·.1) := by
      have h0 := List.map_fst_zip (l₁ := s.dsts) (l₂ := gp.rets) (by omega)
      calc ((s.dsts.zip gp.rets).map (·.1.1))
          = ((s.dsts.zip gp.rets).map Prod.fst).map (fun d => d.1) := by rw [List.map_map]; rfl
        _ = s.dsts.map (·.1) := by rw [h0]
    have hdg : ∀ d ∈ s.dsts.map (·.1), d ∈ goneOf cx us := fun d hd => by
      rcases f2 d (by rw [hdn']; exact hd) with hal | hus
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hal
        have := Steps.mem_of_lookup (f1 p hp)
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, this, rfl⟩))))
      · exact hug d hus
    have henv' : ∀ x, x ∉ hh.os ++ hh.cs ++ hh.ds' ++ hh.ls → env₃[x]? = env'[x]? :=
      fun x hx => henv x (by rw [hzs]; exact hx)
    have hkeep : ∀ x ∈ cx.keepIds, env₃[x]? = env'[x]? := fun x hx =>
      henv' x (fun hxm => F.keep_not_zs x hx (hzsub x (hzmem x hxm)))
    refine .inr (.inr ⟨vs, rs, st₁, _, env₃, st₁', w₁, hvs, hCo, hbind, hle, hs₁,
      hid.frame hpr (fun b' hb' hnp => hfin b' (mem_storedBs.mpr ⟨hb', hnp⟩)), ?_, hkeep, ?_, hexec⟩)
    · exact (hE.call (cx := cx) (s := s) (h := hh) (us := u₁) (al := al') (rs := rs) hle
        ⟨rfl, F.domNd, F.imgNd, f1, fun d hd => f2 d (by rw [hdn']; exact hd), f3, f4,
          fun p hp => by rw [← hdn']; exact f5 p hp, hI2⟩ hdsn hdg (fun z hz T => hfresh z hz T)
        hbind henv' halias).succ (F.hna hnofold')
    · have hRA' : RAt c cx outBs w₁ b (k + 1) env₃ _ st₁' :=
        RAt.call F hb hs hsi hFA.2 hle (fun R hR => (bindVals_get hbind).1 R.r (fun hm => by
            obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
            exact F.dsts_rfold hb hs hnr d hd R hR hdx))
          (fun R hR => hkeep R.h (Cx.keepIds_hid (F.rfoldH_mem hR)))
      by_cases hbe : b = cx.entry
      · exact FoldsAt.after hFA (F.call_after hb hs ⟨g, args, hsi⟩ hnofold' hbe)
          (fun G hG => hkeep G.q (F.keep_q hG)) hRA'
      · exact ⟨fun hb' => absurd hb' hbe, hRA'⟩

/-! ## The body -/

/-- What the simulation of the statements `ss` of the input, against the output's `out`, gives: the
    input's run halts with an excuse, or as the output's does, or both run on to related states and
    environments (at the point `kend` of block `b`), the output's with the statements `rest` still to run. -/
def BodyRes (c : H.Ctx) (I : ExecutionEnv) (C C' : CallRel (HLang c I)) (f : HFunc) (cx : Cx) (us : List Nat)
    (env' : HEnv) (outBs : List Nat) (outTys : List Ty) (w : InjW) (b kend : Nat)
    (ss : List HStmt) (env : HEnv) (st : H.State) (rest : List HStmt) (bo : (HLang c I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  ∃ (env₂' env₂ : HEnv) (st₂ st₂' : H.State) (w₂ : InjW), InjW.le w w₂ ∧ StRelW w₂ st₂' st₂ ∧
    HidInv c.structs (rfBlocks cx outBs) outBs outTys w₂ st₂' ∧ EnvC f cx us w₂ b kend env₂' env₂ ∧
    FoldsAt c cx outBs w₂ b kend env₂' env₂ st₂' st₂ ∧ (∀ x ∈ cx.keepIds, env₂'[x]? = env'[x]?) ∧
    ExecBodyO (HLang c I) C env ss st (.cont env₂ st₂) ∧ ExecBodyO (HLang c I) C' env₂' rest st₂' bo

theorem body_sim (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    (hnd : outBs.Nodup) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (ss : List HStmt) {k kend : Nat} {out rest : List HStmt} {a₁ : Nat} {z u : List Nat},
      k + ss.length = kend → blk.body.drop k = ss → cx.body b k ss out = .ok (rest, a₁, z, u) → z.Nodup →
      (∀ x ∈ z, x ∈ zs) → (∀ x ∈ u, x ∈ goneOf cx us) →
      ∀ {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO}, StRelW w st' st →
        HidInv c.structs (rfBlocks cx outBs) outBs outTys w st' → EnvC f cx us w b k env' env →
        FoldsAt c cx outBs w b k env' env st' st →
        List.Forall₂ (fun h b' => env'[h]? = some (H.Val.ptr b' 0)) cx.hid outBs →
        PointInv f c.structs b k env → ExecBodyO (HLang c I) C' env' out st' bo →
        BodyRes c I C C' f cx us env' outBs outTys w b kend ss env st rest bo := by
  have hsm : cx.sigMap = sigMap := congrArg Cx.sigMap F.cxdef
  intro ss
  induction ss with
  | nil =>
    intro k kend out rest a₁ z u hk hss hbody hz hzex hug env' env st' st w bo hs₀ hid hE hFA hHE hpi hrun
    simp only [Cx.body, Except.ok.injEq, Prod.mk.injEq] at hbody
    obtain ⟨rfl, -, -, -⟩ := hbody
    have : k = kend := by simpa using hk
    subst this
    exact .inr (.inr ⟨env', env, st, st', w, InjW.le_refl w, hs₀, hid, hE, hFA, fun _ _ => rfl, .nil, hrun⟩)
  | cons s ss ih =>
    intro k kend out rest a₁ z u hk hss hbody hz hzex hug env' env st' st w bo hs₀ hid hE hFA hHE hpi hrun
    have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hs : blk.body[k]? = some s := by
      have := congrArg List.head? hss
      simpa [List.head?_drop] using this
    have hss' : blk.body.drop (k + 1) = ss := by
      have h : (blk.body.drop k).drop 1 = blk.body.drop (k + 1) := by
        first | simp [List.drop_drop] | (rw [List.drop_drop]; congr 1; omega) | simp [List.drop_add]
      rw [hss] at h
      simpa using h.symm
    have hk' : k + 1 + ss.length = kend := by simp only [List.length_cons] at hk; omega
    unfold Cx.body at hbody
    split at hbody
    · cases hbody
    rename_i r1 a₀ z₁ u₁ hw
    split at hbody
    · cases hbody
    rename_i rest' a' z' u' hbd
    simp only [Except.ok.injEq, Prod.mk.injEq] at hbody
    obtain ⟨rfl, -, rfl, rfl⟩ := hbody
    have hz₁ : z₁.Nodup := (List.nodup_append.mp hz).1
    have hz' : z'.Nodup := (List.nodup_append.mp hz).2.1
    have hzex₁ : ∀ x ∈ z₁, x ∈ zs := fun x hx => hzex x (List.mem_append.mpr (Or.inl hx))
    have hzex' : ∀ x ∈ z', x ∈ zs := fun x hx => hzex x (List.mem_append.mpr (Or.inr hx))
    have hug₁ : ∀ x ∈ u₁, x ∈ goneOf cx us := fun x hx => hug x (List.mem_append.mpr (Or.inl hx))
    have hug' : ∀ x ∈ u', x ∈ goneOf cx us := fun x hx => hug x (List.mem_append.mpr (Or.inr hx))
    have hHEkeep : ∀ {env₁' : HEnv}, (∀ x ∈ cx.keepIds, env₁'[x]? = env'[x]?) →
        List.Forall₂ (fun h b' => env₁'[h]? = some (H.Val.ptr b' 0)) cx.hid outBs := fun hkeep =>
      forall₂_imp_mem hHE fun h hh b' hb' => by rw [hkeep h (Cx.keepIds_hid hh)]; exact hb'
    rcases win_cases hw with
      ⟨G, hG, hbe, hkG, hsG, hrest, -, -, -⟩ | ⟨G, hG, hbe, hkG, hsG, hrest, -, -, -⟩ |
      ⟨R, hR, hbR, hkR, hsR, hrest, -, -, -, hnofoldR⟩ | ⟨hnofold, hnr, hcases⟩
    · -- the allocation of an entry fold's root: the input allocates, the output does nothing
      subst hrest
      obtain ⟨st₁, hst, hbind, hs₁, hFA₁⟩ := win_falloc F hb hs hG hbe hkG hsG hs₀ hFA
      have hfold' : ∀ G' ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G'.is) := fun G' hG' h => by
        have := F.foldIsIa G' hG' G hG
        omega
      have hE₁ : EnvC f cx us w b (k + 1) env' (env.insert G.r (.ptr st.blocks.size 0)) :=
        ((hE.insertIn (d := G.r) (.ptr st.blocks.size 0) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_map.mpr ⟨(G.r, G.q), (F.folds G hG).ren, rfl⟩)))))
          (fun p hp hpx => by
            obtain rfl : p = (G.r, G.q) := (List.inj_on_of_nodup_map F.domNd hp (F.folds G hG).ren hpx)
            refine ⟨hbe, ?_⟩
            show k < cx.hints.act G.r
            rw [F.act_fold hG]
            have := (F.folds G hG).lt
            omega)).succ (F.hna hfold'))
      have hpi₁ := point_succ F.hP hb hs hpi hbind
      rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid hE₁ hFA₁ hHE hpi₁ hrun with
        ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
      · exact .inl ⟨x, hx, .step hst hbind hex⟩
      · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
      · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, .step hst hbind hex, hrest₂⟩)
    · -- the store of an entry fold's parameter: the input stores it in the root, which is paired with the
      -- output's block
      subst hrest
      obtain ⟨st₁, w₁, bq, br, hst, hle, hpr, hnL, hnR, hs₁, hid₁, hq, hr', hmap, hFA₁⟩ :=
        win_fstore F (s := s) hG hbe hkG (by rw [hsG, F.structs_eq]) hs₀ hid hFA
      have hbind : H.bindVals c.structs env s.dsts [] = some env := by
        subst hsG
        simpa [storeStmt] using bindVals_of_fitsEach (structs := c.structs) (env := env) (ds := []) (vs := [])
          rfl (by simp [H.Val.fitsEach])
      have hE₁ : EnvC f cx us w₁ b (k + 1) env' env :=
        (hE.mono hle).activate (p₀ := (G.r, G.q)) (F.folds G hG).ren
          (by show cx.hints.act G.r = k + 1; rw [F.act_fold hG, hkG])
          (fun p hp hpa => by
            rcases F.act_spec p hp with h0 | ⟨G', hG', rfl, hGa⟩
            · omega
            · have : G'.is = G.is := by omega
              have hGG : G' = G := List.inj_on_of_nodup_map F.foldIs_nd hG' hG this
              rw [hGG])
          (fun v hv => by
            have hv' : env[G.r]? = some v := hv
            rw [hr'] at hv'
            obtain rfl := Option.some.inj hv'
            exact ⟨.ptr bq 0, hq, .ptr hmap⟩)
      have hpi₁ := point_succ F.hP hb hs hpi hbind
      rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hFA₁ hHE hpi₁ hrun with
        ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
      · exact .inl ⟨x, hx, .step hst hbind hex⟩
      · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
      · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂,
          .step hst hbind hex, hrest₂⟩)
    · -- the allocation of a return fold's root: the input allocates it, paired with the output's block of the
      -- hidden output
      subst hrest
      have hpd : ∀ bh, env'[R.h]? = some (H.Val.ptr bh 0) → bh ∈ rfBlocks cx outBs := fun bh hq =>
        (rfBlocksOf_iff (cx.hints.rfolds.map fun R' : RFold => R'.h) hHE hnd R.h (F.rfoldH_mem hR) bh hq).mpr
          (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨R, hR, rfl⟩))
      obtain ⟨st₁, w₁, bh, br, hst, hbind, hle, hpr, hnL, hnR, hs₁, hid₁, hq, hbr, hmap, hFA₁⟩ :=
        win_ralloc F hb hs hR hbR hkR hsR hpd hnofoldR hs₀ hid hFA
      have hfold' : ∀ G' ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G'.is) := fun G' hG' h =>
        hnofoldR G' hG' ⟨h.1, Or.inr h.2⟩
      have hE₁ : EnvC f cx us w₁ b (k + 1) env' (env.insert R.r (.ptr st.blocks.size 0)) :=
        (((hE.mono hle).bindAlias F.domNd (p := (R.r, R.h)) (F.rfolds R hR).ren
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map.mpr ⟨(R.r, R.h), (F.rfolds R hR).ren, rfl⟩)))))
          (v' := .ptr bh 0) (v := .ptr st.blocks.size 0) (by rw [← hbr]; exact .ptr hmap) hq).succ (F.hna hfold'))
      have hpi₁ := point_succ F.hP hb hs hpi hbind
      rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hFA₁ hHE hpi₁ hrun with
        ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
      · exact .inl ⟨x, hx, .step hst hbind hex⟩
      · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
      · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂,
          .step hst hbind hex, hrest₂⟩)
    · have hnofold' : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is) :=
        fun G hG h => hnofold G hG ⟨h.1, Or.inr h.2⟩
      rcases hcases with ⟨g, args, gp, hh, hsi, hl, hwin⟩ | ⟨hkw, hcall⟩
      · -- a call of a function with a plan
        have hg : sigMap.lookup g = some gp := by rw [← hsm]; exact hl
        have hcs : hSyn.call? s = some (g, args) := hSyn_call.mpr hsi
        rcases step_pcall hC F (hPlans g gp hg) hb hr hs hsi hg hwin hz₁ hzex₁ hug₁ hnofold hnr hs₀ hid hE hFA hpi
          hrun with ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
          ⟨vs, rs, st₁, env₁, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁, hid₁, hE₁, hkeep, hFA₁, hrest⟩
        · exact .inl ⟨x, hx, .callHalt hcs hvs hCo⟩
        · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hCo⟩)
        · have hpi₁ := point_succ F.hP hb hs hpi hbind
          rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hFA₁ (hHEkeep hkeep) hpi₁ hrest with
            ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
          · exact .inl ⟨x, hx, .call hcs hvs hCo hbind hex⟩
          · exact .inr (.inl ⟨x, rfl, .call hcs hvs hCo hbind hex⟩)
          · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, hFA₂,
              fun x hx => (hkeep₂ x hx).trans (hkeep x hx), .call hcs hvs hCo hbind hex, hrest₂⟩)
      · obtain ⟨hout, -, -, -, hnone, hnf⟩ := keptWin_spec hkw
        by_cases hcl : ∃ g args, s.inst = .base (.call g args)
        · obtain ⟨g, args, hsi⟩ := hcl
          have hg : sigMap.lookup g = none := by rw [← hsm]; exact hcall g args hsi
          have hcs : hSyn.call? s = some (g, args) := hSyn_call.mpr hsi
          rcases step_ucall hC F hb hr hs hsi hg hout hnone hnf hnofold hnr hs₀ hid hE hFA hpi hrun with
            ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
            ⟨vs, rs, st₁, env₁, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁, hid₁, hE₁, hkeep, hFA₁, hrest⟩
          · exact .inl ⟨x, hx, .callHalt hcs hvs hCo⟩
          · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hCo⟩)
          · have hpi₁ := point_succ F.hP hb hs hpi hbind
            rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hFA₁ (hHEkeep hkeep) hpi₁ hrest with
              ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
            · exact .inl ⟨x, hx, .call hcs hvs hCo hbind hex⟩
            · exact .inr (.inl ⟨x, rfl, .call hcs hvs hCo hbind hex⟩)
            · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, hFA₂,
                fun x hx => (hkeep₂ x hx).trans (hkeep x hx), .call hcs hvs hCo hbind hex, hrest₂⟩)
        · have hnc : ∀ g as, s.inst ≠ .base (.call g as) := fun g as h => hcl ⟨g, as, h⟩
          rcases step_kept F hb hr hs hnc hout hnone hnf hnofold hnr hs₀ hid hE hFA hpi hrun with
            ⟨x, rfl, hst⟩ | ⟨vs, st₁, env₁, env₁', st₁', w₁, hst, hbind, hle, hs₁, hid₁, hE₁, hkeep, hFA₁, hrest⟩
          · exact .inr (.inl ⟨x, rfl, .halt hst⟩)
          · have hpi₁ := point_succ F.hP hb hs hpi hbind
            rcases ih hk' hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hFA₁ (hHEkeep hkeep) hpi₁ hrest with
              ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hFA₂, hkeep₂, hex, hrest₂⟩
            · exact .inl ⟨x, hx, .step hst hbind hex⟩
            · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
            · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, hFA₂,
                fun x hx => (hkeep₂ x hx).trans (hkeep x hx), .step hst hbind hex, hrest₂⟩)

end steps

end Fe.Sonatina.Stage3.Place.ObjByval
