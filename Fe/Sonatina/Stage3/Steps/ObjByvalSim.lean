import Fe.Sonatina.Stage3.Steps.ObjByvalStep

/-!
# The simulation of a body (`s3/s4b`)

The output's statements against the input's, window by window: a statement the pass keeps (`step_kept`), a
call of a function it does not plan (`step_ucall`), a call of one it does (`step_pcall`, through
`win_pcall`).  `body_sim` runs the input's statements from the output's `out`, leaving the statements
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
    (hnone : ∀ d ∈ s.dsts, cx.ren.lookup d.1 = none) {env' env : HEnv} {st' st : H.State} {w : InjW}
    {bo : (HLang c I).BO} (hs₀ : StRelW w st' st) (hid : HidInv c.structs outBs outTys w st')
    (hE : EnvB f (goneOf cx us) cx.ren w env' env) (hpi : PointInv f c.structs b k env)
    (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ x, bo = .halt x ∧ HStep c I env st s (.halt x)) ∨
    ∃ (vs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      HStep c I env st s (.ok vs st₁) ∧ H.bindVals c.structs env s.dsts vs = some env₁ ∧
      InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧ HidInv c.structs outBs outTys w₁ st₁' ∧
      EnvB f (goneOf cx us) cx.ren w₁ env₁' env₁ ∧ (∀ x ∈ cx.hid, env₁'[x]? = env'[x]?) ∧
      ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hops := stmt_ops_rel F hb hr hs hpi hE
  rw [hout] at hrun
  rcases win_kept (S11a.renId cx.ren) hnc hs₀ hops hrun with
    ⟨x, rfl, hst⟩ | ⟨vs, vs', st₁, st₁', env₁', w₁, hst, hle, hpr, hv, hs₁, hfr, hbind', hrest⟩
  · exact .inl ⟨x, rfl, hst⟩
  · have hbind := bindVals_rel_in (env := env) hv hbind'
    refine .inr ⟨vs, st₁, _, env₁', st₁', w₁, hst, hbind, hle, hs₁, hid.frame_all hpr hfr, ?_, ?_, hrest⟩
    · exact (hE.mono hle).bind hv (fun d hd => F.dst_ne (decl_dst hmem (List.mem_of_getElem? hs) hd)
        (hnone d hd)) hbind' hbind
    · intro x hx
      exact (bindVals_get hbind').1 x (fun hm => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact F.hid_fresh _ hx _ (decl_dst hmem (List.mem_of_getElem? hs) hd))

/-- A call of a function the pass does not plan. -/
theorem step_ucall (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    {outBs : List Nat} {outTys : List Ty} {b k : Nat} {blk : HBlock} {s : HStmt} {g : String}
    {args : List Operand} {out r1 : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hsi : s.inst = .base (.call g args)) (hg : sigMap.lookup g = none)
    (hout : out = s.mapOps cx.rn :: r1) (hnone : ∀ d ∈ s.dsts, cx.ren.lookup d.1 = none)
    {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO} (hs₀ : StRelW w st' st)
    (hid : HidInv c.structs outBs outTys w st') (hE : EnvB f (goneOf cx us) cx.ren w env' env)
    (hpi : PointInv f c.structs b k env) (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    ∃ (vs rs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧
      H.bindVals c.structs env s.dsts rs = some env₁ ∧ InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧
      HidInv c.structs outBs outTys w₁ st₁' ∧ EnvB f (goneOf cx us) cx.ren w₁ env₁' env₁ ∧
      (∀ x ∈ cx.hid, env₁'[x]? = env'[x]?) ∧ ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hops := stmt_ops_rel F hb hr hs hpi hE
  rw [hout] at hrun
  have hops' : ∀ o ∈ args, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ ValRel w.inj v' v :=
    fun o ho => hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
  rcases win_ucall hC hsi hg (S11a.renId cx.ren) hs₀ (S := outBs) hid.sizes hops' hrun with
    ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
    ⟨vs, rs, rs', st₁, st₁', env₁', w₁, hvs, hCo, hle, hpr, hs₁, hfr, hv, hbind', hrest⟩
  · exact .inl ⟨vs, x, hx, hvs, hCo⟩
  · exact .inr (.inl ⟨vs, x, rfl, hvs, hCo⟩)
  · have hbind := bindVals_rel_in (env := env) hv hbind'
    refine .inr (.inr ⟨vs, rs, st₁, _, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁,
      hid.frame hpr fun b' hb' => hfr b' hb', ?_, ?_, hrest⟩)
    · exact (hE.mono hle).bind hv (fun d hd => F.dst_ne (decl_dst hmem (List.mem_of_getElem? hs) hd)
        (hnone d hd)) hbind' hbind
    · intro x hx
      exact (bindVals_get hbind').1 x (fun hm => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact F.hid_fresh _ hx _ (decl_dst hmem (List.mem_of_getElem? hs) hd))

/-- A call of a function with a plan. -/
theorem step_pcall (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    {gp : SigPlan} (hplan : PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty} {b k : Nat}
    {blk : HBlock} {s : HStmt} {g : String} {args : List Operand} {hh : CallHint} {out r1 : List HStmt}
    {a₁ : Nat} {z₁ u₁ : List Nat} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hsi : s.inst = .base (.call g args)) (hg : sigMap.lookup g = some gp)
    (hwin : cx.callWin s g args gp hh out = .ok (r1, a₁, z₁, u₁)) (hzn : z₁.Nodup)
    (hzsub : ∀ x ∈ z₁, x ∈ zs) (hug : ∀ x ∈ u₁, x ∈ goneOf cx us)
    {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO} (hs₀ : StRelW w st' st)
    (hid : HidInv c.structs outBs outTys w st') (hE : EnvB f (goneOf cx us) cx.ren w env' env)
    (hpi : PointInv f c.structs b k env) (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ (vs : List H.Val) (x : Outcome), (HLang c I).Excuse x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    (∃ (vs : List H.Val) (x : Outcome), bo = .halt x ∧ args.mapM (H.evalOp env) = some vs ∧
      C g vs st (.halt x)) ∨
    ∃ (vs rs : List H.Val) (st₁ : H.State) (env₁ env₁' : HEnv) (st₁' : H.State) (w₁ : InjW),
      args.mapM (H.evalOp env) = some vs ∧ C g vs st (.ret rs st₁) ∧
      H.bindVals c.structs env s.dsts rs = some env₁ ∧ InjW.le w w₁ ∧ StRelW w₁ st₁' st₁ ∧
      HidInv c.structs outBs outTys w₁ st₁' ∧ EnvB f (goneOf cx us) cx.ren w₁ env₁' env₁ ∧
      (∀ x ∈ cx.hid, env₁'[x]? = env'[x]?) ∧ ExecBodyO (HLang c I) C' env₁' r1 st₁' bo := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hops := stmt_ops_rel F hb hr hs hpi hE
  have hops' : ∀ o ∈ args, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (cx.rn o) = some v' ∧ ValRel w.inj v' v :=
    fun o ho => hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
  obtain ⟨vs, ys, hvs, hys, hrel⟩ := ops_forall₂ cx.rn args hops'
  obtain ⟨cps, newArgs, lds, al, hcp, hres, hout, hzs, -, hdt, hargl, hosl, hdsl, hdsn, hI2⟩ :=
    callWin_spec hwin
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
  rcases win_pcall hC cx hg hplan hwin hzn hs₀ (S := outBs) hid.sizes hys hrel hfr hrun with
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
    refine .inr (.inr ⟨vs, rs, st₁, _, env₃, st₁', w₁, hvs, hCo, hbind, hle, hs₁,
      hid.frame hpr (fun b' hb' => hfin b' hb'), ?_, fun x hx => henv' x ?_, hexec⟩)
    · exact hE.call (cx := cx) (s := s) (h := hh) (us := u₁) (al := al') (rs := rs) hle
        ⟨rfl, F.domNd, F.imgNd, f1, fun d hd => f2 d (by rw [hdn']; exact hd), f3, f4,
          fun p hp => by rw [← hdn']; exact f5 p hp, hI2⟩ hdsn hdg (fun z hz T => hfresh z hz T)
        hbind henv' halias
    · intro hxm
      exact F.hid_not_zs x hx (hzsub x (hzmem x hxm))

/-! ## The body -/

/-- What the simulation of the statements `ss` of the input, against the output's `out`, gives: the
    input's run halts with an excuse, or as the output's does, or both run on to related states and
    environments, the output's with the statements `rest` still to run. -/
def BodyRes (c : H.Ctx) (I : ExecutionEnv) (C C' : CallRel (HLang c I)) (f : HFunc) (gone : List Nat)
    (ren : List (Nat × Nat)) (keep : List Nat) (env' : HEnv) (outBs : List Nat) (outTys : List Ty) (w : InjW)
    (ss : List HStmt) (env : HEnv) (st : H.State) (rest : List HStmt) (bo : (HLang c I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C env ss st (.halt x)) ∨
  ∃ (env₂' env₂ : HEnv) (st₂ st₂' : H.State) (w₂ : InjW), InjW.le w w₂ ∧ StRelW w₂ st₂' st₂ ∧
    HidInv c.structs outBs outTys w₂ st₂' ∧ EnvB f gone ren w₂ env₂' env₂ ∧ (∀ x ∈ keep, env₂'[x]? = env'[x]?) ∧
    ExecBodyO (HLang c I) C env ss st (.cont env₂ st₂) ∧ ExecBodyO (HLang c I) C' env₂' rest st₂' bo

theorem body_sim (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (ss : List HStmt) {k : Nat} {out rest : List HStmt} {a₁ : Nat} {z u : List Nat},
      blk.body.drop k = ss → cx.body b k ss out = .ok (rest, a₁, z, u) → z.Nodup →
      (∀ x ∈ z, x ∈ zs) → (∀ x ∈ u, x ∈ goneOf cx us) →
      ∀ {env' env : HEnv} {st' st : H.State} {w : InjW} {bo : (HLang c I).BO}, StRelW w st' st →
        HidInv c.structs outBs outTys w st' → EnvB f (goneOf cx us) cx.ren w env' env →
        PointInv f c.structs b k env → ExecBodyO (HLang c I) C' env' out st' bo →
        BodyRes c I C C' f (goneOf cx us) cx.ren cx.hid env' outBs outTys w ss env st rest bo := by
  have hsm : cx.sigMap = sigMap := congrArg Cx.sigMap F.cxdef
  intro ss
  induction ss with
  | nil =>
    intro k out rest a₁ z u hss hbody hz hzex hug env' env st' st w bo hs₀ hid hE hpi hrun
    simp only [Cx.body, Except.ok.injEq, Prod.mk.injEq] at hbody
    obtain ⟨rfl, -, -, -⟩ := hbody
    exact .inr (.inr ⟨env', env, st, st', w, InjW.le_refl w, hs₀, hid, hE, fun _ _ => rfl, .nil, hrun⟩)
  | cons s ss ih =>
    intro k out rest a₁ z u hss hbody hz hzex hug env' env st' st w bo hs₀ hid hE hpi hrun
    have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hs : blk.body[k]? = some s := by
      have := congrArg List.head? hss
      simpa [List.head?_drop] using this
    have hss' : blk.body.drop (k + 1) = ss := by
      have h : (blk.body.drop k).drop 1 = blk.body.drop (k + 1) := by
        first | simp [List.drop_drop] | (rw [List.drop_drop]; congr 1; omega) | simp [List.drop_add]
      rw [hss] at h
      simpa using h.symm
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
    rcases win_cases F.nofolds.1 F.nofolds.2 hw with ⟨g, args, gp, hh, hsi, hl, hwin⟩ | ⟨hkw, hcall⟩
    · -- a call of a function with a plan
      have hg : sigMap.lookup g = some gp := by rw [← hsm]; exact hl
      have hcs : hSyn.call? s = some (g, args) := hSyn_call.mpr hsi
      rcases step_pcall hC F (hPlans g gp hg) hb hr hs hsi hg hwin hz₁ hzex₁ hug₁ hs₀ hid hE hpi hrun with
        ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
        ⟨vs, rs, st₁, env₁, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁, hid₁, hE₁, hkeep, hrest⟩
      · exact .inl ⟨x, hx, .callHalt hcs hvs hCo⟩
      · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hCo⟩)
      · have hpi₁ := point_succ F.hP hb hs hpi hbind
        rcases ih hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hpi₁ hrest with
          ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hkeep₂, hex, hrest₂⟩
        · exact .inl ⟨x, hx, .call hcs hvs hCo hbind hex⟩
        · exact .inr (.inl ⟨x, rfl, .call hcs hvs hCo hbind hex⟩)
        · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, fun x hx => (hkeep₂ x hx).trans (hkeep x hx),
            .call hcs hvs hCo hbind hex, hrest₂⟩)
    · obtain ⟨hout, -, -, -, hnone, -⟩ := keptWin_spec hkw
      by_cases hcl : ∃ g args, s.inst = .base (.call g args)
      · obtain ⟨g, args, hsi⟩ := hcl
        have hg : sigMap.lookup g = none := by rw [← hsm]; exact hcall g args hsi
        have hcs : hSyn.call? s = some (g, args) := hSyn_call.mpr hsi
        rcases step_ucall hC F hb hr hs hsi hg hout hnone hs₀ hid hE hpi hrun with
          ⟨vs, x, hx, hvs, hCo⟩ | ⟨vs, x, rfl, hvs, hCo⟩ |
          ⟨vs, rs, st₁, env₁, env₁', st₁', w₁, hvs, hCo, hbind, hle, hs₁, hid₁, hE₁, hkeep, hrest⟩
        · exact .inl ⟨x, hx, .callHalt hcs hvs hCo⟩
        · exact .inr (.inl ⟨x, rfl, .callHalt hcs hvs hCo⟩)
        · have hpi₁ := point_succ F.hP hb hs hpi hbind
          rcases ih hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hpi₁ hrest with
            ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hkeep₂, hex, hrest₂⟩
          · exact .inl ⟨x, hx, .call hcs hvs hCo hbind hex⟩
          · exact .inr (.inl ⟨x, rfl, .call hcs hvs hCo hbind hex⟩)
          · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, fun x hx => (hkeep₂ x hx).trans (hkeep x hx),
              .call hcs hvs hCo hbind hex, hrest₂⟩)
      · have hnc : ∀ g as, s.inst ≠ .base (.call g as) := fun g as h => hcl ⟨g, as, h⟩
        rcases step_kept F hb hr hs hnc hout hnone hs₀ hid hE hpi hrun with
          ⟨x, rfl, hst⟩ | ⟨vs, st₁, env₁, env₁', st₁', w₁, hst, hbind, hle, hs₁, hid₁, hE₁, hkeep, hrest⟩
        · exact .inr (.inl ⟨x, rfl, .halt hst⟩)
        · have hpi₁ := point_succ F.hP hb hs hpi hbind
          rcases ih hss' hbd hz' hzex' hug' hs₁ hid₁ hE₁ hpi₁ hrest with
            ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e₂', e₂, st₂, st₂', w₂, hle₂, hs₂, hid₂, hE₂, hkeep₂, hex, hrest₂⟩
          · exact .inl ⟨x, hx, .step hst hbind hex⟩
          · exact .inr (.inl ⟨x, rfl, .step hst hbind hex⟩)
          · exact .inr (.inr ⟨e₂', e₂, st₂, st₂', w₂, InjW.le_trans hle hle₂, hs₂, hid₂, hE₂, fun x hx => (hkeep₂ x hx).trans (hkeep x hx),
              .step hst hbind hex, hrest₂⟩)

end steps

end Fe.Sonatina.Stage3.Place.ObjByval
