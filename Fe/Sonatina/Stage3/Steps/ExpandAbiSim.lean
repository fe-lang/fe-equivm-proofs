import Fe.Sonatina.Stage3.Steps.ExpandAbiBind
import Fe.Sonatina.Stage3.Steps.MemLegFunc
import Fe.Sonatina.Cfg.Trim

/-!
# The simulation of the aggregate ABI expansion (`s3/s5`)

A pair of functions the checker accepts is a `FuncSimConv` at the conventions of the plans:

* `planConv`: a function with a plan takes the leaves of its input's arguments and returns the
  leaves of its input's results; `kOf` is the table of conventions of a section (the identity
  convention for a function with no plan).
* `matchCall_exec`: a call of a function with a plan in the input, in the output the call with
  the leaves of its arguments and the rebuilt results; the callee's answer comes through the
  convention.
* the block-by-block simulation (`Sim2`) and the function (`FuncSimConv`).
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg
  (aggLeaves aggLeaves_value stmtAt_of_hblock uniqueDefs_of root_anc ops_domAt)

/-- The call convention of a function with a plan: the output takes the leaves of the input's
    arguments and returns those of the input's results, which fit the plan's types. -/
def planConv (c : H.Ctx) (I : ExecutionEnv) (plan : SigPlan) : Conv (Rel2.eqH c c I) where
  pre _ cl := List.Forall₂ (fun v T => v.fitsIn c.structs T = true) cl.args plan.inParams ∧
    cl.args' = H.Val.leavesAll cl.args ∧ cl.st' = cl.st
  rv _ _ _ r := List.Forall₂ (fun v T => v.fitsIn c.structs T = true) r.vals plan.inRets ∧
    r.vals' = H.Val.leavesAll r.vals

/-- The conventions of a section whose functions' plans are `sigMap`: a function with no plan keeps
    the identity convention. -/
def kOf (c : H.Ctx) (I : ExecutionEnv) (sigMap : List (String × SigPlan)) (g : String) :
    Conv (Rel2.eqH c c I) :=
  match sigMap.lookup g with
  | some plan => planConv c I plan
  | none => Conv.id _

theorem kOf_some {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)} {g : String}
    {plan : SigPlan} (h : sigMap.lookup g = some plan) : kOf c I sigMap g = planConv c I plan := by
  simp [kOf, h]

theorem kOf_none {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)} {g : String}
    (h : sigMap.lookup g = none) : kOf c I sigMap g = Conv.id _ := by
  simp [kOf, h]

/-- The keys of the input: what it defines. -/
def keysOf (f : HFunc) : List Nat := (Steps.defList f.skel).map (·.1)

/-- What a simulation of `f` by `f'` fixes: both in strict SSA form, the renaming one-to-one on the
    input's definitions, the output's calls answered below the input's through the conventions. -/
structure Good (c : H.Ctx) (I : ExecutionEnv) (sigMap : List (String × SigPlan)) (f f' : HFunc)
    (ren : List (Nat × Nat)) (C' C : CallRel (HLang c I)) : Prop where
  hP : hPre f = true
  hP' : hPre f' = true
  inj : Inj1 (keysOf f) (S11a.renId ren)
  hC : CallLeConv (kOf c I sigMap) C' C

theorem Good.out {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)} {f f' : HFunc}
    {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)} (G : Good c I sigMap f f' ren C' C)
    {b : Nat} {B' : HBlock} (hb' : f'.block? b = some B')
    (hr' : (f'.dom.reach.find? b).isSome = true) : OutCtx c f' (outOf c.structs ren f f') b B' :=
  ⟨G.hP', rfl, rfl, rfl, rfl, hb', hr'⟩

theorem stmt_dst_key {f : HFunc} (hP : hPre f = true) {b j : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {s : HStmt} (hs : blk.body[j]? = some s) {d : Nat × Ty}
    (hd : d ∈ s.dsts) : d.1 ∈ keysOf f :=
  domAt_key (domAt_result hP (stmtAt_of_hblock hb hs (List.mem_map_of_mem hd)))

/-- A call of a function with a plan, in the input and in the output: the input's call runs on the
    arguments' values and the output's window runs the call on their leaves; the callee answers
    through its convention, the results are rebuilt, and the environments are related again. -/
theorem matchCall_exec {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {b : Nat} {blk B' : HBlock}
    (hb : f.block? b = some blk) (hb' : f'.block? b = some B')
    (hr : (f.dom.reach.find? b).isSome = true) (hr' : (f'.dom.reach.find? b).isSome = true)
    {j k k₂ m : Nat} {s : HStmt} {g : String} {args : List Operand} {plan : SigPlan}
    (hs : blk.body[j]? = some s) (hI : s.inst = .base (.call g args))
    (hpl : sigMap.lookup g = some plan)
    (hmc : matchCall (outOf c.structs ren f f') f.decls ren b B'.body k s g args plan = .ok (k₂, m))
    {e env : HEnv} {st : H.State} {bo : (HLang c I).BO}
    (hpi : PointInv f c.structs b j e) (hre : REnv (keysOf f) (S11a.renId ren) env e)
    (hok : AggOk c f' b k env)
    (hrun : ExecBodyO (HLang c I) C' env (B'.body.drop k) st bo) :
    (∃ (e₁ env₃ : HEnv) (st₁ : H.State) (vs rs : List H.Val), args.mapM (H.evalOp e) = some vs ∧
        C g vs st (.ret rs st₁) ∧ H.bindVals c.structs e s.dsts rs = some e₁ ∧
        ExecBodyO (HLang c I) C' env₃ (B'.body.drop k₂) st₁ bo ∧
        REnv (keysOf f) (S11a.renId ren) env₃ e₁ ∧ AggOk c f' b k₂ env₃) ∨
    (∃ (x : (HLang c I).H) (vs : List H.Val), args.mapM (H.evalOp e) = some vs ∧
        C g vs st (.halt x) ∧ (bo = .halt x ∨ (HLang c I).Excuse x)) := by
  obtain ⟨hty, k₁, newArgs, dsts', hE, hcall, hty', hRW⟩ := matchCall_spec hmc
  have O := G.out hb' hr'
  have hR : (outOf c.structs ren f f').imgs = Steps.NatMap.ofList
      ((keysOf f).map fun k => (S11a.renId ren k, ())) := rfl
  have hargs : s.inst.args = args := by rw [hI]; rfl
  have huses := stmt_uses G.hP hb hr hs hpi
  obtain ⟨vs, hvs⟩ := mapM_exists_of_forall (f := H.evalOp e) (l := args) (fun o ho => by
    obtain ⟨v, hv, -⟩ := huses o (by rw [hargs]; exact ho)
    exact ⟨v, hv⟩)
  have hfit : List.Forall₂ (fun v T => v.fitsIn c.structs T = true) vs plan.inParams :=
    mapM_forall₂_fits (expandOps_opFits hE) (fun o ho => huses o (by rw [hargs]; exact ho)) hvs
  have hkeys : ∀ o ∈ args, ∀ x, o = .var x → x ∈ keysOf f := fun o ho x hx =>
    domAt_key (ops_domAt G.hP hb hr hs o (by rw [hargs]; exact ho) x hx)
  obtain ⟨env₁, hwon, hrun₁, hops, -⟩ := expandOps_exec O C' f.decls ren (keysOf f) hR e args
    plan.inParams k [] k₁ newArgs env st bo vs [] hE hvs hfit hkeys hre rfl
    (fun o ho => by simp at ho) hok hrun
  rw [drop_cons_of_getElem? hcall] at hrun₁
  obtain ⟨vs', hvs', hres⟩ := ConvTests.execBodyO_call.mp hrun₁
  obtain rfl : vs' = H.Val.leavesAll vs := by
    rw [hops] at hvs'
    simpa using (Option.some.inj hvs').symm
  have hpre : (kOf c I sigMap g).pre () ⟨H.Val.leavesAll vs, st, vs, st⟩ := by
    rw [kOf_some hpl]
    exact ⟨hfit, rfl, rfl⟩
  rcases hres with ⟨rs', st₁', env₂, hc', hbind', hrun₂⟩ | ⟨x, hc', rfl⟩
  · obtain ⟨o, hco, href⟩ := G.hC g () ⟨H.Val.leavesAll vs, st, vs, st⟩ _ hpre hc'
    rw [kOf_some hpl] at href
    rcases href with ⟨x, rfl, hx⟩ | hpost
    · exact .inr ⟨x, vs, hvs, hco, .inr hx⟩
    cases o with
    | halt y => exact hpost.elim
    | ret rs st₁ =>
      obtain ⟨ρ₁, hle, hst, hfitrs, hrs⟩ := hpost
      obtain rfl : st₁' = st₁ := hst
      obtain rfl : rs' = H.Val.leavesAll rs := hrs
      have hfit₂ : List.Forall₂ (fun d v => v.fitsIn c.structs d.2 = true) s.dsts rs := by
        rw [← hty] at hfitrs
        exact forall₂_swap (List.forall₂_map_right_iff.mp hfitrs)
      obtain ⟨e₁, hbind⟩ := bindVals_exists (env := e) hfit₂
      have hnd' : (dsts'.map (·.1)).Nodup := stmt_dsts_nodup G.hP' hb' hcall
      have hndS : (s.dsts.map (·.1)).Nodup := stmt_dsts_nodup G.hP hb hs
      have hleaf : dsts'.mapM (fun p => env₂[p.1]?) = some (H.Val.leavesAll rs) :=
        bindVals_mapM hbind' hnd'
      have hdom : ∀ p ∈ dsts', DomAt f'.skel f'.dom b (k₁ + 1) p.1 := fun p hp =>
        domAt_result G.hP' (stmtAt_of_hblock hb' hcall (List.mem_map_of_mem hp))
      have hwon₁ := hwon.excl (excl' := s.dsts.map fun p => S11a.renId ren p.1) (by simp)
      have hwon₂ : Won c f' (outOf c.structs ren f f') b (s.dsts.map fun p => S11a.renId ren p.1)
          env₁ k₁ env₂ (k₁ + 1) :=
        Won.of_step O hcall hbind' hwon.agg (fun ty args' h => by simp at h) (fun d hd => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
          exact resultWin_dsts _ _ _ _ hRW p hp)
      obtain ⟨env₃, hwon₃, hrun₃, hrel, hdoms⟩ := resultWin_exec O C' ren s.dsts dsts' (k₁ + 1) k₂ m
        env₂ st₁' bo rs hRW hfit₂ hleaf hdom hwon₂.agg hrun₂
      have hw := (hwon₁.trans hwon₂).trans hwon₃
      refine .inl ⟨e₁, env₃, st₁', vs, rs, hvs, hco, hbind, hrun₃, ?_, hwon₃.agg⟩
      intro x hx v hv
      by_cases hxd : x ∈ s.dsts.map (·.1)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
        have h1 : List.Forall₂ (fun p v => e₁[p.1]? = some v) s.dsts rs :=
          forall₂_of_mapM (bindVals_mapM hbind hndS)
        obtain ⟨v', hv1, hv2⟩ := forall₂_two h1 hrel d hd
        obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv1)
        exact hv2
      · have hne : S11a.renId ren x ∉ s.dsts.map (fun p => S11a.renId ren p.1) := by
          intro hm
          obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
          exact hxd (List.mem_map.mpr ⟨d, hd, G.inj d.1 (stmt_dst_key G.hP hb hs hd) x hx hdx⟩)
        rw [hw.frameImg _ (by rw [hR]; exact imgs_isSome hx) hne]
        exact hre x hx v (by rw [← (bindVals_get hbind).1 x hxd]; exact hv)
  · obtain ⟨o, hco, href⟩ := G.hC g () ⟨H.Val.leavesAll vs, st, vs, st⟩ _ hpre hc'
    rw [kOf_some hpl] at href
    rcases href with ⟨y, rfl, hy⟩ | hpost
    · exact .inr ⟨y, vs, hvs, hco, .inr hy⟩
    cases o with
    | ret rs st₁ => exact hpost.elim
    | halt y =>
      obtain rfl : x = y := hpost
      exact .inr ⟨x, vs, hvs, hco, .inl rfl⟩

theorem forall₂_eq_refl {α : Type} : ∀ (l : List α), List.Forall₂ Eq l l
  | [] => .nil
  | a :: l => .cons rfl (forall₂_eq_refl l)

theorem forall₂_eq_eq {α : Type} : ∀ {l₁ l₂ : List α}, List.Forall₂ Eq l₁ l₂ → l₁ = l₂
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, forall₂_eq_eq hs]

theorem mapOps_dsts (s : HStmt) (g : Operand → Operand) : (s.mapOps g).dsts = s.dsts := rfl

/-- The statements of a block of the input against the output's, from related environments: the
    output's run of its statements is the input's up to the windows, or one of them halts. -/
theorem body_sim {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {b : Nat} {blk B' : HBlock}
    (hb : f.block? b = some blk) (hb' : f'.block? b = some B')
    (hr : (f.dom.reach.find? b).isSome = true) (hr' : (f'.dom.reach.find? b).isSome = true) :
    ∀ (ss : List HStmt) (j k k₁ n n₁ : Nat) (e env : HEnv) (st : H.State) (bo : (HLang c I).BO),
      (∀ i s', ss[i]? = some s' → blk.body[j + i]? = some s') →
      checkBody (outOf c.structs ren f f') f.decls ren sigMap b B'.body k ss n = .ok (k₁, n₁) →
      PointInv f c.structs b j e → REnv (keysOf f) (S11a.renId ren) env e → AggOk c f' b k env →
      ExecBodyO (HLang c I) C' env (B'.body.drop k) st bo →
      (∃ (e₁ env₁ : HEnv) (st₁ : H.State), ExecBodyO (HLang c I) C e ss st (.cont e₁ st₁) ∧
          ExecBodyO (HLang c I) C' env₁ (B'.body.drop k₁) st₁ bo ∧
          REnv (keysOf f) (S11a.renId ren) env₁ e₁ ∧ AggOk c f' b k₁ env₁) ∨
      (∃ x, ExecBodyO (HLang c I) C e ss st (.halt x) ∧ (bo = .halt x ∨ (HLang c I).Excuse x))
  | [], j, k, k₁, n, n₁, e, env, st, bo, hss, hck, hpi, hre, hok, hrun => by
    simp only [checkBody, Except.ok.injEq, Prod.mk.injEq] at hck
    obtain ⟨rfl, -⟩ := hck
    exact .inl ⟨e, env, st, .nil, hrun, hre, hok⟩
  | s :: rest, j, k, k₁, n, n₁, e, env, st, bo, hss, hck, hpi, hre, hok, hrun => by
    have hs : blk.body[j]? = some s := by simpa using hss 0 s rfl
    have hss' : ∀ i s', rest[i]? = some s' → blk.body[(j + 1) + i]? = some s' := fun i s' h => by
      have := hss (i + 1) s' (by simpa using h)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    rcases checkBody_cons hck with ⟨g, args, plan, k', m, hI, hl, hmc, hrest⟩ |
      ⟨s', hbk, hs', hnone, hnc, hrest⟩
    · -- a call of a function with a plan
      have hcs : hSyn.call? s = some (g, args) := hSyn_call.mpr hI
      rcases matchCall_exec G hb hb' hr hr' hs hI hl hmc hpi hre hok hrun with
        ⟨e₁, env₃, st₁, vs, rs, hvs, hco, hbind, hrun₃, hre₃, hok₃⟩ | ⟨x, vs, hvs, hco, hx⟩
      · have hpi₁ := point_succ G.hP hb hs hpi hbind
        rcases body_sim G hb hb' hr hr' rest (j + 1) k' k₁ (n + m) n₁ e₁ env₃ st₁ bo hss' hrest
          hpi₁ hre₃ hok₃ hrun₃ with ⟨e₂, env₂, st₂, hx1, hx2, hx3, hx4⟩ | ⟨x, hx1, hx2⟩
        · exact .inl ⟨e₂, env₂, st₂, .call hcs hvs hco hbind hx1, hx2, hx3, hx4⟩
        · exact .inr ⟨x, .call hcs hvs hco hbind hx1, hx2⟩
      · exact .inr ⟨x, .callHalt hcs hvs hco, hx⟩
    · -- a statement kept, with its operands renamed
      subst hs'
      rw [drop_cons_of_getElem? hbk] at hrun
      have hkeys : ∀ o ∈ s.inst.ops, ∀ x, o = .var x → x ∈ keysOf f := fun o ho x hx =>
        domAt_key (ops_domAt G.hP hb hr hs o (by rw [← MemLeg.HInst.ops_eq_args]; exact ho) x hx)
      have huses := stmt_uses G.hP hb hr hs hpi
      have hagree : ∀ o ∈ s.inst.ops,
          H.evalOp env (renOp (S11a.renId ren) o) = H.evalOp e o := fun o ho => by
        have ho' : o ∈ s.inst.args := by rw [← MemLeg.HInst.ops_eq_args]; exact ho
        obtain ⟨v, hv, -⟩ := huses o ho'
        rw [hv]
        exact evalOp_renOp hre (hkeys o ho) hv
      have hds : ∀ d ∈ s.dsts, d.1 ∈ keysOf f ∧ S11a.renId ren d.1 = d.1 := fun d hd =>
        ⟨stmt_dst_key G.hP hb hs hd,
          S11a.renId_none (Option.isNone_iff_eq_none.mp (hnone d hd))⟩
      rcases S11a.execBody_full hrun with ⟨vs', st₁', env₁, hstep, hbind, hr₁⟩ | ⟨x', hstep, rfl⟩ |
          ⟨g', as', vs', rs', st₁', env₁, hcall, ha, hc, hbind, hr₁⟩ |
          ⟨g', as', vs', x', hcall, ha, hc, rfl⟩
      · have hstep' := hstep_mapOps hagree hstep
        rw [mapOps_dsts] at hbind
        obtain ⟨e₁, hbind₁, hre₁⟩ := hre.bindVals G.inj c.structs hds hbind
        have hmake : ∀ ty args', (s.mapOps (renOp (S11a.renId ren))).inst = .aggMake ty args' →
            ∃ vals, args'.mapM (H.evalAggArg c env) = some vals ∧ vs' = [.agg vals] := by
          intro ty args' h
          cases hstep with
          | ok hi =>
            rw [h] at hi
            obtain ⟨vals, hv, -, -, rfl, -⟩ := stepInst_aggMake_ok hi
            exact ⟨vals, hv, rfl⟩
          | alloca hs' _ _ _ => rw [h] at hs'; cases hs'
          | malloc hs' _ _ _ _ _ => rw [h] at hs'; cases hs'
        have hok₁ := aggOk_step G.hP' hb' hr' hbk hok hbind hmake
        have hpi₁ := point_succ G.hP hb hs hpi hbind₁
        rcases body_sim G hb hb' hr hr' rest (j + 1) (k + 1) k₁ n n₁ e₁ env₁ st₁' bo hss' hrest
          hpi₁ hre₁ hok₁ hr₁ with ⟨e₂, env₂, st₂, hx1, hx2, hx3, hx4⟩ | ⟨x, hx1, hx2⟩
        · exact .inl ⟨e₂, env₂, st₂, .step hstep' hbind₁ hx1, hx2, hx3, hx4⟩
        · exact .inr ⟨x, .step hstep' hbind₁ hx1, hx2⟩
      · exact .inr ⟨x', .halt (hstep_mapOps hagree hstep), .inl rfl⟩
      · -- a call of a function with no plan
        obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hcall
        have hlnone : sigMap.lookup g' = none := by
          cases hl : sigMap.lookup g' with
          | none => rfl
          | some plan => exact (hnc g' as plan hsi hl).elim
        have hargs : s.inst.args = as := by rw [hsi]; rfl
        obtain ⟨vs, hvs⟩ := mapM_exists_of_forall (f := H.evalOp e) (l := as) (fun o ho => by
          obtain ⟨v, hv, -⟩ := huses o (by rw [hargs]; exact ho)
          exact ⟨v, hv⟩)
        have hops : ∀ o ∈ as, H.evalOp env (renOp (S11a.renId ren) o) = H.evalOp e o := fun o ho =>
          hagree o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
        have hvv : vs' = vs := by
          rw [mapM_agree _ _ _ as hops] at ha
          exact Option.some.inj (ha.symm.trans hvs)
        subst hvv
        have hcs : hSyn.call? s = some (g', as) := hSyn_call.mpr hsi
        have hpre : (kOf c I sigMap g').pre () ⟨vs', st, vs', st⟩ := by
          rw [kOf_none hlnone]
          exact ⟨forall₂_eq_refl _, rfl⟩
        obtain ⟨o, hco, href⟩ := G.hC g' () ⟨vs', st, vs', st⟩ _ hpre hc
        rw [kOf_none hlnone] at href
        rcases href with ⟨y, rfl, hy⟩ | hpost
        · exact .inr ⟨y, .callHalt hcs hvs hco, .inr hy⟩
        cases o with
        | halt y => exact hpost.elim
        | ret rs st₁ =>
          obtain ⟨ρ₁, hle, hst, hv⟩ := hpost
          obtain rfl : st₁' = st₁ := hst
          obtain rfl : rs' = rs := forall₂_eq_eq hv
          rw [mapOps_dsts] at hbind
          obtain ⟨e₁, hbind₁, hre₁⟩ := hre.bindVals G.inj c.structs hds hbind
          have hok₁ := aggOk_step G.hP' hb' hr' hbk hok hbind (fun ty args' h => by
            rw [hcall] at h; cases h)
          have hpi₁ := point_succ G.hP hb hs hpi hbind₁
          rcases body_sim G hb hb' hr hr' rest (j + 1) (k + 1) k₁ n n₁ e₁ env₁ st₁' bo hss' hrest
            hpi₁ hre₁ hok₁ hr₁ with ⟨e₂, env₂, st₂, hx1, hx2, hx3, hx4⟩ | ⟨x, hx1, hx2⟩
          · exact .inl ⟨e₂, env₂, st₂, .call hcs hvs hco hbind₁ hx1, hx2, hx3, hx4⟩
          · exact .inr ⟨x, .call hcs hvs hco hbind₁ hx1, hx2⟩
      · -- a halting call of a function with no plan
        obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hcall
        have hlnone : sigMap.lookup g' = none := by
          cases hl : sigMap.lookup g' with
          | none => rfl
          | some plan => exact (hnc g' as plan hsi hl).elim
        have hargs : s.inst.args = as := by rw [hsi]; rfl
        obtain ⟨vs, hvs⟩ := mapM_exists_of_forall (f := H.evalOp e) (l := as) (fun o ho => by
          obtain ⟨v, hv, -⟩ := huses o (by rw [hargs]; exact ho)
          exact ⟨v, hv⟩)
        have hops : ∀ o ∈ as, H.evalOp env (renOp (S11a.renId ren) o) = H.evalOp e o := fun o ho =>
          hagree o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
        have hvv : vs' = vs := by
          rw [mapM_agree _ _ _ as hops] at ha
          exact Option.some.inj (ha.symm.trans hvs)
        subst hvv
        have hcs : hSyn.call? s = some (g', as) := hSyn_call.mpr hsi
        have hpre : (kOf c I sigMap g').pre () ⟨vs', st, vs', st⟩ := by
          rw [kOf_none hlnone]
          exact ⟨forall₂_eq_refl _, rfl⟩
        obtain ⟨o, hco, href⟩ := G.hC g' () ⟨vs', st, vs', st⟩ _ hpre hc
        rw [kOf_none hlnone] at href
        rcases href with ⟨y, rfl, hy⟩ | hpost
        · exact .inr ⟨y, .callHalt hcs hvs hco, .inr hy⟩
        cases o with
        | ret rs st₁ => exact hpost.elim
        | halt y =>
          obtain rfl : x' = y := hpost
          exact .inr ⟨x', .callHalt hcs hvs hco, .inl rfl⟩

/-- The operands a phi takes from the predecessor are keys. -/
theorem phi_keys {f : HFunc} (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} (hi : BlockInv f structs env (some p) b) {blk : HBlock} (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∀ op ∈ φ.incoming, op.2 = p → ∀ x, op.1 = .var x → x ∈ keysOf f := by
  obtain ⟨hpar, hr, hpr, _, hdefs⟩ := hi
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, _, _⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
  intro φ hφ op hop hp x hx
  subst hp
  have hu := hphis φ hφ op hop hpr
  rw [hx] at hu
  rcases Steps.phiUseOk_sound (hPre_ids hP) hu with hv | ⟨d, ha, hdef⟩
  · exact domAt_key (T := f.dom) (b := 0) (k := 0) (Or.inl hv)
  · exact definedIn_key hdef

/-- Entering the output's block and the input's from the same predecessor: the environments stay
    related. -/
theorem enter_renv {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {p b : Nat} {bb ob : HBlock} {e env : HEnv}
    (hbb : f.block? b = some bb) (hi : BlockInv f c.structs e (some p) b)
    (hphis : ob.phis = bb.phis.map (mapPhi (renOp (S11a.renId ren))))
    (hnone : ∀ φ ∈ bb.phis, (ren.lookup φ.dst).isNone = true)
    (hre : REnv (keysOf f) (S11a.renId ren) env e) {env₁ : HEnv}
    (h : H.enter c.structs env (some p) ob = some env₁) :
    ∃ e₁, H.enter c.structs e (some p) bb = some e₁ ∧
      REnv (keysOf f) (S11a.renId ren) env₁ e₁ := by
  rw [enter_phiVals] at h ⊢
  rcases hv : phiVals env (some p) ob.phis with _ | vs
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  have hagree : ∀ φ ∈ bb.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (renOp (S11a.renId ren) q.1) = H.evalOp e q.1 := by
    intro φ hφ q hq hpq
    have hq2 : q.2 = p := (Option.some.inj hpq).symm
    obtain ⟨v, hv, -⟩ := phi_uses G.hP hi hbb φ hφ q hq hq2
    rw [hv]
    exact evalOp_renOp hre (fun x hx => phi_keys G.hP hi hbb φ hφ q hq hq2 x hx) hv
  rw [hphis, MemLeg.phiVals_mapOps' (some p) bb.phis hagree] at hv
  rw [hv]
  simp only [Option.bind_some]
  rw [hphis] at h
  have hds : (bb.phis.map (mapPhi (renOp (S11a.renId ren)))).map (fun phi => (phi.dst, phi.ty)) =
      bb.phis.map fun phi => (phi.dst, phi.ty) := by
    simp [List.map_map, Function.comp_def, mapPhi]
  rw [hds] at h
  refine hre.bindVals G.inj c.structs (fun d hd => ?_) h
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
  refine ⟨?_, S11a.renId_none (Option.isNone_iff_eq_none.mp (hnone φ hφ))⟩
  have hmem : bb ∈ f.blocks := List.mem_of_find?_eq_some hbb
  exact key_of_block bb.skel (List.mem_map_of_mem hmem) (.inl ⟨φ, hφ, rfl⟩)

/-- What `chain-h1` has and `chain` lacks (R1): a `ret` of aggregate values steps to `.ret`, whatever
    the values.  The one fact about H the proof reads that `chain` does not provide; theorems that
    take it stay out of the audit until it is discharged. -/
def RetAgg : Prop :=
  ∀ (I : ExecutionEnv) (env : H.HEnv) (st : H.State) (os : List Operand) (vals : List H.Val),
    os.mapM (H.evalOp env) = some vals → H.stepTerm I env st (.base (.ret os)) = .ret vals

/-- The body of a block of the input and of the output, with the windows at its end: the output's run
    of its statements is the input's, up to the windows, and the terminator's operands, in the output,
    are the leaves of the input's. -/
theorem block_body {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {b : Nat} {bb ob : HBlock} {plan? : Option SigPlan}
    (hb : f.block? b = some bb) (hb' : f'.block? b = some ob)
    (hr : (f.dom.reach.find? b).isSome = true) (hr' : (f'.dom.reach.find? b).isSome = true)
    {k₀ n : Nat}
    (hspec : checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? bb ob k₀ = .ok n)
    {e env : HEnv} {st : H.State} {bo : (HLang c I).BO}
    (hpi : PointInv f c.structs b 0 e) (hre : REnv (keysOf f) (S11a.renId ren) env e)
    (hok : AggOk c f' b k₀ env)
    (hrun : ExecBodyO (HLang c I) C' env (ob.body.drop k₀) st bo) :
    (∃ x, ExecBodyO (HLang c I) C e bb.body st (.halt x) ∧ (bo = .halt x ∨ (HLang c I).Excuse x)) ∨
    (∃ (e₂ env₂ : HEnv) (st₂ : H.State), bo = .cont env₂ st₂ ∧
      ExecBodyO (HLang c I) C e bb.body st (.cont e₂ st₂) ∧
      PointInv f c.structs b bb.body.length e₂ ∧
      ((∃ (plan : SigPlan) (args ops : List Operand) (vs : List H.Val), plan? = some plan ∧
          bb.term = .base (.ret args) ∧ ob.term = .base (.ret ops) ∧
          args.mapM (H.evalOp e₂) = some vs ∧
          ops.mapM (H.evalOp env₂) = some (H.Val.leavesAll vs) ∧
          List.Forall₂ (fun v T => v.fitsIn c.structs T = true) vs plan.inRets) ∨
        ((∀ (plan : SigPlan) (args : List Operand), plan? = some plan →
            bb.term = .base (.ret args) → False) ∧
          ob.term = bb.term.mapOps (renOp (S11a.renId ren)) ∧
          REnv (keysOf f) (S11a.renId ren) env₂ e₂ ∧ AggOk c f' b ob.body.length env₂))) := by
  obtain ⟨-, -, -, k, n₁, hck, hterm⟩ := checkBlock_spec hspec
  obtain rfl : bb.id = b := by simpa using List.find?_some hb
  have O := G.out hb' hr'
  have hR : (outOf c.structs ren f f').imgs = Steps.NatMap.ofList
      ((keysOf f).map fun k => (S11a.renId ren k, ())) := rfl
  rcases body_sim G hb hb' hr hr' bb.body 0 k₀ k 0 n₁ e env st bo (fun i s' h => by simpa using h)
    hck hpi hre hok hrun with ⟨e₂, env₂, st₂, hexec, hrun₂, hre₂, hok₂⟩ | ⟨x, hexec, hx⟩
  · have hpi₂ := body_inv G.hP hb hexec hpi
    rcases hterm with ⟨plan, args, k', ops, hpl, hbt, hE, hk', hot⟩ | ⟨hnr, hk, hot⟩
    · have huses := term_uses G.hP hb hr hpi₂
      have hargs : bb.term.args = args := by rw [hbt]; rfl
      obtain ⟨vs, hvs⟩ := mapM_exists_of_forall (f := H.evalOp e₂) (l := args) (fun o ho => by
        obtain ⟨v, hv, -⟩ := huses o (by rw [hargs]; exact ho)
        exact ⟨v, hv⟩)
      have hfit : List.Forall₂ (fun v T => v.fitsIn c.structs T = true) vs plan.inRets :=
        mapM_forall₂_fits (expandOps_opFits hE) (fun o ho => huses o (by rw [hargs]; exact ho)) hvs
      have hkeys : ∀ o ∈ args, ∀ x, o = .var x → x ∈ keysOf f := fun o ho x hx =>
        domAt_key (MemLeg.term_ops_domAt G.hP hb hr o (by
          rw [MemLeg.HTerm.ops_eq_args, hargs]; exact ho) x hx)
      obtain ⟨env₃, hwon, hrun₃, hops, -⟩ := expandOps_exec O C' f.decls ren (keysOf f) hR e₂ args
        plan.inRets k [] k' ops env₂ st₂ bo vs [] hE hvs hfit hkeys hre₂ rfl
        (fun o ho => by simp at ho) hok₂ hrun₂
      rw [hk', List.drop_length] at hrun₃
      have hbo := S11a.execBody_nil hrun₃
      exact .inr ⟨e₂, env₃, st₂, hbo, hexec, hpi₂,
        .inl ⟨plan, args, ops, vs, hpl, hbt, hot, hvs, by simpa using hops, hfit⟩⟩
    · rw [hk, List.drop_length] at hrun₂
      have hbo := S11a.execBody_nil hrun₂
      rw [hk] at hok₂
      exact .inr ⟨e₂, env₂, st₂, hbo, hexec, hpi₂, .inr ⟨hnr, hot, hre₂, hok₂⟩⟩
  · exact .inl ⟨x, hexec, hx⟩

/-- The returned values of the input and of the output: the output's are the leaves of the input's when
    the function has a plan, and equal otherwise. -/
def RetRel (structs : List (String × List Ty)) (plan? : Option SigPlan) (vs' vs : List H.Val) :
    Prop :=
  match plan? with
  | some plan => List.Forall₂ (fun v T => v.fitsIn structs T = true) vs plan.inRets ∧
      vs' = H.Val.leavesAll vs
  | none => vs' = vs

/-- A block of the input and of the output, from related environments at the start of its statements
    (or, for the entry block, after the window of its parameters): the input's run of the block ends
    where the output's does, and the results of the terminators are related. -/
theorem block_term (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {b : Nat} {bb ob : HBlock} {plan? : Option SigPlan}
    (hb : f.block? b = some bb) (hb' : f'.block? b = some ob)
    (hr : (f.dom.reach.find? b).isSome = true) (hr' : (f'.dom.reach.find? b).isSome = true)
    {k₀ n : Nat}
    (hspec : checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? bb ob k₀ = .ok n)
    {e env : HEnv} {st : H.State} {env₂' : HEnv} {st₂' : H.State}
    {r' : TRes H.Val H.State H.Outcome}
    (hpi : PointInv f c.structs b 0 e) (hre : REnv (keysOf f) (S11a.renId ren) env e)
    (hok : AggOk c f' b k₀ env)
    (hrun : ExecBodyO (HLang c I) C' env (ob.body.drop k₀) st (.cont env₂' st₂'))
    (ht' : (HLang c I).term env₂' st₂' ob.term r') :
    (∃ x, ExecBodyO (HLang c I) C e bb.body st (.halt x) ∧ (HLang c I).Excuse x) ∨
    (∃ e₂ : HEnv, ExecBodyO (HLang c I) C e bb.body st (.cont e₂ st₂') ∧
      ((∃ d, r' = .goto d st₂' ∧ (HLang c I).term e₂ st₂' bb.term (.goto d st₂') ∧
          REnv (keysOf f) (S11a.renId ren) env₂' e₂ ∧ AggOk c f' b ob.body.length env₂' ∧
          PointInv f c.structs b bb.body.length e₂) ∨
        (∃ vs' vs, r' = .ret vs' st₂' ∧ (HLang c I).term e₂ st₂' bb.term (.ret vs st₂') ∧
          RetRel c.structs plan? vs' vs) ∨
        (∃ x, r' = .halt x ∧ (HLang c I).term e₂ st₂' bb.term (.halt x)))) := by
  rcases block_body G hb hb' hr hr' hspec hpi hre hok hrun with ⟨x, hexec, hx⟩ | ⟨e₂, env₂, st₂, hbo, hexec, hpi₂, hcase⟩
  · rcases hx with hx | hx
    · cases hx
    · exact .inl ⟨x, hexec, hx⟩
  · obtain ⟨rfl, rfl⟩ : env₂' = env₂ ∧ st₂' = st₂ := by injection hbo with h1 h2; exact ⟨h1, h2⟩
    refine .inr ⟨e₂, hexec, ?_⟩
    rcases hcase with ⟨plan, args, ops, vs, hpl, hbt, hot, hvs, hops, hfit⟩ |
      ⟨hnr, hot, hre₂, hok₂⟩
    · have ht'' : hTRes st₂' (H.stepTerm I env₂' st₂' (.base (.ret ops))) = some r' := by
        rw [← hot]; exact ht'
      obtain ⟨vs'', hv'', -, rfl⟩ := (ConvTests.term_ret I ops env₂' st₂' r').mp ht''
      obtain rfl : vs'' = H.Val.leavesAll vs := Option.some.inj (hv''.symm.trans hops)
      refine .inr (.inl ⟨_, vs, rfl, ?_, ?_⟩)
      · show hTRes st₂' (H.stepTerm I e₂ st₂' bb.term) = _
        rw [hbt, RA I e₂ st₂' args vs hvs]
        rfl
      · subst hpl
        exact ⟨hfit, rfl⟩
    · have hpi₂' := hpi₂
      have huses := term_uses G.hP hb hr hpi₂
      have hagree : ∀ o ∈ bb.term.ops,
          H.evalOp env₂' (renOp (S11a.renId ren) o) = H.evalOp e₂ o := fun o ho => by
        have ho' : o ∈ bb.term.args := by rw [← MemLeg.HTerm.ops_eq_args]; exact ho
        obtain ⟨v, hv, -⟩ := huses o ho'
        rw [hv]
        exact evalOp_renOp hre₂ (fun x hx => domAt_key
          (MemLeg.term_ops_domAt G.hP hb hr o ho x hx)) hv
      have hstep : H.stepTerm I env₂' st₂' ob.term = H.stepTerm I e₂ st₂' bb.term := by
        rw [hot]; exact stepTerm_mapOps I st₂' _ bb.term hagree
      have hterm : (HLang c I).term e₂ st₂' bb.term r' := by
        show hTRes st₂' (H.stepTerm I e₂ st₂' bb.term) = some r'
        rw [← hstep]; exact ht'
      cases r' with
      | goto d st₃ =>
        obtain ⟨-, rfl⟩ := hTRes_goto (show hTRes st₂' (H.stepTerm I env₂' st₂' ob.term) = _ from ht')
        exact .inl ⟨d, rfl, hterm, hre₂, hok₂, hpi₂'⟩
      | ret vs st₃ =>
        obtain ⟨hret, rfl⟩ := hTRes_ret (show hTRes st₂' (H.stepTerm I env₂' st₂' ob.term) = _ from ht')
        refine .inr (.inl ⟨vs, vs, rfl, hterm, ?_⟩)
        cases plan? with
        | none => rfl
        | some plan =>
          exfalso
          have hnr' := stepTerm_ret_noRet (hstep ▸ hret)
          cases hT : bb.term with
          | base t =>
            cases t with
            | ret os => exact hnr plan os rfl (by rw [hT])
            | _ => rw [hT] at hnr'; simp [noRet] at hnr'
          | _ => rw [hT] at hnr'; simp [noRet] at hnr'
      | halt x =>
        exact .inr (.inr ⟨x, rfl, hterm⟩)

/-- The block states related: the same block entered from the same block with the same state; the
    input's and the output's environments at the end of the predecessor, related by the renaming; the
    output's `agg.make`s of the predecessor bound. -/
def QRel (c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc) (ren : List (Nat × Nat)) :
    (HLang c I).BState → (HLang c I).BState → Prop
  | (env', prev', id', st'), (e, prev, id, st) =>
    prev' = prev ∧ id' = id ∧ st' = st ∧ BlockInv f c.structs e prev id ∧
      BlockInv f' c.structs env' prev id ∧ REnv (keysOf f) (S11a.renId ren) env' e ∧
      ∃ (p : Nat) (pb' : HBlock), prev = some p ∧ f'.block? p = some pb' ∧
        AggOk c f' p pb'.body.length env'

theorem aligned_block {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {k₀ : Nat} {f f' : HFunc}
    {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hid₀ : e₀.id = e'.id) {m : Nat}
    (hrest : checkBlocks X decls ren sigMap plan? k₀ false bs bs' = .ok m) {id : Nat} {ob : HBlock}
    (hne : id ≠ e'.id) (hob : f'.block? id = some ob) :
    ∃ (bb : HBlock) (n₁ : Nat), f.block? id = some bb ∧
      checkBlock X decls ren sigMap plan? bb ob 0 = .ok n₁ := by
  have hne' : (e'.id == id) = false := by simpa using Ne.symm hne
  have hne₀ : (e₀.id == id) = false := by rw [hid₀]; exact hne'
  simp only [HFunc.block?, hf', List.find?_cons, hne'] at hob
  obtain ⟨bb, n₁, hbb, hck⟩ := checkBlocks_rest hrest hob
  refine ⟨bb, n₁, ?_, hck⟩
  simp only [HFunc.block?, hf, List.find?_cons, hne₀]
  exact hbb

theorem enter_bind {structs : List (String × List Ty)} {env : HEnv} {prev : Option Nat}
    {b : HBlock} {env₁ : HEnv} (h : H.enter structs env prev b = some env₁) :
    ∃ vals, H.bindVals structs env (b.phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁ := by
  rw [enter_phiVals] at h
  obtain ⟨vals, -, hbind⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨vals, hbind⟩

/-- Entering a block other than the entry from a block both states are in: the input's block is the
    one the output's is checked against, and the environments after the phis are related. -/
theorem enter_common {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan? : Option SigPlan} {k₀ : Nat}
    {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hid₀ : e₀.id = e'.id) {m : Nat}
    (hrest : checkBlocks (outOf c.structs ren f f') f.decls ren sigMap plan? k₀ false bs bs' = .ok m)
    {p id : Nat} {e env : HEnv} (hbi : BlockInv f c.structs e (some p) id)
    (hbi' : BlockInv f' c.structs env (some p) id) (hre : REnv (keysOf f) (S11a.renId ren) env e)
    {pb' : HBlock} (hpb' : f'.block? p = some pb') (hok : AggOk c f' p pb'.body.length env)
    {ob : HBlock} (hob : f'.block? id = some ob) {env₁ : HEnv}
    (he : (HLang c I).enter env (some p) ob = some env₁) :
    ∃ (bb : HBlock) (n₁ : Nat) (e₁ : HEnv), f.block? id = some bb ∧
      checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? bb ob 0 = .ok n₁ ∧
      (HLang c I).enter e (some p) bb = some e₁ ∧ PointInv f c.structs id 0 e₁ ∧
      REnv (keysOf f) (S11a.renId ren) env₁ e₁ ∧ AggOk c f' id 0 env₁ := by
  have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
  obtain ⟨hpr, hedge, hdefs⟩ := hbi.2.2
  obtain ⟨hpr', hedge', hdefs'⟩ := hbi'.2.2
  have hne : id ≠ e'.id := by
    obtain ⟨pblk, hpblk, hsucc⟩ := edge_skel.mp hedge
    have := MemLeg.no_entry_edge G.hP hhead (List.mem_of_find?_eq_some hpblk) hsucc
    rwa [hid₀] at this
  obtain ⟨bb, n₁, hbb, hck⟩ := aligned_block hf hf' hid₀ hrest hne hob
  obtain ⟨-, hphis, hnone, -⟩ := checkBlock_spec hck
  have he' : H.enter c.structs env (some p) ob = some env₁ := (enter_eq c I env (some p) ob).trans he
  obtain ⟨e₁, he₁, hre₁⟩ := enter_renv G hbb hbi hphis hnone hre he'
  have he₁' : (HLang c I).enter e (some p) bb = some e₁ := (enter_eq c I e (some p) bb).symm.trans he₁
  obtain ⟨vals, hbind⟩ := enter_bind he'
  have hpbs : f'.block? p = some pb' := hpb'
  exact ⟨bb, n₁, e₁, hbb, hck, he₁', point_zero G.hP hbi hbb he₁', hre₁,
    aggOk_enter G.hP' hpb' hob hpr' hedge' hok hbind⟩

/-- Where one block of the output goes, against the input's from `s`: to related states the input's
    reaches too, or out with related results. -/
def StepPost (c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc) (ren : List (Nat × Nat))
    (C : CallRel (HLang c I)) (E : (HLang c I).FO → (HLang c I).FO → Prop)
    (s : (HLang c I).BState) : Next (HLang c I) → Prop
  | .next t' => ∃ t, QRel c I f f' ren t' t ∧
      ∀ o, ExecBlocksO (HLang c I) C f t o → ExecBlocksO (HLang c I) C f s o
  | .done o' => ∃ o, ExecBlocksO (HLang c I) C f s o ∧ E o' o

/-- What a block of the output does after its entry and any window, against the input's block. -/
theorem step_tail (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan? : Option SigPlan}
    {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hE : ∀ vs' vs st, RetRel c.structs plan? vs' vs → E (.ret vs' st) (.ret vs st))
    (hEh : ∀ x, E (.halt x) (.halt x)) {b : Nat} {bb ob : HBlock} {prev : Option Nat}
    {k₀ n₁ : Nat} (hbb : f.block? b = some bb) (hob : f'.block? b = some ob)
    (hr : (f.dom.reach.find? b).isSome = true) (hr' : (f'.dom.reach.find? b).isSome = true)
    (hck : checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? bb ob k₀ = .ok n₁)
    {e e₁ env env₁ : HEnv} {st : H.State} (he₁ : (HLang c I).enter e prev bb = some e₁)
    (hpi : PointInv f c.structs b 0 e₁) (hre₁ : REnv (keysOf f) (S11a.renId ren) env₁ e₁)
    (hok₁ : AggOk c f' b k₀ env₁) (hbi : BlockInv f c.structs e prev b)
    (hbi' : BlockInv f' c.structs env prev b) {n' : Next (HLang c I)}
    (h₁ : OneBlock (HLang c I) C' f' (env, prev, b, st) n')
    (hrest' : (∃ x, ExecBodyO (HLang c I) C' env₁ (ob.body.drop k₀) st (.halt x) ∧
          n' = .done (.halt x)) ∨
      ∃ env₂' st₂' r', ExecBodyO (HLang c I) C' env₁ (ob.body.drop k₀) st (.cont env₂' st₂') ∧
        (HLang c I).term env₂' st₂' ob.term r' ∧ n' = Next.ofT b env₂' r') :
    (∃ x, (HLang c I).Excuse x ∧ ExecBlocksO (HLang c I) C f (e, prev, b, st) (.halt x)) ∨
      StepPost c I f f' ren C E (e, prev, b, st) n' := by
  rcases hrest' with ⟨x, hbody, rfl⟩ | ⟨env₂', st₂', r', hbody, ht, rfl⟩
  · rcases block_body G hbb hob hr hr' hck hpi hre₁ hok₁ hbody with
      ⟨x', hexec, hx⟩ | ⟨e₂, env₂, st₂, hbo, -⟩
    · rcases hx with hx | hx
      · obtain rfl : x = x' := BOut.halt.inj hx
        exact .inr ⟨.halt x, .done (.bodyHalt hbb he₁ hexec), hEh x⟩
      · exact .inl ⟨x', hx, .done (.bodyHalt hbb he₁ hexec)⟩
    · cases hbo
  · rcases block_term RA G hbb hob hr hr' hck hpi hre₁ hok₁ hbody ht with
      ⟨x, hexec, hx⟩ | ⟨e₂, hexec, hcase⟩
    · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hexec)⟩
    · rcases hcase with ⟨d, rfl, hterm, hre₂, hok₂, hpi₂⟩ | ⟨vs', vs, rfl, hterm, hrel⟩ |
        ⟨x, rfl, hterm⟩
      · have hin : OneBlock (HLang c I) C f (e, prev, b, st) (.next (e₂, some b, d, st₂')) :=
          .goto hbb he₁ hexec hterm
        exact .inr ⟨(e₂, some b, d, st₂'), ⟨rfl, rfl, rfl, oneBlock_inv G.hP hbi hin,
          oneBlock_inv G.hP' hbi' h₁, hre₂, b, ob, rfl, hob, hok₂⟩, fun o ho => .next hin ho⟩
      · exact .inr ⟨.ret vs st₂', .done (.ret hbb he₁ hexec hterm), hE vs' vs st₂' hrel⟩
      · exact .inr ⟨.halt x, .done (.halt hbb he₁ hexec hterm), hEh x⟩

/-- A block of the output from a state related to the input's: the input's block runs to the
    corresponding state, or halts with an excuse. -/
theorem sim_step (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan? : Option SigPlan} {k₀ : Nat}
    {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hE : ∀ vs' vs st, RetRel c.structs plan? vs' vs → E (.ret vs' st) (.ret vs st))
    (hEh : ∀ x, E (.halt x) (.halt x))
    {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hid₀ : e₀.id = e'.id) {m : Nat}
    (hrest : checkBlocks (outOf c.structs ren f f') f.decls ren sigMap plan? k₀ false bs bs' = .ok m) :
    Sim2 (HLang c I) (HLang c I) C' C f' f (QRel c I f f' ren) E := by
  rintro ⟨env', prev', id', st'⟩ ⟨e, prev, id, st⟩ n'
    ⟨hprev, hid, hst, hbi, hbi', hre, p, pb', hp, hpb', hok⟩ h₁
  subst hprev hid hst hp
  have hr := hbi.reach
  have hr' := hbi'.reach
  obtain ⟨ob, env₁', hob, he, hrest'⟩ := h₁.parts
  obtain ⟨bb, n₁, e₁, hbb, hck, he₁, hpi, hre₁, hok₁⟩ :=
    enter_common G hf hf' hid₀ hrest hbi hbi' hre hpb' hok hob he
  rcases step_tail RA G hE hEh hbb hob hr hr' (k₀ := 0) hck he₁ hpi hre₁ hok₁ hbi hbi' h₁
    hrest' with h | h
  · exact .inl h
  · refine .inr ?_
    cases n' <;> exact h

theorem enter_nil_phis {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {prev : Option Nat}
    {b : HBlock} (h : b.phis = []) : (HLang c I).enter env prev b = some env := by
  rw [← enter_eq c I env prev b, enter_phiVals, h]
  simp [phiVals, H.bindVals]

theorem block_of_head {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) :
    f.block? e.id = some e := by
  cases hb : f.blocks with
  | nil => simp [hb] at h
  | cons x xs =>
    simp only [hb, List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?, hb]

/-- The entry block's window: the output's leaf parameters are bound, and its first statements
    rebuild each aggregate parameter, so that the output's environment is related to the input's
    parameters. -/
theorem entry_win_plan {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan : SigPlan} {e' : HBlock} {k₀ n₀ : Nat}
    (hin : f.params.map (·.2) = plan.inParams)
    (hparams : checkParams (outOf c.structs ren f f') ren e'.body 0 f.params f'.params =
      .ok (k₀, n₀))
    (hhead' : f'.blocks.head? = some e') {vals : List H.Val}
    (hfit : List.Forall₂ (fun v T => v.fitsIn c.structs T = true) vals plan.inParams)
    {e_start env₀' : HEnv} (hp : H.bindVals c.structs {} f.params vals = some e_start)
    (hp' : H.bindVals c.structs {} f'.params (H.Val.leavesAll vals) = some env₀') {st : H.State} :
    ∀ bo : (HLang c I).BO, ExecBodyO (HLang c I) C' env₀' (e'.body.drop 0) st bo →
      ∃ env₁ : HEnv, ExecBodyO (HLang c I) C' env₁ (e'.body.drop k₀) st bo ∧
        REnv (keysOf f) (S11a.renId ren) env₁ e_start ∧ AggOk c f' e'.id k₀ env₁ := by
  intro bo hrun
  have hbi' := entry_inv G.hP' hhead' hp'
  have O := G.out (block_of_head hhead') hbi'.reach
  have hfit₂ : List.Forall₂ (fun p v => v.fitsIn c.structs p.2 = true) f.params vals := by
    rw [← hin] at hfit
    exact forall₂_swap (List.forall₂_map_right_iff.mp hfit)
  have hnd' : (f'.params.map (·.1)).Nodup := params_nodup (uniqueDefs_of G.hP')
  have hnd : (f.params.map (·.1)).Nodup := params_nodup (uniqueDefs_of G.hP)
  have hleaf : f'.params.mapM (fun p => env₀'[p.1]?) = some (H.Val.leavesAll vals) :=
    bindVals_mapM hp' hnd'
  have hdom : ∀ p ∈ f'.params, DomAt f'.skel f'.dom e'.id 0 p.1 := fun p hp =>
    Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨env₁, hwon, hrun₁, hrel, -⟩ := checkParams_exec O C' ren f.params f'.params 0 k₀ n₀
    env₀' st bo vals hparams hfit₂ hleaf hdom (aggOk_entry G.hP' hbi'.2.2) hrun
  refine ⟨env₁, hrun₁, ?_, hwon.agg⟩
  intro k hk v hv
  by_cases hkp : k ∈ f.params.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hkp
    have h1 : List.Forall₂ (fun p v => e_start[p.1]? = some v) f.params vals :=
      forall₂_of_mapM (bindVals_mapM hp hnd)
    obtain ⟨v', hv1, hv2⟩ := forall₂_two h1 hrel d hd
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv1)
    exact hv2
  · rw [(bindVals_get hp).1 k hkp] at hv
    simp at hv

/-- The entry block of a function with no plan: the parameters are the input's. -/
theorem entry_win_none {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {e' : HBlock} (hpar : f'.params = f.params)
    (hpnone : ∀ p ∈ f.params, (ren.lookup p.1).isNone = true)
    (hhead' : f'.blocks.head? = some e') {vals : List H.Val} {e_start env₀' : HEnv}
    (hp : H.bindVals c.structs {} f.params vals = some e_start)
    (hp' : H.bindVals c.structs {} f'.params vals = some env₀') {st : H.State} :
    ∀ bo : (HLang c I).BO, ExecBodyO (HLang c I) C' env₀' (e'.body.drop 0) st bo →
      ∃ env₁ : HEnv, ExecBodyO (HLang c I) C' env₁ (e'.body.drop 0) st bo ∧
        REnv (keysOf f) (S11a.renId ren) env₁ e_start ∧ AggOk c f' e'.id 0 env₁ := by
  intro bo hrun
  have hbi' := entry_inv G.hP' hhead' hp'
  rw [hpar] at hp'
  obtain rfl : env₀' = e_start := Option.some.inj (hp'.symm.trans hp)
  refine ⟨env₀', hrun, ?_, aggOk_entry G.hP' hbi'.2.2⟩
  intro k hk v hv
  by_cases hkp : k ∈ f.params.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hkp
    rw [S11a.renId_none (Option.isNone_iff_eq_none.mp (hpnone d hd))]
    exact hv
  · rw [(bindVals_get hp).1 k hkp] at hv
    simp at hv

/-- The entry block of the output against the input's: the same step as another block's, from the
    environments after the window. -/
theorem entry_step (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan? : Option SigPlan} {k₀ n₀ : Nat}
    {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hE : ∀ vs' vs st, RetRel c.structs plan? vs' vs → E (.ret vs' st) (.ret vs st))
    (hEh : ∀ x, E (.halt x) (.halt x)) {e₀ e' : HBlock}
    (hhead : f.blocks.head? = some e₀) (hhead' : f'.blocks.head? = some e') (hid₀ : e₀.id = e'.id)
    (hck : checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? e₀ e' k₀ = .ok n₀)
    {e_start env₀' : HEnv} {st : H.State}
    (hbi : BlockInv f c.structs e_start none e₀.id) (hbi' : BlockInv f' c.structs env₀' none e'.id)
    (hwin : ∀ bo : (HLang c I).BO, ExecBodyO (HLang c I) C' env₀' (e'.body.drop 0) st bo →
      ∃ env₁ : HEnv, ExecBodyO (HLang c I) C' env₁ (e'.body.drop k₀) st bo ∧
        REnv (keysOf f) (S11a.renId ren) env₁ e_start ∧ AggOk c f' e'.id k₀ env₁)
    {n' : Next (HLang c I)} (h₁ : OneBlock (HLang c I) C' f' (env₀', none, e'.id, st) n') :
    (∃ x, (HLang c I).Excuse x ∧ ExecBlocksO (HLang c I) C f (e_start, none, e₀.id, st) (.halt x)) ∨
      StepPost c I f f' ren C E (e_start, none, e₀.id, st) n' := by
  have hbb : f.block? e₀.id = some e₀ := block_of_head hhead
  have hob : f'.block? e'.id = some e' := block_of_head hhead'
  obtain ⟨ob, env₁', hob', he, hrest'⟩ := h₁.parts
  obtain rfl : ob = e' := Option.some.inj (hob'.symm.trans hob)
  obtain ⟨-, hphis, hnone, -⟩ := checkBlock_spec hck
  have hph0 : e₀.phis = [] := MemLeg.entry_phis_nil G.hP hhead
  have hph : ob.phis = [] := by rw [hphis, hph0]; rfl
  rw [enter_nil_phis hph] at he
  obtain rfl : env₁' = env₀' := (Option.some.inj he).symm
  have he₁ : (HLang c I).enter e_start none e₀ = some e_start := enter_nil_phis hph0
  have hpi := point_zero G.hP hbi hbb he₁
  have hr := hbi.reach
  have hr' := hbi'.reach
  rw [← hid₀] at hbi' h₁ hob hr'
  rcases hrest' with ⟨x, hbody, rfl⟩ | ⟨env₂', st₂', r', hbody, ht, rfl⟩
  · obtain ⟨env₁, hrun₁, hre₁, hok₁⟩ := hwin _ hbody
    rw [← hid₀] at hok₁
    exact step_tail RA G hE hEh hbb hob hr hr' hck he₁ hpi hre₁ hok₁ hbi hbi' h₁
      (.inl ⟨x, hrun₁, rfl⟩)
  · obtain ⟨env₁, hrun₁, hre₁, hok₁⟩ := hwin _ hbody
    rw [← hid₀] at hok₁
    exact step_tail RA G hE hEh hbb hob hr hr' hck he₁ hpi hre₁ hok₁ hbi hbi' h₁
      (.inr ⟨env₂', st₂', r', hrun₁, ht, by rw [hid₀]⟩)

theorem inj1_of_distinct {f : HFunc} {ren : List (Nat × Nat)}
    (h : Steps.distinct (((Steps.defList f.skel).map (·.1)).map (S11a.renId ren)) = true) :
    Inj1 (keysOf f) (S11a.renId ren) := fun k₁ h₁ k₂ h₂ he =>
  List.inj_on_of_nodup_map (Steps.distinct_nodup h) h₁ h₂ he

theorem blocks_split {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {k₀ n : Nat} {f f' : HFunc}
    {e' : HBlock} (hhead' : f'.blocks.head? = some e')
    (h : checkBlocks X decls ren sigMap plan? k₀ true f.blocks f'.blocks = .ok n) :
    ∃ (e₀ : HBlock) (bs bs' : List HBlock) (n₁ m : Nat), f.blocks = e₀ :: bs ∧
      f'.blocks = e' :: bs' ∧ checkBlock X decls ren sigMap plan? e₀ e' k₀ = .ok n₁ ∧
      checkBlocks X decls ren sigMap plan? k₀ false bs bs' = .ok m := by
  cases hb : f'.blocks with
  | nil => simp [hb] at hhead'
  | cons x bs' =>
    simp only [hb, List.head?_cons, Option.some.injEq] at hhead'
    subst hhead'
    cases hbf : f.blocks with
    | nil => rw [hbf, hb] at h; simp [checkBlocks] at h
    | cons e₀ bs =>
      rw [hbf, hb] at h
      obtain ⟨⟨n₁, hc⟩, m, hr⟩ := checkBlocks_head h
      exact ⟨e₀, bs, bs', n₁, m, rfl, rfl, hc, hr⟩

/-- A call of the function, from the environments after the entry window: the output's run is the
    input's, up to the conventions. -/
theorem func_tail (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} {C' C : CallRel (HLang c I)}
    (G : Good c I sigMap f f' ren C' C) {plan? : Option SigPlan} {k₀ n₀ m : Nat}
    {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hE : ∀ vs' vs st, RetRel c.structs plan? vs' vs → E (.ret vs' st) (.ret vs st))
    (hEh : ∀ x, E (.halt x) (.halt x)) {e₀ e' : HBlock} {bs bs' : List HBlock}
    (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hck : checkBlock (outOf c.structs ren f f') f.decls ren sigMap plan? e₀ e' k₀ = .ok n₀)
    (hrest : checkBlocks (outOf c.structs ren f f') f.decls ren sigMap plan? k₀ false bs bs' = .ok m)
    {args args' : List H.Val} {e_start env₀' : HEnv} {st : H.State}
    (hp_in : H.bindVals c.structs {} f.params args = some e_start)
    (hp' : H.bindVals c.structs {} f'.params args' = some env₀')
    (hwin : ∀ bo : (HLang c I).BO, ExecBodyO (HLang c I) C' env₀' (e'.body.drop 0) st bo →
      ∃ env₁ : HEnv, ExecBodyO (HLang c I) C' env₁ (e'.body.drop k₀) st bo ∧
        REnv (keysOf f) (S11a.renId ren) env₁ e_start ∧ AggOk c f' e'.id k₀ env₁)
    {o' : (HLang c I).FO} (hr' : ExecBlocksO (HLang c I) C' f' (env₀', none, e'.id, st) o') :
    ∃ o, ExecFuncO (HLang c I) C f args st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ E o' o) := by
  have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
  have hhead' : f'.blocks.head? = some e' := by rw [hf']; rfl
  have hid₀ : e₀.id = e'.id := checkBlock_id hck
  have hbi := entry_inv G.hP hhead hp_in
  have hbi' := entry_inv G.hP' hhead' hp'
  have hsim := sim_step RA G hE hEh hf hf' hid₀ hrest
  cases hr' with
  | next h₁ hr₁ =>
    rcases entry_step RA G hE hEh hhead hhead' hid₀ hck hbi hbi' hwin h₁ with ⟨x, hx, hexec⟩ | hpost
    · exact ⟨.halt x, ⟨e₀, e_start, hhead, hp_in, hexec⟩, .inl ⟨x, rfl, hx⟩⟩
    · obtain ⟨t, hQ, hfol⟩ := hpost
      obtain ⟨o, ho, hor⟩ := hsim.run hr₁ t hQ
      exact ⟨o, ⟨e₀, e_start, hhead, hp_in, hfol o ho⟩, hor⟩
  | done h₁ =>
    rcases entry_step RA G hE hEh hhead hhead' hid₀ hck hbi hbi' hwin h₁ with ⟨x, hx, hexec⟩ | hpost
    · exact ⟨.halt x, ⟨e₀, e_start, hhead, hp_in, hexec⟩, .inl ⟨x, rfl, hx⟩⟩
    · obtain ⟨o, ho, hEo⟩ := hpost
      exact ⟨o, ⟨e₀, e_start, hhead, hp_in, ho⟩, .inr hEo⟩

/-- An accepted pair of functions is a `FuncSimConv` at the conventions of the plans.  Takes
    `RetAgg` (R1 of `chain-h1`). -/
theorem func_sim (RA : RetAgg) {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} (C : CallRel (HLang c I))
    (hcheck : checkFuncE c.structs sigMap f f' ren = .ok ()) :
    FuncSimConv (kOf c I sigMap) f.name C f' f := by
  obtain ⟨hP, hP', hnm, hdist, e', k₀, n, hhead', hcase⟩ := checkFuncE_spec hcheck
  intro C' hC ρ cl o' hpre ⟨e'', env₀', he'', hp', hr'⟩
  obtain rfl : e'' = e' := Option.some.inj (he''.symm.trans hhead')
  have G : Good c I sigMap f f' ren C' C := ⟨hP, hP', inj1_of_distinct hdist, hC⟩
  rcases cl with ⟨args', st', args, st⟩
  rcases hcase with ⟨plan, n₀, hl, hin, hrets, hout, hrets', hparams, hblocks⟩ |
    ⟨hl, hpar, hret, hpnone, rfl, hblocks⟩
  · obtain ⟨e₀, bs, bs', n₁, m, hf, hf', hck, hrest⟩ := blocks_split hhead' hblocks
    rw [kOf_some hl] at hpre ⊢
    obtain ⟨hfit, hargs, hst⟩ := (show _ ∧ _ ∧ _ from hpre)
    dsimp only at hfit hargs hst
    subst hargs hst
    have hfit₂ : List.Forall₂ (fun d v => v.fitsIn c.structs d.2 = true) f.params args := by
      rw [← hin] at hfit
      exact forall₂_swap (List.forall₂_map_right_iff.mp hfit)
    obtain ⟨e_start, hp_in⟩ := bindVals_exists (env := {}) hfit₂
    refine func_tail RA G (E := fun o' o => (planConv c I plan).post ()
        ⟨H.Val.leavesAll args, st', args, st'⟩ o' o) (plan? := some plan) ?_ (fun x => rfl) hf hf' hck
      hrest hp_in hp' (entry_win_plan G hin hparams hhead' hfit hp_in hp') hr'
    intro vs' vs st'' hrel
    exact ⟨(), trivial, rfl, hrel.1, hrel.2⟩
  · obtain ⟨e₀, bs, bs', n₁, m, hf, hf', hck, hrest⟩ := blocks_split hhead' hblocks
    rw [kOf_none hl] at hpre ⊢
    obtain ⟨hv, hst⟩ := (show _ ∧ _ from hpre)
    dsimp only at hv hst
    obtain rfl : args' = args := forall₂_eq_eq hv
    obtain rfl : st' = st := hst
    have hfit₂ : (∃ e_start, H.bindVals c.structs {} f.params args' = some e_start) := by
      rw [← hpar]; exact ⟨env₀', hp'⟩
    obtain ⟨e_start, hp_in⟩ := hfit₂
    refine func_tail RA G (E := fun o' o => (Conv.id (Rel2.eqH c c I)).post ()
        ⟨args', st', args', st'⟩ o' o) (plan? := none) ?_ (fun x => rfl) hf hf' hck hrest hp_in hp'
      (entry_win_none G hpar hpnone hhead' hp_in hp') hr'
    intro vs' vs st'' hrel
    obtain rfl : vs' = vs := hrel
    exact ⟨(), trivial, rfl, forall₂_eq_refl _⟩

end Fe.Sonatina.Stage3.Place.ExpandAbi
