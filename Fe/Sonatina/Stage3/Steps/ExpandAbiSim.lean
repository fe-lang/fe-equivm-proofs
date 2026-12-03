import Fe.Sonatina.Stage3.Steps.ExpandAbiBind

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
      intro x hx
      by_cases hxd : x ∈ s.dsts.map (·.1)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
        have h1 : List.Forall₂ (fun p v => e₁[p.1]? = some v) s.dsts rs :=
          forall₂_of_mapM (bindVals_mapM hbind hndS)
        obtain ⟨v, hv1, hv2⟩ := forall₂_two h1 hrel d hd
        rw [hv2, hv1]
      · have hne : S11a.renId ren x ∉ s.dsts.map (fun p => S11a.renId ren p.1) := by
          intro hm
          obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hm
          exact hxd (List.mem_map.mpr ⟨d, hd, G.inj d.1 (stmt_dst_key G.hP hb hs hd) x hx hdx⟩)
        rw [hw.frameImg _ (by rw [hR]; exact imgs_isSome hx) hne, hre x hx,
          (bindVals_get hbind).1 x hxd]
  · obtain ⟨o, hco, href⟩ := G.hC g () ⟨H.Val.leavesAll vs, st, vs, st⟩ _ hpre hc'
    rw [kOf_some hpl] at href
    rcases href with ⟨y, rfl, hy⟩ | hpost
    · exact .inr ⟨y, vs, hvs, hco, .inr hy⟩
    cases o with
    | ret rs st₁ => exact hpost.elim
    | halt y =>
      obtain rfl : x = y := hpost
      exact .inr ⟨x, vs, hvs, hco, .inl rfl⟩

end Fe.Sonatina.Stage3.Place.ExpandAbi
