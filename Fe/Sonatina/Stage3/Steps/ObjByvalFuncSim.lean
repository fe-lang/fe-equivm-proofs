import Fe.Sonatina.Stage3.Steps.ObjByvalFunc
import Fe.Sonatina.Stage3.Steps.MemLegFunc

/-!
# The simulation of a function (`s3/s4b`)

`block_tail` runs the rest of a block of the output against the input's (the body, then the terminator),
`sim_step` a block other than the entry's, `entry_tail` the entry block (its loads, then the same), and
`func_sim` an accepted pair of functions, at the conventions of the plans (`kOf`): the block states are
related at a world above the call's, the output's hidden blocks stay fresh, unmapped and not frozen, and
the output's environment is the input's through the aliases.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

theorem stepTerm_not_ret' (I : ExecutionEnv) (env : HEnv) (st : H.State) {t : HTerm}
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

theorem term_state_goto {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : HTerm} {d : Nat}
    {st₃ : H.State} (h : (HLang c I).term env st t (.goto d st₃)) : st₃ = st := by
  have h' : hTRes st (H.stepTerm I env st t) = some (.goto d st₃) := h
  cases hx : H.stepTerm I env st t <;> rw [hx] at h' <;> simp [hTRes] at h'
  exact h'.2.symm

/-- The result of a function with a plan, or without. -/
def RetRel (structs : List (String × List Ty)) (plan? : Option SigPlan) (outBs : List Nat) (w : InjW)
    (st₁' : H.State) (vs' vs : List H.Val) : Prop :=
  match plan? with
  | none => List.Forall₂ (ValRel w.inj) vs' vs
  | some gp => RetsRel structs w.inj st₁' gp.rets outBs vs' vs

/-- The block states of the input and the output: the same block, entered from the same block, at a world
    above the call's, with the states, the hidden outputs' blocks and the environments related. -/
def QRel (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) (cx : Cx) (us : List Nat)
    (outBs : List Nat) (outTys : List Ty) (ρ : InjW) :
    (HLang c I).BState → (HLang c I).BState → Prop
  | (env', prev', id', st'), (env, prev, id, st) =>
    prev' = prev ∧ id' = id ∧ ∃ (w : InjW) (p : Nat) (pblk : HBlock), prev = some p ∧ InjW.le ρ w ∧
      StRelW w st' st ∧ HidInv c.structs (rfBlocks cx outBs) outBs outTys w st' ∧
      BlockInv f c.structs env (some p) id ∧ f.block? p = some pblk ∧
      EnvC f cx us w p pblk.body.length env' env ∧
      List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) cx.hid outBs ∧
      RAt c cx outBs w p pblk.body.length env' env st'

/-- Where one block of the output goes, against the input's: to related states the input's reaches too,
    or out with related results. -/
def StepPost (c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (f : HFunc)
    (Q : (HLang c I).BState → (HLang c I).BState → Prop)
    (E : (HLang c I).FO → (HLang c I).FO → Prop) (s : (HLang c I).BState) : Next (HLang c I) → Prop
  | .next t' => ∃ t, Q t' t ∧ ∀ o, ExecBlocksO (HLang c I) C f t o → ExecBlocksO (HLang c I) C f s o
  | .done o' => ∃ o, ExecBlocksO (HLang c I) C f s o ∧ E o' o

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {sigMap : List (String × SigPlan)}
  {f f' : HFunc} {cx : Cx} {a : Nat} {zs us : List Nat}

/-- The rest of a block of the output, from the state after its phis (or, for the entry block, its loads),
    against the input's block: the body, then the terminator. -/
theorem block_tail (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    (hnd : outBs.Nodup) {ρ : InjW} {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hEret : ∀ vs' vs st₁' st₁ w, InjW.le ρ w → StRelW w st₁' st₁ → RetRel c.structs cx.plan? outBs w st₁' vs' vs →
      E (.ret vs' st₁') (.ret vs st₁))
    (hEhalt : ∀ x, E (.halt x) (.halt x))
    (hplanfacts : ∀ gp, cx.plan? = some gp → outTys = gp.outTys ∧
      outBs.length = gp.outTys.length ∧ PlanOk c.structs gp)
    {b : Nat} {bb ob : HBlock} (hbb : f.block? b = some bb) (hr : (f.dom.reach.find? b).isSome = true)
    {out₀ rest : List HStmt} {a₁ : Nat} {z₁ u₁ : List Nat}
    (hbody : cx.body bb.id 0 bb.body out₀ = .ok (rest, a₁, z₁, u₁)) (hid : bb.id = b)
    (hz₁ : z₁.Nodup) (hzsub : ∀ x ∈ z₁, x ∈ zs) (hu₁ : ∀ x ∈ u₁, x ∈ goneOf cx us)
    (htermNf : ∀ o ∈ bb.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hterm : (∃ p ops, cx.plan? = some p ∧ bb.term = .base (.ret ops) ∧ cx.retWin p bb ops rest ob.term = .ok ()) ∨
      ((∀ p ops, cx.plan? = some p → bb.term ≠ .base (.ret ops)) ∧ rest = [] ∧
        ob.term = bb.term.mapOps cx.rn))
    {env env₁ env₁' : HEnv} {prev : Option Nat} {st' st : H.State} {w : InjW}
    (hρw : InjW.le ρ w) (hs : StRelW w st' st) (hhid : HidInv c.structs (rfBlocks cx outBs) outBs outTys w st')
    (hE : EnvC f cx us w b 0 env₁' env₁) (hFA : FoldsAt c cx outBs w b 0 env₁' env₁ st' st)
    (hHE : List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs)
    (hpi : PointInv f c.structs b 0 env₁) (hbi : BlockInv f c.structs env prev b)
    (he₁ : (HLang c I).enter env prev bb = some env₁) {n' : Next (HLang c I)}
    (hrest : (∃ x, ExecBodyO (HLang c I) C' env₁' out₀ st' (.halt x) ∧ n' = .done (.halt x)) ∨
      ∃ (env₂' : HEnv) (st₂' : H.State) (r' : TRes H.Val H.State H.Outcome),
        ExecBodyO (HLang c I) C' env₁' out₀ st' (.cont env₂' st₂') ∧
        (HLang c I).term env₂' st₂' ob.term r' ∧ n' = Next.ofT b env₂' r') :
    (∃ x, (HLang c I).Excuse x ∧ ExecBlocksO (HLang c I) C f (env, prev, b, st) (.halt x)) ∨
      StepPost c I C f (QRel c I f cx us outBs outTys ρ) E (env, prev, b, st) n' := by
  have hP := F.hP
  subst hid
  rcases hrest with ⟨x, hbody', rfl⟩ | ⟨env₂', st₂', r', hbody', ht, rfl⟩
  · rcases body_sim hC F hPlans hnd hbb hr bb.body (k := 0) (kend := bb.body.length) (by simp) (by simp) hbody hz₁
      hzsub hu₁ hs hhid hE hFA hHE hpi hbody' with
      ⟨x', hx, hex⟩ | ⟨x', hxx, hex⟩ | ⟨env₂'', env₂, st₂, st₂'', w₂, hle, hs₂, hhid₂, hE₂, hFA₂, hkeep, hex, hrest₂⟩
    · exact .inl ⟨x', hx, .done (.bodyHalt hbb he₁ hex)⟩
    · cases hxx
      exact .inr ⟨.halt x, .done (.bodyHalt hbb he₁ hex), hEhalt x⟩
    · exfalso
      rcases hterm with ⟨p, ops, hp, hbt, hret⟩ | ⟨-, hnil, -⟩
      · obtain ⟨hot, hlenBs, hplanOk⟩ := hplanfacts p hp
        subst hot
        exact stores_nohalt F hplanOk hbb hr hbt hret hs₂ hhid₂ hE₂ htermNf
          (forall₂_imp_mem hHE fun h hh b' hb' => by rw [hkeep h (Cx.keepIds_hid hh)]; exact hb') hnd
          (body_inv hP hbb hex hpi) hrest₂
      · subst hnil
        have := ConvTests.execBodyO_nil.mp hrest₂
        cases this
  · rcases body_sim hC F hPlans hnd hbb hr bb.body (k := 0) (kend := bb.body.length) (by simp) (by simp) hbody hz₁
      hzsub hu₁ hs hhid hE hFA hHE hpi hbody' with
      ⟨x', hx, hex⟩ | ⟨x', hxx, hex⟩ | ⟨env₂'', env₂, st₂, st₂'', w₂, hle, hs₂, hhid₂, hE₂, hFA₂, hkeep, hex, hrest₂⟩
    · exact .inl ⟨x', hx, .done (.bodyHalt hbb he₁ hex)⟩
    · cases hxx
    · have hpi₂ := body_inv hP hbb hex hpi
      have hHE₂ : List.Forall₂ (fun h b' => env₂''[h]? = some (H.Val.ptr b' 0)) cx.hid outBs :=
        forall₂_imp_mem hHE fun h hh b' hb' => by rw [hkeep h (Cx.keepIds_hid hh)]; exact hb'
      rcases hterm with ⟨p, ops, hp, hbt, hret⟩ | ⟨hne, hnil, hterm'⟩
      · obtain ⟨hot, hlenBs, hplanOk⟩ := hplanfacts p hp
        subst hot
        obtain ⟨vs, vs', st₁', hterm₁, rfl, hs₁, hRets⟩ := term_ret F hp hplanOk hbb hr hbt hret hs₂ hhid₂ hE₂
          htermNf hFA₂ hex hHE₂ hnd hlenBs hpi₂ hrest₂ ht
        refine .inr ⟨.ret vs st₂, .done (.ret hbb he₁ hex hterm₁), ?_⟩
        exact hEret vs' vs st₁' st₂ w₂ (InjW.le_trans hρw hle) hs₁ (by simp only [RetRel, hp]; exact hRets)
      · subst hnil
        have h3 := ConvTests.execBodyO_nil.mp hrest₂
        injection h3 with e1 e2
        subst e1 e2
        obtain ⟨r, hr₁, htres⟩ := term_other F hbb hr hs₂ hE₂ htermNf hpi₂ hterm' ht
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, -⟩ := htres
            subst hdd
            have h1 := term_state_goto ht
            have h2 := term_state_goto hr₁
            subst h1 h2
            have hin : OneBlock (HLang c I) C f (env, prev, bb.id, st) (.next (env₂, some bb.id, d', st₃)) :=
              .goto hbb he₁ hex hr₁
            exact .inr ⟨(env₂, some bb.id, d', st₃), ⟨rfl, rfl, w₂, bb.id, bb, rfl, InjW.le_trans hρw hle,
              hs₂, hhid₂, oneBlock_inv hP hbi hin, hbb, hE₂, hHE₂, hFA₂.2⟩, fun o ho => .next hin ho⟩
          | ret vs st₃ => exact htres.elim
          | halt x => exact htres.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ', hle', hv, hs₃⟩ := htres
            have hpn : cx.plan? = none := by
              cases hpl : cx.plan? with
              | none => rfl
              | some p =>
                exfalso
                obtain ⟨hnr, -⟩ : (HLang c I).term env₂ st₂ bb.term (.ret vs st₃) ∧ True := ⟨hr₁, trivial⟩
                have h' : hTRes st₂ (H.stepTerm I env₂ st₂ bb.term) = some (.ret vs st₃) := hr₁
                cases hx : H.stepTerm I env₂ st₂ bb.term <;> rw [hx] at h' <;> simp [hTRes] at h'
                rename_i vs₀
                exact stepTerm_not_ret' I env₂ st₂ (hne p · hpl) vs₀ hx
            refine .inr ⟨.ret vs st₃, .done (.ret hbb he₁ hex hr₁), hEret vs' vs st₃' st₃ ρ'
              (InjW.le_trans hρw (InjW.le_trans hle hle')) hs₃ (by simp only [RetRel, hpn]; exact hv)⟩
          | goto d st₃ => exact htres.elim
          | halt x => exact htres.elim
        | halt x' =>
          cases r with
          | halt x =>
            have hxx : x' = x := htres
            subst hxx
            exact .inr ⟨.halt x', .done (.halt hbb he₁ hex hr₁), hEhalt x'⟩
          | goto d st₃ => exact htres.elim
          | ret vs st₃ => exact htres.elim

theorem enter_nil_phis' {env : HEnv} {prev : Option Nat} {b : HBlock} (h : b.phis = []) :
    (HLang c I).enter env prev b = some env := by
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

theorem block_of_head' {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  cases hb : f.blocks with
  | nil => simp [hb] at h
  | cons x xs =>
    simp only [hb, List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?, hb]

theorem enter_keep {structs : List (String × List Ty)} {env' : HEnv} {prev : Option Nat} {ob : HBlock}
    {env₁' : HEnv} (h : H.enter structs env' prev ob = some env₁') :
    ∀ x, x ∉ ob.phis.map (·.dst) → env₁'[x]? = env'[x]? := by
  rw [enter_phiVals] at h
  obtain ⟨vals, -, hbind⟩ := Option.bind_eq_some_iff.mp h
  intro x hx
  exact (bindVals_get hbind).1 x (by simpa [List.map_map, Function.comp_def] using hx)

theorem aligned_block {cx : Cx} {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs)
    (hf' : f'.blocks = e' :: bs') (hid₀ : e₀.id = e'.id) {z u : List Nat}
    (hrest : BlocksSpec cx false bs bs' z u) {id : Nat} (hne : id ≠ e'.id) {ob : HBlock}
    (hob : f'.block? id = some ob) :
    ∃ (bb : HBlock) (z₁ u₁ : List Nat), f.block? id = some bb ∧ BlockSpec cx false bb ob z₁ u₁ ∧
      z₁.Sublist z ∧ u₁.Sublist u := by
  have hne' : (e'.id == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  have hob' : bs'.find? (·.id == id) = some ob := by
    simpa only [HFunc.block?, hf', List.find?_cons, hne'] using hob
  obtain ⟨bb, first', z₁, u₁, hbb, hBS, hz, hu, hfirst⟩ := blocksSpec_find hrest hob'
  have hf1 : first' = false := by
    cases first' with
    | false => rfl
    | true => exact absurd (hfirst rfl).1 (by simp)
  subst hf1
  refine ⟨bb, z₁, u₁, ?_, hBS, hz, hu⟩
  have hne₀ : (e₀.id == id) = false := by rw [hid₀]; exact hne'
  simp only [HFunc.block?, hf, List.find?_cons, hne₀]
  exact hbb

theorem zs_nodup (F : FnFacts c.structs sigMap f f' cx a zs us) : zs.Nodup := by
  have := F.extraNd
  simp only [extraOf, List.nodup_append] at this
  exact this.2.1

/-- A block of the output other than the entry's, from a state related to the input's. -/
theorem sim_step (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    (hnd : outBs.Nodup) {ρ : InjW} {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hEret : ∀ vs' vs st₁' st₁ w, InjW.le ρ w → StRelW w st₁' st₁ → RetRel c.structs cx.plan? outBs w st₁' vs' vs →
      E (.ret vs' st₁') (.ret vs st₁))
    (hEhalt : ∀ x, E (.halt x) (.halt x))
    (hplanfacts : ∀ gp, cx.plan? = some gp → outTys = gp.outTys ∧
      outBs.length = gp.outTys.length ∧ PlanOk c.structs gp)
    {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hid₀ : e₀.id = e'.id) {z₂ u₂ : List Nat} (hrest : BlocksSpec cx false bs bs' z₂ u₂)
    (hzs : z₂.Sublist zs) (hus : u₂.Sublist us) :
    Sim2 (HLang c I) (HLang c I) C' C f' f
      (QRel c I f cx us outBs outTys ρ) E := by
  have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
  rintro ⟨env', prev', id', st'⟩ ⟨env, prev, id, st⟩ n'
    ⟨hprev, hid, w, p, pblk, hp, hρw, hs, hhid, hbi, hpb, hE, hHE, hRA⟩ h₁
  subst hprev hid hp
  have hr := hbi.reach
  obtain ⟨ob, env₁', hob, he, hrest'⟩ := h₁.parts
  obtain ⟨-, hedge, -⟩ := hbi.2.2
  obtain ⟨pblk', hpblk, hsucc⟩ := edge_skel.mp hedge
  have hne : id' ≠ e'.id := by
    have := MemLeg.no_entry_edge F.hP hhead (List.mem_of_find?_eq_some hpblk) hsucc
    rwa [hid₀] at this
  obtain ⟨bb, z₁, u₁, hbb, hBS, hz, hu⟩ := aligned_block hf hf' hid₀ hrest hne hob
  have hBS' := hBS
  obtain ⟨hbid, hphis, hnone, hphisNf, htermNf, pre, out₀, rest, z₀, z₁', a₁, hfirst1, hfirst0, hbody, hzeq,
    hterm⟩ := hBS
  obtain ⟨-, hout₀, hz₀⟩ := hfirst0 rfl
  subst hout₀
  have he' : H.enter c.structs env' (some p) ob = some env₁' := (enter_eq c I env' (some p) ob).trans he
  obtain ⟨env₁, he₁, hE₁⟩ := EnvB.enter F hpb hbb hbi hE (F.hend hpb) hBS' he'
  have hmem : bb ∈ f.blocks := List.mem_of_find?_eq_some hbb
  have he₁' : (HLang c I).enter env (some p) bb = some env₁ := (enter_eq c I env (some p) bb).symm.trans he₁
  have hkeep_hid : ∀ h ∈ cx.hid, env₁'[h]? = env'[h]? := fun h hh => by
    rw [enter_keep he' h (fun hm => ?_)]
    rw [hphis] at hm
    obtain ⟨φ, hφ, hφd⟩ := List.mem_map.mp hm
    obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
    simp only [mapPhi] at hφd
    exact F.hid_fresh h hh φ₀.ty (hφd ▸ decl_phi hmem hφ₀)
  have hHE₁ : List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs :=
    forall₂_imp_mem hHE fun h hh b hb => by rw [hkeep_hid h hh]; exact hb
  have hpi := point_zero F.hP hbi hbb he₁'
  have hid' : bb.id = id' := by simpa using List.find?_some hbb
  have hz₁' : z₁'.Sublist zs := by
    have : z₁'.Sublist z₁ := by rw [hzeq]; exact List.sublist_append_right _ _
    exact this.trans (hz.trans hzs)
  have hu₁ : ∀ x ∈ u₁, x ∈ goneOf cx us := fun x hx =>
    List.mem_append.mpr (Or.inr ((hu.trans hus).subset hx))
  have hne' : id' ≠ cx.entry := by
    obtain ⟨e, he, hee⟩ := F.entryHead
    rw [hhead] at he
    obtain rfl := Option.some.inj he
    rw [← hee, hid₀]
    exact hne
  obtain rfl : pblk' = pblk := Option.some.inj (hpblk.symm.trans hpb)
  have hRA₁ : RAt c cx outBs w id' 0 env₁' env₁ st' := RAt.step hRA (InjW.le_refl w)
    (fun R hR hb => F.beforeR_edge hR hpb hsucc hb)
    (fun R hR _ hpre => RPre.frame hpre rfl rfl (hkeep_hid R.h (F.rfoldH_mem hR)) (fun b' _ hm => ⟨rfl, hm⟩))
    (fun R hR => enter_keep he₁ R.r (fun hm => by
      obtain ⟨φ, hφ, hφr⟩ := List.mem_map.mp hm
      exact (F.dst_ne (decl_phi hmem hφ) (hnone φ hφ) (R.r, R.h) (F.rfolds R hR).ren).1 hφr))
    (fun R hR => hkeep_hid R.h (F.rfoldH_mem hR))
  have := block_tail hC F hPlans hnd hEret hEhalt hplanfacts hbb hr hbody hid' ((zs_nodup F).sublist hz₁')
    (fun x hx => hz₁'.subset hx) hu₁ htermNf hterm hρw hs hhid hE₁ ⟨fun hbe => absurd hbe hne', hRA₁⟩ hHE₁ hpi hbi
    he₁' hrest'
  rcases this with h | h
  · exact .inl h
  · refine .inr ?_
    cases n' <;> exact h

theorem blocksSpec_cons_inv {cx : Cx} {first : Bool} {b b' : HBlock} {bs bs' : List HBlock} {z u : List Nat}
    (h : BlocksSpec cx first (b :: bs) (b' :: bs') z u) :
    ∃ z₁ u₁ z₂ u₂, BlockSpec cx first b b' z₁ u₁ ∧ BlocksSpec cx false bs bs' z₂ u₂ ∧
      z = z₁ ++ z₂ ∧ u = u₁ ++ u₂ := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, _, _, h1, h2, rfl, rfl⟩

theorem filterMap_loads (ls : List (Nat × Nat × Nat × Ty)) :
    (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1)).filterMap (fun s => s.dsts.head?.map (·.1)) =
      ls.map (·.2.2.1) := by
  simp only [loadStmt]
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.filterMap_cons, List.head?_cons, Option.map_some]
    rw [ih]

/-- The entry block of the output, against the input's. -/
theorem entry_tail (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    (hnd : outBs.Nodup) {ρ : InjW} {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hEret : ∀ vs' vs st₁' st₁ w, InjW.le ρ w → StRelW w st₁' st₁ → RetRel c.structs cx.plan? outBs w st₁' vs' vs →
      E (.ret vs' st₁') (.ret vs st₁))
    (hEhalt : ∀ x, E (.halt x) (.halt x))
    (hplanfacts : ∀ gp, cx.plan? = some gp → outTys = gp.outTys ∧
      outBs.length = gp.outTys.length ∧ PlanOk c.structs gp)
    {e₀ e' : HBlock} {bs bs' : List HBlock} (hf : f.blocks = e₀ :: bs) (hf' : f'.blocks = e' :: bs')
    (hid₀ : e₀.id = e'.id) (hbl : BlocksSpec cx true (e₀ :: bs) (e' :: bs') zs us)
    {args : List H.Val} {env₀' : HEnv} {st' st : H.State} (hs : StRelW ρ st' st)
    (hhid : HidInv c.structs (rfBlocks cx outBs) outBs outTys ρ st')
    (hentry : ∀ {ls : List (Nat × Nat × Nat × Ty)},
      (∀ l ∈ ls, (l.1, l.2.1, l.2.2.1) ∈ cx.hints.loads ∧ (l.1, l.2.1, l.2.2.2) ∈ cx.byvals) →
      ls.map (fun l => (l.1, l.2.2.1)) = cx.hints.loads.map (fun x => (x.1, x.2.2)) →
      ((ls.map (·.2.2.1)).Nodup ∧ ∀ x ∈ ls.map (·.2.2.1), x ∈ zs) →
      ∃ e_start : HEnv, H.bindVals c.structs {} f.params args = some e_start ∧
        ∀ {out₀ : List HStmt} {bo : (HLang c I).BO},
          ExecBodyO (HLang c I) C' env₀' (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ++ out₀) st' bo →
          ∃ env₁' : HEnv, ExecBodyO (HLang c I) C' env₁' out₀ st' bo ∧
            EnvC f cx us ρ cx.entry 0 env₁' e_start ∧
            List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs ∧
            FoldsAt c cx outBs ρ cx.entry 0 env₁' e_start st' st)
    {n' : Next (HLang c I)} (h₁ : OneBlock (HLang c I) C' f' (env₀', none, e'.id, st') n') :
    ∃ e_start : HEnv, H.bindVals c.structs {} f.params args = some e_start ∧
      ((∃ x, (HLang c I).Excuse x ∧ ExecBlocksO (HLang c I) C f (e_start, none, e₀.id, st) (.halt x)) ∨
        StepPost c I C f (QRel c I f cx us outBs outTys ρ) E
          (e_start, none, e₀.id, st) n') := by
  have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
  have hhead' : f'.blocks.head? = some e' := by rw [hf']; rfl
  obtain ⟨z₁, u₁, z₂, u₂, hBS, hrest, hzeq, hueq⟩ := blocksSpec_cons_inv hbl
  obtain ⟨hbid, hphis, hnone, hphisNf, htermNf, pre, out₀, rest, z₀, z₁', a₁, hfirst1, hfirst0, hbody, hzeq',
    hterm⟩ := hBS
  have hentryid : e₀.id = cx.entry := by
    obtain ⟨e, he, hee⟩ := F.entryHead
    have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
    rw [hhead] at he
    obtain rfl := Option.some.inj he
    exact hee
  obtain ⟨hpre, hbody_eq, hz₀⟩ := hfirst1 rfl
  obtain ⟨ls, hpre_ls, hmem, hmap⟩ := entryPrefix_spec cx hpre
  have hz₀' : z₀ = ls.map (·.2.2.1) := by rw [hz₀, hpre_ls, filterMap_loads]
  have hzsub₁ : z₁'.Sublist zs := by
    rw [hzeq, hzeq']
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hz₀sub : z₀.Sublist zs := by
    rw [hzeq, hzeq']
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  obtain ⟨e_start, hp_in, hwin⟩ := hentry hmem hmap
    ⟨hz₀' ▸ (zs_nodup F).sublist hz₀sub, fun x hx => hz₀sub.subset (hz₀' ▸ hx)⟩
  refine ⟨e_start, hp_in, ?_⟩
  have hbb : f.block? e₀.id = some e₀ := block_of_head' hhead
  have hob0 : f'.block? e'.id = some e' := block_of_head' hhead'
  obtain ⟨ob, env₁', hob, he, hrest'⟩ := h₁.parts
  obtain rfl : e' = ob := (Option.some.inj (hob.symm.trans hob0)).symm
  obtain ⟨-, henv₁⟩ := enter_none_phis ((enter_eq c I env₀' none e').trans he)
  have henv₁' : env₀' = env₁' := henv₁.symm
  subst henv₁'
  have he₁ : (HLang c I).enter e_start none e₀ = some e_start := enter_nil_phis' (MemLeg.entry_phis_nil F.hP hhead)
  have hbi := entry_inv F.hP hhead hp_in
  have hpi := point_zero F.hP hbi hbb he₁
  have hr := hbi.reach
  have hu₁' : ∀ x ∈ u₁, x ∈ goneOf cx us := fun x hx =>
    List.mem_append.mpr (Or.inr (by rw [hueq]; exact List.mem_append.mpr (Or.inl hx)))
  have hzn : z₁'.Nodup := (zs_nodup F).sublist hzsub₁
  have hrest₁ : (∃ x, ExecBodyO (HLang c I) C' env₀' e'.body st' (.halt x) ∧ n' = .done (.halt x)) ∨
      ∃ (env₂' : HEnv) (st₂' : H.State) (r' : TRes H.Val H.State H.Outcome),
        ExecBodyO (HLang c I) C' env₀' e'.body st' (.cont env₂' st₂') ∧
        (HLang c I).term env₂' st₂' e'.term r' ∧ n' = Next.ofT e'.id env₂' r' := hrest'
  rw [← hid₀] at hrest₁
  rcases hrest₁ with ⟨x, hbody', rfl⟩ | ⟨env₂', st₂', r', hbody', ht, rfl⟩
  · obtain ⟨env₁'', hexec, hE₁, hHE₁, hFA₁⟩ := hwin (by rw [← hpre_ls, ← hbody_eq]; exact hbody')
    rw [← hentryid] at hE₁ hFA₁
    exact block_tail hC F hPlans hnd hEret hEhalt hplanfacts hbb hr hbody rfl hzn (fun x hx => hzsub₁.subset hx)
      hu₁' htermNf hterm (InjW.le_refl ρ) hs hhid hE₁ hFA₁ hHE₁ hpi hbi he₁ (.inl ⟨x, hexec, rfl⟩)
  · obtain ⟨env₁'', hexec, hE₁, hHE₁, hFA₁⟩ := hwin (by rw [← hpre_ls, ← hbody_eq]; exact hbody')
    rw [← hentryid] at hE₁ hFA₁
    exact block_tail hC F hPlans hnd hEret hEhalt hplanfacts hbb hr hbody rfl hzn (fun x hx => hzsub₁.subset hx)
      hu₁' htermNf hterm (InjW.le_refl ρ) hs hhid hE₁ hFA₁ hHE₁ hpi hbi he₁ (.inr ⟨env₂', st₂', r', hexec, ht, rfl⟩)

theorem blocksSpec_head {cx : Cx} {first : Bool} {bs : List HBlock} {e' : HBlock} {bs' : List HBlock}
    {z u : List Nat} (h : BlocksSpec cx first bs (e' :: bs') z u) : ∃ e₀ bs₀, bs = e₀ :: bs₀ := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl⟩

/-- A call of the function, from the entry block on. -/
theorem func_tail (hC : CallLeConv (kOf sigMap c I) C' C) (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) {outBs : List Nat} {outTys : List Ty}
    (hnd : outBs.Nodup) {ρ : InjW} {E : (HLang c I).FO → (HLang c I).FO → Prop}
    (hEret : ∀ vs' vs st₁' st₁ w, InjW.le ρ w → StRelW w st₁' st₁ → RetRel c.structs cx.plan? outBs w st₁' vs' vs →
      E (.ret vs' st₁') (.ret vs st₁))
    (hEhalt : ∀ x, E (.halt x) (.halt x))
    (hplanfacts : ∀ gp, cx.plan? = some gp → outTys = gp.outTys ∧
      outBs.length = gp.outTys.length ∧ PlanOk c.structs gp)
    {args : List H.Val} {env₀' : HEnv} {st' st : H.State} (hs : StRelW ρ st' st)
    (hhid : HidInv c.structs (rfBlocks cx outBs) outBs outTys ρ st') {e' : HBlock}
    (he' : f'.blocks.head? = some e')
    (hentry : ∀ {ls : List (Nat × Nat × Nat × Ty)},
      (∀ l ∈ ls, (l.1, l.2.1, l.2.2.1) ∈ cx.hints.loads ∧ (l.1, l.2.1, l.2.2.2) ∈ cx.byvals) →
      ls.map (fun l => (l.1, l.2.2.1)) = cx.hints.loads.map (fun x => (x.1, x.2.2)) →
      ((ls.map (·.2.2.1)).Nodup ∧ ∀ x ∈ ls.map (·.2.2.1), x ∈ zs) →
      ∃ e_start : HEnv, H.bindVals c.structs {} f.params args = some e_start ∧
        ∀ {out₀ : List HStmt} {bo : (HLang c I).BO},
          ExecBodyO (HLang c I) C' env₀' (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ++ out₀) st' bo →
          ∃ env₁' : HEnv, ExecBodyO (HLang c I) C' env₁' out₀ st' bo ∧
            EnvC f cx us ρ cx.entry 0 env₁' e_start ∧
            List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs ∧
            FoldsAt c cx outBs ρ cx.entry 0 env₁' e_start st' st)
    {o' : (HLang c I).FO} (hr' : ExecBlocksO (HLang c I) C' f' (env₀', none, e'.id, st') o') :
    ∃ o, ExecFuncO (HLang c I) C f args st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ E o' o) := by
  have hbl := blocks_spec F.blocks
  have hf'b : f'.blocks = e' :: f'.blocks.tail := by
    cases hb : f'.blocks with
    | nil => rw [hb] at he'; simp at he'
    | cons x xs =>
      rw [hb] at he'
      simp only [List.head?_cons, Option.some.injEq] at he'
      subst he'
      rfl
  rw [hf'b] at hbl
  obtain ⟨e₀, bs₀, hf⟩ := blocksSpec_head hbl
  rw [hf] at hbl
  obtain ⟨z₁, u₁, z₂, u₂, hBS, hrest, hzeq, hueq⟩ := blocksSpec_cons_inv hbl
  have hid₀ : e₀.id = e'.id := hBS.id
  have hhead : f.blocks.head? = some e₀ := by rw [hf]; rfl
  have hsim := sim_step hC F hPlans hnd hEret hEhalt hplanfacts hf hf'b hid₀ hrest
    (by rw [hzeq]; exact List.sublist_append_right _ _) (by rw [hueq]; exact List.sublist_append_right _ _)
  cases hr' with
  | next h₁ hr₁ =>
    obtain ⟨e_start, hp_in, hres⟩ := entry_tail hC F hPlans hnd hEret hEhalt hplanfacts hf hf'b hid₀ hbl hs hhid
      hentry h₁
    rcases hres with ⟨x, hx, hexec⟩ | ⟨t, hQ, hfol⟩
    · exact ⟨.halt x, ⟨e₀, e_start, hhead, hp_in, hexec⟩, .inl ⟨x, rfl, hx⟩⟩
    · obtain ⟨o, ho, hor⟩ := hsim.run hr₁ t hQ
      exact ⟨o, ⟨e₀, e_start, hhead, hp_in, hfol o ho⟩, hor⟩
  | done h₁ =>
    obtain ⟨e_start, hp_in, hres⟩ := entry_tail hC F hPlans hnd hEret hEhalt hplanfacts hf hf'b hid₀ hbl hs hhid
      hentry h₁
    rcases hres with ⟨x, hx, hexec⟩ | ⟨o, ho, hE⟩
    · exact ⟨.halt x, ⟨e₀, e_start, hhead, hp_in, hexec⟩, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨o, ⟨e₀, e_start, hhead, hp_in, ho⟩, .inr hE⟩

/-- An accepted pair of functions is a `FuncSimConv` at the conventions of the plans. -/
theorem func_sim (F : FnFacts c.structs sigMap f f' cx a zs us)
    (hPlans : ∀ g gp, sigMap.lookup g = some gp → PlanOk c.structs gp) (C : CallRel (HLang c I)) :
    FuncSimConv (kOf sigMap c I) f.name C f' f := by
  intro C' hC ρ cl o' hpre ⟨e', env₀', he', hp', hr'⟩
  have hsm : cx.plan? = sigMap.lookup f.name := congrArg Cx.plan? F.cxdef
  have hp'' : H.bindVals c.structs {} f'.params cl.args' = some env₀' := hp'
  have he'' : f'.blocks.head? = some e' := he'
  rcases cl with ⟨args', st', args, st⟩
  cases hgp : sigMap.lookup f.name with
  | none =>
    have hk : kOf sigMap c I f.name = Conv.id (Rel2.injW c c I) := by simp [kOf, hgp]
    rw [hk] at hpre ⊢
    obtain ⟨hv, hs⟩ := hpre
    obtain ⟨o, hex, hor⟩ := func_tail hC F hPlans List.nodup_nil (outBs := []) (outTys := [])
      (E := (Conv.id (Rel2.injW c c I)).post ρ ⟨args', st', args, st⟩) (ρ := ρ)
      (fun vs' vs st₁' st₁ w hle hs₁ hv₁ => ⟨w, hle, hs₁,
        (show List.Forall₂ (ValRel w.inj) vs' vs by simpa [RetRel, hsm, hgp] using hv₁)⟩)
      (fun x => rfl) (fun gp hgp' => by rw [hsm, hgp] at hgp'; cases hgp') hs ⟨.nil, by simp⟩ he''
      (fun hmem hmap hz => entry_win_none F hgp hv hp'' hmem hmap) hr'
    exact ⟨o, hex, hor⟩
  | some gp =>
    have hk : kOf sigMap c I f.name = byvalConv c I gp := by simp [kOf, hgp]
    rw [hk] at hpre ⊢
    obtain ⟨hs, outBs, rest', byvalBs, hargs', hfresh, hA, hnd⟩ := hpre
    have hplanOk := hPlans f.name gp hgp
    obtain ⟨o, hex, hor⟩ := func_tail hC F hPlans (List.nodup_append.mp hnd).1 (outBs := outBs) (outTys := gp.outTys)
      (E := (byvalConv c I gp).post ρ ⟨args', st', args, st⟩) (ρ := ρ)
      (fun vs' vs st₁' st₁ w hle hs₁ hv₁ => ⟨w, hle, hs₁, outBs, rest', hargs', hfresh.length_eq,
        by simpa [RetRel, hsm, hgp] using hv₁⟩)
      (fun x => rfl) (fun gp' hgp' => by
        rw [hsm, hgp] at hgp'
        cases hgp'
        exact ⟨rfl, hfresh.length_eq, hplanOk⟩) hs
      ⟨forall₂_imp_mem hfresh fun b hb T hT => Or.inr (by obtain ⟨-, -, -, blk, h1, h2⟩ := hT; exact ⟨blk, h1, h2⟩),
        fun b hb _ => by
          obtain ⟨T, hT⟩ := forall₂_mem_left hfresh b hb
          exact ⟨hT.2.1, hT.2.2.1⟩⟩ he''
      (fun hmem hmap hz => entry_win F hgp hplanOk hargs' hfresh.length_eq hA hnd hfresh hp'' hmem hmap hz) hr'
    exact ⟨o, hex, hor⟩

end sim

end Fe.Sonatina.Stage3.Place.ObjByval
