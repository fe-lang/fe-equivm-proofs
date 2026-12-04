import Fe.Sonatina.Stage3.Steps.ObjByvalRet

/-!
# Terminators and the entry block (`s3/s4b`)

A terminator the pass keeps (`term_other`) and the `return` of a function with a plan (`term_ret`: the stores
of its hidden outputs and the return of the direct results); the entry block: the parameters, bound by the
arguments the convention gives, and the loads of the by-value parameters (`entry_win`, `entry_win_none`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

section terms

variable {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)} {sigMap : List (String × SigPlan)}
  {f f' : HFunc} {cx : Cx} {a : Nat} {zs us : List Nat}

/-- A terminator the pass keeps, with its operands renamed. -/
theorem term_other (F : FnFacts c.structs sigMap f f' cx a zs us) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {env' env : HEnv}
    {st' st : H.State} {w : InjW} (hs : StRelW w st' st) (hE : EnvC f cx us w b blk.body.length env' env)
    (hnf : ∀ o ∈ blk.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hpi : PointInv f c.structs b blk.body.length env) {t' : HTerm}
    (hterm : t' = blk.term.mapOps cx.rn) {r' : TRes H.Val H.State H.Outcome}
    (ht : (HLang c I).term env' st' t' r') :
    ∃ r, (HLang c I).term env st blk.term r ∧ (Rel2.injW c c I).tres w r' r := by
  have hrel := term_ops_rel F hb hr hpi hE hnf (fun o ho x hx p hp hpx hbe => F.hend hb hbe p hp)
  set keys := blk.term.ops.flatMap Operand.ids with hkeys
  have hEM : EnvM keys (S11a.renId cx.ren) w.inj env' env := by
    intro k hk v' hv'
    obtain ⟨o, ho, hko⟩ := List.mem_flatMap.mp hk
    obtain ⟨v, v₂, hv, hv₂, hrel'⟩ := hrel o ho
    cases o with
    | imm _ _ => simp [Operand.ids] at hko
    | var x =>
      simp only [Operand.ids, List.mem_singleton] at hko
      subst hko
      simp only [H.evalOp, renOp] at hv hv₂
      rw [hv₂] at hv'
      obtain rfl := Option.some.inj hv'
      exact ⟨v, hv, hrel'⟩
  have hag : ∀ o ∈ blk.term.ops, H.evalOp env' (renOp (S11a.renId cx.ren) o) =
      H.evalOp (pullEnv keys (S11a.renId cx.ren) env') o := by
    intro o ho
    rw [evalOp_pull (fun x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩)]
  have ht' : hTRes st' (H.stepTerm I env' st' (blk.term.mapOps (renOp (S11a.renId cx.ren)))) = some r' := by
    rw [← show t' = blk.term.mapOps (renOp (S11a.renId cx.ren)) from hterm]
    exact ht
  rw [stepTerm_mapOps I st' (renOp (S11a.renId cx.ren)) blk.term hag] at ht'
  obtain ⟨r, hr₁, hr₂⟩ := hterm_relW (env := Rel.envSub (L := HLang c I) fun w => ValRel w.inj) hs hEM.pull ht'
  exact ⟨r, hr₁, (Rel.toRel2_tres (Rel.injWWith c I _) w r' r).mpr hr₂⟩

theorem outTysOf_rets : ∀ (ms : List RetMode),
    outTysOf ms = ms.filterMap fun | .out t => some t | .direct _ => none
  | [] => rfl
  | .out T :: ms => by simp [outTysOf, outTysOf_rets ms]
  | .direct T :: ms => by simp [outTysOf, outTysOf_rets ms]

theorem outCount_rets : ∀ (ms : List RetMode),
    outCount ms = (ms.filterMap fun | .out t => some t | .direct _ => none).length
  | [] => rfl
  | .out T :: ms => by simp [outCount, outCount_rets ms]
  | .direct T :: ms => by simp [outCount, outCount_rets ms]

theorem forall₂_zip_snd {α β γ : Type} {P : β → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {ys : List γ}, l₁.length = l₂.length → List.Forall₂ P l₂ ys →
      List.Forall₂ (fun p y => P p.2 y) (l₁.zip l₂) ys
  | [], [], _, _, .nil => .nil
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: l₁, c :: l₂, _, h, .cons hp hs => .cons hp (forall₂_zip_snd (by simpa using h) hs)

/-- A return fold's hidden output is one of the plan's, with the root's type. -/
theorem rfold_typed (F : FnFacts c.structs sigMap f f' cx a zs us) {gp : SigPlan} (hgp : cx.plan? = some gp) :
    ∀ R ∈ cx.hints.rfolds, ∃ i : Nat, cx.hid[i]? = some R.h ∧ gp.outTys[i]? = some R.T := by
  intro R hR
  obtain ⟨p, i, hp, hi, hT⟩ := (F.rfolds R hR).typed
  rw [hgp] at hp
  obtain rfl := Option.some.inj hp
  exact ⟨i, hi, hT⟩

theorem rfold_ok (F : FnFacts c.structs sigMap f f' cx a zs us) {gp : SigPlan} (hgp : cx.plan? = some gp)
    (hplan : PlanOk c.structs gp) :
    ∀ R ∈ cx.hints.rfolds, (∀ n, H.sizeOf c.structs sizeFuel R.T = some n → 0 < n) ∧
      Ty.vType c.structs sizeFuel R.T = true := by
  intro R hR
  obtain ⟨i, -, hT⟩ := rfold_typed F hgp R hR
  obtain ⟨n', h1, h2, h3⟩ := hplan.1 R.T (List.mem_of_getElem? hT)
  refine ⟨fun n hn => ?_, h3⟩
  rw [h1] at hn
  cases hn
  exact h2

/-- The `return` of a function with a plan: the stores of the hidden outputs, then the return of the direct
    results.  The input returns the values the output stores and returns, related. -/
theorem term_ret (F : FnFacts c.structs sigMap f f' cx a zs us) {gp : SigPlan} (hgp : cx.plan? = some gp)
    (hplan : PlanOk c.structs gp) {outBs : List Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {ops : List Operand} (hbt : blk.term = .base (.ret ops))
    {rest : List HStmt} {t' : HTerm} (hret : cx.retWin gp blk ops rest t' = .ok ())
    {env' env : HEnv} {st' st : H.State} {w : InjW} (hs : StRelW w st' st)
    (hid : HidInv c.structs (rfBlocks cx outBs) outBs gp.outTys w st')
    (hE : EnvC f cx us w b blk.body.length env' env)
    (hnf : ∀ o ∈ blk.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hFA : FoldsAt c cx outBs w b blk.body.length env' env st' st)
    {env₀ : HEnv} {st₀ : H.State} (hbody : ExecBodyO (HLang c I) C env₀ blk.body st₀ (.cont env st))
    (hhid : List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) cx.hid outBs) (hnd : outBs.Nodup)
    (hlen : outBs.length = gp.outTys.length) (hpi : PointInv f c.structs b blk.body.length env)
    {env₃' : HEnv} {st₃' : H.State} (hexec : ExecBodyO (HLang c I) C' env' rest st' (.cont env₃' st₃'))
    {r' : TRes H.Val H.State H.Outcome} (ht : (HLang c I).term env₃' st₃' t' r') :
    ∃ (vs vs' : List H.Val) (st₁' : H.State), (HLang c I).term env st blk.term (.ret vs st) ∧
      r' = .ret vs' st₁' ∧ StRelW w st₁' st ∧ RetsRel c.structs w.inj st₁' gp.rets outBs vs' vs := by
  obtain ⟨hlen_ops, stores, loads, ds, hsplit, hrest, -, hdrop, hterm'⟩ := retWin_spec hret
  subst hterm'
  have hrel := term_ops_rel F hb hr hpi hE hnf (fun o ho x hx p hp hpx hbe => F.hend hb hbe p hp)
  have hops' : ∀ o ∈ ops, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (cx.rn o) = some v' ∧
      ValRel w.inj v' v := fun o ho => hrel o (by rw [hbt]; simpa [HTerm.ops, Term.args] using ho)
  obtain ⟨vs, ys, hvs, hys, hrel_ys⟩ := ops_forall₂ cx.rn ops hops'
  have hmap : (gp.rets.zip ops).map (·.1) = gp.rets := List.map_fst_zip hlen_ops.ge
  have hl := forall₂_zip_snd (l₁ := gp.rets) (P := fun a y => H.evalOp env' (cx.rn a) = some y)
    hlen_ops.symm hys
  obtain ⟨hresF, hresU⟩ := ret_hid_facts hid hhid hnd
  have hfresh : List.Forall₂ (fun (hb : Nat × Nat) T => cx.isRf hb.1 = false →
      ∃ blk, st'.blocks[hb.2]? = some blk ∧ FreshBlk c.structs T blk) (cx.hid.zip outBs)
      (outTysOf ((gp.rets.zip ops).map (·.1))) := by
    rw [hmap, outTysOf_rets]; exact hresF
  have hpos : ∀ T, RetMode.out T ∈ (gp.rets.zip ops).map (·.1) → ∃ n, H.sizeOf c.structs sizeFuel T = some n ∧
      0 < n ∧ Ty.vType c.structs sizeFuel T = true := by
    intro T hT
    rw [hmap] at hT
    exact hplan.1 T (by simp only [SigPlan.outTys, List.mem_filterMap]; exact ⟨_, hT, rfl⟩)
  obtain ⟨st₁', hs₁, hfr, hout, hds, hex'⟩ := exec_stores cx F.structs_eq w st (gp.rets.zip ops) cx.hid stores loads ds outBs ys vs []
    env' st' (.cont env₃' st₃') hsplit hnd hl hrel_ys hhid hfresh hpos hs hresU (by rw [hrest] at hexec; simpa using hexec)
  have h3 := ConvTests.execBodyO_nil.mp hex'
  injection h3 with e1 e2
  subst e1 e2
  obtain ⟨vs'', hvs'', rfl⟩ := (ConvTests.term_ret I ds env₃' st₃' r').mp ht
  rw [hds] at hvs''
  obtain rfl := Option.some.inj hvs''
  refine ⟨vs, directsOf (gp.rets.zip ops |>.map (·.1)) ys, st₃', ?_, rfl, hs₁, ?_⟩
  · rw [hbt]
    exact (ConvTests.term_ret I ops env st _).mpr ⟨vs, hvs, rfl⟩
  · have hvsF : List.Forall₂ (fun mo val => H.evalOp env mo.2 = some val) (gp.rets.zip ops) vs :=
      forall₂_zip_snd (l₁ := gp.rets) (P := fun a y => H.evalOp env a = some y) hlen_ops.symm (mapM_forall₂ hvs)
    have htail := tail_facts F hb (retSplit_loads cx _ _ _ _ _ hsplit) hdrop (rfold_ok F hgp hplan) hbody
    have hload := outsLoad_rf cx hs₁ hFA.2.2.1 (gp.rets.zip ops) cx.hid stores loads ds outBs vs hsplit hvsF hhid
      htail
    rw [hmap] at hout hload ⊢
    refine retsRel_of_outs hrel_ys (fun T hT => ?_) hout hload ?_ ?_
    · obtain ⟨n, h1, h2, -⟩ := hpos T (by rw [hmap]; exact hT)
      exact ⟨n, h1, h2⟩
    · rw [outCount_rets]; exact hlen
    · rw [← hlen_ops, hys.length_eq, hrel_ys.length_eq]

/-- The stores of a `return` do not halt. -/
theorem stores_nohalt (F : FnFacts c.structs sigMap f f' cx a zs us) {gp : SigPlan} (hplan : PlanOk c.structs gp)
    {outBs : List Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {ops : List Operand} (hbt : blk.term = .base (.ret ops))
    {rest : List HStmt} {t' : HTerm} (hret : cx.retWin gp blk ops rest t' = .ok ())
    {env' env : HEnv} {st' st : H.State} {w : InjW} (hs : StRelW w st' st)
    (hid : HidInv c.structs (rfBlocks cx outBs) outBs gp.outTys w st')
    (hE : EnvC f cx us w b blk.body.length env' env)
    (hnf : ∀ o ∈ blk.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hhid : List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) cx.hid outBs) (hnd : outBs.Nodup)
    (hpi : PointInv f c.structs b blk.body.length env) {x : Outcome}
    (hexec : ExecBodyO (HLang c I) C' env' rest st' (.halt x)) : False := by
  obtain ⟨hlen_ops, stores, loads, ds, hsplit, hrest, -, -, hterm'⟩ := retWin_spec hret
  have hrel := term_ops_rel F hb hr hpi hE hnf (fun o ho x hx p hp hpx hbe => F.hend hb hbe p hp)
  have hops' : ∀ o ∈ ops, ∃ v v', H.evalOp env o = some v ∧ H.evalOp env' (cx.rn o) = some v' ∧
      ValRel w.inj v' v := fun o ho => hrel o (by rw [hbt]; simpa [HTerm.ops, Term.args] using ho)
  obtain ⟨vs, ys, hvs, hys, hrel_ys⟩ := ops_forall₂ cx.rn ops hops'
  have hmap : (gp.rets.zip ops).map (·.1) = gp.rets := List.map_fst_zip hlen_ops.ge
  have hl := forall₂_zip_snd (l₁ := gp.rets) (P := fun a y => H.evalOp env' (cx.rn a) = some y)
    hlen_ops.symm hys
  obtain ⟨hresF, hresU⟩ := ret_hid_facts hid hhid hnd
  have hfresh : List.Forall₂ (fun (hb : Nat × Nat) T => cx.isRf hb.1 = false →
      ∃ blk, st'.blocks[hb.2]? = some blk ∧ FreshBlk c.structs T blk) (cx.hid.zip outBs)
      (outTysOf ((gp.rets.zip ops).map (·.1))) := by
    rw [hmap, outTysOf_rets]; exact hresF
  have hpos : ∀ T, RetMode.out T ∈ (gp.rets.zip ops).map (·.1) → ∃ n, H.sizeOf c.structs sizeFuel T = some n ∧
      0 < n ∧ Ty.vType c.structs sizeFuel T = true := by
    intro T hT
    rw [hmap] at hT
    exact hplan.1 T (by simp only [SigPlan.outTys, List.mem_filterMap]; exact ⟨_, hT, rfl⟩)
  obtain ⟨st₁', -, -, -, -, hex'⟩ := exec_stores cx F.structs_eq w st (gp.rets.zip ops) cx.hid stores loads ds outBs ys vs []
    env' st' (.halt x) hsplit hnd hl hrel_ys hhid hfresh hpos hs hresU (by rw [hrest] at hexec; simpa using hexec)
  have h3 := ConvTests.execBodyO_nil.mp hex'
  cases h3

/-! ## The entry loads -/

theorem loadOf_spec {byvals : List (Nat × Nat × Ty)} {x : Nat × Nat × Nat} {s : HStmt}
    (h : Cx.loadOf byvals x = .ok s) : ∃ T, s = loadStmt x.2.2 T x.2.1 ∧ (x.1, x.2.1, T) ∈ byvals := by
  obtain ⟨p, q, v⟩ := x
  simp only [Cx.loadOf] at h
  split at h
  · rename_i p' q' T hfind
    split at h
    · rename_i hq
      injection h with h
      subst h
      have hq' : q' = q := by simpa using hq
      subst hq'
      have hp : p' = p := by simpa using List.find?_some hfind
      subst hp
      exact ⟨T, rfl, List.mem_of_find?_eq_some hfind⟩
    · cases h
  · cases h

theorem entryPrefix_spec (cx : Cx) {pre : List HStmt} (h : cx.entryPrefix = .ok pre) :
    ∃ ls : List (Nat × Nat × Nat × Ty), pre = ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ∧
      (∀ l ∈ ls, (l.1, l.2.1, l.2.2.1) ∈ cx.hints.loads ∧ (l.1, l.2.1, l.2.2.2) ∈ cx.byvals) ∧
      ls.map (fun l => (l.1, l.2.2.1)) = cx.hints.loads.map (fun x => (x.1, x.2.2)) := by
  unfold Cx.entryPrefix at h
  generalize cx.hints.loads = L at h ⊢
  induction L generalizing pre with
  | nil =>
    have h' : (Except.ok [] : Except String (List HStmt)) = Except.ok pre := h
    injection h' with h'
    subst h'
    exact ⟨[], rfl, by simp, rfl⟩
  | cons x L ih =>
    rw [List.mapM_cons] at h
    cases hx : Cx.loadOf cx.byvals x with
    | error e =>
      rw [hx] at h
      have h' : (Except.error e : Except String (List HStmt)) = Except.ok pre := h
      cases h'
    | ok s =>
      rw [hx] at h
      cases hr : L.mapM (Cx.loadOf cx.byvals) with
      | error e =>
        rw [hr] at h
        have h' : (Except.error e : Except String (List HStmt)) = Except.ok pre := h
        cases h'
      | ok rest =>
        rw [hr] at h
        have h' : (Except.ok (s :: rest) : Except String (List HStmt)) = Except.ok pre := h
        injection h' with h'
        subst h'
        obtain ⟨ls, hpre, hmem, hmap⟩ := ih hr
        obtain ⟨T, hs, hb⟩ := loadOf_spec hx
        subst hs
        obtain ⟨p, q, v⟩ := x
        refine ⟨(p, q, v, T) :: ls, by simp [hpre], fun l hl => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨List.mem_cons_self .., hb⟩
        · obtain ⟨h1, h2⟩ := hmem l hl
          exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-! ## The parameters -/

theorem go_entry {structs : List (String × List Ty)} {ρ : InjW} {st' : H.State}
    {ms : List ArgMode} {rest' args : List H.Val} {bs : List Nat}
    (hA : ArgsRel structs ρ st' ms rest' args bs) :
    ∀ (ps ps' : List (Nat × Ty)) (bv : List (Nat × Nat × Ty)), paramsOk.go ms ps ps' = .ok bv →
      (ps.map (·.1)).Nodup → (ps'.map (·.1)).Nodup → (∀ p q T, (p, q, T) ∈ bv → q ∉ ps.map (·.1)) → bs.Nodup →
      ps.length = args.length ∧ ps'.length = rest'.length ∧
      (∀ p q T, (p, q, T) ∈ bv → p ∈ ps.map (·.1) ∧ q ∈ ps'.map (·.1) ∧ ArgMode.byval T ∈ ms) ∧
      (∀ x v, ((ps.map (·.1)).zip args).lookup x = some v → x ∉ bv.map (·.1) →
        ∃ v', ((ps'.map (·.1)).zip rest').lookup x = some v' ∧ ValRel ρ.inj v' v) ∧
      (∀ p q T, (p, q, T) ∈ bv → ∀ a, ((ps.map (·.1)).zip args).lookup p = some a →
        ∃ b blk, ((ps'.map (·.1)).zip rest').lookup q = some (H.Val.ptr b 0) ∧ st'.blocks[b]? = some blk ∧
          HoldsBlk structs ρ.inj T a blk ∧ ρ.nL ≤ b ∧ ρ.inj.map b = none ∧ ρ.priv b = none ∧ b ∈ bs) ∧
      (∀ p q T, (p, q, T) ∈ bv → ∀ v, ((ps'.map (·.1)).zip rest').lookup q = some v →
        ∃ b, v = H.Val.ptr b 0 ∧ b ∈ bs) ∧
      (∀ p q T p₂ q₂ T₂ b, (p, q, T) ∈ bv → (p₂, q₂, T₂) ∈ bv →
        ((ps'.map (·.1)).zip rest').lookup q = some (H.Val.ptr b 0) →
        ((ps'.map (·.1)).zip rest').lookup q₂ = some (H.Val.ptr b 0) → q = q₂) := by
  induction hA with
  | nil =>
    intro ps ps' bv hgo hn hn' hbq hbsnd
    cases ps <;> cases ps' <;> simp [paramsOk.go] at hgo
    subst hgo
    exact ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩
  | @direct T ms a' a as' as bs hv hA ih =>
    intro ps ps' bv hgo hn hn' hbq hbsnd
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · rename_i hpp
      have hpp' : p = p' := by simpa using hpp
      subst hpp'
      simp only [List.map_cons, List.nodup_cons] at hn hn'
      obtain ⟨hl1, hl2, hm, h1, h2, i6, i7⟩ := ih ps₀ ps₀' bv hgo hn.2 hn'.2 (fun p₁ q T₁ hmem hq =>
        hbq p₁ q T₁ hmem (by simp [hq])) hbsnd
      refine ⟨by simp [hl1], by simp [hl2], fun p₁ q T₁ hmem => ?_, fun x v hx hxb => ?_,
        fun p₁ q T₁ hmem a₁ ha₁ => ?_, fun p₁ q T₁ hmem v hv => ?_,
        fun p₁ q₁ T₁ p₂ q₂ T₂ b hm1 hm2 hl1' hl2' => ?_⟩
      · obtain ⟨h3, h4, h5⟩ := hm p₁ q T₁ hmem
        exact ⟨List.mem_cons_of_mem _ (by simpa using h3), List.mem_cons_of_mem _ (by simpa using h4),
          List.mem_cons_of_mem _ h5⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.lookup] at hx ⊢
        by_cases hxp : x == p.1
        · rw [hxp] at hx ⊢
          simp only [↓reduceIte, Option.some.injEq] at hx ⊢
          subst hx
          exact ⟨a', rfl, hv⟩
        · rw [Bool.not_eq_true] at hxp
          rw [hxp] at hx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
          exact h1 x v hx hxb
      · obtain ⟨h3, h4, h5⟩ := hm p₁ q T₁ hmem
        have hp1 : p₁ ≠ p.1 := fun e => hn.1 (by rw [← e]; simpa using h3)
        have hq1 : q ≠ p.1 := fun e => hn'.1 (by rw [← e]; simpa using h4)
        simp only [List.map_cons, List.zip_cons_cons, List.lookup] at ha₁ ⊢
        rw [show (p₁ == p.1) = false from beq_eq_false_iff_ne.mpr hp1] at ha₁
        rw [show (q == p.1) = false from beq_eq_false_iff_ne.mpr hq1]
        simp only [Bool.false_eq_true, ↓reduceIte] at ha₁ ⊢
        exact h2 p₁ q T₁ hmem a₁ ha₁
      · obtain ⟨-, h4', -⟩ := hm p₁ q T₁ hmem
        have hq1 : q ≠ p.1 := fun e => hn'.1 (by rw [← e]; simpa using h4')
        simp only [List.map_cons, List.zip_cons_cons, List.lookup] at hv
        rw [show (q == p.1) = false from beq_eq_false_iff_ne.mpr hq1] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv
        exact i6 p₁ q T₁ hmem v hv
      · obtain ⟨-, h4a, -⟩ := hm p₁ q₁ T₁ hm1
        obtain ⟨-, h4b, -⟩ := hm p₂ q₂ T₂ hm2
        have hq1 : q₁ ≠ p.1 := fun e => hn'.1 (by rw [← e]; simpa using h4a)
        have hq2 : q₂ ≠ p.1 := fun e => hn'.1 (by rw [← e]; simpa using h4b)
        simp only [List.map_cons, List.zip_cons_cons, List.lookup] at hl1' hl2'
        rw [show (q₁ == p.1) = false from beq_eq_false_iff_ne.mpr hq1] at hl1'
        rw [show (q₂ == p.1) = false from beq_eq_false_iff_ne.mpr hq2] at hl2'
        simp only [Bool.false_eq_true, ↓reduceIte] at hl1' hl2'
        exact i7 p₁ q₁ T₁ p₂ q₂ T₂ b hm1 hm2 hl1' hl2'
    · cases hgo
  | @byval T ms b' a as' as bs blk hnL hmap hpriv hblk hH hA ih =>
    intro ps ps' bv hgo hn hn' hbq hbsnd
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · rename_i hpp
      split at hgo
      · rename_i r hr
        simp only [Except.ok.injEq] at hgo
        subst hgo
        simp only [List.map_cons, List.nodup_cons] at hn hn'
        have hbn := List.nodup_cons.mp hbsnd
        obtain ⟨hl1, hl2, hm, h1, h2, i6, i7⟩ := ih ps₀ ps₀' r hr hn.2 hn'.2 (fun p₁ q T₁ hmem hq =>
          hbq p₁ q T₁ (List.mem_cons_of_mem _ hmem) (by simp [hq])) hbn.2
        have tail_lk : ∀ p₁ q T₁, (p₁, q, T₁) ∈ r → ∀ v,
            (((p' :: ps₀').map (·.1)).zip (H.Val.ptr b' 0 :: as')).lookup q = some v →
            ((ps₀'.map (·.1)).zip as').lookup q = some v := by
          intro p₁ q T₁ hmem v hv
          obtain ⟨-, h4, -⟩ := hm p₁ q T₁ hmem
          have hq1 : q ≠ p'.1 := fun e => hn'.1 (by rw [← e]; simpa using h4)
          simp only [List.map_cons, List.zip_cons_cons, List.lookup] at hv
          rw [show (q == p'.1) = false from beq_eq_false_iff_ne.mpr hq1] at hv
          simpa using hv
        refine ⟨by simp [hl1], by simp [hl2], fun p₁ q T₁ hmem => ?_, fun x v hx hxb => ?_,
          fun p₁ q T₁ hmem a₁ ha₁ => ?_, fun p₁ q T₁ hmem v hv => ?_,
          fun p₁ q₁ T₁ p₂ q₂ T₂ b hm1 hm2 hl1' hl2' => ?_⟩
        · rcases List.mem_cons.mp hmem with h | h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨List.mem_cons_self .., List.mem_cons_self .., List.mem_cons_self ..⟩
          · obtain ⟨h3, h4, h5⟩ := hm p₁ q T₁ h
            exact ⟨List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4, List.mem_cons_of_mem _ h5⟩
        · have hxin : x ∈ (p :: ps₀).map (·.1) := by
            have := Steps.mem_of_lookup hx
            simpa using (List.of_mem_zip this).1
          simp only [List.map_cons, List.zip_cons_cons, List.lookup] at hx ⊢
          by_cases hxp : x == p.1
          · exfalso
            apply hxb
            simp only [beq_iff_eq] at hxp
            simp [hxp]
          · rw [Bool.not_eq_true] at hxp
            have hxq : (x == p'.1) = false := beq_eq_false_iff_ne.mpr fun e =>
              hbq p.1 p'.1 T (List.mem_cons_self ..) (by rw [← e]; exact hxin)
            rw [hxp] at hx
            rw [hxq]
            simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
            exact h1 x v hx (fun hm' => hxb (by simp [hm']))
        · rcases List.mem_cons.mp hmem with h | h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, ↓reduceIte,
              Option.some.injEq] at ha₁ ⊢
            subst ha₁
            exact ⟨b', blk, rfl, hblk, hH, hnL, hmap, hpriv, List.mem_cons_self ..⟩
          · obtain ⟨h3, h4, h5⟩ := hm p₁ q T₁ h
            have hp1 : p₁ ≠ p.1 := fun e => hn.1 (by rw [← e]; simpa using h3)
            have hq1 : q ≠ p'.1 := fun e => hn'.1 (by rw [← e]; simpa using h4)
            simp only [List.map_cons, List.zip_cons_cons, List.lookup] at ha₁ ⊢
            rw [show (p₁ == p.1) = false from beq_eq_false_iff_ne.mpr hp1] at ha₁
            rw [show (q == p'.1) = false from beq_eq_false_iff_ne.mpr hq1]
            simp only [Bool.false_eq_true, ↓reduceIte] at ha₁ ⊢
            obtain ⟨b₂, blk₂, h6, h7, h8, h9, h10, h11, h12⟩ := h2 p₁ q T₁ h a₁ ha₁
            exact ⟨b₂, blk₂, h6, h7, h8, h9, h10, h11, List.mem_cons_of_mem _ h12⟩
        · rcases List.mem_cons.mp hmem with h | h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, ↓reduceIte,
              Option.some.injEq] at hv
            subst hv
            exact ⟨b', rfl, List.mem_cons_self ..⟩
          · obtain ⟨b₂, hb₂, hb₂m⟩ := i6 p₁ q T₁ h v (tail_lk p₁ q T₁ h v hv)
            exact ⟨b₂, hb₂, List.mem_cons_of_mem _ hb₂m⟩
        · have hhead : ∀ q₃ b₃, q₃ = p'.1 →
              (((p' :: ps₀').map (·.1)).zip (H.Val.ptr b' 0 :: as')).lookup q₃ = some (H.Val.ptr b₃ 0) →
              b₃ = b' := by
            intro q₃ b₃ hq hl
            subst hq
            simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, ↓reduceIte,
              Option.some.injEq] at hl
            exact (ptr_inj hl).symm
          rcases List.mem_cons.mp hm1 with h1' | h1' <;> rcases List.mem_cons.mp hm2 with h2' | h2'
          · simp only [Prod.mk.injEq] at h1' h2'
            rw [h1'.2.1, h2'.2.1]
          · simp only [Prod.mk.injEq] at h1'
            obtain ⟨-, rfl, -⟩ := h1'
            have hb := hhead _ b rfl hl1'
            obtain ⟨b₂, hb₂, hb₂m⟩ := i6 _ _ _ h2' _ (tail_lk _ _ _ h2' _ hl2')
            have := ptr_inj hb₂
            subst hb
            exact absurd (this ▸ hb₂m) hbn.1
          · simp only [Prod.mk.injEq] at h2'
            obtain ⟨-, rfl, -⟩ := h2'
            have hb := hhead _ b rfl hl2'
            obtain ⟨b₂, hb₂, hb₂m⟩ := i6 _ _ _ h1' _ (tail_lk _ _ _ h1' _ hl1')
            have := ptr_inj hb₂
            subst hb
            exact absurd (this ▸ hb₂m) hbn.1
          · exact i7 p₁ q₁ T₁ p₂ q₂ T₂ b h1' h2' (tail_lk _ _ _ h1' _ hl1') (tail_lk _ _ _ h2' _ hl2')
      · cases hgo
    · cases hgo

theorem args_fits {structs : List (String × List Ty)} {ρ : InjW} {st' : H.State}
    {ms : List ArgMode} {rest' args : List H.Val} {bs : List Nat}
    (hA : ArgsRel structs ρ st' ms rest' args bs) :
    ∀ (ps ps' : List (Nat × Ty)) (bv : List (Nat × Nat × Ty)), paramsOk.go ms ps ps' = .ok bv →
      ps.map (·.2) = ms.map ArgMode.ty → H.Val.fitsEach structs rest' (ps'.map (·.2)) = true →
      H.Val.fitsEach structs args (ps.map (·.2)) = true := by
  induction hA with
  | nil =>
    intro ps ps' bv hgo _ _
    cases ps <;> cases ps' <;> simp [paramsOk.go] at hgo
    simp [H.Val.fitsEach]
  | @direct T ms a' a as' as bs hv hA ih =>
    intro ps ps' bv hgo hty hfit
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · rename_i hpp
      have hpp' : p = p' := by simpa using hpp
      subst hpp'
      simp only [List.map_cons, H.Val.fitsEach, Bool.and_eq_true] at hfit hty ⊢
      obtain ⟨h1, h2⟩ := List.cons.inj hty
      exact ⟨by rw [← ValRel.fitsIn_eq structs hv]; exact hfit.1, ih ps₀ ps₀' bv hgo h2 hfit.2⟩
    · cases hgo
  | @byval T ms b' a as' as bs blk hnL hmap hpriv hblk hH hA ih =>
    intro ps ps' bv hgo hty hfit
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · rename_i hpp
      split at hgo
      · rename_i r hr
        simp only [List.map_cons, H.Val.fitsEach, Bool.and_eq_true] at hfit hty ⊢
        obtain ⟨h1, h2⟩ := List.cons.inj hty
        refine ⟨?_, ih ps₀ ps₀' r hr h2 hfit.2⟩
        obtain ⟨n, a₀, cs₀, hn, hvt, hsz, hbs, hk, hA₀, hfit₀, hv₀, hcs₀, hbytes⟩ := hH
        rw [h1]
        simp only [ArgMode.ty]
        rw [← ValRel.fitsIn_eq structs hv₀]
        exact hfit₀
      · cases hgo
    · cases hgo

/-! ## Lookups in environments built by binding -/

theorem fold_get :
    ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (env : HEnv) (x : Nat), (ds.map (·.1)).Nodup →
      ((ds.zip vs).foldl (fun e p => e.insert p.1.1 p.2) env)[x]? =
        match ((ds.map (·.1)).zip vs).lookup x with
        | some v => some v
        | none => env[x]?
  | [], _, env, x, _ => by simp
  | d :: ds, [], env, x, _ => by simp
  | d :: ds, v :: vs, env, x, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.lookup]
    rw [fold_get ds vs (env.insert d.1 v) x hnd.2]
    by_cases hx : x = d.1
    · rw [hx]
      have hn : ((ds.map (·.1)).zip vs).lookup d.1 = none := by
        have : d.1 ∉ ds.map (·.1) := hnd.1
        clear hnd
        induction ds generalizing vs with
        | nil => simp
        | cons d₀ ds ih =>
          cases vs with
          | nil => simp
          | cons v₀ vs =>
            simp only [List.map_cons, List.mem_cons, not_or] at this
            simp only [List.map_cons, List.zip_cons_cons, List.lookup]
            rw [show (d.1 == d₀.1) = false from beq_eq_false_iff_ne.mpr this.1]
            exact ih vs this.2
      rw [hn]
      simp [insert_get]
    · rw [show (x == d.1) = false from beq_eq_false_iff_ne.mpr hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ((ds.map (·.1)).zip vs).lookup x with
      | some v' => rfl
      | none => simp [insert_get, hx, Ne.symm hx]

theorem lookup_append_none {α : Type} {l₁ l₂ : List (Nat × α)} {x : Nat} (h : l₁.lookup x = none) :
    (l₁ ++ l₂).lookup x = l₂.lookup x := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    · cases h
    · exact ih h

theorem lookup_append_some {α : Type} {l₁ l₂ : List (Nat × α)} {x : Nat} {v : α} (h : l₁.lookup x = some v) :
    (l₁ ++ l₂).lookup x = some v := by
  induction l₁ with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    · exact h
    · exact ih h

theorem lookup_none_of_notin {α : Type} {ids : List Nat} {vs : List α} {x : Nat} (h : x ∉ ids) :
    (ids.zip vs).lookup x = none := by
  induction ids generalizing vs with
  | nil => simp
  | cons d ds ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [List.zip_cons_cons, List.lookup]
      rw [show (x == d) = false from beq_eq_false_iff_ne.mpr h.1]
      exact ih h.2

theorem lookup_exists {α : Type} {ids : List Nat} {vs : List α} {x : Nat} (hx : x ∈ ids)
    (hl : ids.length = vs.length) : ∃ v, (ids.zip vs).lookup x = some v := by
  induction ids generalizing vs with
  | nil => simp at hx
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.lookup]
      by_cases h : x = d
      · subst h; exact ⟨v, by simp⟩
      · rw [show (x == d) = false from beq_eq_false_iff_ne.mpr h]
        exact ih (by simpa [h] using hx) (by simpa using hl)

theorem params_nodup {f : HFunc} (hP : hPre f = true) : (f.params.map (·.1)).Nodup := by
  have h : (f.decls.map (·.1)).Nodup := by
    unfold H.HFunc.decls
    rw [declTypes_keys]
    exact Steps.UniqueDefs.of_ssa (hPre_ssa hP)
  unfold H.HFunc.decls H.Parse.declTypes at h
  rw [List.map_append] at h
  exact (List.nodup_append.mp h).1

theorem fitsEach_append_right {structs : List (String × List Ty)} :
    ∀ {vs₁ vs₂ : List H.Val} {ts₁ ts₂ : List Ty}, vs₁.length = ts₁.length →
      H.Val.fitsEach structs (vs₁ ++ vs₂) (ts₁ ++ ts₂) = true → H.Val.fitsEach structs vs₂ ts₂ = true
  | [], vs₂, [], ts₂, _, h => by simpa using h
  | v :: vs₁, vs₂, t :: ts₁, ts₂, hl, h => by
    simp only [List.cons_append, H.Val.fitsEach, Bool.and_eq_true] at h
    exact fitsEach_append_right (by simpa using hl) h.2
  | [], _, _ :: _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, hl, _ => by simp at hl

theorem forall₂_lookup_zip {α : Type} : ∀ (ks : List Nat) (vs : List α), ks.Nodup → ks.length = vs.length →
    List.Forall₂ (fun k v => (ks.zip vs).lookup k = some v) ks vs
  | [], [], _, _ => .nil
  | k :: ks, v :: vs, hn, hl => by
    simp only [List.nodup_cons] at hn
    refine .cons (by simp) ?_
    have := forall₂_lookup_zip ks vs hn.2 (by simpa using hl)
    exact forall₂_imp_mem this fun k' hk' v' h => by
      simp only [List.zip_cons_cons, List.lookup]
      rw [show (k' == k) = false from beq_eq_false_iff_ne.mpr (fun e => hn.1 (e ▸ hk'))]
      exact h
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem env_of_fold (ds : List (Nat × Ty)) (vs : List H.Val) (x : Nat) (hnd : (ds.map (·.1)).Nodup) :
    ((ds.zip vs).foldl (fun e p => e.insert p.1.1 p.2) ({} : HEnv))[x]? = ((ds.map (·.1)).zip vs).lookup x := by
  rw [fold_get ds vs {} x hnd]
  cases ((ds.map (·.1)).zip vs).lookup x with
  | some v => rfl
  | none => simp

/-- The entry block of a function with a plan: the parameters, bound by the arguments the convention
    gives, and the loads of the by-value parameters. -/
theorem entry_win (F : FnFacts c.structs sigMap f f' cx a zs us) {gp : SigPlan}
    (hgp : sigMap.lookup f.name = some gp) (hplan : PlanOk c.structs gp) {ρ : InjW} {st' st : H.State}
    {args args' rest' : List H.Val} {outBs byvalBs : List Nat}
    (hargs' : args' = outBs.map (fun b => H.Val.ptr b 0) ++ rest') (hm : outBs.length = gp.outTys.length)
    (hA : ArgsRel c.structs ρ st' gp.args rest' args byvalBs) (hnd : (outBs ++ byvalBs).Nodup)
    (hout : List.Forall₂ (fun b T => ρ.nL ≤ b ∧ ρ.inj.map b = none ∧ ρ.priv b = none ∧
      ∃ blk, st'.blocks[b]? = some blk ∧ FreshBlk c.structs T blk) outBs gp.outTys)
    {env₀' : HEnv} (hp' : H.bindVals c.structs {} f'.params args' = some env₀')
    {ls : List (Nat × Nat × Nat × Ty)}
    (hls_mem : ∀ l ∈ ls, (l.1, l.2.1, l.2.2.1) ∈ cx.hints.loads ∧ (l.1, l.2.1, l.2.2.2) ∈ cx.byvals)
    (hls_map : ls.map (fun l => (l.1, l.2.2.1)) = cx.hints.loads.map (fun x => (x.1, x.2.2)))
    (hls_z : (ls.map (·.2.2.1)).Nodup ∧ ∀ x ∈ ls.map (·.2.2.1), x ∈ zs) :
    ∃ e_start : HEnv, H.bindVals c.structs {} f.params args = some e_start ∧
      ∀ {out₀ : List HStmt} {bo : (HLang c I).BO},
        ExecBodyO (HLang c I) C' env₀' (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ++ out₀) st' bo →
        ∃ env₁' : HEnv, ExecBodyO (HLang c I) C' env₁' out₀ st' bo ∧
          EnvC f cx us ρ cx.entry 0 env₁' e_start ∧
          List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs ∧
          FoldsAt c cx outBs ρ cx.entry 0 env₁' e_start st' st := by
  have hdr := F.hdr
  simp only [hgp] at hdr
  obtain ⟨hrets, hpo⟩ := hdr
  obtain ⟨hhid_eq, htys, hin, hdl, hgo⟩ := paramsOk_spec hpo
  set m := gp.outTys.length with hmdef
  have hhidlen : cx.hid.length = m := by
    have h1 : ((f'.params.take m).map (·.2)).length = gp.hiddenTys.length := by rw [htys]
    simp only [List.length_map, List.length_take, SigPlan.hiddenTys] at h1
    rw [hhid_eq, List.length_map, List.length_take]
    omega
  have hpl : f'.params = f'.params.take m ++ f'.params.drop m := (List.take_append_drop m _).symm
  have hids : f'.params.map (·.1) = cx.hid ++ (f'.params.drop m).map (·.1) := by
    conv_lhs => rw [hpl]
    rw [List.map_append, hhid_eq]
  obtain ⟨hl', -, henv'⟩ := Cfg.AdceH.bindVals_iff.mp hp'
  obtain ⟨-, hfit'⟩ := bindVals_fitsEach hp'
  have hndall : (f'.params.map (·.1)).Nodup := F.paramsNd
  rw [hids] at hndall
  have hnd' := List.nodup_append.mp hndall
  have hzip : (f'.params.map (·.1)).zip args' =
      cx.hid.zip (outBs.map fun b => H.Val.ptr b 0) ++ ((f'.params.drop m).map (·.1)).zip rest' := by
    rw [hids, hargs']
    exact List.zip_append (by simp [hhidlen, hm])
  have henv0 : ∀ x, env₀'[x]? = (((f'.params.map (·.1)).zip args').lookup x) := by
    intro x
    rw [henv']
    exact env_of_fold f'.params args' x F.paramsNd
  -- ids that are fresh
  have hex := F.extraNd
  simp only [extraOf, List.nodup_append] at hex
  have hq_hid : ∀ q ∈ cx.byvals.map (·.2.1), q ∉ cx.hid := fun q hq hh =>
    hex.1.2.2 q hh q hq rfl
  have hq_z : ∀ q ∈ cx.byvals.map (·.2.1), q ∉ zs := fun q hq hz =>
    hex.2.2 q (List.mem_append.mpr (Or.inr hq)) q hz rfl
  have hbq : ∀ p q T, (p, q, T) ∈ cx.byvals → q ∉ f.params.map (·.1) := by
    intro p q T hmem hq
    obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hq
    have hd : f.Decl x.1 x.2 := decl_param hx
    have : q ∈ extraOf cx zs := by
      simp only [extraOf, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨(p, q, T), hmem, rfl⟩))
    exact ObjLower.not_decl_of_lookup_none (F.extraFresh q this) x.2 (hxq ▸ hd)
  obtain ⟨hl1, hl2, hmem5, hN1, hN2, hN3, hN4⟩ := go_entry hA f.params (f'.params.drop m) cx.byvals hgo
    (params_nodup F.hP) hnd'.2.1 hbq (List.nodup_append.mp hnd).2.1
  have hfits : H.Val.fitsEach c.structs args (f.params.map (·.2)) = true := by
    have hty : f'.params.map (·.2) = (f'.params.take m).map (·.2) ++ (f'.params.drop m).map (·.2) := by
      rw [← List.map_append, List.take_append_drop]
    rw [hargs', hty, htys] at hfit'
    have hfit_rest := fitsEach_append_right (structs := c.structs) (by simp [SigPlan.hiddenTys, hm, hmdef]) hfit'
    exact args_fits hA f.params (f'.params.drop m) cx.byvals hgo (by rw [hin]; rfl) hfit_rest
  have hbind_in := bindVals_of_fitsEach (structs := c.structs) (env := ({} : HEnv)) (ds := f.params)
    (vs := args) hl1.symm hfits
  refine ⟨_, hbind_in, fun {out₀ bo} hrun => ?_⟩
  have hstart : ∀ x, ((f.params.zip args).foldl (fun e p => e.insert p.1.1 p.2) ({} : HEnv))[x]? =
      ((f.params.map (·.1)).zip args).lookup x := fun x => env_of_fold f.params args x (params_nodup F.hP)
  have henvq : ∀ q, q ∉ cx.hid → env₀'[q]? =
      ((((f'.params.drop m).map (·.1)).zip rest').lookup q) := by
    intro q hq₀
    rw [henv0, hzip, lookup_append_none (lookup_none_of_notin hq₀)]
  have hbvf : ∀ p q T, (p, q, T) ∈ cx.byvals → ∃ (b : Nat) (blk : H.MemBlock) (a₀ : H.Val),
      (((f'.params.drop m).map (·.1)).zip rest').lookup q = some (H.Val.ptr b 0) ∧
      st'.blocks[b]? = some blk ∧ HoldsBlk c.structs ρ.inj T a₀ blk ∧
      ((f.params.zip args).foldl (fun e p => e.insert p.1.1 p.2) ({} : HEnv))[p]? = some a₀ ∧
      ρ.nL ≤ b ∧ ρ.inj.map b = none ∧ ρ.priv b = none ∧ b ∈ byvalBs ∧
      ∀ n, H.sizeOf c.structs sizeFuel T = some n → 0 < n := by
    intro p q T hbv
    obtain ⟨h5a, h5b, h5c⟩ := hmem5 p q T hbv
    obtain ⟨a₀, ha₀⟩ := lookup_exists h5a (by simpa using hl1)
    obtain ⟨b, blk, hq, hblk, hH, hnL, hmap, hpriv, hbs⟩ := hN2 p q T hbv a₀ ha₀
    refine ⟨b, blk, a₀, hq, hblk, hH, by rw [hstart]; exact ha₀, hnL, hmap, hpriv, hbs, fun n hn => ?_⟩
    obtain ⟨n', h1, h2, h3⟩ := hplan.2 _ h5c
    rw [h1] at hn
    cases hn
    exact h2
  have hld : ∀ l ∈ ls, ∃ (b : Nat) (blk : H.MemBlock) (a₀ : H.Val), env₀'[l.2.1]? = some (H.Val.ptr b 0) ∧
      st'.blocks[b]? = some blk ∧ HoldsBlk c.structs ρ.inj l.2.2.2 a₀ blk ∧
      ((f.params.zip args).foldl (fun e p => e.insert p.1.1 p.2) ({} : HEnv))[l.1]? = some a₀ ∧
      ∀ n, H.sizeOf c.structs sizeFuel l.2.2.2 = some n → 0 < n := by
    intro l hl
    obtain ⟨-, hbv⟩ := hls_mem l hl
    obtain ⟨b, blk, a₀, hq, hblk, hH, hp, -, -, -, -, hpos⟩ := hbvf l.1 l.2.1 l.2.2.2 hbv
    refine ⟨b, blk, a₀, ?_, hblk, hH, hp, hpos⟩
    rw [henvq _ (hq_hid _ (List.mem_map.mpr ⟨_, hbv, rfl⟩))]
    exact hq
  have hdis : ∀ l ∈ ls, ∀ l' ∈ ls, l.2.2.1 ≠ l'.2.1 := fun l hl l' hl' he =>
    hq_z l'.2.1 (List.mem_map.mpr ⟨_, (hls_mem l' hl').2, rfl⟩) (he ▸ hls_z.2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  obtain ⟨env₁', hexec, hagree, hres⟩ := exec_loads (env := ((f.params.zip args).foldl
    (fun e p => e.insert p.1.1 p.2) ({} : HEnv))) (w := ρ) ls out₀ env₀' st' bo hls_z.1 hdis hld hrun
  have hHE₁ : List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid outBs := by
    have h1 := forall₂_lookup_zip cx.hid (outBs.map fun b => H.Val.ptr b 0) hnd'.1 (by simp [hhidlen, hm])
    have h2 := (List.forall₂_map_right_iff).mp h1
    exact forall₂_imp_mem h2 fun h hh b hb => by
      have hx_ls : h ∉ ls.map (·.2.2.1) := fun hm => F.hid_not_zs h hh (hls_z.2 h hm)
      rw [hagree h hx_ls, henv0, hzip, lookup_append_some hb]
  have hRr : ∀ R ∈ cx.hints.rfolds, ((f.params.zip args).foldl (fun e p => e.insert p.1.1 p.2)
      ({} : HEnv))[R.r]? = none := by
    intro R hR
    rw [hstart]
    obtain ⟨blkR, hbR, haR⟩ := (F.rfolds R hR).site
    refine lookup_none_of_notin fun hm => ?_
    obtain ⟨p, hp, hpr⟩ := List.mem_map.mp hm
    exact F.dst_ne_param hbR haR (d := (R.r, .objRef R.T)) (by simp [allocStmt]) hp hpr.symm
  have hcp : cx.plan? = some gp := by
    rw [congrArg Cx.plan? F.cxdef]
    exact hgp
  have hRP : ∀ R ∈ cx.hints.rfolds, RPre c R outBs ρ env₁' st' := by
    intro R hR
    obtain ⟨i, hi, hT⟩ := rfold_typed F hcp R hR
    obtain ⟨b, hbi, hb⟩ := forall₂_getElem? hHE₁ i R.h hi
    obtain ⟨T', hT', hnL, hum, hpr, blk, hblk, hF⟩ := forall₂_getElem? hout i b hbi
    rw [hT] at hT'
    obtain rfl := Option.some.inj hT'
    exact ⟨b, blk, hb, hblk, hF, hum, hpr, hnL, List.mem_of_getElem? hbi, (rfold_ok F hcp hplan R hR).1⟩
  refine ⟨env₁', hexec, ⟨?_, ?_⟩, hHE₁, ?_⟩
  · intro x v ⟨T, hT⟩ hxg hv
    rw [hstart] at hv
    have hxb : x ∉ cx.byvals.map (·.1) := fun hm => hxg (by simp [goneOf, hm])
    obtain ⟨v', hv', hrel⟩ := hN1 x v hv hxb
    refine ⟨v', ?_, hrel⟩
    have hx_hid : x ∉ cx.hid := fun hm => F.hid_fresh x hm T hT
    have hx_ls : x ∉ ls.map (·.2.2.1) := fun hm =>
      ObjLower.not_decl_of_lookup_none (F.extraFresh x (by
        simp only [extraOf, List.mem_append]; exact Or.inr (hls_z.2 x hm))) T hT
    rw [hagree x hx_ls, henv0, hzip, lookup_append_none (lookup_none_of_notin hx_hid)]
    exact hv'
  · intro p hp hg v hv
    rcases F.act_spec p hp with h0 | ⟨G, hG, rfl, hGa⟩
    swap
    · exfalso
      have := hg rfl
      omega
    have hren : cx.ren = cx.hints.ren := by
      rw [congrArg Cx.hints F.cxdef]
      exact congrArg Cx.ren F.cxdef
    rw [hren] at hp
    simp only [Hints.ren, List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨x, hx, rfl⟩ | ⟨G, hG, rfl⟩) | ⟨R, hR, rfl⟩) | hp
    · have hmapped : (x.1, x.2.2) ∈ ls.map (fun l => (l.1, l.2.2.1)) := by
        rw [hls_map]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨l, hl, hlx⟩ := List.mem_map.mp hmapped
      simp only [Prod.mk.injEq] at hlx
      rw [hstart, ← hlx.1] at hv
      obtain ⟨v', hv', hrel⟩ := hres l hl v (by rw [hstart]; exact hv)
      exact ⟨v', by rw [← hlx.2]; exact hv', hrel⟩
    · exfalso
      have h0' : cx.hints.act G.r = 0 := h0
      have := F.act_fold hG
      omega
    · exfalso
      simp only at hv
      rw [hRr R hR] at hv
      cases hv
    · exfalso
      rw [hstart] at hv
      have hmem := List.of_mem_zip (Steps.mem_of_lookup hv)
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem.1
      exact F.callRenParams p hp q hq hqp.symm
  · refine ⟨fun hbe => ?_, fun R hR _ => ⟨hRr R hR, hRP R hR⟩, fun R hR v hv => ?_,
      fun R hR R' hR' bh h1 h2 => hid_inj hHE₁ (List.nodup_append.mp hnd).1 R.h (F.rfoldH_mem hR) R'.h
        (F.rfoldH_mem hR') bh h1 h2⟩
    swap
    · rw [hRr R hR] at hv
      cases hv
    have hq_ls : ∀ G ∈ cx.hints.folds, G.q ∉ ls.map (·.2.2.1) := fun G hG hm =>
      hq_z G.q (List.mem_map.mpr ⟨_, (F.folds G hG).byval, rfl⟩) (hls_z.2 _ hm)
    have hq_h : ∀ G ∈ cx.hints.folds, G.q ∉ cx.hid := fun G hG =>
      hq_hid G.q (List.mem_map.mpr ⟨_, (F.folds G hG).byval, rfl⟩)
    have hqe : ∀ G ∈ cx.hints.folds, env₁'[G.q]? =
        ((((f'.params.drop m).map (·.1)).zip rest').lookup G.q) := fun G hG => by
      rw [hagree G.q (hq_ls G hG), henvq G.q (hq_h G hG)]
    refine ⟨fun G hG G' hG' bq h1 h2 => ?_, fun G hG G' hG' _ _ h => absurd h (by omega),
      fun G hG => ⟨fun _ => ?_, fun h => absurd h (by omega)⟩⟩
    · rw [hqe G hG] at h1
      rw [hqe G' hG'] at h2
      exact hN4 G.p G.q G.T G'.p G'.q G'.T bq (F.folds G hG).byval (F.folds G' hG').byval h1 h2
    · obtain ⟨b, blk, a₀, hlk, hblk, hH, hp, hnL, hmap, hpriv, hbs, hpos⟩ :=
        hbvf G.p G.q G.T (F.folds G hG).byval
      refine ⟨b, blk, a₀, by rw [hqe G hG]; exact hlk, hblk, hH, hp, hnL, hmap, hpriv, fun hb => ?_, hpos⟩
      exact (List.nodup_append.mp hnd).2.2 b hb b hbs rfl

theorem lookup_zip_rel {R : H.Val → H.Val → Prop} :
    ∀ {ids : List Nat} {vs' vs : List H.Val}, List.Forall₂ R vs' vs → ∀ {x : Nat} {v : H.Val},
      (ids.zip vs).lookup x = some v → ∃ v', (ids.zip vs').lookup x = some v' ∧ R v' v
  | _, _, _, .nil, x, v, h => by simp at h
  | [], _, _, .cons _ _, x, v, h => by simp at h
  | d :: ids, v₀' :: vs', v₀ :: vs, .cons hr hrest, x, v, h => by
    simp only [List.zip_cons_cons, List.lookup] at h ⊢
    by_cases hx : x == d
    · rw [hx] at h ⊢
      simp only [↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact ⟨v₀', rfl, hr⟩
    · rw [Bool.not_eq_true] at hx
      rw [hx] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact lookup_zip_rel hrest h

/-- The entry block of a function without a plan. -/
theorem entry_win_none (F : FnFacts c.structs sigMap f f' cx a zs us) (hnone : sigMap.lookup f.name = none)
    {ρ : InjW} {st' st : H.State} {args args' : List H.Val} (hv : List.Forall₂ (ValRel ρ.inj) args' args)
    {env₀' : HEnv} (hp' : H.bindVals c.structs {} f'.params args' = some env₀')
    {ls : List (Nat × Nat × Nat × Ty)}
    (hls_mem : ∀ l ∈ ls, (l.1, l.2.1, l.2.2.1) ∈ cx.hints.loads ∧ (l.1, l.2.1, l.2.2.2) ∈ cx.byvals)
    (hls_map : ls.map (fun l => (l.1, l.2.2.1)) = cx.hints.loads.map (fun x => (x.1, x.2.2))) :
    ∃ e_start : HEnv, H.bindVals c.structs {} f.params args = some e_start ∧
      ∀ {out₀ : List HStmt} {bo : (HLang c I).BO},
        ExecBodyO (HLang c I) C' env₀' (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ++ out₀) st' bo →
        ∃ env₁' : HEnv, ExecBodyO (HLang c I) C' env₁' out₀ st' bo ∧
          EnvC f cx us ρ cx.entry 0 env₁' e_start ∧
          List.Forall₂ (fun h b => env₁'[h]? = some (H.Val.ptr b 0)) cx.hid ([] : List Nat) ∧
          FoldsAt c cx ([] : List Nat) ρ cx.entry 0 env₁' e_start st' st := by
  have hdr := F.hdr
  simp only [hnone] at hdr
  obtain ⟨hpar, -, hhid, hbv⟩ := hdr
  have hls : ls = [] := by
    cases ls with
    | nil => rfl
    | cons l ls => exact absurd (hls_mem l (List.mem_cons_self ..)).2 (by simp [hbv])
  subst hls
  have hloads : cx.hints.loads = [] := by
    simpa using hls_map.symm
  rw [hpar] at hp'
  have hbind_in := bindVals_rel_in (env := ({} : HEnv)) hv hp'
  have hfolds : ∀ G ∈ cx.hints.folds, False := fun G hG => by
    have := (F.folds G hG).byval
    rw [hbv] at this
    simp at this
  have hrf : cx.hints.rfolds = [] := by
    cases hl : cx.hints.rfolds with
    | nil => rfl
    | cons R Rs =>
      obtain ⟨p, i, hp, -⟩ := (F.rfolds R (by rw [hl]; exact List.mem_cons_self ..)).typed
      rw [congrArg Cx.plan? F.cxdef, hnone] at hp
      cases hp
  refine ⟨_, hbind_in, fun {out₀ bo} hrun => ⟨env₀', by simpa using hrun, ⟨?_, ?_⟩, by rw [hhid]; exact .nil,
    ⟨fun _ => ⟨fun G hG => (hfolds G hG).elim, fun G hG => (hfolds G hG).elim, fun G hG => (hfolds G hG).elim⟩,
      fun R hR => absurd hR (by simp [hrf]), fun R hR => absurd hR (by simp [hrf]),
      fun R hR => absurd hR (by simp [hrf])⟩⟩⟩
  · intro x v ⟨T, hT⟩ hxg hv₀
    obtain ⟨-, -, henv'⟩ := Cfg.AdceH.bindVals_iff.mp hp'
    rw [henv', env_of_fold f.params args' x (params_nodup F.hP)]
    rw [env_of_fold f.params args x (params_nodup F.hP)] at hv₀
    exact lookup_zip_rel hv hv₀
  · intro p hp hg v hv₀
    have hren : cx.ren = cx.hints.ren := by
      rw [congrArg Cx.hints F.cxdef]
      exact congrArg Cx.ren F.cxdef
    have hfn : cx.hints.folds = [] := List.eq_nil_iff_forall_not_mem.mpr hfolds
    rw [hren] at hp
    simp only [Hints.ren, hloads, hfn, hrf, List.map_nil, List.nil_append, List.append_nil] at hp
    exfalso
    rw [env_of_fold f.params args p.1 (params_nodup F.hP)] at hv₀
    have hmem := List.of_mem_zip (Steps.mem_of_lookup hv₀)
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem.1
    exact F.callRenParams p hp q hq hqp.symm

end terms

end Fe.Sonatina.Stage3.Place.ObjByval
