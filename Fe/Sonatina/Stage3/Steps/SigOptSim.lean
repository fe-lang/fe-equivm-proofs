import Fe.Sonatina.Stage3.Steps.SigOptAlias

/-!
# The signature plans are a refinement: the simulation (`s3/sigopt`)

The calls, the statements, the blocks and the function of the output simulate the input's, under the conventions of the plans
(`SigOptBase`), with the aliases of the forwarded lanes (`SigOptAlias`).
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)

/-! ## A call -/

section head

variable {c : H.Ctx} {I : ExecutionEnv} {P : Plans} {f : HFunc}

theorem mem_dstIds {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {d : Nat × Ty} (hd : d ∈ s.dsts) :
    d.1 ∈ dstIds f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hd⟩)⟩

theorem mem_dstIds_phi {b : HBlock} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis) : φ.dst ∈ dstIds f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ (List.mem_map_of_mem hφ)⟩

theorem pv_bind {structs : List (String × List Ty)} {σ : List (Nat × Operand)} {e e₁ : HEnv} (hV : PV σ e)
    {ds : List (Nat × Ty)} {vs : List H.Val} (hb : H.bindVals structs e ds vs = some e₁)
    (hσ : ∀ d ∈ ds, σ.lookup d.1 = none) : PV σ e₁ := by
  obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp hb
  exact foldl_pv _ hV (fun z hz => hσ z.1 (List.of_mem_zip hz).1)

theorem calls_stmt (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) :
    argsCheck f (sigma P f) as p.params p.paramTys = true ∧ dstsCheck s.dsts p.lanes p.retTys = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp F.calls b hb) s hs
  simp only [hcall, hp, argsCheckM_eq, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2⟩

/-- A dropped or forwarded result lane is a value the output never reads. -/
theorem dropped_dst (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) :
    ∀ z ∈ p.lanes.zip s.dsts, z.1.kept = false → ¬ Mentions (xform P f) z.2.1 := by
  intro z hz hk hm
  have hz' : (z.2, z.1) ∈ s.dsts.zip p.lanes := by
    have := List.mem_map_of_mem (f := Prod.swap) hz
    rwa [List.zip_swap] at this
  have hl : z.1 ∈ p.lanes := (List.of_mem_zip hz).1
  cases hz1 : z.1 with
  | keep => rw [hz1] at hk; simp [PLane.kept] at hk
  | drop =>
    have hmem : z.2.1 ∈ dropIds P f := by
      unfold dropIds
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩)
      simp only [hcall, hp]
      exact List.mem_filterMap.mpr ⟨(z.2, z.1), hz', by simp [hz1]⟩
    have := F.dead _ hmem
    rw [occurs_of_mentions hm] at this
    cases this
  | fwd i =>
    have hci := List.all_eq_true.mp (List.all_eq_true.mp F.calls b hb) s hs
    simp only [hcall, hp, Bool.and_eq_true] at hci
    have hfi := List.all_eq_true.mp hci.2 (.fwd i) (hz1 ▸ hl)
    have hia : i < as.length := by simpa using hfi
    obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨as[i], List.getElem?_eq_getElem hia⟩
    have hmem : (z.2.1, resolve (constSub P f) a) ∈ sigma P f := by
      refine List.mem_append_right _ ?_
      unfold fwdSub
      refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩
      simp only [hcall, hp]
      exact List.mem_filterMap.mpr ⟨(z.2, z.1), hz', by simp [hz1, ha]⟩
    obtain ⟨o, ho⟩ := lookup_isSome_of_mem hmem
    rw [mentions_lookup_none F hm] at ho
    cases ho

theorem call_args_inst {s : HStmt} {g : String} {as : List Operand} (h : s.inst = .base (.call g as)) :
    s.inst.args = as := by
  rw [h]; rfl

/-- The output calls a planned callee with the input's kept arguments: the input evaluates all of them, and the callee's `pre`
    holds. -/
theorem call_pre_planned (F : Facts P f) {bid : Nat} {blk : HBlock} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true) {k : Nat} {s : HStmt} (hsk : blk.body[k]? = some s) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p)
    {e' e : HEnv} {st : H.State} {vs' : List H.Val} (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e)
    (hα : AP f (fsub P f) bid k e) (hpi : PointInv f c.structs bid k e)
    (ha : (selP p.params (as.map (resolve (sigma P f)))).mapM (H.evalOp e') = some vs') :
    ∃ vs, as.mapM (H.evalOp e) = some vs ∧ (K P c I g).pre () ⟨vs', st, vs, st⟩ ∧
      ∀ (i : Nat) (a : Operand), as[i]? = some a → ∃ v, H.evalOp e a = some v ∧ vs[i]? = some v := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  have hsm : s ∈ blk.body := List.mem_of_getElem? hsk
  have hinst := callOf_inst hcall
  have hok := stmt_uses F.hP hbf hr hsk hpi
  rw [call_args_inst hinst] at hok
  obtain ⟨vs, hvs⟩ := mapM_some_of_forall (f := H.evalOp e)
    (fun o ho => by obtain ⟨v, hv, -⟩ := hok o ho; exact ⟨v, hv⟩)
  have hops : s.inst.ops = as := by rw [hinst]; rfl
  have hSs : ∀ o ∈ as, ∀ x, o = .var x → ∀ o', (sigma P f).lookup x = some o' → e[x]? = H.evalOp e o' := by
    intro o ho
    exact hS_stmt F hbf hr hsk hV hα o (hops ▸ ho)
  have hag : ∀ o ∈ selP p.params as, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
    intro o ho
    refine agree hE (hSs o (mem_selW ho)) (fun k hk => ?_)
    refine mentions_stmt hbm hsm (o := resolve (sigma P f) o) ?_ hk
    rw [xstmt_planned hcall hp]
    show _ ∈ selP p.params (as.map (resolve (sigma P f)))
    rw [selP_map]
    exact List.mem_map_of_mem ho
  rw [selP_map] at ha
  rw [mapM_agree (H.evalOp e') (H.evalOp e) _ _ hag] at ha
  have hvs' : vs' = selP p.params vs := Option.some.inj (ha.symm.trans (mapM_selP p.params hvs))
  refine ⟨vs, hvs, ?_, fun i a hi => ?_⟩
  · have hargs := (calls_stmt F hbm hsm hcall hp).1
    have hpre := argsOk_of_check (structs := c.structs) hSs hargs hok hvs
    simp only [K, hp, convOf, planConv]
    exact ⟨hpre, hvs', by simp⟩
  · obtain ⟨w, hw, hev⟩ := mapM_getElem? (H.evalOp e) hvs hi
    exact ⟨w, hev, hw⟩

/-- The callee returned: the input binds its results, the output's reads see the same. -/
theorem call_bind_planned (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) {e' e : HEnv}
    {rs rs' : List H.Val} {e₁' : HEnv} (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e)
    (hrets : RetsOk c.structs rs p.lanes p.retTys) (hrs : rs' = selL p.lanes rs)
    (hbv : H.bindVals c.structs e' (selL p.lanes s.dsts) rs' = some e₁') :
    ∃ e₁, H.bindVals c.structs e s.dsts rs = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (constSub P f) e₁ := by
  have hchk := (calls_stmt F hb hs hcall hp).2
  have hlen : s.dsts.length = p.lanes.length := dstsCheck_length hchk
  have hvl : s.dsts.length = rs.length := hlen.trans (retsOk_length hrets).symm
  subst hrs
  obtain ⟨e₁, hb₁, hER⟩ := bind_sel PLane.kept c.structs p.lanes s.dsts rs hlen hvl
    (fun z hz hk => fit_of_checks hchk hrets z hz hk) (dropped_dst F hb hs hcall hp) hE hbv
  exact ⟨e₁, hb₁, hER, pv_bind hV hb₁ (fun d hd => F.lookup_dst (mem_dstIds hb hs hd))⟩

theorem agree_stmt (F : Facts P f) {bid : Nat} {blk : HBlock} {k : Nat} {s : HStmt} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true) (hsk : blk.body[k]? = some s)
    (hx : xstmt P (sigma P f) s = s.mapOps (resolve (sigma P f))) {e' e : HEnv} (hE : ER (xform P f) e' e)
    (hV : PV (constSub P f) e) (hα : AP f (fsub P f) bid k e) :
    ∀ o ∈ s.inst.ops, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  have hsm : s ∈ blk.body := List.mem_of_getElem? hsk
  intro o ho
  refine agree hE (hS_stmt F hbf hr hsk hV hα o ho) (fun k hk => ?_)
  refine mentions_stmt hbm hsm (o := resolve (sigma P f) o) ?_ hk
  rw [hx]
  show _ ∈ (s.inst.mapOps (resolve (sigma P f))).ops
  rw [HInst.ops_mapOps]
  exact List.mem_map_of_mem ho

/-- The input binds what the output binds, a statement that is the same on both sides. -/
theorem bind_env (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {e' e e₁' : HEnv}
    {vs : List H.Val} (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e)
    (hbv : H.bindVals c.structs e' s.dsts vs = some e₁') :
    ∃ e₁, H.bindVals c.structs e s.dsts vs = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (constSub P f) e₁ := by
  obtain ⟨e₁, hb₁, hER⟩ := bind_same c.structs s.dsts vs hE hbv
  exact ⟨e₁, hb₁, hER, pv_bind hV hb₁ (fun d hd => F.lookup_dst (mem_dstIds hb hs hd))⟩

theorem forall₂_eq_eq {α : Type} : ∀ {a b : List α}, List.Forall₂ Eq a b → a = b
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, forall₂_eq_eq hs]

theorem forall₂_eq_refl {α : Type} : ∀ l : List α, List.Forall₂ Eq l l
  | [] => .nil
  | _ :: l => .cons rfl (forall₂_eq_refl l)

/-- How the runs of a block's statements are related: equal states and halts, related environments. -/
def BodyRel (f' : HFunc) (σ : List (Nat × Operand)) : BOut H.Val H.State H.Outcome → BOut H.Val H.State H.Outcome → Prop
  | .cont e₂' st₂', .cont e₂ st₂ => ER f' e₂' e₂ ∧ PV σ e₂ ∧ st₂' = st₂
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- The input halts in an excuse, or the runs are related. -/
def BodyRef (f' : HFunc) (σ : List (Nat × Operand)) (o' o : BOut H.Val H.State H.Outcome) : Prop :=
  (∃ x, o = .halt x ∧ (x = .ub ∨ x = .exhausted)) ∨ BodyRel f' σ o' o

/-- The statements of a block, with the plans' signatures at the calls, run in the output as in the input. -/
theorem body_sim {C' C : CallRel (HLang c I)} (F : Facts P f) (hC : CallLeConv (K P c I) C' C) {bid : Nat}
    {blk : HBlock} (hbf : f.block? bid = some blk) (hr : (f.dom.reach.find? bid).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e' e : HEnv} {st : H.State}
      {o' : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → ER (xform P f) e' e → PV (constSub P f) e → AP f (fsub P f) bid k e →
      PointInv f c.structs bid k e → ExecBodyO (HLang c I) C' e' (l.map (xstmt P (sigma P f))) st o' →
      ∃ o, ExecBodyO (HLang c I) C e l st o ∧ BodyRef (xform P f) (constSub P f) o' o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → AP f (fsub P f) bid (k + l.length) e₂ := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  intro l
  induction l with
  | nil =>
    intro k post e' e st o' hd hE hV hα hpi h
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.cont e st, .nil, .inr ⟨hE, hV, rfl⟩, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using hα⟩
  | cons s rest ih =>
    intro k post e' e st o' hd hE hV hα hpi h
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hsm : s ∈ blk.body := List.mem_of_getElem? hsk
    have finish : ∀ {e₁' e₁ : HEnv} {st₁ : H.State} {vs : List H.Val},
        H.bindVals c.structs e s.dsts vs = some e₁ → ER (xform P f) e₁' e₁ → PV (constSub P f) e₁ →
        AP f (fsub P f) bid (k + 1) e₁ →
        (∀ o₂, ExecBodyO (HLang c I) C e₁ rest st₁ o₂ → ExecBodyO (HLang c I) C e (s :: rest) st o₂) →
        ExecBodyO (HLang c I) C' e₁' (rest.map (xstmt P (sigma P f))) st₁ o' →
        ∃ o, ExecBodyO (HLang c I) C e (s :: rest) st o ∧ BodyRef (xform P f) (constSub P f) o' o ∧
          ∀ e₂ st₂, o = .cont e₂ st₂ → AP f (fsub P f) bid (k + (s :: rest).length) e₂ := by
      intro e₁' e₁ st₁ vs hbv hE₁ hV₁ hα₁ mk hrest
      obtain ⟨o, ho, hrel, hend⟩ := ih hd' hE₁ hV₁ hα₁ (point_succ F.hP hbf hsk hpi hbv) hrest
      refine ⟨o, mk o ho, hrel, fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    have hdstsIn : ∀ x, x ∈ s.dsts.map (·.1) → x ∈ dstIds f := fun x hx => by
      obtain ⟨d, hd'', rfl⟩ := List.mem_map.mp hx
      exact mem_dstIds hbm hsm hd''
    rcases hcall : callOf s with _ | ⟨g, as⟩
    · -- not a call
      have hx := xstmt_plain (P := P) (σ := sigma P f) hcall
      rw [hx] at h
      have hag := agree_stmt F hbf hr hsk hx hE hV hα
      have hnew : ∀ (vs : List H.Val) x o, (fsub P f).lookup x = some o → ∀ (j : Nat) (d : Nat × Ty),
          s.dsts[j]? = some d → d.1 = x → ∃ v, H.evalOp e o = some v ∧ vs[j]? = some v := by
        intro vs x o hl j d hdj hdx
        obtain ⟨g', as', p', -, -, -, -, hc', -⟩ := fentry_here F hbf hsk hl
          (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
        rw [hcall] at hc'
        cases hc'
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
          ⟨g', as', vs, rs, st₁, e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs, x, hi, ha, hc, rfl⟩
      · have hs0 := hstep_mapOps hag hs'
        obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := bind_env F hbm hsm hE hV hbv'
        exact finish hb₁ hE₁ hV₁ (ap_succ F hbf hr hsk hα hb₁ (hnew vs)) (fun o₂ ho => .step hs0 hb₁ ho) hrr
      · exact ⟨_, .halt (hstep_mapOps hag hs'), .inr rfl, fun _ _ h' => by cases h'⟩
      · obtain ⟨as₀, hsi, -⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
        simp [callOf, hsi] at hcall
      · obtain ⟨as₀, hsi, -⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
        simp [callOf, hsi] at hcall
    · have hinst := callOf_inst hcall
      rcases hp : P.lookup g with _ | p
      · -- a call of a function with no plan
        have hx := xstmt_unplanned (σ := sigma P f) hcall hp
        rw [hx] at h
        have hag := agree_stmt F hbf hr hsk hx hE hV hα
        have hmi : (s.mapOps (resolve (sigma P f))).inst =
            .base (.call g (as.map (resolve (sigma P f)))) := by
          simp [HStmt.mapOps, hinst, HInst.mapOps, Inst.mapOps]
        have hnew : ∀ (vs : List H.Val) x o, (fsub P f).lookup x = some o → ∀ (j : Nat) (d : Nat × Ty),
            s.dsts[j]? = some d → d.1 = x → ∃ v, H.evalOp e o = some v ∧ vs[j]? = some v := by
          intro vs x o hl j d hdj hdx
          obtain ⟨g', as', p', -, -, -, -, hc', hp', -⟩ := fentry_here F hbf hsk hl
            (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
          rw [hcall] at hc'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
          rw [hp] at hp'
          cases hp'
        rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
            ⟨g', as', vs, rs, st₁, e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs, x, hi, ha, hc, rfl⟩
        · exact absurd hmi (hstep_not_call hs')
        · exact absurd hmi (hstep_not_call hs')
        · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
          rw [hinst] at hsi
          simp only [HInst.base.injEq, Inst.call.injEq] at hsi
          obtain ⟨rfl, rfl⟩ := hsi
          have ha' : as.mapM (H.evalOp e) = some vs := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp e) (resolve (sigma P f)) as
              (fun o ho => hag o (by simp [hinst, HInst.ops, Inst.args, ho]))]
            exact ha
          have hpre' : (K P c I g).pre () ⟨vs, st, vs, st⟩ := by
            simp only [K, hp, convOf, Conv.id]
            exact ⟨forall₂_eq_refl vs, rfl⟩
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs, st, vs, st⟩ (.ret rs st₁) hpre' hc
          simp only [K, hp, convOf] at hrf
          replace hrf := (Conv.id_ref (Rel2.eqH c c I) () _ _ _).mp hrf
          rcases hrf with ⟨x, rfl, hx⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inl ⟨x, rfl, hx⟩, fun _ _ h' => by cases h'⟩
          · cases o with
            | halt x => simp [Rel2.fres] at hrf
            | ret rs₂ st₂ =>
              obtain ⟨ρ', hle', hv, hs⟩ := hrf
              obtain rfl := forall₂_eq_eq hv
              obtain rfl : st₁ = st₂ := hs
              obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := bind_env F hbm hsm hE hV hbv'
              exact finish hb₁ hE₁ hV₁ (ap_succ F hbf hr hsk hα hb₁ (hnew rs))
                (fun o₂ ho => .call (hSyn_call.mpr hinst) ha' hco hb₁ ho) hrr
        · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
          rw [hinst] at hsi
          simp only [HInst.base.injEq, Inst.call.injEq] at hsi
          obtain ⟨rfl, rfl⟩ := hsi
          have ha' : as.mapM (H.evalOp e) = some vs := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp e) (resolve (sigma P f)) as
              (fun o ho => hag o (by simp [hinst, HInst.ops, Inst.args, ho]))]
            exact ha
          have hpre' : (K P c I g).pre () ⟨vs, st, vs, st⟩ := by
            simp only [K, hp, convOf, Conv.id]
            exact ⟨forall₂_eq_refl vs, rfl⟩
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs, st, vs, st⟩ (.halt x) hpre' hc
          simp only [K, hp, convOf] at hrf
          replace hrf := (Conv.id_ref (Rel2.eqH c c I) () _ _ _).mp hrf
          rcases hrf with ⟨y, rfl, hy⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inl ⟨y, rfl, hy⟩, fun _ _ h' => by cases h'⟩
          · cases o with
            | ret rs st₂ => simp [Rel2.fres] at hrf
            | halt y => exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inr hrf, fun _ _ h' => by cases h'⟩
      · -- a call of a function with plan `p`
        have hx := xstmt_planned (σ := sigma P f) hcall hp
        rw [hx] at h
        rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
            ⟨g', as', vs', rs', st₁', e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs', x, hi, ha, hc, rfl⟩
        · exact absurd rfl (hstep_not_call hs')
        · exact absurd rfl (hstep_not_call hs')
        · simp only [HInst.base.injEq, Inst.call.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨vs, hvs, hpre, hvsi⟩ := call_pre_planned F hbf hr hsk hcall hp hE hV hα hpi ha
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs', st, vs, st⟩ (.ret rs' st₁') hpre hc
          simp only [K, hp, convOf, Conv.ref] at hrf
          rcases hrf with ⟨x, rfl, hx⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inl ⟨x, rfl, hx⟩, fun _ _ h' => by cases h'⟩
          · cases o with
            | halt x => simp [Conv.post] at hrf
            | ret rs st₂ =>
              obtain ⟨ρ₁, hle₁, hs, hrv⟩ := hrf
              obtain ⟨hrets, hrs, -, hfwd⟩ := hrv
              obtain rfl : st₁' = st₂ := hs
              obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := call_bind_planned F hbm hsm hcall hp hE hV hrets hrs hbv'
              have hnew : ∀ x o, (fsub P f).lookup x = some o → ∀ (j : Nat) (d : Nat × Ty),
                  s.dsts[j]? = some d → d.1 = x → ∃ v, H.evalOp e o = some v ∧ rs[j]? = some v := by
                intro x o hl j d hdj hdx
                obtain ⟨g', as', p', j', i, a, d', hc', hp', hdj', hdx', hlane', hai', hoa'⟩ :=
                  fentry_here F hbf hsk hl (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
                rw [hcall] at hc'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
                rw [hp] at hp'
                obtain rfl := Option.some.inj hp'
                obtain rfl := nodup_idx (stmt_dsts_nodup F.hP hbf hsk) hdj hdj' (hdx.trans hdx'.symm)
                obtain ⟨v, hev, hvj⟩ := hvsi i a hai'
                refine ⟨v, ?_, ?_⟩
                · rw [hoa', resolveC_eval F hV]; exact hev
                · rw [hfwd _ i hlane']; exact hvj
              exact finish hb₁ hE₁ hV₁ (ap_succ F hbf hr hsk hα hb₁ hnew)
                (fun o₂ ho => .call (hSyn_call.mpr hinst) hvs hco hb₁ ho) hrr
        · simp only [HInst.base.injEq, Inst.call.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨vs, hvs, hpre, -⟩ := call_pre_planned F hbf hr hsk hcall hp hE hV hα hpi ha
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs', st, vs, st⟩ (.halt x) hpre hc
          simp only [K, hp, convOf, Conv.ref] at hrf
          rcases hrf with ⟨y, rfl, hy⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inl ⟨y, rfl, hy⟩, fun _ _ h' => by cases h'⟩
          · cases o with
            | ret rs st₂ => simp [Conv.post] at hrf
            | halt y => exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inr hrf, fun _ _ h' => by cases h'⟩

/-! ## Blocks -/

/-- Entering a block: the output's phis take the input's values. -/
theorem enter_sim (F : Facts P f) {bid : Nat} {b : HBlock} (hbf : f.block? bid = some b) {prev : Option Nat}
    {e' e e₁' : HEnv} (hinv : BlockInv f c.structs e prev bid) (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e)
    (hA : APB f (fsub P f) e prev)
    (h : H.enter c.structs e' prev (xblock P (sigma P f) (P.lookup f.name) b) = some e₁') :
    ∃ e₁, H.enter c.structs e prev b = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (constSub P f) e₁ ∧
      AP f (fsub P f) bid 0 e₁ := by
  have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hbf
  rw [enter_phiVals] at h
  have hagree : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp e' (resolve (sigma P f) q.1) = H.evalOp e q.1 := by
    intro φ hφ q hq hp
    cases prev with
    | none => cases hp
    | some p =>
      exact agree hE (fun x hx o' hl => hS_phi F hbf hinv hV hA φ hφ q hq hp x hx o' hl)
        (fun k hk => mentions_phi hbm hφ hq hk)
  have hph : (xblock P (sigma P f) (P.lookup f.name) b).phis = b.phis.map (mapPhi (resolve (sigma P f))) := rfl
  rw [hph, MemLeg.phiVals_mapOps' prev b.phis hagree] at h
  rcases hv : phiVals e prev b.phis with _ | vs
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  have hds : (b.phis.map (mapPhi (resolve (sigma P f)))).map (fun phi => (phi.dst, phi.ty)) =
      b.phis.map fun phi => (phi.dst, phi.ty) := by
    simp [List.map_map, Function.comp_def, mapPhi]
  rw [hds] at h
  obtain ⟨e₁, hb₁, hE₁⟩ := bind_same c.structs _ vs hE h
  have hen : H.enter c.structs e prev b = some e₁ := by
    rw [enter_phiVals, hv]
    simp only [Option.bind_some]
    exact hb₁
  refine ⟨e₁, hen, hE₁, pv_bind hV hb₁ (fun d hd => ?_), ap_zero F hbf hinv hA hen⟩
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
  exact F.lookup_dst (mem_dstIds_phi hbm hφ)

theorem agree_term (F : Facts P f) {bid : Nat} {blk : HBlock} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true)
    (hx : xterm (sigma P f) (P.lookup f.name) blk.term = blk.term.mapOps (resolve (sigma P f))) {e' e : HEnv}
    (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e) (hα : AP f (fsub P f) bid blk.body.length e) :
    ∀ o ∈ blk.term.ops, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  intro o ho
  refine agree hE (hS_term F hbf hr hV hα o ho) (fun k hk => ?_)
  refine mentions_term hbm (o := resolve (sigma P f) o) ?_ hk
  rw [hx, HTerm.ops_mapOps]
  exact List.mem_map_of_mem ho

theorem stepTerm_ret_inv {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : H.HTerm} {vals : List H.Val}
    (h : H.stepTerm I env st t = .ret vals) : ∃ os, t = .base (.ret os) := by
  cases t with
  | returnCode o l =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertWord s w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | returnWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertBareWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | base t =>
    cases t with
    | ret os => exact ⟨os, rfl⟩
    | _ =>
      all_goals simp only [H.stepTerm] at h
      all_goals (repeat' split at h)
      all_goals (try cases h)

theorem hTRes_ret {st : H.State} {x : H.TRes} {vs : List H.Val} {st' : H.State}
    (h : hTRes st x = some (.ret vs st')) : x = .ret vs ∧ st' = st := by
  cases x <;> simp_all [hTRes]

theorem HTerm.mapOps_eq_ret {g : Operand → Operand} {t : HTerm} {os' : List Operand}
    (h : t.mapOps g = .base (.ret os')) : ∃ os, t = .base (.ret os) := by
  cases t with
  | base t => cases t <;> first | exact ⟨_, rfl⟩ | simp [HTerm.mapOps, Term.mapOps] at h
  | _ => simp [HTerm.mapOps] at h

/-- How the results of the terminators are related: equal, or a `ret` of the plan's selection. -/
def TermRel (structs : List (String × List Ty)) (args : List H.Val) (own : Option Plan)
    (r' r : TRes H.Val H.State H.Outcome) : Prop :=
  (r' = r ∧ (own = none ∨ ∀ vs st, r' ≠ .ret vs st)) ∨ ∃ p vs' st' vs st, own = some p ∧ r' = .ret vs' st' ∧ r = .ret vs st ∧
    RetsOk structs vs p.lanes p.retTys ∧ vs' = selL p.lanes vs ∧ st' = st ∧
    ∀ (j i : Nat), p.lanes[j]? = some (.fwd i) → vs[j]? = args[i]?

/-- The terminator of the output's block is the input's, up to the dropped lanes of a `ret`. -/
theorem term_sim (F : Facts P f) {bid : Nat} {blk : HBlock} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true) {args : List H.Val} {e' e : HEnv} {st : H.State}
    {r' : TRes H.Val H.State H.Outcome} (hE : ER (xform P f) e' e) (hV : PV (constSub P f) e)
    (hα : AP f (fsub P f) bid blk.body.length e) (hPA : PA f args e) (hpi : PointInv f c.structs bid blk.body.length e)
    (h : hTRes st (H.stepTerm I e' st (xterm (sigma P f) (P.lookup f.name) blk.term)) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st blk.term) = some r ∧ TermRel c.structs args (P.lookup f.name) r' r := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  by_cases hret : ∃ os, blk.term = .base (.ret os)
  · obtain ⟨os, hos⟩ := hret
    cases hown : P.lookup f.name with
    | none =>
      have hx : xterm (sigma P f) (P.lookup f.name) blk.term = blk.term.mapOps (resolve (sigma P f)) := by
        rw [hown]; exact xterm_none _
      rw [hx, stepTerm_mapOps I st (resolve (sigma P f)) blk.term (agree_term F hbf hr hx hE hV hα)] at h
      exact ⟨r', h, .inl ⟨rfl, .inl rfl⟩⟩
    | some p =>
      have hok := term_uses F.hP hbf hr hpi
      have hargs : blk.term.args = os := by rw [hos]; rfl
      rw [hargs] at hok
      obtain ⟨vs, hvs⟩ := mapM_some_of_forall (f := H.evalOp e)
        (fun o ho => by obtain ⟨v, hv, -⟩ := hok o ho; exact ⟨v, hv⟩)
      have hxt : xterm (sigma P f) (P.lookup f.name) blk.term =
          .base (.ret (selL p.lanes (os.map (resolve (sigma P f))))) := by
        rw [hos, hown]; rfl
      rw [hxt] at h
      have hSt := hS_term F hbf hr hV hα
      have hops : blk.term.ops = os := by rw [hos]; rfl
      have hag : ∀ o ∈ selL p.lanes os, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
        intro o ho
        refine agree hE (hSt o (hops ▸ mem_selW ho)) (fun k hk => ?_)
        refine mentions_term hbm (o := resolve (sigma P f) o) ?_ hk
        rw [hxt]
        show _ ∈ selL p.lanes (os.map (resolve (sigma P f)))
        rw [selL_map]
        exact List.mem_map_of_mem ho
      simp only [H.stepTerm, hTRes] at h
      rw [selL_map] at h
      rw [mapM_agree (H.evalOp e') (H.evalOp e) _ _ hag] at h
      rcases hm : (selL p.lanes os).mapM (H.evalOp e) with _ | vs'
      · rw [hm] at h; simp at h
      rw [hm] at h
      simp only [Option.some.injEq] at h
      subst h
      have hvs' : vs' = selL p.lanes vs := Option.some.inj (hm.symm.trans (mapM_selL p.lanes hvs))
      have hck : retCheck f os p.lanes p.retTys = true := by
        have hown' := F.own
        simp only [ownOk, hown, retCheckM_eq, Bool.and_eq_true] at hown'
        have := List.all_eq_true.mp hown'.2 blk hbm
        rwa [hos] at this
      have hfwd : ∀ (j i : Nat), p.lanes[j]? = some (.fwd i) → vs[j]? = args[i]? := by
        intro j i hlane
        obtain ⟨o, q, hoj, hq, hoq⟩ := retCheck_fwd hck j i hlane
        obtain ⟨w, hw, hev⟩ := mapM_getElem? (H.evalOp e) hvs hoj
        rw [hoq] at hev
        simp only [H.evalOp] at hev
        rw [hw, ← hev]
        exact hPA i q hq
      refine ⟨.ret vs st, ?_, .inr ⟨p, vs', st, vs, st, rfl, rfl, rfl, ?_, hvs', rfl, hfwd⟩⟩
      · rw [hos]; simp [H.stepTerm, hTRes, hvs]
      · exact retsOk_of_check hck hok hvs
  · have hnr : ∀ os, blk.term ≠ .base (.ret os) := fun os h => hret ⟨os, h⟩
    have hx : xterm (sigma P f) (P.lookup f.name) blk.term = blk.term.mapOps (resolve (sigma P f)) :=
      xterm_not_ret hnr
    rw [hx, stepTerm_mapOps I st (resolve (sigma P f)) blk.term (agree_term F hbf hr hx hE hV hα)] at h
    refine ⟨r', h, .inl ⟨rfl, .inr fun vs st' hr => ?_⟩⟩
    subst hr
    exact hret (stepTerm_ret_inv (hTRes_ret h).1)

/-- The block states of the output and of the input: the same block from the same predecessor, equal states, related environments,
    the replaced values as the input's run has them, and the parameters as the call bound them. -/
def Q (P : Plans) (f : HFunc) (c : H.Ctx) (I : ExecutionEnv) (args : List H.Val) (s' s : (HLang c I).BState) : Prop :=
  s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ s'.2.2.2 = s.2.2.2 ∧ ER (xform P f) s'.1 s.1 ∧ PV (constSub P f) s.1 ∧
    BlockInv f c.structs s.1 s.2.1 s.2.2.1 ∧ APB f (fsub P f) s.1 s.2.1 ∧ PA f args s.1

theorem post_ret {own : Option Plan} {cl : Call (HLang c I) (HLang c I)} {vs' vs : List H.Val} {st' st : H.State}
    (h : TermRel c.structs cl.args own (.ret vs' st') (.ret vs st)) :
    (convOf c I own).post () cl (.ret vs' st') (.ret vs st) := by
  rcases h with ⟨heq, hown⟩ | ⟨p, vs₁, st₁, vs₂, st₂, hown, hr', hr, hrets, hvs, hst, hfwd⟩
  · obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj heq
    rcases hown with rfl | hne
    · exact ⟨(), trivial, rfl, forall₂_eq_refl _⟩
    · exact absurd rfl (hne _ _)
  · obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj hr'
    obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj hr
    subst hown
    exact ⟨(), trivial, hst, hrets, hvs, hst, hfwd⟩

/-- A block of the output is simulated by the block of the input. -/
theorem block_sim {C' C : CallRel (HLang c I)} (F : Facts P f) (hC : CallLeConv (K P c I) C' C)
    (cl : Call (HLang c I) (HLang c I)) :
    Sim2 (HLang c I) (HLang c I) C' C (xform P f) f (Q P f c I cl.args)
      (fun o' o => (K P c I f.name).post () cl o' o) := by
  rintro ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ n' ⟨hp, hb, hst, hE, hV, hinv, hAPB, hPA⟩ h₁
  simp only at hp hb hst hE hV hinv hAPB hPA
  obtain rfl := hp
  obtain rfl := hb
  obtain rfl := hst
  obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
  obtain ⟨b₀, hb₀, rfl⟩ := xform_block hob
  have hb₀f : f.block? b' = some b₀ := hb₀
  have hbm : b₀ ∈ f.blocks := List.mem_of_find?_eq_some hb₀f
  have he₁'' : H.enter c.structs e' p' (xblock P (sigma P f) (P.lookup f.name) b₀) = some e₁' :=
    (enter_eq c I e' p' _).trans he₁'
  obtain ⟨e₁, hen, hE₁, hV₁, hα₀⟩ := enter_sim F hb₀f hinv hE hV hAPB he₁''
  have he₁ : (HLang c I).enter e p' b₀ = some e₁ := (enter_eq c I e p' b₀).symm.trans hen
  have hpi₀ := point_zero F.hP hinv hb₀f he₁
  have hPA₁ : PA f cl.args e₁ := pa_enter F hbm hPA hen
  rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
  · obtain ⟨o, hbo, hrel, -⟩ := body_sim F hC hb₀f hinv.reach b₀.body (k := 0) (post := []) (by simp) hE₁ hV₁ hα₀ hpi₀ hb'
    rcases hrel with ⟨x, rfl, hx⟩ | hrel
    · exact .inl ⟨x, hx, .done (.bodyHalt hb₀f he₁ hbo)⟩
    · cases o with
      | cont _ _ => exact hrel.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hb₀f he₁ hbo), hrel⟩
  · obtain ⟨o, hbo, hrel, hend⟩ := body_sim F hC hb₀f hinv.reach b₀.body (k := 0) (post := []) (by simp) hE₁ hV₁ hα₀ hpi₀ hb'
    rcases hrel with ⟨x, rfl, hx⟩ | hrel
    · exact .inl ⟨x, hx, .done (.bodyHalt hb₀f he₁ hbo)⟩
    · cases o with
      | halt _ => exact hrel.elim
      | cont e₂ st₂ =>
        obtain ⟨hE₂, hV₂, hst₂⟩ := hrel
        subst hst₂
        have hpi₂ := body_inv F.hP hb₀f hbo hpi₀
        have hα₂ : AP f (fsub P f) b' b₀.body.length e₂ := by simpa using hend e₂ _ rfl
        have hPA₂ : PA f cl.args e₂ := by
          intro i q hq
          rw [execBody_frame hbo rfl q.1 (fun s' hs' hmem => F.parFresh q (List.mem_of_getElem? hq) (by
            obtain ⟨d, hd, hdq⟩ := List.mem_map.mp hmem
            exact hdq ▸ mem_dstIds hbm hs' hd))]
          exact hPA₁ i q hq
        obtain ⟨r, hr, hrr⟩ := term_sim F hb₀f hinv.reach hE₂ hV₂ hα₂ hPA₂ hpi₂ ht'
        refine .inr ?_
        cases r' with
        | goto d st₃' =>
          obtain ⟨heq, -⟩ | ⟨p₂, vs', st₂', vs, st₂, -, hr', -⟩ := hrr
          · subst heq
            have hOne : OneBlock (HLang c I) C f (e, p', b', st') (.next (e₂, some b', d, st₃')) :=
              .goto hb₀f he₁ hbo hr
            exact ⟨(e₂, some b', d, st₃'), ⟨rfl, rfl, rfl, hE₂, hV₂, oneBlock_inv F.hP hinv hOne,
              ap_edge hb₀f hα₂, hPA₂⟩, fun o ho => .next hOne ho⟩
          · cases hr'
        | ret vs' st₃' =>
          have hpost : ∀ vs st₃, r = .ret vs st₃ → TermRel c.structs cl.args (P.lookup f.name) (.ret vs' st₃') r →
              (K P c I f.name).post () cl (.ret vs' st₃') (.ret vs st₃) := by
            intro vs st₃ hr₃ hrr₃
            subst hr₃
            exact post_ret hrr₃
          have hrr₀ := hrr
          obtain ⟨heq, -⟩ | ⟨p₂, vs₁, st₁, vs, st₃, -, hr', hr₃, -⟩ := hrr
          · subst heq
            exact ⟨.ret vs' st₃', .done (.ret hb₀f he₁ hbo hr), hpost _ _ rfl hrr₀⟩
          · subst hr₃
            exact ⟨.ret vs st₃, .done (.ret hb₀f he₁ hbo hr), hpost _ _ rfl hrr₀⟩
        | halt x' =>
          obtain ⟨heq, -⟩ | ⟨p₂, vs', st₂', vs, st₂, -, hr', -⟩ := hrr
          · subst heq
            exact ⟨.halt x', .done (.halt hb₀f he₁ hbo hr), rfl⟩
          · cases hr'

/-! ## The entry -/

theorem argsOk_length {structs : List (String × List Ty)} :
    ∀ {as : List H.Val} {pps : List PParam} {ts : List Ty}, ArgsOk structs as pps ts →
      as.length = pps.length ∧ pps.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | [], [], _ :: _, h => by simp [ArgsOk] at h
  | [], _ :: _, _, h => by simp [ArgsOk] at h
  | _ :: _, [], _, h => by simp [ArgsOk] at h
  | _ :: _, _ :: _, [], h => by simp [ArgsOk] at h
  | _ :: as, _ :: pps, _ :: ts, h => by
    have := argsOk_length h.2.2
    simp only [List.length_cons, this.1, this.2, and_self]

theorem paramsCheck_length {f : HFunc} :
    ∀ {qs : List (Nat × Ty)} {pps : List PParam}, paramsCheck f qs pps = true → qs.length = pps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [paramsCheck] at h
  | _ :: _, [], h => by simp [paramsCheck] at h
  | _ :: qs, _ :: pps, h => by
    simp only [paramsCheck, Bool.and_eq_true] at h
    simp only [List.length_cons, paramsCheck_length h.2]

theorem fit_params {structs : List (String × List Ty)} {f : HFunc} :
    ∀ {qs : List (Nat × Ty)} {pps : List PParam} {as : List H.Val},
      ArgsOk structs as pps (qs.map (·.2)) → paramsCheck f qs pps = true →
      ∀ z ∈ pps.zip (qs.zip as), z.1.kept = false → z.2.2.fitsIn structs z.2.1.2 = true := by
  intro qs
  induction qs with
  | nil => intro pps as _ _ z hz; cases pps <;> simp_all
  | cons q qs ih =>
    intro pps as hargs hck z hz hk
    cases pps with
    | nil => simp [paramsCheck] at hck
    | cons pp pps =>
      cases as with
      | nil => simp [ArgsOk] at hargs
      | cons a as =>
        obtain ⟨hd, hrep, hrest⟩ := hargs
        simp only [paramsCheck, Bool.and_eq_true] at hck
        simp only [List.zip_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · cases pp with
          | keep => simp [PParam.kept] at hk
          | fix o => simp [PParam.kept] at hk
          | drop => exact hd rfl
          | const o =>
            have hv := hrep o rfl
            obtain ⟨hio, hof⟩ := Bool.and_eq_true_iff.mp hck.1
            cases o with
            | var x => simp [Operand.isImm] at hio
            | imm b n =>
              simp only [H.evalOp, Option.some.injEq] at hv
              subst hv
              simp only [opFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hof
              obtain ⟨hq, hn⟩ := hof
              show (H.Val.int b n).fitsIn structs q.2 = true
              rw [hq]
              simp [H.Val.fitsIn, hn]
        · exact ih hrest hck.2 z hz hk

/-- The parameters of `f`, bound by the call, have the immediates' values the plan replaces them by. -/
theorem entry_pv {structs : List (String × List Ty)} :
    ∀ (qs : List (Nat × Ty)) (pps : List PParam) (as : List H.Val) (ts : List Ty) (e : HEnv),
      (qs.map (·.1)).Nodup → ArgsOk structs as pps ts → qs.length = pps.length →
      ∀ x o, ((qs.zip pps).filterMap fun z => z.2.rep.map (z.1.1, ·)).lookup x = some o →
        ((qs.zip as).foldl ins e)[x]? = H.evalOp {} o := by
  intro qs
  induction qs with
  | nil => intro pps as ts e _ _ _ x o h; simp at h
  | cons q qs ih =>
    intro pps as ts e hnd hargs hl x o hlk
    cases pps with
    | nil => simp at hl
    | cons pp pps =>
      cases as with
      | nil => simp [ArgsOk] at hargs
      | cons a as =>
        cases ts with
        | nil => simp [ArgsOk] at hargs
        | cons t ts =>
          obtain ⟨-, hrep, hrest⟩ := hargs
          have hl' : qs.length = pps.length := by simpa using hl
          have hnd' : (qs.map (·.1)).Nodup := (List.nodup_cons.mp hnd).2
          simp only [List.zip_cons_cons, List.filterMap_cons, List.foldl_cons] at hlk ⊢
          cases hr : pp.rep with
          | none =>
            simp only [hr, Option.map_none] at hlk
            exact ih pps as ts _ hnd' hrest hl' x o hlk
          | some o' =>
            simp only [hr, Option.map_some] at hlk
            by_cases hx : q.1 = x
            · subst hx
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
              subst hlk
              rw [foldl_ins_other _ _ (fun z hz hzk => (List.nodup_cons.mp hnd).1
                (List.mem_map.mpr ⟨z.1, (List.of_mem_zip hz).1, hzk⟩))]
              simp only [ins, insert_get, ↓reduceIte]
              rw [hrep o' hr]
            · have hb : (x == q.1) = false := by
                cases hh : (x == q.1)
                · rfl
                · exact absurd (eq_of_beq hh).symm hx
              unfold List.lookup at hlk
              rw [hb] at hlk
              exact ih pps as ts _ hnd' hrest hl' x o hlk

/-- The parameters of `f`, bound by a call, are the call's arguments. -/
theorem pa_of_bind {structs : List (String × List Ty)} {f : HFunc} {args : List H.Val} {env : HEnv}
    (hnd : (f.params.map (·.1)).Nodup) (hb : H.bindVals structs {} f.params args = some env) : PA f args env := by
  intro i q hq
  obtain ⟨hl, -, -⟩ := AdceH.bindVals_iff.mp hb
  have hi : i < args.length := by
    have := (List.getElem?_eq_some_iff.mp hq).1
    omega
  obtain ⟨v, hv⟩ : ∃ v, args[i]? = some v := ⟨args[i], List.getElem?_eq_getElem hi⟩
  rw [hv]
  exact bind_nth hb hnd hq hv

/-- The parameters of the output are the input's, selected and bound as the call gives them. -/
theorem entry_sim (F : Facts P f) {cl : Call (HLang c I) (HLang c I)} {env' : HEnv}
    (hpre : (K P c I f.name).pre () cl)
    (hpar : H.bindVals c.structs {} (xform P f).params cl.args' = some env') :
    ∃ env, H.bindVals c.structs {} f.params cl.args = some env ∧ ER (xform P f) env' env ∧
      PV (constSub P f) env ∧ PA f cl.args env ∧ cl.st' = cl.st := by
  cases hown : P.lookup f.name with
  | none =>
    have hpre' : (Conv.id (Rel2.eqH c c I)).pre () cl := by simpa [K, hown, convOf] using hpre
    obtain ⟨hargs, hst⟩ := hpre'
    have hparams : (xform P f).params = f.params := by simp [xform, hown]
    rw [hparams, forall₂_eq_eq hargs] at hpar
    refine ⟨env', hpar, fun k _ => rfl, fun x o hlk => ?_, pa_of_bind F.nodup hpar, hst⟩
    have : constSub P f = [] := by simp [constSub, hown]
    rw [this] at hlk
    simp [List.lookup] at hlk
  | some p =>
    have hpre' : ArgsOk c.structs cl.args p.params p.paramTys ∧ cl.args' = selP p.params cl.args ∧ cl.st' = cl.st := by
      simpa [K, hown, convOf, planConv] using hpre
    obtain ⟨hao, hargs', hst⟩ := hpre'
    have hown' := F.own
    simp only [ownOk, hown, paramsCheckM_eq, Bool.and_eq_true, beq_iff_eq] at hown'
    obtain ⟨⟨⟨⟨hty, -⟩, hck⟩, -⟩, -⟩ := hown'
    rw [hty] at hao
    have hlen : f.params.length = p.params.length := paramsCheck_length hck
    have hvl : f.params.length = cl.args.length := hlen.trans (argsOk_length hao).1.symm
    have hparams : (xform P f).params = selP p.params f.params := by simp [xform, hown]
    rw [hparams, hargs'] at hpar
    have hM : ∀ z ∈ p.params.zip f.params, z.1.kept = false → ¬ Mentions (xform P f) z.2.1 := by
      intro z hz hk hm
      obtain ⟨pp, q⟩ := z
      have hz' : (q, pp) ∈ f.params.zip p.params := by
        have := List.mem_map_of_mem (f := Prod.swap) hz
        rwa [List.zip_swap] at this
      cases pp with
      | keep => simp [PParam.kept] at hk
      | fix o => simp [PParam.kept] at hk
      | drop =>
        have hmem : q.1 ∈ dropIds P f := by
          unfold dropIds
          rw [hown]
          refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(q, PParam.drop), hz', by simp⟩)
        have := F.dead _ hmem
        rw [occurs_of_mentions hm] at this
        cases this
      | const o =>
        have hmem : (q.1, o) ∈ sigma P f := by
          unfold sigma
          refine List.mem_append_left _ ?_
          unfold constSub
          rw [hown]
          exact List.mem_filterMap.mpr ⟨(q, PParam.const o), hz', by simp [PParam.rep]⟩
        obtain ⟨o', ho'⟩ := lookup_isSome_of_mem hmem
        rw [mentions_lookup_none F hm] at ho'
        cases ho'
    obtain ⟨env, hb₁, hER⟩ := bind_sel PParam.kept c.structs (M := Mentions (xform P f)) p.params f.params cl.args hlen hvl
      (fun z hz hk => fit_params hao hck z hz hk) hM (fun k _ => rfl) hpar
    refine ⟨env, hb₁, hER, fun x o hlk => ?_, pa_of_bind F.nodup hb₁, hst⟩
    obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp hb₁
    unfold constSub at hlk
    rw [hown] at hlk
    exact entry_pv f.params p.params cl.args (f.params.map (·.2)) {} F.nodup hao hlen x o hlk

/-- A function with its signature changed as the plans say is a `FuncSimConv` at its own convention. -/
theorem func_sim (F : Facts P f) (C : CallRel (HLang c I)) : FuncSimConv (K P c I) f.name C (xform P f) f := by
  intro C' hC ρ cl o' hpre ⟨e₀', env', he₀', hp', hr'⟩
  obtain ⟨e₀, he₀, rfl⟩ := xform_head he₀'
  obtain ⟨env, hb₁, hER, hPV, hPA, hst⟩ := entry_sim F hpre hp'
  have hinv : BlockInv f c.structs env none e₀.id := entry_inv F.hP he₀ hb₁
  obtain ⟨o, ho, hor⟩ := Sim2.run (block_sim F hC cl) hr' (env, none, e₀.id, cl.st)
    ⟨rfl, rfl, hst, hER, hPV, hinv, (fun p hp => by cases hp), hPA⟩
  exact ⟨o, ⟨e₀, env, he₀, hb₁, ho⟩, hor⟩

end head

end Fe.Sonatina.Stage3.Place.SigOpt
