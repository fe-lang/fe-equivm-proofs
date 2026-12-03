import Fe.Sonatina.Stage3.Steps.EvmLegConv

/-!
# EVM legalization, core tier: calls (`s3/s7a`)

The output's call has the input's arguments widened; the callee's convention (`kConv`) takes them and
gives results the output's `norm` of the input's, which the destinations accept (`compat`).
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem mapM_wide {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) :
    ∀ (as : List Operand), (∀ o ∈ as, valOp D o = true) → ∀ vs',
      (as.map (wop ρ)).mapM (evalOp e') = some vs' →
      ∃ vs, as.mapM (evalOp e) = some vs ∧ vs' = vs.map norm
  | [], _, vs', h => by simp at h; subst h; exact ⟨[], rfl, rfl⟩
  | a :: as, hv, vs', h => by
    simp only [List.map_cons, List.mapM_cons] at h
    rw [evalOp_wide hE (hv a (List.mem_cons_self ..))] at h
    cases hx : evalOp e a with
    | none => simp [hx] at h
    | some v =>
      simp only [hx, Option.map_some, Option.bind_some] at h
      cases hm : (as.map (wop ρ)).mapM (evalOp e') with
      | none => simp [hm] at h
      | some vs₁' =>
        simp only [hm, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        obtain ⟨vs₁, hs₁, rfl⟩ := mapM_wide hE as (fun o ho => hv o (List.mem_cons_of_mem _ ho)) _ hm
        simp at h
        subst h
        exact ⟨v :: vs₁, by simp [List.mapM_cons, hx, hs₁], rfl⟩

theorem compat_value {structs : List (String × List Ty)} {a b : Ty} (hb : Ty.value b = true)
    (h : compat structs a b = true) : Ty.value a = true ∧ a.bits = b.bits := by
  unfold compat at h
  by_cases ha : Ty.value a = true
  · simp only [ha, ite_true, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨ha, h.2⟩
  · simp only [ha, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd hb ha

/-- An operand's value fits the type its operand has. -/
theorem operand_fits {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand} {t : Ty}
    {v : H.Val} (hv : valOp D o = true) (ht : opTy D o = some t) (hx : evalOp e o = some v) :
    v.fitsIn structs t = true := by
  cases o with
  | var x =>
    simp only [opTy] at ht
    obtain ⟨-, h2⟩ := hE x (mem_decls_of_lookup ht)
    obtain ⟨τ, hτ, hf⟩ := h2 v hx
    rw [ht] at hτ
    obtain rfl := Option.some.inj hτ
    exact hf
  | imm n c =>
    simp only [valOp, immOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [opTy, Option.some.injEq] at ht
    subst ht
    simp only [evalOp, Option.some.injEq] at hx
    subst hx
    simp [H.Val.fitsIn, hv.1.2]

theorem opBits_value {D : List (Nat × Ty)} {x : Operand} {k : Nat} (h : opBits D x = some k) :
    ∃ t, opTy D x = some t ∧ Ty.value t = true ∧ t.bits = k ∧ valOp D x = true := by
  unfold opBits at h
  split at h
  · next hv =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨t, ht, ?_, rfl, hv⟩
    have := hv
    simp only [valOp, ht, Bool.and_eq_true, Option.any_eq_true] at this
    obtain ⟨-, t', ht', hv'⟩ := this
    obtain rfl := Option.some.inj ht'
    exact hv'
  · simp at h

/-- A scalar operand of a narrow width has a value of that width. -/
theorem operand_narrow {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {x : Operand}
    {k : Nat} (hk : opBits D x = some k) (hk256 : k < 256) {v : H.Val} (hx : evalOp e x = some v) :
    ∃ y, v = .int k y ∧ y < 2 ^ k := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  have hf := operand_fits hE hvo ht hx
  cases t with
  | int n =>
    simp only [Ty.bits] at hbits
    subst hbits
    cases v <;> simp_all [H.Val.fitsIn, Ty.fieldTys]
  | ptr _ => simp [Ty.bits] at hbits; omega
  | _ => simp [Ty.value] at hval

theorem fits_of_compat {structs : List (String × List Ty)} {v : H.Val} {a b : Ty}
    (hb : Ty.value b = true) (hc : compat structs a b = true) (h : v.fitsIn structs a = true) :
    v.fitsIn structs b = true := by
  obtain ⟨ha, hab⟩ := compat_value hb hc
  exact fitsIn_of_bits ha hb hab h

theorem fits_of_compat' {structs : List (String × List Ty)} {v : H.Val} {a b : Ty}
    (hb : Ty.value b = true) (hc : compat structs a b = true) (h : v.fitsIn structs b = true) :
    v.fitsIn structs a = true := by
  obtain ⟨ha, hab⟩ := compat_value hb hc
  exact fitsIn_of_bits hb ha hab.symm h

theorem callWhy_facts {structs : List (String × List Ty)} {M : HModule} {D : List (Nat × Ty)}
    {s : HStmt} {g : String} {args : List Operand} (h : callWhy structs M D s g args = none) :
    ∃ callee, M.func? g = some callee ∧ (∀ p ∈ callee.params, Ty.value p.2 = true) ∧
      (∀ r ∈ callee.rets, Ty.value r = true) ∧ args.length = callee.params.length ∧
      (∀ o ∈ args, valOp D o = true) ∧
      (∀ a p, (a, p) ∈ args.zip callee.params → ∃ t, opTy D a = some t ∧ compat structs t p.2 = true) ∧
      s.dsts.length = callee.rets.length ∧
      (∀ d r, (d, r) ∈ s.dsts.zip callee.rets → compat structs d.2 r = true) := by
  unfold callWhy at h
  simp only [HModule.funcN_eq] at h
  cases hf : M.func? g with
  | none => simp [hf] at h
  | some callee =>
    simp only [hf] at h
    split at h
    · simp at h
    · next hn =>
      split at h
      · next hc =>
        have hn' : (∀ p ∈ callee.params, Ty.value p.2 = true) ∧ (∀ r ∈ callee.rets, Ty.value r = true) := by
          simpa [Bool.or_eq_true, List.all_eq_true] using hn
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hE⟩, hF⟩ := hc
        refine ⟨callee, rfl, hn'.1, hn'.2, hA, hB, ?_, hE, ?_⟩
        · intro a p hap
          have := hC (a, p) hap
          simpa [Option.any_eq_true] using this
        · intro d r hdr
          exact hF (d, r) hdr
      · simp at h

theorem legalize_eq_call {g' : Operand → Operand} {i : HInst} {f : String} {as' : List Operand}
    (h : i.legalize g' = .base (.call f as')) : ∃ as, i = .base (.call f as) ∧ as' = as.map g' := by
  cases i with
  | base j =>
    cases j with
    | call f₁ as₁ =>
      simp only [HInst.legalize, HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨as₁, rfl, rfl⟩
    | _ => simp [HInst.legalize, HInst.mapOps, Inst.mapOps] at h
  | _ => simp [HInst.legalize, HInst.mapOps] at h

theorem mapM_length_opt {α β : Type} {f : α → Option β} :
    ∀ {as : List α} {vs : List β}, as.mapM f = some vs → vs.length = as.length
  | [], vs, h => by simp at h; subst h; rfl
  | a :: as, vs, h => by
    simp only [List.mapM_cons] at h
    cases hx : f a with
    | none => simp [hx] at h
    | some v =>
      cases hr : as.mapM f with
      | none => simp [hx, hr] at h
      | some vs₁ =>
        simp [hx, hr] at h
        subst h
        simp [mapM_length_opt hr]

theorem foldl_insert_other {k : Nat} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) (e : HEnv), (∀ z ∈ zs, z.1.1 ≠ k) →
      (zs.foldl (fun m z => m.insert z.1.1 z.2) e)[k]? = e[k]?
  | [], _, _ => rfl
  | z :: zs, e, h => by
    rw [List.foldl_cons, foldl_insert_other zs _ (fun z' hz' => h z' (List.mem_cons_of_mem _ hz')),
      Cfg.insert_get, if_neg (h z (List.mem_cons_self ..))]

/-- Binding results leaves the bounds of the other values. -/
theorem BoundsOk.bind {D : List (Nat × Ty)} {bnd : List (Nat × Nat)} {e e₁ : HEnv}
    {structs : List (String × List Ty)} {ds : List (Nat × Ty)} {vs : List H.Val}
    (hB : BoundsOk D e bnd) (hb : H.bindVals structs e ds vs = some e₁) :
    BoundsOk D e₁ (bnd.filter fun p => !(ds.any (·.1 == p.1))) := by
  rw [AdceH.bindVals_iff] at hb
  obtain ⟨-, -, rfl⟩ := hb
  intro p hp
  rw [List.mem_filter] at hp
  obtain ⟨hpb, hpd⟩ := hp
  obtain ⟨h1, w, h2, h3⟩ := hB p hpb
  refine ⟨h1, w, ?_, h3⟩
  rw [foldl_insert_other _ _ (fun z hz heq => ?_)]
  · exact h2
  · have := List.of_mem_zip (show (z.1, z.2) ∈ ds.zip vs from hz)
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpd
    exact hpd z.1 this.1 heq

theorem F3_ret {structs : List (String × List Ty)} {ts : List Ty} {rs' rs : List H.Val}
    (h : F3 (fun (τ : Ty) v' v => v' = norm v ∧ v.fitsIn structs τ = true) ts rs' rs) :
    rs' = rs.map norm ∧ rs.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hp _ ih => exact ⟨by simp [hp.1, ih.1], by simp [ih.2]⟩

theorem fits_dsts {structs : List (String × List Ty)} {ts : List Ty} {rs' rs : List H.Val}
    (h : F3 (fun (τ : Ty) v' v => v' = norm v ∧ v.fitsIn structs τ = true) ts rs' rs) :
    ∀ (ds : List (Nat × Ty)), (∀ t ∈ ts, Ty.value t = true) →
      (∀ d t, (d, t) ∈ ds.zip ts → compat structs d.2 t = true) →
      ∀ z ∈ ds.zip rs, z.2.fitsIn structs z.1.2 = true := by
  induction h with
  | nil => intro ds _ _ z hz; simp at hz
  | @cons a b c as bs cs hp _ ih =>
    intro ds hv hc z hz
    cases ds with
    | nil => simp at hz
    | cons d ds =>
      simp only [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact fits_of_compat' (hv a (List.mem_cons_self ..)) (hc d a (by simp)) hp.2
      · exact ih ds (fun t ht => hv t (List.mem_cons_of_mem _ ht))
          (fun d' t hdt => hc d' t (by simp [hdt])) z hz

/-- How a run of a statement and the rest goes: its four ways. -/
theorem ExecBodyO.cons_inv {F B S T : Type} {Y : Syn F B S T} {L : Lang Y} {C : CallRel L}
    {e : L.Env} {s : S} {rest : List S} {st : L.St} {b : L.BO}
    (h : ExecBodyO L C e (s :: rest) st b) :
    (∃ vs st' e', L.stmt e st s (.ok vs st') ∧ L.bindV e (Y.dsts s) vs = some e' ∧
        ExecBodyO L C e' rest st' b) ∨
    (∃ x, L.stmt e st s (.halt x) ∧ b = .halt x) ∨
    (∃ g as vs rs st' e', Y.call? s = some (g, as) ∧ as.mapM (L.evalOp e) = some vs ∧
        C g vs st (.ret rs st') ∧ L.bindV e (Y.dsts s) rs = some e' ∧ ExecBodyO L C e' rest st' b) ∨
    (∃ g as vs x, Y.call? s = some (g, as) ∧ as.mapM (L.evalOp e) = some vs ∧
        C g vs st (.halt x) ∧ b = .halt x) := by
  cases h with
  | step h hb hr => exact .inl ⟨_, _, _, h, hb, hr⟩
  | halt h => exact .inr (.inl ⟨_, h, rfl⟩)
  | call hs ha hc hb hr => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, hs, ha, hc, hb, hr⟩))
  | callHalt hs ha hc => exact .inr (.inr (.inr ⟨_, _, _, _, hs, ha, hc, rfl⟩))

/-- The output's call arguments are the input's widened, and the callee's convention takes them. -/
theorem call_args {c' c : H.Ctx} {I : ExecutionEnv} {M : HModule} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (hw : callWhy c.structs M D s g as = none) {e' e : HEnv} {st : H.State}
    (hE : EnvT c.structs D ρ e' e) {g' : String} {as' : List Operand}
    (hs : hSyn.call? (legalStmt ρ s) = some (g', as')) {vs'' : List H.Val}
    (ha : as'.mapM (evalOp e') = some vs'') :
    g' = g ∧ ∃ vs, as.mapM (evalOp e) = some vs ∧ vs'' = vs.map norm ∧
      (K c' c I M g).pre () ⟨vs'', st, vs, st⟩ := by
  have hcall : (legalStmt ρ s).inst = .base (.call g (as.map (wop ρ))) := by
    simp [legalStmt, hsi, HInst.legalize, HInst.mapOps, Inst.mapOps]
  obtain ⟨callee, hcf, hpv, hrv, hlenA, hvo, hargs, hlenD, hdsts⟩ := callWhy_facts hw
  have hKg : K c' c I M g = kConv c' c I callee := by simp [K, hcf]
  have hsi' := hSyn_call.mp hs
  rw [hcall] at hsi'
  simp only [HInst.base.injEq, Inst.call.injEq] at hsi'
  obtain ⟨rfl, rfl⟩ := hsi'
  obtain ⟨vs, hvs, rfl⟩ := mapM_wide hE as hvo _ ha
  refine ⟨rfl, vs, hvs, rfl, ?_⟩
  rw [hKg]
  refine ⟨?_, rfl⟩
  have hl : callee.params.length = vs.length := by
    have := mapM_length_opt hvs; omega
  suffices ∀ (ps : List (Nat × Ty)) (os : List Operand) (vs : List H.Val),
      (∀ a p, (a, p) ∈ os.zip ps → ∃ t, opTy D a = some t ∧ compat c.structs t p.2 = true) →
      (∀ p ∈ ps, Ty.value p.2 = true) → (∀ o ∈ os, valOp D o = true) →
      os.mapM (evalOp e) = some vs → ps.length = vs.length →
      F3 (fun (p : Nat × Ty) a' a => a' = norm a ∧ a.fitsIn c.structs p.2 = true) ps (vs.map norm) vs
    from this callee.params as vs hargs hpv hvo hvs hl
  intro ps
  induction ps with
  | nil =>
    intro os vs _ _ _ hm hl
    cases vs with
    | nil => exact F3.nil
    | cons _ _ => simp at hl
  | cons p ps ih =>
    intro os vs hz hp hv hm hl
    cases os with
    | nil => simp at hm; subst hm; simp at hl
    | cons o os =>
      simp only [List.mapM_cons] at hm
      cases hx : evalOp e o with
      | none => simp [hx] at hm
      | some v =>
        cases hr : os.mapM (evalOp e) with
        | none => simp [hx, hr] at hm
        | some vs₁ =>
          simp [hx, hr] at hm
          subst hm
          obtain ⟨t, ht, hct⟩ := hz o p (by simp)
          refine F3.cons ⟨rfl, ?_⟩ (ih os vs₁ (fun a q haq => hz a q (by simp [haq]))
            (fun q hq => hp q (List.mem_cons_of_mem _ hq))
            (fun o' ho => hv o' (List.mem_cons_of_mem _ ho)) hr (by simpa using hl))
          exact fits_of_compat (hp p (List.mem_cons_self ..)) hct
            (operand_fits hE (hv o (List.mem_cons_self ..)) ht hx)

theorem newBound_call {D : List (Nat × Ty)} {s : HStmt} {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) : newBound D s = none := by
  unfold newBound
  rw [hsi]
  split <;> simp_all

theorem call_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {M : HModule}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hC : CallLeConv (K c' c I M) C' C) (hinj : RInj D ρ)
    {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (hw : callWhy c.structs M D s g as = none)
    (hdst : ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ ρ d.1 = d.1 ∧ d.1 ∈ D.map (·.1))
    {e' e : HEnv} {st : H.State} {rest' : List HStmt} {b' : (HLang c' I).BO} {bnd : List (Nat × Nat)}
    (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd)
    (h : ExecBodyO (HLang c' I) C' e' (legalStmt ρ s :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hcall : (legalStmt ρ s).inst = .base (.call g (as.map (wop ρ))) := by
    simp [legalStmt, hsi, HInst.legalize, HInst.mapOps, Inst.mapOps]
  obtain ⟨callee, hcf, hpv, hrv, hlenA, hvo, hargs, hlenD, hdsts⟩ := callWhy_facts hw
  have hKg : K c' c I M g = kConv c' c I callee := by simp [K, hcf]
  rcases ExecBodyO.cons_inv h with ⟨vs₀, st₀, e₀, hst, -, -⟩ | ⟨x, hst, -⟩ |
      ⟨g', as', vs', rs', st₁', e'₁, hs, ha, hc, hb, hr⟩ | ⟨g', as', vs', x, hs, ha, hc, rfl⟩
  · cases hst <;> simp_all [H.stepInst]
  · cases hst <;> simp_all [H.stepInst]
  · obtain ⟨rfl, vs, hvs, rfl, hpre⟩ := call_args (I := I) hsi hw hE hs ha
    rcases hC g' () ⟨vs.map norm, st, vs, st⟩ _ hpre hc with ⟨o, hco, href⟩
    rcases href with ⟨x, rfl, hx⟩ | hpost
    · exact .inl ⟨x, hx, fun rest => ExecBodyO.callHalt (hSyn_call.mpr hsi) hvs hco⟩
    · cases o with
      | halt x => exact hpost.elim
      | ret rs st₁ =>
        simp only [Conv.post] at hpost
        obtain ⟨_, _, hst, hrv'⟩ := hpost
        have hst₁ : st₁' = st₁ := hst
        subst hst₁
        rw [hKg] at hrv'
        obtain ⟨hrs, hlr⟩ := F3_ret hrv'
        have hfit := fits_dsts hrv' s.dsts hrv (fun d t hdt => hdsts d t hdt)
        have hlr' : rs.length = callee.rets.length := by simpa using hlr
        have hl : s.dsts.length = rs.length := by omega
        have hrs' : rs' = rs.map norm := hrs
        have hb' : H.bindVals c'.structs e' ((s.dsts).map fun d => (d.1, legalTy d.2)) (rs.map norm)
            = some e'₁ := by rw [← hrs']; exact hb
        obtain ⟨e₁, hbind, hE₁⟩ := bindVals_input hinj hE rfl hfit hl hdst hb'
        have hcs : updBounds D bnd s = bnd.filter fun p => !(s.dsts.any (·.1 == p.1)) := by
          simp [updBounds, newBound_call hsi]
        exact .inr (.inr ⟨_, e₁, st₁', hE₁, hcs ▸ BoundsOk.bind hB hbind,
          fun rest b hrest => ExecBodyO.call (hSyn_call.mpr hsi) hvs hco hbind hrest, hr⟩)
  · obtain ⟨rfl, vs, hvs, rfl, hpre⟩ := call_args (I := I) hsi hw hE hs ha
    rcases hC g' () ⟨vs.map norm, st, vs, st⟩ _ hpre hc with ⟨o, hco, href⟩
    rcases href with ⟨x₀, rfl, hx⟩ | hpost
    · exact .inl ⟨x₀, hx, fun rest => ExecBodyO.callHalt (hSyn_call.mpr hsi) hvs hco⟩
    · cases o with
      | ret rs st₁ => exact hpost.elim
      | halt x₁ =>
        have hx : x = x₁ := hpost
        subst hx
        exact .inr (.inl ⟨x, rfl, fun rest => ExecBodyO.callHalt (hSyn_call.mpr hsi) hvs hco⟩)

end Fe.Sonatina.Stage3.Place.EvmLeg
