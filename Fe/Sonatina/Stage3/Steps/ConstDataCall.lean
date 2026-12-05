import Fe.Sonatina.Stage3.Steps.ConstDataStore

/-!
# The call window (`s3/constdata`)

A call of a function of the input passes, for each `constref` parameter, the address of the reference (an `i256`) in the output,
and the other arguments as they are, renamed.  `stepCall_spec` reads the accepted step, `call_sim` is its simulation at a
convention table: the callee's convention says how its arguments are related (`ArgsRel`) and its results.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## The accepted call -/

/-- Each argument of the output is the one `argOk` asks of the input's, at the callee's parameter type. -/
def ArgsOk (rp : List Nat) (st : St) : List Operand → List Operand → List Ty → Prop
  | a :: as, a' :: as', pt :: ps => argOk rp st pt a a' = true ∧ ArgsOk rp st as as' ps
  | [], [], [] => True
  | _, _, _ => False

theorem checkArgs_ok {fx : Fx} {st : St} {g : String} :
    ∀ {as as' : List Operand} {ps : List Ty}, checkArgs fx st g as as' ps = .ok () → ArgsOk fx.refParams st as as' ps
  | [], [], [], _ => trivial
  | [], [], _ :: _, h => by simp [checkArgs] at h
  | [], _ :: _, _, h => by simp [checkArgs] at h
  | _ :: _, [], _, h => by simp [checkArgs] at h
  | _ :: _, _ :: _, [], h => by simp [checkArgs] at h
  | a :: as, a' :: as', pt :: ps, h => by
    unfold checkArgs at h
    by_cases hc : argOk fx.refParams st pt a a' = true
    · simp [hc] at h
      exact ⟨hc, checkArgs_ok h⟩
    · simp [hc] at h <;> cases h

theorem argOk_spec {rp : List Nat} {st : St} {pt : Ty} {a a' : Operand} (h : argOk rp st pt a a' = true) :
    (∃ x t o exp, pt = .constRef t ∧ a = .var x ∧ originOf st (.var x) = some o ∧ o.ty = t ∧ o.exp = .ok exp ∧
        linOf st.lin a' = exp ∧ addOperand rp st.lin a' = true) ∨
      ((∀ t, pt ≠ .constRef t) ∧
        ((∃ x, a = .var x ∧ st.org.lookup x = none ∧ ((st.agg.lookup x).isNone = true ∨ (st.sub.lookup x).isSome = true) ∧
            a' = st.subOp a) ∨
          ∃ b n, a = .imm b n ∧ a' = a)) := by
  cases pt with
  | constRef t =>
    left
    cases a with
    | imm b n => simp [argOk, originOf] at h
    | var x =>
      cases ho : originOf st (.var x) with
      | none => simp [argOk, ho] at h
      | some o =>
        cases hexp : o.exp with
        | error err => simp [argOk, ho, hexp] at h
        | ok exp =>
          simp only [argOk, ho, hexp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          exact ⟨x, t, o, exp, rfl, rfl, ho, h.1.1, hexp, h.2, h.1.2⟩
  | _ =>
    right
    refine ⟨fun t => by simp, ?_⟩
    all_goals
      cases a with
      | var x =>
        left
        simp only [argOk, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq] at h
        refine ⟨x, rfl, by simpa using h.1.1, ?_, h.2⟩
        have := h.1.2
        cases ha : st.agg.lookup x <;> cases hs : st.sub.lookup x <;> simp_all
      | imm b n =>
        right
        simp only [argOk, decide_eq_true_eq] at h
        exact ⟨b, n, rfl, h⟩


theorem stepCall_spec {fx : Fx} {st st' : St} {s : HStmt} {g : String} {args : List Operand} {ps : List Ty}
    {bo rest : List HStmt} (h : stepCall fx st s g args ps bo = .ok (st', rest)) :
    ∃ args', bo = ⟨s.dsts, .base (.call g args')⟩ :: rest ∧ st' = st ∧ ArgsOk fx.refParams st args args' ps := by
  unfold stepCall at h
  rcases bo with _ | ⟨⟨dsts', inst⟩, rest0⟩
  · simp at h
  · cases inst with
    | base i =>
      cases i with
      | call g' args' =>
        dsimp only at h
        by_cases hc : (g' == g && decide (dsts' = s.dsts) && args'.length == args.length && ps.length == args.length) = true
        · simp only [hc, if_true] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, -⟩, -⟩ := hc
          cases hca : checkArgs fx st g' args args' ps with
          | error err => rw [hca] at h; cases h
          | ok u =>
            rw [hca] at h
            simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨args', rfl, rfl, checkArgs_ok hca⟩
        · simp [hc] at h <;> cases h
      | _ => simp at h
    | _ => simp at h


/-! ## The relation of a call's arguments -/

/-- The output's argument and the input's at a parameter type: the address of the reference for a `constref` parameter, related
    values otherwise. -/
def ArgRel (c' c : H.Ctx) (ρ : InjW) : Ty → H.Val → H.Val → Prop
  | .constRef t, v', v => ∃ g P addr, v = .cref t g P ∧ v' = .int 256 addr ∧ ConstRel c' c t g P addr
  | _, v', v => ValRel ρ.inj v' v

def ArgsRel (c' c : H.Ctx) (ρ : InjW) : List Ty → List H.Val → List H.Val → Prop
  | T :: ps, v' :: vs', v :: vs => ArgRel c' c ρ T v' v ∧ ArgsRel c' c ρ ps vs' vs
  | [], [], [] => True
  | _, _, _ => False

theorem ArgRel_of_ne {c' c : H.Ctx} {ρ : InjW} {pt : Ty} {v' v : H.Val} (h : ∀ t, pt ≠ .constRef t)
    (hv : ValRel ρ.inj v' v) : ArgRel c' c ρ pt v' v := by
  cases pt <;> first | exact hv | exact absurd rfl (h _)

/-- How a statement ends against the input's, for statements that may be calls: the input halts with an excuse, or both halt
    alike, or the input's statement is followed by what the input does next and the output goes on, related. -/
def BodyStep (fx : Fx) (c' c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) (S st : St)
    (e : HEnv) (σ : H.State) (s : HStmt) (ρ : InjW) (bo₁ : List HStmt) (o' : BOut H.Val H.State H.Outcome) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ∀ rest, ExecBodyO (HLang c I) C e (s :: rest) σ (.halt x)) ∨
  (∃ x, (∀ rest, ExecBodyO (HLang c I) C e (s :: rest) σ (.halt x)) ∧ o' = .halt x) ∨
  ∃ (e₁ e'₂ : HEnv) (σ₁ σ'₂ : H.State) (ρ' : InjW), InjW.le ρ ρ' ∧ (∃ vs, H.bindVals c.structs e s.dsts vs = some e₁) ∧
    (∀ rest o, ExecBodyO (HLang c I) C e₁ rest σ₁ o → ExecBodyO (HLang c I) C e (s :: rest) σ o) ∧
    Inv fx c' c S st ρ' e'₂ e₁ σ'₂ σ₁ ∧ ExecBodyO (HLang c' I) C' e'₂ bo₁ σ'₂ o'

theorem StepOut.toBodyStep {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {S st : St} {e : HEnv} {σ : H.State} {s : HStmt} {ρ : InjW} {bo₁ : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : StepOut fx c' c I C' S st e σ s ρ bo₁ o') : BodyStep fx c' c I C' C S st e σ s ρ bo₁ o' := by
  rcases h with ⟨x, hx, hs⟩ | ⟨x, hs, rfl⟩ | ⟨vals, σ₁, e₁, e'₂, ρ', σ'₂, hs, hb, hle, hinv, hr⟩
  · exact .inl ⟨x, hx, fun rest => .halt hs⟩
  · exact .inr (.inl ⟨x, fun rest => .halt hs, rfl⟩)
  · exact .inr (.inr ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, ⟨vals, hb⟩, fun rest o ho => .step hs hb ho, hinv, hr⟩)

/-- A statement's step, at the walk state with more ids frozen. -/
theorem BodyStep.fz_extend {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} {S st : St}
    {e : HEnv} {σ : H.State} {s : HStmt} {ρ : InjW} {bo₁ : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : BodyStep fx c' c I C' C S st e σ s ρ bo₁ o') {N : List Nat} (hN : ∀ q ∈ N, fx.fresh q = false)
    (hk : ∀ k, (st.lin.lookup k).isSome = true → fx.fresh k = true) :
    BodyStep fx c' c I C' C S { st with fz := N ++ st.fz } e σ s ρ bo₁ o' := by
  rcases h with h | h | ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, hb, hcont, hinv, hrun⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, hb, hcont, hinv.fz_extend hN hk, hrun⟩)

/-- A statement's step, at the walk state that records other integers. -/
theorem BodyStep.ints {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} {S st : St}
    {e : HEnv} {σ : H.State} {s : HStmt} {ρ : InjW} {bo₁ : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (h : BodyStep fx c' c I C' C S st e σ s ρ bo₁ o') (L : List Nat) : BodyStep fx c' c I C' C S { st with ints := L } e σ s ρ bo₁ o' := by
  rcases h with h | h | ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, hb, hcont, hinv, hrun⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, hb, hcont, hinv.lin_eq rfl rfl rfl, hrun⟩)

section call

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)}
  {C : CallRel (HLang c I)} {S st : St}

theorem args_rel {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) :
    ∀ {as as' : List Operand} {ps : List Ty} {vs' : List H.Val}, ArgsOk fx.refParams st as as' ps →
      (∀ x, Operand.var x ∈ as → ∃ v, e[x]? = some v) → (∀ x, Operand.var x ∈ as → fx.fresh x = false) →
      as'.mapM (H.evalOp e') = some vs' →
      ∃ vs, as.mapM (H.evalOp e) = some vs ∧ ArgsRel S'.ctx c ρ ps vs' vs
  | [], [], [], vs', _, _, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, trivial⟩
  | [], [], _ :: _, _, hok', _, _, _ => by simp [ArgsOk] at hok'
  | [], _ :: _, _, _, hok', _, _, _ => by simp [ArgsOk] at hok'
  | _ :: _, [], _, _, hok', _, _, _ => by simp [ArgsOk] at hok'
  | _ :: _, _ :: _, [], _, hok', _, _, _ => by simp [ArgsOk] at hok'
  | a :: as, a' :: as', pt :: ps, vs', hargs, hbound, hfr, hmap => by
    obtain ⟨hao, hrest⟩ := hargs
    simp only [List.mapM_cons] at hmap
    cases hva : H.evalOp e' a' with
    | none => simp [hva] at hmap
    | some v' =>
      cases hvs : as'.mapM (H.evalOp e') with
      | none => simp [hva, hvs] at hmap
      | some ws' =>
        simp [hva, hvs] at hmap
        subst hmap
        obtain ⟨ws, hws, hrel⟩ := args_rel hinv hok hrest (fun x hx => hbound x (List.mem_cons_of_mem _ hx))
          (fun x hx => hfr x (List.mem_cons_of_mem _ hx)) hvs
        have hone : ∃ v, H.evalOp e a = some v ∧ ArgRel S'.ctx c ρ pt v' v := by
          rcases argOk_spec hao with ⟨x, t, o, exp, rfl, rfl, ho, hty, hexp, hlin, hao'⟩ | ⟨hne, ⟨x, rfl, hno, hna, rfl⟩ | ⟨b, n, rfl, rfl⟩⟩
          · have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup ho)
            obtain ⟨v, hxv⟩ := hbound x (List.mem_cons_self ..)
            obtain ⟨y, n, -, -, rfl, hn⟩ := scalar_addr hinv hok hS hexp hlin hao' hva
            obtain ⟨g, P, hvv, -, -, hrel'⟩ := hinv.org x o hS (originOf_guard ho) v hxv
            rw [hty] at hvv hrel'
            exact ⟨v, hxv, g, P, n, hvv, rfl, by rw [hn]; exact hrel' exp hexp⟩
          · have hnp : x ∉ fx.refParams := fun hp => by
              have := hok.paramsOrg x hp
              simp [hno] at this
            obtain ⟨v, hv, hr⟩ := subOp_rel hinv hok (fun y hy => by cases hy; exact hnp)
              (fun y hy => by cases hy; exact hfr x (List.mem_cons_self ..)) hva
            exact ⟨v, hv, ArgRel_of_ne hne hr⟩
          · simp only [H.evalOp, Option.some.injEq] at hva
            subst hva
            exact ⟨_, rfl, ArgRel_of_ne hne .int⟩
        obtain ⟨v, hv, hr⟩ := hone
        exact ⟨v :: ws, by simp [List.mapM_cons, hv, hws], hr, hrel⟩


/-- A call of the input against the output's, at the callee's convention `K`. -/
theorem call_sim {g : String} {args args' : List Operand} {ps : List Ty} {ds : List (Nat × Ty)} {bo₁ : List HStmt}
    {K : Conv (Rel2.injW S'.ctx c I)}
    (hCK : ∀ ρ (cl : Call (HLang S'.ctx I) (HLang c I)) o', K.pre ρ cl → C' g cl.args' cl.st' o' →
      ∃ o, C g cl.args cl.st o ∧ K.ref ρ cl o' o)
    (hKpre : ∀ ρ (cl : Call (HLang S'.ctx I) (HLang c I)), ArgsRel S'.ctx c ρ ps cl.args' cl.args →
      StRelW ρ cl.st' cl.st → K.pre ρ cl)
    (hKrv : ∀ ρ ρ₁ (cl : Call (HLang S'.ctx I) (HLang c I)) (r : Ret (HLang S'.ctx I) (HLang c I)), K.rv ρ ρ₁ cl r →
      List.Forall₂ (ValRel ρ₁.inj) r.vals' r.vals)
    {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hargs : ArgsOk fx.refParams st args args' ps)
    (hbound : ∀ x, Operand.var x ∈ args → ∃ v, e[x]? = some v) (hfr : ∀ x, Operand.var x ∈ args → fx.fresh x = false)
    (hds : ∀ d ∈ ds, fx.fresh d.1 = false ∧ ¬ S.erased d.1) (hstruct : S'.ctx.structs = c.structs)
    (hCE : CallExt C') (hfzds : ∀ q ∈ st.fz, q ∉ ds.map (·.1))
    (h : ExecBodyO (HLang S'.ctx I) C' e' (⟨ds, .base (.call g args')⟩ :: bo₁) σ' o') :
    BodyStep fx S'.ctx c I C' C S st e σ ⟨ds, .base (.call g args)⟩ ρ bo₁ o' := by
  rw [ConvTests.execBodyO_call] at h
  obtain ⟨vs', hmap', hcases⟩ := h
  obtain ⟨vs, hmap, hrel⟩ := args_rel hinv hok hargs hbound hfr hmap'
  have hpre := hKpre ρ ⟨vs', σ', vs, σ⟩ hrel hinv.rel
  rcases hcases with ⟨rs, σ'₁, e'₁, hc', hb', hr'⟩ | ⟨x, hc', rfl⟩
  · obtain ⟨o, hCo, hkref⟩ := hCK ρ ⟨vs', σ', vs, σ⟩ (.ret rs σ'₁) hpre hc'
    rcases hkref with ⟨x, rfl, hx⟩ | hpost
    · exact .inl ⟨x, hx, fun rest => ConvTests.execBodyO_call.mpr ⟨vs, hmap, .inr ⟨x, hCo, rfl⟩⟩⟩
    · cases o with
      | halt x => exact hpost.elim
      | ret rs₀ σ₁ =>
        obtain ⟨ρ₁, hle, hst, hrv⟩ := hpost
        have hv := hKrv ρ ρ₁ _ _ hrv
        obtain ⟨e₁, hb1, -⟩ := bindVals_relOn (structs := S'.ctx.structs) (P := fun _ => False) (ρ := ρ₁.inj) (e' := e') (e := e)
          (fun _ _ _ h => h.elim) hv hb'
        rw [hstruct] at hb1
        exact .inr (.inr ⟨e₁, e'₁, σ₁, σ'₁, ρ₁, hle, ⟨rs₀, hb1⟩,
          fun rest o ho => ConvTests.execBodyO_call.mpr ⟨vs, hmap, .inl ⟨rs₀, σ₁, e₁, hCo, hb1, ho⟩⟩,
          hinv.bind_both hok.final (fun k hk => hok.linKeys hk) hstruct hle hst hv hb' hb1 hds hok.fzFresh
            (hCE g _ _ _ _ hc') hfzds, hr'⟩)
  · obtain ⟨o, hCo, hkref⟩ := hCK ρ ⟨vs', σ', vs, σ⟩ (.halt x) hpre hc'
    rcases hkref with ⟨x₀, rfl, hx⟩ | hpost
    · exact .inl ⟨x₀, hx, fun rest => ConvTests.execBodyO_call.mpr ⟨vs, hmap, .inr ⟨x₀, hCo, rfl⟩⟩⟩
    · cases o with
      | ret rs₀ σ₁ => exact hpost.elim
      | halt x₀ =>
        have hxx : x = x₀ := hpost
        subst hxx
        exact .inr (.inl ⟨x, fun rest => ConvTests.execBodyO_call.mpr ⟨vs, hmap, .inr ⟨x, hCo, rfl⟩⟩, rfl⟩)

end call

end Fe.Sonatina.Stage3.Place.ConstData
