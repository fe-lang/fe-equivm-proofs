import Fe.Sonatina.Stage3.Steps.EvmLegWinN
import Fe.Sonatina.Stage3.Steps.EvmLegPhi
import Fe.Sonatina.Stage3.Steps.EvmLegCls

/-!
# EVM legalization, tier A: the aggregate statements (`s3/s7a`)

`extract_value` of a field that is not an `i1` is in place with its type widened (`ext_sim`); of an
`i1` field it is the word and a `bitcast` to `i1` (`extB_sim`); `agg.make` is the widened `agg.make`
after a `bitcast` to `i256` of each operand of an `i1` field (`mkAgg_sim`).
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A member of an aggregate widens as a value does, but for an `i1` one. -/
theorem normM_eq_norm {T : List (String × List Ty)} {v : H.Val} {t : Ty}
    (h : v.fitsIn T t = true) (ht : t ≠ .int 1) : normM v = norm v := by
  cases v with
  | int bits x =>
    cases t with
    | int n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, -⟩ := h
      have hn : bits ≠ 1 := fun h1 => ht (by rw [h1])
      simp only [normM, norm, wmem, wbits]
      by_cases h8 : narrow bits = true
      · simp [h8]
      · have h8' : narrow bits = false := by simpa using h8
        simp [h8', hn]
    | ptr _ | objRef _ =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, -⟩ := h
      simp [normM, norm, wmem, wbits, narrow]
    | _ => simp [H.Val.fitsIn] at h
  | ptr _ _ => rfl
  | cref _ _ _ => rfl
  | agg _ => rfl

/-- The field of an aggregate that fits a list of types fits the type at its place. -/
theorem fitsEach_get {T : List (String × List Ty)} :
    ∀ {fs : List H.Val} {tys : List Ty} (k : Nat) {v : H.Val} {F : Ty},
      H.Val.fitsEach T fs tys = true → fs[k]? = some v → tys[k]? = some F → v.fitsIn T F = true
  | [], [], k, v, F, _, h1, _ => by simp at h1
  | f :: fs, t :: ts, 0, v, F, h, h1, h2 => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact h.1
  | f :: fs, t :: ts, k + 1, v, F, h, h1, h2 => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    exact fitsEach_get k h.2 (by simpa using h1) (by simpa using h2)
  | [], _ :: _, _, _, _, h, _, _ => by simp [H.Val.fitsEach] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [H.Val.fitsEach] at h

theorem WinRun.get_other {c : H.Ctx} {I : ExecutionEnv} {ws : List HStmt} {e : HEnv} {st : H.State}
    {e₁ : HEnv} (h : WinRun c I ws e st e₁) :
    ∀ {k : Nat}, (∀ w ∈ ws, ∀ d ∈ w.dsts, d.1 ≠ k) → e₁[k]? = e[k]? := by
  induction h with
  | nil => intro k _; rfl
  | @cons ws e st e₁ x τ i v hs hf hr ih =>
    intro k hk
    rw [ih (fun w hw d hd => hk w (List.mem_cons_of_mem _ hw) d hd), Cfg.insert_get,
      if_neg (hk _ (List.mem_cons_self ..) (x, τ) (by simp))]

theorem WinRun.append_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} :
    ∀ {ws₁ ws₂ : List HStmt} {e e₂ : HEnv}, WinRun c I (ws₁ ++ ws₂) e st e₂ →
      ∃ e₁, WinRun c I ws₁ e st e₁ ∧ WinRun c I ws₂ e₁ st e₂
  | [], ws₂, e, e₂, h => ⟨e, .nil, by simpa using h⟩
  | w :: ws₁, ws₂, e, e₂, h => by
    rw [List.cons_append] at h
    cases h with
    | cons x τ i v hs hf hr =>
      obtain ⟨e₁, h1, h2⟩ := WinRun.append_inv hr
      exact ⟨e₁, .cons x τ i v hs hf h1, h2⟩

theorem WinRun.single_inv {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {x : Nat} {τ : Ty}
    {i : HInst} {e e₁ : HEnv} (h : WinRun c I [⟨[(x, τ)], i⟩] e st e₁) :
    ∃ v, H.stepInst c I e st i = .ok [v] st ∧ v.fitsIn c.structs τ = true ∧ e₁ = e.insert x v := by
  cases h with
  | cons x τ i v hs hf hr =>
    cases hr
    exact ⟨v, hs, hf, rfl⟩

theorem stepInst_cast_state (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : CastOp)
    (a : Operand) (ty : Ty) (vs : List H.Val) (st' : H.State)
    (h : H.stepInst c I e st (.base (.cast op a ty)) = .ok vs st') : st' = st := by
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

theorem winStmt_cast (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ : Ty) (op : CastOp) (a : Operand)
    (ty : Ty) : WinStmt c I ⟨[(x, τ)], .base (.cast op a ty)⟩ :=
  ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => stepInst_cast_pure c I e st op a ty,
    fun e st vs st' h => stepInst_cast_state c I e st op a ty vs st' h⟩

theorem newBound_aggMake {D : List (Nat × Ty)} {s : HStmt} {ty : Ty} {args : List AggArg}
    (hsi : s.inst = .aggMake ty args) : newBound D s = none := by
  unfold newBound
  rw [hsi]
  split <;> simp_all

theorem newBound_extract {D : List (Nat × Ty)} {s : HStmt} {a : Operand} {k : Nat}
    (hsi : s.inst = .extractConst a k) : newBound D s = none := by
  unfold newBound
  rw [hsi]
  split <;> simp_all

theorem compat_symm {structs : List (String × List Ty)} {a b : Ty}
    (h : compat structs a b = true) : compat structs b a = true := by
  unfold compat at h ⊢
  by_cases ha : Ty.value a = true
  · simp only [ha, ite_true, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ha, h.2]
  · have ha' : Ty.value a = false := by simpa using ha
    simp only [ha', Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hh⟩ := h
    simp [ha', hh]

theorem stepInst_extract_pure (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    (a : Operand) (k : Nat) :
    (∀ x, H.stepInst c I e st (.extractConst a k) ≠ .exit x) ∧
      H.stepInst c I e st (.extractConst a k) ≠ .ub := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp at h

/-- `extract_value` of a field that is not an `i1`: in place, the field widened as a value is. -/
theorem ext_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d a k : Nat} {F A F' : Ty} {fs : List Ty} (hsd : s.dsts = [(d, F)])
    (hsi : s.inst = .extractConst (.var a) k) (hla : D.lookup a = some A)
    (hfs : A.fieldTys c.structs = some fs) (hk : fs[k]? = some F')
    (hcm : compat c.structs F F' = true) (hn1 : F' ≠ .int 1) (hdl : D.lookup d = some F)
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d)
    (hDN : tyIn c'.structs c.structs sizeFuel F = true)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (⟨[(d, legalTy F)], .extractConst (wop ρ (.var a)) k⟩ :: rest')
      st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine win1_sim hinj hsd hdl hdk hρ (i' := .extractConst (wop ρ (.var a)) k) (by simp) (by simp)
    (by simp) (stepInst_extract_pure c' I e' st _ _) ?_ hE h
  intro vs st₁ hok
  have hav : evalOp e' (wop ρ (.var a)) = (evalOp e (.var a)).map norm :=
    evalOp_wide_ty hE (by simp [opTy, hla])
  cases hx : evalOp e (.var a) with
  | none => simp [H.stepInst, hav, hx] at hok
  | some w =>
    cases w with
    | int bits x => simp [H.stepInst, hav, hx, norm] at hok
    | ptr b o => simp [H.stepInst, hav, hx, norm] at hok
    | cref _ g p => simp [H.stepInst, hav, hx, norm] at hok
    | agg fs₀ =>
      simp only [H.stepInst, hav, hx, Option.map_some, norm, normMs_eq_map, List.getElem?_map] at hok
      cases hk' : fs₀[k]? with
      | none => simp [hk'] at hok
      | some v₀ =>
        simp only [hk', Option.map_some, IRes.ok.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        have hxe : e[a]? = some (.agg fs₀) := hx
        obtain ⟨-, h2⟩ := hE a (mem_decls_of_lookup hla)
        obtain ⟨τ, hτ, hfit⟩ := h2 _ hxe
        rw [hla] at hτ
        obtain rfl := Option.some.inj hτ
        rw [H.Val.fitsIn_agg_of_fieldTys hfs] at hfit
        have hv₀ := fitsEach_get k hfit hk' hk
        have hvF : v₀.fitsIn c.structs F = true := fits_of_compat_any (compat_symm hcm) hv₀
        have hnm := normM_eq_norm hv₀ hn1
        refine ⟨v₀, normM v₀, rfl, rfl, ?_, hnm, hvF, ?_, ?_⟩
        · rw [hsi]; simp [H.stepInst, hx, hk']
        · rw [hnm]; exact fitsIn_norm hDN hvF
        · refine hB.upd hdk ?_
          intro p hp
          simp only [updBounds, newBound_extract hsi, Option.toList_none, List.nil_append] at hp
          exact .inl (filter_ext hsd p hp)

/-- `extract_value` of an `i1` field: the word, then its low bit. -/
theorem extB_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d a k t d' : Nat} {A : Ty} {fs : List Ty} (hsd : s.dsts = [(d, .int 1)])
    (hsi : s.inst = .extractConst (.var a) k) (hla : D.lookup a = some A)
    (hfs : A.fieldTys c.structs = some fs) (hk : fs[k]? = some (.int 1))
    (hdl : D.lookup d = some (.int 1)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d')
    (hw₁ : ∀ x ∈ D.map (·.1), ρ x ≠ t)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(t, .int 256)], .extractConst (wop ρ (.var a)) k⟩ ::
        ⟨[(d', .int 1)], .base (.cast .bitcast (.var t) (.int 1))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine win2t_sim hinj hsd hdl hdk hρ hw₁ (i₁ := .extractConst (wop ρ (.var a)) k)
    (i₂ := .base (.cast .bitcast (.var t) (.int 1))) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (stepInst_extract_pure c' I e' st _ _)
    (fun v₁ => stepInst_cast_pure c' I _ st _ _ _) ?_ hE h
  intro vs₁ st₁ hok₁
  have hav : evalOp e' (wop ρ (.var a)) = (evalOp e (.var a)).map norm :=
    evalOp_wide_ty hE (by simp [opTy, hla])
  cases hx : evalOp e (.var a) with
  | none => simp [H.stepInst, hav, hx] at hok₁
  | some w =>
    cases w with
    | int bits x => simp [H.stepInst, hav, hx, norm] at hok₁
    | ptr b o => simp [H.stepInst, hav, hx, norm] at hok₁
    | cref _ g p => simp [H.stepInst, hav, hx, norm] at hok₁
    | agg fs₀ =>
      simp only [H.stepInst, hav, hx, Option.map_some, norm, normMs_eq_map, List.getElem?_map] at hok₁
      cases hk' : fs₀[k]? with
      | none => simp [hk'] at hok₁
      | some v₀ =>
        simp only [hk', Option.map_some, IRes.ok.injEq] at hok₁
        obtain ⟨rfl, rfl⟩ := hok₁
        have hxe : e[a]? = some (.agg fs₀) := hx
        obtain ⟨-, h2⟩ := hE a (mem_decls_of_lookup hla)
        obtain ⟨τ, hτ, hfit⟩ := h2 _ hxe
        rw [hla] at hτ
        obtain rfl := Option.some.inj hτ
        rw [H.Val.fitsIn_agg_of_fieldTys hfs] at hfit
        have hv₀ := fitsEach_get k hfit hk' hk
        cases v₀ with
        | int bits y =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv₀
          obtain ⟨rfl, hy⟩ := hv₀
          have hy2 : y < 2 := by simpa using hy
          have hy256 : y < 2 ^ 256 := lt_of_lt_of_le hy2 (by decide)
          have hy256' : y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
            simpa using hy256
          refine ⟨.int 256 y, ?_, ?_, ?_, ?_⟩
          · simp [normM, wmem]
          · rfl
          · simp [H.Val.fitsIn, hy256']
          · intro vs₂ st₂ hok₂
            have hw : evalOp (e'.insert t (.int 256 y)) (.var t) = some (.int 256 y) := by
              simp [H.evalOp, Cfg.insert_get]
            simp only [H.stepInst, hw, H.Val.isScalar, ite_true] at hok₂
            simp [H.castVal, Ty.value, Ty.bits, H.Val.bits, H.Val.word, H.State.word, CastOp.eval,
              wrap_natCast, Nat.mod_eq_of_lt hy2, widths] at hok₂
            obtain ⟨rfl, rfl⟩ := hok₂
            refine ⟨.int 1 y, .int 1 y, rfl, rfl, ?_, by simp [norm, wbits, narrow],
              by simp [H.Val.fitsIn, hy2], by simp [H.Val.fitsIn, hy2], ?_⟩
            · rw [hsi]; simp [H.stepInst, hx, hk']
            · refine hB.upd hdk ?_
              intro p hp
              simp only [updBounds, newBound_extract hsi, Option.toList_none, List.nil_append] at hp
              exact .inl (filter_ext hsd p hp)
        | ptr b o => simp [H.Val.fitsIn] at hv₀
        | cref _ g p => simp [H.Val.fitsIn] at hv₀
        | agg fs₁ => simp [H.Val.fitsIn, Ty.fieldTys] at hv₀

theorem EnvT.of_get {structs D ρ} {e' e'₁ e : HEnv} {ts : List Nat} (h : EnvT structs D ρ e' e)
    (heq : ∀ k, k ∉ ts → e'₁[k]? = e'[k]?) (hf : ∀ t ∈ ts, ∀ x ∈ D.map (·.1), ρ x ≠ t) :
    EnvT structs D ρ e'₁ e := by
  intro x hx
  rw [heq (ρ x) (fun hm => hf _ hm x hx rfl)]
  exact h x hx

theorem evalOp_get_other {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' e'₁ : HEnv} {ts : List Nat}
    (heq : ∀ k, k ∉ ts → e'₁[k]? = e'[k]?) (hf : ∀ t ∈ ts, ∀ x ∈ D.map (·.1), ρ x ≠ t)
    {o : Operand} (ho : (opTy D o).isSome = true) :
    evalOp e'₁ (wop ρ o) = evalOp e' (wop ρ o) := by
  cases o with
  | var x =>
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ho
    simp only [wop, H.evalOp]
    exact heq (ρ x) (fun hm => hf _ hm x (mem_decls_of_lookup hτ) rfl)
  | imm n c => rfl

theorem mkParts_win {c : H.Ctx} {I : ExecutionEnv} (ρ : Nat → Nat) :
    ∀ (args : List AggArg) (fs : List Ty) (ts : List Nat), ∀ w ∈ (mkParts ρ args fs ts).1,
      WinStmt c I w
  | [], fs, _, w, hw => by cases fs <;> simp [mkParts] at hw
  | .op o :: as, [], ts, w, hw => by simp [mkParts] at hw
  | .zero zT :: as, [], ts, w, hw => by simp [mkParts] at hw
  | .op o :: as, F :: Fs, ts, w, hw => by
    unfold mkParts at hw
    by_cases hF : decide (F = .int 1) = true
    · rw [if_pos hF] at hw
      cases ts with
      | nil => simp at hw
      | cons t ts' =>
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact winStmt_cast c I t _ _ _ _
        · exact mkParts_win ρ as Fs ts' w hw
    · rw [if_neg hF] at hw
      exact mkParts_win ρ as Fs ts w hw
  | .zero zT :: as, F :: Fs, ts, w, hw => by
    unfold mkParts at hw
    exact mkParts_win ρ as Fs ts w hw

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {vals : List β}
    (h : (a :: l).mapM f = some vals) :
    ∃ u us, f a = some u ∧ l.mapM f = some us ∧ vals = u :: us := by
  simp only [List.mapM_cons] at h
  cases hu : f a with
  | none => simp [hu] at h
  | some u =>
    cases hus : l.mapM f with
    | none => simp [hu, hus] at h
    | some us =>
      simp [hu, hus] at h
      exact ⟨u, us, rfl, rfl, h.symm⟩

theorem mapM_cons_of {α β : Type} {f : α → Option β} {a : α} {l : List α} {u : β} {us : List β}
    (h1 : f a = some u) (h2 : l.mapM f = some us) : (a :: l).mapM f = some (u :: us) := by
  simp [List.mapM_cons, h1, h2]

theorem legalTy_not_value {t : Ty} (h : Ty.value t = false) :
    Ty.value (legalTy t) = false ∧ legalTy t = legalMem t := by
  cases t with
  | int n =>
    have hn : n ∉ widths := by simpa [Ty.value] using h
    have h1 : narrow n = false := by
      by_contra hc; exact hn (widths_narrow (by simpa using hc))
    have h2 : (n == 1) = false := by
      by_contra hc
      have : n = 1 := by simpa using hc
      subst this; exact hn (by decide)
    refine ⟨?_, ?_⟩
    · simp [legalTy, Ty.value, wbits, h1, hn]
    · simp [legalTy, legalMem, wbits, wmem, h1, h2]
  | ptr _ => simp [Ty.value] at h
  | array e n => simp [Ty.value, legalTy_array, legalMem_array]
  | _ => simp [Ty.value, legalTy, legalMem]

theorem argOk_isSome {D : List (Nat × Ty)} {o : Operand} {F : Ty} (h : ArgOk D (.op o) F) :
    (opTy D o).isSome = true := by
  unfold ArgOk at h
  by_cases hv : Ty.value F = true
  · simp only [hv, ite_true] at h
    obtain ⟨h1, -⟩ := h
    simp only [valOp, Bool.and_eq_true, Option.any_eq_true] at h1
    obtain ⟨-, t, ht, -⟩ := h1
    simp [ht]
  · have hv' : Ty.value F = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, ite_false] at h
    obtain ⟨y, rfl, hy⟩ := h
    simp [opTy, hy]

/-- The output's `agg.make` operands, after the window's temporaries, read the input's, widened. -/
theorem mkParts_run {c' c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {e : HEnv} {st : H.State} :
    ∀ (args : List AggArg) (fs : List Ty) (ts : List Nat) (e'₀ e'₁ : HEnv) (vals' : List H.Val),
      EnvT c.structs D ρ e'₀ e → ts.Nodup → (∀ t ∈ ts, ∀ x ∈ D.map (·.1), ρ x ≠ t) →
      args.length = fs.length → ts.length = tmpCount args fs →
      (∀ a ∈ args.zip fs, ArgOk D a.1 a.2) →
      (∀ zT, AggArg.zero zT ∈ args → tyIn c'.structs c.structs sizeFuel zT = true) →
      WinRun c' I (mkParts ρ args fs ts).1 e'₀ st e'₁ →
      (mkParts ρ args fs ts).2.mapM (H.evalAggArg c' e'₁) = some vals' →
      ∃ vals, args.mapM (H.evalAggArg c e) = some vals ∧ vals' = vals.map normM ∧
        H.Val.fitsEach c.structs vals fs = true ∧ ∀ k, k ∉ ts → e'₁[k]? = e'₀[k]?
  | [], fs, ts, e'₀, e'₁, vals', hE, hnd, hf, hl, ht, ha, hz, hw, hm => by
    cases fs with
    | cons _ _ => simp at hl
    | nil =>
      simp only [mkParts] at hw hm
      cases hw
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      subst hm
      exact ⟨[], rfl, rfl, rfl, fun _ _ => rfl⟩
  | a :: as, fs, ts, e'₀, e'₁, vals', hE, hnd, hf, hl, ht, ha, hz, hw, hm => by
    cases fs with
    | nil => simp at hl
    | cons F Fs =>
      have hl' : as.length = Fs.length := by simpa using hl
      have ha' : ∀ a' ∈ as.zip Fs, ArgOk D a'.1 a'.2 := fun a' h' => ha a' (by simp [h'])
      have hz' : ∀ zT, AggArg.zero zT ∈ as → tyIn c'.structs c.structs sizeFuel zT = true :=
        fun zT h' => hz zT (List.mem_cons_of_mem _ h')
      cases a with
      | op o =>
        have hao : ArgOk D (.op o) F := ha (.op o, F) (by simp)
        by_cases hF : F = .int 1
        · subst hF
          cases ts with
          | nil =>
            have : 0 = 1 + tmpCount as Fs := by simpa [tmpCount] using ht
            omega
          | cons t ts' =>
            have hts' : ts'.length = tmpCount as Fs := by
              simp [tmpCount] at ht; omega
            have hmk : mkParts ρ (.op o :: as) (.int 1 :: Fs) (t :: ts') =
                (⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ o) (.int 256))⟩ ::
                  (mkParts ρ as Fs ts').1, .op (.var t) :: (mkParts ρ as Fs ts').2) := by
              simp [mkParts]
            rw [hmk] at hw hm
            have hv1 : Ty.value (.int 1) = true := by decide
            simp only [ArgOk, hv1, ite_true, Ty.bits] at hao
            obtain ⟨hvo, hk⟩ := hao
            cases hw with
            | cons x τ i v hs hfit hr =>
              have hwide := evalOp_wide hE hvo
              cases hx : evalOp e o with
              | none => simp [H.stepInst, hwide, hx] at hs
              | some w =>
                obtain ⟨y, rfl, hy⟩ := operand_narrow hE hk (by decide) hx
                have hy2 : y < 2 := by simpa using hy
                have hy3' : y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
                  lt_of_lt_of_le hy2 (by decide)
                have hn1 : norm (.int 1 y) = .int 1 y := by simp [norm, wbits, narrow]
                simp only [H.stepInst, hwide, hx, Option.map_some, hn1, H.Val.isScalar, ite_true] at hs
                simp [H.castVal, Ty.value, Ty.bits, H.Val.bits, H.Val.word, H.State.word, CastOp.eval,
                  wrap_natCast, Nat.mod_eq_of_lt hy3', widths] at hs
                subst hs
                have hE' := hE.insert_tmp (hf t (List.mem_cons_self ..)) (.int 256 y)
                obtain ⟨u, us, hu, hus, rfl⟩ := mapM_cons_some hm
                obtain ⟨vt, hvt, hus', hfe, hk'⟩ := mkParts_run as Fs ts' _ e'₁ us hE'
                  (List.nodup_cons.mp hnd).2 (fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'))
                  hl' hts' ha' hz' hr hus
                have hget : e'₁[t]? = some (.int 256 y) := by
                  rw [hk' t (List.nodup_cons.mp hnd).1, Cfg.insert_get]; simp
                have hu' : u = .int 256 y := by
                  have : evalOp e'₁ (.var t) = some u := hu
                  simp only [H.evalOp, hget, Option.some.injEq] at this
                  exact this.symm
                subst hu'
                refine ⟨.int 1 y :: vt, mapM_cons_of (by simpa [H.evalAggArg] using hx) hvt, ?_, ?_, ?_⟩
                · simp only [List.map_cons, hus', normM, wmem]
                  simp [narrow]
                · simp only [H.Val.fitsEach, Bool.and_eq_true]
                  exact ⟨by simp [H.Val.fitsIn, hy2], hfe⟩
                · intro k hk0
                  rw [hk' k (fun hm' => hk0 (List.mem_cons_of_mem _ hm')), Cfg.insert_get,
                    if_neg (fun h' => hk0 (by rw [← h']; exact List.mem_cons_self ..))]
        · have hF' : decide (F = .int 1) = false := by simpa using hF
          have hmk : mkParts ρ (.op o :: as) (F :: Fs) ts =
              ((mkParts ρ as Fs ts).1, .op (wop ρ o) :: (mkParts ρ as Fs ts).2) := by
            simp [mkParts, hF']
          rw [hmk] at hw hm
          have hts' : ts.length = tmpCount as Fs := by simpa [tmpCount, hF'] using ht
          obtain ⟨u, us, hu, hus, rfl⟩ := mapM_cons_some hm
          obtain ⟨vt, hvt, hus', hfe, hk'⟩ := mkParts_run as Fs ts e'₀ e'₁ us hE hnd hf hl' hts' ha' hz'
            hw hus
          have hsome := argOk_isSome hao
          have hother := evalOp_get_other (D := D) (ρ := ρ) (o := o) hk' hf hsome
          have hwide := evalOp_wide_ty hE hsome
          have hu1 : evalOp e'₁ (wop ρ o) = some u := hu
          rw [hother, hwide] at hu1
          cases hx : evalOp e o with
          | none => simp [hx] at hu1
          | some w =>
            simp only [hx, Option.map_some, Option.some.injEq] at hu1
            subst hu1
            have hfit : w.fitsIn c.structs F = true := by
              unfold ArgOk at hao
              by_cases hv : Ty.value F = true
              · simp only [hv, ite_true] at hao
                obtain ⟨hvo, hbits⟩ := hao
                obtain ⟨t₀, ht₀, hval, hb, -⟩ := opBits_value hbits
                exact fitsIn_of_bits hval hv hb (operand_fits hE hvo ht₀ hx)
              · have hv' : Ty.value F = false := by simpa using hv
                simp only [hv', Bool.false_eq_true, ite_false] at hao
                obtain ⟨y, rfl, hy⟩ := hao
                obtain ⟨-, h2⟩ := hE y (mem_decls_of_lookup hy)
                obtain ⟨τ, hτ, hf'⟩ := h2 w hx
                rw [hy] at hτ
                obtain rfl := Option.some.inj hτ
                exact hf'
            refine ⟨w :: vt, mapM_cons_of (by simpa [H.evalAggArg] using hx) hvt, ?_, ?_, hk'⟩
            · simp only [List.map_cons, hus', normM_eq_norm hfit hF]
            · simp only [H.Val.fitsEach, Bool.and_eq_true]
              exact ⟨hfit, hfe⟩
      | zero zT =>
        have hz0 : zT = F ∧ Ty.value zT = false := ha (.zero zT, F) (by simp)
        obtain ⟨rfl, hzv⟩ := hz0
        have hmk : mkParts ρ (.zero zT :: as) (zT :: Fs) ts =
            ((mkParts ρ as Fs ts).1, .zero (legalTy zT) :: (mkParts ρ as Fs ts).2) := by
          simp [mkParts]
        rw [hmk] at hw hm
        have hts' : ts.length = tmpCount as Fs := by simpa [tmpCount] using ht
        obtain ⟨u, us, hu, hus, rfl⟩ := mapM_cons_some hm
        obtain ⟨vt, hvt, hus', hfe, hk'⟩ := mkParts_run as Fs ts e'₀ e'₁ us hE hnd hf hl' hts' ha' hz'
          hw hus
        obtain ⟨hvl, hleg⟩ := legalTy_not_value hzv
        have hzo : Ty.isObjRef (legalTy zT) = false := (H.evalAggArg_zero_some hu).2.1
        have hzo' : Ty.isObjRef zT = false := by
          cases zT <;> first | rfl | simp [legalTy, Ty.isObjRef] at hzo
        simp only [H.evalAggArg, hvl, hzo, Bool.or_false, Bool.false_eq_true, ite_false] at hu
        rw [hleg, zeroOf_widen sizeFuel zT (hz zT (List.mem_cons_self ..))] at hu
        cases hzz : Val.zeroOf c.structs sizeFuel zT with
        | none => simp [hzz] at hu
        | some z =>
          simp only [hzz, Option.map_some, Option.some.injEq] at hu
          subst hu
          refine ⟨z :: vt, mapM_cons_of (by simp [H.evalAggArg, hzv, hzo', hzz]) hvt, ?_, ?_, hk'⟩
          · simp [hus']
          · simp only [H.Val.fitsEach, Bool.and_eq_true]
            exact ⟨Val.zeroOf_fitsIn c.structs sizeFuel zT z hzz, hfe⟩

theorem stepInst_aggMake_pure (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (ty : Ty)
    (args : List AggArg) :
    (∀ x, H.stepInst c I e st (.aggMake ty args) ≠ .exit x) ∧
      H.stepInst c I e st (.aggMake ty args) ≠ .ub := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp at h

theorem stepInst_aggMake_state (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (ty : Ty)
    (args : List AggArg) (vs : List H.Val) (st' : H.State)
    (h : H.stepInst c I e st (.aggMake ty args) = .ok vs st') : st' = st := by
  simp only [H.stepInst] at h
  repeat' split at h
  all_goals simp_all

theorem winStmt_aggMake (c : H.Ctx) (I : ExecutionEnv) (x : Nat) (τ ty : Ty) (args : List AggArg) :
    WinStmt c I ⟨[(x, τ)], .aggMake ty args⟩ :=
  ⟨x, τ, _, rfl, by simp, by simp, by simp, fun e st => stepInst_aggMake_pure c I e st ty args,
    fun e st vs st' h => stepInst_aggMake_state c I e st ty args vs st' h⟩

/-- A window of any length for an input statement of one result. -/
theorem winN_sim1 {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} {s : HStmt} {d : Nat} {τ : Ty}
    (hsd : s.dsts = [(d, τ)]) (hnb : newBound D s = none) {ws : List HStmt}
    (hws : ∀ w ∈ ws, WinStmt c' I w) {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)}
    (hB : BoundsOk D e bnd)
    (hsim : ∀ e'₁, WinRun c' I ws e' st e'₁ → ∃ v, H.stepInst c I e st s.inst = .ok [v] st ∧
      v.fitsIn c.structs τ = true ∧ ∃ e'₂, e'₂ = e'₁ ∧
        EnvT c.structs D ρ e'₂ (e.insert d v))
    {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (ws ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨e'₁, hrun, hrest⟩ := exec_win ws rest' e' st b' hws h
  obtain ⟨v, hin, hf, e'₂, rfl, hE₁⟩ := hsim e'₁ hrun
  have hstep : HStep c I e st s (.ok [v] st) := HStep.ok hin
  have hbind : H.bindVals c.structs e s.dsts [v] = some (e.insert d v) := by
    rw [AdceH.bindVals_iff]
    refine ⟨by simp [hsd], ?_, by simp [hsd, List.zip, List.foldl]⟩
    intro z hz
    simp only [hsd, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact hf
  exact .inr (.inr ⟨e'₂, e.insert d v, st, hE₁, by simpa [updBounds, hnb] using hB.bind hbind,
    fun rest b hr' => ExecBodyO.step hstep hbind hr', hrest⟩)

/-- `agg.make`: the temporaries of its `i1` operands, then the widened `agg.make`. -/
theorem mkAgg_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt}
    {d : Nat} {ty : Ty} {args : List AggArg} {fs : List Ty} (hsd : s.dsts = [(d, ty)])
    (hsi : s.inst = .aggMake ty args) (hfs : ty.fieldTys c.structs = some fs)
    (hh : Ty.hType c.structs sizeFuel ty = true) (hlen : args.length = fs.length)
    (hargs : ∀ a ∈ args.zip fs, ArgOk D a.1 a.2) (hdl : D.lookup d = some ty)
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = d) (hDN : tyIn c'.structs c.structs sizeFuel ty = true)
    (hz : ∀ zT, AggArg.zero zT ∈ args → tyIn c'.structs c.structs sizeFuel zT = true)
    {ts : List Nat} (hts : ts.length = tmpCount args fs) (hnd : ts.Nodup)
    (hfresh : ∀ t ∈ ts, ∀ x ∈ D.map (·.1), ρ x ≠ t)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C'
      e' (((mkParts ρ args fs ts).1 ++
        [⟨[(d, legalTy ty)], .aggMake (legalTy ty) (mkParts ρ args fs ts).2⟩]) ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  refine winN_sim1 hsd (newBound_aggMake hsi) ?_ hB ?_ h
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact mkParts_win ρ args fs ts w hw
    · simp only [List.mem_singleton] at hw
      subst hw
      exact winStmt_aggMake c' I _ _ _ _
  · intro e'₂ hrun
    obtain ⟨e'₁, hr1, hr2⟩ := WinRun.append_inv hrun
    obtain ⟨v', hs', hfit', rfl⟩ := WinRun.single_inv hr2
    simp only [H.stepInst] at hs'
    cases hm : (mkParts ρ args fs ts).2.mapM (H.evalAggArg c' e'₁) with
    | none => simp [hm] at hs'
    | some vals' =>
      simp only [hm] at hs'
      have hv : H.Val.agg vals' = v' := by
        split at hs'
        · simpa using hs'
        · split at hs'
          · simpa using hs'
          · simp at hs'
      subst hv
      obtain ⟨vals, hvals, hv', hfe, hk⟩ :=
        mkParts_run args fs ts e' e'₁ vals' hE hnd hfresh hlen hts hargs hz hr1 hm
      have hfit : (H.Val.agg vals).fitsIn c.structs ty = true := by
        simp only [H.Val.fitsIn_agg_of_fieldTys hfs, hfe]
      refine ⟨.agg vals, ?_, hfit, ⟨_, rfl, ?_⟩⟩
      · rw [hsi]
        simp only [H.stepInst, hvals, hh, hfit, Bool.and_self, ite_true]
      · have hE₁ : EnvT c.structs D ρ e'₁ e := EnvT.of_get hE hk hfresh
        exact hE₁.insert_eq hinj hdl hfit hρ hdk (by rw [hv']; simp [norm, normMs_eq_map])

end Fe.Sonatina.Stage3.Place.EvmLeg
