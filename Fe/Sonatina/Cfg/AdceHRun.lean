import Fe.Sonatina.Cfg.AdceHEvm

/-!
# A removable statement runs to values that bind, or to `ub` (`s3/adceh`)

`DeadAt c I env st s`: the statement `s`, at an environment and state, steps to values that bind in
the same state, or halts `ub` or `exhausted` (which excuse any output).  `rmInst_dead`: a
statement `rmInst` accepts is `DeadAt`, at any environment in which its operands evaluate to values
of their declared types (`DefinedH.OperandOk`, which `DefinedH.stmt_uses` gives at a point of the
input).  One lemma per class of `rmInst`; the instruction's run is `H.stepInst`'s, unfolded.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedH

/-! ## Operands -/

/-- An operand of a value type evaluates to a scalar. -/
theorem scalar_operand {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {o : Operand}
    (hs : scalarOp f.decls o = true) (h : OperandOk f structs env o) :
    ∃ x, H.evalOp env o = some x ∧ x.isScalar = true := by
  cases o with
  | imm b v => exact ⟨_, rfl, rfl⟩
  | var x =>
    obtain ⟨val, hval, hfit⟩ := h
    cases hl : f.decls.lookup x with
    | none => simp [scalarOp, opTy, hl] at hs
    | some ty =>
      simp only [scalarOp, opTy, hl, Option.any_some] at hs
      have := hfit x ty rfl (decl_of_lookup hl)
      rw [Val.fitsIn_eq_fits_of_value hs] at this
      exact ⟨val, hval, Val.isScalar_of_fits this⟩

/-- An immediate index list evaluates to itself. -/
theorem mapM_immVal {env : HEnv} :
    ∀ {idxs : List Operand} {is : List H.Val}, idxs.mapM immVal = some is →
      idxs.mapM (H.evalOp env) = some is ∧ ∀ i ∈ is, ∃ b v, i = .int b v
  | [], is, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | o :: idxs, is, h => by
    rw [List.mapM_cons] at h
    cases o with
    | var x => simp [immVal] at h
    | imm b v =>
      cases hm : idxs.mapM immVal with
      | none => simp [immVal, hm] at h
      | some is' =>
        simp [immVal, hm] at h
        subst h
        obtain ⟨h₁, h₂⟩ := mapM_immVal hm
        refine ⟨?_, ?_⟩
        · rw [List.mapM_cons, h₁]; rfl
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨b, v, rfl⟩
          · exact h₂ i hi

/-- `gepOffset` reads its word function only at the indices (`MemLeg.gepOffset_congr`, which
    `Cfg/` does not import). -/
theorem gepOffset_congr (structs : List (String × List Ty)) {w₁ w₂ : H.Val → Nat} :
    ∀ (idxs : List H.Val) (ty : Ty), (∀ i ∈ idxs, w₁ i = w₂ i) →
      gepOffset structs w₁ ty idxs = gepOffset structs w₂ ty idxs
  | [], ty, _ => by cases ty <;> rfl
  | i :: rest, ty, h => by
    have hi := h i (List.mem_cons_self ..)
    have hr := fun ty => gepOffset_congr structs rest ty (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases ty with
    | ptr elem => simp only [gepOffset, hi, hr]
    | array elem n => simp only [gepOffset, hi, hr]
    | struct name => simp only [gepOffset, hi, hr]
    | int _ | unit | objRef _ | constRef _ | enum _ => rfl

/-! ## `agg.make` -/

theorem aggArgs_eval {c : H.Ctx} {f : HFunc} {env : HEnv} :
    ∀ {args : List AggArg} {tys : List Ty}, args.length = tys.length →
      (args.zip tys).all (fun p => argOk c.structs f.decls p.2 p.1) = true →
      (∀ o ∈ args.filterMap AggArg.operand?, OperandOk f c.structs env o) →
      ∃ vals, args.mapM (evalAggArg c env) = some vals ∧ Val.fitsEach c.structs vals tys = true
  | [], [], _, _, _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: args, t :: tys, hl, hall, hx => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    have hl' : args.length = tys.length := by simpa using hl
    have hx' : ∀ o ∈ args.filterMap AggArg.operand?, OperandOk f c.structs env o := fun o ho => by
      apply hx
      cases a <;> simp [List.filterMap_cons, AggArg.operand?, ho]
    obtain ⟨vals, hv, hfit⟩ := aggArgs_eval hl' hall.2 hx'
    obtain ⟨v, hva, hvf⟩ : ∃ v, evalAggArg c env a = some v ∧ v.fitsIn c.structs t = true := by
      cases a with
      | op o =>
        cases o with
        | var x =>
          obtain ⟨val, hval, hf⟩ := hx (.var x) (by simp [AggArg.operand?])
          have hdecl : f.Decl x t := decl_of_lookup (of_decide_eq_true hall.1)
          exact ⟨val, hval, hf x t rfl hdecl⟩
        | imm b n => exact ⟨.int b n, rfl, hall.1⟩
      | zero z =>
        simp only [argOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
        obtain ⟨⟨⟨⟨hzt, hzv⟩, hzo⟩, hsome⟩, -⟩ := hall
        subst hzt
        obtain ⟨zv, hzv'⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨zv, evalAggArg_zero_of hzv hzo hzv', Val.zeroOf_fitsIn _ _ _ _ hzv'⟩
    refine ⟨v :: vals, ?_, ?_⟩
    · rw [List.mapM_cons, hva, hv]; rfl
    · simp [Val.fitsEach, hvf, hfit]

theorem dead_aggMake {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ ty : Ty} {args : List AggArg} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .aggMake ty args) (h : aggMakeOk c.structs f.decls τ ty args = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold aggMakeOk at h
  cases hf : ty.fieldTys c.structs with
  | none => simp [hf] at h
  | some tys =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hτ, hh⟩, hlen⟩, hall⟩ := h
    subst hτ
    obtain ⟨vals, hv, hfit⟩ := aggArgs_eval (c := c) (f := f) (env := env) hlen hall (fun o ho => by
      apply hx
      simp only [hinst, H.HInst.args, H.HInst.skel, Inst.args]
      exact ho)
    have hfi : Val.fitsIn c.structs (.agg vals) τ = true := by
      rw [Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hf)]; simp [hf, hfit]
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hv, hh, hfi]) hfi

/-! ## `extract_value` -/

theorem fitsEach_get {structs : List (String × List Ty)} :
    ∀ {fs : List H.Val} {tys : List Ty} {k : Nat} {τ : Ty},
      Val.fitsEach structs fs tys = true → tys[k]? = some τ →
      ∃ v, fs[k]? = some v ∧ v.fitsIn structs τ = true
  | [], [], k, τ, _, h => by simp at h
  | v :: fs, t :: tys, 0, τ, hf, h => by
    simp only [Val.fitsEach, Bool.and_eq_true] at hf
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, hf.1⟩
  | v :: fs, t :: tys, k + 1, τ, hf, h => by
    simp only [Val.fitsEach, Bool.and_eq_true] at hf
    simp only [List.getElem?_cons_succ] at h ⊢
    exact fitsEach_get hf.2 h
  | [], _ :: _, _, _, hf, _ => by simp [Val.fitsEach] at hf
  | _ :: _, [], _, _, hf, _ => by simp [Val.fitsEach] at hf

theorem fitsIn_fieldTys {structs : List (String × List Ty)} {ta : Ty} {tys : List Ty} {val : H.Val}
    (hf : ta.fieldTys structs = some tys) (h : val.fitsIn structs ta = true) :
    ∃ fs, val = .agg fs ∧ Val.fitsEach structs fs tys = true := by
  cases val with
  | int b v => cases ta <;> simp_all [Ty.fieldTys, Val.fitsIn]
  | ptr b o => cases ta <;> simp_all [Ty.fieldTys, Val.fitsIn]
  | cref _ g p => cases ta <;> simp_all [Ty.fieldTys, Val.fitsIn]
  | agg fs =>
    rw [Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hf)] at h
    simp only [hf] at h
    exact ⟨fs, rfl, h⟩

theorem dead_extract {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {a : Operand} {k : Nat} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .extractConst a k) (h : extractOk c.structs f.decls τ a k = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold extractOk at h
  cases a with
  | imm b n => simp [opTy, Ty.fieldTys] at h
  | var x =>
    cases hl : f.decls.lookup x with
    | none => simp [opTy, hl] at h
    | some ta =>
      cases hf : ta.fieldTys c.structs with
      | none => simp [opTy, hl, hf] at h
      | some tys =>
        simp only [opTy, hl, hf, Option.bind_some, decide_eq_true_eq] at h
        obtain ⟨val, hval, hfit⟩ := hx (.var x) (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args])
        obtain ⟨fs, rfl, hfe⟩ := fitsIn_fieldTys hf (hfit x ta rfl (decl_of_lookup hl))
        obtain ⟨v, hv, hvf⟩ := fitsEach_get hfe h
        exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hval, hv]) hvf

/-! ## `mload` -/

theorem dead_mload {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ ty : Ty} {a : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.mload a ty)) (h : mloadOk c.structs f.decls τ ty a = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [mloadOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hτ⟩, hh⟩ := h
  subst hτ
  obtain ⟨xv, hxv, hsc⟩ := scalar_operand hs (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  by_cases hv : Ty.value τ = true
  · have hty : (∃ n, τ = .int n) ∨ ∃ p, τ = .ptr p := by
      cases τ <;> simp_all [Ty.value]
    cases hr : st.range xv 32 with
    | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv, hr])
    | some r =>
      cases r with
      | empty => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv, hr])
      | «at» b o =>
        cases hl : st.load b o τ with
        | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv, hr, hl])
        | some v =>
          exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv, hr, hl])
            (Val.fitsIn_of_fits (State.load_fits st hty hl))
  · have hv' : Ty.value τ = false := by simpa using hv
    obtain ⟨n, hn⟩ := Ty.hType_sizeOf c.structs sizeFuel τ hh
    cases hr : st.range xv n with
    | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv', hh, hn, hr])
    | some r =>
      cases r with
      | empty =>
        obtain ⟨z, hz⟩ := Ty.hType_zeroOf c.structs sizeFuel τ hh
        exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv', hh, hn, hr, hz])
          (Val.zeroOf_fitsIn _ _ _ _ hz)
      | «at» b o =>
        cases hl : st.loadTy c.structs b sizeFuel o τ with
        | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv', hh, hn, hr, hl])
        | some p =>
          obtain ⟨v, m⟩ := p
          exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hv', hh, hn, hr, hl])
            (State.loadTy_fitsIn c.structs st b sizeFuel τ o v m hl)

/-! ## `gep` -/

theorem dead_gep {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ pt : Ty} {base : Operand} {idxs : List Operand}
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .gep (.ptr pt) base idxs)
    (h : gepOk c.structs f.decls τ pt base idxs = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [gepOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hτ⟩, hoff⟩ := h
  obtain ⟨bv, hbv, hbsc⟩ := scalar_operand hb
    (hx base (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  cases hi : idxs.mapM immVal with
  | none => simp [hi] at hoff
  | some is =>
    simp only [hi] at hoff
    obtain ⟨off, hoff'⟩ := Option.isSome_iff_exists.mp hoff
    obtain ⟨hev, hint⟩ := mapM_immVal (env := env) hi
    have hscal : is.all H.Val.isScalar = true := by
      simp only [List.all_eq_true]
      intro i hi'
      obtain ⟨b, v, rfl⟩ := hint i hi'
      rfl
    have hoff'' : gepOffset c.structs st.word (.ptr pt) is = some off := by
      rw [← hoff']
      exact gepOffset_congr c.structs is _ (fun i hi' => by
        obtain ⟨b, v, rfl⟩ := hint i hi'
        rfl)
    cases bv with
    | agg fs => simp [H.Val.isScalar] at hbsc
    | cref _ g pth => simp [H.Val.isScalar] at hbsc
    | ptr blk o =>
      have hfit : (H.Val.ptr blk ((o + off) % 2 ^ 256)).fitsIn c.structs τ = true := by
        cases τ <;> simp_all [gepDst, Val.fitsIn, Nat.mod_lt]
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hev, hbsc, hscal, hoff'']) hfit
    | int n v =>
      have hfit : (H.Val.int 256 ((v + off) % 2 ^ 256)).fitsIn c.structs τ = true := by
        cases τ <;> simp_all [gepDst, Val.fitsIn, Nat.mod_lt]
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hev, hbsc, hscal, hoff'']) hfit

/-! ## The classes together -/

/-- A statement `rmInst` accepts, at operands that evaluate to values of their declared types,
    steps to values that bind in the same state, or halts `ub`. -/
theorem rmInst_dead {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {s : HStmt}
    (h : rmInst c.structs f.decls s = true) {env : HEnv} {st : H.State}
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold rmInst at h
  split at h
  · next d τ ty args hd hinst => exact dead_aggMake hd hinst h hx
  · next d τ a k hd hinst => exact dead_extract hd hinst h hx
  · next d τ a ty hd hinst => exact dead_mload hd hinst h hx
  · next d τ pt base idxs hd hinst => exact dead_gep hd hinst h hx
  · next d τ a ty hd hinst => exact dead_trunc hd hinst h hx
  · next d τ op a b hd hinst => exact dead_bin hd hinst h hx
  · next d τ cop a b hd hinst => exact dead_cmp hd hinst h hx
  · next d τ a hd hinst => exact dead_isZero hd hinst h hx
  · next d τ a hd hinst => exact dead_not hd hinst h hx
  · next d τ a hd hinst => exact dead_neg hd hinst h hx
  · next d τ cop a ty hd hinst => exact dead_cast hd hinst h hx
  · next d τ cnd a b hd hinst => exact dead_select hd hinst h hx
  · next d τ a hd hinst => exact dead_blackBox hd hinst h hx
  · next d₁ τ₁ d₂ τ₂ oop a b hd hinst => exact dead_ovf hd hinst h hx
  · next d τ eop args hd hinst => exact dead_evm hd hinst h hx
  · next d τ ws hd hinst => exact dead_keccakWords hd hinst h hx
  · cases h

end Fe.Sonatina.Cfg.AdceH
