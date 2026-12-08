import Fe.Sonatina.Cfg.AdceHEvm

/-!
# A removable statement runs to values that bind, or to `ub` (`s3/adceh`)

`DeadAt c I env st s`: the statement `s`, at an environment and state, steps to values that bind in
the same state, or halts `ub` or `exhausted` (which excuse any output).  `rmInstS_dead`: a
statement `rmInstS` accepts is `DeadAt`, at any environment in which its operands evaluate to values
of their declared types (`DefinedH.OperandOk`, which `DefinedH.stmt_uses` gives at a point of the
input), for a context that declares the symbols `rmInstS` is given (`SymsDeclared`).  One lemma per
class of `rmInstS`; the instruction's run is `H.stepInst`'s, unfolded.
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

/-- The indices of a path `gepPathOk` accepts evaluate to scalars, and `gepOffset` gives an offset along
    it, whatever the variable indices hold (`w` reads an integer as its value, as `State.word` does). -/
theorem gepPath_run {f : HFunc} {structs : List (String × List Ty)} {env : HEnv}
    {w : H.Val → Nat} (hw : ∀ b v, w (.int b v) = v) :
    ∀ (idxs : List Operand) (ty : Ty), gepPathOk structs f.decls ty idxs = true →
      (∀ o ∈ idxs, OperandOk f structs env o) →
      ∃ is off, idxs.mapM (H.evalOp env) = some is ∧ is.all H.Val.isScalar = true ∧
        gepOffset structs w ty is = some off
  | [], ty, _, _ => ⟨[], 0, rfl, rfl, by cases ty <;> rfl⟩
  | i :: rest, ty, h, hx => by
    have hxr : ∀ o ∈ rest, OperandOk f structs env o := fun o ho => hx o (List.mem_cons_of_mem _ ho)
    have elem_case : ∀ elem : Ty, (valOp f.decls i && (H.sizeOf structs H.sizeFuel elem).isSome &&
        gepPathOk structs f.decls elem rest) = true →
        ∃ x is size off, H.evalOp env i = some x ∧ x.isScalar = true ∧
          rest.mapM (H.evalOp env) = some is ∧ is.all H.Val.isScalar = true ∧
          H.sizeOf structs H.sizeFuel elem = some size ∧ gepOffset structs w elem is = some off := by
      intro elem he
      simp only [Bool.and_eq_true] at he
      obtain ⟨⟨hv, hsz⟩, hrest⟩ := he
      obtain ⟨x, t, hxv, -, ht, hfit⟩ := valOp_eval hv (hx i (List.mem_cons_self ..))
      obtain ⟨size, hsize⟩ := Option.isSome_iff_exists.mp hsz
      obtain ⟨is, off, hev, hsc, hoff⟩ := gepPath_run hw rest elem hrest hxr
      exact ⟨x, is, size, off, hxv, Val.isScalar_of_fits hfit, hev, hsc, hsize, hoff⟩
    cases ty with
    | ptr elem =>
      simp only [gepPathOk] at h
      obtain ⟨x, is, size, off, hxv, hxs, hev, hsc, hsize, hoff⟩ := elem_case elem h
      refine ⟨x :: is, w x * size + off, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, hxv, hev]; rfl
      · simp [List.all_cons, hxs, hsc]
      · simp [gepOffset, hsize, hoff]
    | array elem n =>
      simp only [gepPathOk] at h
      obtain ⟨x, is, size, off, hxv, hxs, hev, hsc, hsize, hoff⟩ := elem_case elem h
      refine ⟨x :: is, w x * size + off, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, hxv, hev]; rfl
      · simp [List.all_cons, hxs, hsc]
      · simp [gepOffset, hsize, hoff]
    | struct name =>
      cases i with
      | var _ => simp [gepPathOk] at h
      | imm b k =>
        simp only [gepPathOk] at h
        cases hl : structs.lookup name with
        | none => simp [hl] at h
        | some fields =>
          simp only [hl] at h
          cases hf : fields[k]? with
          | none => simp [hf] at h
          | some field =>
            simp only [hf, Bool.and_eq_true] at h
            obtain ⟨hbefore, hrest⟩ := h
            obtain ⟨before, hbef⟩ := Option.isSome_iff_exists.mp hbefore
            obtain ⟨is, off, hev, hsc, hoff⟩ := gepPath_run hw rest field hrest hxr
            refine ⟨.int b k :: is, before + off, ?_, ?_, ?_⟩
            · rw [List.mapM_cons, hev]; rfl
            · simp [List.all_cons, hsc, H.Val.isScalar]
            · have hbef' := hbef
              simp only [Option.map_eq_map, Functor.map] at hbef'
              simp [gepOffset, hl, hw, hf, hbef', hoff]
    | int _ | unit | objRef _ | constRef _ | enum _ => simp [gepPathOk] at h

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
  obtain ⟨⟨hb, hτ⟩, hpath⟩ := h
  obtain ⟨bv, hbv, hbsc⟩ := scalar_operand hb
    (hx base (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨is, off, hev, hscal, hoff⟩ := gepPath_run (env := env) (w := st.word)
    (fun b v => rfl) idxs (.ptr pt) hpath
    (fun o ho => hx o (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args, ho]))
  cases bv with
  | agg fs => simp [H.Val.isScalar] at hbsc
  | cref _ g pth => simp [H.Val.isScalar] at hbsc
  | ptr blk o =>
    have hfit : (H.Val.ptr blk ((o + off) % 2 ^ 256)).fitsIn c.structs τ = true := by
      cases τ <;> simp_all [gepDst, Val.fitsIn, Nat.mod_lt]
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hev, hbsc, hscal, hoff]) hfit
  | int n v =>
    have hfit : (H.Val.int 256 ((v + off) % 2 ^ 256)).fitsIn c.structs τ = true := by
      cases τ <;> simp_all [gepDst, Val.fitsIn, Nat.mod_lt]
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hev, hbsc, hscal, hoff]) hfit

/-! ## Constant references -/

/-- The derived `BEq` of `Ty` is reflexive (the instance `LawfulBEq Ty` is derived in `Steps/SchemasPair.lean`,
    which `Cfg/` does not import). -/
theorem ty_beq_self : ∀ ty : Ty, (ty == ty) = true := by
  intro ty
  induction ty with
  | int n => exact Nat.beq_refl n
  | ptr p ih => exact ih
  | struct n => exact beq_self_eq_true n
  | array e n ih =>
    show (e == e && n == n) = true
    have h : (e == e) = true := ih
    rw [h]
    simp
  | unit => rfl
  | objRef p ih => exact ih
  | constRef p ih => exact ih
  | enum n => exact beq_self_eq_true n

theorem dead_constRef {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {d : Nat} {τ ty : Ty} {g : String} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .constRef ty g)
    (h : constRefOk c.structs c.globals τ ty g = true) : DeadAt c I env st s := by
  simp only [constRefOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hτ, hg⟩, hcd⟩ := h
  cases hf : c.globals.find? (·.name == g) with
  | none => simp [hf] at hg
  | some gl =>
    simp only [hf, Option.any_some] at hg
    refine DeadAt.ok1 (v := .cref ty g []) hd ?_ ?_
    · rw [hinst]; simp [H.stepInst, H.Ctx.global?, hf, bne, hg, hcd]
    · subst hτ
      simp only [Val.fitsIn]
      exact ty_beq_self ty

/-- The immediate indices `projIdx` accepts evaluate to the integers `Val.nonnegIdx` reads. -/
theorem projIdx_eval {env : HEnv} :
    ∀ {idxs : List Operand} {ks : List Nat}, idxs.mapM projIdx = some ks →
      ∃ is, idxs.mapM (H.evalOp env) = some is ∧ is.mapM H.Val.nonnegIdx = some ks
  | [], ks, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | o :: idxs, ks, h => by
    cases o with
    | var x => simp [List.mapM_cons, projIdx] at h
    | imm b v =>
      cases hm : idxs.mapM projIdx with
      | none => simp [List.mapM_cons, hm] at h
      | some ks' =>
        by_cases hv : v < 2 ^ (b - 1)
        · simp only [List.mapM_cons, projIdx, hv, ↓reduceIte, hm, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          subst h
          obtain ⟨is, h₁, h₂⟩ := projIdx_eval (env := env) hm
          refine ⟨.int b v :: is, ?_, ?_⟩
          · rw [List.mapM_cons, h₁]; rfl
          · rw [List.mapM_cons, h₂]; simp [H.Val.nonnegIdx, hv]
        · simp [List.mapM_cons, projIdx, hv] at h

/-- The value of a variable declared at a constant reference type is a constant reference to that type. -/
theorem constref_value {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {x : Nat}
    {baseTy : Ty} (hty : f.decls.lookup x = some (.constRef baseTy))
    (hx : OperandOk f structs env (.var x)) :
    ∃ vty g path, H.evalOp env (.var x) = some (.cref vty g path) ∧ (vty == baseTy) = true := by
  obtain ⟨val, hval, hfit⟩ := hx
  have := hfit x (.constRef baseTy) rfl (decl_of_lookup hty)
  cases val with
  | cref vty g path =>
    simp only [Val.fitsIn] at this
    exact ⟨vty, g, path, hval, this⟩
  | int _ _ => simp [Val.fitsIn] at this
  | ptr _ _ => simp [Val.fitsIn] at this
  | agg fs => simp [Val.fitsIn_agg_of_ne_enum (ty := .constRef baseTy) (fun _ => nofun), Ty.fieldTys] at this

theorem dead_constProj {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ baseTy : Ty} {base : Operand} {idxs : List Operand}
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .constProj baseTy base idxs)
    (h : constProjOk c.structs f.decls τ baseTy base idxs = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [constProjOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hty, hrest⟩ := h
  cases base with
  | imm b v => simp [opTy] at hty
  | var x =>
    simp only [opTy] at hty
    obtain ⟨vty, g, path, hbv, hvty⟩ := constref_value hty
      (hx (.var x) (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    cases hm : idxs.mapM projIdx with
    | none => simp [hm] at hrest
    | some ks =>
      simp only [hm, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrest
      obtain ⟨hne, hrest⟩ := hrest
      cases hp : constProjTy c.structs baseTy ks with
      | none => simp [hp] at hrest
      | some fty =>
        simp only [hp, decide_eq_true_eq] at hrest
        obtain ⟨is, hev, hks⟩ := projIdx_eval (env := env) hm
        refine DeadAt.ok1 (v := .cref fty g (path ++ ks)) hd ?_ ?_
        · rw [hinst]
          simp [H.stepInst, hbv, hev, hks, hp, hne, bne, hvty]
        · subst hrest
          simp only [Val.fitsIn]
          exact ty_beq_self fty

theorem dead_constIndex {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ baseTy : Ty} {base idx : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .constIndex baseTy base idx)
    (h : constIndexOk f.decls τ baseTy base idx = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [constIndexOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hty, hi⟩, hrest⟩ := h
  cases base with
  | imm b v => simp [opTy] at hty
  | var x =>
    simp only [opTy] at hty
    obtain ⟨vty, g, path, hbv, hvty⟩ := constref_value hty
      (hx (.var x) (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    obtain ⟨iv, t, hiv, -, ht, hfit⟩ := valOp_eval hi
      (hx idx (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    have hisc := Val.isScalar_of_fits hfit
    cases baseTy with
    | array elem n =>
      simp only [decide_eq_true_eq] at hrest
      refine DeadAt.ok1 (v := .cref elem g (path ++ [st.word iv])) hd ?_ ?_
      · rw [hinst]; simp [H.stepInst, hbv, hiv, hisc, bne, hvty]
      · subst hrest
        simp only [Val.fitsIn]
        exact ty_beq_self elem
    | int _ | ptr _ | objRef _ | unit | struct _ | constRef _ | enum _ => simp at hrest

/-! ## Symbols -/

/-- A `sym_addr` of a symbol the context declares gives its address, which fits `i256`. -/
theorem dead_symAddr {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {syms : List String} {d : Nat} {τ : Ty} {n : String} (hsyms : SymsDeclared c syms)
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .base (.symAddr n))
    (h : (decide (τ = .int 256) && syms.contains n) = true) : DeadAt c I env st s := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨rfl, hn⟩ := h
  obtain ⟨offset, size, hsym, hlt⟩ := hsyms n hn
  exact DeadAt.ok1 (v := .int 256 offset) hd (by rw [hinst]; simp [H.stepInst, hsym])
    (by simp only [Val.fitsIn, beq_self_eq_true, Bool.true_and]; exact decide_eq_true hlt)

/-! ## The classes together -/

/-- A statement `rmInstS` accepts, at operands that evaluate to values of their declared types, in a
    context that declares `syms`, steps to values that bind in the same state, or halts `ub`. -/
theorem rmInstS_dead {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {s : HStmt} {syms : List String}
    (hsyms : SymsDeclared c syms) (h : rmInstS c.structs c.globals syms f.decls s = true)
    {env : HEnv} {st : H.State} (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  unfold rmInstS at h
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
  · next d₁ τ₁ d₂ τ₂ dop a b hd hinst => exact dead_divOvf hd hinst h hx
  · next d τ eop args hd hinst => exact dead_evm hd hinst h hx
  · next d τ ws hd hinst => exact dead_keccakWords hd hinst h hx
  · next d τ ty g hd hinst => exact dead_constRef hd hinst h
  · next d τ baseTy base idxs hd hinst => exact dead_constProj hd hinst h hx
  · next d τ baseTy base idx hd hinst => exact dead_constIndex hd hinst h hx
  · next d τ n hd hinst => exact dead_symAddr hsyms hd hinst h
  · cases h

end Fe.Sonatina.Cfg.AdceH
