import Fe.Sonatina.Cfg.AdceHEvm
import Fe.Sonatina.Cfg.AggFactsV
import Fe.Sonatina.Cfg.ConstInit

/-!
# A removable statement runs to values that bind, or to `ub` (`s3/adceh`)

`DeadAt c I env st s`: the statement `s`, at an environment and state, steps to values that bind in
the same state, or halts `ub` or `exhausted` (which excuse any output).  `rmInstS_dead`: a
statement `rmInstS` accepts is `DeadAt`, at any environment in which its operands evaluate to values
of their declared types (`DefinedH.OperandOk`, which `DefinedH.stmt_uses` gives at a point of the
input), for a context that declares the symbols `rmInstS` is given (`SymsDeclared`).  One lemma per
class of `rmInstS`; the instruction's run is `H.stepInst`'s, unfolded.

The statements of the IR before `obj_lower` (E1, `s4/passes/E1-LIST.md`):

* `obj.proj` and `obj.index` compute an address as `gep` does (`gepPath_run`, the reference's leading `0` first),
  from a base that is a pointer or a word (an object reference is one: `obj_operand`), to a pointer or a word,
  which fits a pointer, an object reference and `i256` alike (`refDst_ptr`, `refDst_int`); an index out of an
  array's bounds gives a word, not `ub`;
* `obj.load` reads as `mload` reads a type of H (`ub` out of range or at an unwritten cell, the zero of the type at
  no cell), or a type of values with an enum by `State.loadV` (`ub` where it fails; such a type with a size other
  than `0` is never read at no cell); the value fits (`State.loadTy_fitsIn`, `State.loadV_fitsIn`);
* a value declared at an enum is a variant of it (`Val.fitsIn_enum_inv`, `enum_operand`): `enum.tag`,
  `enum.is_variant` and `enum.extract` read its parts (`enum.extract` is `ub` at another variant), and `enum.make`
  builds one (`Val.fitsIn_enum_of`); `enum.proj` computes an address as `obj.proj`; `enum.get_tag` and
  `enum.assert_variant_ref` read the tag of the object (`ub` where `State.enumTagAt` fails, and at another variant),
  a tag within its width (`enumTagAt_lt`), and the reference itself, which fits a pointer, an object reference and
  `i256` alike (`ref_operand`).
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Stage3.Place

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
    by_cases hh' : Ty.hType c.structs sizeFuel τ = true
    · exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hv, hh', hfi]) hfi
    · have hvt : Ty.vType c.structs sizeFuel τ = true := by simpa [hh'] using hh
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hv, hh', hvt, hfi]) hfi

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

/-- A dead `const.load` of a static reference (`constLoadOk`), at a point where its reference is bound and the variables of the table hold
    nothing or their references (`FoldRules.SRInv`): it gives the leaf's value, which fits the type (`ConstData.ginitToVal_fitsIn`), or
    is `ub` past an array's end. -/
theorem dead_constLoad {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {S : List FoldRules.SEntry} {env : HEnv} {st : H.State}
    {s : HStmt} (h : constLoadOk c.structs c.globals S s = true) (hsr : FoldRules.SRInv S env)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold constLoadOk at h
  split at h
  · next d τ ty x hd hinst =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hcd⟩, hrest⟩ := h
    cases hq : S.find? (·.x == x) with
    | none => simp [hq] at hrest
    | some q =>
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨hqty, hrest⟩ := hrest
      obtain ⟨v, hv, -⟩ := hx (.var x) (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args])
      have hqx : q.x = x := by simpa using List.find?_some hq
      have h0 : env[x]? = some (.cref q.r.ty q.r.g q.r.path) := by
        rcases hsr q (List.mem_of_find?_eq_some hq) with h0 | h0 <;> rw [hqx] at h0
        · simp [H.evalOp, h0] at hv
        · exact h0
      rw [hqty] at h0
      cases hgl : c.globals.find? (·.name == q.r.g) with
      | none => simp [hgl] at hrest
      | some gl =>
        simp only [hgl] at hrest
        cases hpath : H.evalConstPath c.structs gl.ty gl.init q.r.path with
        | invalid => simp [hpath] at hrest
        | oob =>
          exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, H.evalOp, h0, hcd, H.Ctx.global?, hgl, hpath, bne])
        | ok leafTy leafInit =>
          simp only [hpath, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hrest
          obtain ⟨rfl, w, hw⟩ := hrest
          exact DeadAt.ok1 hd
            (by rw [hinst]; simp [H.stepInst, H.evalOp, h0, hcd, H.Ctx.global?, hgl, hpath, hw, bne])
            (ConstData.ginitToVal_fitsIn _ _ _ _ _ hw)
  · cases h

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

/-! ## Objects (E1) -/

/-- An operand `objOp` accepts evaluates to a scalar: a value type's value, or an object reference's (a pointer or a
    word). -/
theorem obj_operand {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {o : Operand}
    (hs : objOp f.decls o = true) (h : OperandOk f structs env o) :
    ∃ x, H.evalOp env o = some x ∧ x.isScalar = true := by
  cases o with
  | imm b v => exact ⟨_, rfl, rfl⟩
  | var x =>
    obtain ⟨val, hval, hfit⟩ := h
    cases hl : f.decls.lookup x with
    | none => simp [objOp, opTy, hl] at hs
    | some ty =>
      simp only [objOp, opTy, hl, Option.any_some, Bool.or_eq_true] at hs
      have hf := hfit x ty rfl (decl_of_lookup hl)
      refine ⟨val, hval, ?_⟩
      rcases hs with hv | ho
      · rw [Val.fitsIn_eq_fits_of_value hv] at hf
        exact Val.isScalar_of_fits hf
      · cases ty with
        | objRef p =>
          cases val with
          | int _ _ | ptr _ _ => rfl
          | cref _ _ _ => simp [Val.fitsIn] at hf
          | agg fs => simp [Val.fitsIn_agg_of_ne_enum (ty := .objRef p) (fun _ => nofun), Ty.fieldTys] at hf
        | _ => simp [Ty.isObjRef] at ho

theorem refDst_ptr {structs : List (String × List Ty)} {τ : Ty} (h : refDst τ = true) (b : Nat) {o : Nat}
    (ho : o < 2 ^ 256) : (H.Val.ptr b o).fitsIn structs τ = true := by
  cases τ <;> simp_all [refDst, Val.fitsIn]

theorem refDst_int {structs : List (String × List Ty)} {τ : Ty} (h : refDst τ = true) {v : Nat}
    (hv : v < 2 ^ 256) : (H.Val.int 256 v).fitsIn structs τ = true := by
  cases τ <;> simp_all [refDst, Val.fitsIn]

/-- An immediate operand is `OperandOk`: it evaluates, and is no variable. -/
theorem operandOk_imm {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} (b v : Nat) :
    OperandOk f structs env (.imm b v) :=
  ⟨_, rfl, fun _ _ h => nomatch h⟩

/-! ## `obj.proj`, `obj.index` -/

theorem dead_objProj {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ baseTy : Ty} {base : Operand} {idxs : List Operand}
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .objProj baseTy base idxs)
    (h : objProjOk c.structs f.decls τ baseTy base idxs = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [objProjOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hτ⟩, hpath⟩ := h
  obtain ⟨bv, hbv, hbsc⟩ := obj_operand hb
    (hx base (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨is', off, hev, hscal, hoff⟩ := gepPath_run (env := env) (w := st.word)
    (fun b v => rfl) (.imm 256 0 :: idxs) (.ptr baseTy) hpath (fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact operandOk_imm 256 0
      · exact hx o (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args, ho]))
  cases hm : idxs.mapM (H.evalOp env) with
  | none => simp [List.mapM_cons, H.evalOp, hm] at hev
  | some is =>
    obtain rfl : is' = .int 256 0 :: is := by
      simp only [List.mapM_cons, H.evalOp, hm] at hev
      simpa using hev.symm
    simp only [List.all_cons, H.Val.isScalar, Bool.true_and] at hscal
    cases bv with
    | agg fs => simp [H.Val.isScalar] at hbsc
    | cref _ g pth => simp [H.Val.isScalar] at hbsc
    | ptr blk o =>
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hm, hbsc, hscal, hoff])
        (refDst_ptr hτ blk (Nat.mod_lt (o + off) (by positivity)))
    | int n v =>
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hm, hbsc, hscal, hoff])
        (refDst_int hτ (Nat.mod_lt (v + off) (by positivity)))

theorem dead_objIndex {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ baseTy : Ty} {base idx : Operand}
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .objIndex baseTy base idx)
    (h : objIndexOk c.structs f.decls τ baseTy base idx = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [objIndexOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, hτ⟩, harr⟩, hpath⟩ := h
  obtain ⟨bv, hbv, hbsc⟩ := obj_operand hb
    (hx base (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨is', off, hev, hscal, hoff⟩ := gepPath_run (env := env) (w := st.word)
    (fun b v => rfl) [.imm 256 0, idx] (.ptr baseTy) hpath (fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact operandOk_imm 256 0
      · rw [List.mem_singleton] at ho
        subst ho
        exact hx o (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  have h0 : H.evalOp env (.imm 256 0) = some (.int 256 0) := rfl
  cases hi : H.evalOp env idx with
  | none => simp [List.mapM_cons, h0, hi] at hev
  | some iv =>
    obtain rfl : is' = [.int 256 0, iv] := by
      simp only [List.mapM_cons, List.mapM_nil, h0, hi] at hev
      simpa using hev.symm
    have hisc : iv.isScalar = true := by simpa [H.Val.isScalar] using hscal
    cases baseTy with
    | array elem len =>
      cases bv with
      | agg fs => simp [H.Val.isScalar] at hbsc
      | cref _ g pth => simp [H.Val.isScalar] at hbsc
      | ptr blk o =>
        by_cases hlt : st.word iv < len
        · exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hi, hbsc, hisc, hoff, hlt])
            (refDst_ptr hτ blk (Nat.mod_lt (o + off) (by positivity)))
        · exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hi, hbsc, hisc, hoff, hlt])
            (refDst_int hτ (Nat.mod_lt (st.word (.ptr blk o) + off) (by positivity)))
      | int n v =>
        exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hbv, hi, hbsc, hisc, hoff])
          (refDst_int hτ (Nat.mod_lt (v + off) (by positivity)))
    | int _ | ptr _ | objRef _ | unit | struct _ | constRef _ | enum _ => simp at harr

/-! ## `obj.load` -/

/-- A range of a length other than `0` is never empty. -/
theorem range_ne_empty {st : H.State} {x : H.Val} {n : Nat} (hn : n ≠ 0) : st.range x n ≠ some .empty := by
  unfold State.range
  simp only [hn, ↓reduceIte]
  cases x with
  | ptr b o =>
    simp only
    split
    · split <;> simp
    · simp
  | int _ _ | agg _ | cref _ _ _ => simp

theorem dead_objLoad {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ ty : Ty} {obj : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .objLoad ty obj) (h : objLoadOk c.structs f.decls τ ty obj = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [objLoadOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hs, hτ⟩, hty⟩ := h
  subst hτ
  obtain ⟨xv, hxv, hsc⟩ := obj_operand hs (hx obj (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  by_cases hh : Ty.hType c.structs sizeFuel τ = true
  · obtain ⟨n, hn⟩ := Ty.hType_sizeOf c.structs sizeFuel τ hh
    cases hr : st.range xv n with
    | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh, hn, hr])
    | some r =>
      cases r with
      | empty =>
        obtain ⟨z, hz⟩ := Ty.hType_zeroOf c.structs sizeFuel τ hh
        exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh, hn, hr, hz])
          (Val.zeroOf_fitsIn _ _ _ _ hz)
      | «at» b o =>
        by_cases hw : (st.cellsAt b o n).all MByte.written = true
        · cases hl : st.loadTy c.structs b sizeFuel o τ with
          | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh, hn, hr, hw, hl])
          | some p =>
            obtain ⟨v, m⟩ := p
            exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh, hn, hr, hw, hl])
              (State.loadTy_fitsIn c.structs st b sizeFuel τ o v m hl)
        · exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh, hn, hr, hw])
  · have hh' : Ty.hType c.structs sizeFuel τ = false := by simpa using hh
    obtain ⟨hv, hsz⟩ := hty.resolve_left hh
    obtain ⟨n, hn, hn0⟩ : ∃ n, H.sizeOf c.structs sizeFuel τ = some n ∧ n ≠ 0 := by
      cases hs' : H.sizeOf c.structs sizeFuel τ with
      | none => simp [hs'] at hsz
      | some n => exact ⟨n, rfl, by simpa [hs'] using hsz⟩
    cases hr : st.range xv n with
    | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh', hv, hn, hr])
    | some r =>
      cases r with
      | empty => exact absurd hr (range_ne_empty hn0)
      | «at» b o =>
        cases hl : st.loadV c.structs b sizeFuel o τ with
        | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh', hv, hn, hr, hl])
        | some p =>
          obtain ⟨v, m⟩ := p
          exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxv, hsc, hh', hv, hn, hr, hl])
            (State.loadV_fitsIn c.structs st b sizeFuel τ o v m hl)

/-! ## Enums (E1) -/

/-- An operand declared at an enum is a variable whose value is a variant of the enum: its tag and its fields. -/
theorem enum_operand {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {a : Operand} {name : String}
    (h : opTy f.decls a = some (.enum name)) (hx : OperandOk f structs env a) :
    ∃ tb vs t fs tys, H.evalOp env a = some (.agg [.int tb t, .agg fs]) ∧ enumEntry structs name = some (tb, vs) ∧
      t < 2 ^ tb ∧ structs.lookup (variantName name t) = some tys ∧ Val.fitsEach structs fs tys = true := by
  cases a with
  | imm b v => simp [opTy] at h
  | var x =>
    obtain ⟨val, hval, hfit⟩ := hx
    obtain ⟨tb, vs, t, fs, tys, he, -, htb, rfl, hl, hf⟩ := Val.fitsIn_enum_inv (hfit x _ rfl (decl_of_lookup h))
    exact ⟨tb, vs, t, fs, tys, hval, he, htb, hl, hf⟩

/-- An operand declared at a pointer, an object reference or a word (an immediate that fits a word) evaluates to a
    scalar that fits each of them. -/
theorem ref_operand {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {o : Operand}
    (h : (opTy f.decls o).any refDst = true) (hi : immOk o = true) (hx : OperandOk f structs env o) :
    ∃ x, H.evalOp env o = some x ∧ x.isScalar = true ∧ ∀ τ, refDst τ = true → x.fitsIn structs τ = true := by
  cases o with
  | imm b v =>
    simp only [opTy, Option.any_some, refDst, beq_iff_eq] at h
    subst h
    simp only [immOk, decide_eq_true_eq] at hi
    exact ⟨_, rfl, rfl, fun τ hτ => refDst_int hτ hi⟩
  | var x =>
    obtain ⟨val, hval, hfit⟩ := hx
    cases hl : f.decls.lookup x with
    | none => simp [opTy, hl] at h
    | some T =>
      simp only [opTy, hl, Option.any_some] at h
      have hf := hfit x T rfl (decl_of_lookup hl)
      cases val with
      | int b v =>
        obtain ⟨rfl, hv⟩ : b = 256 ∧ v < 2 ^ 256 := by cases T <;> simp_all [refDst, Val.fitsIn]
        exact ⟨_, hval, rfl, fun τ hτ => refDst_int hτ hv⟩
      | ptr b o =>
        have ho : o < 2 ^ 256 := by cases T <;> simp_all [refDst, Val.fitsIn]
        exact ⟨_, hval, rfl, fun τ hτ => refDst_ptr hτ b ho⟩
      | cref _ _ _ => cases T <;> simp_all [refDst, Val.fitsIn]
      | agg fs =>
        have hne : ∀ n, T ≠ .enum n := by
          rintro n rfl
          simp [refDst] at h
        rw [Val.fitsIn_agg_of_ne_enum hne] at hf
        cases T <;> simp_all [refDst, Ty.fieldTys]

/-- The tag `enum.get_tag` reads fits the width of the tags. -/
theorem enumTagAt_lt {st : H.State} {tb n : Nat} {x : H.Val} {t : Nat} (h : st.enumTagAt tb n x = some t) :
    t < 2 ^ tb := by
  unfold State.enumTagAt at h
  cases hr : st.range x 32 with
  | none => simp [hr] at h
  | some r =>
    cases r with
    | empty => simp [hr] at h
    | «at» b o =>
      simp only [hr] at h
      split at h
      · cases hl : st.load b o (.int tb) with
        | none => simp [hl] at h
        | some v =>
          cases v with
          | int bits t' =>
            simp only [hl] at h
            split at h
            · cases h
              have hfit := State.load_fits st (Or.inl ⟨tb, rfl⟩) hl
              simp only [Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
              exact hfit.2
            · cases h
          | ptr _ _ | agg _ | cref _ _ _ => simp [hl] at h
      · cases h

theorem dead_enumMake {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {name : String} {variant : Nat} {args : List AggArg}
    (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .enumMake name variant args)
    (h : enumMakeOk c.structs f.decls τ name variant args = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold enumMakeOk at h
  cases he : enumEntry c.structs name with
  | none => simp [he] at h
  | some e =>
    obtain ⟨tb, vs⟩ := e
    cases hl : c.structs.lookup (variantName name variant) with
    | none => simp [he, hl] at h
    | some tys =>
      simp only [he, hl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hτ, ⟨⟨hv, htb⟩, hlen⟩, hall⟩ := h
      subst hτ
      obtain ⟨vals, hvals, hfit⟩ := aggArgs_eval (c := c) (f := f) (env := env) hlen hall (fun o ho => by
        apply hx
        simp only [hinst, H.HInst.args, H.HInst.skel, Inst.args]
        exact ho)
      have hfi := Val.fitsIn_enum_of he hv htb hl hfit
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hvals, enumTagBits, he, hfi]) hfi

theorem dead_enumTag {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {a : Operand} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .enumTag a)
    (h : enumTagOk c.structs f.decls τ a = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold enumTagOk at h
  split at h
  · next name hop =>
    obtain ⟨tb, vs, t, fs, tys, hval, he, htb, -, -⟩ :=
      enum_operand hop (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    simp only [he, Option.any_some, decide_eq_true_eq] at h
    subst h
    exact DeadAt.ok1 (v := H.Val.int tb t) hd (by rw [hinst]; simp [H.stepInst, hval, Val.enumParts])
      (by simp [Val.fitsIn, htb])
  · cases h

theorem dead_enumIsVariant {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {a : Operand} {variant : Nat} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .enumIsVariant a variant) (h : enumIsVariantOk f.decls τ a = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold enumIsVariantOk at h
  split at h
  · next name hop =>
    obtain ⟨tb, vs, t, fs, tys, hval, -, -, -, -⟩ :=
      enum_operand hop (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    simp only [decide_eq_true_eq] at h
    subst h
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hval, Val.enumParts]) (fits_i1 c.structs (t == variant))
  · cases h

theorem dead_enumExtract {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {a : Operand} {variant k : Nat} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .enumExtract a variant k) (h : enumExtractOk c.structs f.decls τ a variant k = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold enumExtractOk at h
  split at h
  · next name hop =>
    obtain ⟨tb, vs, t, fs, tys, hval, -, -, hl, hf⟩ :=
      enum_operand hop (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    by_cases htv : t = variant
    · subst htv
      simp only [hl, decide_eq_true_eq] at h
      obtain ⟨v, hv, hvf⟩ := fitsEach_get hf h
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hval, Val.enumParts, hv]) hvf
    · exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, hval, Val.enumParts, htv])
  · cases h

theorem dead_enumProj {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {name : String} {obj : Operand} {variant k : Nat} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .enumProj name obj variant k) (h : enumProjOk c.structs f.decls τ name obj variant k = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [enumProjOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hτ⟩, hoff⟩ := h
  obtain ⟨off, hoff⟩ := Option.isSome_iff_exists.mp hoff
  obtain ⟨bv, hbv, hbsc⟩ := obj_operand hb (hx obj (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  cases bv with
  | agg fs => simp [H.Val.isScalar] at hbsc
  | cref _ g pth => simp [H.Val.isScalar] at hbsc
  | ptr blk o =>
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hoff, hbv])
      (refDst_ptr hτ blk (Nat.mod_lt (o + off) (by positivity)))
  | int n v =>
    exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hoff, hbv])
      (refDst_int hτ (Nat.mod_lt (v + off) (by positivity)))

theorem dead_enumAssertRef {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {name : String} {obj : Operand} {variant : Nat} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .enumAssertVariantRef name obj variant)
    (h : enumAssertRefOk c.structs f.decls τ name obj = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [enumAssertRefOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hi⟩, hτ⟩, he⟩ := h
  obtain ⟨⟨tb, vs⟩, he⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨x, hxv, hxs, hxf⟩ :=
    ref_operand hr hi (hx obj (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  cases ht : st.enumTagAt tb vs.length x with
  | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, he, hxv, hxs, ht])
  | some t =>
    by_cases htv : t = variant
    · subst htv
      exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, he, hxv, hxs, ht]) (hxf τ hτ)
    · exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, he, hxv, hxs, ht, htv])

theorem dead_enumGetTag {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State}
    {s : HStmt} {d : Nat} {τ : Ty} {name : String} {obj : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .enumGetTag name obj) (h : enumGetTagOk c.structs f.decls τ name obj = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [enumGetTagOk, Bool.and_eq_true] at h
  obtain ⟨hb, he⟩ := h
  cases he' : enumEntry c.structs name with
  | none => simp [he'] at he
  | some e =>
    obtain ⟨tb, vs⟩ := e
    simp only [he', Option.any_some, decide_eq_true_eq] at he
    subst he
    obtain ⟨x, hxv, hxs⟩ := obj_operand hb (hx obj (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    cases ht : st.enumTagAt tb vs.length x with
    | none => exact DeadAt.ub (by rw [hinst]; simp [H.stepInst, he', hxv, hxs, ht])
    | some t =>
      exact DeadAt.ok1 (v := H.Val.int tb t) hd (by rw [hinst]; simp [H.stepInst, he', hxv, hxs, ht])
        (by simp [Val.fitsIn, enumTagAt_lt ht])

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
  · next d τ baseTy base idxs hd hinst => exact dead_objProj hd hinst h hx
  · next d τ baseTy base idx hd hinst => exact dead_objIndex hd hinst h hx
  · next d τ ty obj hd hinst => exact dead_objLoad hd hinst h hx
  · next d τ name variant args hd hinst => exact dead_enumMake hd hinst h hx
  · next d τ a hd hinst => exact dead_enumTag hd hinst h hx
  · next d τ a variant hd hinst => exact dead_enumIsVariant hd hinst h hx
  · next d τ a variant k hd hinst => exact dead_enumExtract hd hinst h hx
  · next d τ name obj variant k hd hinst => exact dead_enumProj hd hinst h hx
  · next d τ name obj variant hd hinst => exact dead_enumAssertRef hd hinst h hx
  · next d τ name obj hd hinst => exact dead_enumGetTag hd hinst h hx
  · next d τ a hd hinst => exact dead_bswap hd hinst h hx
  · cases h

end Fe.Sonatina.Cfg.AdceH
