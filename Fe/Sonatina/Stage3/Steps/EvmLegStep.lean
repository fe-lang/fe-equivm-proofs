import Fe.Sonatina.Stage3.Steps.EvmLegRel

/-!
# EVM legalization, core tier: one statement (`s3/s7a`)

A statement the pass leaves in place runs, on the output's environment, as the input does on its own:
`legalStmt ρ s` is `s` with its operands renamed and its types widened, the operands that agree
(`evalOp e' (wop ρ o) = evalOp e o`), and the types it names (`mload`, `mstore`, `cast`: a pointer
whatever it points to; `gep`: `gepOffset` and `sizeOf` do not see a width) read through no width.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The output's context against the input's: the same symbols (the struct tables are related by
    `tyIn` and `gepIn` where the function's types are). -/
structure CtxRel (c' c : H.Ctx) : Prop where
  symbol : c'.symbol = c.symbol

/-- The instructions whose types the pass widens. -/
def special : HInst → Prop
  | .base (.alloca _) | .base (.mload ..) | .base (.mstore ..) | .base (.cast ..) | .gep .. => True
  | _ => False

theorem legalize_eq_mapOps {g : Operand → Operand} {i : HInst} (h : ¬ special i) :
    i.legalize g = i.mapOps g := by
  cases i with
  | base j => cases j <;> simp_all [special, HInst.legalize]
  | _ => simp_all [special, HInst.legalize]

theorem legalize_eq_alloca {g : Operand → Operand} {i : HInst} {ty' : Ty}
    (h : i.legalize g = .base (.alloca ty')) : ∃ ty, i = .base (.alloca ty) ∧ ty' = legalTy ty := by
  by_cases hs : special i
  · cases i with
    | base j =>
      cases j <;> simp_all [special, HInst.legalize]
    | _ => simp_all [special, HInst.legalize]
  · rw [legalize_eq_mapOps hs] at h
    exact ⟨ty', HInst.mapOps_eq_alloca h, by
      rw [HInst.mapOps_eq_alloca h] at hs; simp [special] at hs⟩

theorem legalize_eq_malloc {g : Operand → Operand} {i : HInst} {a' : Operand}
    (h : i.legalize g = .base (.malloc a')) : ∃ a, i = .base (.malloc a) ∧ a' = g a := by
  by_cases hs : special i
  · cases i with
    | base j => cases j <;> simp_all [special, HInst.legalize]
    | _ => simp_all [special, HInst.legalize]
  · rw [legalize_eq_mapOps hs] at h
    exact HInst.mapOps_eq_malloc h

/-- The types a memory access or a cast names are not narrow integers. -/
def embOk : HInst → Bool
  | .base (.mload _ ty) | .base (.mstore _ _ ty) | .base (.cast _ _ ty) => !narrowTy ty
  | _ => true

theorem load_ptr (st : H.State) (b o : Nat) (t t' : Ty) :
    st.load b o (.ptr t) = st.load b o (.ptr t') := by
  simp only [H.State.load]
  rcases hf : fragsOf (st.cellsAt b o 32) with _ | ⟨b', o'⟩ <;> simp

theorem castVal_ptr (st : H.State) (op : CastOp) (x : H.Val) (t t' : Ty) :
    H.castVal st op x (.ptr t) = H.castVal st op x (.ptr t') := by
  cases op <;> cases x <;> simp [H.castVal, Ty.value, Ty.bits]

theorem fits_ptr (v : H.Val) (t t' : Ty) : v.fits (.ptr t) = v.fits (.ptr t') := by
  cases v <;> rfl

theorem legalTy_cases {ty : Ty} (h : narrowTy ty = false) :
    legalTy ty = ty ∨ (∃ t, ty = .ptr t ∧ legalTy ty = .ptr (legalTy t)) ∨ ∃ e n, ty = .array e n := by
  cases ty with
  | int n => left; simp only [narrowTy] at h; simp [legalTy, wbits, h]
  | ptr t => right; left; exact ⟨t, rfl, rfl⟩
  | array e n => right; right; exact ⟨e, n, rfl⟩
  | _ => left; rfl

theorem stepInst_tbl {c' c : H.Ctx} (hsym : c'.symbol = c.symbol) {I : ExecutionEnv} {e : HEnv}
    {st : H.State} {i : HInst} (h : tblFree i = true) :
    H.stepInst c' I e st i = H.stepInst c I e st i := by
  cases i with
  | base j =>
    cases j with
    | mload a ty =>
      simp only [tblFree] at h
      simp [H.stepInst, h]
    | mstore a v ty =>
      simp only [tblFree] at h
      simp [H.stepInst, h]
    | symAddr s => simp [H.stepInst, hsym]
    | symSize s => simp [H.stepInst, hsym]
    | _ => simp [H.stepInst]
  | gep _ _ _ => simp [tblFree] at h
  | aggMake _ _ => simp [tblFree] at h
  | enumMake _ _ _ => simp [tblFree] at h
  | enumTag _ => simp [H.stepInst]
  | enumIsVariant _ _ => simp [H.stepInst]
  | enumAssertVariant _ _ => simp [H.stepInst]
  | enumExtract _ _ _ => simp [H.stepInst]
  | enumGetTag _ _ => simp [tblFree] at h
  | enumAssertVariantRef _ _ _ => simp [tblFree] at h
  | enumProj _ _ _ _ => simp [tblFree] at h
  | mloadBytes _ _ => simp [H.stepInst]
  | truncNuw _ _ => simp [H.stepInst]
  | extractConst _ _ => simp [H.stepInst]
  | divOvf _ _ _ => simp [H.stepInst]
  | bswap _ => simp [H.stepInst]
  | objAlloc _ => simp [tblFree] at h
  | objProj _ _ _ => simp [tblFree] at h
  | objIndex _ _ _ => simp [tblFree] at h
  | objLoad _ _ => simp [tblFree] at h
  | objStore _ _ _ => simp [tblFree] at h
  | objStoreV _ _ _ => simp [tblFree] at h
  | objMaterializeStack _ _ => simp [tblFree] at h
  | constRef _ _ => simp [tblFree] at h
  | constProj _ _ _ => simp [tblFree] at h
  | constIndex _ _ _ => simp [tblFree] at h
  | constLoad _ _ => simp [tblFree] at h

theorem stepInst_legalize (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    (g : Operand → Operand) (i : HInst) (hemb : embOk i = true) (hcf : tblFree i = true) :
    H.stepInst c I e st (i.legalize g) = H.stepInst c I e st (i.mapOps g) := by
  cases i with
  | base j =>
    cases j with
    | alloca ty => simp [HInst.legalize, HInst.mapOps, Inst.mapOps, H.stepInst]
    | mload a ty =>
      simp only [embOk, Bool.not_eq_true'] at hemb
      simp only [tblFree] at hcf
      rcases legalTy_cases hemb with h | ⟨t, rfl, h⟩ | ⟨e, n, rfl⟩
      · simp [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
      · simp only [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
        simp [H.stepInst, Ty.value, load_ptr _ _ _ (legalTy t) t]
      · simp [Ty.value] at hcf
    | mstore a v ty =>
      simp only [embOk, Bool.not_eq_true'] at hemb
      simp only [tblFree] at hcf
      rcases legalTy_cases hemb with h | ⟨t, rfl, h⟩ | ⟨e, n, rfl⟩
      · simp [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
      · simp only [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
        simp [H.stepInst, Ty.value, fits_ptr _ (legalTy t) t]
      · simp [Ty.value] at hcf
    | cast op a ty =>
      simp only [embOk, Bool.not_eq_true'] at hemb
      rcases legalTy_cases hemb with h | ⟨t, rfl, h⟩ | ⟨e, n, rfl⟩
      · simp [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
      · simp only [HInst.legalize, HInst.mapOps, Inst.mapOps, h]
        simp [H.stepInst, castVal_ptr _ _ _ (legalTy t) t]
      · simp [HInst.legalize, HInst.mapOps, Inst.mapOps, legalTy_array, H.stepInst, H.castVal, Ty.value]
    | _ => simp [HInst.legalize]
  | gep ty b idxs => simp [tblFree] at hcf
  | _ => simp [HInst.legalize]

theorem narrowTy_legalTy (τ : Ty) : narrowTy (legalTy τ) = false := by
  cases τ with
  | array e n => simp [legalTy_array, narrowTy]
  | int n =>
    by_cases h : narrow n = true
    · simp only [legalTy, narrowTy, wbits, h, ite_true]; decide
    · have h' : narrow n = false := by simpa using h
      simp only [legalTy, narrowTy, wbits, h', Bool.false_eq_true, ite_false]
  | _ => rfl

theorem mem_decls_of_lookup {D : List (Nat × Ty)} {x : Nat} {τ : Ty} (h : D.lookup x = some τ) :
    x ∈ D.map (·.1) := List.mem_map.mpr ⟨(x, τ), Steps.mem_of_lookup h, rfl⟩

/-- An operand whose declared type the pass keeps the values of evaluates, in the output, as in
    the input. -/
theorem evalOp_plain {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand}
    (hp : plainOp structs D o = true) : evalOp e' (wop ρ o) = evalOp e o := by
  cases o with
  | var x =>
    simp only [plainOp, Option.any_eq_true, plainTyB, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hp
    obtain ⟨τ, hτ, hn, hs⟩ := hp
    obtain ⟨h1, h2⟩ := hE x (mem_decls_of_lookup hτ)
    simp only [wop, H.evalOp, h1]
    cases hx : e[x]? with
    | none => rfl
    | some v =>
      obtain ⟨τ', hτ', hf⟩ := h2 v hx
      rw [hτ] at hτ'
      obtain rfl := Option.some.inj hτ'
      simp [norm_eq_of_plain hf ⟨hn, fun hv => by simpa [hv] using hs⟩]
  | imm n c =>
    simp only [plainOp, Bool.not_eq_true'] at hp
    simp [wop, H.evalOp, wbits, hp]

/-- Any scalar operand evaluates, in the output, to the widening of the input's. -/
theorem evalOp_wide {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand}
    (hv : valOp D o = true) : evalOp e' (wop ρ o) = (evalOp e o).map norm := by
  cases o with
  | var x =>
    simp only [valOp, opTy, Bool.and_eq_true, Option.any_eq_true] at hv
    obtain ⟨-, τ, hτ, -⟩ := hv
    obtain ⟨h1, -⟩ := hE x (mem_decls_of_lookup hτ)
    simp [wop, H.evalOp, h1]
  | imm n c => simp [wop, H.evalOp, norm]

/-- The output's operand is the input's widened, for an operand that has a type. -/
theorem evalOp_wide_ty {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {o : Operand}
    (hty : (opTy D o).isSome = true) : evalOp e' (wop ρ o) = (evalOp e o).map norm := by
  cases o with
  | var x =>
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hty
    obtain ⟨h1, -⟩ := hE x (mem_decls_of_lookup hτ)
    simp [wop, H.evalOp, h1]
  | imm n c => simp [wop, H.evalOp, norm]

theorem legalize_eq_objAlloc {g : Operand → Operand} {i : HInst} {ty : Ty}
    (h : i.legalize g = .objAlloc ty) : ∃ ty', i = .objAlloc ty' := by
  cases i with
  | base j => cases j <;> simp [HInst.legalize, HInst.mapOps, Inst.mapOps] at h
  | objAlloc ty' => exact ⟨ty', rfl⟩
  | _ => simp [HInst.legalize, HInst.mapOps] at h

theorem legalize_eq_objStoreV {g : Operand → Operand} {i : HInst} {ty : Ty} {o v : Operand}
    (h : i.legalize g = .objStoreV ty o v) : ∃ ty' o' v', i = .objStoreV ty' o' v' := by
  cases i with
  | base i => cases i <;> simp [HInst.legalize, HInst.mapOps, Inst.mapOps] at h
  | objStoreV ty' o' v' => exact ⟨ty', o', v', rfl⟩
  | _ => simp [HInst.legalize, HInst.mapOps] at h

/-- A statement the pass leaves in place runs in the output as in the input, given that `stepInst`
    agrees and a `malloc`'s size does. -/
theorem hstep_inplace {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv} {e' e : HEnv}
    {st : H.State} {ρ : Nat → Nat} {s : HStmt} {r : SRes H.Val H.State H.Outcome}
    (hno : ∀ ty, s.inst ≠ .objAlloc ty) (hnos : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (hEq : H.stepInst c' I e' st (legalStmt ρ s).inst = H.stepInst c I e st s.inst)
    (hmal : ∀ a, s.inst = .base (.malloc a) → evalOp e' (wop ρ a) = evalOp e a)
    (hal : ∀ ty, s.inst = .base (.alloca ty) → tyIn c'.structs c.structs sizeFuel ty = true)
    (h : HStep c' I e' st (legalStmt ρ s) r) : HStep c I e st s r := by
  have hi : (legalStmt ρ s).inst = s.inst.legalize (wop ρ) := rfl
  cases h with
  | ok h => rw [hEq] at h; exact HStep.ok h
  | exit h => rw [hEq] at h; exact HStep.exit h
  | ub h => rw [hEq] at h; exact HStep.ub h
  | alloca hs hn ha hf =>
    obtain ⟨ty, hsi, rfl⟩ := legalize_eq_alloca (hi ▸ hs)
    rw [(sizeOf_widen sizeFuel ty (hal ty hsi)).1] at hn
    exact HStep.alloca hsi hn ha hf
  | malloc hs hv hsc hbud ha hf =>
    obtain ⟨a, hsi, rfl⟩ := legalize_eq_malloc (hi ▸ hs)
    exact HStep.malloc hsi ((hmal a hsi) ▸ hv) hsc hbud ha hf
  | exhausted hs hv hsc hbud =>
    obtain ⟨a, hsi, rfl⟩ := legalize_eq_malloc (hi ▸ hs)
    exact HStep.exhausted hsi ((hmal a hsi) ▸ hv) hsc hbud
  | objAlloc hs =>
    obtain ⟨ty', hsi⟩ := legalize_eq_objAlloc (hi ▸ hs)
    exact absurd hsi (hno ty')
  | objStoreEnum hs =>
    obtain ⟨ty', o', v', hsi⟩ := legalize_eq_objStoreV (hi ▸ hs)
    exact absurd hsi (hnos ty' o' v')

/-- The agreement of `stepInst` for a statement whose operands the output has as the input's, and
    that reads nothing of the context. -/
theorem stepInst_eq_plain {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv} {e' e : HEnv}
    {st : H.State} {ρ : Nat → Nat} {s : HStmt} (hemb : embOk s.inst = true)
    (hcf : tblFree s.inst = true) (hag : ∀ o ∈ s.inst.ops, evalOp e' (wop ρ o) = evalOp e o) :
    H.stepInst c' I e' st (legalStmt ρ s).inst = H.stepInst c I e st s.inst := by
  show H.stepInst c' I e' st (s.inst.legalize (wop ρ)) = _
  rw [stepInst_legalize _ _ _ _ _ _ hemb hcf, stepInst_mapOps c' I st (wop ρ) s.inst hag,
    stepInst_tbl hcc.symbol hcf]

theorem mapM_map_norm {g : Operand → Operand} {e' e : HEnv} :
    ∀ (idxs : List Operand), (∀ o ∈ idxs, evalOp e' (g o) = (evalOp e o).map norm) →
      (idxs.map g).mapM (evalOp e') = (idxs.mapM (evalOp e)).map (List.map norm)
  | [], _ => rfl
  | o :: idxs, h => by
    simp only [List.map_cons, List.mapM_cons, h o (List.mem_cons_self ..)]
    rw [mapM_map_norm idxs (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    cases evalOp e o <;> cases idxs.mapM (evalOp e) <;> rfl

theorem gepOffset_norm (structs : List (String × List Ty)) (w : H.Val → Nat) (hw : ∀ v, w (norm v) = w v)
    (idxs : List H.Val) : ∀ t : Ty, H.gepOffset structs w t (idxs.map norm) = H.gepOffset structs w t idxs := by
  induction idxs with
  | nil => intro t; simp [H.gepOffset]
  | cons i rest ih =>
    intro t
    cases t <;> simp [H.gepOffset, hw, ih]

/-- A `gep` with narrow indices: they are read by their words. -/
theorem stepInst_gep_wide {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv} {e' e : HEnv}
    {st : H.State} {ρ : Nat → Nat} {ty : Ty} {b : Operand} {idxs : List Operand}
    (hb : evalOp e' (wop ρ b) = evalOp e b)
    (hi : ∀ o ∈ idxs, evalOp e' (wop ρ o) = (evalOp e o).map norm)
    (hgi : gepIn c'.structs c.structs ty idxs = true) :
    H.stepInst c' I e' st (.gep (legalTy ty) (wop ρ b) (idxs.map (wop ρ))) =
      H.stepInst c I e st (.gep ty b idxs) := by
  have hm := mapM_map_norm idxs hi
  simp only [H.stepInst, hb, hm]
  cases evalOp e b with
  | none => simp
  | some bv =>
    cases hiv : idxs.mapM (evalOp e) with
    | none => simp
    | some is =>
      simp only [Option.map_some, List.all_map, Function.comp_def, norm_isScalar,
        gepOffset_norm c'.structs st.word (norm_stWord st) is,
        gepOffset_widen st.word (fun _ _ => rfl) e idxs ty is hiv hgi]
      cases ty <;> simp [legalTy, legalTy_array]
      repeat' split
      all_goals simp_all

end Fe.Sonatina.Stage3.Place.EvmLeg
