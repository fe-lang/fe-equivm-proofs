import Fe.Sonatina.Stage3.Steps.ConstDataRef
import Fe.Sonatina.Stage3.Steps.ConstDataTy

/-!
# The scalar load window (`s3/constdata`, `S3`)

`const.load` of an integer becomes `alloca i256; evm_code_copy p a 32; mload p iN`: `stepLoadScalar_spec` reads the accepted step,
`scalar_sim` is its simulation: the input loads the leaf; the output copies its word from the code and loads it back.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

theorem stepLoadScalar_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadScalar fx st d ty o bo = .ok (st', rest)) :
    ∃ (bits p d' : Nat) (a : Operand) (st1 : St) (exp : Lin), ty = .int bits ∧ widths.contains bits = true ∧ o.ty = ty ∧
      o.exp = .ok exp ∧
      bo = ⟨[(p, .ptr (.int 256))], .base (.alloca (.int 256))⟩ ::
        ⟨[], .base (.evm .codeCopy [.var p, a, .imm 256 32])⟩ :: ⟨[(d', ty)], .base (.mload (.var p) ty)⟩ :: rest ∧
      st.claim d [p, d'] = some st1 ∧ fx.fresh p = true ∧ fx.fresh d' = true ∧ linOf st.lin a = exp ∧ st.newKey d = true ∧
      st' = { st1 with sub := (d, .var d') :: st1.sub, scratch := (p, 2) :: st1.scratch } := by
  unfold stepLoadScalar at h
  cases ty with
  | int bits =>
    simp only at h
    split at h
    · cases h
    · next hc =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false'] at hc
      cases hexp : o.exp with
      | error err => rw [hexp] at h; cases h
      | ok exp =>
        rw [hexp] at h
        split at h
        · next p p' a d' ty' p'' ty'' rest' =>
          split at h
          · next st1 hcl =>
            change (if _ then _ else _) = _ at h
            split at h
            · next hcond =>
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hty'⟩, hty''⟩, hfp⟩, hfd⟩, hlin⟩, hnk⟩ := hcond
              subst hp1 hp2 hty' hty''
              exact ⟨bits, p, d', a, st1, exp, rfl, by simpa using hc.1, not_not.mp hc.2, rfl, rfl, hcl, hfp, hfd, hlin, hnk, rfl⟩
            · cases h
          · cases h
        · cases h
  | _ => simp at h


theorem St.claim_eq {st st1 : St} {key : Nat} {xs : List Nat} (h : st.claim key xs = some st1) :
    st1 = { st with owned := xs.map (·, key) ++ st.owned } ∧ distinct xs = true ∧ ∀ x ∈ xs, x ∉ st.ids := by
  unfold St.claim at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
    refine ⟨rfl, hc.1, fun x hx hmem => ?_⟩
    have h2 := hc.2 x hx
    simp only [St.isOwned] at h2
    obtain ⟨y, hy⟩ : ∃ y, (x, y) ∈ st.owned := by simpa [St.ids] using hmem
    have h3 := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := fun q : Nat × Nat => q.1) hy)
    rw [h2] at h3
    cases h3
  · cases h

theorem encode_int_leaf {structs : List (String × List Ty)} {f bits : Nat} {init : GInit} {bs : List UInt8}
    (h : encodeConstWords structs f (.int bits) init = some bs) :
    ∃ n, init = .int n ∧ widths.contains bits = true ∧ intFits bits n = true ∧ bs = (wordBytes (wrap bits n)).toList := by
  cases init with
  | int n =>
    simp only [encodeConstWords] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true] at hc
      exact ⟨n, rfl, hc.1, hc.2, h.symm⟩
    · cases h
  | array _ => cases f <;> simp [encodeConstWords] at h
  | struct _ => cases f <;> simp [encodeConstWords] at h

theorem ginitToVal_int {structs : List (String × List Ty)} {f bits : Nat} {n : Int} (hw : widths.contains bits = true)
    (hf : intFits bits n = true) : ginitToVal structs f (.int bits) (.int n) = some (.int bits (wrap bits n)) := by
  simp [ginitToVal, List.contains_iff_mem.mp hw, hf]

theorem wordBytes_word (x : Nat) : (uInt256OfByteArray (wordBytes x)).toNat = x % 2 ^ 256 := by
  unfold wordBytes
  rw [Reasoning.Theory.uInt256OfByteArray_toByteArray]
  show x % UInt256.size = x % 2 ^ 256
  rfl


/-! ## The input's load -/

theorem stepInst_constLoad_oob {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {x : Nat} {ty : Ty} {g : String}
    {P : List Nat} {gl : HGlobal} (hx : e[x]? = some (.cref ty g P)) (hcd : Ty.constData c.structs sizeFuel ty = true)
    (hgl : c.global? g = some gl) (hp : evalConstPath c.structs gl.ty gl.init P = .oob) :
    H.stepInst c I e σ (.constLoad ty (.var x)) = .ub := by
  simp [H.stepInst, H.evalOp, hx, hcd, hgl, hp]

theorem stepInst_constLoad_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {x : Nat} {ty : Ty} {g : String}
    {P : List Nat} {gl : HGlobal} {init : GInit} {v : H.Val} (hx : e[x]? = some (.cref ty g P))
    (hcd : Ty.constData c.structs sizeFuel ty = true) (hgl : c.global? g = some gl)
    (hp : evalConstPath c.structs gl.ty gl.init P = .ok ty init) (hv : ginitToVal c.structs sizeFuel ty init = some v) :
    H.stepInst c I e σ (.constLoad ty (.var x)) = .ok [v] σ := by
  simp [H.stepInst, H.evalOp, hx, hcd, hgl, hp, hv]

theorem constData_int {structs : List (String × List Ty)} {bits : Nat} (h : widths.contains bits = true) :
    Ty.constData structs sizeFuel (.int bits) = true := by
  simp [Ty.constData, List.contains_iff_mem.mp h]

theorem wrap_lt_pow (bits : Nat) (n : Int) : wrap bits n < 2 ^ bits := AdceH.wrap_lt bits n

theorem bits_le_256 {bits : Nat} (h : widths.contains bits = true) : bits ≤ 256 := by
  have := List.contains_iff_mem.mp h
  simp [widths] at this
  omega


section scalar

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {S st st' : St}

/-- The operand of the copy is an integer word of the address of the reference. -/
theorem scalar_addr {a : Operand} {exp : Lin} {o : COrigin} {x : Nat} {e' : HEnv} {ρ : InjW} {e : HEnv} {σ' σ : H.State}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hS : S.org.lookup x = some o) (hexp : o.exp = .ok exp)
    (hlin : linOf st.lin a = exp) {v : H.Val} (hv : H.evalOp e' a = some v) :
    ∃ y n, a = .var y ∧ ((st.lin.lookup y).isSome = true ∨ y ∈ fx.refParams) ∧ v = .int 256 n ∧
      n = exp.val S'.ctx e' := by
  have hst : (linOf st.lin a).stable fx.refParams = true := by
    rw [hlin]; exact hok.final.expStable x o exp hS hexp
  cases a with
  | var y =>
    have hy := linOf_stable_var hinv.lin.stable y hst
    obtain ⟨n, hn, hval⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh hinv.lin.params hy hv
    exact ⟨y, n, rfl, hy, hn, by rw [hval, hlin]⟩
  | imm bb n0 =>
    exfalso
    obtain ⟨st₀, hst₀⟩ := hok.final.expOf x o hS
    have hdyn := hok.final.noDyn x o hS
    rw [hdyn] at hst₀
    rw [hexp] at hst₀
    rcases expLin_static hst₀.symm with ⟨g, b, -, -, hl⟩ | ⟨p, -, hl⟩
    · rw [hl] at hlin
      simp [linOf] at hlin
    · rw [hl] at hlin
      simp [linOf] at hlin


/-- The address operand of the copy is a variable: a form of this computation or a reference parameter. -/
theorem scalar_shape {a : Operand} {exp : Lin} {o : COrigin} {x : Nat} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hS : S.org.lookup x = some o) (hexp : o.exp = .ok exp)
    (hlin : linOf st.lin a = exp) :
    ∃ y, a = .var y ∧ ((st.lin.lookup y).isSome = true ∨ y ∈ fx.refParams) := by
  have hst : (linOf st.lin a).stable fx.refParams = true := by
    rw [hlin]; exact hok.final.expStable x o exp hS hexp
  cases a with
  | var y => exact ⟨y, rfl, linOf_stable_var hinv.lin.stable y hst⟩
  | imm bb n0 =>
    exfalso
    obtain ⟨st₀, hst₀⟩ := hok.final.expOf x o hS
    have hdyn := hok.final.noDyn x o hS
    rw [hdyn] at hst₀
    rw [hexp] at hst₀
    rcases expLin_static hst₀.symm with ⟨g, b, -, -, hl⟩ | ⟨p, -, hl⟩
    · rw [hl] at hlin
      simp [linOf] at hlin
    · rw [hl] at hlin
      simp [linOf] at hlin

/-- The scalar load window against the input's `const.load` of the leaf. -/
theorem scalar_sim {x d bits : Nat} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : stepLoadScalar fx st d (.int bits) o bo = .ok (st', rest))
    (hox : originOf st (.var x) = some o) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx) (hcode : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail)
    (hv : ∃ v, e[x]? = some v) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, .int bits)], .constLoad (.int bits) (.var x)⟩ ρ rest o' := by
  obtain ⟨bits', p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, hcl, hfp, hfd, hlin, hnk, hst'⟩ := stepLoadScalar_spec hspec
  have hb : bits = bits' := by injection hty
  subst hb
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst' hbo
  have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup hox)
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g, P, hvv, hroot, hrel⟩ := hinv.org x o hS v hxv
  rw [hoty] at hvv hrel
  subst hvv
  have hrel' := hrel exp hexp
  obtain ⟨hlt, gl, hgl, hres⟩ := hrel'
  have hcd : Ty.constData c.structs sizeFuel (.int bits) = true := constData_int hw
  cases hpath : evalConstPath c.structs gl.ty gl.init P with
  | oob => exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpath)⟩
  | invalid => rw [hpath] at hres; exact hres.elim
  | ok ty' init' =>
    rw [hpath] at hres
    obtain ⟨hty', blob, hblob, off, N, rel, bs, leaf, hsym, hoff, hbs, hsz, hleaf, hrelN, haddr, hbytes⟩ := hres
    subst hty'
    obtain ⟨n, rfl, hw', hf, rfl⟩ := encode_int_leaf hleaf
    have hval := ginitToVal_int (structs := c.structs) (f := sizeFuel) hw' hf
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpath hval
    obtain ⟨code, tail, hgr, hI⟩ := hcode
    obtain ⟨y, hay, hy⟩ := scalar_shape hinv hok hS hexp hlin
    subst hay
    have hpy : p ≠ y := by
      rcases hy with hk | hp
      · intro hpy
        subst hpy
        exact hnew p (by simp) (hok.linOwned p hk)
      · intro hpy
        subst hpy
        have := hok.final.paramsFresh p hp
        rw [hfp] at this
        cases this
    have hpa : p ∉ (Operand.var y).ids := by simpa [Operand.ids] using hpy
    obtain ⟨v₀, addr, fresh, hev, hsc, hfl, hadr, hout⟩ :=
      s3_run (c := S'.ctx) (I := I) (C := C') (by simpa [H.Ty.value] using hw) hpa h
    obtain ⟨n_a, hv₀, hna⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh hinv.lin.params hy hev
    rw [hlin] at hna
    subst hv₀
    have hword : (σ'.alloc .alloca 32 addr fresh).word (.int 256 n_a) = n_a := by simp [H.State.word, H.Val.word]
    rw [hword] at hout
    have hlen : (wordBytes (wrap bits n)).toList.length = 32 := by
      rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]; exact wordBytes_size _
    have hrel2 : ConstRel S'.ctx c (.int bits) g P n_a := by rw [hna]; exact hrel exp hexp
    have hrd := constRel_readWithPadding (code := code) (tail := tail) hgr hrel2 hgl hpath hleaf
    rw [hlen, ← hI] at hrd
    have hread : I.code.readWithPadding n_a 32 = wordBytes (wrap bits n) :=
      ByteArray.ext (Array.toList_inj.mp (by rw [Reasoning.Theory.byteArray_toList_eq] at hrd; exact hrd))
    have hwlt : wrap bits n < 2 ^ bits := wrap_lt_pow bits n
    have hwb : (uInt256OfByteArray (I.code.readWithPadding n_a 32)).toNat = wrap bits n := by
      rw [hread, wordBytes_word, Nat.mod_eq_of_lt]
      exact lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) (bits_le_256 hw))
    rw [hwb] at hout
    rcases hout with ⟨-, hrun⟩ | ⟨hge, -⟩
    · refine .inr (.inr ⟨[.int bits (wrap bits n)], σ, e.insert d (.int bits (wrap bits n)), _, ρ, _, .ok hstep, ?_,
        InjW.le_refl ρ, ?_, hrun⟩)
      · exact bindVals_single_fitsIn (by simp [H.Val.fitsIn, hwlt])
      · have hkp : ∀ k, k ∈ st.ids → k ≠ p ∧ k ≠ d' := fun k hk =>
          ⟨fun h => hnew p (by simp) (h ▸ hk), fun h => hnew d' (by simp) (h ▸ hk)⟩
        have hpar : ∀ q ∈ fx.refParams, q ≠ p ∧ q ≠ d' := fun q hq => by
          have := hok.final.paramsFresh q hq
          exact ⟨fun h => (by rw [h, hfp] at this; cases this), fun h => (by rw [h, hfd] at this; cases this)⟩
        refine (Inv.sub_window (N := [p, d']) (key := d) (r := .var d') hinv hok.final ?_ ?_ ?_ ?_ ?_ (InjW.le_refl ρ)
          ?_ ?_).lin_eq rfl
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          exacts [hfp, hfd]
        · intro x hx
          refine hokn.ownedExt (x, d) ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          simp [insert_get, Ne.symm hx.1, Ne.symm hx.2]
        · exact hokn.subExt d (.var d') (by simp [List.lookup])
        · intro v' hv'
          simp [H.evalOp, insert_get] at hv'
          subst hv'
          exact .int
        · obtain ⟨hs1, -, hmap, hpriv⟩ := hinv.rel.alloc_left .alloca 32 addr fresh
          exact hs1.write_unmapped_left hmap hpriv 0 _
        · refine LinInv.of_agree hinv.lin (fun k hk => ?_) (fun q hq => ?_)
          · have := hkp k (hok.linOwned k hk)
            simp [insert_get, Ne.symm this.1, Ne.symm this.2]
          · have := hpar q hq
            simp [insert_get, Ne.symm this.1, Ne.symm this.2]
    · exact absurd hwlt (Nat.not_lt.mpr hge)


/-! ## The deferred aggregate load -/

/-- An accepted aggregate load: deferred to its `obj.store` (it reads nothing of the output) or rebuilt by the `agg.make` tree. -/
inductive AggSpec (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) : St → List HStmt → Prop
  | defer : o.ty = ty → st.newKey d = true → storeOnly fx.f d = true →
      (match o.root with | .global _ => o.dyn.isEmpty | .param _ => true) = true →
      ((staticLeaf fx ty o).isSome = true ∨ ∃ q, o.root = .param q) →
      AggSpec fx st d ty o bo { st with agg := (d, (ty, o)) :: st.agg, loc := if o.dyn.isEmpty then st.loc else d :: st.loc } bo
  | build {linit r st1 bo1} : o.ty = ty → st.newKey d = true → storeOnly fx.f d = false → staticLeaf fx ty o = some linit →
      matchAgg fx d sizeFuel ty linit st bo = .ok (r, st1, bo1) →
      AggSpec fx st d ty o bo { st1 with sub := (d, r) :: st1.sub } bo1

theorem stepLoadAgg_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadAgg fx st d ty o bo = .ok (st', rest)) : AggSpec fx st d ty o bo st' rest := by
  unfold stepLoadAgg at h
  dsimp only at h
  by_cases hc : (o.ty != ty || !st.newKey d) = true
  · rw [if_pos hc] at h
    cases h
  · rw [if_neg hc] at h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, not_not] at hc
    have hnk : st.newKey d = true := by simpa using hc.2
    by_cases hso : storeOnly fx.f d = true
    · rw [if_pos hso] at h
      rcases hr : o.root with g | q
      · simp only [hr] at h
        split at h
        · next hcond =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, or_false] at hcond
          exact .defer hc.1 hnk hso (by simp [hr, hcond.1]) (.inl hcond.2)
        · simp at h
      · simp only [hr] at h
        simp only [Bool.true_and, Bool.or_true, if_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .defer hc.1 hnk hso (by simp [hr]) (.inr ⟨q, hr⟩)
    · rw [if_neg hso] at h
      cases hl : staticLeaf fx ty o with
      | none => simp [hl] at h
      | some linit =>
        cases hm : matchAgg fx d sizeFuel ty linit st bo with
        | error err => simp [hl, hm] at h
        | ok res =>
          obtain ⟨r, st1, bo1⟩ := res
          simp only [hl, hm, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .build hc.1 hnk (by simpa using hso) hl hm

end scalar

end Fe.Sonatina.Stage3.Place.ConstData
