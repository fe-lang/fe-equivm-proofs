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
      st.claim d [p, d'] = some st1 ∧ fx.fresh p = true ∧ fx.fresh d' = true ∧ linOf st.lin a = exp ∧ addOperand fx.refParams st.lin a = true ∧
      st.newKey d = true ∧ st' = { st1 with sub := (d, .var d') :: st1.sub, scratch := (p, 2) :: st1.scratch } := by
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
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hty'⟩, hty''⟩, hfp⟩, hfd⟩, hlin⟩, hao⟩, hnk⟩ := hcond
              subst hp1 hp2 hty' hty''
              exact ⟨bits, p, d', a, st1, exp, rfl, by simpa using hc.1, not_not.mp hc.2, rfl, rfl, hcl, hfp, hfd, hlin, hao, hnk, rfl⟩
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
      exact ⟨n, rfl, hc.1, hc.2, h.symm.trans (wordBytesL_eq _)⟩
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

theorem bits_le_256 {bits : Nat} (h : widths.contains bits = true) : bits ≤ 256 := by
  have := List.contains_iff_mem.mp h
  simp [widths] at this
  omega


section scalar

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {S st st' : St}

/-- The address operand of the copy is a variable: a form of this computation or a reference parameter. -/
theorem scalar_shape {a : Operand} {exp : Lin} {o : COrigin} {x : Nat} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hS : S.org.lookup x = some o) (hexp : o.exp = .ok exp)
    (hlin : linOf st.lin a = exp) (hao : addOperand fx.refParams st.lin a = true) :
    ∃ y, a = .var y ∧ ((st.lin.lookup y).isSome = true ∨ y ∈ fx.refParams) := by
  cases a with
  | var y => exact ⟨y, rfl, by simpa [addOperand, List.contains_iff_mem] using hao⟩
  | imm bb n0 =>
    exfalso
    obtain ⟨st₀, hst₀⟩ := hok.final.expOf x o hS
    rw [hexp] at hst₀
    rcases expLin_shape hst₀.symm with hb | ht
    · rw [← hlin] at hb
      simp [linOf] at hb
    · rw [← hlin] at ht
      simp [linOf] at ht

/-- The operand of the copy is an integer word of the address of the reference. -/
theorem scalar_addr {a : Operand} {exp : Lin} {o : COrigin} {x : Nat} {e' : HEnv} {ρ : InjW} {e : HEnv} {σ' σ : H.State}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hS : S.org.lookup x = some o) (hexp : o.exp = .ok exp)
    (hlin : linOf st.lin a = exp) (hao : addOperand fx.refParams st.lin a = true) {v : H.Val} (hv : H.evalOp e' a = some v) :
    ∃ y n, a = .var y ∧ ((st.lin.lookup y).isSome = true ∨ y ∈ fx.refParams) ∧ v = .int 256 n ∧
      n = exp.val S'.ctx σ' e' := by
  obtain ⟨y, rfl, hy⟩ := scalar_shape hinv hok hS hexp hlin hao
  obtain ⟨n, hn, hval⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh_rp hinv.lin.params hy hv
  exact ⟨y, n, rfl, hy, hn, by rw [hval, hlin]⟩

theorem scratchSt_ext (σ' : H.State) (addr : Nat) (fresh : List UInt8) (bs : ByteArray) :
    σ'.Ext (CodeLoad.scratchSt σ' addr fresh bs) :=
  (((H.State.Ext.refl σ').alloc _ _ _ _).writeBytes _ _)

/-- The scalar load window against the input's `const.load` of the leaf. -/
theorem scalar_sim {x d bits : Nat} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : stepLoadScalar fx st d (.int bits) o bo = .ok (st', rest))
    (hox : originOf st (.var x) = some o) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx) (hcode : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail)
    (hv : ∃ v, e[x]? = some v) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, .int bits)], .constLoad (.int bits) (.var x)⟩ ρ rest o' := by
  obtain ⟨bits', p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, hcl, hfp, hfd, hlin, hao, hnk, hst'⟩ := stepLoadScalar_spec hspec
  have hb : bits = bits' := by injection hty
  subst hb
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst' hbo
  have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup hox)
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g, P, hvv, hroot, -, hrel⟩ := hinv.org x o hS (originOf_guard hox) v hxv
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
    obtain ⟨y, hay, hy⟩ := scalar_shape hinv hok hS hexp hlin hao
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
    obtain ⟨n_a, hv₀, hna⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh_rp hinv.lin.params hy hev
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
          ?_ ?_ hok.fzFresh ?_ (fun ty o ha => by
            rw [hokn.aggNone' (op := .var d') (by simp [List.lookup]) hnk rfl] at ha; cases ha)).lin_eq rfl rfl rfl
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
            (fun q hq v hv => hinv.word_stable (scratchSt_ext σ' addr fresh _) (hok.fzFresh q hq) v hv)
          · have := hkp k (hok.linOwned k hk)
            simp [insert_get, Ne.symm this.1, Ne.symm this.2]
          · have hq' := hok.fzFresh q hq
            have : q ≠ p ∧ q ≠ d' := ⟨fun h => (by rw [h, hfp] at hq'; cases hq'), fun h => (by rw [h, hfd] at hq'; cases hq')⟩
            simp [insert_get, Ne.symm this.1, Ne.symm this.2]
        · exact scratchSt_ext σ' addr fresh _
    · exact absurd hwlt (Nat.not_lt.mpr hge)


/-! ## The affine lookup (`S2`) -/

theorem stepLoadAffine_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadAffine fx st d ty o bo = .ok (st', rest)) :
    ∃ (g : String) (p : List Nat) (x : Nat) (gl : HGlobal) (items : List GInit) (c₀ k d1 d2 : Nat) (st1 : St),
      ty = .int 256 ∧ o.ty = ty ∧ o.root = .global g ∧ o.pin = some (p, []) ∧ o.dyn = [(x, 1)] ∧
      st.lin.lookup d1 = some ⟨none, 0, [(x, k)]⟩ ∧ fx.cx.globals.find? (·.name == g) = some gl ∧
      evalConstPath fx.cx.structs gl.ty gl.init p = .ok (.array (.int 256) items.length) (.array items) ∧
      isProg c₀ k items = true ∧ (items.isEmpty = true ∨ c₀ + k * (items.length - 1) < 2 ^ 255) ∧
      bo = ⟨[(d2, .int 256)], .base (.bin .add (.imm 256 c₀) (.var d1))⟩ :: rest ∧
      fx.fresh d2 = true ∧ st.newKey d = true ∧ st.claim d [d2] = some st1 ∧
      st' = { st1 with sub := (d, .var d2) :: st1.sub } := by
  unfold stepLoadAffine at h
  split at h
  · next d2 c₀ d1 rest' =>
    split at h
    · next g p x x' k hroot hpin hdyn hlin =>
      split at h
      · next gl hgl =>
        split at h
        · next len items hpath =>
          split at h
          · next hc =>
            split at h
            · next st1 hcl =>
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨⟨⟨⟨hty, hoty⟩, hx⟩, hlen⟩, hprog⟩, hbnd⟩, hf2⟩, hnk⟩ := hc
              subst hx hlen
              exact ⟨g, p, x', gl, items, c₀, k, d1, d2, st1, hty, hoty, hroot, hpin, hdyn, hlin, hgl, hpath, hprog, hbnd, rfl, hf2, hnk,
                hcl, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem distinct_nodup : ∀ {xs : List Nat}, distinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, distinct_nodup h.2⟩

/-- What `matchTerm` takes of the output: the four statements of the term of the element `n` at the index `k`, their ids claimed for `key`. -/
theorem matchTerm_spec {fx : Fx} {key x N b k : Nat} {n : Int} {acc r : Operand} {st st' : St} {bo bo' : List HStmt}
    (h : matchTerm fx key x N b k n acc st bo = some (r, st', bo')) :
    ∃ (e z m a δ : Nat),
      bo = ⟨[(e, .int 1)], .base (.cmp .eq (.var x) (.imm 256 k))⟩ :: ⟨[(z, .int N)], .base (.cast .zext (.var e) (.int N))⟩ ::
        ⟨[(m, .int N)], .base (.bin .mul (.var z) (.imm N δ))⟩ :: ⟨[(a, .int N)], .base (.bin .add acc (.var m))⟩ :: bo' ∧
      r = .var a ∧ st.claim key [e, z, m, a] = some st' ∧ δ = (wrap N n + 2 ^ N - b) % 2 ^ N ∧
      fx.fresh e = true ∧ fx.fresh z = true ∧ fx.fresh m = true ∧ fx.fresh a = true := by
  unfold matchTerm at h
  split at h
  · next e x' k' z N₁ e' N₂ m N₃ z' N₄ δ a N₅ acc' m' bo1 =>
    cases hcl : st.claim key [e, z, m, a] with
    | none => simp [hcl] at h
    | some st1 =>
      simp only [hcl] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
        obtain ⟨hx', hk', he', hz', hm', hacc', hN₁, hN₂, hN₃, hN₄, hN₅, hδ, hfe, hfz, hfm, hfa⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨e, z, m, a, δ, ?_, rfl, hcl, hδ, hfe, hfz, hfm, hfa⟩
        simp only [hx', hk', he', hz', hm', hacc', hN₁, hN₂, hN₃, hN₄, hN₅]
      · cases h
  · cases h

/-- What `matchTable` takes of the output: the ids it claims (each new, fresh, distinct), the statements it leaves, and the leaves it read. -/
theorem matchTable_state {fx : Fx} {key x N b : Nat} :
    ∀ (items : List GInit) (k : Nat) (acc : Operand) (st st' : St) (bo bo' : List HStmt) (r : Operand),
      matchTable fx key x N b k items acc st bo = .ok (r, st', bo') →
      (∃ O : List Nat, st' = { st with owned := O.map (·, key) ++ st.owned } ∧ (∀ y ∈ O, fx.fresh y = true ∧ y ∉ st.ids) ∧ O.Nodup ∧
        ∀ y, r = .var y → y ∈ O ∨ acc = .var y) ∧ bo' <:+ bo ∧ ∀ g ∈ items, ∃ n, g = .int n ∧ intFits N n = true
  | [], k, acc, st, st', bo, bo', r, hm => by
    simp only [matchTable, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨⟨[], by simp, fun y hy => by simp at hy, List.nodup_nil, fun y hy => Or.inr hy⟩, List.suffix_refl _, fun g hg => by simp at hg⟩
  | .int n :: rest, k, acc, st, st', bo, bo', r, hm => by
    unfold matchTable at hm
    split at hm
    · cases hm
    · next hfit =>
      have hfit' : intFits N n = true := by simpa using hfit
      split at hm
      · next acc1 st1 bo1 hterm =>
        obtain ⟨e1, z, m, a, δ, hbo, hacc1, hcl, -, hfe, hfz, hfm, hfa⟩ := matchTerm_spec hterm
        obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
        obtain ⟨⟨O, hO, hOf, hOn, hOr⟩, hsuf, hits⟩ := matchTable_state rest (k + 1) acc1 st1 st' bo1 bo' r hm
        subst hst1 hacc1
        have hnd : [e1, z, m, a].Nodup := distinct_nodup hdist
        have hsuf1 : bo1 <:+ bo := by
          rw [hbo]
          exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)))
        refine ⟨⟨O ++ [e1, z, m, a], ?_, ?_, ?_, ?_⟩, hsuf.trans hsuf1, ?_⟩
        · rw [hO]; simp [List.map_append, List.append_assoc]
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨h1, h2⟩ := hOf y hy
            refine ⟨h1, fun hmem => h2 ?_⟩
            simp only [St.ids, List.map_append, List.mem_append] at hmem ⊢
            exact Or.inr hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            refine ⟨?_, hnew y (by simpa using hy)⟩
            rcases hy with rfl | rfl | rfl | rfl <;> assumption
        · rw [List.nodup_append]
          refine ⟨hOn, hnd, fun y hy y' hy' hyy => ?_⟩
          subst hyy
          obtain ⟨-, h2⟩ := hOf y hy
          refine h2 ?_
          simp only [St.ids, List.map_append, List.mem_append, List.map_map]
          exact Or.inl (by simpa using hy')
        · intro y hy
          rcases hOr y hy with h1 | h1
          · exact Or.inl (List.mem_append_left _ h1)
          · simp only [Operand.var.injEq] at h1
            subst h1
            exact Or.inl (List.mem_append_right _ (by simp))
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨n, rfl, hfit'⟩
          · exact hits g hg
      · split at hm
        · obtain ⟨⟨O, hO, hOf, hOn, hOr⟩, hsuf, hits⟩ := matchTable_state rest (k + 1) acc st st' bo bo' r hm
          refine ⟨⟨O, hO, hOf, hOn, hOr⟩, hsuf, fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨n, rfl, hfit'⟩
          · exact hits g hg
        · cases hm
  | .array _ :: _, k, acc, st, st', bo, bo', r, hm => by
    simp [matchTable] at hm
  | .struct _ :: _, k, acc, st, st', bo, bo', r, hm => by
    simp [matchTable] at hm

theorem stepLoadTable_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadTable fx st d ty o bo = .ok (st', rest)) :
    ∃ (g : String) (p : List Nat) (x N b : Nat) (gl : HGlobal) (items : List GInit) (r : Nat) (st1 : St),
      widths.contains N = true ∧ ty = .int N ∧ o.ty = ty ∧ o.root = .global g ∧ o.pin = some (p, []) ∧ o.dyn = [(x, 1)] ∧
      fx.cx.globals.find? (·.name == g) = some gl ∧
      evalConstPath fx.cx.structs gl.ty gl.init p = .ok (.array (.int N) items.length) (.array items) ∧
      b < 2 ^ N ∧ st.newKey d = true ∧
      matchTable fx d x N b 0 items (.imm N b) st bo = .ok (.var r, st1, rest) ∧
      st' = { st1 with sub := (d, .var r) :: st1.sub } := by
  unfold stepLoadTable at h
  split at h
  · next g p x s1 s2 s3 dsts N b opd brest hroot hpin hdyn =>
    split at h
    · next gl hgl =>
      split at h
      · next N' len items hpath =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
          obtain ⟨hty, hN', hoty, hN, hlen, hb, hnk⟩ := hc
          split at h
          · next r st1 bo1 hm =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hN', ← hlen] at hpath
            exact ⟨g, p, x, N, b, gl, items, r, st1, hN, hty, hoty, hroot, hpin, hdyn, hgl, hpath, hb, hnk, hm, rfl⟩
          · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem isProg_get : ∀ (items : List GInit) (c₀ k : Nat), isProg c₀ k items = true →
    ∀ j (hj : j < items.length), items[j] = .int ((c₀ + k * j : Nat) : Int)
  | [], _, _, _, j, hj => by simp at hj
  | .int n :: rest, c₀, k, h, 0, hj => by
    simp only [isProg, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]
  | .int n :: rest, c₀, k, h, j + 1, hj => by
    simp only [isProg, Bool.and_eq_true, beq_iff_eq] at h
    have := isProg_get rest (c₀ + k) k h.2 j (by simpa using hj)
    simp only [List.getElem_cons_succ, this]
    congr 1
    push_cast
    ring
  | .array _ :: _, _, _, h, _, _ => by simp [isProg] at h
  | .struct _ :: _, _, _, h, _, _ => by simp [isProg] at h

theorem wrap_natCast_lt {bits n : Nat} (h : n < 2 ^ bits) : wrap bits (n : Int) = n := by
  unfold wrap
  have h1 : ((n : Int) % ((2 ^ bits : Nat) : Int)) = n := Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)
  have h2 : (((2 ^ bits : Nat) : Int)) = (2 ^ bits : Int) := by push_cast; rfl
  rw [← h2, h1]
  rfl

/-- The affine lookup window against the input's `const.load` of the element at a variable index. -/
theorem affine_sim {x d : Nat} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : stepLoadAffine fx st d (.int 256) o bo = .ok (st', rest))
    (hox : originOf st (.var x) = some o) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx) (hv : ∃ v, e[x]? = some v)
    (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, .int 256)], .constLoad (.int 256) (.var x)⟩ ρ rest o' := by
  obtain ⟨g, p, xi, gl, items, c₀, k, d1, d2, st1, -, hoty, hroot, hpin, hdyn, hform, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ :=
    stepLoadAffine_spec hspec
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst' hbo
  have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup hox)
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g', P, hvv, -, hpinOk, -⟩ := hinv.org x o hS (originOf_guard hox) v hxv
  rw [hoty] at hvv
  subst hvv
  obtain ⟨hgg, xi', w', v', hd', hx', hW, hP⟩ := hpinOk p [] hpin
  rw [hdyn] at hd'
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hd'
  obtain ⟨rfl, -⟩ := hd'
  obtain rfl := hgg g hroot
  rw [List.append_nil] at hP
  subst hP
  have hcd : Ty.constData c.structs sizeFuel (.int 256) = true := constData_int (by simp [widths])
  have hgl : c.global? g' = some gl := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
  rw [hsg.cxStructs] at hpath
  by_cases hw : σ'.word v' < items.length
  · have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [σ'.word v']) = .ok (.int 256) items[σ'.word v'] := by
      rw [evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw]
    have hleaf := isProg_get items c₀ k hprog (σ'.word v') hw
    rw [hleaf] at hpl
    have hlt : c₀ + k * σ'.word v' < 2 ^ 255 := by
      rcases hbnd with hemp | hb
      · have : items = [] := List.isEmpty_iff.mp hemp
        subst this
        simp at hw
      · have h1 : σ'.word v' ≤ items.length - 1 := by omega
        have h2 : k * σ'.word v' ≤ k * (items.length - 1) := Nat.mul_le_mul_left k h1
        omega
    have hlt256 : c₀ + k * σ'.word v' < 2 ^ 256 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have hfit : intFits 256 ((c₀ + k * σ'.word v' : Nat) : Int) = true := by
      simp only [intFits, show (256 == 1) = false by decide, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      constructor
      · have : (0 : Int) ≤ ((c₀ + k * σ'.word v' : Nat) : Int) := Int.natCast_nonneg _
        have : (0 : Int) ≤ 2 ^ (256 - 1) := by positivity
        omega
      · exact_mod_cast hlt
    have hval := ginitToVal_int (structs := c.structs) (f := sizeFuel) (by simp [widths]) hfit
    rw [wrap_natCast_lt hlt256] at hval
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpl hval
    -- the output: `d2 = add c₀ d1`, `d1` a form of the walk, `k` times the word of the index
    obtain ⟨vals, e'₁, hi, hbd, hr⟩ := pure_run (c' := S'.ctx) (I := I) (C' := C') (stepInst_bin_okstuck (c' := S'.ctx) (I := I) e' σ' .add
      (.imm 256 c₀) (.var d1)) (by simp) (by simp) (by simp) (by simp) h
    obtain ⟨-, ⟨vb, heb, -⟩⟩ := bin_bound hi
    have hy : ((st.lin.lookup d1).isSome = true) ∨ d1 ∈ fx.refParams := Or.inl (by simp [hform])
    obtain ⟨n₁, hvb, hn₁⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh_rp hinv.lin.params hy heb
    subst hvb
    have hea : H.evalOp e' (.imm 256 c₀) = some (.int 256 c₀) := rfl
    have hs2 := stepInst_bin_int (c := S'.ctx) (I := I) (st := σ') (op := .add) (by rfl) hea heb
    rw [eval_add_wrap] at hs2
    have hi2 : H.stepInst S'.ctx I e' σ' (.base (.bin .add (.imm 256 c₀) (.var d1))) = .ok vals σ' := hi
    rw [hs2] at hi2
    simp only [IRes.ok.injEq, and_true] at hi2
    subst hi2
    have he1 := bindVals_single_eq hbd
    subst he1
    have hmul : n₁ = k * σ'.word v' := by
      rw [hn₁]
      have hw1 : wordOf σ' e' xi = σ'.word v' := by simp [wordOf, hx']
      simp only [linOf, hform, Option.getD_some, Lin.val, Lin.eval, hw1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hadd : (c₀ + n₁) % 2 ^ 256 = c₀ + k * σ'.word v' := by
      rw [hmul]
      exact Nat.mod_eq_of_lt hlt256
    rw [hadd] at hr
    refine .inr (.inr ⟨[.int 256 (c₀ + k * σ'.word v')], σ, e.insert d (.int 256 (c₀ + k * σ'.word v')), _, ρ, σ', .ok hstep, ?_,
      InjW.le_refl ρ, ?_, hr⟩)
    · exact bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using hlt256)
    · have hkp : ∀ k', k' ∈ st.ids → k' ≠ d2 := fun k' hk' h2 => hnew d2 (by simp) (h2 ▸ hk')
      refine (Inv.sub_window (N := [d2]) (key := d) (r := .var d2) hinv hok.final ?_ ?_ ?_ ?_ ?_ (InjW.le_refl ρ)
        hinv.rel ?_ hok.fzFresh (H.State.Ext.refl σ') (fun ty o ha => by
          rw [hokn.aggNone' (op := .var d2) (by simp [List.lookup]) hnk rfl] at ha; cases ha)).lin_eq rfl rfl rfl
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        exact hf2
      · intro y hy
        refine hokn.ownedExt (y, d) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        simp
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        simp [insert_get, Ne.symm hy]
      · exact hokn.subExt d (.var d2) (by simp [List.lookup])
      · intro v'' hv''
        simp [H.evalOp, insert_get] at hv''
        subst hv''
        exact .int
      · refine LinInv.of_agree hinv.lin (fun k' hk' => ?_) (fun q hq => ?_) (fun q hq v hv => rfl)
        · have := hkp k' (hok.linOwned k' hk')
          simp [insert_get, Ne.symm this]
        · have hq' := hok.fzFresh q hq
          have : q ≠ d2 := fun h => (by rw [h, hf2] at hq'; cases hq')
          simp [insert_get, Ne.symm this]
  · have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [σ'.word v']) = .oob := by
      rw [evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw]
    exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpl)⟩


/-! ## The stride-one lookup (`Affine1`) -/

theorem stepLoadAffine1_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadAffine1 fx st d ty o bo = .ok (st', rest)) :
    ∃ (g : String) (p tl : List Nat) (x : Nat) (gl : HGlobal) (e : Ty) (items : List GInit) (c₀ d2 : Nat) (st1 : St),
      ty = .int 256 ∧ o.ty = ty ∧ o.root = .global g ∧ o.pin = some (p, tl) ∧ o.dyn = [(x, 1)] ∧ st.ints.contains x = true ∧
      fx.cx.globals.find? (·.name == g) = some gl ∧
      evalConstPath fx.cx.structs gl.ty gl.init p = .ok (.array e items.length) (.array items) ∧
      isProgAt fx.cx.structs e tl c₀ items = true ∧ (items.isEmpty = true ∨ c₀ + (items.length - 1) < 2 ^ 255) ∧
      bo = ⟨[(d2, .int 256)], .base (.bin .add (.imm 256 c₀) (.var x))⟩ :: rest ∧
      fx.fresh d2 = true ∧ st.newKey d = true ∧ st.claim d [d2] = some st1 ∧
      st' = { st1 with sub := (d, .var d2) :: st1.sub } := by
  unfold stepLoadAffine1 at h
  split at h
  · next d2 c₀ x' rest' =>
    split at h
    · next g p tl x hroot hpin hdyn =>
      split at h
      · next gl hgl =>
        split at h
        · next e len items hpath =>
          split at h
          · next hc =>
            split at h
            · next st1 hcl =>
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hty, hoty⟩, hx⟩, hint⟩, hlen⟩, hprog⟩, hbnd⟩, hf2⟩, hnk⟩ := hc
              subst hx hlen
              exact ⟨g, p, tl, x', gl, e, items, c₀, d2, st1, hty, hoty, hroot, hpin, hdyn, hint, hgl, hpath, hprog, hbnd, rfl, hf2, hnk,
                hcl, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem isLeaf_eq {r : CPathRes} {c : Nat} (h : isLeaf r c = true) : r = .ok (.int 256) (.int (c : Int)) := by
  rcases r with ⟨t, i⟩ | _ | _
  · cases t with
    | int bits =>
      cases i with
      | int n =>
        by_cases hb : bits = 256
        · subst hb
          simp only [isLeaf, beq_iff_eq] at h
          rw [h]
        · simp [isLeaf, hb] at h
      | _ => simp [isLeaf] at h
    | _ => simp [isLeaf] at h
  · simp [isLeaf] at h
  · simp [isLeaf] at h

theorem isProgAt_get {structs : List (String × List Ty)} {e : Ty} {tl : List Nat} :
    ∀ (items : List GInit) (c₀ : Nat), isProgAt structs e tl c₀ items = true →
      ∀ j (hj : j < items.length), evalConstPath structs e items[j] tl = .ok (.int 256) (.int ((c₀ + j : Nat) : Int))
  | [], _, _, j, hj => by simp at hj
  | item :: rest, c₀, h, 0, hj => by
    simp only [isProgAt, Bool.and_eq_true] at h
    simpa using isLeaf_eq h.1
  | item :: rest, c₀, h, j + 1, hj => by
    simp only [isProgAt, Bool.and_eq_true] at h
    have := isProgAt_get rest (c₀ + 1) h.2 j (by simpa using hj)
    simp only [List.getElem_cons_succ, this]
    congr 2
    push_cast
    ring

/-- The stride-one lookup against the input's `const.load` of a field of the element at a variable index: the index is an integer. -/
theorem affine1_sim {x d : Nat} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : stepLoadAffine1 fx st d (.int 256) o bo = .ok (st', rest))
    (hox : originOf st (.var x) = some o) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx) (hv : ∃ v, e[x]? = some v) (hint : IntsHold st e)
    (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, .int 256)], .constLoad (.int 256) (.var x)⟩ ρ rest o' := by
  obtain ⟨g, p, tl, xi, gl, ety, items, c₀, d2, st1, -, hoty, hroot, hpin, hdyn, hxint, hfind, hpath, hprog, hbnd, hbo, hf2, hnk, hcl, hst'⟩ :=
    stepLoadAffine1_spec hspec
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
  subst hst1 hst' hbo
  have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup hox)
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g', P, hvv, -, hpinOk, -⟩ := hinv.org x o hS (originOf_guard hox) v hxv
  rw [hoty] at hvv
  subst hvv
  obtain ⟨hgg, xi', w', v', hd', hx', hW, hP⟩ := hpinOk p tl hpin
  rw [hdyn] at hd'
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hd'
  obtain ⟨rfl, -⟩ := hd'
  obtain rfl := hgg g hroot
  subst hP
  -- the index is an integer: the input's value is one, and the output's is related to it
  have hxF : fx.fresh xi = false := hok.final.dynOk x o hS (xi, 1) (by simp [hdyn])
  have hxN : xi ∉ fx.refParams := (hok.dyn.dynKept x o hS (xi, 1) (by simp [hdyn])).2
  obtain ⟨w, hw, hrel⟩ := hinv.kept xi v' hx' hxF hxN
  obtain ⟨n₀, rfl⟩ := hint.2 xi (List.contains_iff_mem.mp hxint) w hw
  have hv' : v' = .int 256 n₀ := by cases hrel; rfl
  subst hv'
  have hword : σ'.word (.int 256 n₀) = n₀ := rfl
  rw [hword] at hxv
  have hcd : Ty.constData c.structs sizeFuel (.int 256) = true := constData_int (by simp [widths])
  have hgl : c.global? g' = some gl := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
  rw [hsg.cxStructs] at hpath hprog
  by_cases hw : n₀ < items.length
  · have hleaf := isProgAt_get items c₀ hprog n₀ hw
    have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [n₀] ++ tl) = .ok (.int 256) (.int ((c₀ + n₀ : Nat) : Int)) := by
      rw [List.append_assoc, evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw, hleaf]
    have hlt : c₀ + n₀ < 2 ^ 255 := by
      rcases hbnd with hemp | hb
      · have : items = [] := List.isEmpty_iff.mp hemp
        subst this
        simp at hw
      · omega
    have hlt256 : c₀ + n₀ < 2 ^ 256 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have hfit : intFits 256 ((c₀ + n₀ : Nat) : Int) = true := by
      simp only [intFits, show (256 == 1) = false by decide, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      constructor
      · have : (0 : Int) ≤ ((c₀ + n₀ : Nat) : Int) := Int.natCast_nonneg _
        have : (0 : Int) ≤ 2 ^ (256 - 1) := by positivity
        omega
      · exact_mod_cast hlt
    have hval := ginitToVal_int (structs := c.structs) (f := sizeFuel) (by simp [widths]) hfit
    rw [wrap_natCast_lt hlt256] at hval
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpl hval
    -- the output: `d2 = add c₀ x`, the index an integer
    obtain ⟨vals, e'₁, hi, hbd, hr⟩ := pure_run (c' := S'.ctx) (I := I) (C' := C') (stepInst_bin_okstuck (c' := S'.ctx) (I := I) e' σ' .add
      (.imm 256 c₀) (.var xi)) (by simp) (by simp) (by simp) (by simp) h
    have hea : H.evalOp e' (.imm 256 c₀) = some (.int 256 c₀) := rfl
    have heb : H.evalOp e' (.var xi) = some (.int 256 n₀) := hx'
    have hs2 := stepInst_bin_int (c := S'.ctx) (I := I) (st := σ') (op := .add) (by rfl) hea heb
    rw [eval_add_wrap] at hs2
    have hi2 : H.stepInst S'.ctx I e' σ' (.base (.bin .add (.imm 256 c₀) (.var xi))) = .ok vals σ' := hi
    rw [hs2] at hi2
    simp only [IRes.ok.injEq, and_true] at hi2
    subst hi2
    have he1 := bindVals_single_eq hbd
    subst he1
    have hadd : (c₀ + n₀) % 2 ^ 256 = c₀ + n₀ := Nat.mod_eq_of_lt hlt256
    rw [hadd] at hr
    refine .inr (.inr ⟨[.int 256 (c₀ + n₀)], σ, e.insert d (.int 256 (c₀ + n₀)), _, ρ, σ', .ok hstep, ?_,
      InjW.le_refl ρ, ?_, hr⟩)
    · exact bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using hlt256)
    · have hkp : ∀ k', k' ∈ st.ids → k' ≠ d2 := fun k' hk' h2 => hnew d2 (by simp) (h2 ▸ hk')
      refine (Inv.sub_window (N := [d2]) (key := d) (r := .var d2) hinv hok.final ?_ ?_ ?_ ?_ ?_ (InjW.le_refl ρ)
        hinv.rel ?_ hok.fzFresh (H.State.Ext.refl σ') (fun ty o ha => by
          rw [hokn.aggNone' (op := .var d2) (by simp [List.lookup]) hnk rfl] at ha; cases ha)).lin_eq rfl rfl rfl
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        exact hf2
      · intro y hy
        refine hokn.ownedExt (y, d) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        simp
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        simp [insert_get, Ne.symm hy]
      · exact hokn.subExt d (.var d2) (by simp [List.lookup])
      · intro v'' hv''
        simp [H.evalOp, insert_get] at hv''
        subst hv''
        exact .int
      · refine LinInv.of_agree hinv.lin (fun k' hk' => ?_) (fun q hq => ?_) (fun q hq v hv => rfl)
        · have := hkp k' (hok.linOwned k' hk')
          simp [insert_get, Ne.symm this]
        · have hq' := hok.fzFresh q hq
          have : q ≠ d2 := fun h => (by rw [h, hf2] at hq'; cases hq')
          simp [insert_get, Ne.symm this]
  · have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [n₀] ++ tl) = .oob := by
      rw [List.append_assoc, evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw]
    exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpl)⟩

/-! ## The deferred aggregate load -/

/-- An accepted by-value load of an aggregate copied into a new object (`stepLoadAlloc`): the zero fill of a constant that is all zeros,
    or the bulk copy from the reference's address. -/
inductive AllocSpec (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) : St → List HStmt → Prop
  | zero {w a p z d' : Nat} {linit : GInit} {rest : List HStmt} {st1 : St} :
      words fx.cx.structs sizeFuel ty = some w → w ≠ 0 →
      bo = ⟨[(a, .objRef ty)], .objAlloc ty⟩ :: ⟨[(p, .ptr ty)], .objMaterializeStack ty (.var a)⟩ ::
        ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩ :: ⟨[], .base (.evm .codeCopy [.var p, .var z, .imm 256 (32 * w)])⟩ ::
        ⟨[(d', ty)], .objLoad ty (.var a)⟩ :: rest →
      fx.fresh a = true → fx.fresh p = true → fx.fresh z = true → fx.fresh d' = true →
      st.claim d [a, p, z, d'] = some st1 → fx.cx.allowZeroFill = true → staticLeaf fx ty o = some linit →
      GInit.isZero linit = true →
      AllocSpec fx st d ty o bo
        { st1 with sub := (d, .var d') :: st1.sub, scratch := (a, 2) :: (p, 1) :: (z, 1) :: st1.scratch } rest
  | bulk {w a p d' : Nat} {addr : Operand} {exp : Lin} {rest : List HStmt} {st1 : St} :
      words fx.cx.structs sizeFuel ty = some w → w ≠ 0 →
      bo = ⟨[(a, .objRef ty)], .objAlloc ty⟩ :: ⟨[(p, .ptr ty)], .objMaterializeStack ty (.var a)⟩ ::
        ⟨[], .base (.evm .codeCopy [.var p, addr, .imm 256 (32 * w)])⟩ :: ⟨[(d', ty)], .objLoad ty (.var a)⟩ :: rest →
      fx.fresh a = true → fx.fresh p = true → fx.fresh d' = true → o.exp = .ok exp → linOf st.lin addr = exp →
      addOperand fx.refParams st.lin addr = true → st.claim d [a, p, d'] = some st1 →
      AllocSpec fx st d ty o bo { st1 with sub := (d, .var d') :: st1.sub, scratch := (a, 2) :: (p, 1) :: st1.scratch } rest

theorem stepLoadAlloc_spec {fx : Fx} {st st' : St} {d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt}
    (h : stepLoadAlloc fx st d ty o bo = .ok (st', rest)) : AllocSpec fx st d ty o bo st' rest := by
  unfold stepLoadAlloc at h
  cases hw : words fx.cx.structs sizeFuel ty with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    split at h
    · next a ty1 ty2 p ty3 ty4 a1 rest1 =>
      split at h
      · next z p' z' n' d' ty5 ty6 a2 rest2 =>
        cases hcl : st.claim d [a, p, z, d'] with
        | none => simp [hcl] at h
        | some st1 =>
          simp only [hcl] at h
          split at h
          · next hc =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, and_assoc] at hc
            obtain ⟨hw0, hty1, hty2, hty3, hty4, ha1, hfa, hfp, hp', hz', hn', hty5, hty6, ha2, hfz, hfd, hzf, hzl⟩ := hc
            subst ty1 ty2 ty3 ty4 a1 p' z' n' ty5 ty6 a2
            cases hl : staticLeaf fx ty o with
            | none => simp [hl] at hzl
            | some linit =>
              simp only [hl, Option.any_some] at hzl
              exact .zero hw hw0 rfl hfa hfp hfz hfd hcl hzf hl hzl
          · cases h
      · next p' addr n' d' ty5 ty6 a2 rest2 =>
        cases hexp : o.exp with
        | error err => simp [hexp] at h
        | ok exp =>
          cases hcl : st.claim d [a, p, d'] with
          | none => simp [hexp, hcl] at h
          | some st1 =>
            simp only [hexp, hcl] at h
            split at h
            · next hc =>
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
              obtain ⟨hw0, hty1, hty2, hty3, hty4, ha1, hfa, hfp, hp', hn', hty5, hty6, ha2, hfd, hlin, hao⟩ := hc
              subst ty1 ty2 ty3 ty4 a1 p' n' ty5 ty6 a2
              exact .bulk hw hw0 rfl hfa hfp hfd hexp hlin hao hcl
            · cases h
      · cases h
    · cases h

/-- An accepted aggregate load: deferred to its `obj.store` (it reads nothing of the output), rebuilt by the `agg.make` tree, or
    copied into a new object. -/
inductive AggSpec (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) : St → List HStmt → Prop
  | defer : o.ty = ty → st.newKey d = true → storeOnly fx.f d = true →
      (match o.root with | .global _ => o.dyn.isEmpty | .param _ => true) = true →
      ((staticLeaf fx ty o).isSome = true ∨ ∃ q, o.root = .param q) →
      AggSpec fx st d ty o bo { st with agg := (d, (ty, o)) :: st.agg, loc := if o.dyn.isEmpty then st.loc else d :: st.loc } bo
  | build {linit r st1 bo1} : o.ty = ty → st.newKey d = true → storeOnly fx.f d = false → staticLeaf fx ty o = some linit →
      matchAgg fx d sizeFuel ty linit st bo = .ok (r, st1, bo1) →
      AggSpec fx st d ty o bo { st1 with sub := (d, r) :: st1.sub, agg := (d, (ty, o)) :: st1.agg } bo1
  | alloc {st1 bo1} : o.ty = ty → st.newKey d = true → storeOnly fx.f d = false →
      AllocSpec fx st d ty o bo st1 bo1 → AggSpec fx st d ty o bo st1 bo1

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
      split at h
      · exact .alloc hc.1 hnk (by simpa using hso) (stepLoadAlloc_spec h)
      · cases hl : staticLeaf fx ty o with
        | none => simp [hl] at h
        | some linit =>
          cases hm : matchAgg fx d sizeFuel ty linit st bo with
          | error err => simp [hl, hm] at h
          | ok res =>
            obtain ⟨r, st1, bo1⟩ := res
            simp only [hl, hm, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .build hc.1 hnk (by simpa using hso) hl hm

/-- The value of an initializer holds no pointer: it is related to itself at every world. -/
theorem valsRel_of_mapM {ρ : Inj} {α : Type} (g : α → Option H.Val) (hg : ∀ a v, g a = some v → ValRel ρ v v) :
    ∀ (l : List α) (vs : List H.Val), l.mapM g = some vs → ValsRel ρ vs vs
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, vs, h => by
    simp only [List.mapM_cons] at h
    cases hga : g a with
    | none => simp [hga] at h
    | some v =>
      cases hl : l.mapM g with
      | none => simp [hga, hl] at h
      | some vs' =>
        simp [hga, hl] at h
        subst h
        exact .cons (hg a v hga) (valsRel_of_mapM g hg l vs' hl)

theorem ginitToVal_valRel (structs : List (String × List Ty)) (ρ : Inj) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (v : H.Val), ginitToVal structs f ty init = some v → ValRel ρ v v := by
  intro f
  induction f with
  | zero =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [ginitToVal] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact .int
        · cases h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h
  | succ f ih =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [ginitToVal] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact .int
        · cases h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [ginitToVal] at h
        split at h
        · simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨vs, hvs, rfl⟩ := h
          exact .agg (valsRel_of_mapM _ (fun a w hw => ih e a w hw) items vs hvs)
        · cases h
      | int _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [ginitToVal] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then _ else none) = some v at h
          split at h
          · simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨vs, hvs, rfl⟩ := h
            exact .agg (valsRel_of_mapM _ (fun a w hw => ih a.1 a.2 w hw) (tys.zip fields) vs hvs)
          · cases h
      | int _ => simp [ginitToVal] at h
      | array _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h

/-- What the input's `const.load` of the reference at an origin finds: the path leaves its array (`ub`), or a leaf that converts.
    A global's initializer is read from the checker's table where the origin is static, from the reference's relation to the
    output's address where it is a parameter's. -/
theorem defer_load {x : Nat} {ty : Ty} {o : COrigin} {σ' : H.State} {e' : HEnv} {g : String} {P : List Nat}
    (hok : WalkOk fx S st) (hsg : SecGood S'.ctx c fx.cx) (hS : S.org.lookup x = some o)
    (hdef : (∃ linit, staticLeaf fx ty o = some linit) ∨ ∃ q, o.root = .param q)
    (hroot : ∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path)
    (hrel : ∀ l, o.exp = .ok l → ConstRel S'.ctx c ty g P (l.val S'.ctx σ' e')) :
    (∃ gl, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .oob) ∨
      ∃ gl init v₀, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .ok ty init ∧
        ginitToVal c.structs sizeFuel ty init = some v₀ := by
  rcases hdef with ⟨linit, hl⟩ | ⟨q, hq⟩
  · obtain ⟨g0, gl, hr, hdyn, hfind, hpath, hconv⟩ := staticLeaf_spec hl
    obtain ⟨rfl, rfl⟩ := hroot g0 hr hdyn
    have hgl : c.global? g = some gl := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hconv
    rw [hsg.cxStructs] at hpath hv₀
    exact .inr ⟨gl, linit, v₀, hgl, hpath, hv₀⟩
  · obtain ⟨st₀, hexpo⟩ := hok.final.expOf x o hS
    obtain ⟨l₁, hl₁⟩ : ∃ l₁, o.exp = .ok l₁ := by
      rw [hexpo, hq]
      unfold expLin
      exact expDyn_ok _ _
    obtain ⟨-, gl, hgl, hres⟩ := hrel _ hl₁
    cases hpath : evalConstPath c.structs gl.ty gl.init P with
    | oob => exact .inl ⟨gl, hgl, hpath⟩
    | invalid => rw [hpath] at hres; exact hres.elim
    | ok ty' init' =>
      rw [hpath] at hres
      obtain ⟨hty', blob, hblob, off, N, rel, bs, leaf, hsym, hoff, hbs, hsz, hleaf, -⟩ := hres
      subst hty'
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp (ginitToVal_of_encode _ _ _ _ _ hleaf)
      exact .inr ⟨gl, init', v₀, hgl, hpath, hv₀⟩

/-- A deferred aggregate load: the input loads the constant (or is `ub`); the output has no statement, and the walk records the
    load as a deferred aggregate at its reference's origin. -/
theorem aggDefer_sim {x d : Nat} {ty : Ty} {o : COrigin} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {bo : List HStmt}
    {o' : BOut H.Val H.State H.Outcome} (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st')
    (hsg : SecGood S'.ctx c fx.cx) (hd : st'.agg.lookup d = some (ty, o)) (hox : st'.org.lookup x = some o)
    (hoty : o.ty = ty) (hdef : (∃ linit, staticLeaf fx ty o = some linit) ∨ ∃ q, o.root = .param q)
    (hsn : st'.sub.lookup d = none) (hl : st'.lin = st.lin) (hf : st'.fz = st.fz) (hlc : ∀ y ∈ st'.loc, y = d ∨ y ∈ st.loc)
    (hg : o.dyn = [] ∨ x ∈ st.loc) (hv : ∃ v, e[x]? = some v) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, ty)], .constLoad ty (.var x)⟩ ρ bo o' := by
  have hS := hok.orgExt x o hox
  have hSd := hok.aggExt d (ty, o) hd
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g, P, hvv, hroot, -, hrel⟩ := hinv.org x o hS hg v hxv
  rw [hoty] at hvv hrel
  subst hvv
  have hcd : Ty.constData c.structs sizeFuel ty = true := by
    have := hok.final.orgData x o hS
    rwa [hsg.cxStructs, hoty] at this
  rcases defer_load (hok := hok) hsg hS hdef hroot hrel with ⟨gl, hgl, hpath⟩ | ⟨gl, init, v₀, hgl, hpath, hv₀⟩
  · exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpath)⟩
  · have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpath hv₀
    refine .inr (.inr ⟨[v₀], σ, e.insert d v₀, e', ρ, σ', .ok hstep, ?_, InjW.le_refl ρ, ?_, h⟩)
    · exact bindVals_single_fitsIn (ginitToVal_fitsIn _ _ _ _ _ hv₀)
    · refine hinv.insert_in (.inr (.inr (by simp [hSd]))) hl hf hlc
        (fun _ => ⟨fun o₁ ho₁ => ?_, fun ty₁ o₁ ho₁ y hy => ?_⟩) (fun o₁ ho₁ => ?_) (fun ty₁ o₁ ho₁ => ?_) (fun op hop => ?_)
      · have := (hok.final.disjOrg d (by simp [ho₁])).1
        have h2 := (hok.final.disjOrg d (by simp [ho₁])).2
        simp [hSd] at h2
      · rw [hSd] at ho₁
        cases ho₁
        rcases hg with h | h
        · rw [h] at hy; simp at hy
        · exact (hinv.locFz x h).1 o hS y hy
      · have := (hok.final.disjOrg d (by simp [ho₁])).2
        simp [hSd] at this
      · rw [hSd] at ho₁
        cases ho₁
        exact ⟨g, P, init, hroot, hrel, ⟨gl, hgl, hpath⟩, hv₀⟩
      · rw [hok.subNone hd hsn] at hop
        cases hop

/-- An aggregate load rebuilt by the output's `agg.make` tree (`A2a`): the input loads the constant; the output builds it. -/
theorem aggBuild_sim {x d : Nat} {ty : Ty} {o : COrigin} {linit : GInit} {r : Operand} {st1 : St} {bo bo1 : List HStmt}
    {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hokn : WalkOk fx S { st1 with sub := (d, r) :: st1.sub, agg := (d, (ty, o)) :: st1.agg })
    (hsg : SecGood S'.ctx c fx.cx) (hox : st.org.lookup x = some o) (hoty : o.ty = ty)
    (hleaf : staticLeaf fx ty o = some linit) (hm : matchAgg fx d sizeFuel ty linit st bo = .ok (r, st1, bo1))
    (hg : o.dyn = [] ∨ x ∈ st.loc) (hv : ∃ v, e[x]? = some v) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S { st1 with sub := (d, r) :: st1.sub, agg := (d, (ty, o)) :: st1.agg } e σ ⟨[(d, ty)], .constLoad ty (.var x)⟩ ρ bo1 o' := by
  have hS := hok.orgExt x o hox
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g, P, hvv, hroot, -, hrel⟩ := hinv.org x o hS hg v hxv
  rw [hoty] at hvv hrel
  subst hvv
  have hcd : Ty.constData c.structs sizeFuel ty = true := by
    have := hok.final.orgData x o hS
    rwa [hsg.cxStructs, hoty] at this
  rcases defer_load (hok := hok) hsg hS (.inl ⟨linit, hleaf⟩) hroot hrel with
    ⟨gl, hgl, hpath⟩ | ⟨gl, init, v₀, hgl, hpath, hv₀⟩
  · exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpath)⟩
  · have hclaim : ∀ ty' o', S.agg.lookup d = some (ty', o') →
        ∃ g' P' init', (∀ g0, o'.root = .global g0 → o'.dyn = [] → g' = g0 ∧ P' = o'.path) ∧
          (∀ l, o'.exp = .ok l → ConstRel S'.ctx c ty' g' P' (l.val S'.ctx σ' e')) ∧
          (∃ gl', c.global? g' = some gl' ∧ evalConstPath c.structs gl'.ty gl'.init P' = .ok ty' init') ∧
          ginitToVal c.structs sizeFuel ty' init' = some v₀ := by
      intro ty' o' ha
      rw [hokn.aggExt d (ty, o) (by simp [List.lookup])] at ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
      exact ⟨g, P, init, hroot, hrel, ⟨gl, hgl, hpath⟩, hv₀⟩
    obtain ⟨g0, gl0, hr0, hdyn, hfind, hpath0, hconv⟩ := staticLeaf_spec hleaf
    obtain ⟨rfl, rfl⟩ := hroot g0 hr0 hdyn
    have hgl0 : c.global? g = some gl0 := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
    rw [hgl] at hgl0
    obtain rfl := Option.some.inj hgl0
    rw [hsg.cxStructs] at hpath0
    rw [hpath0] at hpath
    cases hpath
    have hv₀' : ginitToVal fx.cx.structs sizeFuel ty linit = some v₀ := by rw [hsg.cxStructs]; exact hv₀
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpath0 hv₀
    obtain ⟨e₁, O, hrun, hev, hown, hnin, hag, hfr, hst1, hrr⟩ :=
      matchAgg_run (c' := S'.ctx) (I := I) (C' := C') sizeFuel ty linit st bo r st1 bo1 v₀ e' σ' o' hm hv₀' h
    refine .inr (.inr ⟨[v₀], σ, e.insert d v₀, e₁, ρ, σ', .ok hstep, bindVals_single_fitsIn (ginitToVal_fitsIn _ _ _ _ _ hv₀),
      InjW.le_refl ρ, ?_, hrun⟩)
    have hlin : st1.lin = st.lin := by rw [hst1]
    have hfz1 : st1.fz = st.fz := by rw [hst1]
    have hloc1 : st1.loc = st.loc := by rw [hst1]
    refine (Inv.sub_window (N := O) (key := d) (r := r) hinv hok.final hfr (fun y hy => ?_) hag
      (hokn.subExt d r (by simp [List.lookup])) (fun v' hv' => ?_) (InjW.le_refl ρ) hinv.rel ?_ hok.fzFresh
      (H.State.Ext.refl σ') hclaim).lin_eq hlin hfz1 hloc1
    · refine hokn.ownedExt (y, d) ?_
      show (y, d) ∈ st1.owned
      rw [hown]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · rw [hev] at hv'
      cases hv'
      exact ginitToVal_valRel _ _ _ _ _ _ hv₀
    · refine LinInv.of_agree hinv.lin (fun k hk => hag k fun hkO => ?_) (fun q hq => hag q fun hqO => ?_)
        (fun q hq v hv => rfl)
      · exact hnin k hkO (by simpa [St.ids] using hok.linOwned k hk)
      · have := hok.fzFresh q hq
        rw [hfr q hqO] at this
        cases this

end scalar

end Fe.Sonatina.Stage3.Place.ConstData
