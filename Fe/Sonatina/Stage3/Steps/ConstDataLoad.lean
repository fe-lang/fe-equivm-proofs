import Fe.Sonatina.Stage3.Steps.ConstDataRef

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

end scalar

end Fe.Sonatina.Stage3.Place.ConstData
