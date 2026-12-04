import Fe.Sonatina.Stage3.Steps.ConstDataLeaf

/-!
# The deferred `obj.store` window (`s3/constdata`, `A1a` and `A1b`)

A deferred aggregate is stored by `obj.materialize.stack dst; evm_code_copy p a n` (`A1b`, the bytes at the reference's address)
or `obj.materialize.stack dst; evm_code_size; evm_code_copy p z n` (`A1a`, zeros).  `stepStore_spec` reads the accepted step,
`store_sim` is its simulation: the input writes the cells of the constant at the range of `dst`; the output copies the same bytes
from the code to the same range.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## Windows that only add the output's own ids -/

/-- The output binds ids it owns under keys of its own (a scratch pointer, an address statement): none of them one the input
    knows, and its state moves on in step with the input's: the relation holds of the new environments. -/
theorem Inv.fresh_window {fx : Fx} {c' c : H.Ctx} {S st st₂ : St} {ρ ρ' : InjW} {e' e e'₁ : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hF : Final fx S)
    (hag : ∀ x, (¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true) → e'₁[x]? = e'[x]?)
    (hle : InjW.le ρ ρ') (hσ : StRelW ρ' σ'₁ σ₁) (hlin : LinInv c' fx.refParams st₂.fz σ'₁ e'₁ st₂.lin)
    (hfz : ∀ q ∈ st.fz, fx.fresh q = false) (hext : σ'.Ext σ'₁) (hfz₂ : st₂.fz = st.fz) (hloc₂ : st₂.loc = st.loc) :
    Inv fx c' c S st₂ ρ' e'₁ e σ'₁ σ₁ := by
  have hw := hinv.world hF hfz hext hle hσ
  have hW : ∀ x, (∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true) → fx.fresh x = true := by
    rintro x ⟨k, hk, -⟩
    exact hF.ownedFresh x (List.mem_map_of_mem (f := (·.1)) hk)
  have hnN : ∀ x, S.erased x → ¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true := by
    intro x hx hxW
    have := hF.keysFresh x hx
    rw [hW x hxW] at this
    cases this
  have hpar : ∀ p ∈ fx.refParams, e'₁[p]? = e'[p]? := fun p hp =>
    hag p (hnN p (.inl (hF.paramsOrg p hp)))
  have hagz : ∀ q, fx.fresh q = false → e'₁[q]? = e'[q]? := fun q hq =>
    hag q fun hqW => by rw [hW q hqW] at hq; cases hq
  have hP : ∀ x o, S.org.lookup x = some o → ∀ q, (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x o ho q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · exact hagz q (hF.dynOk x o ho (q, w) hw')
  have hPa : ∀ x ty o, S.agg.lookup x = some (ty, o) → ∀ q, (q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) → e'₁[q]? = e'[q]? := by
    intro x ty o ho q hq
    rcases hq with hq | ⟨w, hw'⟩
    · exact hpar q hq
    · exact hagz q (hF.aggDynOk x ty o ho (q, w) hw')
  exact
    { rel := hσ
      kept := fun x v' hx hf hp => by
        have hxN : ¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true := fun hxW => by rw [hW x hxW] at hf; cases hf
        rw [hag x hxN] at hx
        exact hw.kept x v' hx hf hp
      keptRev := fun x w hx hf hp hn => by
        obtain ⟨v', hv', hr⟩ := hw.keptRev x w hx hf hp hn
        exact ⟨v', by rw [hagz x hf]; exact hv', hr⟩
      hide := fun x hx hp => by rw [hag x (hnN x hx)]; exact hw.hide x hx hp
      sub := fun x op hop v' hv' => by
        cases op with
        | imm b n => exact hw.sub x _ hop v' hv'
        | var y =>
          have hyN : ¬ ∃ k, (y, k) ∈ S.owned ∧ fx.fresh k = true := by
            rintro ⟨k, hk, hfk⟩
            have h1 := hF.subTagged x y hop
            have hxk := hF.owned_tag h1 hk
            subst hxk
            have := hF.keysFresh x (.inr (.inl (by simp [hop])))
            rw [hfk] at this
            cases this
          exact hw.sub x _ hop v' (by simpa [H.evalOp, hag y hyN] using hv')
      org := fun x o hx hg w hw' => by
        obtain ⟨g, P, hvv, hroot, hpin, hrel⟩ := hw.org x o hx (hg.imp id fun h => hloc₂ ▸ h) w hw'
        refine ⟨g, P, hvv, hroot, hpin.env fun y hy => hP x o hx y.1 (.inr ⟨y.2, hy⟩), fun l hl => ?_⟩
        rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.expWithin x o l hx hl)
          (hP x o hx) (fun _ _ _ _ => rfl)]
        exact hrel l hl
      agg := fun x ty o hx hg w hw' => by
        obtain ⟨g, P, init, hroot, hrel, hleaf, hval'⟩ := hw.agg x ty o hx (hg.imp id fun h => hloc₂ ▸ h) w hw'
        refine ⟨g, P, init, hroot, fun l hl => ?_, hleaf, hval'⟩
        rw [Lin.val_congr_on (σ := σ'₁) (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn) (hF.aggWithin x ty o l hx hl)
          (hPa x ty o hx) (fun _ _ _ _ => rfl)]
        exact hrel l hl
      lin := hlin
      locFz := fun x hx => by rw [hfz₂]; exact hw.locFz x (hloc₂ ▸ hx) }

/-- The output's value of an operand the pass renames (or keeps) is related to the input's. -/
theorem subOp_rel {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hok : WalkOk fx S st) {a : Operand} (hnp : ∀ x, a = .var x → x ∉ fx.refParams)
    (hfr : ∀ x, a = .var x → fx.fresh x = false) {v' : H.Val} (hv' : H.evalOp e' (st.subOp a) = some v') :
    ∃ v, H.evalOp e a = some v ∧ ValRel ρ.inj v' v := by
  cases a with
  | imm b n =>
    simp only [St.subOp, H.evalOp, Option.some.injEq] at hv'
    subst hv'
    exact ⟨_, rfl, .int⟩
  | var k =>
    simp only [St.subOp] at hv'
    cases hl : st.sub.lookup k with
    | some op =>
      rw [hl] at hv'
      exact hinv.sub k op (hok.subExt k op hl) v' hv'
    | none =>
      rw [hl] at hv'
      exact hinv.kept k v' hv' (hfr k rfl) (hnp k rfl)


/-! ## The output's statements of the window -/

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- A statement that is no allocation and no call, whose `stepInst` is `ub`, halts the run with `ub`. -/
theorem exec_ub_of {e : HEnv} {st : H.State} {s : HStmt} {rest : List HStmt} {o' : BOut H.Val H.State H.Outcome}
    (hu : H.stepInst c I e st s.inst = .ub) (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (hna : ∀ ty, s.inst ≠ .base (.alloca ty)) (hnm : ∀ a, s.inst ≠ .base (.malloc a)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (h : ExecBodyO (HLang c I) C e (s :: rest) st o') : o' = .halt .ub := by
  rcases execBody_cons (c := c) (I := I) hnc h with ⟨vs, st₁, e₁, hs, hb2, hr2⟩ | ⟨x, hs, rfl⟩
  · have := hstep_of_ub hu hna hnm hno hs
    cases this
  · have := hstep_of_ub hu hna hnm hno hs
    cases this
    rfl

theorem stepInst_materialize (e : HEnv) (st : H.State) {ty : Ty} {a : Operand} {b o : Nat}
    (h : H.evalOp e a = some (.ptr b o)) : H.stepInst c I e st (.objMaterializeStack ty a) = .ok [.ptr b o] st := by
  simp [H.stepInst, h]

theorem stepInst_materialize_int (e : HEnv) (st : H.State) {ty : Ty} {a : Operand} {bits n : Nat}
    (h : H.evalOp e a = some (.int bits n)) : H.stepInst c I e st (.objMaterializeStack ty a) = .ub := by
  simp [H.stepInst, h]

theorem stepInst_codeCopyN (e : HEnv) (st : H.State) {dp off : Operand} {x v : H.Val} {n : Nat}
    (hd : H.evalOp e dp = some x) (hxs : x.isScalar = true) (ho : H.evalOp e off = some v) (hvs : v.isScalar = true) :
    H.stepInst c I e st (.base (.evm .codeCopy [dp, off, .imm 256 n])) =
      match st.range x n with
      | some r => .ok [] (st.writeBytes r (I.code.readWithPadding (st.word v) n))
      | none => .ub := by
  have himm : H.evalOp e (.imm 256 n) = some (.int 256 n) := rfl
  have hi : (H.Val.int 256 n).isScalar = true := rfl
  simp [H.stepInst, List.mapM_cons, himm, hd, ho, hxs, hvs, H.evmH, EvmOp.arity, EvmOp.memFree, H.State.word,
    H.Val.word, List.all_cons, hi]
  cases st.range x n <;> rfl

/-- A step of the output that is no allocation or call, and is `ok`, is `stepInst`'s. -/
theorem hstep_ok_inst' {e : HEnv} {σ₀ : H.State} {s : HStmt} {vs : List H.Val} {σ₁ : H.State}
    (hna : ∀ ty, s.inst ≠ .base (.alloca ty)) (hnm : ∀ a, s.inst ≠ .base (.malloc a)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (h : HStep c I e σ₀ s (.ok vs σ₁)) : H.stepInst c I e σ₀ s.inst = .ok vs σ₁ := by
  cases h with
  | ok hi => exact hi
  | alloca hs _ _ _ => exact absurd hs (hna _)
  | objAlloc hs _ _ _ => exact absurd hs (hno _)
  | malloc hs _ _ _ _ _ => exact absurd hs (hnm _)

/-- A run that gets past an `evm_code_copy` has a scalar value for its offset: the statement is stuck otherwise. -/
theorem codeCopy_operand {e : HEnv} {st : H.State} {dp off : Operand} {n : Nat} {rest : List HStmt} {x : H.Val}
    {o' : BOut H.Val H.State H.Outcome} (hd : H.evalOp e dp = some x) (hxs : x.isScalar = true)
    (h : ExecBodyO (HLang c I) C e (⟨[], .base (.evm .codeCopy [dp, off, .imm 256 n])⟩ :: rest) st o') :
    ∃ v, H.evalOp e off = some v ∧ v.isScalar = true := by
  by_contra hne
  have hstk : stuckI (H.stepInst c I e st (.base (.evm .codeCopy [dp, off, .imm 256 n]))) = true := by
    cases hv : H.evalOp e off with
    | none => simp [H.stepInst, List.mapM_cons, hd, hv, hxs, stuckI]
    | some v =>
      have hvs : v.isScalar = false := by
        cases hb : v.isScalar
        · rfl
        · exact absurd ⟨v, hv, hb⟩ hne
      have himm : H.evalOp e (.imm 256 n) = some (.int 256 n) := rfl
      simp [H.stepInst, List.mapM_cons, himm, hd, hv, hxs, hvs, stuckI]
  rcases execBody_cons (c := c) (I := I) (C := C) (by simp) h with ⟨vs, st₁, e₁, hs, -, -⟩ | ⟨x', hs, -⟩
  · have hi : H.stepInst c I e st (.base (.evm .codeCopy [dp, off, .imm 256 n])) = .ok vs st₁ :=
      hstep_ok_inst' (by simp) (by simp) (by simp) hs
    rw [hi] at hstk
    simp [stuckI] at hstk
  · cases hs with
    | exit hi => rw [hi] at hstk; simp [stuckI] at hstk
    | ub hi => rw [hi] at hstk; simp [stuckI] at hstk
    | exhausted hs _ _ _ => exact absurd hs (by simp)

theorem stepInst_codeSize (e : HEnv) (st : H.State) :
    H.stepInst c I e st (.base (.evm .codeSize [])) = .ok [.int 256 (I.code.size % 2 ^ 256)] st := by
  have hmf : (EvmOp.codeSize).memFree = true := rfl
  simp [H.stepInst, H.evmH, EvmOp.arity, hmf, H.liftFe, EvmOp.run, Fe.EVM.codesize, Fe.Sonatina.word, H.ofSonatina]
  rfl

end run


/-! ## The accepted window -/

/-- An accepted `obj.store` of a deferred aggregate: `obj.materialize.stack`, the address statements the walk takes, then the
    zero fill or the bulk copy. -/
inductive StoreSpec (fx : Fx) (st : St) (ty : Ty) (dst : Operand) (aty : Ty) (o : COrigin) (bo : List HStmt) :
    St → List HStmt → Prop
  | zero {w p z : Nat} {rest rest2 : List HStmt} {st0 st1 stA : St} :
      ty = aty → words fx.cx.structs sizeFuel ty = some w → w ≠ 0 →
      bo = ⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ :: rest → fx.fresh p = true →
      st.claim p [p] = some st0 →
      skipFresh fx st0 rest = (st1, ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩ ::
        ⟨[], .base (.evm .codeCopy [.var p, .var z, .imm 256 (32 * w)])⟩ :: rest2) →
      st1.claim p [z] = some stA → fx.cx.allowZeroFill = true → zeroLeaf fx o = true → fx.fresh z = true →
      StoreSpec fx st ty dst aty o bo { stA with scratch := (p, 1) :: (z, 1) :: stA.scratch } rest2
  | bulk {w p : Nat} {a : Operand} {exp : Lin} {rest rest2 : List HStmt} {st0 st1 : St} :
      ty = aty → words fx.cx.structs sizeFuel ty = some w → w ≠ 0 →
      bo = ⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ :: rest → fx.fresh p = true →
      st.claim p [p] = some st0 →
      skipFresh fx st0 rest = (st1, ⟨[], .base (.evm .codeCopy [.var p, a, .imm 256 (32 * w)])⟩ :: rest2) →
      o.exp = .ok exp → linOf st1.lin a = exp → addOperand fx.refParams st1.lin a = true →
      StoreSpec fx st ty dst aty o bo { st1 with scratch := (p, 1) :: st1.scratch } rest2
  | leaves {w : Nat} {linit : GInit} {st' : St} {rest : List HStmt} :
      ty = aty → words fx.cx.structs sizeFuel ty = some w → w ≠ 0 → startsLeaves (st.subOp dst) bo = true →
      (∀ x, st.subOp dst = .var x → x ∈ st.ids ∨ fx.fresh x = false) → staticLeaf fx ty o = some linit →
      matchLeaves fx sizeFuel ty linit (st.subOp dst) st bo = .ok (st', rest) → StoreSpec fx st ty dst aty o bo st' rest

theorem stepStore_spec {fx : Fx} {st st' : St} {ty aty : Ty} {dst : Operand} {o : COrigin} {bo rest : List HStmt}
    (h : stepStore fx st ty dst aty o bo = .ok (st', rest)) : StoreSpec fx st ty dst aty o bo st' rest := by
  unfold stepStore at h
  by_cases hty : (ty != aty) = true
  · rw [if_pos hty] at h
    cases h
  · rw [if_neg hty] at h
    have hty' : ty = aty := by simpa using hty
    cases hw : words fx.cx.structs sizeFuel ty with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      by_cases hn : (32 * w == 0) = true
      · rw [if_pos hn] at h
        cases h
      · rw [if_neg hn] at h
        have hw0 : w ≠ 0 := by simpa using hn
        by_cases hsl : startsLeaves (st.subOp dst) bo = true
        · rw [if_pos hsl] at h
          by_cases hbc : (!(st.subOp dst).settled fx st) = true
          · rw [if_pos hbc] at h
            cases h
          · rw [if_neg hbc] at h
            have hbase : ∀ x, st.subOp dst = .var x → x ∈ st.ids ∨ fx.fresh x = false := by
              intro x hx
              rw [hx] at hbc
              by_cases hm : x ∈ st.ids
              · exact Or.inl hm
              · right
                have hcf : (st.owned.map (·.1)).contains x = false := by
                  cases hc : (st.owned.map (·.1)).contains x
                  · rfl
                  · exact absurd (List.contains_iff_mem.mp hc) hm
                simp only [Operand.settled, hcf, Bool.false_or, Bool.not_not] at hbc
                simpa using hbc
            cases hl : staticLeaf fx ty o with
            | none => simp [hl] at h
            | some linit =>
              simp only [hl] at h
              exact .leaves hty' hw hw0 hsl hbase hl h
        rw [if_neg hsl] at h
        rcases bo with _ | ⟨⟨dsts, inst⟩, rest1⟩
        · simp at h
        · rcases dsts with _ | ⟨⟨p, T⟩, _ | ⟨d2, ds⟩⟩
          · simp at h
          · cases T <;> try (simp at h; done)
            rename_i ty2
            cases inst <;> try (simp at h; done)
            rename_i ty3 dst2
            dsimp only at h
            by_cases hm : (!(ty2 == ty && ty3 == ty && decide (dst2 = st.subOp dst) && fx.fresh p)) = true
            · rw [if_pos hm] at h
              cases h
            · rw [if_neg hm] at h
              have hm' : ((ty2 = ty ∧ ty3 = ty) ∧ dst2 = st.subOp dst) ∧ fx.fresh p = true := by simpa using hm
              obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hfp⟩ := hm'
              cases hcl : st.claim p [p] with
              | none => simp [hcl] at h
              | some st0 =>
                simp only [hcl] at h
                cases hsk : skipFresh fx st0 rest1 with
                | mk st1 rest1' =>
                  simp only [hsk] at h
                  split at h
                  · rename_i rest' z p' z' n' rest2
                    cases hcl2 : st1.claim p [z] with
                    | none => simp [hcl2] at h
                    | some stA =>
                      simp only [hcl2] at h
                      split at h
                      · next hc =>
                        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc
                        obtain ⟨⟨⟨⟨⟨hzf, hzl⟩, rfl⟩, rfl⟩, rfl⟩, hfz⟩ := hc
                        exact .zero hty' hw hw0 rfl hfp hcl hsk hcl2 hzf hzl hfz
                      · cases h
                  · rename_i rest' p' a n' rest2
                    cases hexp : o.exp with
                    | error err => rw [hexp] at h; cases h
                    | ok exp =>
                      rw [hexp] at h
                      change (if _ then _ else _) = _ at h
                      split at h
                      · next hc =>
                        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                        obtain ⟨⟨⟨rfl, rfl⟩, hlin⟩, hao⟩ := hc
                        exact .bulk hty' hw hw0 rfl hfp hcl hsk hexp hlin hao
                      · cases h
                  · cases h
          · simp at h


/-! ## The simulation -/

section store

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {S st : St}

/-- A step of the output that is no allocation or call, and is `ok`, is `stepInst`'s. -/
theorem hstep_ok_inst {c₀ : H.Ctx} {e : HEnv} {σ₀ : H.State} {s : HStmt} {vs : List H.Val} {σ₁ : H.State}
    (hna : ∀ ty, s.inst ≠ .base (.alloca ty)) (hnm : ∀ a, s.inst ≠ .base (.malloc a)) (hno : ∀ ty, s.inst ≠ .objAlloc ty)
    (h : HStep c₀ I e σ₀ s (.ok vs σ₁)) : H.stepInst c₀ I e σ₀ s.inst = .ok vs σ₁ := by
  cases h with
  | ok hi => exact hi
  | alloca hs _ _ _ => exact absurd hs (hna _)
  | objAlloc hs _ _ _ => exact absurd hs (hno _)
  | malloc hs _ _ _ _ _ => exact absurd hs (hnm _)

/-- The output's `obj.materialize.stack` of a destination and the address statements the walk takes after it: either the output
    is `ub` (the destination is an integer, in the input too), or the destination is a pointer, related to the input's, held by
    `p` in the environment the run goes on from. -/
theorem store_prefix {p : Nat} {ty : Ty} {dst : Operand} {rest1 rest1' : List HStmt} {st0 st1 : St} {ρ : InjW}
    {e' e : HEnv} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hsg : SecGood S'.ctx c fx.cx)
    (hfp : fx.fresh p = true) (hcl : st.claim p [p] = some st0) (hsk : skipFresh fx st0 rest1 = (st1, rest1'))
    (hdst : ∀ x, dst = .var x → x ∉ fx.refParams ∧ fx.fresh x = false)
    (h : ExecBodyO (HLang S'.ctx I) C' e' (⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ :: rest1) σ' o') :
    (∃ bits n, H.evalOp e dst = some (.int bits n) ∧ o' = .halt .ub) ∨
    ∃ (b' b off : Nat) (e'₂ : HEnv) (L : List (Nat × Lin)) (new : List Nat),
      ρ.inj.map b' = some b ∧ H.evalOp e dst = some (.ptr b off) ∧ e'₂[p]? = some (.ptr b' off) ∧
      ExecBodyO (HLang S'.ctx I) C' e'₂ rest1' σ' o' ∧ LinInv S'.ctx fx.refParams st.fz σ' e'₂ st1.lin ∧
      st1 = { st with lin := L, owned := new.map (fun d => (d, d)) ++ (p, p) :: st.owned } ∧
      (∀ d ∈ new, fx.fresh d = true ∧ d ∉ st.owned.map (·.1) ∧ d ≠ p) ∧
      (∀ x, x ∉ p :: new → e'₂[x]? = e'[x]?) ∧ (∀ k, (L.lookup k).isSome = true → k ∈ st.ids ∨ k ∈ new) := by
  obtain ⟨hst0, hdist, hnew0⟩ := St.claim_eq hcl
  have hpn : p ∉ st.owned.map (·.1) := fun hm => hnew0 p (by simp) (by simpa [St.ids] using hm)
  have hnp : ∀ x, dst = .var x → x ∉ fx.refParams := fun x hx => (hdst x hx).1
  have hfr : ∀ x, dst = .var x → fx.fresh x = false := fun x hx => (hdst x hx).2
  have hnc : ∀ g as, (⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ : HStmt).inst ≠ .base (.call g as) := by simp
  have hna : ∀ ty', (⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ : HStmt).inst ≠ .base (.alloca ty') := by simp
  have hnm : ∀ a, (⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ : HStmt).inst ≠ .base (.malloc a) := by simp
  have hno : ∀ ty', (⟨[(p, .ptr ty)], .objMaterializeStack ty (st.subOp dst)⟩ : HStmt).inst ≠ .objAlloc ty' := by simp
  rcases execBody_cons (c := S'.ctx) (I := I) (C := C') hnc h with ⟨vs, σ'₁, e'₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩
  · have hi := hstep_ok_inst hna hnm hno hs
    cases hx' : H.evalOp e' (st.subOp dst) with
    | none => simp [H.stepInst, hx'] at hi
    | some x' =>
      cases x' with
      | int bits n => simp [H.stepInst, hx'] at hi
      | agg fs => simp [H.stepInst, hx'] at hi
      | cref t g path => simp [H.stepInst, hx'] at hi
      | ptr b' off =>
        have hi' := stepInst_materialize (c := S'.ctx) (I := I) e' σ' (ty := ty) hx'
        have hi2 : H.stepInst S'.ctx I e' σ' (.objMaterializeStack ty (st.subOp dst)) = .ok vs σ'₁ := hi
        rw [hi'] at hi2
        simp only [IRes.ok.injEq] at hi2
        obtain ⟨rfl, rfl⟩ := hi2
        have he₁ := bindVals_single_eq hb
        subst he₁
        obtain ⟨xin, hin, hvr⟩ := subOp_rel hinv hok hnp hfr hx'
        cases hvr with
        | ptr hmap =>
          rename_i b
          have hlin0 : LinInv S'.ctx fx.refParams st.fz σ' (e'.insert p (.ptr b' off)) st0.lin := by
            rw [hst0]
            refine LinInv.of_agree hinv.lin (fun k hk => ?_) (fun q hq => ?_) (fun q hq v hv => rfl)
            · have : k ≠ p := fun hkp => hnew0 p (by simp) (hkp ▸ by simpa [St.ids] using hok.linOwned k hk)
              simp [insert_get, Ne.symm this]
            · have hq' := hok.fzFresh q hq
              have : q ≠ p := fun hqp => by rw [hqp, hfp] at hq'; cases hq'
              simp [insert_get, Ne.symm this]
          obtain ⟨e₂, hrun, hli, -, L, new, hL, hnew, hag, hlk⟩ := skipFresh_run (c' := S'.ctx) (I := I) (C' := C')
            (fz := st.fz) hok.fzFresh (fun b hb => hsg.blobSym b hb) rest1 st0 _ σ' o' (by rw [hst0]) hlin0 hr
          rw [hsk] at hrun hli hL
          simp only at hrun hli hL
          have hpnew : p ∉ new := fun hp => by
            obtain ⟨-, h2⟩ := hnew p hp
            rw [hst0] at h2
            exact h2 (by simp)
          refine .inr ⟨b', b, off, e₂, L, new, hmap, hin, ?_, hrun, hli, ?_, ?_, ?_, ?_⟩
          · rw [hag p hpnew, insert_get, if_pos rfl]
          · rw [hL, hst0]
            simp
          · intro d hd
            obtain ⟨h1, h2⟩ := hnew d hd
            rw [hst0] at h2
            refine ⟨h1, fun hm => h2 (by simp [hm]), fun hdp => h2 (by subst hdp; simp)⟩
          · intro x hx
            simp only [List.mem_cons, not_or] at hx
            rw [hag x hx.2, insert_get, if_neg (Ne.symm hx.1)]
          · intro k hk
            rcases hlk k hk with hk' | hk'
            · exact .inl (hok.linOwned k (by rw [hst0] at hk'; exact hk'))
            · exact .inr hk'
  · cases hs with
    | exit hi =>
      cases hx' : H.evalOp e' (st.subOp dst) with
      | none => simp [H.stepInst, hx'] at hi
      | some x' => cases x' <;> simp [H.stepInst, hx'] at hi
    | ub hi =>
      cases hx' : H.evalOp e' (st.subOp dst) with
      | none => simp [H.stepInst, hx'] at hi
      | some x' =>
        cases x' with
        | int bits n =>
          obtain ⟨xin, hin, hvr⟩ := subOp_rel hinv hok hnp hfr hx'
          cases hvr
          exact .inl ⟨_, _, hin, rfl⟩
        | ptr b o =>
          have := stepInst_materialize (c := S'.ctx) (I := I) e' σ' (ty := ty) hx'
          rw [this] at hi
          cases hi
        | agg fs => simp [H.stepInst, hx'] at hi
        | cref t g path => simp [H.stepInst, hx'] at hi
    | exhausted hs _ _ _ => exact absurd hs (hnm _)


/-- What the input's store of the deferred aggregate `y` needs of it: its type, its size, and its cells are the words `bs`. -/
structure AggFacts (c : H.Ctx) (ty : Ty) (y : H.Val) (w : Nat) (bs : List UInt8) : Prop where
  hType : Ty.hType c.structs sizeFuel ty = true
  fits : y.fitsIn c.structs ty = true
  size : H.sizeOf c.structs sizeFuel ty = some (32 * w)
  cells : y.cells = bs.map MByte.byte
  len : bs.length = 32 * w

theorem store_agg {v w : Nat} {ty : Ty} {o : COrigin} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {y : H.Val}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hsg : SecGood S'.ctx c fx.cx)
    (hw : words fx.cx.structs sizeFuel ty = some w) (hagg : S.agg.lookup v = some (ty, o)) (hg : o.dyn = [] ∨ v ∈ st.loc)
    (hy : e[v]? = some y) :
    ∃ (g : String) (P : List Nat) (init : GInit) (gl : HGlobal) (bs : List UInt8),
      (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
      (∀ l, o.exp = .ok l → ConstRel S'.ctx c ty g P (l.val S'.ctx σ' e')) ∧ c.global? g = some gl ∧
      evalConstPath c.structs gl.ty gl.init P = .ok ty init ∧ encodeConstWords c.structs sizeFuel ty init = some bs ∧
      AggFacts c ty y w bs := by
  obtain ⟨g, P, init, hroot, hrel, ⟨gl, hgl, hpath⟩, hval⟩ := hinv.agg v ty o hagg hg y hy
  obtain ⟨bs, hbs, hcells⟩ := ginitToVal_cells c.structs sizeFuel ty init y hval
  have hcd : Ty.constData c.structs sizeFuel ty = true := by
    have := hok.final.aggData v ty o hagg
    rwa [hsg.cxStructs] at this
  have hw' : words c.structs sizeFuel ty = some w := by rw [← hsg.cxStructs]; exact hw
  exact ⟨g, P, init, gl, bs, hroot, hrel, hgl, hpath, hbs, ⟨constData_hType _ _ _ hcd, ginitToVal_fitsIn _ _ _ _ _ hval,
    sizeOf_words _ _ _ _ hw', hcells, encodeConstWords_len c.structs sizeFuel sizeFuel ty init bs w hbs le_rfl hw'⟩⟩

theorem zeroLeaf_spec {o : COrigin} (h : zeroLeaf fx o = true) :
    ∃ g gl lty linit, o.root = .global g ∧ o.dyn = [] ∧ fx.cx.globals.find? (·.name == g) = some gl ∧
      evalConstPath fx.cx.structs gl.ty gl.init o.path = .ok lty linit ∧ GInit.isZero linit = true := by
  unfold zeroLeaf at h
  cases hr : o.root with
  | param q => simp [hr] at h
  | global g =>
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨hd, h2⟩ := h
    cases hg : fx.cx.globals.find? (·.name == g) with
    | none => simp [hg] at h2
    | some gl =>
      simp only [hg] at h2
      cases hp : evalConstPath fx.cx.structs gl.ty gl.init o.path with
      | oob => simp [hp] at h2
      | invalid => simp [hp] at h2
      | ok lty linit =>
        simp only [hp] at h2
        exact ⟨g, gl, lty, linit, rfl, List.isEmpty_iff.mp hd, hg, hp, h2⟩

theorem stepInst_objStore_agg {e : HEnv} {σ : H.State} {ty : Ty} {dst : Operand} {v : Nat} {x y : H.Val} {n : Nat}
    (hx : H.evalOp e dst = some x) (hxs : x.isScalar = true) (hy : H.evalOp e (.var v) = some y)
    (hht : Ty.hType c.structs sizeFuel ty = true) (hfit : y.fitsIn c.structs ty = true)
    (hsz : H.sizeOf c.structs sizeFuel ty = some n) :
    H.stepInst c I e σ (.objStore ty dst (.var v)) =
      match σ.range x n with
      | some r => .ok [] (σ.write r y.cells)
      | none => .ub := by
  simp only [H.stepInst, hx, hxs, hy, hht, hfit, hsz, if_true, Bool.and_self]
  cases σ.range x n <;> rfl

theorem range_int {σ : H.State} {bits k len : Nat} (h : len ≠ 0) : σ.range (.int bits k) len = none := by
  simp [H.State.range, h]


/-- The copy: the output writes the bytes `bs` from the code into the range of its pointer, the input writes the cells of the
    constant into the range of its pointer. -/
theorem store_copy {st' : St} {p w m b' b off : Nat} {a₃ : Operand} {bs : List UInt8} {rest2 : List HStmt} {e'₃ e : HEnv}
    {y : H.Val} {v : Nat} {ty : Ty} {dst : Operand} {ρ : InjW} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hrel : StRelW ρ σ' σ) (hmap : ρ.inj.map b' = some b) (hin : H.evalOp e dst = some (.ptr b off))
    (hy : e[v]? = some y) (hF : AggFacts c ty y w bs) (hp : e'₃[p]? = some (.ptr b' off))
    (ha : H.evalOp e'₃ a₃ = some (.int 256 m)) (hbytes : (I.code.readWithPadding m (32 * w)).data.toList = bs)
    (hI : ∀ σ'₁ σ₁, StRelW ρ σ'₁ σ₁ → σ'.Ext σ'₁ → Inv fx S'.ctx c S st' ρ e'₃ e σ'₁ σ₁)
    (h : ExecBodyO (HLang S'.ctx I) C' e'₃ (⟨[], .base (.evm .codeCopy [.var p, a₃, .imm 256 (32 * w)])⟩ :: rest2) σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[], .objStore ty dst (.var v)⟩ ρ rest2 o' := by
  have hd : H.evalOp e'₃ (.var p) = some (.ptr b' off) := hp
  have hstepO := stepInst_codeCopyN (c := S'.ctx) (I := I) e'₃ σ' (n := 32 * w) hd rfl ha rfl
  have hstepI := stepInst_objStore_agg (c := c) (I := I) (σ := σ) (e := e) (ty := ty) (dst := dst) (v := v) hin rfl hy
    hF.hType hF.fits hF.size
  cases hr' : σ'.range (.ptr b' off) (32 * w) with
  | none =>
    rw [hr'] at hstepO
    have hub := exec_ub_of (c := S'.ctx) (I := I) (C := C')
      (s := ⟨[], .base (.evm .codeCopy [.var p, a₃, .imm 256 (32 * w)])⟩) hstepO (by simp) (by simp) (by simp) (by simp) h
    have hr : σ.range (.ptr b off) (32 * w) = none := hrel.base.range_none (.ptr hmap) hr'
    rw [hr] at hstepI
    exact .inl ⟨.ub, Or.inl rfl, .ub hstepI⟩
  | some r' =>
    obtain ⟨r, hr, hrr⟩ := hrel.base.range_some (.ptr hmap) hr'
    rw [hr'] at hstepO
    rw [hr] at hstepI
    obtain ⟨vals, σ'₁, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := S'.ctx) (I := I) (C := C')
      (s := ⟨[], .base (.evm .codeCopy [.var p, a₃, .imm 256 (32 * w)])⟩) (by simp) (by simp) (by simp)
      (.inl ⟨_, _, hstepO⟩) h
    rw [hstepO] at hi
    simp only [IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have he₁ : e₁ = e'₃ := by
      simp only [H.bindVals] at hbd
      exact (Option.some.inj hbd).symm
    subst he₁
    have hl : (I.code.readWithPadding m (32 * w)).toList = bs := by
      rw [Reasoning.Theory.byteArray_toList_eq]; exact hbytes
    have hσ : StRelW ρ (σ'.writeBytes r' (I.code.readWithPadding m (32 * w))) (σ.write r y.cells) := by
      have : σ'.writeBytes r' (I.code.readWithPadding m (32 * w)) = σ'.write r' (bs.map MByte.byte) := by
        simp only [H.State.writeBytes, hl]
      rw [this, hF.cells]
      exact hrel.write_mapped hrr (forall₂_map_rel _ _ _ (fun _ => .byte) bs)
    refine .inr (.inr ⟨[], σ.write r y.cells, e, e₁, ρ, _, .ok hstepI, ?_, InjW.le_refl ρ, hI _ _ hσ ((H.State.Ext.refl _).writeBytes _ _), hrest⟩)
    simp [H.bindVals]


/-- The address of the bulk copy is a variable the walk knows: a form of a statement it took, or a reference parameter. -/
theorem agg_addr_shape {v : Nat} {ty : Ty} {o : COrigin} {a : Operand} {exp : Lin} {st1 : St}
    (hok : WalkOk fx S st) (hS : S.agg.lookup v = some (ty, o)) (hexp : o.exp = .ok exp) (hlin : linOf st1.lin a = exp)
    (hao : addOperand fx.refParams st1.lin a = true) :
    ∃ y, a = .var y ∧ ((st1.lin.lookup y).isSome = true ∨ y ∈ fx.refParams) := by
  cases a with
  | var y => exact ⟨y, rfl, by simpa [addOperand, List.contains_iff_mem] using hao⟩
  | imm bb n0 =>
    exfalso
    obtain ⟨st₀, hst₀⟩ := hok.final.aggExpOf v ty o hS
    rw [hexp] at hst₀
    rcases expLin_shape hst₀.symm with hb | ht
    · rw [← hlin] at hb
      simp [linOf] at hb
    · rw [← hlin] at ht
      simp [linOf] at ht


/-- A deferred aggregate's `obj.store` against the output's `obj.materialize.stack` and its copy from the code. -/
theorem store_sim {ty aty : Ty} {dst : Operand} {v : Nat} {o : COrigin} {bo rest : List HStmt} {st' : St} {ρ : InjW}
    {e' e : HEnv} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hspec : StoreSpec fx st ty dst aty o bo st' rest) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx)
    (hcode : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail)
    (hfit : fx.cx.allowZeroFill = true → I.code.size < 2 ^ 256)
    (hagg : st.agg.lookup v = some (aty, o)) (hg : o.dyn = [] ∨ v ∈ st.loc)
    (hdst : ∀ x, dst = .var x → x ∉ fx.refParams ∧ fx.fresh x = false)
    (hv : ∃ y, e[v]? = some y) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[], .objStore ty dst (.var v)⟩ ρ rest o' := by
  obtain ⟨y, hy⟩ := hv
  cases hspec with
  | @zero w p z rest1 rest2 st0 st1 stA hty hw hw0 hbo hfp hcl hsk hclz hzf hzl hfz =>
    subst hty hbo
    have hS := hok.aggExt v (ty, o) hagg
    obtain ⟨g, P, init, gl, bs, hroot, hrelc, hgl, hpath, hbs, hF⟩ := store_agg hinv hok hsg hw hS hg hy
    rcases store_prefix hinv hok hsg hfp hcl hsk hdst h with ⟨bits, n, hin, rfl⟩ |
      ⟨b', b, off, e'₂, L, new, hmap, hin, hp, hrun, hli, hst1, hnew, hag, hlk⟩
    · have := stepInst_objStore_agg (c := c) (I := I) (σ := σ) (e := e) (ty := ty) (dst := dst) (v := v) hin rfl hy
        hF.hType hF.fits hF.size
      rw [range_int (by omega)] at this
      exact .inl ⟨.ub, Or.inl rfl, .ub this⟩
    · obtain ⟨hstA, hdistz, hnewz⟩ := St.claim_eq hclz
      obtain ⟨vs, σ'₁, e'₃, hi, hbd, hrun2⟩ := exec_stmt_ok (c := S'.ctx) (I := I) (C := C')
        (s := ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩) (by simp) (by simp) (by simp)
        (.inl ⟨_, _, stepInst_codeSize (c := S'.ctx) (I := I) e'₂ σ'⟩) hrun
      rw [stepInst_codeSize] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have he₃ := bindVals_single_eq hbd
      subst he₃
      have hzst1 : z ∉ st1.ids := hnewz z (by simp)
      subst hst1
      have hzp : z ≠ p := fun hzp => hzst1 (by subst hzp; simp [St.ids])
      have hznew : z ∉ new := fun hm => hzst1 (by simp [St.ids, hm])
      have hzst : z ∉ st.ids := fun hm => hzst1 (by simp [St.ids] at hm ⊢; exact Or.inr (Or.inr hm))
      -- the zero bytes
      obtain ⟨g0, gl0, lty, linit, hr0, hd0, hfind, hpath0, hzero⟩ := zeroLeaf_spec hzl
      obtain ⟨rfl, rfl⟩ := hroot g0 hr0 hd0
      have hgl0 : c.global? g = some gl0 := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
      rw [hgl] at hgl0
      obtain rfl := Option.some.inj hgl0
      rw [hsg.cxStructs] at hpath0
      rw [hpath0] at hpath
      obtain ⟨-, hlni⟩ : lty = ty ∧ linit = init := by simpa using hpath
      rw [hlni] at hzero
      have hbz : bs = List.replicate (32 * w) 0 :=
        List.eq_replicate_iff.mpr ⟨hF.len, encodeConstWords_zero c.structs sizeFuel ty init bs hzero hbs⟩
      have hsz : I.code.size % 2 ^ 256 = I.code.size := Nat.mod_eq_of_lt (hfit hzf)
      have hbytes : (I.code.readWithPadding (I.code.size % 2 ^ 256) (32 * w)).data.toList = bs := by
        rw [hsz, hbz]; exact readWithPadding_size_zero I.code (32 * w)
      subst hstA
      refine store_copy (st' := _) (m := I.code.size % 2 ^ 256) hinv.rel hmap hin hy hF (e'₃ := e'₂.insert z _)
        (by rw [insert_get, if_neg hzp]; exact hp) (by simp [H.evalOp, insert_get]) hbytes ?_ hrun2
      intro σ'₁ σ₁ hs hext
      have hfzag : ∀ q, fx.fresh q = false → e'₂[q]? = e'[q]? := by
        intro q hq'
        refine hag q fun hm => ?_
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · rw [hfp] at hq'; cases hq'
        · rw [(hnew q hm).1] at hq'; cases hq'
      refine Inv.fresh_window hinv hok.final (fun x hx => ?_) (InjW.le_refl ρ) hs ?_ hok.fzFresh hext rfl rfl
      · by_cases hxz : x = z
        · subst hxz
          exact absurd ⟨p, hokn.ownedExt (x, p) (by simp), hfp⟩ hx
        · rw [insert_get, if_neg (Ne.symm hxz)]
          refine hag x fun hm => hx ?_
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨x, hokn.ownedExt (x, x) (by simp), hfp⟩
          · exact ⟨x, hokn.ownedExt (x, x) (by simp [hm]), (hnew x hm).1⟩
      · refine LinInv.of_agree hli (fun k hk => ?_) (fun q hq => ?_)
          (fun q hq v hv => hinv.word_stable hext (hok.fzFresh q hq) v
            (by rw [← hfzag q (hok.fzFresh q hq)]; exact hv))
        · have : k ≠ z := by
            rcases hlk k hk with hk' | hk'
            · exact fun hkz => hzst (hkz ▸ hk')
            · exact fun hkz => hznew (hkz ▸ hk')
          rw [insert_get, if_neg (Ne.symm this)]
        · have hq' := hok.fzFresh q hq
          have : q ≠ z := fun hqz => by rw [hqz, hfz] at hq'; cases hq'
          rw [insert_get, if_neg (Ne.symm this)]
  | @bulk w p a exp rest1 rest2 st0 st1 hty hw hw0 hbo hfp hcl hsk hexp hlin hao =>
    subst hty hbo
    have hS := hok.aggExt v (ty, o) hagg
    obtain ⟨g, P, init, gl, bs, hroot, hrelc, hgl, hpath, hbs, hF⟩ := store_agg hinv hok hsg hw hS hg hy
    rcases store_prefix hinv hok hsg hfp hcl hsk hdst h with ⟨bits, n, hin, rfl⟩ |
      ⟨b', b, off, e'₂, L, new, hmap, hin, hp, hrun, hli, hst1, hnew, hag, hlk⟩
    · have := stepInst_objStore_agg (c := c) (I := I) (σ := σ) (e := e) (ty := ty) (dst := dst) (v := v) hin rfl hy
        hF.hType hF.fits hF.size
      rw [range_int (by omega)] at this
      exact .inl ⟨.ub, Or.inl rfl, .ub this⟩
    · obtain ⟨ya, hay, hya⟩ := agg_addr_shape hok hS hexp hlin hao
      subst hay
      have hdx : H.evalOp e'₂ (.var p) = some (.ptr b' off) := hp
      obtain ⟨va, hev0, -⟩ := codeCopy_operand (c := S'.ctx) (I := I) (C := C') hdx rfl hrun
      obtain ⟨n_a, hva, hna⟩ := operand_var256 hli.ok hli.fresh_rp hli.params hya hev0
      subst hva
      have hev := hev0
      rw [hlin] at hna
      have hfzag : ∀ q, fx.fresh q = false → e'₂[q]? = e'[q]? := by
        intro q hq'
        refine hag q fun hm => ?_
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · rw [hfp] at hq'; cases hq'
        · rw [(hnew q hm).1] at hq'; cases hq'
      have hrel2 : ConstRel S'.ctx c ty g P n_a := by
        rw [hna, Lin.val_congr_on (σ := σ') (P := fun q => q ∈ fx.refParams ∨ ∃ w, (q, w) ∈ o.dyn)
          (hok.final.aggWithin v ty o exp hS hexp)
          (fun q hq => by
            rcases hq with hq | ⟨w', hw'⟩
            · exact hfzag q (hok.final.paramsFresh q hq)
            · exact hfzag q (hok.final.aggDynOk v ty o hS (q, w') hw')) (fun _ _ _ _ => rfl)]
        exact hrelc exp hexp
      obtain ⟨code, tail, hgr, hI0⟩ := hcode
      have hrd := constRel_readWithPadding (code := code) (tail := tail) hgr hrel2 hgl hpath hbs
      rw [hF.len, ← hI0] at hrd
      subst hst1
      refine store_copy (st' := _) (m := n_a) hinv.rel hmap hin hy hF (e'₃ := e'₂) hp hev hrd ?_ hrun
      intro σ'₁ σ₁ hs hext
      refine Inv.fresh_window hinv hok.final (fun x hx => ?_) (InjW.le_refl ρ) hs
        (hli.of_agree (fun _ _ => rfl) (fun _ _ => rfl)
          (fun q hq v hv => hinv.word_stable hext (hok.fzFresh q hq) v (by rw [← hfzag q (hok.fzFresh q hq)]; exact hv)))
        hok.fzFresh hext rfl rfl
      refine hag x fun hm => hx ?_
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨x, hokn.ownedExt (x, x) (by simp), hfp⟩
      · exact ⟨x, hokn.ownedExt (x, x) (by simp [hm]), (hnew x hm).1⟩
  | @leaves w linit _ _ hty hw hw0 hsl hbase hleaf hm =>
    subst hty
    have hS := hok.aggExt v (ty, o) hagg
    obtain ⟨g, P, init, gl, bs, hroot, hrelc, hgl, hpath, hbs, hF⟩ := store_agg hinv hok hsg hw hS hg hy
    obtain ⟨x', hx', hxs⟩ := leaf_head_scalar hsl h
    obtain ⟨xin, hin, hvr⟩ := subOp_rel hinv hok (fun x hx => (hdst x hx).1) (fun x hx => (hdst x hx).2) hx'
    have hpos : 32 * w ≠ 0 := by omega
    cases x' with
    | int bits n =>
      cases hvr
      have := stepInst_objStore_agg (c := c) (I := I) (σ := σ) (e := e) (ty := ty) (dst := dst) (v := v) hin rfl hy
        hF.hType hF.fits hF.size
      rw [range_int hpos] at this
      exact .inl ⟨.ub, Or.inl rfl, .ub this⟩
    | agg fs => simp [H.Val.isScalar] at hxs
    | cref t g' path => simp [H.Val.isScalar] at hxs
    | ptr b' off =>
      cases hvr with
      | ptr hmap =>
        rename_i b
        have hstepI := stepInst_objStore_agg (c := c) (I := I) (σ := σ) (e := e) (ty := ty) (dst := dst) (v := v) hin rfl hy
          hF.hType hF.fits hF.size
        cases hr' : σ'.range (.ptr b' off) (32 * w) with
        | none =>
          rw [hinv.rel.base.range_none (.ptr hmap) hr'] at hstepI
          exact .inl ⟨.ub, Or.inl rfl, .ub hstepI⟩
        | some r' =>
          obtain rfl := range_ptr_eq hpos hr'
          obtain ⟨r, hr, hrr⟩ := hinv.rel.base.range_some (.ptr hmap) hr'
          rw [hr] at hstepI
          obtain ⟨g0, gl0, hr0, hd0, hfind, hpath0, -⟩ := staticLeaf_spec hleaf
          obtain ⟨rfl, rfl⟩ := hroot g0 hr0 hd0
          have hgl0 : c.global? g = some gl0 := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
          rw [hgl] at hgl0
          obtain rfl := Option.some.inj hgl0
          rw [hsg.cxStructs] at hpath0
          rw [hpath0] at hpath
          obtain rfl : linit = init := by simpa using hpath
          have hbsf : encodeConstWords fx.cx.structs sizeFuel ty linit = some bs := by rw [hsg.cxStructs]; exact hbs
          have hst : fx.cx.structs = S'.ctx.structs := hsg.cxStructs.trans hsg.structs.symm
          obtain ⟨hsc, -, e'₁, hag, hrun⟩ := matchLeaves_run hst sizeFuel le_rfl ty linit (st.subOp dst) st st' _ _ w bs b' off
            e' σ' o' hm hw hbsf hw0 hx' hr' hbase h
          obtain ⟨O, rfl, hfO, -⟩ := hsc
          have hagr : ∀ x, fx.fresh x = false → e'₁[x]? = e'[x]? := by
            intro x hx
            apply hag
            by_cases hmi : x ∈ st.ids
            · exact Or.inl hmi
            · right
              intro hm'
              have hm'' : x ∈ O ∨ x ∈ st.ids := by
                simpa [St.ids, List.map_append, List.map_map, Function.comp_def] using hm'
              rcases hm'' with hO | hO
              · rw [(hfO x hO).1] at hx
                cases hx
              · exact hmi hO
          have hagw : ∀ x, (¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true) → e'₁[x]? = e'[x]? := by
            intro x hx
            apply hag
            by_cases hmi : x ∈ st.ids
            · exact Or.inl hmi
            · right
              intro hm'
              have hm'' : x ∈ O ∨ x ∈ st.ids := by
                simpa [St.ids, List.map_append, List.map_map, Function.comp_def] using hm'
              rcases hm'' with hO | hO
              · exact hx ⟨x, hokn.ownedExt (x, x) (by simp [hO]), (hfO x hO).1⟩
              · exact hmi hO
          have hσ : StRelW ρ (σ'.write (.at b' off) (bs.map MByte.byte)) (σ.write r y.cells) := by
            rw [hF.cells]
            exact hinv.rel.write_mapped hrr (forall₂_map_rel _ _ _ (fun _ => .byte) bs)
          have hext : σ'.Ext (σ'.write (.at b' off) (bs.map MByte.byte)) := (H.State.Ext.refl _).write _ _
          refine .inr (.inr ⟨[], σ.write r y.cells, e, e'₁, ρ, _, .ok hstepI, by simp [H.bindVals], InjW.le_refl ρ, ?_, hrun⟩)
          refine Inv.fresh_window hinv hok.final hagw (InjW.le_refl ρ) hσ ?_ hok.fzFresh hext rfl rfl
          exact hinv.lin.of_agree (fun k hk => hag k (Or.inl (hok.linOwned k hk))) (fun q hq => hagr q (hok.fzFresh q hq))
            (fun q hq v hv => hinv.word_stable hext (hok.fzFresh q hq) v hv)

end store

end Fe.Sonatina.Stage3.Place.ConstData
