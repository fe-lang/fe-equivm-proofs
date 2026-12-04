import Fe.Sonatina.Stage3.Steps.ConstDataLoad

/-!
# The deferred `obj.store` window (`s3/constdata`, `A1a` and `A1b`)

A deferred aggregate is stored by `obj.materialize.stack dst; evm_code_copy p a n` (`A1b`, the bytes at the reference's address)
or `obj.materialize.stack dst; evm_code_size; evm_code_copy p z n` (`A1a`, zeros).  `stepStore_spec` reads the accepted step,
`store_sim` is its simulation: the input writes the cells of the constant at the range of `dst`; the output copies the same bytes
from the code to the same range.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## Words and sizes -/

theorem foldlM_sizeOf_sum (structs : List (String × List Ty)) (f : Nat) :
    ∀ (tys : List Ty) (ws : List Nat) (a : Nat),
      (∀ t ∈ tys, ∀ w, words structs f t = some w → H.sizeOf structs f t = some (32 * w)) →
      tys.mapM (words structs f) = some ws →
      tys.foldlM (fun acc t => (acc + ·) <$> H.sizeOf structs f t) a = some (a + 32 * ws.sum)
  | [], ws, a, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [List.foldlM]
  | t :: tys, ws, a, hs, h => by
    simp only [List.mapM_cons] at h
    cases hw : words structs f t with
    | none => simp [hw] at h
    | some wt =>
      cases hl : tys.mapM (words structs f) with
      | none => simp [hw, hl] at h
      | some ws' =>
        simp [hw, hl] at h
        subst h
        have ht := hs t (List.mem_cons_self ..) wt hw
        have := foldlM_sizeOf_sum structs f tys ws' (a + 32 * wt) (fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')) hl
        have e1 : ((fun x => a + x) <$> H.sizeOf structs f t) = some (a + 32 * wt) := by rw [ht]; rfl
        show (((fun x => a + x) <$> H.sizeOf structs f t) >>= fun s' =>
          tys.foldlM (fun acc t' => (acc + ·) <$> H.sizeOf structs f t') s') = _
        rw [e1]
        show tys.foldlM _ (a + 32 * wt) = _
        rw [this]
        simp only [List.sum_cons]
        congr 1
        omega

/-- A type with words has the size of its words. -/
theorem sizeOf_words (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (w : Nat), words structs f ty = some w → H.sizeOf structs f ty = some (32 * w) := by
  intro f
  induction f with
  | zero =>
    intro ty w h
    cases ty <;> simp_all [words, H.sizeOf]
  | succ f ih =>
    intro ty w h
    cases ty with
    | int bits => simp_all [words, H.sizeOf]
    | array e len =>
      simp only [words, Option.map_eq_some_iff] at h
      obtain ⟨we, hwe, rfl⟩ := h
      simp only [H.sizeOf, ih e we hwe, Option.map_some]
      congr 1
      rw [Nat.mul_left_comm]
    | struct name =>
      cases hs : structs.lookup name with
      | none => simp [words, hs] at h
      | some tys =>
        simp [words, hs, Option.bind_eq_some_iff] at h
        obtain ⟨ws, hm, rfl⟩ := h
        have := foldlM_sizeOf_sum structs f tys ws 0 (fun t _ w hw => ih t w hw) hm
        simp only [H.sizeOf, hs]
        show tys.foldlM _ 0 = _
        rw [this]
        simp
    | _ => simp [words] at h


/-! ## Windows that only add the output's own ids -/

/-- The output binds ids it owns under keys of its own (a scratch pointer, an address statement): none of them one the input
    knows, and its state moves on in step with the input's: the relation holds of the new environments. -/
theorem Inv.fresh_window {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ ρ' : InjW} {e' e e'₁ : HEnv} {σ' σ σ'₁ σ₁ : H.State}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hF : Final fx S)
    (hag : ∀ x, (¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true) → e'₁[x]? = e'[x]?)
    (hle : InjW.le ρ ρ') (hσ : StRelW ρ' σ'₁ σ₁) (hlin : LinInv c' fx.refParams e'₁ st.lin) :
    Inv fx c' c S st ρ' e'₁ e σ'₁ σ₁ := by
  have hw := hinv.world hle hσ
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
  have hval : ∀ l : Lin, l.stable fx.refParams = true → l.val c' e'₁ = l.val c' e' := by
    intro l hl
    unfold Lin.val Lin.eval
    have : (l.terms.map fun t => t.2 * intWord e'₁ t.1) = l.terms.map fun t => t.2 * intWord e' t.1 := by
      apply List.map_congr_left
      intro t ht
      have : t.1 ∈ fx.refParams := stable_iff.mp hl t ht
      simp [intWord, hpar t.1 this]
    rw [this]
  exact
    { rel := hσ
      kept := fun x v' hx hf hp => by
        have hxN : ¬ ∃ k, (x, k) ∈ S.owned ∧ fx.fresh k = true := fun hxW => by rw [hW x hxW] at hf; cases hf
        rw [hag x hxN] at hx
        exact hw.kept x v' hx hf hp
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
      org := fun x o hx w hw' => by
        obtain ⟨g, P, hvv, hroot, hrel⟩ := hw.org x o hx w hw'
        exact ⟨g, P, hvv, hroot, fun l hl => by rw [hval l (hF.expStable x o l hx hl)]; exact hrel l hl⟩
      agg := fun x ty o hx w hw' => by
        obtain ⟨g, P, init, hroot, hrel, hleaf, hval'⟩ := hw.agg x ty o hx w hw'
        exact ⟨g, P, init, hroot, fun l hl => by rw [hval l (hF.aggStable x ty o l hx hl)]; exact hrel l hl, hleaf, hval'⟩
      lin := hlin }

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
      o.exp = .ok exp → linOf st1.lin a = exp →
      StoreSpec fx st ty dst aty o bo { st1 with scratch := (p, 1) :: st1.scratch } rest2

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
                        obtain ⟨⟨rfl, rfl⟩, hlin⟩ := hc
                        exact .bulk hty' hw hw0 rfl hfp hcl hsk hexp hlin
                      · cases h
                  · cases h
          · simp at h

end Fe.Sonatina.Stage3.Place.ConstData
