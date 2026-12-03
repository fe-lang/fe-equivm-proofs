import Fe.Sonatina.Stage3.Steps.EvmLegBody

/-!
# EVM legalization, core tier: the windows (`s3/s7a`)

`zext`, `trunc` (masked, mask omitted), and the arithmetic of their results.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem wrap_natCast (bits W : Nat) : wrap bits (W : Int) = W % 2 ^ bits := by
  unfold wrap
  have h : (((W % 2 ^ bits : Nat)) : Int) = (W : Int) % (2 : Int) ^ bits := by push_cast; rfl
  have h2 : (((W % 2 ^ bits : Nat)) : Int).toNat = W % 2 ^ bits := Int.toNat_natCast _
  rw [h] at h2
  exact h2

theorem opBits_value {D : List (Nat × Ty)} {x : Operand} {k : Nat} (h : opBits D x = some k) :
    ∃ t, opTy D x = some t ∧ Ty.value t = true ∧ t.bits = k ∧ valOp D x = true := by
  unfold opBits at h
  split at h
  · next hv =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨t, ht, ?_, rfl, hv⟩
    have := hv
    simp only [valOp, ht, Bool.and_eq_true, Option.any_eq_true] at this
    obtain ⟨-, t', ht', hv'⟩ := this
    obtain rfl := Option.some.inj ht'
    exact hv'
  · simp at h

/-- A scalar operand of a narrow width has a value of that width. -/
theorem operand_narrow {structs D ρ} {e' e : HEnv} (hE : EnvT structs D ρ e' e) {x : Operand}
    {k : Nat} (hk : opBits D x = some k) (hk256 : k < 256) {v : H.Val} (hx : evalOp e x = some v) :
    ∃ y, v = .int k y ∧ y < 2 ^ k := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  have hf := operand_fits hE hvo ht hx
  cases t with
  | int n =>
    simp only [Ty.bits] at hbits
    subst hbits
    cases v <;> simp_all [H.Val.fitsIn, Ty.fieldTys]
  | ptr _ => simp [Ty.bits] at hbits; omega
  | _ => simp [Ty.value] at hval

theorem BoundsOk.upd {D : List (Nat × Ty)} {bnd bnd' : List (Nat × Nat)} {e : HEnv} {d : Nat}
    {v : H.Val} (hB : BoundsOk D e bnd) (hd : d ∈ D.map (·.1))
    (hext : ∀ p ∈ bnd', (p ∈ bnd ∧ p.1 ≠ d) ∨ (p.1 = d ∧ ∃ y, v = .int 256 y ∧ y < 2 ^ p.2)) :
    BoundsOk D (e.insert d v) bnd' := by
  intro p hp
  rcases hext p hp with ⟨hpb, hne⟩ | ⟨hpd, y, hy, hlt⟩
  · obtain ⟨h1, w, h2, h3⟩ := hB p hpb
    refine ⟨h1, w, ?_, h3⟩
    rw [Cfg.insert_get, if_neg (fun h => hne h.symm)]
    exact h2
  · refine ⟨hpd ▸ hd, y, ?_, hlt⟩
    rw [Cfg.insert_get, if_pos hpd.symm, hy]

theorem filter_ext {bnd : List (Nat × Nat)} {s : HStmt} {d : Nat} {τ : Ty} (hsd : s.dsts = [(d, τ)]) :
    ∀ p ∈ bnd.filter (fun p => !(s.dsts.any (·.1 == p.1))), p ∈ bnd ∧ p.1 ≠ d := by
  intro p hp
  rw [List.mem_filter] at hp
  refine ⟨hp.1, fun h => ?_⟩
  have := hp.2
  simp [hsd, h] at this

theorem stepInst_cast_pure (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : CastOp)
    (a : Operand) (ty : Ty) :
    (∀ x, H.stepInst c I e st (.base (.cast op a ty)) ≠ .exit x) ∧
      H.stepInst c I e st (.base (.cast op a ty)) ≠ .ub := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp at h

theorem stepInst_bin_pure (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : BinOp)
    (a b : Operand) :
    (∀ x, H.stepInst c I e st (.base (.bin op a b)) ≠ .exit x) ∧
      H.stepInst c I e st (.base (.bin op a b)) ≠ .ub := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp at h

theorem newBound_zext {D : List (Nat × Ty)} {s : HStmt} {d m : Nat} {x : Operand}
    (hsd : s.dsts = [(d, .int m)]) (hsi : s.inst = .base (.cast .zext x (.int m))) :
    newBound D s = if m = 256 ∧ opBits D x = some 1 then some (d, 1) else none := by
  unfold newBound
  rw [hsd, hsi]
  by_cases hm : m = 256 <;> simp [hm]

/-- The value of a narrow operand: below `2 ^ k`, so also the widening that `trunc` reads. -/
theorem zext_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w : Nat} {x : Operand}
    {m k : Nat} (hsd : s.dsts = [(d, .int m)]) (hsi : s.inst = .base (.cast .zext x (.int m)))
    (hk : opBits D x = some k) (hk1 : k = 1 ∨ narrow k = true) (hkm : k < m)
    (hm : narrow m = true ∨ m = 256) (hdl : D.lookup d = some (.int m)) (hdk : d ∈ D.map (·.1))
    (hρ : ρ d = w) {e' e : HEnv} {st : H.State} {rest' : List HStmt} {b' : (HLang c' I).BO}
    {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e) (hB : BoundsOk D e bnd)
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w, .int 256)], .base (if k == 1 then .cast .bitcast (wop ρ x) (.int 256)
        else .bin .or (wop ρ x) (.imm 256 0))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  have hk256 : k < 256 := by
    rcases hk1 with rfl | hn <;> simp [narrow] at * <;> omega
  have hm256 : m ≤ 256 := by
    rcases hm with hn | rfl
    · simp [narrow] at hn; omega
    · exact le_refl _
  have hwm : wbits m = 256 := by
    rcases hm with hn | rfl
    · simp [wbits, hn]
    · simp [wbits, narrow]
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (if k == 1 then .cast .bitcast (wop ρ x) (.int 256)
        else .bin .or (wop ρ x) (.imm 256 0))) ?_ ?_ ?_ ?_ ?_ hE h
  · intro ty; split <;> simp
  · intro a; split <;> simp
  · intro g as; split <;> simp
  · split
    · exact stepInst_cast_pure c' I e' st _ _ _
    · exact stepInst_bin_pure c' I e' st _ _ _
  · intro vs st₁ hok
    cases hx : evalOp e x with
    | none =>
      exfalso
      have hn : evalOp e' (wop ρ x) = none := by rw [evalOp_wide hE hvo, hx]; rfl
      split at hok <;> simp [H.stepInst, hn] at hok
    | some v =>
      obtain ⟨y, rfl, hy⟩ := operand_narrow hE hk hk256 hx
      have hx' : evalOp e' (wop ρ x) = some (.int (wbits k) y) := by
        rw [evalOp_wide hE hvo, hx]; rfl
      have hmw : m ∈ widths := by
        rcases hm with hn | rfl
        · simp [narrow] at hn; simp [widths]; omega
        · simp [widths]

      have hy2 : y < 2 ^ m := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hkm.le)
      have hy3 : y < 2 ^ 256 := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hk256.le)
      have hy3' : y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        simpa using hy3
      have hin : H.stepInst c I e st s.inst = .ok [.int m y] st := by
        rw [hsi]
        simp only [H.stepInst, hx, H.Val.isScalar, ite_true]
        simp [H.castVal, Ty.value, hmw, Ty.bits, H.Val.bits, H.Val.word, H.State.word, CastOp.eval,
          wrap_natCast, Nat.mod_eq_of_lt hy2]
      have hout : vs = [.int 256 y] ∧ st₁ = st := by
        by_cases hk1' : k = 1
        · subst hk1'
          have : wbits 1 = 1 := by simp [wbits, narrow]
          rw [this] at hx'
          simp only [beq_self_eq_true, ite_true, H.stepInst, hx', H.Val.isScalar] at hok
          simp [H.castVal, Ty.value, Ty.bits, H.Val.bits, H.Val.word, H.State.word, CastOp.eval,
            wrap_natCast, Nat.mod_eq_of_lt hy3', widths] at hok
          exact ⟨hok.1.symm, hok.2.symm⟩
        · have hkn : narrow k = true := by tauto
          have : wbits k = 256 := by simp [wbits, hkn]
          rw [this] at hx'
          have hkb : (k == 1) = false := by simpa using hk1'
          simp only [hkb, Bool.false_eq_true, ite_false, H.stepInst, hx', H.Val.isScalar] at hok
          simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval, H.evalOp] at hok
          exact ⟨hok.1.symm, hok.2.symm⟩
      obtain ⟨rfl, hst⟩ := hout
      refine ⟨.int m y, .int 256 y, rfl, hst, hin, ?_, ?_, ?_, ?_⟩
      · simp [norm, hwm]
      · simp [H.Val.fitsIn, hy2]
      · simp [H.Val.fitsIn, hy3']
      · refine hB.upd hdk ?_
        intro p hp
        simp only [updBounds, List.mem_append, Option.mem_toList] at hp
        rcases hp with hnb | hf
        · right
          rw [newBound_zext hsd hsi] at hnb
          split at hnb
          · next hc =>
            obtain rfl := Option.some.inj hnb
            refine ⟨rfl, y, ?_, ?_⟩
            · rw [hc.1]
            · obtain ⟨t', ht', -, hb', -⟩ := opBits_value hc.2
              rw [hk] at hc
              have : k = 1 := by have := Option.some.inj hc.2; omega
              simpa [this] using hy
          · simp at hnb
        · left; exact filter_ext hsd p hf

theorem evalOp_imm (e : HEnv) (n c : Nat) : H.evalOp e (.imm n c) = some (.int n c) := rfl

/-- A 256-bit value: an integer below `2 ^ 256`, or a pointer with an offset that is a word. -/
theorem fits_256 {structs : List (String × List Ty)} {v : H.Val} {t : Ty} (hv : Ty.value t = true)
    (hb : t.bits = 256) (h : v.fitsIn structs t = true) :
    (∃ b, v = .int 256 b ∧ b < 2 ^ 256) ∨ ∃ blk o, v = .ptr blk o := by
  cases t with
  | int n => cases v <;> simp_all [H.Val.fitsIn, Ty.bits, Ty.fieldTys]
  | ptr _ => cases v <;> simp_all [H.Val.fitsIn, Ty.fieldTys]
  | _ => simp [Ty.value] at hv

theorem trunc_in {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {x : Operand} {n : Nat}
    (hn : narrow n = true) {v : H.Val} (hx : evalOp e x = some v) (hs : v.isScalar = true) :
    H.stepInst c I e st (.base (.cast .trunc x (.int n))) = .ok [.int n (st.word v % 2 ^ n)] st := by
  have hw : n ∈ widths := by simp [narrow] at hn; simp [widths]; omega
  cases v <;> simp_all [H.stepInst, H.castVal, Ty.value, Ty.bits, CastOp.eval, wrap_natCast,
    H.Val.isScalar, H.Val.bits, H.State.word]

theorem and_out {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} {n : Nat}
    (hn : narrow n = true) {v : H.Val} (hx : evalOp e a = some v)
    (hv : (∃ b, v = .int 256 b) ∨ ∃ blk o, v = .ptr blk o) :
    H.stepInst c I e st (.base (.bin .and a (.imm 256 (2 ^ n - 1)))) =
      .ok [.int 256 (st.word v % 2 ^ n)] st := by
  have hlt : 2 ^ n ≠ 2 ^ 256 := by
    simp [narrow] at hn
    rcases hn with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide
  have hlt2 : ¬ (2 ^ n = 115792089237316195423570985008687907853269984665640564039457584007913129639936) :=
    fun h => hlt (by simpa using h)
  rcases hv with ⟨b, rfl⟩ | ⟨blk, o, rfl⟩
  · simp [H.stepInst, hx, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar, BinOp.eval,
      H.State.word, H.Val.word, Nat.and_two_pow_sub_one_eq_mod, evalOp_imm]
  · simp [H.stepInst, hx, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar, BinOp.eval,
      H.ptrBin, hlt2, H.State.word, H.Val.word, Nat.and_two_pow_sub_one_eq_mod, evalOp_imm]

theorem or_out {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a : Operand} {w : Nat}
    (hx : evalOp e a = some (.int 256 w)) :
    H.stepInst c I e st (.base (.bin .or a (.imm 256 0))) = .ok [.int 256 w] st := by
  simp [H.stepInst, hx, H.binVal, BinOp.generic, H.Val.bits, H.Val.isScalar, BinOp.eval, evalOp_imm]

theorem newBound_trunc {D : List (Nat × Ty)} {s : HStmt} {x : Operand} {ty : Ty}
    (hsi : s.inst = .base (.cast .trunc x ty)) : newBound D s = none := by
  unfold newBound
  rw [hsi]
  split <;> simp_all

/-- `trunc` of a 256-bit value to a narrow type, masked. -/
theorem trunc256_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w : Nat} {x : Operand}
    {n : Nat} (hsd : s.dsts = [(d, .int n)]) (hsi : s.inst = .base (.cast .trunc x (.int n)))
    (hk : opBits D x = some 256) (hn : narrow n = true) (hdl : D.lookup d = some (.int n))
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w) {e' e : HEnv} {st : H.State} {rest' : List HStmt}
    {b' : (HLang c' I).BO} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd)
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w, .int 256)], .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1)))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1))))
    (by simp) (by simp) (by simp) (stepInst_bin_pure c' I e' st _ _ _) ?_ hE h
  intro vs st₁ hok
  cases hx : evalOp e x with
  | none =>
    exfalso
    have hn' : evalOp e' (wop ρ x) = none := by rw [evalOp_wide hE hvo, hx]; rfl
    simp [H.stepInst, hn'] at hok
  | some v =>
    have hf := operand_fits hE hvo ht hx
    have hv256 := fits_256 hval hbits hf
    have hnv : norm v = v := by
      rcases hv256 with ⟨b, rfl, _⟩ | ⟨blk, o, rfl⟩ <;> simp [norm, wbits, narrow]
    have hx' : evalOp e' (wop ρ x) = some v := by rw [evalOp_wide hE hvo, hx]; simp [hnv]
    have hsc : v.isScalar = true := by rcases hv256 with ⟨b, rfl, _⟩ | ⟨blk, o, rfl⟩ <;> rfl
    have hv256' : (∃ b, v = .int 256 b) ∨ ∃ blk o, v = .ptr blk o := by
      rcases hv256 with ⟨b, h1, _⟩ | h2
      · exact .inl ⟨b, h1⟩
      · exact .inr h2
    rw [and_out hn hx' hv256'] at hok
    simp only [IRes.ok.injEq] at hok
    obtain ⟨rfl, hst⟩ := hok
    have hlt : st.word v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hn256 : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by simp [narrow] at hn; omega)
    refine ⟨.int n (st.word v % 2 ^ n), .int 256 (st.word v % 2 ^ n), rfl, hst.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi]; exact trunc_in hn hx hsc
    · simp [norm, wbits, hn]
    · simp [H.Val.fitsIn, hlt]
    · simp only [H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le hlt hn256
    · refine hB.upd hdk ?_
      intro p hp
      simp only [updBounds, newBound_trunc hsi, Option.toList_none, List.nil_append] at hp
      exact .inl (filter_ext hsd p hp)

/-- `trunc` with the mask omitted: the operand is bounded below `2 ^ n` by the block. -/
theorem trunc_omit_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w : Nat} {x : Operand}
    {n : Nat} (hsd : s.dsts = [(d, .int n)]) (hsi : s.inst = .base (.cast .trunc x (.int n)))
    (hk : opBits D x = some 256) (hn : narrow n = true) (hdl : D.lookup d = some (.int n))
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w) {e' e : HEnv} {st : H.State} {rest' : List HStmt}
    {b' : (HLang c' I).BO} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) (hfit : fitsLocally bnd x n = true)
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  refine win1_sim hinj hsd hdl hdk hρ (i' := .base (.bin .or (wop ρ x) (.imm 256 0)))
    (by simp) (by simp) (by simp) (stepInst_bin_pure c' I e' st _ _ _) ?_ hE h
  intro vs st₁ hok
  -- the operand is an integer below `2 ^ n`
  obtain ⟨y, hx, hy⟩ : ∃ y, evalOp e x = some (.int 256 y) ∧ y < 2 ^ n := by
    cases x with
    | var x₀ =>
      simp only [fitsLocally, Option.any_eq_true, decide_eq_true_eq] at hfit
      obtain ⟨k₀, hlk, hle⟩ := hfit
      obtain ⟨-, y, hy1, hy2⟩ := hB (x₀, k₀) (Steps.mem_of_lookup hlk)
      exact ⟨y, hy1, Nat.lt_of_lt_of_le hy2 (Nat.pow_le_pow_right (by decide) hle)⟩
    | imm n₀ c₀ =>
      simp only [fitsLocally, decide_eq_true_eq] at hfit
      have : n₀ = 256 := by
        simp only [opBits, valOp, opTy, immOk, Bool.and_eq_true, Option.any_eq_true] at hk
        split at hk <;> simp_all [Ty.bits]
      subst this
      exact ⟨c₀, rfl, hfit⟩
  have hx' : evalOp e' (wop ρ x) = some (.int 256 y) := by
    rw [evalOp_wide hE hvo, hx]; simp [norm, wbits, narrow]
  rw [or_out hx'] at hok
  simp only [IRes.ok.injEq] at hok
  obtain ⟨rfl, hst⟩ := hok
  have hn256 : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by simp [narrow] at hn; omega)
  have hsc : (H.Val.int 256 y).isScalar = true := rfl
  refine ⟨.int n y, .int 256 y, rfl, hst.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsi]
    have := trunc_in (c := c) (I := I) (st := st) hn hx hsc
    simpa [H.State.word, H.Val.word, Nat.mod_eq_of_lt hy] using this
  · simp [norm, wbits, hn]
  · simp [H.Val.fitsIn, hy]
  · simp only [H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le hy hn256
  · refine hB.upd hdk ?_
    intro p hp
    simp only [updBounds, newBound_trunc hsi, Option.toList_none, List.nil_append] at hp
    exact .inl (filter_ext hsd p hp)

/-- `trunc` of a narrow value: `or` into a temporary, then the mask. -/
theorem trunc_narrow_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d w₁ w₂ : Nat} {x : Operand}
    {n k : Nat} (hsd : s.dsts = [(d, .int n)]) (hsi : s.inst = .base (.cast .trunc x (.int n)))
    (hk : opBits D x = some k) (hkn : narrow k = true) (hn : narrow n = true)
    (hdl : D.lookup d = some (.int n)) (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w₂)
    (hw₁ : ∀ x ∈ D.map (·.1), ρ x ≠ w₁) {e' e : HEnv} {st : H.State} {rest' : List HStmt}
    {b' : (HLang c' I).BO} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd)
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w₁, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ ::
        ⟨[(w₂, .int 256)], .base (.bin .and (.var w₁) (.imm 256 (2 ^ n - 1)))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value hk
  have hk256 : k < 256 := by simp [narrow] at hkn; omega
  have hn256 : n < 256 := by simp [narrow] at hn; omega
  refine win2t_sim hinj hsd hdl hdk hρ hw₁ (i₁ := .base (.bin .or (wop ρ x) (.imm 256 0)))
    (i₂ := .base (.bin .and (.var w₁) (.imm 256 (2 ^ n - 1))))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (stepInst_bin_pure c' I e' st _ _ _) (fun _ => stepInst_bin_pure c' I _ st _ _ _) ?_ hE h
  intro vs₁ st₁ hok₁
  cases hx : evalOp e x with
  | none =>
    exfalso
    have hn' : evalOp e' (wop ρ x) = none := by rw [evalOp_wide hE hvo, hx]; rfl
    simp [H.stepInst, hn'] at hok₁
  | some v =>
    obtain ⟨y, rfl, hy⟩ := operand_narrow hE hk hk256 hx
    have hx' : evalOp e' (wop ρ x) = some (.int 256 y) := by
      rw [evalOp_wide hE hvo, hx]; simp [norm, wbits, hkn]
    rw [or_out hx'] at hok₁
    simp only [IRes.ok.injEq] at hok₁
    obtain ⟨rfl, hst₁⟩ := hok₁
    have hy3 : y < 2 ^ 256 := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hk256.le)
    refine ⟨.int 256 y, rfl, hst₁.symm, by simpa [H.Val.fitsIn] using hy3, ?_⟩
    intro vs₂ st₂ hok₂
    have hw : evalOp (e'.insert w₁ (.int 256 y)) (.var w₁) = some (.int 256 y) := by
      simp [H.evalOp, Cfg.insert_get]
    rw [and_out (c := c') (I := I) (st := st) hn hw (Or.inl ⟨y, rfl⟩)] at hok₂
    simp only [IRes.ok.injEq] at hok₂
    obtain ⟨rfl, hst₂⟩ := hok₂
    have hlt : y % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hn256' : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn256.le
    have hsc : (H.Val.int k y).isScalar = true := rfl
    refine ⟨.int n (y % 2 ^ n), .int 256 (y % 2 ^ n), rfl, hst₂.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi]
      have := trunc_in (c := c) (I := I) (st := st) hn hx hsc
      simpa [H.State.word, H.Val.word] using this
    · simp [norm, wbits, hn]
    · simp [H.Val.fitsIn, hlt]
    · simp only [H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le hlt hn256'
    · refine hB.upd hdk ?_
      intro p hp
      simp only [updBounds, newBound_trunc hsi, Option.toList_none, List.nil_append] at hp
      exact .inl (filter_ext hsd p hp)

end Fe.Sonatina.Stage3.Place.EvmLeg
