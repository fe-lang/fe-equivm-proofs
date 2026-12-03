import Fe.Sonatina.Stage3.Steps.EvmLegWinN

/-!
# EVM legalization, core tier: the windows of `umulo` (`s3/s7a`)

`(r, f) = umulo a b` at 256 bits is, for a constant `2^k`, `shl k x`, `shr (256 - k) x`, `ne _ 0`
(`mulpWin`), and otherwise `mul`, `ne b 0`, `evm_udiv r b`, `ne _ a`, `and` (`mulWin`).  Both
compute the product with `mul`/`shl` (an integer for a pointer operand too, as `umulo` does) and
the flag from the words, so no pointer's origin is in question.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem wrap_mul_nat (bits a b : Nat) : wrap bits ((a : Int) * (b : Int)) = a * b % 2 ^ bits := by
  rw [← Nat.cast_mul]; exact wrap_natCast bits (a * b)

theorem word_int (st : H.State) (n a : Nat) : st.word (.int n a) = a := rfl

theorem wrap_shl (bits b k : Nat) : wrap bits ((b : Int) <<< k) = b * 2 ^ k % 2 ^ bits := by
  rw [Int.shiftLeft_eq]
  have := wrap_mul_nat bits b (2 ^ k)
  push_cast at this
  exact this

/-! ## The values -/

theorem binVal_mul {st : H.State} {x y : H.Val} (hx : W256 x) (hy : W256 y) :
    H.binVal st .mul x y = some (.int 256 (st.word x * st.word y % 2 ^ 256)) := by
  rcases hx with ⟨a, rfl, ha⟩ | ⟨b₁, o₁, rfl, ho₁⟩ <;> rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩ <;>
    simp [H.binVal, BinOp.generic, H.Val.bits, ptrBin, BinOp.eval, wrap_mul_nat, word_int]

theorem binVal_udiv {st : H.State} {x y : H.Val} (hx : W256 x) (hy : W256 y) :
    H.binVal st .evmUdiv x y =
      some (.int 256 (if st.word y = 0 then 0 else st.word x / st.word y)) := by
  rcases hx with ⟨a, rfl, ha⟩ | ⟨b₁, o₁, rfl, ho₁⟩ <;> rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩ <;>
    simp [H.binVal, BinOp.generic, H.Val.bits, ptrBin, BinOp.eval, word_int] <;> rfl

theorem binVal_shl {st : H.State} {y : H.Val} {k : Nat} (hy : W256 y) (hk : k < 256) :
    H.binVal st .shl (.int 256 k) y = some (.int 256 (st.word y * 2 ^ k % 2 ^ 256)) := by
  have hk' : ¬ 256 ≤ k := by omega
  rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩ <;>
    simp [H.binVal, BinOp.generic, H.Val.bits, ptrBin, BinOp.eval, hk', wrap_shl, word_int]

theorem binVal_shr {st : H.State} {y : H.Val} {j : Nat} (hy : W256 y) (hj : j < 256) :
    H.binVal st .shr (.int 256 j) y = some (.int 256 (st.word y / 2 ^ j)) := by
  have hj' : ¬ 256 ≤ j := by omega
  rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩ <;>
    simp [H.binVal, BinOp.generic, H.Val.bits, ptrBin, BinOp.eval, hj', Nat.shiftRight_eq_div_pow,
      word_int]

theorem binVal_and1 {st : H.State} {u v : Nat} :
    H.binVal st .and (.int 1 u) (.int 1 v) = some (.int 1 (u &&& v)) := by
  simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval]

/-- An instruction's result, the operands known: the values `binVal` gives. -/
theorem bin_inv {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {A B : Operand}
    {x y : H.Val} {vs : List H.Val} {st₁ : H.State} (hA : evalOp e A = some x)
    (hB : evalOp e B = some y) (hx : x.isScalar = true) (hy : y.isScalar = true)
    (h : H.stepInst c I e st (.base (.bin op A B)) = .ok vs st₁) :
    ∃ v, H.binVal st op x y = some v ∧ vs = [v] ∧ st₁ = st := by
  cases hbv : H.binVal st op x y with
  | none => simp [H.stepInst, hA, hB, hx, hy, hbv] at h
  | some v =>
    simp [H.stepInst, hA, hB, hx, hy, hbv] at h
    exact ⟨v, rfl, h.1.symm, h.2.symm⟩

theorem cmp_inv {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : CmpOp} {A B : Operand}
    {x y : H.Val} {vs : List H.Val} {st₁ : H.State} (hA : evalOp e A = some x)
    (hB : evalOp e B = some y) (hx : x.isScalar = true) (hy : y.isScalar = true)
    (hbits : x.bits = y.bits) (h : H.stepInst c I e st (.base (.cmp op A B)) = .ok vs st₁) :
    vs = [.int 1 (if op.eval x.bits (st.word x) (st.word y) then 1 else 0)] ∧ st₁ = st := by
  simp [H.stepInst, hA, hB, hx, hy, hbits] at h
  exact ⟨by rw [hbits]; exact h.1.symm, h.2.symm⟩

/-- `umulo` on two words. -/
theorem umulo_step {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a b : Operand}
    {x y : H.Val} (hA : evalOp e a = some x) (hB : evalOp e b = some y) (hx : x.isScalar = true)
    (hy : y.isScalar = true) (hx256 : x.bits = 256) (hy256 : y.bits = 256) :
    H.stepInst c I e st (.base (.ovf .umulo a b)) =
      .ok [.int 256 (st.word x * st.word y % 2 ^ 256),
        .int 1 (if 2 ^ 256 ≤ st.word x * st.word y then 1 else 0)] st := by
  simp [H.stepInst, hA, hB, hx, hy, hx256, hy256, OvfOp.eval, wrap_mul_nat]

/-! ## The flags -/

theorem mulo_flag {X Y : Nat} (hX : X < 2 ^ 256) (hY : Y < 2 ^ 256) :
    ((if (Y != 0) = true then 1 else 0) &&&
      (if ((if Y = 0 then 0 else X * Y % 2 ^ 256 / Y) != X) = true then 1 else 0) : Nat) =
      if 2 ^ 256 ≤ X * Y then 1 else 0 := by
  by_cases hY0 : Y = 0
  · subst hY0; simp
  · have hYp : 0 < Y := Nat.pos_of_ne_zero hY0
    have hy' : (Y != 0) = true := by simp [hY0]
    rw [if_neg hY0]
    by_cases hov : 2 ^ 256 ≤ X * Y
    · have hne : X * Y % 2 ^ 256 / Y ≠ X := by
        intro heq
        have h1 : X * Y % 2 ^ 256 / Y * Y ≤ X * Y % 2 ^ 256 := Nat.div_mul_le_self _ _
        rw [heq] at h1
        have h2 := Nat.mod_lt (X * Y) (Nat.two_pow_pos 256)
        omega
      have hq : (X * Y % 2 ^ 256 / Y != X) = true := by simpa using hne
      rw [if_pos hy', if_pos hq, if_pos hov]
      rfl
    · have hlt : X * Y < 2 ^ 256 := by omega
      have hq : (X * Y % 2 ^ 256 / Y != X) = false := by
        rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hYp]
        simp
      rw [if_pos hy', hq, if_neg hov]
      rfl

theorem mulp_flag {X k : Nat} (hX : X < 2 ^ 256) (hk : k < 256) :
    (if (X / 2 ^ (256 - k) != 0) = true then 1 else 0) = (if 2 ^ 256 ≤ X * 2 ^ k then 1 else 0) := by
  have hP : 0 < 2 ^ (256 - k) := Nat.two_pow_pos _
  have hQ : 0 < 2 ^ k := Nat.two_pow_pos _
  have hPQ : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hiff : (X / 2 ^ (256 - k) ≠ 0) ↔ 2 ^ 256 ≤ X * 2 ^ k := by
    rw [← hPQ]
    constructor
    · intro h
      have : 2 ^ (256 - k) ≤ X := by
        by_contra hlt
        exact h (Nat.div_eq_of_lt (by omega))
      exact Nat.mul_le_mul_right _ this
    · intro h
      have : 2 ^ (256 - k) ≤ X := Nat.le_of_mul_le_mul_right h hQ
      exact (Nat.div_pos this hP).ne'
  by_cases h1 : X / 2 ^ (256 - k) = 0
  · have h2 : ¬ 2 ^ 256 ≤ X * 2 ^ k := fun h => hiff.mpr h h1
    have h3 : (X / 2 ^ (256 - k) != 0) = false := by simp [h1]
    rw [h3, if_neg h2]
    rfl
  · have h2 := hiff.mp h1
    have h3 : (X / 2 ^ (256 - k) != 0) = true := by simpa using h1
    rw [h3, if_pos h2]
    rfl

theorem pow2Imm_spec {o : Operand} {k : Nat} (h : pow2Imm o = some k) :
    o = .imm 256 (2 ^ k) ∧ 1 < 2 ^ k := by
  cases o with
  | var x => simp [pow2Imm] at h
  | imm n c =>
    by_cases hn : n = 256
    · subst hn
      simp only [pow2Imm] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        simp only [Option.some.injEq] at h
        subst h
        rw [← hc.2]
        exact ⟨rfl, hc.1⟩
      · simp at h
    · simp [pow2Imm, hn] at h

theorem opBits_imm256 {D : List (Nat × Ty)} {k : Nat} (hk : k < 2 ^ 256) :
    opBits D (.imm 256 k) = some 256 := by
  have : immOk (.imm 256 k) = true := by
    unfold immOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, hk⟩
  have hw : 256 ∈ widths := by decide
  simp [opBits, valOp, this, opTy, Ty.value, Ty.bits, hw]

theorem evalOp_wop_tmp {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' : HEnv} {a : Operand} {w : Nat}
    {v : H.Val} (hv : valOp D a = true) (hw : ∀ x ∈ D.map (·.1), ρ x ≠ w) :
    evalOp (e'.insert w v) (wop ρ a) = evalOp e' (wop ρ a) := by
  cases a with
  | var x =>
    simp only [valOp, opTy, Bool.and_eq_true, Option.any_eq_true] at hv
    obtain ⟨-, τ, hτ, -⟩ := hv
    have := hw x (mem_decls_of_lookup hτ)
    simp [wop, H.evalOp, Cfg.insert_get, Ne.symm this]
  | imm n c => rfl

theorem umulo_pow2_step {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a b x : Operand}
    {xv : H.Val} {k : Nat} (hx : evalOp e x = some xv) (hxv : W256 xv)
    (hroles : (b = .imm 256 (2 ^ k) ∧ x = a) ∨ (a = .imm 256 (2 ^ k) ∧ x = b)) :
    H.stepInst c I e st (.base (.ovf .umulo a b)) =
      .ok [.int 256 (st.word xv * 2 ^ k % 2 ^ 256),
        .int 1 (if 2 ^ 256 ≤ st.word xv * 2 ^ k then 1 else 0)] st := by
  rcases hroles with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [umulo_step (x := xv) (y := .int 256 (2 ^ k)) hx rfl hxv.isScalar rfl hxv.bits rfl]
    rfl
  · rw [umulo_step (x := .int 256 (2 ^ k)) (y := xv) rfl hx rfl hxv.isScalar rfl hxv.bits]
    simp only [word_int, Nat.mul_comm (2 ^ k) (st.word xv)]


theorem ev_ne {e₀ : HEnv} {w x : Nat} {v : H.Val} (h : w ≠ x) :
    evalOp (e₀.insert w v) (.var x) = evalOp e₀ (.var x) := by
  simp [H.evalOp, Cfg.insert_get, h]

theorem ev_eq {e₀ : HEnv} {w : Nat} {v : H.Val} : evalOp (e₀.insert w v) (.var w) = some v := by
  simp [H.evalOp, Cfg.insert_get]

/-- `umulo a b` with no power-of-two constant, and its five-statement window. -/
theorem mulo_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d f r nz q cc f' : Nat}
    {a b : Operand} (hsd : s.dsts = [(d, .int 256), (f, .int 1)])
    (hsi : s.inst = .base (.ovf .umulo a b)) (ha : opBits D a = some 256)
    (hb : opBits D b = some 256) (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int 256)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = r) (hρ₂ : ρ f = f')
    (hT : ∀ w ∈ [nz, q, cc], ∀ x ∈ D.map (·.1), ρ x ≠ w) (hnd : [nz, q, cc].Nodup)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (mulWin ρ r nz q cc f' a b ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hva⟩ := opBits_value ha
  obtain ⟨t₂, ht₂, hval₂, hbits₂, hvb⟩ := opBits_value hb
  have hTnz := hT nz (by simp)
  have hTq := hT q (by simp)
  have hTcc := hT cc (by simp)
  have hrnz : r ≠ nz := hρ₁ ▸ hTnz d hdk₁
  have hrq : r ≠ q := hρ₁ ▸ hTq d hdk₁
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨hnq, hncc⟩, hqcc⟩ := hnd
  have hws : ∀ w ∈ mulWin ρ r nz q cc f' a b, WinStmt c' I w := by
    intro w hw
    simp only [mulWin, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_cmp c' I _ _ _ _ _
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_cmp c' I _ _ _ _ _
    · exact winStmt_bin c' I _ _ _ _ _
  refine winN_sim2 hinj hsd (newBound_two hsd) hws hE hB ?_ h
  intro e'₁ hrun
  simp only [mulWin] at hrun
  cases hrun with
  | cons _ _ _ v₁ h1 hf1 hr1 =>
  cases hr1 with
  | cons _ _ _ v₂ h2 hf2 hr2 =>
  cases hr2 with
  | cons _ _ _ v₃ h3 hf3 hr3 =>
  cases hr3 with
  | cons _ _ _ v₄ h4 hf4 hr4 =>
  cases hr4 with
  | cons _ _ _ v₅ h5 hf5 hr5 =>
  cases hr5 with
  | nil =>
  -- the product
  obtain ⟨x, y, v1', hxe, hye, hx, hy, hxo, hyo, hbin, hvv, -⟩ := bin_out hE ha hb h1
  have hv1 : v₁ = .int 256 (st.word x * st.word y % 2 ^ 256) :=
    (List.cons.inj hvv).1.trans (Option.some.inj (hbin.symm.trans (binVal_mul hx hy)))
  subst hv1
  -- `ne b 0`
  have hB2 : evalOp (e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))) (wop ρ b) = some y := by
    rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁]; exact hyo
  obtain ⟨hv2, -⟩ := cmp_inv hB2 (show evalOp _ (.imm 256 0) = some (.int 256 0) from rfl)
    hy.isScalar rfl (by rw [hy.bits]; rfl) h2
  have hv2' : v₂ = .int 1 (if (st.word y != 0) = true then 1 else 0) := by
    have := (List.cons.inj hv2).1
    simpa [CmpOp.eval, H.State.word, H.Val.word] using this
  -- `evm_udiv r b`
  have hA3 : evalOp ((e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))).insert nz v₂)
      (.var r) = some (.int 256 (st.word x * st.word y % 2 ^ 256)) := by
    rw [ev_ne hrnz.symm]; exact ev_eq
  have hB3 : evalOp ((e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))).insert nz v₂)
      (wop ρ b) = some y := by
    rw [evalOp_wop_tmp hvb hTnz, evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁]; exact hyo
  obtain ⟨v3', hb3, hvv3, -⟩ := bin_inv hA3 hB3 rfl hy.isScalar h3
  have hv3 : v₃ = .int 256 (if st.word y = 0 then 0 else st.word x * st.word y % 2 ^ 256 / st.word y) := by
    have := Option.some.inj (hb3.symm.trans
      (binVal_udiv (W256.int (Nat.mod_lt _ (Nat.two_pow_pos 256))) hy))
    rw [(List.cons.inj hvv3).1, this]
    rfl
  -- `ne q a`
  have hA4 : evalOp (((e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))).insert nz v₂).insert q v₃)
      (.var q) = some v₃ := ev_eq
  have hB4 : evalOp (((e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))).insert nz v₂).insert q v₃)
      (wop ρ a) = some x := by
    rw [evalOp_wop_tmp hva hTq, evalOp_wop_tmp hva hTnz, evalOp_wop_insert hinj hva had hdk₁ hρ₁]
    exact hxo
  obtain ⟨hv4, -⟩ := cmp_inv hA4 hB4 (by rw [hv3]; rfl) hx.isScalar (by rw [hv3, hx.bits]; rfl) h4
  have hv4' : v₄ = .int 1 (if ((if st.word y = 0 then 0 else st.word x * st.word y % 2 ^ 256 / st.word y)
      != st.word x) = true then 1 else 0) := by
    have := (List.cons.inj hv4).1
    simpa [CmpOp.eval, hv3, H.State.word, H.Val.word] using this
  -- `and nz c`
  have hA5 : evalOp ((((e'.insert r (.int 256 (st.word x * st.word y % 2 ^ 256))).insert nz v₂).insert q v₃).insert cc v₄)
      (.var nz) = some v₂ := by
    rw [ev_ne (Ne.symm hncc), ev_ne (Ne.symm hnq)]; exact ev_eq
  obtain ⟨v5', hb5, hvv5, -⟩ := bin_inv hA5 ev_eq (by rw [hv2']; rfl) (by rw [hv4']; rfl) h5
  have hv5 : v₅ = .int 1 ((if (st.word y != 0) = true then 1 else 0) &&&
      (if ((if st.word y = 0 then 0 else st.word x * st.word y % 2 ^ 256 / st.word y)
        != st.word x) = true then 1 else 0)) := by
    rw [hv2', hv4'] at hb5
    rw [(List.cons.inj hvv5).1]
    exact Option.some.inj (hb5.symm.trans binVal_and1)
  rw [mulo_flag hx.lt hy.lt] at hv5
  -- the input
  have hin := umulo_step (c := c) (I := I) (st := st) hxe hye hx.isScalar hy.isScalar hx.bits hy.bits
  have hRlt : st.word x * st.word y % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
  have hf1' : (H.Val.int 256 (st.word x * st.word y % 2 ^ 256)).fitsIn c.structs (.int 256) = true :=
    (W256.int hRlt).fits
  refine ⟨.int 256 (st.word x * st.word y % 2 ^ 256),
    .int 1 (if 2 ^ 256 ≤ st.word x * st.word y then 1 else 0), ?_, hf1', fits_flag _, ?_⟩
  · rw [hsi]; exact hin
  · refine EnvT.insert_eq (EnvT.insert_tmp (EnvT.insert_tmp (EnvT.insert_tmp
      (EnvT.insert_eq hE hinj hdl₁ hf1' hρ₁ hdk₁ (W256.int hRlt).norm.symm) hTnz _) hTq _) hTcc _)
      hinj hdl₂ (fits_flag _) hρ₂ hdk₂ ?_
    rw [norm_flag]
    exact hv5

/-- `umulo x 2^k` (or `umulo 2^k x`), and its window of three statements. -/
theorem mulp_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d f r hi f' : Nat}
    {a b x : Operand} {k : Nat} (hsd : s.dsts = [(d, .int 256), (f, .int 1)])
    (hsi : s.inst = .base (.ovf .umulo a b)) (hx : opBits D x = some 256) (hxd : x ≠ .var d)
    (hroles : (b = .imm 256 (2 ^ k) ∧ x = a) ∨ (a = .imm 256 (2 ^ k) ∧ x = b))
    (hk1 : 1 < 2 ^ k) (hk : k < 256) (hdl₁ : D.lookup d = some (.int 256))
    (hdl₂ : D.lookup f = some (.int 1)) (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1))
    (hρ₁ : ρ d = r) (hρ₂ : ρ f = f') (hT : ∀ w ∈ [hi], ∀ x ∈ D.map (·.1), ρ x ≠ w)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (mulpWin ρ r hi f' x k ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvx⟩ := opBits_value hx
  have hThi := hT hi (by simp)
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp at hk1
    · exact h0
  have hk256 : k < 2 ^ 256 := lt_trans hk (Nat.lt_two_pow_self (n := 256))
  have hws : ∀ w ∈ mulpWin ρ r hi f' x k, WinStmt c' I w := by
    intro w hw
    simp only [mulpWin, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_cmp c' I _ _ _ _ _
  refine winN_sim2 hinj hsd (newBound_two hsd) hws hE hB ?_ h
  intro e'₁ hrun
  simp only [mulpWin] at hrun
  cases hrun with
  | cons _ _ _ v₁ h1 hf1 hr1 =>
  cases hr1 with
  | cons _ _ _ v₂ h2 hf2 hr2 =>
  cases hr2 with
  | cons _ _ _ v₃ h3 hf3 hr3 =>
  cases hr3 with
  | nil =>
  -- `shl k x`
  obtain ⟨p, xv, v1', hpe, hxe, hp, hxw, hpo, hxo, hbin, hvv, -⟩ :=
    bin_out (a := .imm 256 k) (b := x) hE (opBits_imm256 hk256) hx h1
  obtain rfl : p = .int 256 k := (Option.some.inj hpe).symm
  have hv1 : v₁ = .int 256 (st.word xv * 2 ^ k % 2 ^ 256) :=
    (List.cons.inj hvv).1.trans (Option.some.inj (hbin.symm.trans (binVal_shl hxw hk)))
  subst hv1
  -- `shr (256 - k) x`
  have hB2 : evalOp (e'.insert r (.int 256 (st.word xv * 2 ^ k % 2 ^ 256))) (wop ρ x) = some xv := by
    rw [evalOp_wop_insert hinj hvx hxd hdk₁ hρ₁]; exact hxo
  obtain ⟨v2', hb2, hvv2, -⟩ := bin_inv (show evalOp _ (.imm 256 (256 - k)) = some (.int 256 (256 - k)) from rfl)
    hB2 rfl hxw.isScalar h2
  have hv2 : v₂ = .int 256 (st.word xv / 2 ^ (256 - k)) :=
    (List.cons.inj hvv2).1.trans (Option.some.inj (hb2.symm.trans (binVal_shr hxw (by omega))))
  -- `ne hi 0`
  obtain ⟨hv3, -⟩ := cmp_inv (ev_eq (e₀ := e'.insert r (.int 256 (st.word xv * 2 ^ k % 2 ^ 256))) (w := hi) (v := v₂))
    (show evalOp _ (.imm 256 0) = some (.int 256 0) from rfl) (by rw [hv2]; rfl) rfl
    (by rw [hv2]; rfl) h3
  have hv3' : v₃ = .int 1 (if (st.word xv / 2 ^ (256 - k) != 0) = true then 1 else 0) := by
    have := (List.cons.inj hv3).1
    simpa [CmpOp.eval, hv2, H.State.word, H.Val.word] using this
  rw [mulp_flag hxw.lt hk] at hv3'
  -- the input
  have hin := umulo_pow2_step (c := c) (I := I) (st := st) (a := a) (b := b) hxe hxw hroles
  have hRlt : st.word xv * 2 ^ k % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
  have hf1' : (H.Val.int 256 (st.word xv * 2 ^ k % 2 ^ 256)).fitsIn c.structs (.int 256) = true :=
    (W256.int hRlt).fits
  refine ⟨.int 256 (st.word xv * 2 ^ k % 2 ^ 256),
    .int 1 (if 2 ^ 256 ≤ st.word xv * 2 ^ k then 1 else 0), ?_, hf1', fits_flag _, ?_⟩
  · rw [hsi]; exact hin
  · refine EnvT.insert_eq (EnvT.insert_tmp
      (EnvT.insert_eq hE hinj hdl₁ hf1' hρ₁ hdk₁ (W256.int hRlt).norm.symm) hThi _)
      hinj hdl₂ (fits_flag _) hρ₂ hdk₂ ?_
    rw [norm_flag]
    exact hv3'

/-- An operand that an earlier statement of its block bounds is an integer below the bound. -/
theorem fitsLocally_val {D : List (Nat × Ty)} {e : HEnv} {bnd : List (Nat × Nat)} {x : Operand} {t : Nat}
    (hB : BoundsOk D e bnd) (hfit : fitsLocally bnd x t = true) (hx : opBits D x = some 256) :
    ∃ y, evalOp e x = some (.int 256 y) ∧ y < 2 ^ t := by
  cases x with
  | var x₀ =>
    simp only [fitsLocally, Option.any_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨k₀, hlk, hle⟩ := hfit
    obtain ⟨-, y, hy1, hy2⟩ := hB (x₀, k₀) (Steps.mem_of_lookup hlk)
    exact ⟨y, hy1, Nat.lt_of_lt_of_le hy2 (Nat.pow_le_pow_right (by decide) hle)⟩
  | imm n₀ c₀ =>
    simp only [fitsLocally, decide_eq_true_eq] at hfit
    have : n₀ = 256 := by
      simp only [opBits, valOp, opTy, immOk, Bool.and_eq_true, Option.any_eq_true] at hx
      split at hx <;> simp_all [Ty.bits]
    subst this
    exact ⟨c₀, rfl, hfit⟩

/-- `umulo x 2^k` with `x` below `2^(256-k)`: `shl k x` and the flag `ne 0 0`, which is the input's `0`. -/
theorem mulpZ_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {d f r z : Nat}
    {a b x : Operand} {k : Nat} (hsd : s.dsts = [(d, .int 256), (f, .int 1)])
    (hsi : s.inst = .base (.ovf .umulo a b)) (hx : opBits D x = some 256) (hxd : x ≠ .var d)
    (hroles : (b = .imm 256 (2 ^ k) ∧ x = a) ∨ (a = .imm 256 (2 ^ k) ∧ x = b))
    (hk1 : 1 < 2 ^ k) (hk : k < 256) (hdl₁ : D.lookup d = some (.int 256))
    (hdl₂ : D.lookup f = some (.int 1)) (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1))
    (hρ₁ : ρ d = r) (hρ₂ : ρ f = z)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) (hfit : fitsLocally bnd x (256 - k) = true) {rest' : List HStmt}
    {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e' (mulpZWin ρ r z x k ++ rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hvx⟩ := opBits_value hx
  have hws : ∀ w ∈ mulpZWin ρ r z x k, WinStmt c' I w := by
    intro w hw
    simp only [mulpZWin, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact winStmt_bin c' I _ _ _ _ _
    · exact winStmt_cmp c' I _ _ _ _ _
  refine winN_sim2 hinj hsd (newBound_two hsd) hws hE hB ?_ h
  intro e'₁ hrun
  simp only [mulpZWin] at hrun
  cases hrun with
  | cons _ _ _ v₁ h1 hf1 hr1 =>
  cases hr1 with
  | cons _ _ _ v₂ h2 hf2 hr2 =>
  cases hr2 with
  | nil =>
  have hk256 : k < 2 ^ 256 := lt_trans hk (Nat.lt_two_pow_self (n := 256))
  obtain ⟨p, xv, v1', hpe, hxe, hp, hxw, hpo, hxo, hbin, hvv, -⟩ :=
    bin_out (a := .imm 256 k) (b := x) hE (opBits_imm256 hk256) hx h1
  obtain rfl : p = .int 256 k := (Option.some.inj hpe).symm
  have hv1 : v₁ = .int 256 (st.word xv * 2 ^ k % 2 ^ 256) :=
    (List.cons.inj hvv).1.trans (Option.some.inj (hbin.symm.trans (binVal_shl hxw hk)))
  subst hv1
  -- `ne 0 0`
  obtain ⟨hv2, -⟩ := cmp_inv (show evalOp (e'.insert r (.int 256 (st.word xv * 2 ^ k % 2 ^ 256)))
      (.imm 256 0) = some (.int 256 0) from rfl)
    (show evalOp (e'.insert r (.int 256 (st.word xv * 2 ^ k % 2 ^ 256))) (.imm 256 0) = some (.int 256 0)
      from rfl) rfl rfl rfl h2
  have hv2' : v₂ = .int 1 0 := by
    have := (List.cons.inj hv2).1
    simpa [CmpOp.eval, H.State.word, H.Val.word] using this
  subst hv2'
  -- the bound
  obtain ⟨y, hye, hylt⟩ := fitsLocally_val hB hfit hx
  have hxy : xv = .int 256 y := Option.some.inj (hxe.symm.trans hye)
  have hflag : (if 2 ^ 256 ≤ st.word xv * 2 ^ k then 1 else 0) = 0 := by
    have hP : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt : st.word xv * 2 ^ k < 2 ^ 256 := by
      rw [hxy]
      simp only [H.State.word, H.Val.word]
      calc y * 2 ^ k < 2 ^ (256 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hylt (Nat.two_pow_pos k)
        _ = 2 ^ 256 := hP
    rw [if_neg (by omega)]
  -- the input
  have hin := umulo_pow2_step (c := c) (I := I) (st := st) (a := a) (b := b) hxe hxw hroles
  rw [hflag] at hin
  have hRlt : st.word xv * 2 ^ k % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
  have hf1' : (H.Val.int 256 (st.word xv * 2 ^ k % 2 ^ 256)).fitsIn c.structs (.int 256) = true :=
    (W256.int hRlt).fits
  refine ⟨.int 256 (st.word xv * 2 ^ k % 2 ^ 256), .int 1 0, ?_, hf1', ?_, ?_⟩
  · rw [hsi]; exact hin
  · simp [H.Val.fitsIn]
  · refine EnvT.insert_eq (EnvT.insert_eq hE hinj hdl₁ hf1' hρ₁ hdk₁ (W256.int hRlt).norm.symm) hinj hdl₂
      (by simp [H.Val.fitsIn]) hρ₂ hdk₂ ?_
    simp [norm, wbits, narrow]

end Fe.Sonatina.Stage3.Place.EvmLeg
