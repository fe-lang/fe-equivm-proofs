import Fe.Sonatina.Stage3.Steps.EvmLegWin
import Fe.Sonatina.Stage3.Steps.EvmLegBound

/-!
# EVM legalization, core tier: the overflow windows (`s3/s7a`)

`d, f = uaddo a b` is `s = add a b; f = lt s a`, and `usubo` is `s = sub a b; f = lt a b`.  The proof
uses one fact about H's `stepInst` of the overflow operations, `ovfStep`: its sum is `binVal` of the
operands (as `add` and `sub` compute it, so that a pointer operand gives a pointer), and its flag is
`OvfOp.eval`'s.  It holds by the `ovf` arm of `stepInst` (the first result of `uaddo`, `usubo`,
`saddo`, `ssubo` is what `add`, `sub` give).
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- `stepInst` of `uaddo` (`add`) or `usubo` on operands that evaluate to scalars whose sum or
    difference `binVal` gives: that sum, and the flag as the interpreter computes it. -/
theorem ovfStep (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (add : Bool) (a b : Operand)
    (x y s : H.Val) (hx : evalOp e a = some x) (hy : evalOp e b = some y) (hxs : x.isScalar = true)
    (hys : y.isScalar = true) (h : H.binVal st (if add then .add else .sub) x y = some s) :
    H.stepInst c I e st (.base (.ovf (if add then .uaddo else .usubo) a b)) =
      .ok [s, .int 1 (if ((if add then OvfOp.uaddo else OvfOp.usubo).eval x.bits (st.word x)
        (st.word y)).2 then 1 else 0)] st := by
  have hb : x.bits = y.bits := by
    by_contra hne
    have : (x.bits != y.bits) = true := by simpa using hne
    simp [H.binVal, this] at h
  cases add <;>
    simp_all [H.stepInst]

theorem stepInst_cmp_pure (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (op : CmpOp)
    (a b : Operand) :
    (∀ x, H.stepInst c I e st (.base (.cmp op a b)) ≠ .exit x) ∧
      H.stepInst c I e st (.base (.cmp op a b)) ≠ .ub := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    repeat' split at h
    all_goals simp at h

/-- A 256-bit value: an integer below `2 ^ 256`, or a pointer with a word offset. -/
def W256 (v : H.Val) : Prop :=
  (∃ b, v = .int 256 b ∧ b < 2 ^ 256) ∨ ∃ blk o, v = .ptr blk o ∧ o < 2 ^ 256

theorem W256.bits {v : H.Val} (h : W256 v) : v.bits = 256 := by
  rcases h with ⟨b, rfl, _⟩ | ⟨blk, o, rfl, _⟩ <;> rfl

theorem W256.isScalar {v : H.Val} (h : W256 v) : v.isScalar = true := by
  rcases h with ⟨b, rfl, _⟩ | ⟨blk, o, rfl, _⟩ <;> rfl

theorem W256.norm {v : H.Val} (h : W256 v) : norm v = v := by
  rcases h with ⟨b, rfl, _⟩ | ⟨blk, o, rfl, _⟩ <;>
    simp [_root_.Fe.Sonatina.Stage3.Place.EvmLeg.norm, wbits, narrow]

theorem W256.lt {st : H.State} {v : H.Val} (h : W256 v) : st.word v < 2 ^ 256 := by
  rcases h with ⟨b, rfl, hb⟩ | ⟨blk, o, rfl, _⟩
  · simpa [H.State.word, H.Val.word] using hb
  · simp [H.State.word, H.Val.word]; exact Nat.mod_lt _ (Nat.two_pow_pos 256)

theorem W256.fits {structs : List (String × List Ty)} {v : H.Val} (h : W256 v) :
    v.fitsIn structs (.int 256) = true := by
  rcases h with ⟨b, rfl, hb⟩ | ⟨blk, o, rfl, ho⟩
  · simp only [H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hb
  · simp only [H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact ho

theorem W256.int {r : Nat} (h : r < 2 ^ 256) : W256 (.int 256 r) := .inl ⟨r, rfl, h⟩

theorem W256.ptr {blk o : Nat} (h : o < 2 ^ 256) : W256 (.ptr blk o) := .inr ⟨blk, o, rfl, h⟩

/-- A 256-bit typed value is a `W256`. -/
theorem W256_of_fits {structs : List (String × List Ty)} {v : H.Val} {t : Ty} (hv : Ty.value t = true)
    (hb : t.bits = 256) (h : v.fitsIn structs t = true) : W256 v := by
  cases t with
  | int n => cases v <;> simp_all [H.Val.fitsIn, Ty.bits, Ty.fieldTys, W256]
  | ptr _ => cases v <;> simp_all [H.Val.fitsIn, Ty.fieldTys, W256]
  | _ => simp [Ty.value] at hv

theorem wrap_add_nat (a b : Nat) : wrap 256 ((a : Int) + (b : Int)) = (a + b) % 2 ^ 256 := by
  rw [← Nat.cast_add]; exact wrap_natCast 256 (a + b)

theorem eval_lt (op : BinOp) (hop : op = .add ∨ op = .sub) (x y : Nat) : op.eval 256 x y < 2 ^ 256 := by
  rcases hop with rfl | rfl <;> exact Fe.Sonatina.Cfg.AdceH.wrap_lt 256 _

/-- The sum or difference `binVal` gives of two 256-bit values: a 256-bit value, and, for the sum,
    the word is the sum of the words. -/
theorem binVal_sum {st : H.State} {op : BinOp} {x y s : H.Val}
    (hop : op = .add ∨ op = .sub) (hx : W256 x) (hy : W256 y) (h : H.binVal st op x y = some s) :
    W256 s ∧ (op = .add → st.word s = (st.word x + st.word y) % 2 ^ 256) := by
  have hM : 0 < 2 ^ 256 := Nat.two_pow_pos 256
  have hg : op.generic = false := by rcases hop with rfl | rfl <;> rfl
  have hel := eval_lt op hop
  rcases hx with ⟨a, rfl, ha⟩ | ⟨b₁, o₁, rfl, ho₁⟩ <;> rcases hy with ⟨b, rfl, hb⟩ | ⟨b₂, o₂, rfl, ho₂⟩
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨.int (hel _ _), fun hadd => ?_⟩
    subst hadd
    simp only [BinOp.eval, H.State.word, H.Val.word, wrap_add_nat]
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte] at h
    rcases hop with rfl | rfl
    · simp only [ptrBin, Option.getD_some, Option.some.injEq] at h
      subst h
      refine ⟨.ptr (Nat.mod_lt _ hM), fun _ => ?_⟩
      simp only [H.State.word, H.Val.word]
      omega
    · simp only [ptrBin, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Option.some.injEq] at h
      subst h
      exact ⟨.int (hel _ _), fun h => nomatch h⟩
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte] at h
    rcases hop with rfl | rfl
    · simp only [ptrBin, Option.getD_some, Option.some.injEq] at h
      subst h
      refine ⟨.ptr (Nat.mod_lt _ hM), fun _ => ?_⟩
      simp only [H.State.word, H.Val.word]
      omega
    · simp only [ptrBin, ↓reduceIte, Option.getD_some, Option.some.injEq] at h
      subst h
      exact ⟨.ptr (Nat.mod_lt _ hM), fun h => nomatch h⟩
  · simp only [H.binVal, hg, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨.int (hel _ _), fun hadd => ?_⟩
    subst hadd
    simp only [BinOp.eval, H.State.word, H.Val.word, wrap_add_nat]

/-- The output's `bin` over two 256-bit operands: the operands' values and the result. -/
theorem bin_out {c' c : H.Ctx} {I : ExecutionEnv} {D : List (Nat × Ty)} {ρ : Nat → Nat} {e' e : HEnv}
    {st : H.State} {op : BinOp} {a b : Operand} (hE : EnvT c.structs D ρ e' e)
    (ha : opBits D a = some 256) (hb : opBits D b = some 256) {vs : List H.Val} {st₁ : H.State}
    (h : H.stepInst c' I e' st (.base (.bin op (wop ρ a) (wop ρ b))) = .ok vs st₁) :
    ∃ x y s, evalOp e a = some x ∧ evalOp e b = some y ∧ W256 x ∧ W256 y ∧
      evalOp e' (wop ρ a) = some x ∧ evalOp e' (wop ρ b) = some y ∧
      H.binVal st op x y = some s ∧ vs = [s] ∧ st₁ = st := by
  obtain ⟨t, ht, hval, hbits, hvo⟩ := opBits_value ha
  obtain ⟨t₂, ht₂, hval₂, hbits₂, hvo₂⟩ := opBits_value hb
  cases hx : evalOp e a with
  | none =>
    have : evalOp e' (wop ρ a) = none := by rw [evalOp_wide hE hvo, hx]; rfl
    simp [H.stepInst, this] at h
  | some x =>
    have hx256 : W256 x := W256_of_fits hval hbits (operand_fits hE hvo ht hx)
    have hx' : evalOp e' (wop ρ a) = some x := by
      rw [evalOp_wide hE hvo, hx]; simp [hx256.norm]
    cases hy : evalOp e b with
    | none =>
      have : evalOp e' (wop ρ b) = none := by rw [evalOp_wide hE hvo₂, hy]; rfl
      simp [H.stepInst, hx', this, hx256.isScalar] at h
    | some y =>
      have hy256 : W256 y := W256_of_fits hval₂ hbits₂ (operand_fits hE hvo₂ ht₂ hy)
      have hy' : evalOp e' (wop ρ b) = some y := by
        rw [evalOp_wide hE hvo₂, hy]; simp [hy256.norm]
      cases hbv : H.binVal st op x y with
      | none => simp [H.stepInst, hx', hy', hx256.isScalar, hy256.isScalar, hbv] at h
      | some s =>
        simp [H.stepInst, hx', hy', hx256.isScalar, hy256.isScalar, hbv] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, y, s, rfl, rfl, hx256, hy256, hx', hy', hbv, rfl, rfl⟩

theorem cmp_out {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {A B : Operand}
    {p q : H.Val} (hA : evalOp e A = some p) (hB : evalOp e B = some q) (hp : p.isScalar = true)
    (hq : q.isScalar = true) (hbits : p.bits = q.bits) :
    H.stepInst c I e st (.base (.cmp .lt A B)) =
      .ok [.int 1 (if st.word p < st.word q then 1 else 0)] st := by
  simp [H.stepInst, hA, hB, hp, hq, hbits, CmpOp.eval]

theorem evalOp_wop_insert {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {e' : HEnv}
    {a : Operand} {d w : Nat} {v : H.Val} (hv : valOp D a = true) (hne : a ≠ .var d)
    (hdk : d ∈ D.map (·.1)) (hρ : ρ d = w) :
    evalOp (e'.insert w v) (wop ρ a) = evalOp e' (wop ρ a) := by
  cases a with
  | var x =>
    simp only [valOp, opTy, Bool.and_eq_true, Option.any_eq_true] at hv
    obtain ⟨-, τ, hτ, -⟩ := hv
    have hx := mem_decls_of_lookup hτ
    have hxd : x ≠ d := fun h => hne (by rw [h])
    have : ¬ w = ρ x := fun h => hxd (hinj x hx d hdk (h.symm.trans hρ.symm))
    simp [wop, H.evalOp, Cfg.insert_get, this]
  | imm n c => rfl

theorem fits_flag {structs : List (String × List Ty)} (p : Prop) [Decidable p] :
    (H.Val.int 1 (if p then 1 else 0)).fitsIn structs (.int 1) = true := by
  by_cases hp : p <;> simp [H.Val.fitsIn, hp]

theorem norm_flag (p : Prop) [Decidable p] : norm (H.Val.int 1 (if p then 1 else 0)) =
    H.Val.int 1 (if p then 1 else 0) := by
  simp [norm, wbits, narrow]

theorem newBound_two {D : List (Nat × Ty)} {s : HStmt} {x y : Nat × Ty} (hsd : s.dsts = [x, y]) :
    newBound D s = none := by
  unfold newBound
  rw [hsd]
  split <;> simp_all

/-- `d, f = uaddo a b` or `usubo a b`, and its window: two statements. -/
theorem ovf_sim {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {D : List (Nat × Ty)} {ρ : Nat → Nat} (hinj : RInj D ρ) {s : HStmt} {add : Bool}
    {d f w₁ w₂ : Nat} {a b : Operand} {op : OvfOp} (hsd : s.dsts = [(d, .int 256), (f, .int 1)])
    (hsi : s.inst = .base (.ovf op a b))
    (hop : (op = .uaddo ∧ add = true) ∨ (op = .usubo ∧ add = false))
    (ha : opBits D a = some 256) (hb : opBits D b = some 256) (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hdl₁ : D.lookup d = some (.int 256)) (hdl₂ : D.lookup f = some (.int 1))
    (hdk₁ : d ∈ D.map (·.1)) (hdk₂ : f ∈ D.map (·.1)) (hρ₁ : ρ d = w₁) (hρ₂ : ρ f = w₂)
    {e' e : HEnv} {st : H.State} {bnd : List (Nat × Nat)} (hE : EnvT c.structs D ρ e' e)
    (hB : BoundsOk D e bnd) {rest' : List HStmt} {b' : (HLang c' I).BO}
    (h : ExecBodyO (HLang c' I) C' e'
      (⟨[(w₁, .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(w₂, .int 1)], .base (.cmp .lt (if add then .var w₁ else wop ρ a)
          (if add then wop ρ a else wop ρ b))⟩ :: rest') st b') :
    StmtSim C' C c.structs D ρ bnd s e st rest' b' := by
  obtain ⟨t, ht, hval, hbits, hva⟩ := opBits_value ha
  obtain ⟨t₂, ht₂, hval₂, hbits₂, hvb⟩ := opBits_value hb
  have hnb := newBound_two (D := D) hsd
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine win2d_sim hinj hsd hdl₁ hdl₂ hdk₁ hdk₂ hρ₁ hρ₂ hnb
      (i₁ := .base (.bin .add (wop ρ a) (wop ρ b)))
      (i₂ := .base (.cmp .lt (.var w₁) (wop ρ a))) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (stepInst_bin_pure c' I e' st _ _ _) (fun _ => stepInst_cmp_pure c' I _ st _ _ _) ?_
      hE hB (by simpa using h)
    intro vs₁ st₁ hok₁
    obtain ⟨x, y, sv, hxe, hye, hx, hy, hxo, hyo, hbin, hv₁, hst₁⟩ := bin_out hE ha hb hok₁
    subst hv₁
    subst st₁
    obtain ⟨hs, hsw⟩ := binVal_sum (Or.inl rfl) hx hy hbin
    refine ⟨sv, rfl, rfl, ?_⟩
    intro vs₂ st₂ hok₂
    have hA : evalOp (e'.insert w₁ sv) (.var w₁) = some sv := by simp [H.evalOp, Cfg.insert_get]
    have hB' : evalOp (e'.insert w₁ sv) (wop ρ a) = some x := by
      rw [evalOp_wop_insert hinj hva had hdk₁ hρ₁]; exact hxo
    rw [cmp_out hA hB' hs.isScalar hx.isScalar (by rw [hs.bits, hx.bits])] at hok₂
    simp only [IRes.ok.injEq] at hok₂
    obtain ⟨hv₂, hst₂⟩ := hok₂
    subst hv₂
    have hin := ovfStep c I e st true a b x y sv hxe hye hx.isScalar hy.isScalar (by simpa using hbin)
    have hlx := hx.lt (st := st)
    have hly := hy.lt (st := st)
    have hsw' := hsw rfl
    have hiff : (st.word sv < st.word x) ↔ (2 ^ 256 ≤ st.word x + st.word y) := by
      rw [hsw']; omega
    refine ⟨sv, .int 1 (if st.word sv < st.word x then 1 else 0),
      .int 1 (if st.word sv < st.word x then 1 else 0), rfl, hst₂.symm, ?_, hs.norm.symm,
      (norm_flag _).symm, hs.fits, fits_flag _, hs.fits, fits_flag _⟩
    rw [hsi]
    have hin' := hin
    simp only [if_true, hx.bits, OvfOp.eval, ge_iff_le, decide_eq_true_eq] at hin'
    rw [hin']
    simp only [IRes.ok.injEq, true_and, and_true]
    exact if_congr hiff rfl rfl |>.symm ▸ rfl
  · refine win2d_sim hinj hsd hdl₁ hdl₂ hdk₁ hdk₂ hρ₁ hρ₂ hnb
      (i₁ := .base (.bin .sub (wop ρ a) (wop ρ b)))
      (i₂ := .base (.cmp .lt (wop ρ a) (wop ρ b))) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (stepInst_bin_pure c' I e' st _ _ _) (fun _ => stepInst_cmp_pure c' I _ st _ _ _) ?_
      hE hB (by simpa using h)
    intro vs₁ st₁ hok₁
    obtain ⟨x, y, sv, hxe, hye, hx, hy, hxo, hyo, hbin, hv₁, hst₁⟩ := bin_out hE ha hb hok₁
    subst hv₁
    subst st₁
    obtain ⟨hs, -⟩ := binVal_sum (Or.inr rfl) hx hy hbin
    refine ⟨sv, rfl, rfl, ?_⟩
    intro vs₂ st₂ hok₂
    have hA : evalOp (e'.insert w₁ sv) (wop ρ a) = some x := by
      rw [evalOp_wop_insert hinj hva had hdk₁ hρ₁]; exact hxo
    have hB' : evalOp (e'.insert w₁ sv) (wop ρ b) = some y := by
      rw [evalOp_wop_insert hinj hvb hbd hdk₁ hρ₁]; exact hyo
    rw [cmp_out hA hB' hx.isScalar hy.isScalar (by rw [hx.bits, hy.bits])] at hok₂
    simp only [IRes.ok.injEq] at hok₂
    obtain ⟨hv₂, hst₂⟩ := hok₂
    subst hv₂
    have hin := ovfStep c I e st false a b x y sv hxe hye hx.isScalar hy.isScalar (by simpa using hbin)
    refine ⟨sv, .int 1 (if st.word x < st.word y then 1 else 0),
      .int 1 (if st.word x < st.word y then 1 else 0), rfl, hst₂.symm, ?_, hs.norm.symm,
      (norm_flag _).symm, hs.fits, fits_flag _, hs.fits, fits_flag _⟩
    rw [hsi]
    simpa [hx.bits, OvfOp.eval] using hin

end Fe.Sonatina.Stage3.Place.EvmLeg
