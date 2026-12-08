import Fe.Sonatina.Cfg.AdceH
import Fe.Sonatina.Cfg.AggFacts

/-!
# A removable scalar statement runs to values that bind, or to `ub` (`s3/adceh`)

`DeadAt c I env st s`: the statement `s`, at an environment and state, steps to values that bind in
the same state, or halts `ub` or `exhausted` (which excuse any output).  This file proves it of the
scalar statements `rmInstS` accepts, at operands that evaluate to values that fit their declared
types (`DefinedH.OperandOk`, which `DefinedH.stmt_uses` gives at a point of the input): a binary
operation, a comparison, `iszero`, `not`, `neg`, `bswap` (`bswapNat_lt_width`), a cast, `trunc_nuw`, `select`, `black_box`
an overflow operation and an overflowing division.  What each needs is that H's run is not stuck: its operands have a value
type and agree in width (`Val.fits_bits`), and its result fits the declared type (the results are
`wrap`ped to the width, `wrap_lt`, or an `i1`, or an operand's own value).  `Cfg/AdceHRun.lean` has
the aggregate and memory statements and puts the classes together.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedH

/-- The statement steps to values that bind, in the same state, or halts `ub` or `exhausted`. -/
def DeadAt (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (s : HStmt) : Prop :=
  (∃ vs e₂, HStep c I env st s (.ok vs st) ∧ H.bindVals c.structs env s.dsts vs = some e₂) ∨
    ∃ x, HStep c I env st s (.halt x) ∧ (x = .ub ∨ x = .exhausted)

theorem DeadAt.ok1 {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt} {d : Nat}
    {τ : Ty} {v : H.Val} (hd : s.dsts = [(d, τ)])
    (hi : H.stepInst c I env st s.inst = .ok [v] st) (hf : v.fitsIn c.structs τ = true) :
    DeadAt c I env st s :=
  .inl ⟨[v], env.insert d v, .ok hi, by rw [hd]; simp [H.bindVals, hf]⟩

theorem DeadAt.ok2 {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {d₁ d₂ : Nat} {τ₁ τ₂ : Ty} {v₁ v₂ : H.Val} (hd : s.dsts = [(d₁, τ₁), (d₂, τ₂)])
    (hi : H.stepInst c I env st s.inst = .ok [v₁, v₂] st) (h₁ : v₁.fitsIn c.structs τ₁ = true)
    (h₂ : v₂.fitsIn c.structs τ₂ = true) : DeadAt c I env st s :=
  .inl ⟨[v₁, v₂], (env.insert d₁ v₁).insert d₂ v₂, .ok hi, by rw [hd]; simp [H.bindVals, h₁, h₂]⟩

theorem DeadAt.ub {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    (hi : H.stepInst c I env st s.inst = .ub) : DeadAt c I env st s :=
  .inr ⟨.ub, .ub hi, .inl rfl⟩

/-! ## Values and widths -/

theorem wrap_lt (bits : Nat) (n : Int) : wrap bits n < 2 ^ bits := by
  unfold wrap
  have hpos : (0 : Int) < 2 ^ bits := by positivity
  have h1 := Int.emod_nonneg n hpos.ne'
  have h2 := Int.emod_lt_of_pos n hpos
  have h3 : ((n % (2 ^ bits : Int)).toNat : Int) = n % (2 ^ bits : Int) := Int.toNat_of_nonneg h1
  have h4 : ((n % (2 ^ bits : Int)).toNat : Int) < ((2 ^ bits : Nat) : Int) := by
    rw [h3]; push_cast; exact h2
  exact_mod_cast h4

/-- A value that fits a type has the type's width. -/
theorem fits_bits {v : H.Val} {t : Ty} (h : v.fits t = true) : v.bits = t.bits := by
  cases v <;> cases t <;> simp_all [Val.fits, Val.bits, Ty.bits]

/-- The word of a value that fits a type is below `2 ^` its width. -/
theorem word_lt (st : H.State) {v : H.Val} {t : Ty} (h : v.fits t = true) :
    st.word v < 2 ^ t.bits := by
  cases v <;> cases t <;> simp_all [Val.fits, State.word, Val.word, Ty.bits, Nat.mod_lt]

theorem value_bits_le {t : Ty} (h : Ty.value t = true) : t.bits ≤ 256 := by
  cases t <;> simp_all [Ty.value, Ty.bits, widths]
  all_goals omega

/-- The integer of `r < 2 ^ n` fits `n` bits, and so the declared type `dstInt` accepts. -/
theorem fits_dstInt {structs : List (String × List Ty)} {τ : Ty} {n r : Nat}
    (h : dstInt τ n = true) (hr : r < 2 ^ n) : (H.Val.int n r).fitsIn structs τ = true := by
  simp only [dstInt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨rfl, h⟩
  · simp [Val.fitsIn, hr]
  · cases τ <;> simp_all [Val.fitsIn]

/-- A value that fits the `n`-bit integer fits the declared type `dstInt` accepts. -/
theorem fitsIn_dstInt {structs : List (String × List Ty)} {τ : Ty} {n : Nat} {v : H.Val}
    (h : dstInt τ n = true) (hv : v.fits (.int n) = true) : v.fitsIn structs τ = true := by
  simp only [dstInt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨rfl, h⟩
  · exact Val.fitsIn_of_fits hv
  · cases τ <;> cases v <;> simp_all [Val.fitsIn, Val.fits]

theorem fits_i1 (structs : List (String × List Ty)) (b : Bool) :
    (H.Val.int 1 (if b then 1 else 0)).fitsIn structs (.int 1) = true := by
  cases b <;> simp [Val.fitsIn]

/-- An operand `valOp` accepts, at a value that fits its declared type: it evaluates to a scalar
    that fits a value type. -/
theorem valOp_eval {f : HFunc} {structs : List (String × List Ty)} {env : HEnv} {o : Operand}
    (h : valOp f.decls o = true) (hx : OperandOk f structs env o) :
    ∃ x t, H.evalOp env o = some x ∧ opTy f.decls o = some t ∧ Ty.value t = true ∧
      x.fits t = true := by
  simp only [valOp, Bool.and_eq_true] at h
  obtain ⟨hv, hi⟩ := h
  cases o with
  | imm b v =>
    simp only [opTy, Option.any_some] at hv
    simp only [immOk, decide_eq_true_eq] at hi
    exact ⟨.int b v, .int b, rfl, rfl, hv, by simp [Val.fits, hi]⟩
  | var x =>
    obtain ⟨val, hval, hfit⟩ := hx
    cases hl : f.decls.lookup x with
    | none => simp [opTy, hl] at hv
    | some t =>
      simp only [opTy, hl, Option.any_some] at hv
      have := hfit x t rfl (decl_of_lookup hl)
      rw [Val.fitsIn_eq_fits_of_value hv] at this
      exact ⟨val, t, hval, by simp [opTy, hl], hv, this⟩

/-! ## The operations' results fit -/

theorem binEval_lt {op : BinOp} (hg : op.generic = false) {bits a b : Nat} (ha : a < 2 ^ bits)
    (hb : b < 2 ^ bits) (h256 : bits = 256 ∨ wideOp op = false) : op.eval bits a b < 2 ^ bits := by
  have hpos : 0 < 2 ^ bits := by positivity
  have hw : ∀ g : UInt256 → UInt256 → UInt256, wideOp op = true → bits = 256 →
      (g (UInt256.ofNat a) (UInt256.ofNat b)).toNat < 2 ^ bits := by
    intro g _ h
    subst h
    have hs : UInt256.size = 2 ^ 256 := by norm_num [UInt256.size]
    exact hs ▸ (g (UInt256.ofNat a) (UInt256.ofNat b)).val.isLt
  have h256' : wideOp op = true → bits = 256 := by
    intro h
    rcases h256 with h' | h'
    · exact h'
    · rw [h'] at h; cases h
  cases op
  case add => exact wrap_lt _ _
  case sub => exact wrap_lt _ _
  case mul => exact wrap_lt _ _
  case udiv => exact absurd hg (by decide)
  case sdiv => exact absurd hg (by decide)
  case umod => exact absurd hg (by decide)
  case smod => exact absurd hg (by decide)
  case evmUdiv =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) ha
  case evmUmod =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact lt_of_le_of_lt (Nat.mod_le _ _) ha
  case evmSdiv =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact wrap_lt _ _
  case evmSmod =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact wrap_lt _ _
  case shl =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact wrap_lt _ _
  case shr =>
    simp only [BinOp.eval]
    split
    · exact hpos
    · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hb
  case sar =>
    simp only [BinOp.eval]
    split
    · split
      · have : 2 ^ bits - 1 < 2 ^ bits := by omega
        exact this
      · exact hpos
    · exact wrap_lt _ _
  case and => exact lt_of_le_of_lt Nat.and_le_left ha
  case or => exact Nat.or_lt_two_pow ha hb
  case xor => exact Nat.xor_lt_two_pow ha hb
  case evmExp => exact hw _ rfl (h256' rfl)
  case evmByte => exact hw _ rfl (h256' rfl)
  case evmSignExtend => exact hw _ rfl (h256' rfl)

theorem int_lt {bits a : Nat} {t : Ty} (h : (H.Val.int bits a).fits t = true) : a < 2 ^ bits := by
  cases t <;> simp_all [Val.fits]

theorem ptr_lt {b o : Nat} {t : Ty} (h : (H.Val.ptr b o).fits t = true) : o < 2 ^ 256 := by
  cases t <;> simp_all [Val.fits]

theorem ptrBin_getD_fits {op : BinOp} {b o k : Nat} {pf : Bool} {d : H.Val} (ho : o < 2 ^ 256)
    (hd : d.fits (.int 256) = true) : ((ptrBin op b o k pf).getD d).fits (.int 256) = true := by
  cases op <;> simp only [ptrBin] <;> (try split) <;>
    simp_all [Val.fits, Option.getD, Nat.mod_lt]

theorem fits_int_self {n r : Nat} (h : r < 2 ^ n) : (H.Val.int n r).fits (.int n) = true := by
  simp only [Val.fits, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
  exact h

/-- A binary operation on two scalars of one width gives a value of that width. -/
theorem binVal_fits (st : H.State) {op : BinOp} (hg : op.generic = false) {x y : H.Val} {ta tb : Ty}
    (hx : x.fits ta = true) (hy : y.fits tb = true) (hbits : ta.bits = tb.bits)
    (h256 : ta.bits = 256 ∨ wideOp op = false) :
    ∃ v, H.binVal st op x y = some v ∧ v.fits (.int ta.bits) = true := by
  have hxb := fits_bits hx
  have hyb := fits_bits hy
  have hwx := word_lt st hx
  have hwy := word_lt st hy
  have hne : (op.generic || x.bits != y.bits) = false := by simp [hg, hxb, hyb, hbits]
  unfold H.binVal
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases x with
  | agg fs => simp [Val.fits] at hx
  | cref _ g pth => simp [Val.fits] at hx
  | int bx vx =>
    have hvx := int_lt hx
    simp only [Val.bits] at hxb
    cases y with
    | agg fs => simp [Val.fits] at hy
    | cref _ g pth => simp [Val.fits] at hy
    | int bY vy =>
      have hvy := int_lt hy
      simp only [Val.bits] at hyb
      have hbb : bY = bx := by omega
      subst hbb
      refine ⟨_, rfl, ?_⟩
      rw [hxb] at hvx hvy ⊢
      exact fits_int_self (binEval_lt hg hvx hvy h256)
    | ptr b o =>
      simp only [Val.bits] at hyb
      have h256' : ta.bits = 256 := by omega
      have hvx' : vx < 2 ^ 256 := by rw [hxb, h256'] at hvx; exact hvx
      have hwy' : st.word (.ptr b o) < 2 ^ 256 := by rw [← hbits, h256'] at hwy; exact hwy
      refine ⟨_, rfl, ?_⟩
      rw [h256']
      exact ptrBin_getD_fits (ptr_lt hy) (fits_int_self (binEval_lt hg hvx' hwy' (Or.inl rfl)))
  | ptr b o =>
    simp only [Val.bits] at hxb
    have h256' : ta.bits = 256 := by omega
    have hwx' : st.word (.ptr b o) < 2 ^ 256 := by rw [h256'] at hwx; exact hwx
    cases y with
    | agg fs => simp [Val.fits] at hy
    | cref _ g pth => simp [Val.fits] at hy
    | int bY vy =>
      have hvy := int_lt hy
      simp only [Val.bits] at hyb
      have hvy' : vy < 2 ^ 256 := by rw [hyb, ← hbits, h256'] at hvy; exact hvy
      refine ⟨_, rfl, ?_⟩
      rw [h256']
      exact ptrBin_getD_fits (ptr_lt hx) (fits_int_self (binEval_lt hg hwx' hvy' (Or.inl rfl)))
    | ptr b' o' =>
      have hwy' : st.word (.ptr b' o') < 2 ^ 256 := by rw [← hbits, h256'] at hwy; exact hwy
      refine ⟨_, rfl, ?_⟩
      rw [h256']
      exact fits_int_self (binEval_lt hg hwx' hwy' (Or.inl rfl))

theorem castEval_lt (cop : CastOp) (b x b' : Nat) : CastOp.eval cop b x b' < 2 ^ b' := by
  cases cop <;> exact wrap_lt _ _

theorem fits_int_ty {ty : Ty} {r : Nat} (hty : Ty.value ty = true) (hr : r < 2 ^ ty.bits) :
    (H.Val.int ty.bits r).fits ty = true := by
  cases ty with
  | int n => exact fits_int_self hr
  | ptr p => simpa [Val.fits, Ty.bits] using hr
  | _ => simp [Ty.value] at hty

/-- A cast of a scalar to a value type gives a value of that type. -/
theorem castVal_fits (st : H.State) (cop : CastOp) {x : H.Val} {ta ty : Ty}
    (hx : x.fits ta = true) (hta : Ty.value ta = true) (hty : Ty.value ty = true) :
    ∃ v, H.castVal st cop x ty = some v ∧ v.fits ty = true := by
  have hb := value_bits_le hta
  have hwx := word_lt st hx
  have h256 : st.word x < 2 ^ 256 := lt_of_lt_of_le hwx (Nat.pow_le_pow_right (by norm_num) hb)
  have hev := castEval_lt cop x.bits (st.word x)
  cases x with
  | agg fs => simp [Val.fits] at hx
  | cref _ g pth => simp [Val.fits] at hx
  | int bx vx =>
    have hvx : vx < 2 ^ 256 := by simpa [State.word, Val.word] using h256
    cases ty with
    | int n =>
      cases cop <;> simp [H.castVal, hty] <;> exact fits_int_ty hty (hev _)
    | ptr p =>
      cases cop <;> simp [H.castVal, hty] <;>
        first | exact fits_int_ty hty (hev _) | simpa [Val.fits] using hvx
    | _ => simp [Ty.value] at hty
  | ptr b o =>
    have ho := ptr_lt hx
    cases ty with
    | int n =>
      by_cases hn : n = 256
      · subst hn
        cases cop <;> simp [H.castVal, hty] <;>
          first | exact fits_int_ty hty (hev _) | simpa [Val.fits] using ho
      · cases cop <;> simp [H.castVal, hty, hn] <;> exact fits_int_ty hty (hev _)
    | ptr p =>
      cases cop <;> simp [H.castVal, hty] <;>
        first | exact fits_int_ty hty (hev _) | simpa [Val.fits] using ho
    | _ => simp [Ty.value] at hty

/-! ## The classes -/

section dead

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {st : H.State} {s : HStmt}
  {d : Nat} {τ : Ty}

theorem dead_bin {op : BinOp} {a b : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.bin op a b)) (h : binOk f.decls τ op a b = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  unfold binOk at h
  cases hna : opBits f.decls a with
  | none => simp [hna] at h
  | some n =>
    simp only [hna, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hg, ha⟩, hb⟩, hbits⟩, hdst, hwide⟩ := h
    obtain ⟨xa, ta, hxa, hta, -, hfa⟩ :=
      valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    obtain ⟨xb, tb, hxb, htb, -, hfb⟩ :=
      valOp_eval hb (hx b (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    simp only [opBits, hta, htb, Option.map_some, Option.some.injEq] at hna hbits
    have hn : ta.bits = n := hna
    have hw : ta.bits = 256 ∨ wideOp op = false := hwide.imp_left (fun h => hn.trans h)
    obtain ⟨v, hv, hfv⟩ := binVal_fits st hg hfa hfb (hn.trans hbits) hw
    exact DeadAt.ok1 (v := v) hd (by
      rw [hinst]
      simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hv])
      (fitsIn_dstInt hdst (by rw [← hn]; exact hfv))

theorem dead_cmp {cop : CmpOp} {a b : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.cmp cop a b)) (h : cmpOk f.decls τ a b = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [cmpOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hbits⟩, hτ⟩ := h
  obtain ⟨xa, ta, hxa, hta, -, hfa⟩ :=
    valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨xb, tb, hxb, htb, -, hfb⟩ :=
    valOp_eval hb (hx b (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  simp only [opBits, hta, htb, Option.map_some, Option.some.injEq] at hbits
  have hbx : xa.bits = xb.bits := by rw [fits_bits hfa, fits_bits hfb, hbits]
  subst hτ
  exact DeadAt.ok1 (v := H.Val.int 1 (if cop.eval xa.bits (st.word xa) (st.word xb) then 1 else 0))
    hd (by
    rw [hinst]
    simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx])
    (fits_i1 _ _)

theorem dead_isZero {a : Operand} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .base (.isZero a))
    (h : isZeroOk f.decls τ a = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  simp only [isZeroOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hτ⟩ := h
  obtain ⟨xa, ta, hxa, -, -, hfa⟩ :=
    valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  subst hτ
  exact DeadAt.ok1 (v := H.Val.int 1 (if (st.word xa == 0) = true then 1 else 0)) hd
    (by rw [hinst]; simp [H.stepInst, hxa, Val.isScalar_of_fits hfa]) (fits_i1 _ _)

theorem unOk_eval {a : Operand} (h : unOk f.decls τ a = true) (hx : OperandOk f c.structs env a) :
    ∃ xa n, H.evalOp env a = some xa ∧ xa.isScalar = true ∧ xa.bits = n ∧ dstInt τ n = true := by
  unfold unOk at h
  cases hna : opBits f.decls a with
  | none => simp [hna] at h
  | some n =>
    simp only [hna, Bool.and_eq_true] at h
    obtain ⟨ha, hdst⟩ := h
    obtain ⟨xa, ta, hxa, hta, -, hfa⟩ := valOp_eval ha hx
    simp only [opBits, hta, Option.map_some, Option.some.injEq] at hna
    exact ⟨xa, n, hxa, Val.isScalar_of_fits hfa, (fits_bits hfa).trans hna, hdst⟩

theorem dead_not {a : Operand} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .base (.not a))
    (h : unOk f.decls τ a = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  obtain ⟨xa, n, hxa, hsc, hn, hdst⟩ :=
    unOk_eval h (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  have hpos := Nat.two_pow_pos n
  exact DeadAt.ok1 (v := H.Val.int xa.bits (2 ^ xa.bits - 1 - st.word xa)) hd
    (by rw [hinst]; simp [H.stepInst, hxa, hsc]) (fitsIn_dstInt hdst (by
      rw [hn]
      exact fits_int_self (by omega)))

theorem dead_neg {a : Operand} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .base (.neg a))
    (h : unOk f.decls τ a = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  obtain ⟨xa, n, hxa, hsc, hn, hdst⟩ :=
    unOk_eval h (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  exact DeadAt.ok1 (v := H.Val.int xa.bits (wrap xa.bits (-(st.word xa : Int)))) hd
    (by rw [hinst]; simp [H.stepInst, hxa, hsc]) (fitsIn_dstInt hdst (by
      rw [hn]
      exact fits_int_self (wrap_lt _ _)))


/-- The bytes of `x` read in reverse into a number from `a < 256 ^ k`: below `256 ^ (k + l.length)`. -/
theorem foldl_bytes_lt (x : Nat) : ∀ (l : List Nat) (a k : Nat), a < 256 ^ k →
    l.foldl (fun acc i => acc * 256 + x / 256 ^ i % 256) a < 256 ^ (k + l.length)
  | [], a, k, h => by simpa using h
  | i :: l, a, k, h => by
    have hd : x / 256 ^ i % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have h' : a * 256 + x / 256 ^ i % 256 < 256 ^ (k + 1) := by
      rw [pow_succ]
      omega
    have := foldl_bytes_lt x l _ (k + 1) h'
    simp only [List.foldl_cons, List.length_cons]
    rwa [show k + (l.length + 1) = k + 1 + l.length by omega]

/-- `bswap` of a value of a width of the IR is below it. -/
theorem bswapNat_lt_width {n w : Nat} (hn : widths.contains n = true) (hw : w < 2 ^ n) :
    bswapNat n w < 2 ^ n := by
  unfold bswapNat
  split
  · exact hw
  · have h := foldl_bytes_lt w (List.range (n / 8)) 0 0 (by norm_num)
    simp only [List.length_range, Nat.zero_add] at h
    have hp : 256 ^ (n / 8) = 2 ^ n := by
      simp [widths] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | norm_num
    rwa [hp] at h

theorem dead_bswap {a : Operand} (hd : s.dsts = [(d, τ)]) (hinst : s.inst = .bswap a)
    (h : unOk f.decls τ a = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  have hxo := hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args])
  obtain ⟨xa, n, hxa, hsc, rfl, hdst⟩ := unOk_eval h hxo
  have ha : valOp f.decls a = true := by
    unfold unOk at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨xa', ta, hxa', -, htv, hfa⟩ := valOp_eval ha hxo
  rw [hxa, Option.some.injEq] at hxa'
  subst hxa'
  have hb := fits_bits hfa
  have hwid : widths.contains xa.bits = true := by
    rw [hb]
    cases ta <;> simp_all [Ty.value, Ty.bits, widths]
  have hw : st.word xa < 2 ^ xa.bits := by
    rw [hb]
    exact word_lt st hfa
  exact DeadAt.ok1 (v := H.Val.int xa.bits (bswapNat xa.bits (st.word xa))) hd
    (by rw [hinst]; simp [H.stepInst, hxa, hsc])
    (fitsIn_dstInt hdst (fits_int_self (bswapNat_lt_width hwid hw)))

theorem dead_cast {cop : CastOp} {a : Operand} {ty : Ty} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.cast cop a ty)) (h : castOk f.decls τ a ty = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [castOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hty⟩, hτ⟩ := h
  obtain ⟨xa, ta, hxa, hta, hta', hfa⟩ :=
    valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨v, hv, hfv⟩ := castVal_fits st cop hfa hta' hty
  subst hτ
  exact DeadAt.ok1 (v := v) hd (by rw [hinst]; simp [H.stepInst, hxa, Val.isScalar_of_fits hfa, hv])
    (Val.fitsIn_of_fits hfv)

theorem dead_trunc {a : Operand} {ty : Ty} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .truncNuw a ty) (h : truncOk f.decls τ a ty = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [truncOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hty⟩, hτ⟩, hint⟩ := h
  obtain ⟨xa, ta, hxa, -, -, hfa⟩ :=
    valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  subst hτ
  cases τ with
  | int n =>
    by_cases hpn : xa.isPtr = true ∧ n < 256
    · exact DeadAt.ub (by
        rw [hinst, H.stepInst_truncNuw hxa (Val.isScalar_of_fits hfa) hty, if_pos hpn])
    · by_cases hlt : st.word xa < 2 ^ n
      · exact DeadAt.ok1 (v := H.Val.int n (st.word xa)) hd (by
          rw [hinst, H.stepInst_truncNuw hxa (Val.isScalar_of_fits hfa) hty, if_neg hpn,
            if_pos hlt]) (Val.fitsIn_of_fits (fits_int_self hlt))
      · exact DeadAt.ub (by
          rw [hinst, H.stepInst_truncNuw hxa (Val.isScalar_of_fits hfa) hty, if_neg hpn,
            if_neg hlt])
  | _ => simp at hint

theorem argOk_eval {o : Operand} (h : argOk c.structs f.decls τ (.op o) = true)
    (hx : OperandOk f c.structs env o) : ∃ x, H.evalOp env o = some x ∧ x.fitsIn c.structs τ = true := by
  cases o with
  | var x =>
    obtain ⟨val, hval, hf⟩ := hx
    exact ⟨val, hval, hf x τ rfl (decl_of_lookup (of_decide_eq_true h))⟩
  | imm b n => exact ⟨.int b n, rfl, h⟩

theorem dead_select {cnd a b : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.select cnd a b)) (h : selectOk c.structs f.decls τ cnd a b = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [selectOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hτ⟩, ha⟩, hb⟩ := h
  obtain ⟨xc, tc, hxc, -, -, hfc⟩ :=
    valOp_eval hc (hx cnd (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨xa, hxa, hfa⟩ := argOk_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  obtain ⟨xb, hxb, hfb⟩ := argOk_eval hb (hx b (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  have hsa : xa.isScalar = true :=
    Val.isScalar_of_fits (by rwa [Val.fitsIn_eq_fits_of_value hτ] at hfa)
  have hsb : xb.isScalar = true :=
    Val.isScalar_of_fits (by rwa [Val.fitsIn_eq_fits_of_value hτ] at hfb)
  exact DeadAt.ok1 (v := if st.word xc != 0 then xa else xb) hd (by
    rw [hinst]; simp [H.stepInst, hxc, hxa, hxb, Val.isScalar_of_fits hfc, hsa, hsb])
    (by split <;> assumption)

theorem dead_blackBox {a : Operand} (hd : s.dsts = [(d, τ)])
    (hinst : s.inst = .base (.blackBox a)) (h : blackBoxOk c.structs f.decls τ a = true)
    (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) : DeadAt c I env st s := by
  simp only [blackBoxOk, Bool.and_eq_true] at h
  obtain ⟨hτ, ha⟩ := h
  obtain ⟨xa, hxa, hfa⟩ := argOk_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
  have hsa : xa.isScalar = true :=
    Val.isScalar_of_fits (by rwa [Val.fitsIn_eq_fits_of_value hτ] at hfa)
  exact DeadAt.ok1 hd (by rw [hinst]; simp [H.stepInst, hxa, hsa]) hfa

theorem ovfEval_lt (oop : OvfOp) (bits x y : Nat) : (oop.eval bits x y).1 < 2 ^ bits := by
  cases oop <;> simp only [OvfOp.eval] <;> exact wrap_lt _ _

theorem dead_ovf {oop : OvfOp} {a b : Operand} {d₁ d₂ : Nat} {τ₁ τ₂ : Ty}
    (hd : s.dsts = [(d₁, τ₁), (d₂, τ₂)]) (hinst : s.inst = .base (.ovf oop a b))
    (h : ovfOk f.decls τ₁ τ₂ a b = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  unfold ovfOk at h
  cases hna : opBits f.decls a with
  | none => simp [hna] at h
  | some n =>
    simp only [hna, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hbits⟩, hτ₂⟩, hτ₁⟩ := h
    obtain ⟨xa, ta, hxa, hta, -, hfa⟩ :=
      valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    obtain ⟨xb, tb, hxb, htb, -, hfb⟩ :=
      valOp_eval hb (hx b (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    simp only [opBits, hta, htb, Option.map_some, Option.some.injEq] at hna hbits
    have hbx : xa.bits = xb.bits := by rw [fits_bits hfa, fits_bits hfb]; exact hna.trans hbits
    have hn : xa.bits = n := (fits_bits hfa).trans hna
    have hbits' : ta.bits = tb.bits := hna.trans hbits
    rcases hp : OvfOp.eval oop xa.bits (st.word xa) (st.word xb) with ⟨r, fl⟩
    have hr : r < 2 ^ xa.bits := by
      have := ovfEval_lt oop xa.bits (st.word xa) (st.word xb)
      rw [hp] at this
      exact this
    subst hτ₂ hτ₁
    have hp' : OvfOp.eval oop xb.bits (st.word xa) (st.word xb) = (r, fl) := by rw [← hbx]; exact hp
    -- The first result is `add`'s or `sub`'s for `uaddo`, `saddo` and `usubo`, `ssubo` (a pointer
    -- operand keeps its origin), the wrapped integer for the others; it fits the width in each
    -- case.
    have hok : ∀ v₁ : H.Val, v₁.fits (.int n) = true →
        H.stepInst c I env st (.base (.ovf oop a b)) =
          .ok [v₁, H.Val.int 1 (if fl then 1 else 0)] st → DeadAt c I env st s :=
      fun v₁ hfit hstep => DeadAt.ok2 (v₁ := v₁) (v₂ := H.Val.int 1 (if fl then 1 else 0)) hd
        (by rw [hinst]; exact hstep) (Val.fitsIn_of_fits hfit) (fits_i1 _ _)
    cases oop with
    | uaddo =>
      obtain ⟨v, hv, hfv⟩ := binVal_fits st (op := .add) rfl hfa hfb hbits' (Or.inr rfl)
      rw [hna] at hfv
      exact hok v hfv (by
        simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp', hv])
    | saddo =>
      obtain ⟨v, hv, hfv⟩ := binVal_fits st (op := .add) rfl hfa hfb hbits' (Or.inr rfl)
      rw [hna] at hfv
      exact hok v hfv (by
        simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp', hv])
    | usubo =>
      obtain ⟨v, hv, hfv⟩ := binVal_fits st (op := .sub) rfl hfa hfb hbits' (Or.inr rfl)
      rw [hna] at hfv
      exact hok v hfv (by
        simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp', hv])
    | ssubo =>
      obtain ⟨v, hv, hfv⟩ := binVal_fits st (op := .sub) rfl hfa hfb hbits' (Or.inr rfl)
      rw [hna] at hfv
      exact hok v hfv (by
        simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp', hv])
    | _ =>
      refine hok (H.Val.int xb.bits r) ?_ (by
        simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp'])
      rw [← hbx, hn]
      rw [hn] at hr
      exact fits_int_self hr

theorem divOvfEval_lt (dop : DivOvfOp) {bits x y : Nat} (hx : x < 2 ^ bits) (hy : y < 2 ^ bits) :
    (dop.eval bits x y).1 < 2 ^ bits := by
  cases dop
  · exact binEval_lt (op := .evmUdiv) rfl hx hy (.inr rfl)
  · exact binEval_lt (op := .evmSdiv) rfl hx hy (.inr rfl)

/-- An overflowing division on two scalars of one width: the quotient (`evm_udiv`'s, `evm_sdiv`'s), below the width, and the
    `i1` flag; never stuck, no state change. -/
theorem dead_divOvf {dop : DivOvfOp} {a b : Operand} {d₁ d₂ : Nat} {τ₁ τ₂ : Ty}
    (hd : s.dsts = [(d₁, τ₁), (d₂, τ₂)]) (hinst : s.inst = .divOvf dop a b)
    (h : ovfOk f.decls τ₁ τ₂ a b = true) (hx : ∀ o ∈ s.inst.args, OperandOk f c.structs env o) :
    DeadAt c I env st s := by
  unfold ovfOk at h
  cases hna : opBits f.decls a with
  | none => simp [hna] at h
  | some n =>
    simp only [hna, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hbits⟩, hτ₂⟩, hτ₁⟩ := h
    obtain ⟨xa, ta, hxa, hta, -, hfa⟩ :=
      valOp_eval ha (hx a (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    obtain ⟨xb, tb, hxb, htb, -, hfb⟩ :=
      valOp_eval hb (hx b (by simp [hinst, H.HInst.args, H.HInst.skel, Inst.args]))
    simp only [opBits, hta, htb, Option.map_some, Option.some.injEq] at hna hbits
    have hbx : xa.bits = xb.bits := by rw [fits_bits hfa, fits_bits hfb]; exact hna.trans hbits
    have hn : xa.bits = n := (fits_bits hfa).trans hna
    subst hτ₂ hτ₁
    have hwa : st.word xa < 2 ^ xa.bits := by rw [fits_bits hfa]; exact word_lt st hfa
    have hwb : st.word xb < 2 ^ xa.bits := by rw [hbx, fits_bits hfb]; exact word_lt st hfb
    rcases hp : dop.eval xa.bits (st.word xa) (st.word xb) with ⟨r, fl⟩
    have hr : r < 2 ^ n := by
      have := divOvfEval_lt dop hwa hwb
      rw [hp, hn] at this
      exact this
    have hp' : dop.eval xb.bits (st.word xa) (st.word xb) = (r, fl) := by rw [← hbx]; exact hp
    refine DeadAt.ok2 (v₁ := .int xb.bits r) (v₂ := .int 1 (if fl then 1 else 0)) hd ?_ ?_ (fits_i1 _ _)
    · rw [hinst]
      simp [H.stepInst, hxa, hxb, Val.isScalar_of_fits hfa, Val.isScalar_of_fits hfb, hbx, hp']
    · rw [← hbx, hn]
      exact Val.fitsIn_of_fits (fits_int_self hr)

end dead

end Fe.Sonatina.Cfg.AdceH
