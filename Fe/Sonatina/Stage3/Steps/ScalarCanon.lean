import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Steps.KnownBits
import Fe.Sonatina.Steps.SchemasS
import Fe.Sonatina.Steps.SchemasI
import Fe.Sonatina.Steps.SchemasS2
import Fe.Sonatina.Stage3.Steps.DefFacts

/-!
# The word identities `scalar_canonicalize` rewrites by (`s3/aggcomb`, tier 2)

`scalar_canonicalize` rewrites a statement of a word identity to a shorter one and removes the temporary it no longer reads:

| the statements (`t`, `v` values, `x` a value) | become |
|---|---|
| `t = shr k x; v = and t 255` (`k` a multiple of 8 up to 248) | `v = evm_byte ((248 - k) / 8) x` |
| `t = shl k x; v = sar k t` (`k` a multiple of 8, 8 to 248) | `v = evm_signextend ((248 - k) / 8) x` |
| `v = mul x 2^j`, `v = mul 2^j x` | `v = shl j x` |

(at `i256`).  `checkFunc f₁ f₂` is, as `KbAlias`'s, two hops:

* `rwFunc f₁` (**hop A**, `rwSim`): the statement `v` of each of these is replaced by its new instruction; the temporary stays.  The
  environments and states are equal, and no dominance is needed: the temporary is the statement just before, so what it computed
  is still in the environment and the state is still the one it ran in (`PrevFact`, `rwGo_sim`).  The identities are `BinOp.eval`
  equalities on words (`eval_byte`, `byte_pair`, `sext_pair`, `mul_shl`), true of a pointer operand too: none of the operations
  keeps a pointer's origin, they compute on its word (`binVal_L`, `binVal_R`);
* the removal of the dead temporary (**hop B**) is `AdceH.checkFunc`.
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps Fe.Sonatina.Steps.Schemas

/-! ## Word identities -/

theorem ofNat_mod (n : Nat) : UInt256.ofNat n = UInt256.ofNat (n % W) := by
  unfold UInt256.ofNat
  simp [Fin.ofNat, W, UInt256.size]

theorem eval_byte {i : Nat} (n : Nat) (hi : i < 32) : BinOp.eval .evmByte 256 i n = byteW i (n % W) := by
  simp only [BinOp.eval]
  rw [ofNat_mod n]
  exact byteAt_toNat (lt_trans hi (by decide)) (Nat.mod_lt _ (by decide))

theorem eval_signextend {b : Nat} (n : Nat) (hb : b < 32) :
    BinOp.eval .evmSignExtend 256 b n = signextendW b (n % W) := by
  simp only [BinOp.eval]
  rw [ofNat_mod n]
  exact signextend_toNat (lt_trans hb (by decide)) (Nat.mod_lt _ (by decide))

theorem eval_shr (k n : Nat) : BinOp.eval .shr 256 k n = shrW k n := rfl

theorem eval_shl (k n : Nat) : BinOp.eval .shl 256 k n = shlW k n := by
  simp only [BinOp.eval, shlW, wrap_natCast]

theorem eval_mul (x y : Nat) : BinOp.eval .mul 256 x y = x * y % W := by
  simp only [BinOp.eval]
  exact_mod_cast wrap_natCast (x * y)

theorem eval_and (x y : Nat) : BinOp.eval .and 256 x y = x &&& y := rfl

theorem testBit_mod_W {n i : Nat} (hi : i < 256) : (n % W).testBit i = n.testBit i := by
  simp only [W]
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

/-- `(x >>> 8 (31 - i)) & 255` is byte `i`. -/
theorem byte_pair {i : Nat} (n : Nat) (hi : i < 32) :
    BinOp.eval .and 256 (BinOp.eval .shr 256 ((31 - i) * 8) n) 255 = BinOp.eval .evmByte 256 i n := by
  rw [eval_byte n hi, eval_and, eval_shr]
  simp only [byteW, if_neg (show ¬ 31 < i by omega), shrW, if_neg (show ¬ 256 ≤ (31 - i) * 8 by omega)]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases ht : t < 8
  · rw [testBit_mod_W (by omega)]
  · rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [ht]

theorem shlW_lt' (s y : Nat) : shlW s y < W := by
  unfold shlW
  split
  · exact by decide
  · exact Nat.mod_lt _ (by simp [W])

/-- `sar k (shl k x)` is the sign extension from bit `255 - k`, `k = 248 - 8 b`. -/
theorem sext_pair {b : Nat} (n : Nat) (hb : b < 31) :
    BinOp.eval .sar 256 (248 - 8 * b) (BinOp.eval .shl 256 (248 - 8 * b) n) = BinOp.eval .evmSignExtend 256 b n := by
  have hs : 248 - 8 * b < 256 := by omega
  rw [eval_shl, eval_signextend n (by omega), sar_eq (shlW_lt' _ _)]
  have hy : n % W < W := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [testBit_sarW (shlW_lt' _ _) hs hi, testBit_signextendW hy (by omega) hi]
    have hsh : ∀ j, j < 256 → (shlW (248 - 8 * b) n).testBit j =
        (decide (248 - 8 * b ≤ j) && n.testBit (j - (248 - 8 * b))) := fun j hj => testBit_shlW hs hj
    split
    · next h1 =>
      rw [hsh _ h1, if_pos (by omega), testBit_mod_W (by omega)]
      simp only [show 248 - 8 * b ≤ 248 - 8 * b + i by omega, decide_true, Bool.true_and]
      congr 1; omega
    · next h1 =>
      rw [hsh 255 (by omega), if_neg (by omega), testBit_mod_W (by omega)]
      simp only [show 248 - 8 * b ≤ 255 by omega, decide_true, Bool.true_and]
      congr 1; omega
  · rw [testBit_hi (sarW_lt (shlW_lt' _ _)) (by omega)]
    have h1 : signextendW b (n % W) < W := by
      have := Op2.eval_lt .signextend (x := b) (y := n % W) (lt_trans (show b < 32 by omega) (by decide)) hy
      simpa [Op2.eval] using this
    rw [testBit_hi h1 (by omega)]

/-- A multiplication by `2 ^ j` is a shift. -/
theorem mul_shl {j : Nat} (hj : j < 256) (n : Nat) : BinOp.eval .mul 256 n (2 ^ j) = BinOp.eval .shl 256 j n := by
  rw [eval_mul, eval_shl]
  unfold shlW
  rw [if_neg (by omega), Nat.shiftLeft_eq]

theorem mul_shl' {j : Nat} (hj : j < 256) (n : Nat) : BinOp.eval .mul 256 (2 ^ j) n = BinOp.eval .shl 256 j n := by
  rw [← mul_shl hj n, eval_mul, eval_mul, Nat.mul_comm]

/-! ## The operations on words, on a pointer or an integer operand -/

/-- The operations whose result on a pointer operand is that on its word: `binVal` keeps no origin. -/
def PtrFree (op : BinOp) : Prop :=
  op = .shr ∨ op = .shl ∨ op = .sar ∨ op = .mul ∨ op = .evmByte ∨ op = .evmSignExtend

theorem PtrFree.not_generic {op : BinOp} (h : PtrFree op) : op.generic = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem PtrFree.ptrBin {op : BinOp} (h : PtrFree op) (b o k : Nat) (f : Bool) : H.ptrBin op b o k f = none := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.ptrBin]

theorem binVal_L {st : H.State} {op : BinOp} (hop : PtrFree op) {a : Nat} {x : H.Val} (hx : x.isScalar = true) :
    H.binVal st op (.int 256 a) x = if x.bits = 256 then some (.int 256 (op.eval 256 a (st.word x))) else none := by
  cases x with
  | int bits n =>
    by_cases hb : bits = 256
    · subst hb
      simp [H.binVal, hop.not_generic, H.Val.bits, H.State.word, H.Val.word]
    · simp [H.binVal, hop.not_generic, H.Val.bits, hb, Ne.symm hb]
  | ptr b o =>
    simp [H.binVal, hop.not_generic, H.Val.bits, hop.ptrBin]
  | agg fs => simp [H.Val.isScalar] at hx
  | cref g ty p => simp [H.Val.isScalar] at hx

theorem binVal_R {st : H.State} {op : BinOp} (hop : PtrFree op) {b : Nat} {x : H.Val} (hx : x.isScalar = true) :
    H.binVal st op x (.int 256 b) = if x.bits = 256 then some (.int 256 (op.eval 256 (st.word x) b)) else none := by
  cases x with
  | int bits n =>
    by_cases hb : bits = 256
    · subst hb
      simp [H.binVal, hop.not_generic, H.Val.bits, H.State.word, H.Val.word]
    · simp [H.binVal, hop.not_generic, H.Val.bits, hb]
  | ptr b' o =>
    simp [H.binVal, hop.not_generic, H.Val.bits, hop.ptrBin]
  | agg fs => simp [H.Val.isScalar] at hx
  | cref g ty p => simp [H.Val.isScalar] at hx

/-- A binary instruction that gives values: its operands are scalars that evaluate, and `binVal` gives the value; it keeps the
    state. -/
theorem stepInst_bin_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {op : BinOp} {a b : Operand}
    {vals : List H.Val} :
    H.stepInst c I e st (.base (.bin op a b)) = .ok vals st₁ ↔
      ∃ x y v, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧
        H.binVal st op x y = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hb : H.evalOp e b with
      | none => simp [hx, hb]
      | some y =>
        cases hy : y.isScalar with
        | false => simp [hx, hy, hb]
        | true =>
          cases hv : H.binVal st op x y with
          | none => simp [hx, hy, hv]
          | some v =>
            simp [hx, hy, hv]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem stepInst_bin_not_exit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand}
    {x : Exit World} : H.stepInst c I e st (.base (.bin op a b)) ≠ .exit x := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      cases H.binVal st op x' y <;> simp

theorem stepInst_bin_not_ub {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} :
    H.stepInst c I e st (.base (.bin op a b)) ≠ .ub := by
  simp only [H.stepInst]
  cases H.evalOp e a <;> simp
  next x' =>
    cases x'.isScalar <;> simp
    cases H.evalOp e b <;> simp
    next y =>
      cases y.isScalar <;> simp
      cases H.binVal st op x' y <;> simp

/-! ## The rewrites -/

/-- What a statement just before this one has left in the environment and the state: a `shr` or `shl` of an immediate by a
    value gave its result, which is bound, and running it again gives it. -/
def PrevFact (prev : Option HStmt) (e : HEnv) (st : H.State) : Prop :=
  ∀ (op : BinOp) (k x t : Nat) (ty : Ty), prev = some ⟨[(t, ty)], .base (.bin op (.imm 256 k) (.var x))⟩ →
    (op = .shr ∨ op = .shl) → x ≠ t →
    ∃ xv w, e[x]? = some xv ∧ xv.isScalar = true ∧ e[t]? = some w ∧ H.binVal st op (.int 256 k) xv = some w

/-- The exponent `j < 256` with `2 ^ j = c`, if there is one. -/
def pow2? (c : Nat) : Option Nat := (List.range 256).find? fun j => 2 ^ j == c

theorem pow2?_spec {c j : Nat} (h : pow2? c = some j) : j < 256 ∧ 2 ^ j = c := by
  have := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp hm, by simpa using this⟩

/-- A statement `v = op a b`. -/
def binOf? (s : HStmt) : Option (Nat × Ty × BinOp × Operand × Operand) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.bin op a b) => some (v, ty, op, a, b)
  | _, _ => none

theorem binOf?_eq {s : HStmt} {v : Nat} {ty : Ty} {op : BinOp} {a b : Operand}
    (h : binOf? s = some (v, ty, op, a, b)) : s = ⟨[(v, ty)], .base (.bin op a b)⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty'⟩, _ | ⟨d₂, ds⟩⟩ <;> try (simp [binOf?] at h; done)
  cases i with
  | base b' =>
    cases b' <;> try (simp [binOf?] at h; done)
    simp only [binOf?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  | _ => simp [binOf?] at h

/-- `t = shr k x` before `v = and t 255`: the byte `(248 - k) / 8` of `x`. -/
def byteRw (t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shr, .imm w k, .var x) =>
    if t' == t && w == 256 && x != t && k % 8 == 0 && k ≤ 248 then
      some (.base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)))
    else none
  | _ => none

/-- `t = shl k x` before `v = sar k t`: the sign extension from byte `(248 - k) / 8`. -/
def sextRw (k' t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shl, .imm w k, .var x) =>
    if t' == t && w == 256 && x != t && k == k' && k % 8 == 0 && 8 ≤ k && k ≤ 248 then
      some (.base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) (.var x)))
    else none
  | _ => none

/-- A multiplication by `2 ^ j`. -/
def mulRw (x c : Nat) : Option HInst :=
  (pow2? c).map fun j => .base (.bin .shl (.imm 256 j) (.var x))

/-- The instruction the statement `s` is rewritten to, given the statement `prev` before it. -/
def rewriteInst (prev : Option HStmt) (s : HStmt) : Option HInst :=
  match binOf? s with
  | some (_, _, .and, .var t, .imm w c) => if w == 256 && c == 255 then prev.bind (byteRw t) else none
  | some (_, _, .sar, .imm w k, .var t) => if w == 256 then prev.bind (sextRw k t) else none
  | some (_, _, .mul, .var x, .imm w c) => if w == 256 then mulRw x c else none
  | some (_, _, .mul, .imm w c, .var x) => if w == 256 then mulRw x c else none
  | _ => none

/-- The statements of a block with each rewrite applied, `prev` the original statement before the first. -/
def rwGo : Option HStmt → List HStmt → List HStmt
  | _, [] => []
  | prev, s :: rest =>
    (match rewriteInst prev s with
      | some i' => (⟨s.dsts, i'⟩ : HStmt)
      | none => s) :: rwGo (some s) rest

def rwBlock (b : HBlock) : HBlock := { b with body := rwGo none b.body }

/-- `f` with each statement rewritten by its predecessor's. -/
def rwFunc (f : HFunc) : HFunc := { f with blocks := f.blocks.map rwBlock }

/-! ## The rewrites are sound -/

/-- The rewrites, as relations: the statement before, the statement, and the instruction it becomes. -/
inductive Rw : Option HStmt → HStmt → HInst → Prop
  | byte {v t k x : Nat} {ty ty' : Ty} (hx : x ≠ t) (hk : k % 8 = 0) (hk' : k ≤ 248) :
      Rw (some ⟨[(t, ty')], .base (.bin .shr (.imm 256 k) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .and (.var t) (.imm 256 255))⟩
        (.base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)))
  | sext {v t k x : Nat} {ty ty' : Ty} (hx : x ≠ t) (hk : k % 8 = 0) (hk1 : 8 ≤ k) (hk2 : k ≤ 248) :
      Rw (some ⟨[(t, ty')], .base (.bin .shl (.imm 256 k) (.var x))⟩)
        ⟨[(v, ty)], .base (.bin .sar (.imm 256 k) (.var t))⟩
        (.base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) (.var x)))
  | mulR {prev : Option HStmt} {v x c j : Nat} {ty : Ty} (hj : pow2? c = some j) :
      Rw prev ⟨[(v, ty)], .base (.bin .mul (.var x) (.imm 256 c))⟩ (.base (.bin .shl (.imm 256 j) (.var x)))
  | mulL {prev : Option HStmt} {v x c j : Nat} {ty : Ty} (hj : pow2? c = some j) :
      Rw prev ⟨[(v, ty)], .base (.bin .mul (.imm 256 c) (.var x))⟩ (.base (.bin .shl (.imm 256 j) (.var x)))

theorem byteRw_spec {t : Nat} {p : HStmt} {i' : HInst} (h : byteRw t p = some i') :
    ∃ (ty' : Ty) (k x : Nat), p = ⟨[(t, ty')], .base (.bin .shr (.imm 256 k) (.var x))⟩ ∧ x ≠ t ∧ k % 8 = 0 ∧
      k ≤ 248 ∧ i' = .base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)) := by
  unfold byteRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a, b⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a <;> try (simp at h; done)
    cases b <;> try (simp at h; done)
    next w k x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && k % 8 == 0 && decide (k ≤ 248)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨ht, hw⟩, hx⟩, hk⟩, hk'⟩ := hc
        subst ht hw
        exact ⟨ty', k, x, binOf?_eq hb, hx, hk, hk', (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem sextRw_spec {k' t : Nat} {p : HStmt} {i' : HInst} (h : sextRw k' t p = some i') :
    ∃ (ty' : Ty) (k x : Nat), p = ⟨[(t, ty')], .base (.bin .shl (.imm 256 k) (.var x))⟩ ∧ x ≠ t ∧ k = k' ∧
      k % 8 = 0 ∧ 8 ≤ k ∧ k ≤ 248 ∧ i' = .base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) (.var x)) := by
  unfold sextRw at h
  cases hb : binOf? p with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨t', ty', op, a, b⟩ := r
    rw [hb] at h
    cases op <;> try (simp at h; done)
    cases a <;> try (simp at h; done)
    cases b <;> try (simp at h; done)
    next w k x =>
      dsimp only at h
      by_cases hc : (t' == t && w == 256 && x != t && k == k' && k % 8 == 0 && decide (8 ≤ k) && decide (k ≤ 248)) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨ht, hw⟩, hx⟩, hkk⟩, hk⟩, hk1⟩, hk2⟩ := hc
        subst ht hw
        exact ⟨ty', k, x, binOf?_eq hb, hx, hkk, hk, hk1, hk2, (Option.some.inj h).symm⟩
      · rw [if_neg hc] at h
        cases h

theorem mulRw_spec {x c : Nat} {i' : HInst} (h : mulRw x c = some i') : ∃ j, pow2? c = some j ∧
    i' = .base (.bin .shl (.imm 256 j) (.var x)) := by
  unfold mulRw at h
  cases hp : pow2? c with
  | none => simp [hp] at h
  | some j =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    exact ⟨j, rfl, h.symm⟩

theorem rewriteInst_rw {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : rewriteInst prev s = some i') :
    Rw prev s i' := by
  unfold rewriteInst at h
  cases hb : binOf? s with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨v, ty, op, a, b⟩ := r
    rw [hb] at h
    have hs := binOf?_eq hb
    subst hs
    cases op <;> try (simp at h; done)
    case and =>
      cases a <;> try (simp at h; done)
      cases b <;> try (simp at h; done)
      next t w c =>
        dsimp only at h
        by_cases hc : (w == 256 && c == 255) = true
        · rw [if_pos hc] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hw, hc⟩ := hc
          subst hw hc
          cases prev with
          | none => simp at h
          | some p =>
            obtain ⟨ty', k, x, rfl, hx, hk, hk', rfl⟩ := byteRw_spec (by simpa using h)
            exact .byte hx hk hk'
        · rw [if_neg hc] at h
          cases h
    case mul =>
      cases a <;> try (simp at h; done)
      · next x =>
        cases b <;> try (simp at h; done)
        next w c =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            obtain ⟨j, hj, rfl⟩ := mulRw_spec h
            exact .mulR hj
          · rw [if_neg hc] at h
            cases h
      · next w c =>
        cases b <;> try (simp at h; done)
        next x =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            obtain ⟨j, hj, rfl⟩ := mulRw_spec h
            exact .mulL hj
          · rw [if_neg hc] at h
            cases h
    case sar =>
      cases a <;> try (simp at h; done)
      next w k =>
        cases b <;> try (simp at h; done)
        next t =>
          dsimp only at h
          by_cases hc : (w == 256) = true
          · rw [if_pos hc] at h
            simp only [beq_iff_eq] at hc
            subst hc
            cases prev with
            | none => simp at h
            | some p =>
              obtain ⟨ty', k', x, rfl, hx, rfl, hk, hk1, hk2, rfl⟩ := sextRw_spec (by simpa using h)
              exact .sext hx hk hk1 hk2
          · rw [if_neg hc] at h
            cases h

theorem binVal_int {st : H.State} {op : BinOp} (hop : op.generic = false) (bits a b : Nat) :
    H.binVal st op (.int bits a) (.int bits b) = some (.int bits (op.eval bits a b)) := by
  simp [H.binVal, hop, H.Val.bits]

/-- The values a rewritten instruction gives, from the environment and the state its predecessor left, are the original's. -/
theorem rewrite_ok {c : H.Ctx} {I : ExecutionEnv} {prev : Option HStmt} {s : HStmt} {i' : HInst}
    (h : Rw prev s i') {e : HEnv} {st : H.State} (hp : PrevFact prev e st) {vals : List H.Val} {st₁ : H.State}
    (hi : H.stepInst c I e st i' = .ok vals st₁) : H.stepInst c I e st s.inst = .ok vals st₁ := by
  cases h with
  | @byte v t k x ty ty' hx hk hk' =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inl rfl) hx
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha hy
    subst ha
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inl rfl) hxs] at hw
      by_contra hb
      simp [hb] at hw
    rw [binVal_L (Or.inl rfl) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨w, .int 256 255, v, ?_, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_int rfl]
      congr 2
      have h31 : (31 - (248 - k) / 8) * 8 = k := by omega
      have := byte_pair (i := (248 - k) / 8) (st₁.word xv) (by omega)
      rw [h31] at this
      exact this
  | @sext v t k x ty ty' hx hk hk1 hk2 =>
    obtain ⟨xv, w, hxe, hxs, hte, hw⟩ := hp _ _ _ _ _ rfl (Or.inr rfl) hx
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha hy
    subst ha
    rw [hxe] at hy
    cases hy
    have hbits : xv.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hxs] at hw
      by_contra hb
      simp [hb] at hw
    rw [binVal_L (Or.inr (Or.inl rfl)) hxs, if_pos hbits] at hw
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hxs, if_pos hbits] at hv
    have hw' := (Option.some.inj hw).symm
    have hv' := (Option.some.inj hv).symm
    refine stepInst_bin_ok.mpr ⟨.int 256 _, w, v, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [H.evalOp] using hte
    · rw [hw']; rfl
    · rw [hw', hv', binVal_L (Or.inr (Or.inr (Or.inl rfl))) rfl]
      simp only [H.Val.bits, H.State.word, H.Val.word, ↓reduceIte]
      congr 2
      have h1 : 248 - 8 * ((248 - k) / 8) = k := by omega
      have := sext_pair (b := (248 - k) / 8) (st₁.word xv) (by omega)
      rw [h1] at this
      exact this
  | @mulR prev v x c j ty hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_L (Or.inr (Or.inl rfl)) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨y, .int 256 _, _, hy, hys, rfl, rfl, ?_, rfl, rfl⟩
    rw [binVal_R (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact mul_shl hj1 _
  | @mulL prev v x c j ty hj =>
    obtain ⟨hj1, hj2⟩ := pow2?_spec hj
    obtain ⟨a, y, v, ha, has, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at ha
    subst ha
    have hbits : y.bits = 256 := by
      rw [binVal_L (Or.inr (Or.inl rfl)) hys] at hv
      by_contra hb
      simp [hb] at hv
    rw [binVal_L (Or.inr (Or.inl rfl)) hys, if_pos hbits] at hv
    have hv' := (Option.some.inj hv).symm
    subst hv'
    refine stepInst_bin_ok.mpr ⟨.int 256 _, y, _, rfl, rfl, hy, hys, ?_, rfl, rfl⟩
    rw [binVal_L (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hys, if_pos hbits]
    congr 2
    rw [← hj2]
    exact mul_shl' hj1 _

/-! ## The statements one after the other -/

theorem prevFact_none (e : HEnv) (st : H.State) : PrevFact none e st := by
  intro op k x t ty h
  cases h

/-- After a statement of the shape `PrevFact` speaks of that gave values: what it computed is bound, and running it again gives
    it. -/
theorem prevFact_succ {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} {e e₁ : HEnv} {st st₁ : H.State} {vs : List H.Val}
    (hs : HStep c I e st s (.ok vs st₁)) (hbv : H.bindVals c.structs e s.dsts vs = some e₁) :
    PrevFact (some s) e₁ st₁ := by
  intro op k x t ty hsome hop hxt
  have hs' : s = ⟨[(t, ty)], .base (.bin op (.imm 256 k) (.var x))⟩ := Option.some.inj hsome
  subst hs'
  cases hs with
  | ok hi =>
    obtain ⟨x', y, v, hx', hxs, hy, hys, hv, rfl, rfl⟩ := stepInst_bin_ok.mp hi
    simp only [H.evalOp, Option.some.injEq] at hx'
    subst hx'
    simp only [H.evalOp] at hy
    have he₁ := DefFacts.bindVals_single (show H.bindVals c.structs e [(t, ty)] [v] = some e₁ from hbv)
    refine ⟨y, v, ?_, hys, ?_, hv⟩
    · rw [he₁]
      rw [insert_get, if_neg hxt.symm]
      exact hy
    · rw [he₁]; simp
  | alloca hs' _ _ _ => cases hs'
  | objAlloc hs' _ _ _ => cases hs'
  | malloc hs' _ _ _ _ _ => cases hs'

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem hstep_rw_ok {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : Rw prev s i') {e : HEnv} {st : H.State}
    (hp : PrevFact prev e st) {vs : List H.Val} {st₁ : H.State} (hs : HStep c I e st ⟨s.dsts, i'⟩ (.ok vs st₁)) :
    HStep c I e st s (.ok vs st₁) := by
  obtain ⟨op, a, b, rfl⟩ : ∃ op a b, i' = .base (.bin op a b) := by cases h <;> exact ⟨_, _, _, rfl⟩
  cases hs with
  | ok hi => exact .ok (rewrite_ok h hp hi)
  | alloca hs' _ _ _ => cases hs'
  | objAlloc hs' _ _ _ => cases hs'
  | malloc hs' _ _ _ _ _ => cases hs'

theorem hstep_rw_halt {prev : Option HStmt} {s : HStmt} {i' : HInst} (h : Rw prev s i') {e : HEnv} {st : H.State}
    {x : H.Outcome} (hs : HStep c I e st ⟨s.dsts, i'⟩ (.halt x)) : False := by
  obtain ⟨op, a, b, rfl⟩ : ∃ op a b, i' = .base (.bin op a b) := by cases h <;> exact ⟨_, _, _, rfl⟩
  cases hs with
  | exit hi => exact stepInst_bin_not_exit hi
  | ub hi => exact stepInst_bin_not_ub hi
  | exhausted hs' _ _ _ => cases hs'

/-- The rewritten statements of a block run as the original, from a point where the predecessor's fact holds. -/
theorem rwGo_sim {C : CallRel (HLang c I)} :
    ∀ (l : List HStmt) (prev : Option HStmt) {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      PrevFact prev e st → ExecBodyO (HLang c I) C e (rwGo prev l) st o → ExecBodyO (HLang c I) C e l st o
  | [], prev, e, st, o, _, h => by simpa [rwGo] using h
  | s :: rest, prev, e, st, o, hp, h => by
    simp only [rwGo] at h
    cases hr : rewriteInst prev s with
    | some i' =>
      simp only [hr] at h
      have hrw := rewriteInst_rw hr
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · have hs₀ := hstep_rw_ok hrw hp hs
        exact .step hs₀ hbv (rwGo_sim rest (some s) (prevFact_succ hs₀ hbv) hrr)
      · exact (hstep_rw_halt hrw hs).elim
      · obtain ⟨op, a, b, rfl⟩ : ∃ op a b, i' = .base (.bin op a b) := by cases hrw <;> exact ⟨_, _, _, rfl⟩
        cases hi
      · obtain ⟨op, a, b, rfl⟩ : ∃ op a b, i' = .base (.bin op a b) := by cases hrw <;> exact ⟨_, _, _, rfl⟩
        cases hi
    | none =>
      simp only [hr] at h
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · exact .step hs hbv (rwGo_sim rest (some s) (prevFact_succ hs hbv) hrr)
      · exact .halt hs
      · refine .call (hSyn_call.mpr hi) ha hc hbv (rwGo_sim rest (some s) ?_ hrr)
        intro op k x t ty hsome
        have hs' : s = ⟨[(t, ty)], .base (.bin op (.imm 256 k) (.var x))⟩ := Option.some.inj hsome
        subst hs'
        cases hi
      · exact .callHalt (hSyn_call.mpr hi) ha hc

theorem block_rwFunc {f : HFunc} {id : Nat} {b' : HBlock} (h : hSyn.block? (rwFunc f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = rwBlock b := by
  simp only [Syn.block?, hSyn, rwFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, rwBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, rwBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

theorem oneBlock_rw {C : CallRel (HLang c I)} {f : HFunc} {s : (HLang c I).BState} {n : Next (HLang c I)}
    (h : OneBlock (HLang c I) C (rwFunc f) s n) : OneBlock (HLang c I) C f s n := by
  obtain ⟨env, prev, id, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    exact .goto hb₀ he (rwGo_sim b.body none (prevFact_none _ _) hbody) ht
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    exact .ret hb₀ he (rwGo_sim b.body none (prevFact_none _ _) hbody) ht
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    exact .halt hb₀ he (rwGo_sim b.body none (prevFact_none _ _) hbody) ht
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl⟩ := block_rwFunc hb
    exact .bodyHalt hb₀ he (rwGo_sim b.body none (prevFact_none _ _) hbody)

theorem execBlocks_rw {C : CallRel (HLang c I)} {f : HFunc} {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (rwFunc f) s o) : ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih => exact .next (oneBlock_rw h₁) ih
  | done h₁ => exact .done (oneBlock_rw h₁)

/-- The rewrites substituted: the same behaviour, for any calls. -/
theorem rwSim (f : HFunc) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (rwFunc f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (rwFunc f) C C' hC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map rwBlock).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = rwBlock b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_rw hr⟩, hog⟩

end sim

/-! ## The check -/

/-- `f₂` is `f₁` with the rewrites applied (hop A) and the dead statements removed (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  AdceH.checkFunc structs globals (rwFunc f₁) f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ :=
  FuncSim.trans_eqWith (AdceH.checkFunc_sound h c I hc hg) (rwSim f₁ c I)

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  AdceH.whyFunc structs globals (rwFunc f₁) f₂

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its rewrites applied. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.ScalarCanon
