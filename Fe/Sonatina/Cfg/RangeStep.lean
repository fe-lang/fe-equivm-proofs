import Fe.Sonatina.Cfg.RangeFacts
import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.AdceHEvm

/-!
# The facts after a statement (tier 3 of `known_bits_simplify`, `s3/kb3`)

`stepFacts F s` is the claim after statement `s` from the claim `F` before it: the facts about the values `s` defines are
erased, and `s` adds an interval for its result when a rule gives one (`resultIv`), and the comparison it makes when its
operands have intervals (`resultCond`: `lt`, `gt`, `le`, `ge`, `eq`, `ne`, `is_zero`).  `stepFacts_holds` is the soundness.  The rules of `resultIv`:

* a binary operation on operands that have intervals: `binIv`, else, when the operation is not a generic division (which H
  leaves stuck), every word (`Iv.word`: the operands are integers, so the result is one: `bin_result`);
* `and x m` for a mask `m` below the word's maximum, whatever `x` is;
* `shl k y` with an immediate amount `k`, whatever `y` is: `shlTop k` (at most `2 ^ 256 - 2 ^ k`, a multiple of `2 ^ k`; `binVal_shl_imm`:
  H keeps no pointer's origin for `shl`, so the result is an integer of 256 bits); `binIv` gives the same where the shift may overflow;
* `evm_byte a b` bound to an `i256`, whatever `a` and `b` are: below `2 ^ 8` (`byteIv`, `binVal_evmByte`: H never keeps a
  pointer's origin for it, and a value bound at `i256` is an integer of 256 bits, `bindVals_i256`);
* the size of the calldata, which is below `2 ^ 64` where `CalldataFits`;
* an EVM operation whose result H gives as an integer (`evmWordOp`: the operations that touch no memory and give one value,
  and `keccak256`), `sym_size`: every word (`evmH_word`, `stepInst_symSize`; the size of a symbol is bounded by the type of
  the value it is bound to, `bindVals_int_lt`);
* `evm_mload_bytes a len` with an immediate `len ≤ 32`: below `2 ^ (8 * len)` (`stepInst_mloadBytes`).

`codeStep` is `stepFacts` where the code is shorter than `2 ^ 64` bytes (`CodeFits`, a condition of constructors only): the size of
the code is below `2 ^ 64` (`codeStep_holds`).

A pointer is never claimed: no rule claims a parameter, a phi, a load, a call or a cast, nor an `add`, `or`, ... with an operand
that has no claim (which keep a pointer's origin in H; `evm_byte`, `shl` and the masks below the word's maximum do not).
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- An `and` with an immediate mask `m` below the word's maximum: the result is below `m` whatever the other operand is
    (a pointer's origin is kept only by the full mask). -/
def maskIv : Operand → Operand → Option Iv
  | _, .imm 256 m => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | .imm 256 m, _ => if m < 2 ^ 256 - 1 then some ⟨0, m⟩ else none
  | _, _ => none

/-- `evm_byte` bound to a result of type `i256`: the result is below `2 ^ 8` whatever the operands are, which H gives as an
    integer (`binVal` never keeps a pointer's origin for it: `ptrBin` is `none`), so of 256 bits at that type. -/
def byteIv : BinOp → List (Nat × Ty) → Option Iv
  | .evmByte, [(_, .int 256)] => some ⟨0, 255⟩
  | _, _ => none

/-- A shift by an immediate amount `k` of any operand: `shlTop k`.  H gives an integer of 256 bits whatever the operand is (`ptrBin` keeps
    no pointer for `shl`, so a pointer is read as its word, and an operand of another width is stuck). -/
def shlImmIv : Operand → Option Iv
  | .imm 256 k => some (shlTop k)
  | _ => none

/-- The EVM operations whose result H gives as an integer of 256 bits: those that touch no memory and give one value (a word
    of the model library's `EvmOp.run`), and `keccak256`.  Not `mload`, which gives a stored pointer back, nor the calls and
    creations. -/
def evmWordOp (op : EvmOp) : Bool :=
  (op.memFree && op.arity.map (·.2) == some 1) || op matches .keccak256

/-- The interval of the value a statement defines. -/
def resultIv (F : Facts) (s : HStmt) : Option Iv :=
  match s.inst with
  | .base (.bin op a b) =>
    match F.opIv a, F.opIv b with
    | some ia, some ib =>
      match binIv op ia ib with
      | some i => some i
      | none => if op.generic then none else some Iv.word
    | _, _ => if op = .and then maskIv a b else if op = .shl then shlImmIv a else byteIv op s.dsts
  | .base (.evm .calldataSize []) => some ⟨0, 2 ^ 64 - 1⟩
  | .base (.evm op _) => if evmWordOp op then some Iv.word else none
  | .base (.symSize _) => some Iv.word
  | .mloadBytes _ (.imm 256 len) => if len ≤ 32 then some ⟨0, 2 ^ (8 * len) - 1⟩ else none
  | _ => none

/-- The instructions other than a binary operation that `resultIv` may give an interval. -/
inductive IvSource : HInst → Prop
  | evm (op : EvmOp) (args : List Operand) : IvSource (.base (.evm op args))
  | symSize (sym : String) : IvSource (.base (.symSize sym))
  | mloadBytes (a l : Operand) : IvSource (.mloadBytes a l)

/-- The comparison a statement makes, on operands that have intervals, to a value it does not use. -/
def resultCond (F : Facts) (s : HStmt) : Option Cond :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) =>
    if (op = .lt || op = .gt || op = .le || op = .ge || op = .eq || op = .ne) && (F.opIv a).isSome && (F.opIv b).isSome &&
        !([a, b].any fun | .var u => u == v | _ => false) then some (.cmp v op a b) else none
  | [(v, _)], .base (.isZero a) =>
    if (F.opIv a).isSome && !([a].any fun | .var u => u == v | _ => false) then some (.isZero v a) else none
  | _, _ => none

/-- The claim after the statement `s` from the claim `F` before it. -/
def stepFacts (F : Facts) (s : HStmt) : Facts :=
  let F' := F.erase (s.dsts.map (·.1))
  match s.dsts with
  | [(v, _)] =>
    let F₁ : Facts := match resultIv F s with
      | some i => ⟨(v, i) :: F'.iv, F'.cond⟩
      | none => F'
    match resultCond F s with
    | some k => ⟨F₁.iv, k :: F₁.cond⟩
    | none => F₁
  | _ => F'

/-! ## Auxiliary facts about the statement forms -/

theorem bindVals_single_env {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · cases h

theorem Facts.holds_cons_cond {F : Facts} {e : HEnv} {k : Cond} (hF : F.Holds e) (hk : k.Holds e) :
    Facts.Holds e ⟨F.iv, k :: F.cond⟩ := by
  obtain ⟨hiv, hc⟩ := hF
  refine And.intro hiv (fun k' hk' => ?_)
  rcases List.mem_cons.mp hk' with rfl | hm
  · exact hk
  · exact hc k' hm

/-- The facts without the one value `v` hold in the environment that binds `v` (to anything). -/
theorem Facts.holds_erase_insert {F : Facts} {e e' : HEnv} {v : Nat} {val : H.Val} (hF : F.Holds e)
    (he : e' = e.insert v val) : (F.erase [v]).Holds e' := by
  refine Facts.holds_erase hF fun u hu => ?_
  have hne : ¬ v = u := fun h => hu (List.mem_singleton.mpr h.symm)
  rw [he, insert_get, ite_eq_right hne]

theorem stepFacts_eq_erase {F : Facts} {s : HStmt} (hr : resultIv F s = none) (hk : resultCond F s = none) :
    stepFacts F s = F.erase (s.dsts.map (·.1)) := by
  unfold stepFacts
  rcases hd : s.dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩ <;> simp [hr, hk]

theorem stepFacts_not_single {F : Facts} {s : HStmt} (h : ∀ v ty, s.dsts ≠ [(v, ty)]) :
    stepFacts F s = F.erase (s.dsts.map (·.1)) := by
  unfold stepFacts
  rcases hd : s.dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp
  · exact absurd hd (h v ty)
  · simp

theorem stepFacts_single_iv {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {i : Iv} (hsd : s.dsts = [(v, ty)])
    (hr : resultIv F s = some i) (hk : resultCond F s = none) :
    stepFacts F s = (F.erase [v]).setIv (.var v) i := by
  unfold stepFacts
  simp only [hsd, hr, hk, List.map_cons, List.map_nil, Facts.setIv]

theorem stepFacts_single_cond {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond}
    (hsd : s.dsts = [(v, ty)]) (hr : resultIv F s = none) (hk : resultCond F s = some k) :
    stepFacts F s = ⟨(F.erase [v]).iv, k :: (F.erase [v]).cond⟩ := by
  unfold stepFacts
  simp only [hsd, hr, hk, List.map_cons, List.map_nil]

theorem resultIv_none {F : Facts} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : ¬ IvSource s.inst) : resultIv F s = none := by
  unfold resultIv
  split
  · exfalso; exact h1 _ _ _ ‹_›
  · exfalso; exact h2 (by rw [‹s.inst = _›]; exact .evm _ _)
  · exfalso; exact h2 (by rw [‹s.inst = _›]; exact .evm _ _)
  · exfalso; exact h2 (by rw [‹s.inst = _›]; exact .symSize _)
  · exfalso; exact h2 (by rw [‹s.inst = _›]; exact .mloadBytes _ _)
  · rfl

theorem resultCond_none {F : Facts} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.cmp op a b))
    (h2 : ∀ a, s.inst ≠ .base (.isZero a)) : resultCond F s = none := by
  unfold resultCond
  split
  · exfalso; exact h1 _ _ _ ‹_›
  · exfalso; exact h2 _ ‹_›
  · rfl

theorem maskIv_eq {a b : Operand} {i : Iv} (h : maskIv a b = some i) :
    ∃ m, m < 2 ^ 256 - 1 ∧ i = ⟨0, m⟩ ∧ (b = .imm 256 m ∨ a = .imm 256 m) := by
  unfold maskIv at h
  split at h
  · split at h
    · cases h
      exact ⟨_, ‹_›, rfl, Or.inl (by first | rfl | assumption)⟩
    · cases h
  · split at h
    · cases h
      exact ⟨_, ‹_›, rfl, Or.inr (by first | rfl | assumption)⟩
    · cases h
  · cases h

theorem byteIv_eq {op : BinOp} {dsts : List (Nat × Ty)} {i : Iv} (h : byteIv op dsts = some i) :
    op = .evmByte ∧ ∃ w, dsts = [(w, .int 256)] ∧ i = ⟨0, 255⟩ := by
  unfold byteIv at h
  split at h
  · cases h
    exact ⟨by first | rfl | assumption, _, by first | rfl | assumption, rfl⟩
  · cases h

theorem resultIv_some {F : Facts} {s : HStmt} {i : Iv} (h : resultIv F s = some i) :
    (∃ op a b, s.inst = .base (.bin op a b) ∧
      ((∃ ia ib, F.opIv a = some ia ∧ F.opIv b = some ib ∧
          (binIv op ia ib = some i ∨ (op.generic = false ∧ i = Iv.word))) ∨
        (op = .and ∧ maskIv a b = some i) ∨ (op = .shl ∧ shlImmIv a = some i))) ∨
    (∃ a b w, s.inst = .base (.bin .evmByte a b) ∧ s.dsts = [(w, .int 256)] ∧ i = ⟨0, 255⟩) ∨
    (s.inst = .base (.evm .calldataSize []) ∧ i = ⟨0, 2 ^ 64 - 1⟩) ∨
    (∃ op args, s.inst = .base (.evm op args) ∧ evmWordOp op = true ∧ i = Iv.word) ∨
    (∃ sym, s.inst = .base (.symSize sym) ∧ i = Iv.word) ∨
    (∃ a len, s.inst = .mloadBytes a (.imm 256 len) ∧ len ≤ 32 ∧ i = ⟨0, 2 ^ (8 * len) - 1⟩) := by
  unfold resultIv at h
  split at h
  · rename_i op a b hsi
    split at h
    · rename_i ia ib hia hib
      refine Or.inl ⟨op, a, b, hsi, Or.inl ⟨ia, ib, hia, hib, ?_⟩⟩
      split at h
      · rename_i j hj
        cases h
        exact Or.inl hj
      · split at h
        · cases h
        · cases h
          exact Or.inr ⟨Bool.eq_false_iff.mpr ‹_›, rfl⟩
    · split at h
      · exact Or.inl ⟨op, a, b, hsi, Or.inr (Or.inl ⟨‹_›, h⟩)⟩
      · split at h
        · exact Or.inl ⟨op, a, b, hsi, Or.inr (Or.inr ⟨‹_›, h⟩)⟩
        · obtain ⟨rfl, w, hd, rfl⟩ := byteIv_eq h
          exact Or.inr (Or.inl ⟨a, b, w, hsi, hd, rfl⟩)
  · cases h
    exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
  · split at h
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, ‹_›, ‹_›, rfl⟩)))
    · cases h
  · cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ‹_›, rfl⟩))))
  · split at h
    · cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, ‹_›, ‹_›, rfl⟩))))
    · cases h
  · cases h

theorem resultCond_some {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond} (hsd : s.dsts = [(v, ty)])
    (h : resultCond F s = some k) :
    (∃ op a b, s.inst = .base (.cmp op a b) ∧ k = .cmp v op a b ∧ (F.opIv a).isSome = true ∧
      (F.opIv b).isSome = true ∧ (∀ u, a = .var u → u ≠ v) ∧ (∀ u, b = .var u → u ≠ v)) ∨
    (∃ a, s.inst = .base (.isZero a) ∧ k = .isZero v a ∧ (F.opIv a).isSome = true ∧
      (∀ u, a = .var u → u ≠ v)) := by
  unfold resultCond at h
  rw [hsd] at h
  revert h
  generalize hsi : s.inst = ins
  intro h
  cases ins <;> try (simp at h; done)
  next i =>
    cases i <;> try (simp at h; done)
    · next op a b =>
      try dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨-, hsa⟩, hsb⟩, hnot⟩ := hc
        refine Or.inl ⟨op, a, b, rfl, rfl, hsa, hsb, ?_, ?_⟩
        · intro u hu huv
          subst hu huv
          simp at hnot
        · intro u hu huv
          subst hu huv
          simp at hnot
      · cases h
    · next a =>
      try dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hsa, hnot⟩ := hc
        refine Or.inr ⟨a, rfl, rfl, hsa, ?_⟩
        intro u hu huv
        subst hu huv
        simp at hnot
      · cases h

/-- A binary operation on integers: the result of `binVal` at the masks of `maskIv`. -/
theorem binVal_and_mask {st : H.State} {x y r : H.Val} {m : Nat} (hm : m < 2 ^ 256 - 1)
    (h : H.binVal st .and x y = some r) (hxy : y = .int 256 m ∨ x = .int 256 m) :
    ∃ n, r = .int 256 n ∧ n ≤ m := by
  have hmk : m ≠ 2 ^ 256 - 1 := by omega
  have hp : ∀ bl o pf, H.ptrBin .and bl o m pf = none := fun bl o pf => ite_eq_right hmk
  rcases hxy with rfl | rfl
  · cases x with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        subst h
        exact ⟨_, rfl, Nat.and_le_right⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      subst h
      exact ⟨_, rfl, Nat.and_le_right⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  · cases y with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        subst h
        exact ⟨_, rfl, Nat.and_le_left⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb, Ne.symm hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      subst h
      exact ⟨_, rfl, Nat.and_le_left⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h

/-- `evm_byte` on any scalar operands gives an integer, below `2 ^ 8`: `ptrBin` is `none` for it, so a pointer operand is read
    as its word. -/
theorem binVal_evmByte {st : H.State} {x y r : H.Val} (h : H.binVal st .evmByte x y = some r) :
    ∃ bits n, r = .int bits n ∧ n ≤ 255 := by
  have hp : ∀ bl o k pf, H.ptrBin .evmByte bl o k pf = none := fun _ _ _ _ => rfl
  cases x with
  | int bx k =>
    cases y with
    | int bz m =>
      by_cases hb : bx = bz
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits] at h
        subst h
        exact ⟨_, _, rfl, eval_evmByte_le _ _ _⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | ptr bl o =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, hp] at h
        subst h
        exact ⟨_, _, rfl, eval_evmByte_le _ _ _⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  | ptr bl o =>
    cases y with
    | int bz m =>
      by_cases hb : bz = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, hp] at h
        subst h
        exact ⟨_, _, rfl, eval_evmByte_le _ _ _⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb, Ne.symm hb] at h
    | ptr bl' o' =>
      simp [H.binVal, BinOp.generic, H.Val.bits] at h
      subst h
      exact ⟨_, _, rfl, eval_evmByte_le _ _ _⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  | agg fs => cases y <;> simp [H.binVal, BinOp.generic, H.Val.bits] at h
  | cref ty g p => cases y <;> simp [H.binVal, BinOp.generic, H.Val.bits] at h

theorem shlImmIv_eq {a : Operand} {i : Iv} (h : shlImmIv a = some i) : ∃ k, a = .imm 256 k ∧ i = shlTop k := by
  unfold shlImmIv at h
  split at h
  · cases h
    exact ⟨_, rfl, rfl⟩
  · cases h

theorem shlTop_hi_lt (k : Nat) : (shlTop k).hi < 2 ^ 256 := by
  unfold shlTop
  split
  · have : 0 < 2 ^ k := Nat.two_pow_pos k
    show 2 ^ 256 - 2 ^ k < 2 ^ 256
    omega
  · show 0 < 2 ^ 256
    exact Nat.two_pow_pos 256

/-- `shl k y` with an immediate amount gives an integer of 256 bits in `shlTop k`, whatever scalar `y` is: `ptrBin` keeps no pointer for
    `shl`, so a pointer operand is read as its word. -/
theorem binVal_shl_imm {st : H.State} {k : Nat} {y r : H.Val} (h : H.binVal st .shl (.int 256 k) y = some r) :
    ∃ n, r = .int 256 n ∧ n < 2 ^ 256 ∧ (shlTop k).Sat n := by
  have hp : ∀ bl o pf, H.ptrBin .shl bl o k pf = none := fun _ _ _ => rfl
  have hfin : ∀ n, (shlTop k).Sat n → n < 2 ^ 256 := fun n hn => lt_of_le_of_lt hn.2 (shlTop_hi_lt k)
  cases y with
  | int bz m =>
    by_cases hb : bz = 256
    · subst hb
      simp [H.binVal, BinOp.generic, H.Val.bits] at h
      subst h
      exact ⟨_, rfl, hfin _ (eval_shl_shlTop _ _), eval_shl_shlTop _ _⟩
    · simp [H.binVal, BinOp.generic, H.Val.bits, hb, Ne.symm hb] at h
  | ptr bl o =>
    simp [H.binVal, BinOp.generic, H.Val.bits, hp] at h
    subst h
    exact ⟨_, rfl, hfin _ (eval_shl_shlTop _ _), eval_shl_shlTop _ _⟩
  | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h

/-- The value of a binary statement is an integer of 256 bits in the interval its rule gives. -/
theorem bin_result {F : Facts} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {i : Iv} {x y r : H.Val}
    (hF : F.Holds e) (hxa : evalOp e a = some x) (hyb : evalOp e b = some y)
    (hbin : H.binVal st op x y = some r)
    (hcase : (∃ ia ib, F.opIv a = some ia ∧ F.opIv b = some ib ∧
        (binIv op ia ib = some i ∨ (op.generic = false ∧ i = Iv.word))) ∨
      (op = .and ∧ maskIv a b = some i) ∨ (op = .shl ∧ shlImmIv a = some i)) :
    ∃ n, r = .int 256 n ∧ n < 2 ^ 256 ∧ i.Sat n := by
  rcases hcase with ⟨ia, ib, hia, hib, hcl⟩ | ⟨hop, hmi⟩ | ⟨hop, hsh⟩
  · obtain ⟨n, hn, hn1, hn2⟩ := Facts.holds_opIv hF hia
    obtain ⟨m, hm, hm1, hm2⟩ := Facts.holds_opIv hF hib
    rw [hn] at hxa
    rw [hm] at hyb
    obtain rfl := Option.some.inj hxa
    obtain rfl := Option.some.inj hyb
    have hg : op.generic = false := by
      rcases hcl with hbi | ⟨hg, -⟩
      · cases op <;> first | rfl | (exfalso; simp [binIv] at hbi)
      · exact hg
    have h' : H.binVal st op (.int 256 n) (.int 256 m) = some (.int 256 (op.eval 256 n m)) := by
      simp [H.binVal, hg, H.Val.bits]
    rw [h'] at hbin
    obtain rfl := Option.some.inj hbin
    have hlt : op.eval 256 n m < 2 ^ 256 := eval_lt_two_pow256 hn1 hm1
    refine ⟨_, rfl, hlt, ?_⟩
    rcases hcl with hbi | ⟨-, rfl⟩
    · exact binIv_sound hbi hn2 hm2 hn1 hm1
    · exact Iv.sat_word hlt
  · subst hop
    obtain ⟨m, hm', rfl, hab⟩ := maskIv_eq hmi
    have hxy : y = .int 256 m ∨ x = .int 256 m := by
      rcases hab with rfl | rfl
      · left; simpa [evalOp] using hyb.symm
      · right; simpa [evalOp] using hxa.symm
    obtain ⟨n, hrn, hnm⟩ := binVal_and_mask hm' hbin hxy
    subst hrn
    refine ⟨n, rfl, by omega, ?_⟩
    simp only [Iv.Sat]
    omega
  · subst hop
    obtain ⟨k, rfl, rfl⟩ := shlImmIv_eq hsh
    obtain rfl : x = .int 256 k := by simpa [evalOp] using hxa.symm
    exact binVal_shl_imm hbin

theorem stepInst_bin {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : BinOp} {a b : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.bin op a b)) = .ok vals st') :
    ∃ x y r, evalOp e a = some x ∧ evalOp e b = some y ∧ H.binVal st op x y = some r ∧ vals = [r] ∧ st' = st := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  rcases hyb : evalOp e b with _ | y
  · simp [H.stepInst, hxa, hxs, hyb] at h
  rcases hys : y.isScalar
  · simp [H.stepInst, hxa, hxs, hyb, hys] at h
  rcases hbv : H.binVal st op x y with _ | r
  · simp [H.stepInst, hxa, hxs, hyb, hys, hbv] at h
  simp [H.stepInst, hxa, hxs, hyb, hys, hbv] at h
  exact ⟨x, y, r, rfl, rfl, hbv, h.1.symm, h.2.symm⟩

theorem stepInst_cmp {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : CmpOp} {a b : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.cmp op a b)) = .ok vals st') :
    ∃ x y, evalOp e a = some x ∧ evalOp e b = some y ∧
      vals = [.int 1 (if op.eval x.bits (st.word x) (st.word y) then 1 else 0)] := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  rcases hyb : evalOp e b with _ | y
  · simp [H.stepInst, hxa, hxs, hyb] at h
  rcases hys : y.isScalar
  · simp [H.stepInst, hxa, hxs, hyb, hys] at h
  simp [H.stepInst, hxa, hxs, hyb, hys] at h
  split at h
  · exact ⟨x, y, rfl, rfl, (IRes.ok.inj h).1.symm⟩
  · simp at h

theorem stepInst_isZero {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.isZero a)) = .ok vals st') :
    ∃ x, evalOp e a = some x ∧ vals = [.int 1 (if st.word x == 0 then 1 else 0)] := by
  rcases hxa : evalOp e a with _ | x
  · simp [H.stepInst, hxa] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs] at h
  simp [H.stepInst, hxa, hxs] at h
  exact ⟨x, rfl, by simpa using h.1.symm⟩

theorem evmH_calldataSize (I : ExecutionEnv) (st : H.State) :
    H.evmH I st .calldataSize [] = .ok [.int 256 (UInt256.ofNat I.calldata.size).toNat] st := by
  unfold H.evmH
  simp [EvmOp.arity, EvmOp.memFree, H.liftFe, EvmOp.run, Fe.EVM.calldatasize, Fe.Sonatina.word,
    H.ofSonatina]

theorem stepInst_calldataSize {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.evm .calldataSize [])) = .ok vals st') :
    vals = [.int 256 (UInt256.ofNat I.calldata.size).toNat] := by
  simp [H.stepInst, evmH_calldataSize] at h
  exact h.1.symm

theorem stepInst_evm {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : EvmOp} {args : List Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.evm op args)) = .ok vals st') :
    ∃ vs, H.evmH I st op vs = .ok vals st' := by
  rcases hvs : args.mapM (H.evalOp e) with _ | vs
  · simp [H.stepInst, hvs] at h
  rcases hsc : vs.all H.Val.isScalar
  · simp [H.stepInst, hvs, hsc] at h
  simp [H.stepInst, hvs, hsc] at h
  exact ⟨vs, h⟩

/-- An EVM operation that gives values was given as many operands as it takes. -/
theorem evmH_arity {I : ExecutionEnv} {st st' : H.State} {op : EvmOp} {vs vals : List H.Val}
    (h : H.evmH I st op vs = .ok vals st') : op.arity.map (·.1) = some vs.length := by
  by_contra hne
  have hb : (op.arity.map (·.1) != some vs.length) = true := bne_iff_ne.mpr hne
  unfold H.evmH at h
  simp only [hb, ↓reduceIte, reduceCtorEq] at h

/-- An EVM operation that touches no memory gives the values of the model library's run of it. -/
theorem evmH_memFree_ok {I : ExecutionEnv} {st st' : H.State} {op : EvmOp} {vs vals : List H.Val}
    (hm : op.memFree = true) (h : H.evmH I st op vs = .ok vals st') :
    ∃ rs w, (op.run (vs.map st.uword)).exec I st.world = some (.ok (rs, w)) ∧ rs.mapM H.ofSonatina = some vals := by
  have har := evmH_arity h
  unfold H.evmH at h
  rcases hx : (op.run (vs.map st.uword)).exec I st.world with _ | (e | ⟨rs, w⟩)
  · simp [har, hm, H.liftFe, hx] at h
  · simp [har, hm, H.liftFe, hx] at h
  · rcases hrs : rs.mapM H.ofSonatina with _ | vs'
    · simp [har, hm, H.liftFe, hx, hrs] at h
    · simp [har, hm, H.liftFe, hx, hrs] at h
      exact ⟨rs, w, rfl, by rw [hrs, h.1]⟩

/-- The operations of `evmWordOp`: the reads of the context and the world (`AdceH.evmReadOp`), `gas` and `keccak256`. -/
theorem evmWordOp_cases {op : EvmOp} (h : evmWordOp op = true) :
    AdceH.evmReadOp op = true ∨ op = .gas ∨ op = .keccak256 := by
  cases op <;> first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr rfl)
    | simp [evmWordOp, EvmOp.memFree, EvmOp.arity] at h

/-- An EVM operation of `evmWordOp` that gives values gives one integer of 256 bits. -/
theorem evmH_word {I : ExecutionEnv} {st st' : H.State} {op : EvmOp} {vs vals : List H.Val}
    (hw : evmWordOp op = true) (h : H.evmH I st op vs = .ok vals st') :
    ∃ n, vals = [.int 256 n] ∧ n < 2 ^ 256 := by
  have har := evmH_arity h
  rcases evmWordOp_cases hw with hr | rfl | rfl
  · obtain ⟨v, hv⟩ := AdceH.evmH_read hr har
    rw [hv] at h
    obtain ⟨rfl, -⟩ := IRes.ok.inj h
    exact ⟨_, rfl, AdceH.uint256_toNat_lt v⟩
  · have hl : vs.length = 0 := by
      simp only [EvmOp.arity, Option.map_some, Option.some.injEq] at har
      omega
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    obtain ⟨rs, w, hx, hrs⟩ := evmH_memFree_ok rfl h
    have hx' : (do return [Fe.Sonatina.word (← Fe.EVM.gas)] : FeM (List Fe.Sonatina.Val)).exec I st.world =
        some (.ok (rs, w)) := hx
    rw [Fe.M.exec_bind] at hx'
    rcases hg : Fe.EVM.gas.exec I st.world with _ | (e | ⟨u, w'⟩) <;> simp [hg] at hx'
    obtain ⟨rfl, -⟩ := hx'
    simp [Fe.Sonatina.word, H.ofSonatina] at hrs
    exact ⟨_, hrs.symm, AdceH.uint256_toNat_lt u⟩
  · have hl : vs.length = 2 := by
      simp only [EvmOp.arity, Option.map_some, Option.some.injEq] at har
      omega
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
    rcases AdceH.evmH_keccak I st x y with hu | ⟨r, hr, hv⟩
    · rw [hu] at h
      cases h
    · rw [hv] at h
      obtain ⟨rfl, -⟩ := IRes.ok.inj h
      exact ⟨r, rfl, hr⟩

theorem stepInst_symSize {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {sym : String}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.symSize sym)) = .ok vals st') :
    ∃ n, vals = [.int 256 n] := by
  rcases hs : c.symbol sym with _ | ⟨off, size⟩
  · simp [H.stepInst, hs] at h
  · simp [H.stepInst, hs] at h
    exact ⟨size, h.1.symm⟩

/-- An integer of 256 bits bound to a result fits its declared type: it is a word (the semantics bounds nothing else, the
    size of a symbol for one). -/
theorem bindVals_int_lt {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {n : Nat}
    (h : H.bindVals structs e [d] [.int 256 n] = some e₁) : n < 2 ^ 256 := by
  unfold H.bindVals at h
  split at h
  · rename_i hc
    simp at hc
    rcases d with ⟨v, ty⟩
    cases ty <;> simp [H.Val.fitsIn] at hc
    all_goals first
      | exact hc
      | (obtain ⟨rfl, hc⟩ := hc; exact hc)
  · cases h

/-- An integer bound to a result of type `i256` is of 256 bits, and fits. -/
theorem bindVals_i256 {structs : List (String × List Ty)} {e e₁ : HEnv} {w bits n : Nat}
    (h : H.bindVals structs e [(w, .int 256)] [.int bits n] = some e₁) : bits = 256 ∧ n < 2 ^ 256 := by
  unfold H.bindVals at h
  split at h
  · rename_i hc
    simp [H.Val.fitsIn] at hc
    exact ⟨by omega, by omega⟩
  · cases h

theorem mapM_length_of_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {l : List β}, xs.mapM f = some l → l.length = xs.length
  | [], l, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: xs, l, h => by
    rcases hfx : f x with _ | y
    · simp [List.mapM_cons, hfx] at h
    rcases hxs : xs.mapM f with _ | ys
    · simp [List.mapM_cons, hfx, hxs] at h
    simp [List.mapM_cons, hfx, hxs] at h
    subst h
    simp [mapM_length_of_some hxs]

theorem cells_length_le (st : H.State) (r : H.Range) (len : Nat) : (st.cells r len).length ≤ len := by
  cases r with
  | empty => exact Nat.zero_le _
  | «at» b o =>
    show (st.cellsAt b o len).length ≤ len
    unfold H.State.cellsAt
    cases st.blocks[b]? with
    | none => exact Nat.zero_le _
    | some blk => simp

/-- A read of `len` bytes gives at most `len`. -/
theorem readBytes_size_le {st : H.State} {r : H.Range} {len : Nat} {bs : ByteArray}
    (h : st.readBytes r len = some bs) : bs.size ≤ len := by
  simp only [H.State.readBytes, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  have h1 := mapM_length_of_some hl
  have h2 := cells_length_le st r len
  show l.toArray.size ≤ len
  simp only [List.size_toArray]
  omega

/-- `evm_mload_bytes a len` gives an integer of `len` bytes. -/
theorem stepInst_mloadBytes {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a : Operand} {len : Nat}
    {vals : List H.Val} (h : H.stepInst c I e st (.mloadBytes a (.imm 256 len)) = .ok vals st') :
    ∃ n, vals = [.int 256 n] ∧ n < 2 ^ (8 * len) := by
  have hl : H.evalOp e (.imm 256 len) = some (.int 256 len) := rfl
  have hw : st.word (.int 256 len) = len := rfl
  have hns : (H.Val.int 256 len).isScalar = true := rfl
  rcases hxa : H.evalOp e a with _ | x
  · simp [H.stepInst, hxa, hl] at h
  rcases hxs : x.isScalar
  · simp [H.stepInst, hxa, hxs, hl] at h
  by_cases h32 : 32 < len
  · simp [H.stepInst, hxa, hxs, hl, hw, h32, hns] at h
  by_cases h0 : len = 0
  · subst h0
    simp [H.stepInst, hxa, hxs, hl, hw, hns] at h
    exact ⟨0, h.1.symm, by norm_num⟩
  rcases hr : st.range x len with _ | r
  · simp [H.stepInst, hxa, hxs, hl, hw, h32, h0, hr, hns] at h
  rcases hb : st.readBytes r len with _ | bs
  · simp [H.stepInst, hxa, hxs, hl, hw, h32, h0, hr, hb, hns] at h
  simp [H.stepInst, hxa, hxs, hl, hw, h32, h0, hr, hb, hns] at h
  refine ⟨_, h.1.symm, lt_of_lt_of_le (Ethereum.EVM.fromByteArrayBigEndian_lt bs) ?_⟩
  exact Nat.pow_le_pow_right (by norm_num) (by have := readBytes_size_le hb; omega)

/-! ## The soundness of a step -/

/-- A call, or any statement whose results no rule bounds, only defines its results. -/
theorem stepFacts_erase {F : Facts} {e e' : HEnv} {s : HStmt} {vals : List H.Val} {structs : List (String × List Ty)}
    (hF : F.Holds e) (hbv : H.bindVals structs e s.dsts vals = some e') (hr : resultIv F s = none)
    (hk : resultCond F s = none) : (stepFacts F s).Holds e' := by
  rw [stepFacts_eq_erase hr hk]
  exact Facts.holds_erase hF (DefinedH.bindVals_get hbv).1

/-- A statement of one result that a rule gives an interval: the result is an integer in it. -/
theorem stepFacts_iv {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {i : Iv} (hcf : CalldataFits I) (hF : F.Holds e)
    (hsd : s.dsts = [(v, ty)]) (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = some i) :
    (stepFacts F s).Holds e' := by
  have hnat : ∃ n, vals = [.int 256 n] ∧ (n < 2 ^ 256 → i.Sat n) ∧ resultCond F s = none := by
    rcases resultIv_some hr with ⟨op, a, b, hsi, hcase⟩ | ⟨a, b, w, hsi, hdst, rfl⟩ | ⟨hsi, rfl⟩ |
        ⟨op, args, hsi, hw, rfl⟩ | ⟨sym, hsi, rfl⟩ | ⟨a, len, hsi, hlen, rfl⟩ <;>
      have hk : resultCond F s = none := resultCond_none (fun _ _ _ h => by rw [hsi] at h; cases h)
        (fun _ h => by rw [hsi] at h; cases h) <;>
      rw [hsi] at hi
    · obtain ⟨x, y, r, hxa, hyb, hbin, hvals, -⟩ := stepInst_bin hi
      obtain ⟨n, hrn, -, hs⟩ := bin_result hF hxa hyb hbin hcase
      exact ⟨n, by rw [hvals, hrn], fun _ => hs, hk⟩
    · obtain ⟨x, y, r, hxa, hyb, hbin, hvals, -⟩ := stepInst_bin hi
      obtain ⟨bits, m, rfl, hm⟩ := binVal_evmByte hbin
      rw [hdst, hvals] at hbv
      obtain ⟨rfl, -⟩ := bindVals_i256 hbv
      exact ⟨m, hvals, fun _ => by simp only [Iv.Sat]; omega, hk⟩
    · have hv := stepInst_calldataSize hi
      have hcf' : I.calldata.size < 2 ^ 64 := hcf
      have hu : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size := by
        have h1 : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size % 2 ^ 256 := rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨I.calldata.size, by rw [hv, hu], fun _ => ?_, hk⟩
      simp only [Iv.Sat]
      omega
    · obtain ⟨vs, hvs⟩ := stepInst_evm hi
      obtain ⟨n, rfl, -⟩ := evmH_word hw hvs
      exact ⟨n, rfl, Iv.sat_word, hk⟩
    · obtain ⟨n, rfl⟩ := stepInst_symSize hi
      exact ⟨n, rfl, Iv.sat_word, hk⟩
    · obtain ⟨n, rfl, hn⟩ := stepInst_mloadBytes hi
      refine ⟨n, rfl, fun _ => ?_, hk⟩
      simp only [Iv.Sat]
      omega
  obtain ⟨n, rfl, hs, hk⟩ := hnat
  rw [hsd] at hbv
  have hn := bindVals_int_lt hbv
  have he' : e' = e.insert v (.int 256 n) := bindVals_single_env hbv
  rw [stepFacts_single_iv hsd hr hk]
  refine Facts.holds_setIv (o := .var v) (Facts.holds_erase_insert hF he') fun w hw => ?_
  obtain rfl := Operand.var.inj hw
  exact ⟨n, by rw [he', insert_get, ite_eq_left rfl], hn, hs hn⟩

/-- A comparison a statement makes that has operands with intervals: it holds of the values it binds. -/
theorem stepFacts_cond {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {k : Cond} (hF : F.Holds e) (hsd : s.dsts = [(v, ty)])
    (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = none)
    (hk : resultCond F s = some k) : (stepFacts F s).Holds e' := by
  rw [stepFacts_single_cond hsd hr hk]
  rcases resultCond_some hsd hk with ⟨op, a, b, hsi, rfl, hsa, hsb, hna, hnb⟩ | ⟨a, hsi, rfl, hsa, hna⟩
  · rw [hsi] at hi
    obtain ⟨x, y, hxa, hyb, hvals⟩ := stepInst_cmp hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    rcases hib : F.opIv b with _ | ib
    · simp [hib] at hsb
    obtain ⟨n, hn, -, -⟩ := Facts.holds_opIv hF hia
    obtain ⟨m, hm, -, -⟩ := Facts.holds_opIv hF hib
    rw [hn] at hxa
    rw [hm] at hyb
    obtain rfl := Option.some.inj hxa
    obtain rfl := Option.some.inj hyb
    subst hvals
    have he' : e' = e.insert v (.int 1 (if op.eval 256 n m then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.holds_cons_cond (Facts.holds_erase_insert hF he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    have hB : evalOp e' b = evalOp e b := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hnb u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    unfold Cond.Holds
    exact ⟨n, m, hA.trans hn, hB.trans hm, by rw [he', insert_get, ite_eq_left rfl]⟩
  · rw [hsi] at hi
    obtain ⟨x, hxa, hvals⟩ := stepInst_isZero hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    obtain ⟨n, hn, -, -⟩ := Facts.holds_opIv hF hia
    rw [hn] at hxa
    obtain rfl := Option.some.inj hxa
    subst hvals
    have he' : e' = e.insert v (.int 1 (if n == 0 then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.holds_cons_cond (Facts.holds_erase_insert hF he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    unfold Cond.Holds
    exact ⟨n, hA.trans hn, by rw [he', insert_get, ite_eq_left rfl]⟩

/-- A statement that gives values and binds them: the claim after it holds, under the bound on the calldata. -/
theorem stepFacts_holds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hcf : CalldataFits I) (hF : F.Holds e) (hs : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (stepFacts F s).Holds e' := by
  cases hs with
  | alloca hsi _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | objAlloc hsi _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | malloc hsi _ _ _ _ _ =>
    exact stepFacts_erase hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | ok hi =>
    by_cases hsd : ∃ v ty, s.dsts = [(v, ty)]
    · obtain ⟨v, ty, hsd⟩ := hsd
      rcases hr : resultIv F s with _ | i
      · rcases hk : resultCond F s with _ | k
        · exact stepFacts_erase hF hbv hr hk
        · exact stepFacts_cond hF hsd hi hbv hr hk
      · exact stepFacts_iv hcf hF hsd hi hbv hr
    · rw [stepFacts_not_single fun v ty h => hsd ⟨v, ty, h⟩]
      exact Facts.holds_erase hF (DefinedH.bindVals_get hbv).1

/-! ## The size of the code in a constructor

The code of a constructor is its creation bytes followed by the arguments, which nothing bounds; where the code is shorter than
`2 ^ 64` bytes (`CodeFits`), its size is below `2 ^ 64`.  `codeStep` is `stepFacts` with that claim for `evm_code_size`, which
`stepFacts` claims every word. -/

/-- The claim after the statement `s` from the claim `F` before it, where the code is shorter than `2 ^ 64` bytes: as `stepFacts`,
    but the result of `evm_code_size` is below `2 ^ 64`. -/
def codeStep (F : Facts) (s : HStmt) : Facts :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.evm .codeSize []) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ 64 - 1⟩
  | _, _ => stepFacts F s

theorem codeStep_eq {F : Facts} {s : HStmt} (h : s.inst ≠ .base (.evm .codeSize [])) : codeStep F s = stepFacts F s := by
  unfold codeStep
  split
  · exact absurd ‹s.inst = _› h
  · rfl

theorem evmH_codeSize (I : ExecutionEnv) (st : H.State) :
    H.evmH I st .codeSize [] = .ok [.int 256 (UInt256.ofNat I.code.size).toNat] st := by
  unfold H.evmH
  simp [EvmOp.arity, EvmOp.memFree, H.liftFe, EvmOp.run, Fe.EVM.codesize, Fe.Sonatina.word, H.ofSonatina]

theorem stepInst_codeSize {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.evm .codeSize [])) = .ok vals st') :
    vals = [.int 256 (UInt256.ofNat I.code.size).toNat] := by
  simp [H.stepInst, evmH_codeSize] at h
  exact h.1.symm

/-- A statement that gives values and binds them: the claim after it by `codeStep` holds, where the calldata and the code fit. -/
theorem codeStep_holds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hcf : CalldataFits I) (hcs : CodeFits I) (hF : F.Holds e) (hs : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (codeStep F s).Holds e' := by
  unfold codeStep
  split
  · rename_i v _ hsd hsi
    cases hs with
    | ok hi =>
      rw [hsi] at hi
      have hcs' : I.code.size < 2 ^ 64 := hcs
      have hu : (UInt256.ofNat I.code.size).toNat = I.code.size := by
        have h1 : (UInt256.ofNat I.code.size).toNat = I.code.size % 2 ^ 256 := rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsd, stepInst_codeSize hi, hu] at hbv
      have he' : e' = e.insert v (.int 256 I.code.size) := bindVals_single_env hbv
      refine Facts.holds_setIv (o := .var v) (Facts.holds_erase_insert hF he') fun w hw => ?_
      obtain rfl := Operand.var.inj hw
      exact ⟨I.code.size, by rw [he', insert_get, ite_eq_left rfl], by omega, by simp only [Iv.Sat]; omega⟩
    | alloca hsi' _ _ _ => rw [hsi] at hsi'; cases hsi'
    | objAlloc hsi' _ _ _ => rw [hsi] at hsi'; cases hsi'
    | malloc hsi' _ _ _ _ _ => rw [hsi] at hsi'; cases hsi'
  · exact stepFacts_holds hcf hF hs hbv

/-! ## Map-backed statement transfers (`stepFactsM`, `codeStepM`) -/

/-- `resultIv` reading operand intervals from `FactsM` (`resultIvM_eq`). -/
def resultIvM (M : FactsM) (s : HStmt) : Option Iv :=
  match s.inst with
  | .base (.bin op a b) =>
    match M.opIv a, M.opIv b with
    | some ia, some ib =>
      match binIv op ia ib with
      | some i => some i
      | none => if op.generic then none else some Iv.word
    | _, _ => if op = .and then maskIv a b else if op = .shl then shlImmIv a else byteIv op s.dsts
  | .base (.evm .calldataSize []) => some ⟨0, 2 ^ 64 - 1⟩
  | .base (.evm op _) => if evmWordOp op then some Iv.word else none
  | .base (.symSize _) => some Iv.word
  | .mloadBytes _ (.imm 256 len) => if len ≤ 32 then some ⟨0, 2 ^ (8 * len) - 1⟩ else none
  | _ => none

theorem resultIvM_eq {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (s : HStmt) :
    resultIvM M s = resultIv F s := by
  unfold resultIvM resultIv
  split <;> first | rfl | (simp only [h.opIv_eq])

/-- `resultCond` reading operand intervals from `FactsM` (`resultCondM_eq`). -/
def resultCondM (M : FactsM) (s : HStmt) : Option Cond :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp op a b) =>
    if (op = .lt || op = .gt || op = .le || op = .ge || op = .eq || op = .ne) && (M.opIv a).isSome && (M.opIv b).isSome &&
        !([a, b].any fun | .var u => u == v | _ => false) then some (.cmp v op a b) else none
  | [(v, _)], .base (.isZero a) =>
    if (M.opIv a).isSome && !([a].any fun | .var u => u == v | _ => false) then some (.isZero v a) else none
  | _, _ => none

theorem resultCondM_eq {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (s : HStmt) :
    resultCondM M s = resultCond F s := by
  unfold resultCondM resultCond
  split <;> first | rfl | (simp only [h.opIv_eq])

theorem resultCond_dst {F : Facts} {s : HStmt} {v : Nat} {ty : Ty} {k : Cond}
    (hsd : s.dsts = [(v, ty)]) (hk : resultCond F s = some k) : k.dst = v := by
  unfold resultCond at hk
  rw [hsd] at hk
  cases hsi : s.inst with
  | base bi =>
    rw [hsi] at hk
    cases bi <;> simp only at hk
    all_goals try cases hk
    · split at hk <;> cases hk; rfl
    · split at hk <;> cases hk; rfl
  | _ => rw [hsi] at hk; cases hk

/-- Map-backed `stepFacts` (`stepFactsM_equiv`), tracking only conditions targeting `target`. -/
def stepFactsM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  let M' := M.erase (s.dsts.map (·.1))
  match s.dsts with
  | [(v, _)] =>
    let M₁ : FactsM := match resultIvM M s with
      | some i => ⟨M'.iv.insert v (some i), M'.cond⟩
      | none => M'
    if target == some v then
      match resultCondM M s with
      | some k => ⟨M₁.iv, k :: M₁.cond⟩
      | none => M₁
    else M₁
  | _ => M'

theorem stepFactsM_equiv {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (s : HStmt) :
    (stepFactsM target M s).Equiv target (stepFacts F s) := by
  have he := h.erase_equiv (s.dsts.map Prod.fst)
  unfold stepFactsM stepFacts
  cases hsd : s.dsts with
  | nil => rw [hsd] at he; exact he
  | cons d ds =>
    cases ds with
    | cons d2 ds2 => rw [hsd] at he; exact he
    | nil =>
      rcases d with ⟨v, ty⟩
      rw [hsd] at he
      simp only [resultIvM_eq h, resultCondM_eq h]
      let M' := M.erase ([(v, ty)].map Prod.fst)
      let F' := F.erase ([(v, ty)].map Prod.fst)
      have h1 : (match resultIv F s with
          | some i => FactsM.mk (M'.iv.insert v (some i)) M'.cond
          | none => M').Equiv target
          (match resultIv F s with
          | some i => ⟨(v, i) :: F'.iv, F'.cond⟩
          | none => F') := by
        cases resultIv F s with
        | none => exact he
        | some i => exact he.setIv_equiv (.var v) i
      by_cases ht : target = some v
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte]
        cases hk : resultCond F s with
        | none => exact h1
        | some k =>
          refine ⟨h1.1, fun c hc => ?_⟩
          cases hc
          have hdst : k.dst = v := resultCond_dst hsd hk
          simp only [List.filter_cons, hdst, beq_self_eq_true, ↓reduceIte]
          exact congrArg (k :: ·) (h1.2 v rfl)
      · have htf : (target == some v) = false := beq_false_of_ne ht
        simp only [htf, Bool.false_eq_true, ↓reduceIte]
        cases hk : resultCond F s with
        | none => exact h1
        | some k =>
          refine ⟨h1.1, fun c hc => ?_⟩
          have hcv : v ≠ c := fun hvc => ht (by rw [hc, hvc])
          have hdst : (k.dst == c) = false := beq_false_of_ne (by rw [resultCond_dst hsd hk]; exact hcv)
          simp only [List.filter_cons, hdst, Bool.false_eq_true, ↓reduceIte]
          exact h1.2 c hc

/-- Map-backed `codeStep` (`codeStepM_equiv`). -/
def codeStepM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.evm .codeSize []) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ 64 - 1⟩
  | _, _ => stepFactsM target M s

theorem codeStepM_equiv {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (s : HStmt) :
    (codeStepM target M s).Equiv target (codeStep F s) := by
  unfold codeStepM codeStep
  split
  · exact (h.erase_equiv _).setIv_equiv _ _
  · exact stepFactsM_equiv h s

end Fe.Sonatina.Cfg.RangeH
