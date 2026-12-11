import Fe.Sonatina.Cfg.RangeEdge

/-!
# The claims of a function (tier 3 of `known_bits_simplify`, `s3/kb3`)

A `Hint` gives, for each block of a function, the intervals claimed at its entry (after its phis).  `hintOk f R` checks that
the claims are inductive: the entry block claims nothing, and the claims at the entry of each block follow from the claims
at the end of each reachable predecessor, along the edge (`edgeFacts`) and through the phis (`enterFacts`).  The claim before a
statement is the fold of `stepFacts` over the statements before it (`factsTake`).

`deriveHint f record` is how the checker finds `R`: it is not trusted, only its result is checked by `hintOk`.  It takes the
facts of each block, in reverse postorder, from its predecessors that come before it in the order; for a block `record` has a
claim for it takes the record's; then it deletes the claims that are not inductive until none is left to delete (`recordHintT`).
Around loops (`loopHintT`) it also joins each block's claims with what every predecessor gives, back edges included, to a fixpoint,
widening a loop header's claim that still grows, then narrows with the edges (a loop's exit test gives the bound back); the two are
met, and the meet is kept only if it claims at least what `recordHintT` does.  The derivations of a check share what they read of the
function, computed once (`hintPre`: the reverse postorder and each block's position in it, the live values, the reachable blocks, the
blocks and their predecessors by id), keep the claims they work on in a map by block (`HintM`), and each computes the facts at the end
of a block again only when the block's claims change (`ExitCache`), so that no step of a round walks the list of blocks.  `hintOkT`
looks the claims and the predecessors up in maps as well (`predMap`).

Each of these is stated for a `Transfer` (`factsTakeT`, `exitFactsT`, `hintOkT`, `candidateT`, `pruneT`, `deriveHintT`): the transfer
of the claims over a statement and the claims the entry block may make.  The integer claims are `Transfer.int` (`stepFacts`, none),
and `factsTake`, `exitFacts`, `hintOk`, `candidate`, `prune`, `deriveHint` are its instances; `Transfer.code` (`codeStep`) is the
integer claims where the code is shorter than `2 ^ 64` bytes (a constructor's, `CodeFits`); the claims about the words
(`Cfg/RangeWord.lean`) are another.  `Transfer.IntSound T I` is what a client of the integer claims needs of `T` along a run in `I`.

A statement needs no claim when it is the identity on a value that fits its kind (`Val.Fits`), and every value bound in an
environment does (`BoundFit`: `H.bindVals` checks the declared types): a mask that is the full mask `2 ^ w - 1` of its width
`w`, `add x 0`, `add 0 x` and `sub x 0` (`fitIdOf`).
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The intervals claimed at the entry of each block, after its phis. -/
abbrev Hint := List (Nat × List (Nat × Iv))

def Hint.get (R : Hint) (b : Nat) : List (Nat × Iv) := (R.lookup b).getD []

/-- A transfer of the claims: the claim after a statement from the claim before it, and the claims the entry block of a function
    may make. -/
structure Transfer where
  step : Facts → HStmt → Facts
  entry : HFunc → List (Nat × Iv)

/-- The integer claims: `stepFacts`, and the entry block claims nothing. -/
def Transfer.int : Transfer := ⟨stepFacts, fun _ => []⟩

/-- The integer claims where the code is shorter than `2 ^ 64` bytes (`CodeFits`, a constructor): `codeStep`, and the entry block
    claims nothing. -/
def Transfer.code : Transfer := ⟨codeStep, fun _ => []⟩

/-- The transfer `T` keeps the integer claims along a run in the environment `I`: after a statement that gives values and after a
    call they hold of the environment that binds the results, and the entry block claims nothing. -/
structure Transfer.IntSound (T : Transfer) (I : ExecutionEnv) : Prop where
  step : ∀ {c : H.Ctx} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val},
    F.Holds e → Cfg.HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e' → (T.step F s).Holds e'
  call : ∀ {F : Facts} {e e' : HEnv} {s : HStmt} {g : String} {as : List Operand} {vals : List H.Val}
      {structs : List (String × List Ty)},
    F.Holds e → s.inst = .base (.call g as) → H.bindVals structs e s.dsts vals = some e' → (T.step F s).Holds e'
  entry : ∀ f, T.entry f = []

/-- The integer claims hold along a run where the calldata fits. -/
theorem Transfer.int_sound {I : ExecutionEnv} (hcf : CalldataFits I) : Transfer.int.IntSound I where
  step hF hs hbv := stepFacts_holds hcf hF hs hbv
  call hF hsi hbv := stepFacts_erase hF hbv
    (resultIv_none (fun _ _ _ h => by rw [hsi] at h; cases h) fun h => by rw [hsi] at h; cases h)
    (resultCond_none (fun _ _ _ h => by rw [hsi] at h; cases h) fun _ h => by rw [hsi] at h; cases h)
  entry _ := rfl

/-- The integer claims with the size of the code below `2 ^ 64` hold along a run where the calldata and the code fit. -/
theorem Transfer.code_sound {I : ExecutionEnv} (hcf : CalldataFits I) (hcs : CodeFits I) : Transfer.code.IntSound I where
  step hF hs hbv := codeStep_holds hcf hcs hF hs hbv
  call hF hsi hbv := by
    show (codeStep _ _).Holds _
    rw [codeStep_eq fun h => by rw [hsi] at h; cases h]
    exact (Transfer.int_sound hcf).call hF hsi hbv
  entry _ := rfl

/-- The claim before statement `k` of a block, by the transfer `T`. -/
def factsTakeT (T : Transfer) (R : Hint) (blk : HBlock) (k : Nat) : Facts :=
  (blk.body.take k).foldl T.step ⟨R.get blk.id, []⟩

/-- The claim at the end of a block, by the transfer `T`. -/
def exitFactsT (T : Transfer) (R : Hint) (blk : HBlock) : Facts := factsTakeT T R blk blk.body.length

theorem factsTakeT_succ {T : Transfer} {R : Hint} {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsTakeT T R blk (k + 1) = T.step (factsTakeT T R blk k) s := by
  unfold factsTakeT
  rw [List.take_add_one, hs]
  simp [List.foldl_append]

/-- The claim before statement `k` of a block. -/
def factsTake (R : Hint) (blk : HBlock) (k : Nat) : Facts := factsTakeT .int R blk k

/-- The claim at the end of a block. -/
def exitFacts (R : Hint) (blk : HBlock) : Facts := exitFactsT .int R blk

theorem factsTake_succ {R : Hint} {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsTake R blk (k + 1) = stepFacts (factsTake R blk k) s :=
  factsTakeT_succ hs

/-! ## Masks -/

/-- `v = and x m` or `v = and m x` with `m` a low mask (an immediate of 256 bits): `(v, x, m)`. -/
def maskOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm 256 m)) => if isLowMask m then some (v, x, m) else none
  | [(v, _)], .base (.bin .and (.imm 256 m) (.var x)) => if isLowMask m then some (v, x, m) else none
  | _, _ => none

/-- The facts say `x` is below the mask: `and x m` is `x`. -/
def maskRedundant (F : Facts) (x : Nat) (m : Nat) : Bool := (F.opIv (.var x)).any (·.hi ≤ m)

theorem maskOf_dsts {s : HStmt} {v x m : Nat} (h : maskOf s = some (v, x, m)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold maskOf at h
  simp only at h
  split at h
  · rename_i v' ty
    split at h <;> simp_all
  · rename_i v' ty
    split at h <;> simp_all
  · cases h

/-- Only a binary operation is a mask (stated here so that no other module unfolds `maskOf`). -/
theorem maskOf_eq_none {s : HStmt} (h : ∀ op a b, s.inst ≠ .base (.bin op a b)) : maskOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold maskOf
  simp only at h ⊢
  split
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · rfl

/-- A mask that the facts say is redundant gives its operand's value. -/
theorem stepInst_mask {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e : HEnv} {st : H.State} {s : HStmt} {v x m : Nat}
    (hm : maskOf s = some (v, x, m)) (hr : maskRedundant F x m = true) (hF : F.Holds e) {vals : List H.Val}
    {st' : H.State} (h : H.stepInst c I e st s.inst = .ok vals st') :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] := by
  obtain ⟨iv, hiv, hhi⟩ : ∃ iv, F.opIv (.var x) = some iv ∧ iv.hi ≤ m := by
    cases h : F.opIv (.var x) with
    | none => simp [maskRedundant, h] at hr
    | some iv =>
      simp only [maskRedundant, h, Option.any_some, decide_eq_true_eq] at hr
      exact ⟨iv, rfl, hr⟩
  obtain ⟨n, hn, hn2, hsat⟩ := Facts.holds_opIv hF hiv
  have hxe : e[x]? = some (.int 256 n) := by simpa [evalOp] using hn
  refine ⟨.int 256 n, hxe, ?_⟩
  rcases s with ⟨ds, i⟩
  unfold maskOf at hm
  simp only at hm h
  split at hm
  · split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hlm := ‹isLowMask _ = true›
      simp [H.stepInst, H.evalOp, hxe, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits] at h
      rw [eval_and_mask_right hlm hhi hsat] at h
      simp_all
    · cases hm
  · split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hlm := ‹isLowMask _ = true›
      simp [H.stepInst, H.evalOp, hxe, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits] at h
      rw [eval_and_mask_left hlm hhi hsat] at h
      simp_all
    · cases hm
  · cases hm

/-! ## The values fit -/

/-- The value is in the range of its kind: an integer of `bits` bits is below `2 ^ bits`, a pointer's offset below `2 ^ 256`. -/
def _root_.Fe.Sonatina.H.Val.Fits : H.Val → Prop
  | .int bits n => n < 2 ^ bits
  | .ptr _ o => o < 2 ^ 256
  | _ => True

/-- A value that fits a type is in the range of its kind. -/
theorem _root_.Fe.Sonatina.H.Val.fitsIn_fits {structs : List (String × List Ty)} {val : H.Val} {ty : Ty}
    (h : val.fitsIn structs ty = true) : val.Fits := by
  cases val with
  | int bits n => cases ty <;> simp_all [H.Val.fitsIn, H.Val.Fits]
  | ptr b o => cases ty <;> simp_all [H.Val.fitsIn, H.Val.Fits]
  | agg _ => trivial
  | cref _ _ _ => trivial

/-- Every value of the environment is in the range of its kind: `H.bindVals` binds only values that fit their types. -/
def BoundFit (e : HEnv) : Prop := ∀ (v : Nat) (val : H.Val), e[v]? = some val → val.Fits

theorem BoundFit.empty : BoundFit ({} : HEnv) := fun _ _ h => by simp at h

theorem BoundFit.bindVals {structs : List (String × List Ty)} {e e' : HEnv} {ds : List (Nat × Ty)}
    {vals : List H.Val} (hE : BoundFit e) (h : H.bindVals structs e ds vals = some e') : BoundFit e' := by
  obtain ⟨hframe, hnew⟩ := DefinedH.bindVals_get h
  intro k val hk
  by_cases hm : k ∈ ds.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨val', d', -, -, hv', hfit⟩ := hnew d hd
    rw [hv'] at hk
    cases hk
    exact H.Val.fitsIn_fits hfit
  · rw [hframe k hm] at hk
    exact hE k val hk

/-- Entering a block binds its phis by `H.bindVals`. -/
theorem BoundFit.enter {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} {blk : HBlock}
    (hE : BoundFit e) (h : H.enter structs e prev blk = some e₁) : BoundFit e₁ := by
  unfold H.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, -, hbind⟩ := h
  exact hE.bindVals hbind

/-! ## Identities on a value that fits -/

/-- `v = and x m` or `v = and m x` with `m` the full mask `2 ^ w - 1` of its width `w`, or `v = add x 0`, `v = add 0 x` or
    `v = sub x 0` with an immediate zero of any width: `(v, x)`.  It is `x` where `x` fits its kind (`stepInst_fitId`); for any
    other operand the widths differ, and the statement is stuck.  `sub 0 x` is no identity (`H.ptrBin` has no pointer for it). -/
def fitIdOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm w m)) => if 0 < w ∧ m + 1 = 2 ^ w then some (v, x) else none
  | [(v, _)], .base (.bin .and (.imm w m) (.var x)) => if 0 < w ∧ m + 1 = 2 ^ w then some (v, x) else none
  | [(v, _)], .base (.bin .add (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .add (.imm _ 0) (.var x)) => some (v, x)
  | [(v, _)], .base (.bin .sub (.var x) (.imm _ 0)) => some (v, x)
  | _, _ => none

theorem fitIdOf_dsts {s : HStmt} {v x : Nat} (h : fitIdOf s = some (v, x)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold fitIdOf at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, rfl⟩
    · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, rfl⟩
    · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- Only a binary operation is a fit identity (stated here so that no other module unfolds `fitIdOf`). -/
theorem fitIdOf_eq_none {s : HStmt} (h : ∀ op a b, s.inst ≠ .base (.bin op a b)) : fitIdOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold fitIdOf
  simp only at h ⊢
  split
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · rfl

/-- A fit identity is an `and` of `x` and the full mask of the immediate's width, or an `add` of `x` and an immediate zero, or
    a `sub` of an immediate zero from `x`. -/
theorem fitIdOf_inst {s : HStmt} {v x : Nat} (h : fitIdOf s = some (v, x)) :
    (∃ w m, m + 1 = 2 ^ w ∧
      (s.inst = .base (.bin .and (.var x) (.imm w m)) ∨ s.inst = .base (.bin .and (.imm w m) (.var x)))) ∨
    ∃ w, s.inst = .base (.bin .add (.var x) (.imm w 0)) ∨ s.inst = .base (.bin .add (.imm w 0) (.var x)) ∨
      s.inst = .base (.bin .sub (.var x) (.imm w 0)) := by
  rcases s with ⟨ds, i⟩
  unfold fitIdOf at h
  simp only at h ⊢
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inl ⟨_, _, hc.2, .inl rfl⟩
    · cases h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inl ⟨_, _, hc.2, .inr rfl⟩
    · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr ⟨_, .inl rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr ⟨_, .inr (.inl rfl)⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr ⟨_, .inr (.inr rfl)⟩
  · cases h

/-- The full mask of the width `w` is the identity on a value that fits, an integer of `w` bits or a pointer (`H.ptrBin` keeps
    the origin of `and p (2 ^ 256 - 1)`); on any other value `binVal` is `none`.  By the definitions only (`rfl`): no equation
    lemma of `H.binVal` or `H.ptrBin` is realized here. -/
theorem binVal_fitId {st : H.State} {x r : H.Val} {w m : Nat} (hm : m + 1 = 2 ^ w) (hfit : x.Fits)
    (h : H.binVal st .and x (.int w m) = some r ∨ H.binVal st .and (.int w m) x = some r) : r = x := by
  have hm' : m = 2 ^ w - 1 := by omega
  cases x with
  | int bits n =>
    have hn : n < 2 ^ bits := hfit
    have hl : H.binVal st .and (.int bits n) (.int w m) =
        if bits != w then none else some (.int bits (n &&& m)) := rfl
    have hr : H.binVal st .and (.int w m) (.int bits n) =
        if w != bits then none else some (.int w (m &&& n)) := rfl
    by_cases hb : bits = w
    · subst hb
      rw [hl, hr] at h
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rcases h with rfl | rfl
      · rw [hm', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
      · rw [hm', Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
    · rw [hl, hr] at h
      simp [hb, Ne.symm hb] at h
  | ptr b o =>
    have hl : H.binVal st .and (.ptr b o) (.int w m) =
        if 256 != w then none else some ((H.ptrBin .and b o m true).getD
          (.int 256 (BinOp.eval .and 256 (st.word (.ptr b o)) m))) := rfl
    have hr : H.binVal st .and (.int w m) (.ptr b o) =
        if w != 256 then none else some ((H.ptrBin .and b o m false).getD
          (.int 256 (BinOp.eval .and 256 m (st.word (.ptr b o))))) := rfl
    by_cases hw : w = 256
    · subst hw
      have hp : ∀ pf, H.ptrBin .and b o m pf = some (.ptr b o) := fun pf => ite_eq_left hm'
      rw [hl, hr, hp, hp] at h
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_some, Option.some.injEq,
        or_self] at h
      exact h.symm
    · rw [hl, hr] at h
      simp [hw, Ne.symm hw] at h
  | agg fs =>
    have hl : H.binVal st .and (.agg fs) (.int w m) = if 0 != w then none else none := rfl
    have hr : H.binVal st .and (.int w m) (.agg fs) = if w != 0 then none else none := rfl
    rw [hl, hr, ite_self, ite_self] at h
    simp at h
  | cref ty g p =>
    have hl : H.binVal st .and (.cref ty g p) (.int w m) = if 0 != w then none else none := rfl
    have hr : H.binVal st .and (.int w m) (.cref ty g p) = if w != 0 then none else none := rfl
    rw [hl, hr, ite_self, ite_self] at h
    simp at h

/-- `n` wraps to itself at a width it fits. -/
theorem wrap_natCast_of_lt {bits n : Nat} (h : n < 2 ^ bits) : wrap bits (n : Int) = n := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  simp

/-- `n + 0`, `0 + n` and `n - 0` at the width `bits` that `n` fits. -/
theorem eval_add_zero {bits n : Nat} (h : n < 2 ^ bits) : BinOp.eval .add bits n 0 = n := by
  simp [BinOp.eval, wrap_natCast_of_lt h]

theorem eval_zero_add {bits n : Nat} (h : n < 2 ^ bits) : BinOp.eval .add bits 0 n = n := by
  simp [BinOp.eval, wrap_natCast_of_lt h]

theorem eval_sub_zero {bits n : Nat} (h : n < 2 ^ bits) : BinOp.eval .sub bits n 0 = n := by
  simp [BinOp.eval, wrap_natCast_of_lt h]

/-- `add p 0` and `sub p 0` keep a pointer whose offset fits (`H.ptrBin`, the pointer first). -/
theorem ptrBin_zero_r {op : BinOp} (hop : op = .add ∨ op = .sub) {b o : Nat} (ho : o < 2 ^ 256) :
    H.ptrBin op b o 0 true = some (.ptr b o) := by
  rcases hop with rfl | rfl
  · have : H.ptrBin .add b o 0 true = some (.ptr b ((o + 0) % 2 ^ 256)) := rfl
    rw [this, Nat.add_zero, Nat.mod_eq_of_lt ho]
  · have : H.ptrBin .sub b o 0 true = some (.ptr b ((o + (2 ^ 256 - 0 % 2 ^ 256)) % 2 ^ 256)) := rfl
    have ho' : (o + (2 ^ 256 - 0 % 2 ^ 256)) % 2 ^ 256 = o := by omega
    rw [this, ho']

/-- `x + 0` and `x - 0` are the identity on a value that fits, an integer of the immediate's width or a pointer; on any other
    value `binVal` is `none`.  By the definitions only (`rfl`), as `binVal_fitId`. -/
theorem binVal_fitZero_r {st : H.State} {op : BinOp} (hop : op = .add ∨ op = .sub) {x r : H.Val} {w : Nat}
    (hfit : x.Fits) (h : H.binVal st op x (.int w 0) = some r) : r = x := by
  have hg : op.generic = false := by rcases hop with rfl | rfl <;> rfl
  cases x with
  | int bits n =>
    have hn : n < 2 ^ bits := hfit
    have hl : H.binVal st op (.int bits n) (.int w 0) =
        if (op.generic || bits != w) = true then none else some (.int bits (BinOp.eval op bits n 0)) := rfl
    rw [hl, hg] at h
    by_cases hb : bits = w
    · subst hb
      simp only [Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      rcases hop with rfl | rfl
      · exact congrArg (H.Val.int _) (eval_add_zero hn)
      · exact congrArg (H.Val.int _) (eval_sub_zero hn)
    · simp [hb] at h
  | ptr b o =>
    have ho : o < 2 ^ 256 := hfit
    have hl : H.binVal st op (.ptr b o) (.int w 0) =
        if (op.generic || 256 != w) = true then none else some ((H.ptrBin op b o 0 true).getD
          (.int 256 (BinOp.eval op 256 (st.word (.ptr b o)) 0))) := rfl
    rw [hl, hg] at h
    by_cases hw : w = 256
    · subst hw
      rw [ptrBin_zero_r hop ho] at h
      simp only [Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        Option.some.injEq] at h
      exact h.symm
    · simp [hw, Ne.symm hw] at h
  | agg fs =>
    have hl : H.binVal st op (.agg fs) (.int w 0) = if (op.generic || 0 != w) = true then none else none := rfl
    rw [hl, ite_self] at h
    simp at h
  | cref ty g p =>
    have hl : H.binVal st op (.cref ty g p) (.int w 0) = if (op.generic || 0 != w) = true then none else none := rfl
    rw [hl, ite_self] at h
    simp at h

/-- `0 + x` is the identity on a value that fits (`H.ptrBin` with the integer first keeps the pointer of an `add`). -/
theorem binVal_fitZero_l {st : H.State} {x r : H.Val} {w : Nat} (hfit : x.Fits)
    (h : H.binVal st .add (.int w 0) x = some r) : r = x := by
  cases x with
  | int bits n =>
    have hn : n < 2 ^ bits := hfit
    have hl : H.binVal st .add (.int w 0) (.int bits n) =
        if w != bits then none else some (.int w (BinOp.eval .add w 0 n)) := rfl
    rw [hl] at h
    by_cases hb : w = bits
    · subst hb
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact congrArg (H.Val.int _) (eval_zero_add hn)
    · simp [hb] at h
  | ptr b o =>
    have ho : o < 2 ^ 256 := hfit
    have hl : H.binVal st .add (.int w 0) (.ptr b o) =
        if w != 256 then none else some ((H.ptrBin .add b o 0 false).getD
          (.int 256 (BinOp.eval .add 256 0 (st.word (.ptr b o))))) := rfl
    have hp : H.ptrBin .add b o 0 false = some (.ptr b ((o + 0) % 2 ^ 256)) := rfl
    rw [hl] at h
    by_cases hw : w = 256
    · subst hw
      rw [hp, Nat.add_zero, Nat.mod_eq_of_lt ho] at h
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_some, Option.some.injEq] at h
      exact h.symm
    · simp [hw] at h
  | agg fs =>
    have hl : H.binVal st .add (.int w 0) (.agg fs) = if w != 0 then none else none := rfl
    rw [hl, ite_self] at h
    simp at h
  | cref ty g p =>
    have hl : H.binVal st .add (.int w 0) (.cref ty g p) = if w != 0 then none else none := rfl
    rw [hl, ite_self] at h
    simp at h

/-- A fit identity that runs on a value `xv` of `x` that fits gives it, and keeps the state. -/
theorem stepInst_fitId {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {v x : Nat}
    {xv : H.Val} (hm : fitIdOf s = some (v, x)) (hx : e[x]? = some xv) (hfit : xv.Fits) {vals : List H.Val}
    {st' : H.State} (h : H.stepInst c I e st s.inst = .ok vals st') : vals = [xv] ∧ st' = st := by
  rcases fitIdOf_inst hm with ⟨w, m, hwm, hi | hi⟩ | ⟨w, hi | hi | hi⟩ <;> rw [hi] at h <;>
    obtain ⟨y, z, r, hy, hz, hb, rfl, rfl⟩ := stepInst_bin h
  · have hy' : e[x]? = some y := hy
    obtain rfl : y = xv := Option.some.inj (hy'.symm.trans hx)
    obtain rfl : z = .int w m := (Option.some.inj hz).symm
    exact ⟨by rw [binVal_fitId hwm hfit (.inl hb)], rfl⟩
  · have hz' : e[x]? = some z := hz
    obtain rfl : z = xv := Option.some.inj (hz'.symm.trans hx)
    obtain rfl : y = .int w m := (Option.some.inj hy).symm
    exact ⟨by rw [binVal_fitId hwm hfit (.inr hb)], rfl⟩
  · have hy' : e[x]? = some y := hy
    obtain rfl : y = xv := Option.some.inj (hy'.symm.trans hx)
    obtain rfl : z = .int w 0 := (Option.some.inj hz).symm
    exact ⟨by rw [binVal_fitZero_r (.inl rfl) hfit hb], rfl⟩
  · have hz' : e[x]? = some z := hz
    obtain rfl : z = xv := Option.some.inj (hz'.symm.trans hx)
    obtain rfl : y = .int w 0 := (Option.some.inj hy).symm
    exact ⟨by rw [binVal_fitZero_l hfit hb], rfl⟩
  · have hy' : e[x]? = some y := hy
    obtain rfl : y = xv := Option.some.inj (hy'.symm.trans hx)
    obtain rfl : z = .int w 0 := (Option.some.inj hz).symm
    exact ⟨by rw [binVal_fitZero_r (.inr rfl) hfit hb], rfl⟩

/-- A fit identity that runs where the environment fits reads a value of `x`, and gives it. -/
theorem stepInst_fitId_env {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {v x : Nat}
    (hm : fitIdOf s = some (v, x)) (hE : BoundFit e) {vals : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st s.inst = .ok vals st') : ∃ xv, e[x]? = some xv ∧ vals = [xv] ∧ st' = st := by
  obtain ⟨xv, hx⟩ : ∃ xv, e[x]? = some xv := by
    rcases fitIdOf_inst hm with ⟨w, m, -, hi | hi⟩ | ⟨w, hi | hi | hi⟩ <;> rw [hi] at h <;>
      obtain ⟨y, z, _, hy, hz, -⟩ := stepInst_bin h
    · exact ⟨y, hy⟩
    · exact ⟨z, hz⟩
    · exact ⟨y, hy⟩
    · exact ⟨z, hz⟩
    · exact ⟨y, hy⟩
  exact ⟨xv, hx, stepInst_fitId hm hx (hE x xv hx) h⟩

/-! ## The check -/

/-- `eraseDups` leaves each element once. -/
theorem eraseDups_nodup : ∀ (l : List Nat), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    exact List.nodup_cons.mpr ⟨fun hm => by simp at hm, eraseDups_nodup _⟩
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_add_one_of_le (List.length_filter_le _ _)

/-- The blocks that end in an edge to each block, in one pass over the blocks: `predsOf` of each (`predMap_find`). -/
def predMap (f : HFunc) : Steps.NatMap (List HBlock) :=
  f.blocks.foldr (fun p m => p.term.succs.eraseDups.foldl (fun m s => m.insert s (p :: (m.find? s).getD [])) m) .empty

/-- Adding `p` before the blocks of each target of `ss` (each once). -/
theorem predMap_step (p : HBlock) (b : Nat) : ∀ (ss : List Nat) (m : Steps.NatMap (List HBlock)), ss.Nodup →
    ((ss.foldl (fun m s => m.insert s (p :: (m.find? s).getD [])) m).find? b).getD [] =
      if b ∈ ss then p :: (m.find? b).getD [] else (m.find? b).getD []
  | [], _, _ => by simp
  | s :: ss, m, hnd => by
    obtain ⟨hs, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, predMap_step p b ss _ hnd]
    by_cases hb : b = s
    · subst hb
      simp [hs]
    · simp [hb]

theorem predMap_find (f : HFunc) (b : Nat) : ((predMap f).find? b).getD [] = predsOf f b := by
  unfold predMap predsOf
  generalize f.blocks = bs
  induction bs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons]
    rw [predMap_step p b _ _ (eraseDups_nodup _), ih, List.filter_cons]
    simp [List.mem_eraseDups]

/-- The facts at the end of `blk` from the claims `claims` at its entry. -/
def exitFrom (T : Transfer) (claims : List (Nat × Iv)) (blk : HBlock) : Facts := blk.body.foldl T.step ⟨claims, []⟩

theorem exitFrom_get (T : Transfer) (R : Hint) (blk : HBlock) : exitFrom T (R.get blk.id) blk = exitFactsT T R blk := by
  simp [exitFrom, exitFactsT, factsTakeT]

theorem Hint.get_ofList (R : Hint) (b : Nat) : ((Steps.NatMap.ofList R).find? b).getD [] = R.get b := by
  rw [Steps.NatMap.find?_ofList]
  rfl

/-- The claims are inductive by the transfer `T`: the entry block claims what `T.entry` implies, and each reachable predecessor's
    claim, along its edge and through the phis, gives the claim of the block.  The predecessors and the claims are looked up in maps
    (`predMap`, `NatMap.ofList`), each built once; `hintOkT_blk` is the check of a block in the terms of `predsOf` and `Hint.get`. -/
def hintOkT (T : Transfer) (f : HFunc) (R : Hint) : Bool :=
  let reach := f.dom.reach
  let P := predMap f
  let M := Steps.NatMap.ofList R
  f.blocks.all fun blk =>
    let c := (M.find? blk.id).getD []
    ((f.blocks.head?.map (·.id)) != some blk.id || Facts.impliesIv (T.entry f) c) &&
    decide ((blk.phis.map (·.dst)).Nodup) &&
    ((P.find? blk.id).getD []).all fun p =>
      (reach.find? p.id).isNone ||
        Facts.impliesIv (enterFacts (edgeFacts (exitFrom T ((M.find? p.id).getD []) p) p.term blk.id) blk p.id) c

/-- Lookup in a `NatMap` built from blocks with distinct ids by `foldr` under a predicate. -/
theorem exits_find? {α : Type} (cond : HBlock → Bool) (val : HBlock → α) :
    ∀ (bs : List HBlock), (bs.map (·.id)).Nodup → ∀ p ∈ bs, cond p = true →
      (bs.foldr (fun q (acc : Steps.NatMap α) => if cond q then acc.insert q.id (val q) else acc) .empty).find? p.id =
        some (val p)
  | [], _, _, hm, _ => by cases hm
  | q :: qs, hnd, p, hm, hc => by
    obtain ⟨hq, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hmq
    · simp [hc]
    · have hne : p.id ≠ q.id := fun heq => hq (List.mem_map.mpr ⟨p, hmq, heq⟩)
      split
      · simp only [Steps.NatMap.find?_insert, hne, ↓reduceIte]
        exact exits_find? cond val qs hnd p hmq hc
      · exact exits_find? cond val qs hnd p hmq hc

/-- Fast `hintOkT` using precomputed `reach` and `P`, caching `exitFrom` once per reachable predecessor that feeds a non-empty claim,
    skipping blocks with no claims, and checking implication with `Facts.impliesIvM` (`hintOkT_of_hintOkWith`). -/
def hintOkWith (T : Transfer) (f : HFunc) (reach : Steps.NatMap Unit) (P : Steps.NatMap (List HBlock)) (R : Hint) : Bool :=
  match R with
  | [] => f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  | _ =>
    let M := Steps.NatMap.ofList R
    let headId := f.blocks.head?.map (·.id)
    let entry := T.entry f
    let exits : Steps.NatMap Facts :=
      f.blocks.foldr (fun p acc =>
        if (reach.find? p.id).isSome && p.term.succs.any (fun s => !((M.find? s).getD []).isEmpty) then
          acc.insert p.id (exitFrom T ((M.find? p.id).getD []) p)
        else acc) .empty
    f.blocks.all fun blk =>
      let c := (M.find? blk.id).getD []
      decide ((blk.phis.map (·.dst)).Nodup) &&
      (c.isEmpty ||
        ((headId != some blk.id || Facts.impliesIvM entry c) &&
        ((P.find? blk.id).getD []).all fun p =>
          (reach.find? p.id).isNone ||
            match exits.find? p.id with
            | some F => Facts.impliesIvM (enterFacts (edgeFacts F p.term blk.id) blk p.id) c
            | none => false))

/-- When block ids are distinct, `hintOkWith` implies `hintOkT`. -/
theorem hintOkT_of_hintOkWith {T : Transfer} {f : HFunc} {R : Hint} (hnd : (f.blocks.map (·.id)).Nodup)
    (h : hintOkWith T f f.dom.reach (predMap f) R = true) : hintOkT T f R = true := by
  cases R with
  | nil =>
    refine List.all_eq_true.mpr fun blk hb => ?_
    have hphi := List.all_eq_true.mp h blk hb
    simp [Steps.NatMap.find?_ofList, Facts.impliesIv, hphi]
  | cons r rs =>
    unfold hintOkWith at h
    unfold hintOkT
    refine List.all_eq_true.mpr fun blk hb => ?_
    have hblk := List.all_eq_true.mp h blk hb
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hblk ⊢
    obtain ⟨hphi, hc⟩ := hblk
    cases hce : (((Steps.NatMap.ofList (r :: rs)).find? blk.id).getD []).isEmpty with
    | true =>
      have hcnil : ((Steps.NatMap.ofList (r :: rs)).find? blk.id).getD [] = [] := List.isEmpty_iff.mp hce
      refine ⟨⟨Or.inr (by simp [hcnil, Facts.impliesIv]), hphi⟩, List.all_eq_true.mpr fun p _ => ?_⟩
      simp [hcnil, Facts.impliesIv]
    | false =>
      rw [hce] at hc
      rcases hc with hc | ⟨hent, hps⟩
      · cases hc
      · refine ⟨⟨?_, hphi⟩, List.all_eq_true.mpr fun p hp => ?_⟩
        · rcases hent with hent | hent
          · exact Or.inl hent
          · exact Or.inr (by rw [← Facts.impliesIvM_eq]; exact hent)
        · have hp' := List.all_eq_true.mp hps p hp
          simp only [Bool.or_eq_true] at hp' ⊢
          rcases hp' with hr | hmatch
          · exact Or.inl hr
          · cases hrf : f.dom.reach.find? p.id with
            | none => exact Or.inl (by simp)
            | some u =>
              refine Or.inr ?_
              have hpm : p ∈ predsOf f blk.id := by rwa [← predMap_find f blk.id]
              simp only [predsOf, List.mem_filter, decide_eq_true_eq] at hpm
              let cond : HBlock → Bool := fun q =>
                (f.dom.reach.find? q.id).isSome &&
                  q.term.succs.any (fun s => !(((Steps.NatMap.ofList (r :: rs)).find? s).getD []).isEmpty)
              have hcond : cond p = true := by
                simp only [cond, hrf, Option.isSome_some, Bool.true_and, List.any_eq_true]
                exact ⟨blk.id, hpm.2, by simp [hce]⟩
              have hex := exits_find? cond
                (fun q => exitFrom T (((Steps.NatMap.ofList (r :: rs)).find? q.id).getD []) q)
                f.blocks hnd p hpm.1 hcond
              dsimp only [cond] at hex
              simp only [Bool.and_eq_true] at hex
              rw [hex] at hmatch
              dsimp only at hmatch
              rwa [Facts.impliesIvM_eq] at hmatch

/-- `hintOkWith` implies `hintOkT` under `hPre f = true`. -/
theorem hintOkT_of_hintOkWith_hPre {T : Transfer} {f : HFunc} {R : Hint} (hP : Cfg.hPre f = true)
    (h : hintOkWith T f f.dom.reach (predMap f) R = true) : hintOkT T f R = true :=
  hintOkT_of_hintOkWith (by
    have := Cfg.DefinedH.hPre_ids hP
    simpa [Cfg.DefinedH.skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this) h

/-- The empty hint is inductive whenever every block's phi destinations are distinct. -/
theorem hintOkT_of_phis_nodup {T : Transfer} {f : HFunc}
    (h : (f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true) : hintOkT T f [] = true := by
  refine List.all_eq_true.mpr fun blk hb => ?_
  have hphi := List.all_eq_true.mp h blk hb
  simp [Steps.NatMap.find?_ofList, Facts.impliesIv, hphi]

/-- What `hintOkT` checks of a block of the function. -/
theorem hintOkT_blk {T : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T f R = true) {blk : HBlock} (hb : blk ∈ f.blocks) :
    (((f.blocks.head?.map (·.id)) != some blk.id || Facts.impliesIv (T.entry f) (R.get blk.id)) &&
      decide ((blk.phis.map (·.dst)).Nodup) &&
      (predsOf f blk.id).all fun p =>
        (f.dom.reach.find? p.id).isNone ||
          Facts.impliesIv (enterFacts (edgeFacts (exitFactsT T R p) p.term blk.id) blk p.id) (R.get blk.id)) = true := by
  have := (List.all_eq_true.mp h) blk hb
  simpa only [Hint.get_ofList, predMap_find, exitFrom_get] using this

theorem hintOkT_nodup {T : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T f R = true) {blk : HBlock}
    (hb : blk ∈ f.blocks) : (blk.phis.map (·.dst)).Nodup := by
  have := hintOkT_blk h hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

theorem hintOkT_entry {T : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T f R = true) {e : HBlock}
    (he : f.blocks.head? = some e) : Facts.impliesIv (T.entry f) (R.get e.id) = true := by
  have hm : e ∈ f.blocks := List.mem_of_mem_head? he
  have := hintOkT_blk h hm
  simp only [Bool.and_eq_true, he, Option.map_some, bne_self_eq_false, Bool.false_or] at this
  exact this.1.1

theorem hintOkT_pred {T : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T f R = true) {blk p : HBlock}
    (hb : blk ∈ f.blocks) (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    Facts.impliesIv (enterFacts (edgeFacts (exitFactsT T R p) p.term blk.id) blk p.id) (R.get blk.id) = true := by
  have := hintOkT_blk h hb
  simp only [Bool.and_eq_true] at this
  have h2 := (List.all_eq_true.mp this.2) p hp
  simp only [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have hn : f.dom.reach.find? p.id = none := Option.isNone_iff_eq_none.mp h2
    rw [hn] at hr
    simp at hr
  · exact h2

/-- The claims are inductive: the entry block claims nothing, and each reachable predecessor's claim, along its edge and through
    the phis, gives the claim of the block. -/
def hintOk (f : HFunc) (R : Hint) : Bool := hintOkT .int f R

theorem hintOk_nodup {f : HFunc} {R : Hint} (h : hintOk f R = true) {blk : HBlock} (hb : blk ∈ f.blocks) :
    (blk.phis.map (·.dst)).Nodup :=
  hintOkT_nodup h hb

/-- The entry block claims nothing where the transfer's entry claims nothing. -/
theorem hintOkT_entry_nil {T : Transfer} {f : HFunc} {R : Hint} (hT : T.entry f = []) (h : hintOkT T f R = true) {e : HBlock}
    (he : f.blocks.head? = some e) : R.get e.id = [] := by
  have h1 := hintOkT_entry h he
  rw [hT] at h1
  cases hg : R.get e.id with
  | nil => rfl
  | cons p ps =>
    rw [hg] at h1
    simp [Facts.impliesIv] at h1

theorem hintOk_entry {f : HFunc} {R : Hint} (h : hintOk f R = true) {e : HBlock} (he : f.blocks.head? = some e) :
    R.get e.id = [] :=
  hintOkT_entry_nil rfl h he

theorem hintOk_pred {f : HFunc} {R : Hint} (h : hintOk f R = true) {blk p : HBlock} (hb : blk ∈ f.blocks)
    (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    Facts.impliesIv (enterFacts (edgeFacts (exitFacts R p) p.term blk.id) blk p.id) (R.get blk.id) = true :=
  hintOkT_pred h hb hp hr

/-! ## Finding the claims -/

/-- The intervals of two claims joined: a value both claim, with the join of the intervals. -/
def joinIv (a b : List (Nat × Iv)) : List (Nat × Iv) :=
  match a, b with
  | [], _ | _, [] => []
  | _, _ =>
    let bm := Steps.NatMap.ofList b
    a.filterMap fun p => match bm.find? p.1 with
      | some j => some (p.1, p.2.join j)
      | none => none

/-- A set of values: the map for membership and the list of its elements, each once. -/
structure VarSet where
  map : Steps.NatMap Bool := .empty
  elems : List Nat := []
  size : Nat := 0
  dead : Nat := 0

def VarSet.mem (s : VarSet) (v : Nat) : Bool := (s.map.find? v) == some true

/-- The set `s` with the value `v` added. -/
def VarSet.insert (s : VarSet) (v : Nat) : VarSet :=
  if s.mem v then s else ⟨s.map.insert v true, v :: s.elems, s.size + 1, s.dead⟩

/-- The set `s` with the values `vs` added. -/
def VarSet.add (s : VarSet) (vs : List Nat) : VarSet :=
  vs.foldl VarSet.insert s

/-- Remove the variables in `ds` (with lookup map `dm`) from `s` without rebuilding the map from scratch,
    compacting tombstones when `dead` exceeds `size + 16`. -/
private def VarSet.remove (s : VarSet) (ds : List Nat) (dm : Steps.NatMap Unit) : VarSet :=
  if ds.isEmpty || s.size == 0 then s
  else
    let (m', removed) := ds.foldl (fun (m, cnt) d =>
      if (m.find? d) == some true then (m.insert d false, cnt + 1) else (m, cnt)) (s.map, 0)
    if removed == 0 then s
    else
      let elems' := s.elems.filter fun v => (dm.find? v).isNone
      let size' := s.size - removed
      let dead' := s.dead + removed
      if dead' > size' + 16 then
        let fresh := elems'.foldl (fun m v => m.insert v true) .empty
        ⟨fresh, elems', size', 0⟩
      else ⟨m', elems', size', dead'⟩

/-- The values among operands. -/
def opVars (os : List Operand) : List Nat := os.filterMap fun | .var v => some v | _ => none

/-- The values a block reads (its statements' operands and its terminator's) and the set of those it defines by statements. -/
def useDefs (blk : HBlock) : List Nat × Steps.NatMap Unit :=
  (opVars (blk.body.flatMap fun s => s.inst.args) ++ opVars blk.term.args,
    blk.body.foldl (fun m s => s.dsts.foldl (fun m d => m.insert d.1 ()) m) .empty)

/-- The values the phis of `c` take from the block `b`. -/
def phiOpsFrom (c : HBlock) (b : Nat) : List Nat :=
  opVars (c.phis.filterMap fun φ => (φ.incoming.find? (·.2 == b)).map (·.1))

/-- One round of the liveness of the values at the entry of each block, after its phis (a value the block defines by a statement
    is not live there): the values the block reads, and those live at the entry of a successor, less the successor's phis, and
    what its phis read from the block.  `B` is the blocks by id, `U` is `useDefs` of each block by id. -/
def liveRound (B : Steps.NatMap HBlock) (order : List Nat) (U : Steps.NatMap (List Nat × Steps.NatMap Unit))
    (E : Steps.NatMap VarSet) : Steps.NatMap VarSet :=
  order.reverse.foldl (fun E b => match B.find? b, U.find? b with
    | some blk, some (uses, defs) =>
      let out := blk.term.succs.foldl (fun a c => match B.find? c with
        | none => a
        | some cb =>
          let ce := ((E.find? c).map (·.elems)).getD []
          if cb.phis.isEmpty then a.add ce
          else
            let phis := cb.phis.map (·.dst)
            (a.add (ce.filter fun v => !phis.contains v)).add (phiOpsFrom cb b))
        ({} : VarSet)
      let e := (out.add uses).elems.foldl (fun (s : VarSet) v => if (defs.find? v).isSome then s else s.insert v) {}
      E.insert b e
    | _, _ => E) E

/-- The values live at the entry of each block, `n` rounds at most: until a round changes the size of no block's set. -/
def liveSets (B : Steps.NatMap HBlock) (order : List Nat) (U : Steps.NatMap (List Nat × Steps.NatMap Unit)) :
    Nat → Steps.NatMap VarSet → Steps.NatMap VarSet
  | 0, E => E
  | n + 1, E =>
    let E' := liveRound B order U E
    if order.all (fun b => match E'.find? b with
        | some s => (((E.find? b).map (·.elems)).getD []).length == s.elems.length
        | none => true) then E'
    else liveSets B order U n E'

/-! ## What the derivation reads of a function, computed once -/

/-- What every derivation of a function's claims reads of it: the blocks reachable from the entry in reverse postorder and the position
    of each in it, the values live at the entry of each block, the reachable set of the dominator tree, the blocks by id and the blocks
    that end in an edge to each (`predMap`).  `hintPre` computes it once for all the derivations of a check (the integer, code and word
    claims, with and without the record, forward and around loops); a derivation looks a block, its predecessors, its position and its
    live values up in these maps, in a number of steps that does not grow with the number of blocks. -/
structure HintPre where
  order : List Nat
  pos : Steps.NatMap Nat
  live : Steps.NatMap VarSet
  reach : Steps.NatMap Unit
  blocks : Steps.NatMap HBlock
  preds : Steps.NatMap (List HBlock)

/-- Collect `(upwardUses, defList, defsMap)` for block `blk` so `liveRoundDirty` can erase only
    escaping defined ids from `out` and add upward-exposed uses without rebuilding `VarSet`. -/
private def useDefsL (blk : HBlock) : List Nat × List Nat × Steps.NatMap Unit :=
  let defsL := blk.body.flatMap fun s => s.dsts.map (·.1)
  let defsM := defsL.foldl (fun m d => m.insert d ()) .empty
  let uses := (opVars (blk.body.flatMap fun s => s.inst.args) ++ opVars blk.term.args).filter fun v =>
    (defsM.find? v).isNone
  (uses, defsL, defsM)

/-- Merge a successor block `cb`'s entry live set into `a` using zero-copy / union-by-size
    and incremental phi-destination removal. -/
private def mergeSuccLive (E : Steps.NatMap VarSet) (b : Nat) (cb : HBlock) (a : VarSet) : VarSet :=
  match E.find? cb.id with
  | none =>
    if cb.phis.isEmpty then a else a.add (phiOpsFrom cb b)
  | some cs =>
    if cb.phis.isEmpty then
      if a.size == 0 then cs
      else if cs.size == 0 then a
      else if a.size < cs.size then cs.add a.elems
      else a.add cs.elems
    else
      let phiDsts := cb.phis.map (·.dst)
      let phiMap := phiDsts.foldl (fun m d => m.insert d ()) .empty
      let phiOps := phiOpsFrom cb b
      if a.size == 0 then (cs.remove phiDsts phiMap).add phiOps
      else (a.add (cs.elems.filter fun v => (phiMap.find? v).isNone)).add phiOps

/-- One dirty-filtered backward liveness round: visits only blocks in `curDirty`, routes predecessors
    not yet seen in this postorder pass into `curDirty` and only already-seen predecessors (loop
    back-edges) into `nextDirty`. -/
private def liveRoundDirty (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List HBlock)) (orderRev : List Nat)
    (U : Steps.NatMap (List Nat × List Nat × Steps.NatMap Unit)) (dirty : Steps.NatMap Unit) (E : Steps.NatMap VarSet) :
    Steps.NatMap VarSet × Steps.NatMap Unit × Bool × Bool :=
  orderRev.foldl (fun (acc : Steps.NatMap VarSet × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool) b =>
    let (E, curDirty, nextDirty, seen, changed, hasNext) := acc
    let seen' := seen.insert b ()
    if (curDirty.find? b).isNone then (E, curDirty, nextDirty, seen', changed, hasNext)
    else match B.find? b, U.find? b with
      | some blk, some (uses, defList, defs) =>
        let out := blk.term.succs.foldl (fun a c => match B.find? c with
          | none => a
          | some cb => mergeSuccLive E b cb a) ({} : VarSet)
        let e := (out.remove defList defs).add uses
        let unchanged := match E.find? b with
          | some prev => prev.size == e.size
          | none => false
        if unchanged then
          (E, curDirty, nextDirty, seen', changed, hasNext)
        else
          let (cd, nd, hn) := ((preds.find? b).getD []).foldl (fun (cd, nd, hn) p =>
            if (seen'.find? p.id).isSome then (cd, nd.insert p.id (), true)
            else (cd.insert p.id (), nd, hn)) (curDirty, nextDirty, hasNext)
          (E.insert b e, cd, nd, seen', true, hn)
      | _, _ => (E, curDirty, nextDirty, seen', changed, hasNext))
    (E, dirty, .empty, .empty, false, false) |> fun (E, _, nd, _, ch, hn) => (E, nd, ch, hn)

/-- Dirty-filtered backward liveness fixpoint. -/
private def liveSetsDirty (B : Steps.NatMap HBlock) (preds : Steps.NatMap (List HBlock)) (orderRev : List Nat)
    (U : Steps.NatMap (List Nat × List Nat × Steps.NatMap Unit)) :
    Nat → Steps.NatMap Unit → Steps.NatMap VarSet → Steps.NatMap VarSet
  | 0, _, E => E
  | n + 1, dirty, E =>
    let (E', nextDirty, ch, hasNext) := liveRoundDirty B preds orderRev U dirty E
    if !ch || !hasNext then E' else liveSetsDirty B preds orderRev U n nextDirty E'

/-- Build `HintPre` reusing precomputed block map `B` and reachable set `reach`. -/
def hintPreWith (f : HFunc) (B : Steps.NatMap HBlock) (reach : Steps.NatMap Unit) : HintPre :=
  let order := rpoOf f B
  let preds := predMap f
  let U := Steps.NatMap.ofList (f.blocks.map fun b => (b.id, useDefsL b))
  { order, pos := order.zipIdx.foldr (fun (b, i) m => m.insert b i) .empty,
    live := liveSetsDirty B preds order.reverse U (f.blocks.length + 3) (natSet order) .empty,
    reach, blocks := B, preds }

def hintPre (f : HFunc) : HintPre :=
  hintPreWith f (blockMap f) f.dom.reach

/-- The position of `b` in the order, its length for a block not in it (as `List.idxOf`). -/
def HintPre.posOf (pre : HintPre) (b : Nat) : Nat := (pre.pos.find? b).getD pre.order.length

/-- The blocks that end in an edge to `b` (`predsOf`). -/
def HintPre.predsAt (pre : HintPre) (b : Nat) : List HBlock := (pre.preds.find? b).getD []

/-- Claims at the entry of blocks by block id: a derivation's working form of a `Hint`. -/
abbrev HintM := Steps.NatMap (List (Nat × Iv))

/-- The claims at `b`, none for a block the map does not name (`Hint.get`). -/
def HintM.get (R : HintM) (b : Nat) : List (Nat × Iv) := (R.find? b).getD []

/-- The hint of the blocks `keys`, in that order. -/
def HintM.toHint (R : HintM) (keys : List Nat) : Hint := keys.map fun b => (b, R.get b)

/-- `R` and `R'` claim the same at each of the blocks `keys`. -/
def HintM.sameOn (keys : List Nat) (R R' : HintM) : Bool := keys.all fun b => R'.find? b == R.find? b

/-- The facts at the end of blocks by block id, each with the claims it was computed from (`exitFrom` reads only the block's own
    claims). -/
abbrev ExitCache := Steps.NatMap (List (Nat × Iv) × Facts)

/-- The facts at the end of `blk` by the transfer `T` from the claims `R`, from the cache when they were computed from the same claims. -/
def exitCached (T : Transfer) (R : HintM) (blk : HBlock) (cache : ExitCache) : Facts × ExitCache :=
  let claims := HintM.get R blk.id
  match cache.find? blk.id with
  | some (c, F) =>
    if c == claims then (F, cache) else
    let F' := exitFrom T claims blk
    (F', cache.insert blk.id (claims, F'))
  | none =>
    let F' := exitFrom T claims blk
    (F', cache.insert blk.id (claims, F'))

/-- What each of the predecessors `ps` gives `blk`, along its edge and through the phis, by the transfer `T` from `R` (the exit facts from
    the cache). -/
def enterAll (T : Transfer) (R : HintM) (blk : HBlock) (ps : List HBlock) (cache : ExitCache) :
    List (List (Nat × Iv)) × ExitCache :=
  ps.foldr (fun q (gs, cache) =>
    let (F, cache) := exitCached T R q cache
    (enterFacts (edgeFacts F q.term blk.id) blk q.id :: gs, cache)) ([], cache)

/-- Drop duplicate `(v, iv)` entries in `O(n log n)`, preserving order of first appearance. -/
def dedupIvs (l : List (Nat × Iv)) : List (Nat × Iv) :=
  (l.foldl (fun (acc, (seen : Steps.NatMap (List Iv))) p =>
    let prev := (seen.find? p.1).getD []
    if prev.contains p.2 then (acc, seen)
    else (p :: acc, seen.insert p.1 (p.2 :: prev))) ([], .empty)).1.reverse

/-- Compute `candidateT` together with its `ExitCache` and working map `HintM` so `pruneT` can reuse the cached exit facts. -/
def candidateWithCache (T : Transfer) (f : HFunc) (pre : HintPre) (record : Hint) : List Nat × HintM × ExitCache :=
  let recM : HintM := .ofList record
  let entry := f.blocks.head?.map (·.id)
  let entryIvs := T.entry f
  pre.order.foldl (fun (keys, (R : HintM), cache) b => match pre.blocks.find? b with
    | none => (keys, R, cache)
    | some blk =>
      let live := (pre.live.find? b).getD {}
      if entry == some b then
        (b :: keys, R.insert b (entryIvs.filter fun p => live.mem p.1), cache)
      else
        let (gs, cache) := enterAll T R blk ((pre.predsAt b).filter fun p => pre.posOf p.id < pre.posOf b) cache
        let derived : List (Nat × Iv) := match gs with
          | [] => []
          | g :: gs => gs.foldl joinIv g
        let candIvs := (HintM.get recM b ++ derived).filter fun p => live.mem p.1
        (b :: keys, R.insert b (dedupIvs candIvs), cache)) (([] : List Nat), (.empty : HintM), (.empty : ExitCache))

/-- The claims from the facts of the predecessors that come earlier in the order (a back edge is ignored), behind the record's for a
    block it claims for; the entry block claims `T.entry f`.  Only the values live at the entry of a block are claimed there.

    The record's claims come FIRST and the derived ones follow, all of them: a list is read at its first entry for a value, so a
    recorded claim that `prune` drops (it is not inductive under the check's own transfer rules, or it rests on a bound the proofs
    lack, as the calldata or the code below `2 ^ 62`) uncovers the derived claim for that value instead of leaving it unclaimed, and a
    value the record leaves out (it records only the values with a non-trivial fact) keeps its derived claim.  An entry equal to an
    earlier one of the block is dropped (`eraseDups`): a list is read at its first entry for a value, and a later equal entry is
    implied, pruned and joined as the earlier one is, so dropping it changes no lookup; kept, the recorded claims of a value that
    stays live came back once per block along a path (`Blake2F`'s `compress` at the inline rung: about 2,300 entries a block where
    no block has 26 live values). -/
def candidateT (T : Transfer) (f : HFunc) (pre : HintPre) (record : Hint) : Hint :=
  let (keys, R, _) := candidateWithCache T f pre record
  HintM.toHint R keys

/-- Dirty-filtered pruning loop: skips blocks whose predecessors did not shrink. -/
private def pruneLoopDirty (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat) :
    Nat → Steps.NatMap Unit → HintM → ExitCache → HintM × ExitCache
  | 0, _, R, cache => (R, cache)
  | n + 1, dirty, R, cache =>
    let (R', cache, nextDirty, changed) := keys.foldr (fun b (acc : HintM × ExitCache × Steps.NatMap Unit × Bool) =>
      let (accR, cache, nd, ch) := acc
      if (dirty.find? b).isNone && (nd.find? b).isNone then acc
      else match pre.blocks.find? b with
        | none => acc
        | some blk =>
          let cur := HintM.get accR b
          if cur.isEmpty then acc
          else
            let (gs, cache) := enterAll T accR blk ((pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome) cache
            let gms := gs.map Steps.NatMap.ofList
            let kept := cur.filter fun p => gms.all fun m => match m.find? p.1 with
              | some j => j.subset p.2
              | none => false
            if kept.length == cur.length then (accR, cache, nd, ch)
            else
              let nd' := blk.term.succs.foldl (fun m s => m.insert s ()) nd
              (accR.insert b kept, cache, nd', true)) (R, cache, .empty, false)
    if !changed then (R', cache) else pruneLoopDirty T f pre keys n nextDirty R' cache

/-- `pruneLoop` returning both the pruned `HintM` and the updated `ExitCache`. -/
def pruneLoopCache (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat) (n : Nat) (R : HintM)
    (cache : ExitCache) : HintM × ExitCache :=
  pruneLoopDirty T f pre keys n (natSet keys) R cache

/-- `pruneT` on the blocks `keys`, with the exit facts of the previous rounds. -/
def pruneLoop (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat) (n : Nat) (R : HintM) (cache : ExitCache) : HintM :=
  (pruneLoopCache T f pre keys n R cache).1

/-- Delete the claims no reachable predecessor supports, until none is left to delete (at most `n` rounds); a block's exit facts are
    computed again only when its claims changed. -/
def pruneT (T : Transfer) (f : HFunc) (pre : HintPre) (n : Nat) (R : Hint) : Hint :=
  let keys := R.map (·.1)
  HintM.toHint (pruneLoop T f pre keys n (.ofList R) .empty) keys

/-- The claims of one block with one entry per value: the meet of all its entries, in the order of first appearance. -/
def meetAll (l : List (Nat × Iv)) : List (Nat × Iv) :=
  let (ord, m) := l.foldl (fun (ord, (m : Steps.NatMap Iv)) p =>
    match m.find? p.1 with
    | some j => (ord, m.insert p.1 (j.meet p.2))
    | none => (p.1 :: ord, m.insert p.1 p.2)) ([], .empty)
  ord.reverse.filterMap fun v => (m.find? v).map (v, ·)

/-- Two systems of claims met: per block, per value, the meet of every claim either system makes (a value one of them claims keeps
    that claim).  The blocks are those of the first system, then those only the second names. -/
def meetHints (A B : Hint) : Hint :=
  let AM : HintM := .ofList A
  let BM : HintM := .ofList B
  A.map (fun (b, fa) => (b, meetAll (fa ++ HintM.get BM b))) ++
    (B.filter fun q => (AM.find? q.1).isNone).map fun (b, fb) => (b, meetAll fb)

/-- `M` claims every value `A` claims, at each block, with an interval inside `A`'s. -/
def Hint.atLeast (M A : Hint) : Bool :=
  let MM : HintM := .ofList M
  A.all fun (b, fa) =>
    if fa.isEmpty then true
    else
      let mb := Steps.NatMap.ofList (HintM.get MM b)
      fa.all fun p => (mb.find? p.1).any (·.subset p.2)

/-- `recordHintT` starting from a precomputed candidate `(keys, CM, cache)` to reuse `ExitCache`. -/
def recordHintCache (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat) (CM : HintM) (cache : ExitCache)
    (record : Hint) : Hint × ExitCache :=
  let (AM, cache) := pruneLoopCache T f pre keys 40 CM cache
  let A := HintM.toHint AM keys
  if record.isEmpty then (A, cache)
  else
    let (keysB, BM0, cacheB) := candidateWithCache T f pre record
    let (BM, cacheB) := pruneLoopCache T f pre keysB 40 BM0 cacheB
    let B := HintM.toHint BM keysB
    if B == A then (A, cache)
    else
      let M0 := meetHints A B
      let keysM := M0.map (·.1)
      let (MM, cacheM) := pruneLoopCache T f pre keysM 40 (.ofList M0) cacheB
      let M := HintM.toHint MM keysM
      if M.atLeast A then (M, cacheM) else (A, cache)

/-- The claims of `f` from its forward edges and the record's (untrusted: `hintOk` checks them).

    Two systems are derived and pruned SEPARATELY: `A` with no record (what the statements give alone) and `B` seeded with the
    record; the result is their per-value meet.  So the record can only add to what is claimed without it: a recorded claim that
    `prune` drops (it is not inductive under the check's transfer rules, or it rests on a bound the proofs lack) cannot take a
    claim of `A` with it, whatever the blocks upstream do, and neither of a recorded and a derived claim for one value hides the
    other.  The meet of two inductive systems is inductive, because the transfer along an edge is monotone in the claims (the
    facts computed from the meet are inside those computed from `A` and inside those computed from `B`); the last `prune` is a
    safety net, and if it ever weakens a claim of `A` the result is `A` itself.  With an empty record `B` is `A`.

    `C` is the record-free candidate `candidateT T f pre []`, which `deriveHintT` computes once for this and `loopHintT`. -/
def recordHintT (T : Transfer) (f : HFunc) (pre : HintPre) (C record : Hint) : Hint :=
  let keys := C.map (·.1)
  (recordHintCache T f pre keys (.ofList C) .empty record).1

/-! ## Claims around loops -/

/-- The loop headers: the blocks with a reachable predecessor that is not earlier in the reverse postorder (a back edge). -/
def loopHeaders (pre : HintPre) : List Nat :=
  pre.order.filter fun b => (pre.predsAt b).any fun q => (pre.reach.find? q.id).isSome && pre.posOf b ≤ pre.posOf q.id

/-- `new` widened against `old`: an end that moved out goes to the end of the word. -/
def widenIvs (old new : List (Nat × Iv)) : List (Nat × Iv) :=
  let om := Steps.NatMap.ofList old
  new.map fun (v, j) => match om.find? v with
    | some i => (v, ⟨if j.lo < i.lo then 0 else j.lo, if i.hi < j.hi then 2 ^ 256 - 1 else j.hi⟩)
    | none => (v, j)

/-- One round in reverse postorder (a block sees this round's claims of the blocks before it): each block's claims, but the entry
    block's, joined with what its reachable predecessors give, back edges included; a loop header's (`hdrs`) widened when `w`.  Only a
    block `R` names is given claims. -/
def growRound (T : Transfer) (f : HFunc) (pre : HintPre) (hdrs : Steps.NatMap Unit) (w : Bool) (R : HintM)
    (cache : ExitCache) : HintM × ExitCache :=
  let entry := f.blocks.head?.map (·.id)
  pre.order.foldl (fun ((R : HintM), cache) b => match pre.blocks.find? b with
    | none => (R, cache)
    | some blk =>
      if entry == some b then (R, cache) else
      let old := HintM.get R b
      let (gs, cache) := enterAll T R blk ((pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome) cache
      let j := gs.foldl joinIv old
      let new := if w && (hdrs.find? b).isSome then widenIvs old j else j
      (if (R.find? b).isSome then R.insert b new else R, cache)) (R, cache)

/-- Dirty-filtered `growRound`: skips blocks whose predecessors did not change. -/
private def growRoundDirty (T : Transfer) (f : HFunc) (pre : HintPre) (hdrs : Steps.NatMap Unit) (w : Bool)
    (dirty : Steps.NatMap Unit) (R : HintM) (cache : ExitCache) : HintM × ExitCache × Steps.NatMap Unit × Bool :=
  let entry := f.blocks.head?.map (·.id)
  pre.order.foldl (fun (acc : HintM × ExitCache × Steps.NatMap Unit × Bool) b =>
    let (R, cache, nd, ch) := acc
    if (dirty.find? b).isNone && (nd.find? b).isNone then acc
    else match pre.blocks.find? b with
      | none => acc
      | some blk =>
        if entry == some b || (R.find? b).isNone then acc
        else
          let old := HintM.get R b
          let (gs, cache) := enterAll T R blk ((pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome) cache
          let j := gs.foldl joinIv old
          let new := if w && (hdrs.find? b).isSome then widenIvs old j else j
          if new == old then (R, cache, nd, ch)
          else
            let nd' := blk.term.succs.foldl (fun m s => m.insert s ()) nd
            (R.insert b new, cache, nd', true)) (R, cache, .empty, false)

/-- Dirty-filtered `growT` loop. -/
private def growTDirty (T : Transfer) (f : HFunc) (pre : HintPre) (hdrs : Steps.NatMap Unit) (delay : Nat) :
    Nat → Nat → Steps.NatMap Unit → HintM → ExitCache → HintM × ExitCache
  | 0, _, _, R, cache => (R, cache)
  | n + 1, r, dirty, R, cache =>
    let (R', cache, nd, ch) := growRoundDirty T f pre hdrs (decide (delay ≤ r)) dirty R cache
    if !ch then (R', cache) else growTDirty T f pre hdrs delay n (r + 1) nd R' cache

/-- `growRound` until nothing changes at the blocks `keys` (`n` rounds at most), widening at the loop headers from round `delay` on. -/
def growT (T : Transfer) (f : HFunc) (pre : HintPre) (_keys : List Nat) (hdrs : Steps.NatMap Unit) (delay : Nat)
    (n r : Nat) (R : HintM) (cache : ExitCache) : HintM × ExitCache :=
  growTDirty T f pre hdrs delay n r (natSet pre.order) R cache

/-- One narrowing sweep in reverse postorder: each claim met with the join of what the reachable predecessors give (the edges give
    back the bounds the widening lost, as the exit test of a loop). -/
def narrowRound (T : Transfer) (f : HFunc) (pre : HintPre) (R : HintM) (cache : ExitCache) : HintM × ExitCache :=
  let entry := f.blocks.head?.map (·.id)
  pre.order.foldl (fun ((R : HintM), cache) b => match pre.blocks.find? b with
    | none => (R, cache)
    | some blk =>
      if entry == some b then (R, cache) else
      let (gs, cache) := enterAll T R blk ((pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome) cache
      match gs with
      | [] => (R, cache)
      | g :: gs =>
        let jm := Steps.NatMap.ofList (gs.foldl joinIv g)
        let new := (HintM.get R b).filterMap fun (v, i) => (jm.find? v).map fun i' => (v, i.meet i')
        (if (R.find? b).isSome then R.insert b new else R, cache)) (R, cache)

/-- `narrowRound` until nothing changes at the blocks `keys`, `n` sweeps at most. -/
def narrowT (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat) : Nat → HintM → ExitCache → HintM
  | 0, R, _ => R
  | n + 1, R, cache =>
    let (R', cache) := narrowRound T f pre R cache
    if HintM.sameOn keys R R' then R else narrowT T f pre keys n R' cache

/-- `loopHintT` given precomputed loop headers `hdrList`. -/
def loopHintWith (T : Transfer) (f : HFunc) (pre : HintPre) (C : Hint) (hdrList : List Nat) : Hint :=
  let keys := C.map (·.1)
  let hdrs : Steps.NatMap Unit := .ofList (hdrList.map (·, ()))
  let (G, cache) := growT T f pre keys hdrs 2 30 0 (.ofList C) .empty
  pruneT T f pre 40 (HintM.toHint (narrowT T f pre keys 2 G cache) keys)

/-- The claims of `f` around its loops: from the forward candidate, rounds over every edge (a loop header joins what its back edges
    give) to a fixpoint, widening a loop header's claim that still grows after two rounds to the end of the word, then narrowing sweeps
    that give back the bounds the edges carry (a loop's exit test), pruned.  `C` is the record-free candidate `candidateT T f pre []`. -/
def loopHintT (T : Transfer) (f : HFunc) (pre : HintPre) (C : Hint) : Hint :=
  loopHintWith T f pre C (loopHeaders pre)

/-- The claims of `f` (untrusted: `hintOk` checks them): the forward claims with the record's (`recordHintT`), met with the claims around
    loops (`loopHintT`), kept only if the meet claims at least what the first does (`Hint.atLeast`), so that no claim of
    `recordHintT` is lost, whatever the loops give.  `pre` is `hintPre f`, which a check computes once for all its derivations. -/
def deriveHintT (T : Transfer) (f : HFunc) (pre : HintPre) (record : Hint) : Hint :=
  let (keys, CM, cache) := candidateWithCache T f pre []
  let (R0, cache) := recordHintCache T f pre keys CM cache record
  let hdrs := loopHeaders pre
  if hdrs.isEmpty then R0
  else
    let hdrMap : Steps.NatMap Unit := .ofList (hdrs.map (·, ()))
    let (G, cache) := growT T f pre keys hdrMap 2 30 0 CM cache
    let (L, cache) := pruneLoopCache T f pre keys 40 (narrowT T f pre keys 2 G cache) cache
    let M0 := meetHints R0 (HintM.toHint L keys)
    let keysM := M0.map (·.1)
    let M := HintM.toHint (pruneLoop T f pre keysM 40 (.ofList M0) cache) keysM
    if M.atLeast R0 then M else R0

/-- The integer claims from the earlier predecessors (`candidateT`). -/
def candidate (f : HFunc) (record : Hint) : Hint := candidateT .int f (hintPre f) record

/-- The integer claims no predecessor supports deleted (`pruneT`). -/
def prune (f : HFunc) (n : Nat) (R : Hint) : Hint := pruneT .int f (hintPre f) n R

/-- The integer claims of `f` (`deriveHintT`). -/
def deriveHint (f : HFunc) (record : Hint) : Hint := deriveHintT .int f (hintPre f) record

/-! ## Map-backed hint checking and derivation (`hintOkWithM`, `deriveHintTM`) -/

/-- A map-backed statement transfer taking the block's branch condition target `Option Nat`, current `FactsM`, and statement. -/
abbrev StepM := Option Nat → FactsM → HStmt → FactsM

/-- `sm` preserves `FactsM.Equiv` with respect to `T.step`. -/
def StepM.Sound (sm : StepM) (T : Transfer) : Prop :=
  ∀ target M F s, M.Equiv target F → (sm target M s).Equiv target (T.step F s)

theorem stepFactsM_sound : StepM.Sound stepFactsM .int := fun _ _ _ s h => stepFactsM_equiv h s

theorem codeStepM_sound : StepM.Sound codeStepM .code := fun _ _ _ s h => codeStepM_equiv h s

/-- Map-backed `exitFrom` (`exitFromM_equiv`). -/
def exitFromM (sm : StepM) (claims : List (Nat × Iv)) (blk : HBlock) : FactsM :=
  blk.body.foldl (sm (brVar blk.term)) (FactsM.ofList claims)

private theorem foldl_stepM_equiv {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T) (target : Option Nat) :
    ∀ (ss : List HStmt) {M : FactsM} {F : Facts},
      M.Equiv target F → (ss.foldl (sm target) M).Equiv target (ss.foldl T.step F)
  | [], _, _, h => h
  | s :: ss, _, _, h => foldl_stepM_equiv hsm target ss (hsm target _ _ s h)

theorem exitFromM_equiv {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T) (claims : List (Nat × Iv)) (blk : HBlock) :
    (exitFromM sm claims blk).Equiv (brVar blk.term) (exitFrom T claims blk) :=
  foldl_stepM_equiv hsm (brVar blk.term) blk.body (FactsM.ofList_equiv (brVar blk.term) claims)

/-- Fast `hintOkT` using map-backed `exitFromM`, `edgeFactsM`, and `impliesEnterM` (`hintOkT_of_hintOkWithM`). -/
def hintOkWithM (sm : StepM) (T : Transfer) (f : HFunc) (reach : Steps.NatMap Unit)
    (P : Steps.NatMap (List HBlock)) (R : Hint) : Bool :=
  match R with
  | [] => f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  | _ =>
    let M := Steps.NatMap.ofList R
    let headId := f.blocks.head?.map (·.id)
    let entry := T.entry f
    let exits : Steps.NatMap FactsM :=
      f.blocks.foldr (fun p acc =>
        if (reach.find? p.id).isSome && p.term.succs.any (fun s => !((M.find? s).getD []).isEmpty) then
          acc.insert p.id (exitFromM sm ((M.find? p.id).getD []) p)
        else acc) .empty
    f.blocks.all fun blk =>
      let c := (M.find? blk.id).getD []
      decide ((blk.phis.map (·.dst)).Nodup) &&
      (c.isEmpty ||
        ((headId != some blk.id || Facts.impliesIvM entry c) &&
        ((P.find? blk.id).getD []).all fun p =>
          (reach.find? p.id).isNone ||
            match exits.find? p.id with
            | some Fm => impliesEnterM (edgeFactsM Fm p.term blk.id) blk p.id c
            | none => false))

/-- When block ids are distinct and `sm` is sound for `T`, `hintOkWithM` implies `hintOkT`. -/
theorem hintOkT_of_hintOkWithM {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T) {f : HFunc} {R : Hint}
    (hnd : (f.blocks.map (·.id)).Nodup) (h : hintOkWithM sm T f f.dom.reach (predMap f) R = true) :
    hintOkT T f R = true := by
  cases R with
  | nil =>
    refine List.all_eq_true.mpr fun blk hb => ?_
    have hphi := List.all_eq_true.mp h blk hb
    simp [Steps.NatMap.find?_ofList, Facts.impliesIv, hphi]
  | cons r rs =>
    unfold hintOkWithM at h
    unfold hintOkT
    refine List.all_eq_true.mpr fun blk hb => ?_
    have hblk := List.all_eq_true.mp h blk hb
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hblk ⊢
    obtain ⟨hphi, hc⟩ := hblk
    cases hce : (((Steps.NatMap.ofList (r :: rs)).find? blk.id).getD []).isEmpty with
    | true =>
      have hcnil : ((Steps.NatMap.ofList (r :: rs)).find? blk.id).getD [] = [] := List.isEmpty_iff.mp hce
      refine ⟨⟨Or.inr (by simp [hcnil, Facts.impliesIv]), hphi⟩, List.all_eq_true.mpr fun p _ => ?_⟩
      simp [hcnil, Facts.impliesIv]
    | false =>
      rw [hce] at hc
      rcases hc with hc | ⟨hent, hps⟩
      · cases hc
      · refine ⟨⟨?_, hphi⟩, List.all_eq_true.mpr fun p hp => ?_⟩
        · rcases hent with hent | hent
          · exact Or.inl hent
          · exact Or.inr (by rw [← Facts.impliesIvM_eq]; exact hent)
        · have hp' := List.all_eq_true.mp hps p hp
          simp only [Bool.or_eq_true] at hp' ⊢
          rcases hp' with hr | hmatch
          · exact Or.inl hr
          · cases hrf : f.dom.reach.find? p.id with
            | none => exact Or.inl (by simp)
            | some u =>
              refine Or.inr ?_
              have hpm : p ∈ predsOf f blk.id := by rwa [← predMap_find f blk.id]
              simp only [predsOf, List.mem_filter, decide_eq_true_eq] at hpm
              let cond : HBlock → Bool := fun q =>
                (f.dom.reach.find? q.id).isSome &&
                  q.term.succs.any (fun s => !(((Steps.NatMap.ofList (r :: rs)).find? s).getD []).isEmpty)
              have hcond : cond p = true := by
                simp only [cond, hrf, Option.isSome_some, Bool.true_and, List.any_eq_true]
                exact ⟨blk.id, hpm.2, by simp [hce]⟩
              have hex := exits_find? cond
                (fun q => exitFromM sm (((Steps.NatMap.ofList (r :: rs)).find? q.id).getD []) q)
                f.blocks hnd p hpm.1 hcond
              dsimp only [cond] at hex
              simp only [Bool.and_eq_true] at hex
              rw [hex] at hmatch
              dsimp only at hmatch
              have heq := edgeFactsM_equiv (exitFromM_equiv hsm (((Steps.NatMap.ofList (r :: rs)).find? p.id).getD []) p) blk.id
              rwa [impliesEnterM_eq heq] at hmatch

/-- `hintOkWithM` implies `hintOkT` under `hPre f = true`. -/
theorem hintOkT_of_hintOkWithM_hPre {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T) {f : HFunc} {R : Hint}
    (hP : Cfg.hPre f = true) (h : hintOkWithM sm T f f.dom.reach (predMap f) R = true) :
    hintOkT T f R = true :=
  hintOkT_of_hintOkWithM hsm (by
    have := Cfg.DefinedH.hPre_ids hP
    simpa [Cfg.DefinedH.skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this) h

/-- Map-backed exit cache for `deriveHintTM`: stores `FactsM` per block id alongside the input claims used to compute it. -/
abbrev ExitCacheM := Steps.NatMap (List (Nat × Iv) × FactsM)

/-- Look up or compute the map-backed exit facts `FactsM` of `blk` under `sm` and claims `R`. -/
def exitCachedM (sm : StepM) (R : HintM) (blk : HBlock) (cache : ExitCacheM) : FactsM × ExitCacheM :=
  let claims := HintM.get R blk.id
  match cache.find? blk.id with
  | some (c, Fm) =>
    if c == claims then (Fm, cache) else
    let Fm' := exitFromM sm claims blk
    (Fm', cache.insert blk.id (claims, Fm'))
  | none =>
    let Fm' := exitFromM sm claims blk
    (Fm', cache.insert blk.id (claims, Fm'))

/-- Map-backed `enterAll` restricted to the variables in `live` (plus `blk.phis`). -/
def enterAllLiveM (sm : StepM) (R : HintM) (blk : HBlock) (ps : List HBlock) (live : List Nat)
    (cache : ExitCacheM) : List (List (Nat × Iv)) × ExitCacheM :=
  ps.foldr (fun q (gs, cache) =>
    let (Fm, cache) := exitCachedM sm R q cache
    (enterLiveM (edgeFactsM Fm q.term blk.id) blk q.id live :: gs, cache)) ([], cache)

/-- Map-backed `candidateWithCache` using `ExitCacheM` and `enterAllLiveM`, seeding from `initCache`. -/
def candidateWithCacheM (sm : StepM) (T : Transfer) (f : HFunc) (pre : HintPre) (record : Hint)
    (initCache : ExitCacheM := .empty) : List Nat × HintM × ExitCacheM :=
  let recEmpty := record.isEmpty
  let recM : HintM := if recEmpty then .empty else .ofList record
  let entry := f.blocks.head?.map (·.id)
  let entryIvs := T.entry f
  pre.order.foldl (fun (keys, (R : HintM), cache) b => match pre.blocks.find? b with
    | none => (keys, R, cache)
    | some blk =>
      let live := (pre.live.find? b).getD {}
      if entry == some b then
        (b :: keys, R.insert b (entryIvs.filter fun p => live.mem p.1), cache)
      else
        let (gs, cache) := enterAllLiveM sm R blk ((pre.predsAt b).filter fun p => pre.posOf p.id < pre.posOf b) live.elems cache
        let derived : List (Nat × Iv) := match gs with
          | [] => []
          | g :: gs => gs.foldl joinIv g
        let ivs :=
          if recEmpty && blk.phis.isEmpty then derived
          else
            let candIvs := if recEmpty then derived else HintM.get recM b ++ derived
            dedupIvs (candIvs.filter fun p => live.mem p.1)
        (b :: keys, R.insert b ivs, cache)) (([] : List Nat), (.empty : HintM), initCache)

/-- Check which entries of `cur` are supported by all predecessors `ps` directly on `ExitCacheM` via `edgeFactsM`
    without building intermediate lists of dead variables. -/
private def supportFilterM (sm : StepM) (R : HintM) (blk : HBlock) (ps : List HBlock) (cur : List (Nat × Iv))
    (cache : ExitCacheM) : List (Nat × Iv) × ExitCacheM :=
  let (edges, cache) := ps.foldr (fun q (es, cache) =>
    let (Fm, cache) := exitCachedM sm R q cache
    ((q.id, edgeFactsM Fm q.term blk.id) :: es, cache)) ([], cache)
  let kept :=
    if blk.phis.isEmpty then
      cur.filter fun p => edges.all fun (_, G) => match G.getIv p.1 with
        | some j => j.subset p.2
        | none => false
    else
      let phiDsts : Steps.NatMap Unit := blk.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
      let edgeMaps := edges.map fun (qid, G) =>
        let phiIvs := blk.phis.filterMap fun (φ : Phi) => match φ.incoming.find? (fun (e : Operand × Nat) => e.2 == qid) with
          | some (o, _) => (G.opIv o).map (φ.dst, ·)
          | none => none
        (Steps.NatMap.ofList phiIvs, G)
      cur.filter fun p => edgeMaps.all fun (pm, G) =>
        let iv? := match pm.find? p.1 with
          | some j => some j
          | none => if (phiDsts.find? p.1).isSome then none else G.getIv p.1
        match iv? with
        | some j => j.subset p.2
        | none => false
  (kept, cache)

/-- Dirty-filtered map-backed pruning loop separating current-pass and next-pass dirty sets. -/
private def pruneLoopDirtyM (sm : StepM) (pre : HintPre) (keys : List Nat) :
    Nat → Steps.NatMap Unit → HintM → ExitCacheM → HintM × ExitCacheM
  | 0, _, R, cache => (R, cache)
  | n + 1, dirty, R, cache =>
    let (R', cache, _, nextDirty, _, changed, hasNext) :=
      keys.foldr (fun b (acc : HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool) =>
        let (accR, cache, cd, nd, seen, ch, hn) := acc
        let seen' := seen.insert b ()
        if (cd.find? b).isNone then (accR, cache, cd, nd, seen', ch, hn)
        else match pre.blocks.find? b with
          | none => (accR, cache, cd, nd, seen', ch, hn)
          | some blk =>
            let cur := HintM.get accR b
            if cur.isEmpty then (accR, cache, cd, nd, seen', ch, hn)
            else
              let ps := (pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome
              let (kept, cache) := supportFilterM sm accR blk ps cur cache
              if kept.length == cur.length then (accR, cache, cd, nd, seen', ch, hn)
              else
                let (cd', nd', hn') := blk.term.succs.foldl (fun (cd, nd, hn) s =>
                  if (seen'.find? s).isSome then (cd, nd.insert s (), true)
                  else (cd.insert s (), nd, hn)) (cd, nd, hn)
                (accR.insert b kept, cache, cd', nd', seen', true, hn'))
        (R, cache, dirty, .empty, .empty, false, false)
    if !changed || !hasNext then (R', cache) else pruneLoopDirtyM sm pre keys n nextDirty R' cache

/-- Meet two `HintM` systems on `keys`, skipping blocks where they are equal and collecting
    the dirty set (changed blocks plus their successors) for incremental pruning. -/
private def meetHintM (pre : HintPre) (keys : List Nat) (AM BM : HintM) :
    HintM × Steps.NatMap Unit × Bool :=
  keys.foldl (fun (accM, dirty, diff) b =>
    let fa := HintM.get AM b
    let fb := HintM.get BM b
    if fa == fb then (accM, dirty, diff)
    else
      let m := meetAll (fa ++ fb)
      let d1 := dirty.insert b ()
      let d2 := match pre.blocks.find? b with
        | some blk => blk.term.succs.foldl (fun d s => d.insert s ()) d1
        | none => d1
      (accM.insert b m, d2, true)) (AM, .empty, false)

/-- Check `Hint.atLeast` directly on `HintM`, skipping blocks where `MM` and `AM` agree. -/
private def HintM.atLeastM (keys : List Nat) (MM AM : HintM) : Bool :=
  keys.all fun b =>
    let fa := HintM.get AM b
    if fa.isEmpty then true
    else
      let fm := HintM.get MM b
      if fm == fa then true
      else
        let mb := Steps.NatMap.ofList fm
        fa.all fun p => (mb.find? p.1).any (·.subset p.2)

/-- Map-backed `recordHintCache`, seeding pruning from loop headers and record blocks only. -/
private def recordHintCacheM (sm : StepM) (T : Transfer) (f : HFunc) (pre : HintPre) (keys : List Nat)
    (hdrEmpty : Bool) (hdrMap : Steps.NatMap Unit) (CM : HintM) (cache : ExitCacheM) (record : Hint) :
    HintM × ExitCacheM :=
  let (AM, cache) :=
    if hdrEmpty then (CM, cache)
    else pruneLoopDirtyM sm pre keys 40 hdrMap CM cache
  if record.isEmpty then (AM, cache)
  else
    let (keysB, BM0, cacheB) := candidateWithCacheM sm T f pre record cache
    let seedB := record.foldl (fun m (b, ivs) => if ivs.isEmpty then m else m.insert b ()) hdrMap
    let (BM, cacheB) := pruneLoopDirtyM sm pre keysB 40 seedB BM0 cacheB
    let (M0, dirtyM, diff) := meetHintM pre keys AM BM
    if !diff then (AM, cache)
    else
      let (MM, cacheM) := pruneLoopDirtyM sm pre keys 40 dirtyM M0 cacheB
      if HintM.atLeastM keys MM AM then (MM, cacheM) else (AM, cache)

/-- Dirty-filtered map-backed `growRound` separating current-pass and next-pass dirty sets,
    and recording all modified blocks into `touched`. -/
private def growRoundDirtyM (sm : StepM) (f : HFunc) (pre : HintPre) (hdrs : Steps.NatMap Unit) (w : Bool)
    (dirty : Steps.NatMap Unit) (touched : Steps.NatMap Unit) (R : HintM) (cache : ExitCacheM) :
    HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool :=
  let entry := f.blocks.head?.map (·.id)
  pre.order.foldl (fun (acc : HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool) b =>
    let (R, cache, cd, nd, seen, tch, ch, hn) := acc
    let seen' := seen.insert b ()
    if (cd.find? b).isNone then (R, cache, cd, nd, seen', tch, ch, hn)
    else match pre.blocks.find? b with
      | none => (R, cache, cd, nd, seen', tch, ch, hn)
      | some blk =>
        if entry == some b || (R.find? b).isNone then (R, cache, cd, nd, seen', tch, ch, hn)
        else
          let old := HintM.get R b
          if old.isEmpty then (R, cache, cd, nd, seen', tch, ch, hn)
          else
            let ps := (pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome
            let (gs, cache) := enterAllLiveM sm R blk ps (old.map (·.1)) cache
            let j := gs.foldl joinIv old
            let new := if w && (hdrs.find? b).isSome then widenIvs old j else j
            if new == old then (R, cache, cd, nd, seen', tch, ch, hn)
            else
              let (cd', nd', hn') := blk.term.succs.foldl (fun (cd, nd, hn) s =>
                if (seen'.find? s).isSome then (cd, nd.insert s (), true)
                else (cd.insert s (), nd, hn)) (cd, nd, hn)
              (R.insert b new, cache, cd', nd', seen', tch.insert b (), true, hn'))
    (R, cache, dirty, .empty, .empty, touched, false, false) |> fun (R, c, _, nd, _, tch, ch, hn) => (R, c, nd, tch, ch, hn)

/-- Dirty-filtered map-backed `growT` returning `(G, cache, touched, remDirty, hasRem)`. -/
private def growTDirtyM (sm : StepM) (f : HFunc) (pre : HintPre) (hdrs : Steps.NatMap Unit) (delay : Nat) :
    Nat → Nat → Steps.NatMap Unit → Steps.NatMap Unit → HintM → ExitCacheM →
    HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Bool
  | 0, _, dirty, touched, R, cache => (R, cache, touched, dirty, true)
  | n + 1, r, dirty, touched, R, cache =>
    let (R', cache, nd, tch, ch, hn) := growRoundDirtyM sm f pre hdrs (decide (delay ≤ r)) dirty touched R cache
    if !ch || !hn then (R', cache, tch, .empty, false)
    else growTDirtyM sm f pre hdrs delay n (r + 1) nd tch R' cache

/-- Dirty-filtered map-backed `narrowRound`, tracking changed blocks and their successors in `narrowDirty`. -/
private def narrowRoundDirtyM (sm : StepM) (f : HFunc) (pre : HintPre)
    (dirty : Steps.NatMap Unit) (narrowDirty : Steps.NatMap Unit) (R : HintM) (cache : ExitCacheM) :
    HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool :=
  let entry := f.blocks.head?.map (·.id)
  pre.order.foldl (fun (acc : HintM × ExitCacheM × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Steps.NatMap Unit × Bool × Bool) b =>
    let (R, cache, cd, nd, seen, pd, ch, hn) := acc
    let seen' := seen.insert b ()
    if (cd.find? b).isNone then (R, cache, cd, nd, seen', pd, ch, hn)
    else match pre.blocks.find? b with
      | none => (R, cache, cd, nd, seen', pd, ch, hn)
      | some blk =>
        if entry == some b || (R.find? b).isNone then (R, cache, cd, nd, seen', pd, ch, hn)
        else
          let cur := HintM.get R b
          if cur.isEmpty then (R, cache, cd, nd, seen', pd, ch, hn)
          else
            let ps := (pre.predsAt b).filter fun q => (pre.reach.find? q.id).isSome
            let (gs, cache) := enterAllLiveM sm R blk ps (cur.map (·.1)) cache
            match gs with
            | [] => (R, cache, cd, nd, seen', pd, ch, hn)
            | g :: gs =>
              let jm := Steps.NatMap.ofList (gs.foldl joinIv g)
              let new := cur.filterMap fun (v, i) => (jm.find? v).map fun i' => (v, i.meet i')
              if new == cur then (R, cache, cd, nd, seen', pd, ch, hn)
              else
                let (cd', nd', hn') := blk.term.succs.foldl (fun (cd, nd, hn) s =>
                  if (seen'.find? s).isSome then (cd, nd.insert s (), true)
                  else (cd.insert s (), nd, hn)) (cd, nd, hn)
                let pd' := blk.term.succs.foldl (fun m s => m.insert s ()) (pd.insert b ())
                (R.insert b new, cache, cd', nd', seen', pd', true, hn'))
    (R, cache, dirty, .empty, .empty, narrowDirty, false, false) |> fun (R, c, _, nd, _, pd, ch, hn) => (R, c, nd, pd, ch, hn)

/-- Dirty-filtered map-backed `narrowT` returning `(N, cache, narrowDirty, anyChanged)`. -/
private def narrowTDirtyM (sm : StepM) (f : HFunc) (pre : HintPre) :
    Nat → Steps.NatMap Unit → Steps.NatMap Unit → Bool → HintM → ExitCacheM →
    HintM × ExitCacheM × Steps.NatMap Unit × Bool
  | 0, _, pd, anyCh, R, cache => (R, cache, pd, anyCh)
  | n + 1, dirty, pd, anyCh, R, cache =>
    let (R', cache, nd, pd', ch, hn) := narrowRoundDirtyM sm f pre dirty pd R cache
    if !ch || !hn then (R', cache, pd', anyCh || ch)
    else narrowTDirtyM sm f pre n nd pd' true R' cache

/-- Map-backed `deriveHintT`: derives inductive range claims using `FactsM` and `ExitCacheM` (untrusted; checked by `hintOkWithM`). -/
def deriveHintTM (sm : StepM) (T : Transfer) (f : HFunc) (pre : HintPre) (record : Hint) : Hint :=
  let hdrs := loopHeaders pre
  let hdrEmpty := hdrs.isEmpty
  let hdrMap : Steps.NatMap Unit := if hdrEmpty then .empty else .ofList (hdrs.map (·, ()))
  let (keys, CM, cache) := candidateWithCacheM sm T f pre []
  let (R0M, cache) := recordHintCacheM sm T f pre keys hdrEmpty hdrMap CM cache record
  if hdrEmpty then HintM.toHint R0M keys
  else
    let (G, cache, touched, remDirty, hasRem) := growTDirtyM sm f pre hdrMap 2 30 0 hdrMap hdrMap CM cache
    let (N, cache, narrowDirty, narrowCh) := narrowTDirtyM sm f pre 2 touched remDirty false G cache
    let (LM, cache) :=
      if !narrowCh && !hasRem then (N, cache)
      else pruneLoopDirtyM sm pre keys 40 narrowDirty N cache
    let (M0, dirtyM, diff) := meetHintM pre keys R0M LM
    if !diff then HintM.toHint R0M keys
    else
      let (MM, _) := pruneLoopDirtyM sm pre keys 40 dirtyM M0 cache
      if HintM.atLeastM keys MM R0M then HintM.toHint MM keys else HintM.toHint R0M keys

end Fe.Sonatina.Cfg.RangeH
