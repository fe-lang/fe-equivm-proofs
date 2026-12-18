import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.Stage3.Steps.PureSpec
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Cfg.IntVars
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.GvnCheck

/-!
# `gvn_rewrite`: the state-free classes (`s3/gvn`, stage G1), the pure instructions (G2), the identities and cancellations (G2c), the phis (G3)

Sonatina's `gvn_rewrite` replaces each value `v` of an equivalence class by the class's representative `r` (a value in scope where `v` is
defined) and removes the definition of `v`.  Most of the 3,157 statements it removes in the corpus are `gep`s of a variable base with
immediate indices, and a few are `sym_addr`s: their value is a function of the environment alone (`LicmHoist.hoistVal`), so replacing
`v` by `r` needs no fact about the state.  A pure instruction of one value merged into an identical one is stage G2, and a value its
symbolic evaluation finds equal to an operand or a constant is stage G2c (below).
A phi the pass inserts in place of an instruction, and a phi it removes for another congruent one, are stage G3 (below).
`Gvn.checkFunc structs globals syms f f'` checks a pair `f`, `f'` of a function before and after the step when it removes only
statements of those classes and phis, inserts only such phis, and changes nothing else: the same blocks and terminators, the operands that
read a removed value read its representative.  Everything is inferred from the pair; the compiler's record of the classes (`facts.gvn`) is
not read.  Every other step (a terminator or a phi operand changed other than by the aliases, a block removed) is refused, and `whyFunc`
names the cause.  (`gvn_prune` runs before `gvn_rewrite` in the pass; the branches it decides are not this step's.)

**The inference** (`aliasesOf`, on `f₁ := withPhis f f'`, `f` with the phis `f'` inserts).  A value is *lost* when `f₁` defines it
by a statement or a phi and `f'` defines it nowhere.  The entries `v ↦ o`:
1. `useEntries`: the blocks of `f` and `f'` are walked in parallel (the same ids in the same order), the phis by destination, the
   statements by destination (a statement of `f` that `f'` lacks is skipped, one without a result is aligned by order), the terminators
   by block.  At an aligned pair of operand lists, where `f` reads a lost `v` and `f'` reads `o`, the entry is `v ↦ o`.
2. `propagate`: a lost `w` that has an entry `w ↦ r` and whose statement reads a lost `x` is the same instruction as the statement of
   `r` when the two have one shape and agree on their other operands, so `x` gets the operand of that statement in the same place (a
   chain: `v₂ = gep v₁ …` merged into `r₂ = gep r₁ …`, where `v₁` is itself merged and has no use left in `f'`).  The statements are
   visited from the last to the first, so a chain of any length is followed.
3. `fill`: each lost phi still without an entry gets a congruent phi of its block (`AliasGen.atEnterB`); each lost statement, in reverse
   postorder, the first operand a G2c rule or a rule G3 adds gives it, else a representative (a statement whose uses are all lost:
   `v87 = sub v247 32`, read by `v222 = sub v247 v87` alone, which becomes `32`).
The phis' facts are `phisOf`: `(ψ, i)` for each entry `v ↦ ψ` to an inserted phi, `i` the instruction of `v`'s statement.
The first entry of a value is the one `aliasOp` reads (`firstEntries`).  Nothing depends on this inference being right: every entry is
checked, and a wrong one makes the pair refused.

**Stage G2: the pure instructions.**  An arithmetic, comparison, `is_zero`, cast or other pure statement of one value (`pureOne`: the
instructions of `HInst.Pure` that give one value and do not read the execution environment) is merged into a representative `r` of the
same instruction, read through the aliases.  Its value is a function of its operands' values and of the WORDS of those that are
pointers (`H.binVal`, `H.castVal`), so the fact needs the state: the word of a pointer into a block of the state does not change along a
run (`State.Ext`), and every pointer of an environment of a run is into such a block (`EnvValid`, `Cfg/PtrValid.lean`).  `pureSpec`
(`PureSpec.lean`, which the range client shares) is the `DefFacts.DefSpec` of these statements: its value at a state is `stepInst`'s (`pureVal`), stable at a later state where the environment
is valid (`stab`, from `H.stepInst_pure_agree`).  The client (`client`) is a `ClientV` at `SimInv.eqSubV`, which hands it `EnvValid` and
`State.Ext` at every statement; it carries both definition facts, G1's (`hoistSpec`, at every state) and G2's (`pureSpec`, at the run's
state).

**The aggregates (GV-AGG, `s4/passes/DIAG-MODVALUE.md`).**  In the module optimizer GVN also merges `agg.make` and `extract_value` with an
immediate index (`aggOne`): their value is a function of their operands' values and the context's struct types, read neither from the
state nor from the execution environment (`PureSpec.lean`, `stepInst_aggOne_rebase`).  So G2 and G3 are over `pureCls` (`pureOne`,
`aggOne` and `refOne`, below), and `pureSpec` carries their definitions too: a representative of the same instruction, read through the aliases (`repOk`),
and a phi inserted for one (`phiOk`).  The G2c rules stay arithmetic (`pureOne`).  A stuck duplicate is no concern: the representative
ran first on the same operand values, and hop B removes a dead one only where `AdceH`'s types make it never stuck.

**The address computations (GV-REF).**  `obj.proj`, `obj.index`, `const.ref` and `const.index` (`refOne`) join `pureCls`: their value is
a function of their operands' values, the words of the indices (and of the base, for an `obj.index` out of its array) and the context.
The word of a valid value does not change along a run, so `pureSpec`'s definitions stay true (`stepInst_refOne_rebase`); equal operands
give the same reference, so a merge makes no new pointer.  GVN numbers no object read (`obj.load`): the verified profile turns that off.

**Stage G2c: values equal to an operand or a constant** (`ruleTargets`).  A `pureOne` statement `v = m` (its instruction read through
`L`) is replaced by the operand `t` one of these rules gives.  An `i256` variable may hold a pointer, and `H.binVal` keeps a pointer's
origin only for `add`/`sub` with an integer (`sub` with the pointer first), `or`/`xor` with 0 and `and` with all ones; every other operation
on a pointer gives the integer of its word.  So each rule is an equality of VALUES for a pointer operand too, or asks that the operand be
an integer:
* `constOf`: `m` folds (`ImmFold.foldOf`, immediates only), or compares a value with itself (`BranchPrune.selfOf`: the same word);
* `SccpAlias.identR`: `FoldRules.identityBin` by the declared types (`add x 0`, `sub x 0`, `or x 0`, `xor x 0`, `and x -1` at every
  width; `mul x 1`, `shl 0 x`, `shr 0 x`, `sar 0 x`, `evm_udiv x 1` below 256 bits);
* `cancelOf`: `sub y k` where `y = add x k` or `add k x`, and `add y k`, `add k y` where `y = sub x k`, `k` one immediate: `x` (a pointer
  `x` keeps its origin through both, `binVal_add_sub`, `binVal_sub_add`); with a variable `k` it is not an equality and is refused;
* `subSelfOf`: `sub y x` where `y = add k x` or `add x k`: `k` (for a pointer, the difference of two words at one state,
  `binVal_add_sub_r`); `sub x x`: zero (`binVal_sub_self`);
* `shiftZeroOf`: `shr 0 x`, `shl 0 x` of an `x` that is an integer: the result of an `evm_mload_bytes` (`intSrcs`; `IntVars` of
  them is a run invariant in strict SSA form, `intSrcs_step`); for a pointer they give the integer of its word, so any other `x` is
  refused.
The definition `y` a rule reads is the statement of `f` that defines it (`defInst`), whose value at the point is its `pureVal` at the run's
state (the `pureSpec` fact); the operands' values fit their declared types (`EnvFits`: an integer in the range of its width, a pointer at
an offset below `2 ^ 256`, `Normal`).

**Stage G3: the phis** (`targetOk`, `PhiFacts`, `AliasGen.AtEnter`).  Every entry at a statement is now one judgement, `targetOk`: the
statement's instruction, read through `L`, has the value of a G2c rule's operand, of `sub x 0`'s `x` or a cast round trip's (`moreTargets`,
values in H for pointers too: the round trip only below 256 bits), of a representative of the same instruction (as it is, or with its own
operands read through `L`), or of a phi whose fact is that instruction; `target_val` proves it at any point of a run, once.
* A phi `ψ` the pass inserts in a block `Q` in place of `v = i` (`i` reads phis of `Q` and values above `Q`) is first added to `f` by
  `AddFresh` (`withPhis`, `AddFresh.addOkB`: a phi binding a name `f` never mentions changes nothing `f` reads, and one whose operand does
  not evaluate makes the output stuck there, which refines anything); `v ↦ ψ` is then an ordinary entry at `v`'s statement, `ψ` in scope
  there.  The fact `(ψ, i)` (`phisOf`, checked by `phiOk`): wherever `ψ` is in scope it holds `i`'s value at the run's state (`PhiFacts`).
  Entering `Q` from `p`, `enter` binds `ψ` and the phis of `Q` from their operands from `p`, read at `p`'s end, so `i` after the entry is
  `i` translated to `p` (`transOp`) before it, and `ψ`'s operand from `p` must be a target of it there (`phiFacts_zero`, with
  `target_val` at `p`'s end); the fact moves through statements and later states as the definitions do (`phiFacts_succ`).
* A phi removed for another phi of its block is an entry located at the block's entry (`AliasGen.AtEnter`: from each predecessor, its
  operand and the other's are one or aliased); two induction phis justify each other around the loop, through the latch's entries.
Both are well founded on the run: each fact used at a point held at an earlier point of the same run.

**The check.**  `f₁ := withPhis f f'` and `AddFresh.addOkB f f₁` (the inserted phis), `lostOk` (the scope: every lost statement has one
result and is of the classes of `LicmHoist.classOk` or `pureCls`), `aliasesOkSt f₁ L Φ` (hop A: `f₁` is in strict SSA form, and each
entry is well formed for the classes of G1 (`LicmHoist.entryOk`: the statements `s_v`, `s_r` that define `v` and `r` are of the class, at
one type, `s_r` is `s_v` with its operands read through `L`, and `r` is in scope at `s_v`), or a target of `v`'s statement in scope there
(`stmtEntryOk`), or located at the entry of the block of the phi `v` (`AliasGen.atEnterB`); each phi's fact is well formed, `phiOk`), and
`AdceH.checkFuncS structs globals syms (mapFunc L f₁) f'` (hop B: `f'` is `mapFunc L f₁` with its dead statements and phis removed; the
removed `sym_addr`s are of the symbols `syms` the section declares).  Hop B is the whole of the "output is the input with the aliases
substituted and the lost statements removed" check, including the terminators and the operands of the phis: an extra change, an operand
replaced by another value, or two replacements of one value make `f'` differ from `mapFunc L f₁` and the pair is refused; so no
`dropDefs` is built.  A lost statement or phi no entry names is removed by hop B only if it is dead there, which `AdceH` checks.

**The proof** (`checkFunc_sound`): `f' ⊑ mapFunc L f₁` (`AdceH.checkFuncS_sound`, lifted to `Rel.eqSubV` by `FuncSim.ofEqSub`),
`mapFunc L f₁ ⊑ f₁` at `Rel.eqSubV` (`aliasSimV`, `AliasGen.aliasSimV_gen` with `client`) and `f₁ ⊑ f` (`AddFresh.addFresh_sim`, lifted),
composed by `FuncSimV.trans`; the section by `secRefinesIfH_of_funcSimV` with no condition (`H.SecRefines.ofIfTrue`).  No hypothesis on the calldata or the code: the step is
unconditional (`checkUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc foldOf)
open Fe.Sonatina.Stage3.Place.LicmHoist (classOk locate entryOk entryOkBy EntryWf EntryWfBy hoistSpec)
open Fe.Sonatina.Stage3.Place.SccpAlias (orderOf declsNodup_of_hPre tysOf fitAt_tysOf identR identR_eq aliasOp_dom)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Cfg.IntVars (IntVars)

/-! ## The values the G2c rules compute with

An operand's value that fits its declared type is `Normal`: an integer in the range of its width, or a pointer at an offset below
`2 ^ 256`.  On such values the cancellations by an immediate are the identity, for a pointer too (`ptrBin` keeps the origin of `add`
with the integer on either side, and of `sub` with the pointer first). -/

/-- A scalar that fits a type: an integer in the range of its width, or a pointer at an offset below `2 ^ 256`. -/
def Normal (v : H.Val) : Prop := (∃ bits n, v = .int bits n ∧ n < 2 ^ bits) ∨ ∃ b o, v = .ptr b o ∧ o < 2 ^ 256

theorem normal_of_fit {structs : List (String × List Ty)} {v : H.Val} {T : Ty} (h : v.fitsIn structs T = true)
    (hs : v.isScalar = true) : Normal v := by
  cases v with
  | int bits n =>
    refine .inl ⟨bits, n, rfl, ?_⟩
    cases T <;> simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
    · obtain ⟨rfl, h⟩ := h; exact h
    · obtain ⟨rfl, h⟩ := h; exact h
    · obtain ⟨rfl, h⟩ := h; exact h
  | ptr b o =>
    refine .inr ⟨b, o, rfl, ?_⟩
    cases T <;> simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
    · exact h.2
    · exact h
    · exact h
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

theorem bits_of_fit {structs : List (String × List Ty)} {v : H.Val} {T : Ty} {N : Nat} (h : v.fitsIn structs T = true)
    (hs : v.isScalar = true) (hT : scalarBits T = some N) : v.bits = N := by
  cases v with
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs
  | _ => cases T <;> simp only [scalarBits, reduceCtorEq, Option.some.injEq] at hT <;> subst hT <;>
    simp_all [H.Val.fitsIn, H.Val.bits]

theorem wrap_coe (w : Nat) (x : Int) : ((wrap w x : Nat) : Int) = x % 2 ^ w :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem wrap_eq_of {w n : Nat} {x : Int} (hn : n < 2 ^ w) (h : x % 2 ^ w = (n : Int) % 2 ^ w) : wrap w x = n := by
  have h1 := wrap_coe w x
  rw [h, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)] at h1
  exact_mod_cast h1

theorem eval_add_comm {w a b : Nat} : BinOp.eval .add w a b = BinOp.eval .add w b a := by
  simp only [BinOp.eval]
  congr 1
  omega

/-- `(n + k) - k` at a width: `n`. -/
theorem eval_add_sub {w n k : Nat} (hn : n < 2 ^ w) : BinOp.eval .sub w (BinOp.eval .add w n k) k = n := by
  simp only [BinOp.eval]
  apply wrap_eq_of hn
  rw [Int.sub_emod, wrap_coe, Int.emod_emod, ← Int.sub_emod]
  ring_nf

/-- `(n - k) + k` at a width: `n`. -/
theorem eval_sub_add {w n k : Nat} (hn : n < 2 ^ w) : BinOp.eval .add w (BinOp.eval .sub w n k) k = n := by
  simp only [BinOp.eval]
  apply wrap_eq_of hn
  rw [Int.add_emod, wrap_coe, Int.emod_emod, ← Int.add_emod]
  ring_nf

/-- `(k + n) - n` at a width: `k` wrapped. -/
theorem eval_add_sub_r {w n k : Nat} : BinOp.eval .sub w (BinOp.eval .add w k n) n = k % 2 ^ w := by
  simp only [BinOp.eval]
  apply wrap_eq_of (Nat.mod_lt _ (by positivity))
  rw [Int.sub_emod, wrap_coe, Int.emod_emod, ← Int.sub_emod]
  push_cast
  ring_nf
  rw [Int.emod_emod]

theorem pow256 : (2 : Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  norm_num

theorem binVal_ii {st : H.State} {op : BinOp} {a b x y : Nat} {Z : H.Val} (h : H.binVal st op (.int a x) (.int b y) = some Z) :
    a = b ∧ Z = .int a (op.eval a x y) := by
  unfold H.binVal at h
  by_cases hg : op.generic = true
  · simp [hg] at h
  by_cases hab : a = b
  · subst hab
    simp only [hg, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [H.Val.bits, hab] at h

theorem binVal_pi_add {st : H.State} {b o w k : Nat} {Z : H.Val} (h : H.binVal st .add (.ptr b o) (.int w k) = some Z) :
    w = 256 ∧ Z = .ptr b ((o + k) % 2 ^ 256) := by
  unfold H.binVal at h
  by_cases hw : w = 256
  · subst hw
    simp only [BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, H.ptrBin,
      Option.getD_some, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [BinOp.generic, H.Val.bits, Ne.symm hw] at h

theorem binVal_ip_add {st : H.State} {b o w k : Nat} {Z : H.Val} (h : H.binVal st .add (.int w k) (.ptr b o) = some Z) :
    w = 256 ∧ Z = .ptr b ((o + k) % 2 ^ 256) := by
  unfold H.binVal at h
  by_cases hw : w = 256
  · subst hw
    simp only [BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, H.ptrBin,
      Option.getD_some, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [BinOp.generic, H.Val.bits, hw] at h

theorem binVal_pi_sub {st : H.State} {b o w k : Nat} {Z : H.Val} (h : H.binVal st .sub (.ptr b o) (.int w k) = some Z) :
    w = 256 ∧ Z = .ptr b ((o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256) := by
  unfold H.binVal at h
  by_cases hw : w = 256
  · subst hw
    simp only [BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, H.ptrBin,
      Option.getD_some, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [BinOp.generic, H.Val.bits, Ne.symm hw] at h

theorem binVal_pp {st : H.State} {op : BinOp} {b o b' o' : Nat} {Z : H.Val}
    (h : H.binVal st op (.ptr b o) (.ptr b' o') = some Z) :
    Z = .int 256 (op.eval 256 (st.word (.ptr b o)) (st.word (.ptr b' o'))) := by
  unfold H.binVal at h
  by_cases hg : op.generic = true
  · simp [hg] at h
  · simp only [hg, H.Val.bits, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact h.symm

/-- `k` added to a normal value (either side), then subtracted: the value. -/
theorem binVal_add_sub {st : H.State} {X Y Z : H.Val} {w k : Nat} (hX : Normal X)
    (h1 : H.binVal st .add X (.int w k) = some Y ∨ H.binVal st .add (.int w k) X = some Y)
    (h2 : H.binVal st .sub Y (.int w k) = some Z) : Z = X := by
  rcases hX with ⟨bx, n, rfl, hn⟩ | ⟨b, o, rfl, ho⟩
  · have hY : bx = w ∧ Y = .int bx (BinOp.eval .add bx n k) := by
      rcases h1 with h1 | h1
      · exact binVal_ii h1
      · obtain ⟨rfl, rfl⟩ := binVal_ii h1
        exact ⟨rfl, by rw [eval_add_comm]⟩
    obtain ⟨rfl, rfl⟩ := hY
    obtain ⟨-, rfl⟩ := binVal_ii h2
    rw [eval_add_sub hn]
  · have hY : w = 256 ∧ Y = .ptr b ((o + k) % 2 ^ 256) := by
      rcases h1 with h1 | h1
      · exact binVal_pi_add h1
      · exact binVal_ip_add h1
    obtain ⟨rfl, rfl⟩ := hY
    obtain ⟨-, rfl⟩ := binVal_pi_sub h2
    congr 1
    rw [pow256] at ho ⊢
    omega

/-- `k` subtracted from a normal value, then added (either side): the value. -/
theorem binVal_sub_add {st : H.State} {X Y Z : H.Val} {w k : Nat} (hX : Normal X)
    (h1 : H.binVal st .sub X (.int w k) = some Y)
    (h2 : H.binVal st .add Y (.int w k) = some Z ∨ H.binVal st .add (.int w k) Y = some Z) : Z = X := by
  rcases hX with ⟨bx, n, rfl, hn⟩ | ⟨b, o, rfl, ho⟩
  · obtain ⟨rfl, rfl⟩ := binVal_ii h1
    rcases h2 with h2 | h2
    · obtain ⟨-, rfl⟩ := binVal_ii h2
      rw [eval_sub_add hn]
    · obtain ⟨-, rfl⟩ := binVal_ii h2
      rw [eval_add_comm, eval_sub_add hn]
  · obtain ⟨rfl, rfl⟩ := binVal_pi_sub h1
    have hZ : Z = .ptr b (((o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256 + k) % 2 ^ 256) := by
      rcases h2 with h2 | h2
      · exact (binVal_pi_add h2).2
      · exact (binVal_ip_add h2).2
    subst hZ
    congr 1
    rw [pow256] at ho ⊢
    omega

/-- `k` added to a normal value (either side), then the value subtracted: `k` at its width.  For a pointer it is the difference
    of two words at one state, whose block address cancels. -/
theorem binVal_add_sub_r {st : H.State} {X Y Z : H.Val} {w k : Nat} (hX : Normal X)
    (h1 : H.binVal st .add (.int w k) X = some Y ∨ H.binVal st .add X (.int w k) = some Y)
    (h2 : H.binVal st .sub Y X = some Z) : Z = .int w (k % 2 ^ w) := by
  rcases hX with ⟨bx, n, rfl, hn⟩ | ⟨b, o, rfl, ho⟩
  · have hY : w = bx ∧ Y = .int w (BinOp.eval .add w k n) := by
      rcases h1 with h1 | h1
      · exact binVal_ii h1
      · obtain ⟨rfl, rfl⟩ := binVal_ii h1
        exact ⟨rfl, by rw [eval_add_comm]⟩
    obtain ⟨rfl, rfl⟩ := hY
    obtain ⟨-, rfl⟩ := binVal_ii h2
    rw [eval_add_sub_r]
  · have hY : w = 256 ∧ Y = .ptr b ((o + k) % 2 ^ 256) := by
      rcases h1 with h1 | h1
      · exact binVal_ip_add h1
      · exact binVal_pi_add h1
    obtain ⟨rfl, rfl⟩ := hY
    rw [binVal_pp h2]
    congr 1
    simp only [BinOp.eval, H.State.word, H.Val.word]
    apply wrap_eq_of (Nat.mod_lt _ (by positivity))
    rw [pow256] at ho ⊢
    push_cast
    omega

/-- `x - x` of a scalar: the zero of its width. -/
theorem binVal_sub_self {st : H.State} {X Z : H.Val} (hs : X.isScalar = true) (h : H.binVal st .sub X X = some Z) :
    Z = .int X.bits 0 := by
  cases X with
  | int bx n =>
    simp [H.binVal, BinOp.generic, H.Val.bits] at h
    subst h
    simp [BinOp.eval, wrap, H.Val.bits]
  | ptr b o =>
    simp [H.binVal, BinOp.generic, H.Val.bits] at h
    subst h
    simp [BinOp.eval, wrap, H.Val.bits]
  | agg _ => simp [H.Val.isScalar] at hs
  | cref _ _ _ => simp [H.Val.isScalar] at hs

/-- A shift by zero of an integer of 256 bits in range: the integer. -/
theorem binVal_shift_zero {st : H.State} {op : BinOp} (hop : op = .shr ∨ op = .shl) {w n : Nat} {Z : H.Val}
    (hn : n < 2 ^ 256) (h : H.binVal st op (.int w 0) (.int 256 n) = some Z) : Z = .int 256 n := by
  rcases hop with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := binVal_ii h
  · simp [BinOp.eval]
  · simp only [BinOp.eval]
    simp [wrap_eq_of hn (by push_cast; rfl)]

/-! ## The G2c rules -/

theorem defInst_spec {f : HFunc} (hP : hPre f = true) {y : Nat} {i : HInst} (h : defInst f y = some i) :
    ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts = [(y, ty)] ∧ s.inst = i := by
  unfold defInst at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨blk, hbm, hf⟩ := List.exists_of_findSome?_eq_some hs
  have hd : s.dsts.map (·.1) = [y] := by simpa using List.find?_some hf
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
  obtain ⟨ty, hty⟩ := dsts_single hd
  exact ⟨blk.id, k, blk, s, ty, MemLeg.hblock?_of_mem hP hbm, hk, hty, rfl⟩

/-! ## The results of `evm_mload_bytes` are integers

`IntVars (intSrcs f) e` holds along a run: in strict SSA form a member of `intSrcs f` is defined by its `evm_mload_bytes` statement
alone, which gives an integer of 256 bits (`stepInst_mloadBytes`), and by no phi, parameter or call. -/

/-- A member of `intSrcs` is the one result of an `evm_mload_bytes` statement of `f`. -/
theorem intSrcs_mem {f : HFunc} (hP : hPre f = true) {x : Nat} (h : x ∈ intSrcs f) :
    ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty) (a l : Operand), f.block? b = some blk ∧ blk.body[k]? = some s ∧
      s.dsts = [(x, ty)] ∧ s.inst = .mloadBytes a l := by
  unfold intSrcs at h
  obtain ⟨blk, hbm, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hsm, hs⟩ := List.mem_filterMap.mp hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hsm
  split at hs
  · next x' ty a l hd hi =>
    cases hs
    exact ⟨blk.id, k, blk, s, ty, a, l, MemLeg.hblock?_of_mem hP hbm, hk, hd, hi⟩
  · cases hs

/-- A statement of `f` that defines a member of `intSrcs` is its `evm_mload_bytes`. -/
theorem intSrcs_def {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {x : Nat} (hx : x ∈ intSrcs f) (hxd : x ∈ s.dsts.map (·.1)) :
    ∃ ty a l, s.dsts = [(x, ty)] ∧ s.inst = .mloadBytes a l := by
  obtain ⟨b', k', blk', s', ty, a, l, hb', hs', hd', hi'⟩ := intSrcs_mem hP hx
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb' hs' (by simp [hd']) hb hs hxd
  exact ⟨ty, a, l, hd', hi'⟩

/-- An `evm_mload_bytes` that gives values gives one integer of 256 bits. -/
theorem stepInst_mloadBytes {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {a l : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.mloadBytes a l) = .ok vals st') : ∃ n, vals = [.int 256 n] := by
  simp only [H.stepInst] at h
  (repeat' split at h) <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem intSrcs_step {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hX : IntVars (intSrcs f) e) (hst : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : IntVars (intSrcs f) e₁ := by
  refine IntVars.intVars_bind hX (fun z hz hzX => ?_) hbv
  obtain ⟨ty, a, l, hd, hi⟩ := intSrcs_def hP hb hs hzX (List.mem_map_of_mem (List.of_mem_zip hz).1)
  cases hst with
  | ok hok =>
    rw [hi] at hok
    obtain ⟨n, rfl⟩ := stepInst_mloadBytes hok
    rw [hd] at hz
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact ⟨n, by rw [hz]⟩
  | alloca h' => rw [hi] at h'; cases h'
  | objAlloc h' => rw [hi] at h'; cases h'
  | malloc h' => rw [hi] at h'; cases h'

theorem intSrcs_call {structs : List (String × List Ty)} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {e e₁ : HEnv} {vals : List H.Val} (hX : IntVars (intSrcs f) e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : IntVars (intSrcs f) e₁ := by
  refine IntVars.intVars_bind hX (fun z hz hzX => ?_) hbv
  obtain ⟨ty, a, l, -, hi⟩ := intSrcs_def hP hb hs hzX (List.mem_map_of_mem (List.of_mem_zip hz).1)
  rw [hsi] at hi
  cases hi

theorem intSrcs_enter {structs : List (String × List Ty)} {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {e e₁ : HEnv} {prev : Option Nat} (hX : IntVars (intSrcs f) e)
    (he : H.enter structs e prev blk = some e₁) : IntVars (intSrcs f) e₁ := by
  intro x hx v hv
  have hxn : x ∉ blk.phis.map (·.dst) := fun hxp => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hxp
    obtain ⟨b', k', blk', s', ty, a, l, hb', hs', hd', -⟩ := intSrcs_mem hP hx
    exact (AliasGen.phiAt_of_hblock hb hφ).not_stmt (MemLeg.uniqueDefs_of hP)
      (MemLeg.stmtAt_of_hblock hb' hs' (by simp [hd']))
  rw [MemLeg.enter_get he x hxn] at hv
  exact hX x hx v hv

theorem intSrcs_init {structs : List (String × List Ty)} {f : HFunc} (hP : hPre f = true) {args : List H.Val} {env : HEnv}
    (hp : H.bindVals structs {} f.params args = some env) : IntVars (intSrcs f) env := by
  intro x hx v hv
  have hn : x ∉ f.params.map (·.1) := fun hxp => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hxp
    obtain ⟨b', k', blk', s', ty, a, l, hb', hs', hd', -⟩ := intSrcs_mem hP hx
    exact (MemLeg.stmtAt_of_hblock hb' hs' (by simp [hd'])).not_param (MemLeg.uniqueDefs_of hP) hp' rfl
  rw [(DefinedH.bindVals_get hp).1 x hn] at hv
  simp at hv

/-- R-const and a value compared with itself: `m` folds (`ImmFold.foldOf`, immediates only), or compares one value with itself
    (`BranchPrune.selfOf`: one word at one state).  `ds` are the results of the statement. -/
def constOf (ds : List (Nat × Ty)) (m : HInst) : Option Operand :=
  ((foldOf ⟨ds, m⟩).or (BranchPrune.selfOf ⟨ds, m⟩)).map fun p => .imm p.2.1 p.2.2

/-- The operands the G2c rules say the statement `s` equals, its operands read through `L` (`S`, what they read of the function). -/
def ruleTargets (S : Scope) (L : List (Nat × Operand)) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (aliasOp L)
  [constOf s.dsts m, (identR S.ty L s).map (·.2), cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

/-- `ruleTargets` of `f`, read with `tysOf`, `defInst` and `intSrcs`. -/
theorem ruleTargets_of (f : HFunc) (L : List (Nat × Operand)) (s : HStmt) : ruleTargets (Scope.of f) L s =
    [constOf s.dsts (s.inst.mapOps (aliasOp L)), (identR (tysOf f) L s).map (·.2),
      cancelOf (tysOf f) (defInst f) (s.inst.mapOps (aliasOp L)), subSelfOf (tysOf f) (defInst f) (s.inst.mapOps (aliasOp L)),
      shiftZeroOf (tysOf f) (intSrcs f) (s.inst.mapOps (aliasOp L))] := by
  simp only [ruleTargets, Scope.ty_of, Scope.inst_of, Scope.ints_of]

/-- `s` is a `pureOne` statement that a G2c rule says equals `t`. -/
def ruleOk (S : Scope) (L : List (Nat × Operand)) (s : HStmt) (t : Operand) : Bool :=
  pureOne s.inst && decide (some t ∈ ruleTargets S L s)

/-- The entry `w ↦ t` is a G2c rule at the statement of `f` that defines `w` alone, and the value of `t`, if it is one, is in scope
    there (`S`, what the rules read of `f`, `Scope.of f`). -/
def ruleEntryOk (S : Scope) (_f : HFunc) (L : List (Nat × Operand)) (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => decide (s.dsts.map (·.1) = [w]) && ruleOk S L s t && Steps.useOk S.defs S.dom b k t
  | none => false

/-- What `ruleEntryOk` says of an entry. -/
def RuleWf (f : HFunc) (L : List (Nat × Operand)) (w : Nat) (t : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts = [(w, ty)] ∧
    ruleOk (Scope.of f) L s t = true ∧ ∀ x, t = .var x → DomAt f.skel f.dom b k x

theorem ruleWf_of {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {w : Nat} {t : Operand}
    (h : ruleEntryOk (Scope.of f) f L w t = true) : RuleWf f L w t := by
  unfold ruleEntryOk at h
  cases hdm : (Scope.of f).stmtDefs.find? w with
  | none => simp [hdm] at h
  | some p =>
    obtain ⟨b, k, s⟩ := p
    simp only [hdm, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hok⟩, hu⟩ := h
    obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
    obtain ⟨ty, hty⟩ := dsts_single hd
    exact ⟨b, k, blk, s, ty, hbId ▸ MemLeg.hblock?_of_mem hP hbm, hs, hty, hok, fun x hx => by
      subst hx
      exact Steps.useOk_sound (DefinedH.hPre_ids hP) hu⟩

/-! ## The rules G3 adds, and the one judgement of an entry

An entry `w ↦ t` at the statement that defines `w`, and the operand an inserted phi takes from a predecessor, are each the value of a
`pureCls` instruction (the statement's, or the phi's instruction translated to the predecessor, `transOp`), its operands read through
`L`.  `targetOk` decides it, once for both: a G2c rule (`ruleTargets`), a rule G3 adds (`moreTargets`: `sub x 0`, a cast round trip),
a representative whose instruction is the same (`repOk`: as it is, or its own operands read through `L`), or a phi whose fact is the
same instruction (`Φ`, the phis' facts, `PhiFacts` along a run). -/

/-- `t` is the value of the `pureCls` instruction `i` (of result type `ty`), its operands read through `L`: a G2c rule, a rule G3
    adds, a representative, or a phi of `Φ` whose instruction read through `L` is `i`'s.  `S` is what the rules read of `f`, bound by
    the caller once per function. -/
def targetOk (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (ty : Ty) (i : HInst) (t : Operand)
    (S : Scope := Scope.of f) : Bool :=
  pureCls i && (decide (some t ∈ ruleTargets S L ⟨[(0, ty)], i⟩) ||
    decide (some t ∈ moreTargets S (i.mapOps (aliasOp L))) ||
    match t with
    | .var r => repOk S L ty (i.mapOps (aliasOp L)) r ||
        Φ.any fun p => p.1 == r && decide (p.2.mapOps (aliasOp L) = i.mapOps (aliasOp L))
    | .imm _ _ => false)

/-- The entry `w ↦ t` is a target of the statement of `f` that defines `w` alone, in scope there (`S`, `Scope.of f`). -/
def stmtEntryOk (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => match s.dsts with
    | [(w', ty)] => w' == w && targetOk f L Φ ty s.inst t S && Steps.useOk S.defs S.dom b k t
    | _ => false
  | none => false

/-- What `stmtEntryOk` says of an entry. -/
def StmtWf (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts = [(w, ty)] ∧
    targetOk f L Φ ty s.inst t = true ∧ ∀ x, t = .var x → DomAt f.skel f.dom b k x

theorem stmtWf_of {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {Φ : List (Nat × HInst)} {w : Nat} {t : Operand}
    (h : stmtEntryOk (Scope.of f) f L Φ w t = true) : StmtWf f L Φ w t := by
  unfold stmtEntryOk at h
  cases hdm : (Scope.of f).stmtDefs.find? w with
  | none => simp [hdm] at h
  | some p =>
    obtain ⟨b, k, s⟩ := p
    simp only [hdm] at h
    obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
    split at h
    · rename_i w' ty hd
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hok⟩, hu⟩ := h
      exact ⟨b, k, blk, s, ty, hbId ▸ MemLeg.hblock?_of_mem hP hbm, hs, hd, hok, fun x hx => by
        subst hx
        exact Steps.useOk_sound (DefinedH.hPre_ids hP) hu⟩
    · cases h

/-! ## The phis' facts (G3)

A phi `ψ` of a block `Q` that the pass inserts in place of an instruction `i` (`v = bitcast φ i1` with `φ` a phi of `Q`, replaced by a
phi of the folded operands) holds, wherever it is in scope, the value of `i` at the run's state: on entering `Q` from `p`, `enter` binds
`ψ` to its operand from `p` and each phi of `Q` to its own, all read at the end of `p`, so `i` after the entry is `i` with each phi of
`Q` read as its operand from `p` (`transOp`) before it; the check asks that operand of `ψ` to be a target of that translated
instruction at the end of `p` (`phiOk`).  `ψ`'s operand from a latch may be `ψ` itself, read through `ψ`'s own fact at the latch's end,
which held earlier in the run. -/

/-- `(x, i)` is a phi's fact as a check: `x` is a phi `ψ` of a block `Q`, `i` is `pureCls` with its operands in scope at `Q`'s entry,
    and for each block that lists `Q`, each operand of `ψ` from it is a target of `i` translated to it (`S`, `Scope.of f`). -/
def phiOk (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Bool :=
  f.blocks.any fun b => b.phis.any fun ψ => ψ.dst == x && pureCls i && i.ops.all (Steps.useOk S.defs S.dom b.id 0) &&
    f.blocks.all fun pb => !pb.term.succs.contains b.id ||
      ψ.incoming.all fun q => q.2 != pb.id || targetOk f L Φ ψ.ty (i.mapOps (transOp b pb.id)) q.1 S

/-- What `phiOk` says of a fact. -/
def PhiWf (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Prop :=
  ∃ (Q : Nat) (blk : HBlock) (ψ : Phi), f.block? Q = some blk ∧ ψ ∈ blk.phis ∧ ψ.dst = x ∧ pureCls i = true ∧
    (∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom Q 0 y) ∧
    ∀ q ∈ ψ.incoming, (∃ pblk, f.block? q.2 = some pblk ∧ Q ∈ pblk.term.succs) →
      targetOk f L Φ ψ.ty (i.mapOps (transOp blk q.2)) q.1 = true

theorem phiWf_of {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {Φ : List (Nat × HInst)} {x : Nat} {i : HInst}
    (h : phiOk (Scope.of f) f L Φ x i = true) : PhiWf f L Φ x i := by
  unfold phiOk at h
  obtain ⟨b, hbm, h⟩ := List.any_eq_true.mp h
  obtain ⟨ψ, hψ, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdst, hp⟩, hops⟩, hall⟩ := h
  refine ⟨b.id, b, ψ, MemLeg.hblock?_of_mem hP hbm, hψ, hdst, hp, fun y hy => Steps.useOk_sound (DefinedH.hPre_ids hP) (hops _ hy),
    fun q hq ⟨pblk, hpb, hsucc⟩ => ?_⟩
  have hpm : pblk ∈ f.blocks := List.mem_of_find?_eq_some hpb
  have hid : pblk.id = q.2 := by simpa using List.find?_some hpb
  have hpp := hall pblk hpm
  have hc : pblk.term.succs.contains b.id = true := by simp [hsucc]
  rw [hc, Bool.not_true, Bool.false_or, List.all_eq_true] at hpp
  have hq' := hpp q hq
  rw [hid, bne_self_eq_false, Bool.false_or] at hq'
  exact hq'

/-! ## The inference -/

/-- `ruleTargets` using a precomputed `NatMap` for `L` (`ruleTargetsM_eq`). -/
def ruleTargetsM (S : Scope) (LM : NatMap Operand) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (ImmFold.aliasOpM LM)
  [constOf s.dsts m, (identRM S.ty LM s).map (·.2), cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

theorem ruleTargetsM_eq (S : Scope) (L : List (Nat × Operand)) (s : HStmt) :
    ruleTargetsM S (.ofList L) s = ruleTargets S L s := by
  simp only [ruleTargetsM, ruleTargets, identRM_eq, ImmFold.aliasOpM_eq]

/-- `targetOk` using a precomputed `NatMap` for `L` (`targetOkM_eq`). -/
def targetOkM (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst)) (ty : Ty) (i : HInst) (t : Operand) : Bool :=
  if !pureCls i then false
  else
    let m := i.mapOps (ImmFold.aliasOpM LM)
    decide (some t ∈ ruleTargetsM S LM ⟨[(0, ty)], i⟩) ||
      decide (some t ∈ moreTargets S m) ||
      match t with
      | .var r => repOkM S LM ty m r ||
          Φ.any fun p => p.1 == r && decide (p.2.mapOps (ImmFold.aliasOpM LM) = m)
      | .imm _ _ => false

theorem targetOkM_eq (f : HFunc) (S : Scope) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (ty : Ty) (i : HInst) (t : Operand) :
    targetOkM S (.ofList L) Φ ty i t = targetOk f L Φ ty i t S := by
  unfold targetOkM targetOk
  cases hp : pureCls i <;> simp [hp, ruleTargetsM_eq, repOkM_eq, ImmFold.aliasOpM_eq]

/-- `stmtEntryOk` using a precomputed `NatMap` for `L` (`stmtEntryOkM_eq`). -/
def stmtEntryOkM (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => match s.dsts with
    | [(w', ty)] => w' == w && targetOkM S LM Φ ty s.inst t && Steps.useOk S.defs S.dom b k t
    | _ => false
  | none => false

theorem stmtEntryOkM_eq (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) :
    stmtEntryOkM S (.ofList L) Φ w t = stmtEntryOk S f L Φ w t := by
  unfold stmtEntryOkM stmtEntryOk
  cases S.stmtDefs.find? w with
  | none => rfl
  | some p =>
    obtain ⟨b, k, s⟩ := p
    dsimp only
    cases s.dsts with
    | nil => rfl
    | cons d ds =>
      cases ds with
      | cons _ _ => rfl
      | nil => simp only [targetOkM_eq f]

/-- The entries for the lost operands of the lost statements: a statement `s_w` of `f` that has an entry `w ↦ r` and the statement
    `s_r` that defines `r` of the same shape, agreeing on the other operands, are one instruction, so each lost operand of `s_w` is read
    in `s_r` as the operand there.  The statements are visited from the last to the first, the blocks from the last of the reverse
    postorder, so an entry added for an operand is used for the statement that defines it. -/
def propagate (f : HFunc) (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let S := Licm.stmtsOf f
  (orderOf f).reverse.foldl (fun L b => b.body.reverse.foldl (fun L sw => match sw.dsts with
    | [(w, _)] => match L.lookup w with
      | some (.var r) => match S.find? r with
        | some (_, sv) =>
          if decide (shape sw.inst = shape sv.inst) && agreeOps lost L sw.inst.ops sv.inst.ops then
            L ++ pairEntries lost sw.inst.ops sv.inst.ops
          else L
        | none => L
      | _ => L
    | _ => L) L) L

/-- The first operand a G2c rule gives the statement `s` at `(b, k)`, its operands read through `L`, in scope there (`S`, what the
    rules read of the function). -/
def ruleTarget (S : Scope) (L : List (Nat × Operand)) (b k : Nat) (s : HStmt) : Option Operand :=
  if pureOne s.inst then (ruleTargets S L s).findSome? fun o => o.filter (Steps.useOk S.defs S.dom b k ·) else none

/-- A representative of the `pureCls` statement `s` at `(b, k)`: a statement of `f` (its blocks `O` in the order of `orderOf`) that `f'`
    keeps, of one result of `s`'s type, whose instruction is `s`'s read through `L`, in scope there. -/
def sameTarget (O : List HBlock) (S : Scope) (lost : NatMap Unit) (L : List (Nat × Operand)) (b k : Nat) (s : HStmt) :
    Option Operand :=
  match s.dsts with
  | [(w, ty)] =>
    if !pureCls s.inst then none else
    let m := s.inst.mapOps (aliasOp L)
    O.findSome? fun b' => b'.body.findSome? fun sr => match sr.dsts with
      | [(r, ty')] =>
        if r != w && decide (ty' = ty) && (lost.find? r).isNone && decide (sr.inst = m) && Steps.useOk S.defs S.dom b k (.var r) then
          some (.var r)
        else none
      | _ => none
  | _ => none

/-- The first operand a rule G3 adds gives the statement `s` at `(b, k)`, its operands read through `L`, in scope there. -/
def moreTarget (S : Scope) (L : List (Nat × Operand)) (b k : Nat) (s : HStmt) : Option Operand :=
  if pureOne s.inst then (moreTargets S (s.inst.mapOps (aliasOp L))).findSome? fun o => o.filter (Steps.useOk S.defs S.dom b k ·)
  else none

/-- The entries of the lost phis and of the lost statements of one result that have none, in the order of `orderOf`: for a phi,
    another phi of its block it is congruent to (`AliasGen.atEnterB`); for a statement, the first operand a G2c rule or a rule G3 adds
    gives, else a representative (a statement whose uses are all lost: `v1634 = sub v2145 1`, read only by
    `v1635 = sub v1634 v2407`). -/
def fill (f : HFunc) (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let S := Scope.of f
  let O := orderOf f
  O.foldl (fun L b =>
    let L := b.phis.foldl (fun L φ =>
      if (lost.find? φ.dst).isNone || (L.lookup φ.dst).isSome then L
      else match b.phis.find? fun ψ => ψ.dst != φ.dst && (lost.find? ψ.dst).isNone && AliasGen.atEnterB f S.defs S.dom L φ.dst (.var ψ.dst) with
        | some ψ => L ++ [(φ.dst, .var ψ.dst)]
        | none => L) L
    b.body.zipIdx.foldl (fun L q => match q.1.dsts with
      | [(w, _)] =>
        if (lost.find? w).isNone || (L.lookup w).isSome then L
        else match ruleTarget S L b.id q.2 q.1 <|> moreTarget S L b.id q.2 q.1 <|> sameTarget O S lost L b.id q.2 q.1 with
          | some t => L ++ [(w, t)]
          | none => L
      | _ => L) L) L

/-- The aliases of a pair: each lost value of `f` that `f'` reads in its place (or that a lost statement reads), with the operand, then
    the lost statements a G2c rule gives an operand. -/
def aliasesOf (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostOf f f'
  fill f lost (firstEntries (propagate f lost (useEntries f f')))

/-- `ruleTargets` with frame-invariant EVM read operand canonicalization (`fiSubstOp`). -/
def ruleTargetsFI (S : Scope) (L : List (Nat × Operand)) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (fiSubstOp S L s.inst.ops)
  [constOf s.dsts m, (identR S.ty [] ⟨s.dsts, m⟩).map (·.2),
   cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

/-- `ruleTargetsFI` using a precomputed `NatMap` for `L`. -/
def ruleTargetsFIM (S : Scope) (LM : NatMap Operand) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (fiSubstOpM S LM s.inst.ops)
  [constOf s.dsts m, (identRM S.ty .empty ⟨s.dsts, m⟩).map (·.2),
   cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

theorem ruleTargetsFIM_eq (S : Scope) (L : List (Nat × Operand)) (s : HStmt) :
    ruleTargetsFIM S (.ofList L) s = ruleTargetsFI S L s := by
  have hf : fiSubstOpM S (.ofList L) s.inst.ops = fiSubstOp S L s.inst.ops :=
    funext (fiSubstOpM_eq S L s.inst.ops)
  have he : (NatMap.empty : NatMap Operand) = NatMap.ofList [] := rfl
  simp only [ruleTargetsFIM, ruleTargetsFI, hf, he, identRM_eq]

/-- `ruleTarget` using a precomputed `NatMap` for `L`. -/
def ruleTargetM (S : Scope) (LM : NatMap Operand) (b k : Nat) (s : HStmt) : Option Operand :=
  if pureOne s.inst then (ruleTargetsFIM S LM s).findSome? fun o => o.filter (Steps.useOk S.defs S.dom b k ·) else none

/-- Map-backed `fill` reusing `S`, `O`, `bm`, `pm`, and `LM`, plus opcode-bucketed kept `pureOrFrameInv` statements. -/
def fillWith (_f : HFunc) (S : Scope) (O : List HBlock) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi))
    (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let buckets : NatMap (List (Nat × Ty × HInst)) :=
    O.foldr (fun b m => b.body.foldr (fun sr m => match sr.dsts with
      | [(r, ty)] =>
        if (lost.find? r).isNone && pureOrFrameInv sr.inst then
          let tag := instTag sr.inst
          m.insert tag ((r, ty, sr.inst) :: (m.find? tag).getD [])
        else m
      | _ => m) m) .empty
  let LM0 : NatMap Operand := .ofList L
  let (_, revExtra) := O.foldl (fun (LM, extra) b =>
    let (LM, extra) := b.phis.foldl (fun (LM, extra) φ =>
      if (lost.find? φ.dst).isNone || (LM.find? φ.dst).isSome then (LM, extra)
      else match b.phis.find? fun ψ => ψ.dst != φ.dst && (lost.find? ψ.dst).isNone &&
          AliasGen.atEnterBM bm pm S.defs S.dom LM φ.dst (.var ψ.dst) with
        | some ψ => (LM.insert φ.dst (.var ψ.dst), (φ.dst, .var ψ.dst) :: extra)
        | none => (LM, extra)) (LM, extra)
    b.body.zipIdx.foldl (fun (LM, extra) q => match q.1.dsts with
      | [(w, _)] =>
        if (lost.find? w).isNone || (LM.find? w).isSome then (LM, extra)
        else match ruleTargetM S LM b.id q.2 q.1 <|> moreTargetM S LM b.id q.2 q.1 <|>
            sameTargetM buckets S LM b.id q.2 q.1 with
          | some t => (LM.insert w t, (w, t) :: extra)
          | none => (LM, extra)
      | _ => (LM, extra)) (LM, extra)) (LM0, [])
  L ++ revExtra.reverse

/-- `aliasesOf` reusing precomputed `S`, `bm`, `pm`, and `D'` (the defs of `f'`). -/
def aliasesOfWith (S : Scope) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi)) (D' : NatMap Unit) (f f' : HFunc) :
    List (Nat × Operand) :=
  let lost : NatMap Unit :=
    .ofList (f.blocks.flatMap fun b =>
      b.phis.filterMap (fun φ => if (D'.find? φ.dst).isNone then some (φ.dst, ()) else none) ++
      b.body.flatMap fun s => s.dsts.filterMap fun d => if (D'.find? d.1).isNone then some (d.1, ()) else none)
  let ue := (f.blocks.zip f'.blocks).flatMap fun p =>
    let phiM' : NatMap Phi := if p.1.phis.isEmpty then .empty else .ofListBy (·.dst) p.2.phis
    p.1.phis.flatMap (fun φ => match phiM'.find? φ.dst with
      | some φ' => pairEntries lost (φ.incoming.map (·.1)) (φ'.incoming.map (·.1))
      | none => []) ++
    (stmtPairs p.1.body p.2.body).flatMap (fun q => pairEntries lost q.1.inst.ops q.2.inst.ops) ++
    pairEntries lost p.1.term.ops p.2.term.ops
  let O := orderOf f
  fillWith f S O bm pm lost (firstEntries (propagateWith S O lost (firstEntries ue)))

/-! ## The entries -/

/-- `phiOk` using precomputed `pm` and `LM` (`phiOk_of_phiOkM`). -/
def phiOkM (S : Scope) (f : HFunc) (pm : NatMap (HBlock × Phi)) (LM : NatMap Operand)
    (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Bool :=
  match pm.find? x with
  | none => false
  | some (b, ψ) =>
    ψ.dst == x && pureCls i && i.ops.all (Steps.useOk S.defs S.dom b.id 0) &&
      f.blocks.all fun pb => !pb.term.succs.contains b.id ||
        ψ.incoming.all fun q => q.2 != pb.id || targetOkM S LM Φ ψ.ty (i.mapOps (transOp b pb.id)) q.1

theorem phiOk_of_phiOkM {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    {x : Nat} {i : HInst}
    (h : phiOkM (Scope.of f) f (AliasGen.phiMap f) (.ofList L) Φ x i = true) :
    phiOk (Scope.of f) f L Φ x i = true := by
  unfold phiOkM at h
  cases hpm : (AliasGen.phiMap f).find? x with
  | none => rw [hpm] at h; cases h
  | some p =>
    obtain ⟨b, ψ⟩ := p
    rw [hpm] at h
    obtain ⟨hbm, hψ, -⟩ := AliasGen.phiMap_mem hpm
    refine List.any_eq_true.mpr ⟨b, hbm, List.any_eq_true.mpr ⟨ψ, hψ, ?_⟩⟩
    simpa only [targetOkM_eq f] using h

/-- Map-backed `aliasesOkSt` reusing precomputed `S`, `bm`, and `pm` (`gvnWf_of_aliasesOkStM`). -/
def aliasesOkStM (S : Scope) (f : HFunc) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi))
    (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Bool :=
  let LM : NatMap Operand := .ofList L
  hPreWith S.skel S.dom && L.all (fun p => (match p.2 with
    | .var r => LicmHoist.entryOkM S.stmtDefs S.defs S.dom S.tys LM p.1 r
    | .imm .. => false) || stmtEntryOkM S LM Φ p.1 p.2 || AliasGen.atEnterBM bm pm S.defs S.dom LM p.1 p.2) &&
    Φ.all fun p => phiOkM S f pm LM Φ p.1 p.2

/-- The aliases `L` of `f`, with the phis' facts `Φ`: `f` is in strict SSA form; each entry is `v ↦ var r` well formed for the classes
    of G1 (`LicmHoist.entryOk`), or a target of the statement that defines `v` (`stmtEntryOk`), or located at the entry of a block
    one of whose phis is `v` (`AliasGen.atEnterB`); and each fact is well formed (`phiOk`). -/
def aliasesOkSt (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Bool :=
  aliasesOkStM (Scope.of f) f f.blockMap (AliasGen.phiMap f) L Φ

/-- What `aliasesOkSt` says of each entry and each fact. -/
def GvnWf (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Prop :=
  (∀ w o, L.lookup w = some o →
    (∃ r, o = .var r ∧ EntryWf f L w r) ∨ StmtWf f L Φ w o ∨ ∃ ba, AliasGen.AtEnter f L ba w o) ∧
  ∀ x i, (x, i) ∈ Φ → PhiWf f L Φ x i

theorem gvnWf_of_aliasesOkStM {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    (h : aliasesOkStM (Scope.of f) f f.blockMap (AliasGen.phiMap f) L Φ = true) :
    hPre f = true ∧ GvnWf f L Φ := by
  simp only [aliasesOkStM, Bool.and_eq_true, List.all_eq_true] at h
  have hP : hPre f = true := by simpa [Scope.of, DomScope.hPreWith_of] using h.1.1
  obtain ⟨⟨-, hL⟩, hΦ⟩ := h
  refine ⟨hP, fun w o hl => ?_, fun x i hxi => phiWf_of hP (phiOk_of_phiOkM (hΦ (x, i) hxi))⟩
  have hw := hL (w, o) (Steps.mem_of_lookup hl)
  simp only [Bool.or_eq_true] at hw
  rcases hw with (hw | hw) | hw
  · cases o with
    | imm bits n => cases hw
    | var r =>
      dsimp only at hw
      rw [LicmHoist.entryOkM_eq] at hw
      exact .inl ⟨r, rfl, LicmHoist.entryWf_of_entryOk hP hw⟩
  · rw [stmtEntryOkM_eq (Scope.of f) f L Φ w o] at hw
    exact .inr (.inl (stmtWf_of hP hw))
  · exact .inr (.inr (AliasGen.atEnter_of_BM hP hw))

theorem gvnWf_of_aliasesOkSt {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)} (h : aliasesOkSt f L Φ = true) :
    hPre f = true ∧ GvnWf f L Φ :=
  gvnWf_of_aliasesOkStM h

/-- Each entry is located at the definition of its value or at the entry of the block one of whose phis it is. -/
theorem GvnWf.mix {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)} (hW : GvnWf f L Φ) :
    AliasGen.LocatedMix f L := fun w o hl => by
  rcases hW.1 w o hl with ⟨r, rfl, hE⟩ | ⟨b, k, blk, s, ty, hb, hs, hd, -, hdom⟩ | hE
  · exact .inl (LicmHoist.EntryWfBy.defLocated hE)
  · exact .inl ⟨b, k, blk, s, hb, hs, by simp [hd], hdom⟩
  · exact .inr hE

/-! ## The aliases, a client of `AliasGen` at `Rel.eqSubV` -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}

/-- What the G2c rules read at a statement whose instruction, read through the aliases, is `m`: the values of the variables `m` names
    that `f` defines by a `pureOne` statement are that statement's `pureVal` at the run's state. -/
def DefVals (c : H.Ctx) (f : HFunc) (m : HInst) (e : HEnv) (st : H.State) : Prop :=
  ∀ y i, Operand.var y ∈ m.ops → defInst f y = some i → pureOne i = true → ∃ Y, e[y]? = some Y ∧ pureVal c e st i = some Y

/-- The value of a declared variable is normal. -/
theorem normal_var {e : HEnv} (hfit : FoldRules.FitAt (tysOf f) c.structs e) {x : Nat} (hx : (tysOf f x).isSome = true)
    {X : H.Val} (hX : e[x]? = some X) (hs : X.isScalar = true) : Normal X := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hx
  exact normal_of_fit (hfit x T X hT hX) hs

theorem const_val {ds : List (Nat × Ty)} {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : constOf ds m = some t) (hm : H.stepInst c I e st m = .ok vals st') : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  cases hf : foldOf ⟨ds, m⟩ with
  | some q =>
    rw [hf, Option.some_or] at hp
    cases hp
    exact ⟨_, (ImmFold.stepInst_fold (s := ⟨ds, m⟩) hf hm).1, rfl⟩
  | none =>
    rw [hf, Option.none_or] at hp
    obtain ⟨op, x, hsi, hw, hn⟩ := BranchPrune.selfOf_inst hp
    simp only at hsi
    subst hsi
    obtain ⟨X, Y, hX, hY, hv⟩ := RangeH.stepInst_cmp hm
    rw [hX] at hY
    obtain rfl := Option.some.inj hY
    refine ⟨_, hv, ?_⟩
    rw [BranchPrune.cmpEval_self, hw, hn]
    rfl

theorem evalOp_imm {e : HEnv} {w k : Nat} {B : H.Val} (h : H.evalOp e (.imm w k) = some B) : B = .int w k := by
  simp only [H.evalOp, Option.some.injEq] at h
  exact h.symm

/-- The value of a definition `add x k` or `add k x` (an immediate `k`): `binVal` of `x`'s value, a scalar, and `k`. -/
theorem addOf_val {e : HEnv} {st : H.State} {i : HInst} {w k : Nat} {t : Operand} (ha : addOf (tysOf f) i w k = some t) {Y : H.Val}
    (hv : pureVal c e st i = some Y) :
    pureOne i = true ∧ ∃ x X, t = .var x ∧ (tysOf f x).isSome = true ∧ e[x]? = some X ∧ X.isScalar = true ∧
      (H.binVal st .add X (.int w k) = some Y ∨ H.binVal st .add (.int w k) X = some Y) := by
  unfold addOf at ha
  split at ha
  · rename_i x w' k'
    split at ha
    · rename_i hc
      obtain ⟨rfl, rfl, hx⟩ := hc
      cases ha
      obtain ⟨X, B, hX, hXs, hB, hbin⟩ := pureVal_bin hv
      rw [evalOp_imm hB] at hbin
      exact ⟨rfl, x, X, rfl, hx, hX, hXs, .inl hbin⟩
    · cases ha
  · rename_i w' k' x
    split at ha
    · rename_i hc
      obtain ⟨rfl, rfl, hx⟩ := hc
      cases ha
      obtain ⟨B, X, hB, -, hX, hbin⟩ := pureVal_bin hv
      rw [evalOp_imm hB] at hbin
      have hXs : X.isScalar = true := by
        cases X <;> simp_all [H.binVal, H.Val.isScalar, BinOp.generic, H.Val.bits]
      exact ⟨rfl, x, X, rfl, hx, hX, hXs, .inr hbin⟩
    · cases ha
  · cases ha

/-- The value of a definition `sub x k` (an immediate `k`): `binVal` of `x`'s value, a scalar, and `k`. -/
theorem subOf_val {e : HEnv} {st : H.State} {i : HInst} {w k : Nat} {t : Operand} (ha : subOf (tysOf f) i w k = some t) {Y : H.Val}
    (hv : pureVal c e st i = some Y) :
    pureOne i = true ∧ ∃ x X, t = .var x ∧ (tysOf f x).isSome = true ∧ e[x]? = some X ∧ X.isScalar = true ∧
      H.binVal st .sub X (.int w k) = some Y := by
  unfold subOf at ha
  split at ha
  · rename_i x w' k'
    split at ha
    · rename_i hc
      obtain ⟨rfl, rfl, hx⟩ := hc
      cases ha
      obtain ⟨X, B, hX, hXs, hB, hbin⟩ := pureVal_bin hv
      rw [evalOp_imm hB] at hbin
      exact ⟨rfl, x, X, rfl, hx, hX, hXs, hbin⟩
    · cases ha
  · cases ha

theorem pureOne_of_addOf {i : HInst} {w k : Nat} {t : Operand} (ha : addOf (tysOf f) i w k = some t) : pureOne i = true := by
  unfold addOf at ha
  split at ha <;> first | rfl | cases ha

theorem pureOne_of_subOf {i : HInst} {w k : Nat} {t : Operand} (ha : subOf (tysOf f) i w k = some t) : pureOne i = true := by
  unfold subOf at ha
  split at ha <;> first | rfl | cases ha

/-- c1: a cancellation by an immediate gives the value of the operand it names. -/
theorem cancel_val {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : cancelOf (tysOf f) (defInst f) m = some t) (hm : H.stepInst c I e st m = .ok vals st') (hD : DefVals c f m e st)
    (hfit : FoldRules.FitAt (tysOf f) c.structs e) : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  unfold cancelOf at h
  split at h
  · rename_i y w k
    obtain ⟨i, hi, ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Y', B, Z, hY', -, hB, -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
    rw [evalOp_imm hB] at hZ
    obtain ⟨Y, hY, hv⟩ := hD y i (by simp [HInst.ops, Inst.args]) hi (pureOne_of_addOf ha)
    obtain ⟨-, x, X, rfl, hx, hX, hXs, hbin⟩ := addOf_val ha hv
    obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
    exact ⟨X, by rw [binVal_add_sub (normal_var hfit hx hX hXs) hbin hZ], hX⟩
  · rename_i y w k
    obtain ⟨i, hi, ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Y', B, Z, hY', -, hB, -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
    rw [evalOp_imm hB] at hZ
    obtain ⟨Y, hY, hv⟩ := hD y i (by simp [HInst.ops, Inst.args]) hi (pureOne_of_subOf ha)
    obtain ⟨-, x, X, rfl, hx, hX, hXs, hbin⟩ := subOf_val ha hv
    obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
    exact ⟨X, by rw [binVal_sub_add (normal_var hfit hx hX hXs) hbin (.inl hZ)], hX⟩
  · rename_i w k y
    obtain ⟨i, hi, ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨B, Y', Z, hB, -, hY', -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
    rw [evalOp_imm hB] at hZ
    obtain ⟨Y, hY, hv⟩ := hD y i (by simp [HInst.ops, Inst.args]) hi (pureOne_of_subOf ha)
    obtain ⟨-, x, X, rfl, hx, hX, hXs, hbin⟩ := subOf_val ha hv
    obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
    exact ⟨X, by rw [binVal_sub_add (normal_var hfit hx hX hXs) hbin (.inr hZ)], hX⟩
  · cases h

theorem pureOne_of_addBackOf {i : HInst} {x : Nat} {t : Operand} (ha : addBackOf (tysOf f) i x = some t) : pureOne i = true := by
  unfold addBackOf at ha
  split at ha <;> first | rfl | cases ha

/-- c2 and c3s: `sub y x` with `y = add k x` or `add x k` gives `k`, `sub x x` the zero of `x`'s width. -/
theorem subSelf_val {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : subSelfOf (tysOf f) (defInst f) m = some t) (hm : H.stepInst c I e st m = .ok vals st') (hD : DefVals c f m e st)
    (hfit : FoldRules.FitAt (tysOf f) c.structs e) : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  unfold subSelfOf at h
  split at h
  · rename_i y x
    obtain ⟨Y', X, Z, hY', -, hX, hXs, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
    split at h
    · rename_i hyx
      subst hyx
      obtain ⟨N, hN, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨T, hT, hTN⟩ := Option.bind_eq_some_iff.mp hN
      obtain rfl : Y' = X := Option.some.inj (hY'.symm.trans hX)
      rw [binVal_sub_self hXs hZ, bits_of_fit (hfit y T Y' hT hX) hXs hTN]
      exact ⟨_, rfl, rfl⟩
    · obtain ⟨i, hi, ha⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Y, hY, hv⟩ := hD y i (by simp [HInst.ops, Inst.args]) hi (pureOne_of_addBackOf ha)
      obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
      unfold addBackOf at ha
      split at ha
      · rename_i w k x'
        split at ha
        · rename_i hc
          obtain ⟨rfl, hx⟩ := hc
          cases ha
          obtain ⟨B, X', hB, -, hX', hbin⟩ := pureVal_bin hv
          rw [evalOp_imm hB] at hbin
          obtain rfl : X' = X := Option.some.inj (hX'.symm.trans hX)
          exact ⟨_, by rw [binVal_add_sub_r (normal_var hfit hx hX hXs) (.inl hbin) hZ], rfl⟩
        · cases ha
      · rename_i x' w k
        split at ha
        · rename_i hc
          obtain ⟨rfl, hx⟩ := hc
          cases ha
          obtain ⟨X', B, hX', -, hB, hbin⟩ := pureVal_bin hv
          rw [evalOp_imm hB] at hbin
          obtain rfl : X' = X := Option.some.inj (hX'.symm.trans hX)
          exact ⟨_, by rw [binVal_add_sub_r (normal_var hfit hx hX hXs) (.inr hbin) hZ], rfl⟩
        · cases ha
      · cases ha
  · cases h

/-- c4s: a shift by zero of an integer of `X` (an `IntVars` set) gives the integer. -/
theorem shift_val {X : List Nat} {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : shiftZeroOf (tysOf f) X m = some t) (hm : H.stepInst c I e st m = .ok vals st') (hX : IntVars X e)
    (hfit : FoldRules.FitAt (tysOf f) c.structs e) : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  have key : ∀ op w x, (op = .shr ∨ op = .shl) → m = .base (.bin op (.imm w 0) (.var x)) →
      (X.contains x && (tysOf f x).isSome) = true → t = .var x → ∃ v, vals = [v] ∧ H.evalOp e t = some v := by
    intro op w x hop hme hc ht
    subst hme ht
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨A, V, Z, hA, -, hV, hVs, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
    rw [evalOp_imm hA] at hZ
    obtain ⟨n, rfl⟩ := hX x hc.1 V hV
    have hn : n < 2 ^ 256 := by
      rcases normal_var hfit hc.2 hV hVs with ⟨bits, n', he, hn'⟩ | ⟨b, o, he, -⟩
      · cases he; exact hn'
      · cases he
    exact ⟨_, by rw [binVal_shift_zero hop hn hZ], hV⟩
  unfold shiftZeroOf at h
  split at h
  · rename_i w x
    split at h
    · rename_i hc; cases h; exact key .shr w x (.inl rfl) rfl hc rfl
    · cases h
  · rename_i w x
    split at h
    · rename_i hc; cases h; exact key .shl w x (.inr rfl) rfl hc rfl
    · cases h
  · cases h

/-- c4z: `sub x 0` gives `x`'s value: an integer of its width, or a pointer (`sub` with the pointer first keeps its origin, at an
    offset below `2 ^ 256`). -/
theorem subZero_val {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : subZeroOf (tysOf f) m = some t) (hm : H.stepInst c I e st m = .ok vals st')
    (hfit : FoldRules.FitAt (tysOf f) c.structs e) : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  unfold subZeroOf at h
  split at h
  · rename_i x w
    split at h
    · rename_i hx
      cases h
      obtain ⟨X, B, Z, hX, hXs, hB, -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
      rw [evalOp_imm hB] at hZ
      refine ⟨Z, rfl, ?_⟩
      have hXZ : X = Z := by
        rcases normal_var hfit hx hX hXs with ⟨bits, n, rfl, hn⟩ | ⟨b, o, rfl, ho⟩
        · obtain ⟨rfl, rfl⟩ := binVal_ii hZ
          simp [BinOp.eval, wrap_eq_of hn]
        · obtain ⟨-, rfl⟩ := binVal_pi_sub hZ
          rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ho]
      rw [← hXZ]
      exact hX
    · cases h
  · cases h

/-- What `castBackOf` reads: the cast, the definition of its operand, and the declared type. -/
theorem castBackOf_spec {m : HInst} {t : Operand} (h : castBackOf (tysOf f) (defInst f) m = some t) :
    ∃ op₂ y N op₁ x W, m = .base (.cast op₂ (.var y) (.int N)) ∧ (op₂ = .trunc ∨ op₂ = .bitcast) ∧ N < 256 ∧
      defInst f y = some (.base (.cast op₁ (.var x) (.int W))) ∧ (op₁ = .zext ∨ op₁ = .bitcast) ∧ N ≤ W ∧
      tysOf f x = some (.int N) ∧ t = .var x := by
  unfold castBackOf at h
  split at h
  all_goals first
    | (rename_i y N
       split at h
       · split at h
         all_goals first
           | (rename_i x W hd
              split at h
              · rename_i hc
                cases h
                first
                  | exact ⟨_, y, N, _, x, W, rfl, .inl rfl, by assumption, hd, .inl rfl, hc.1, hc.2, rfl⟩
                  | exact ⟨_, y, N, _, x, W, rfl, .inl rfl, by assumption, hd, .inr rfl, hc.1, hc.2, rfl⟩
                  | exact ⟨_, y, N, _, x, W, rfl, .inr rfl, by assumption, hd, .inl rfl, hc.1, hc.2, rfl⟩
                  | exact ⟨_, y, N, _, x, W, rfl, .inr rfl, by assumption, hd, .inr rfl, hc.1, hc.2, rfl⟩
              · cases h)
           | cases h
       · cases h)
    | cases h

/-- The value of an integer cast to `iW` of an integer: the integer wrapped to `W` bits. -/
theorem castVal_int {st : H.State} {op : CastOp} (hop : op = .zext ∨ op = .bitcast ∨ op = .trunc) {N n W : Nat} {V : H.Val}
    (h : H.castVal st op (.int N n) (.int W) = some V) : V = .int W (wrap W n) := by
  rcases hop with rfl | rfl | rfl <;>
  · unfold H.castVal at h
    split at h
    · cases h
    · simp only [CastOp.eval, H.State.word, H.Val.word, Ty.bits, Option.some.injEq] at h
      exact h.symm

/-- c6: the round trip gives `x`'s value: declared `iN` below 256 bits, `x` is an integer of `N` bits, which a cast to `iW`, `N ≤ W`,
    keeps, and the cast back gives. -/
theorem castBack_val {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : castBackOf (tysOf f) (defInst f) m = some t) (hm : H.stepInst c I e st m = .ok vals st') (hD : DefVals c f m e st)
    (hfit : FoldRules.FitAt (tysOf f) c.structs e) : ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  obtain ⟨op₂, y, N, op₁, x, W, rfl, hop₂, hN, hdy, hop₁, hNW, hx, rfl⟩ := castBackOf_spec h
  obtain ⟨Y, V, hY, -, hV, rfl, -⟩ := FoldRules.stepInst_cast_ok.mp hm
  obtain ⟨Y', hY', hv⟩ := hD y _ (by simp [HInst.ops, Inst.args]) hdy rfl
  obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
  obtain ⟨X, Y₁, hX, -, hY₁, hvals, -⟩ := FoldRules.stepInst_cast_ok.mp (stepInst_of_pureVal (I := I) (by rfl) hv)
  obtain rfl : Y' = Y₁ := List.singleton_inj.mp hvals
  obtain ⟨n, rfl, hn⟩ := FoldRules.fit_int (hfit x _ X hx hX) (by omega)
  have hnW : n < 2 ^ W := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hNW)
  obtain rfl := castVal_int (hop₁.elim .inl fun h => .inr (.inl h)) hY₁
  rw [FoldRules.wrap_of_lt hnW] at hV
  obtain rfl := castVal_int (hop₂.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)) hV
  rw [FoldRules.wrap_of_lt hn]
  exact ⟨_, rfl, hX⟩

/-- `H.binVal` for `.and` is commutative. -/
theorem binVal_and_comm (st : H.State) (X Y : H.Val) :
    H.binVal st .and X Y = H.binVal st .and Y X := by
  cases X with
  | int bx ax =>
    cases Y with
    | int by_ ay =>
      by_cases h : bx = by_
      · subst h; simp [H.binVal, BinOp.generic, BinOp.eval, H.Val.bits, Nat.and_comm]
      · have h' : by_ ≠ bx := Ne.symm h
        simp [H.binVal, BinOp.generic, H.Val.bits, h, h']
    | ptr b o =>
      by_cases h : bx = 256
      · subst h; simp [H.binVal, H.ptrBin, BinOp.generic, BinOp.eval, H.Val.bits, Nat.and_comm]
      · have h' : 256 ≠ bx := Ne.symm h
        simp [H.binVal, BinOp.generic, H.Val.bits, h, h']
    | agg _ => simp [H.binVal, BinOp.generic, H.Val.bits]
    | cref _ _ _ => simp [H.binVal, BinOp.generic, H.Val.bits]
  | ptr b o =>
    cases Y with
    | int by_ ay =>
      by_cases h : 256 = by_
      · subst h; simp [H.binVal, H.ptrBin, BinOp.generic, BinOp.eval, H.Val.bits, Nat.and_comm]
      · have h' : by_ ≠ 256 := Ne.symm h
        simp [H.binVal, BinOp.generic, H.Val.bits, h, h']
    | ptr b' o' => simp [H.binVal, BinOp.generic, BinOp.eval, H.Val.bits, Nat.and_comm]
    | agg _ => simp [H.binVal, BinOp.generic, H.Val.bits]
    | cref _ _ _ => simp [H.binVal, BinOp.generic, H.Val.bits]
  | agg _ => cases Y <;> simp [H.binVal, BinOp.generic, H.Val.bits]
  | cref _ _ _ => cases Y <;> simp [H.binVal, BinOp.generic, H.Val.bits]

/-- What `andMaskOf` reads: an outer `and` of `y` with `k₂`, `y` defined by an inner `and` with `k₁` at the same width `w`,
    with `k₁ < 2 ^ w`, `k₂ < 2 ^ w`, and `k₁ &&& k₂ = k₁`. -/
theorem andMaskOf_spec {m : HInst} {t : Operand} (h : andMaskOf (defInst f) m = some t) :
    ∃ y w k₁ k₂ a,
      (m = .base (.bin .and (.var y) (.imm w k₂)) ∨ m = .base (.bin .and (.imm w k₂) (.var y))) ∧
      (defInst f y = some (.base (.bin .and a (.imm w k₁))) ∨ defInst f y = some (.base (.bin .and (.imm w k₁) a))) ∧
      k₁ < 2 ^ w ∧ k₂ < 2 ^ w ∧ (k₁ &&& k₂) = k₁ ∧ t = .var y := by
  have inner : ∀ {y w k₂},
      (match defInst f y with
        | some (.base (.bin .and _ (.imm w' k₁))) | some (.base (.bin .and (.imm w' k₁) _)) =>
          if w' = w ∧ k₁ < 2 ^ w ∧ k₂ < 2 ^ w ∧ (k₁ &&& k₂) = k₁ then some (.var y) else none
        | _ => none) = some t →
      ∃ k₁ a,
        (defInst f y = some (.base (.bin .and a (.imm w k₁))) ∨ defInst f y = some (.base (.bin .and (.imm w k₁) a))) ∧
        k₁ < 2 ^ w ∧ k₂ < 2 ^ w ∧ (k₁ &&& k₂) = k₁ ∧ t = .var y := by
    intro y w k₂ hm
    cases hd : defInst f y with
    | none => simp [hd] at hm
    | some ins =>
      rw [hd] at hm
      cases ins with
      | base bi =>
        cases bi with
        | bin op a b =>
          cases op <;> try (simp at hm)
          cases b with
          | imm w' k₁ =>
            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hm
            obtain ⟨⟨rfl, hk1, hk2, hmk⟩, rfl⟩ := hm
            exact ⟨k₁, a, .inl rfl, hk1, hk2, hmk, rfl⟩
          | var _ =>
            cases a with
            | imm w' k₁ =>
              simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hm
              obtain ⟨⟨rfl, hk1, hk2, hmk⟩, rfl⟩ := hm
              exact ⟨k₁, _, .inr rfl, hk1, hk2, hmk, rfl⟩
            | var _ => simp at hm
        | _ => simp at hm
      | _ => simp at hm
  unfold andMaskOf at h
  cases m with
  | base bi =>
    cases bi with
    | bin op a b =>
      cases op <;> try (simp at h)
      cases a with
      | var y =>
        cases b with
        | imm w k₂ =>
          obtain ⟨k₁, a', hd, hk1, hk2, hmk, rfl⟩ := inner h
          exact ⟨y, w, k₁, k₂, a', .inl rfl, hd, hk1, hk2, hmk, rfl⟩
        | var _ => simp at h
      | imm w k₂ =>
        cases b with
        | var y =>
          obtain ⟨k₁, a', hd, hk1, hk2, hmk, rfl⟩ := inner h
          exact ⟨y, w, k₁, k₂, a', .inr rfl, hd, hk1, hk2, hmk, rfl⟩
        | imm _ _ => simp at h
    | _ => simp at h
  | _ => simp at h

/-- Applying an `and` with `k₂` after an `and` with `k₁` when `k₁ &&& k₂ = k₁` returns the same value. -/
theorem binVal_and_mask {st : H.State} {w k₁ k₂ : Nat} {A Y Z : H.Val}
    (hk1 : k₁ < 2 ^ w) (hk2 : k₂ < 2 ^ w) (hm : (k₁ &&& k₂) = k₁)
    (h1 : H.binVal st .and A (.int w k₁) = some Y)
    (h2 : H.binVal st .and Y (.int w k₂) = some Z) : Z = Y := by
  have hint : ∀ a : Nat,
      BinOp.eval .and w (BinOp.eval .and w a k₁) k₂ = BinOp.eval .and w a k₁ := fun a => by
    simp only [BinOp.eval, Nat.and_assoc, hm]
  cases A with
  | int bits a =>
    simp only [H.binVal, BinOp.generic, H.Val.bits, Bool.false_or, bne_iff_ne, ne_eq,
      Option.ite_none_left_eq_some, Option.some.injEq] at h1
    obtain ⟨hbits, rfl⟩ := h1
    have hw : bits = w := Classical.byContradiction hbits
    subst hw
    simp only [H.binVal, BinOp.generic, H.Val.bits, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h2
    rw [← h2, hint]
  | ptr b o =>
    simp only [H.binVal, BinOp.generic, H.Val.bits, Bool.false_or, bne_iff_ne, ne_eq,
      Option.ite_none_left_eq_some] at h1
    obtain ⟨hbits, h1⟩ := h1
    have hw : w = 256 := (Classical.byContradiction hbits).symm
    subst hw
    by_cases hmax : k₁ = 2 ^ 256 - 1
    · have hmax2 : k₂ = 2 ^ 256 - 1 := by
        have h' := hm
        rw [hmax, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk2] at h'
        exact h'
      simp only [H.ptrBin, hmax, ↓reduceIte, Option.getD_some, Option.some.injEq] at h1
      subst h1
      simp only [H.binVal, BinOp.generic, H.Val.bits, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, H.ptrBin, hmax2, Option.getD_some, Option.some.injEq] at h2
      exact h2.symm
    · simp only [H.ptrBin, hmax, ↓reduceIte, Option.getD_none, Option.some.injEq] at h1
      subst h1
      simp only [H.binVal, BinOp.generic, H.Val.bits, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at h2
      rw [← h2, hint]
  | agg _ => simp [H.binVal, BinOp.generic] at h1
  | cref _ _ _ => simp [H.binVal, BinOp.generic] at h1

/-- Redundant bitmask: `and y k₂` (or `and k₂ y`) where `y = and _ k₁` (or `and k₁ _`) and `k₁ &&& k₂ = k₁` gives `y`'s value. -/
theorem andMask_val {m : HInst} {t : Operand} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (h : andMaskOf (defInst f) m = some t) (hm : H.stepInst c I e st m = .ok vals st') (hD : DefVals c f m e st) :
    ∃ x, vals = [x] ∧ H.evalOp e t = some x := by
  obtain ⟨y, w, k₁, k₂, a, hm_eq, hdy_eq, hk1, hk2, hmask, rfl⟩ := andMaskOf_spec h
  have houter : ∃ Y Z, H.evalOp e (.var y) = some Y ∧ H.binVal st .and Y (.int w k₂) = some Z ∧ vals = [Z] := by
    rcases hm_eq with rfl | rfl
    · obtain ⟨Y, K, Z, hY, -, hK, -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
      rw [evalOp_imm hK] at hZ
      exact ⟨Y, Z, hY, hZ, rfl⟩
    · obtain ⟨K, Y, Z, hK, -, hY, -, hZ, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hm
      rw [evalOp_imm hK, binVal_and_comm] at hZ
      exact ⟨Y, Z, hY, hZ, rfl⟩
  obtain ⟨Y, Z, hY, hZ, rfl⟩ := houter
  have hy_mem : Operand.var y ∈ m.ops := by
    rcases hm_eq with rfl | rfl <;> simp [HInst.ops, Inst.args]
  have hinner : ∃ A, H.binVal st .and A (.int w k₁) = some Y := by
    rcases hdy_eq with hdy | hdy
    · obtain ⟨Y', hY', hv⟩ := hD y _ hy_mem hdy rfl
      obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
      obtain ⟨A, K, Y₁, -, -, hK, -, hY₁, hvals, -⟩ := FoldRules.stepInst_bin_ok.mp (stepInst_of_pureVal (I := I) (by rfl) hv)
      obtain rfl : Y' = Y₁ := List.singleton_inj.mp hvals
      rw [evalOp_imm hK] at hY₁
      exact ⟨A, hY₁⟩
    · obtain ⟨Y', hY', hv⟩ := hD y _ hy_mem hdy rfl
      obtain rfl : Y' = Y := Option.some.inj (hY'.symm.trans hY)
      obtain ⟨K, A, Y₁, hK, -, -, -, hY₁, hvals, -⟩ := FoldRules.stepInst_bin_ok.mp (stepInst_of_pureVal (I := I) (by rfl) hv)
      obtain rfl : Y' = Y₁ := List.singleton_inj.mp hvals
      rw [evalOp_imm hK, binVal_and_comm] at hY₁
      exact ⟨A, hY₁⟩
  obtain ⟨A, hA⟩ := hinner
  have hZY : Z = Y := binVal_and_mask hk1 hk2 hmask hA hZ
  exact ⟨Z, rfl, hZY ▸ hY⟩

/-- What is in scope at the entry of `b` and is no phi of `b` is in scope at the end of each reachable predecessor: a parameter, or
    defined in a strict ancestor of `b`, which dominates the predecessor. -/
theorem domAt_pred_end (hP : hPre f = true) {b p x : Nat} {blk pb : HBlock} (hb : f.block? b = some blk)
    (hpb : f.block? p = some pb) (hpr : (f.dom.reach.find? p).isSome = true) (hedge : Steps.Edge f.skel p b)
    (hx : DomAt f.skel f.dom b 0 x) (hn : x ∉ blk.phis.map (·.dst)) : DomAt f.skel f.dom p pb.body.length x := by
  have hbs : f.skel.block? b = some blk.skel := by rw [DefinedH.skel_block?, hb]; rfl
  rcases hx with hpar | ⟨bl', hbl', hphi | ⟨j, hj, -⟩⟩ | ⟨d, hne, hanc, hdef⟩
  · exact .inl hpar
  · obtain rfl : bl' = blk.skel := Option.some.inj (hbl'.symm.trans hbs)
    exact absurd (by simpa [H.HBlock.skel] using hphi) hn
  · exact absurd hj (Nat.not_lt_zero _)
  · exact MemLeg.domAt_end hpb ((Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc).resolve_left hne) hdef

/-- The facts of the statements of the ancestors of `p` give those at `p`'s end. -/
theorem defBlk_point {S : DefSpec c} (hP : hPre f = true) {e : HEnv} {st : H.State} {p : Nat} {pblk : HBlock}
    (hd : DefBlk S f e st (some p)) : DefPoint S f p pblk.body.length e st := by
  intro ba ka bk s hbl hs hsupp t ht hdom
  have hanc : f.dom.Anc ba p := by
    rcases (DefinedH.domAt_stmt (MemLeg.uniqueDefs_of hP) (MemLeg.stmtAt_of_hblock hbl hs ht)).mp hdom with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h]; exact .refl
    · exact h
  exact hd p rfl ba ka bk s hbl hs hsupp hanc t ht

/-- Entering a block from `p`, an operand reads after the entry what its translation (`transOp`) reads before. -/
theorem evalOp_transOp {structs : List (String × List Ty)} {e e₁ : HEnv} {p : Nat} {blk : HBlock}
    (he : H.enter structs e (some p) blk = some e₁) (hnd : (blk.phis.map (·.dst)).Nodup) (o : Operand) :
    H.evalOp e (transOp blk p o) = H.evalOp e₁ o := by
  obtain ⟨vals, hpv, hbv⟩ : ∃ vals, phiVals e (some p) blk.phis = some vals ∧
      H.bindVals structs e (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = some e₁ := by
    rw [enter_phiVals] at he
    rcases hvs : phiVals e (some p) blk.phis with _ | vals
    · rw [hvs] at he; cases he
    · rw [hvs] at he; exact ⟨vals, rfl, he⟩
  cases o with
  | imm _ _ => rfl
  | var y =>
    rcases hf : blk.phis.find? (·.dst == y) with _ | φ
    · have hn : transOp blk p (.var y) = .var y := by simp only [transOp, hf]
      rw [hn]
      refine (MemLeg.enter_get he y fun hm => ?_).symm
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
      have := List.find?_eq_none.mp hf φ hφ
      simp at this
    · have hφ := List.mem_of_find?_eq_some hf
      have hy : φ.dst = y := by simpa using List.find?_some hf
      obtain ⟨w, hw, -, hget⟩ := MemLeg.enter_phis_get blk.phis vals e e₁ hpv hbv hnd φ hφ
      unfold phiVal at hw
      rcases hfq : φ.incoming.find? (·.2 == p) with _ | q
      · simp only [hfq, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hw
      · simp only [hfq, Option.bind_eq_bind, Option.bind_some] at hw
        have hn : transOp blk p (.var y) = q.1 := by simp only [transOp, hf, hfq, Option.map_some, Option.getD_some]
        rw [hn, hw, ← hy]
        exact hget.symm

/-- `pureVal` after entering a block from `p` is `pureVal` before it of the instruction translated to `p`. -/
theorem pureVal_trans {structs : List (String × List Ty)} {e e₁ : HEnv} {p : Nat} {blk : HBlock}
    (he : H.enter structs e (some p) blk = some e₁) (hnd : (blk.phis.map (·.dst)).Nodup) (st : H.State) (i : HInst) :
    pureVal c e₁ st i = pureVal c e st (i.mapOps (transOp blk p)) := by
  unfold pureVal
  rw [Cfg.stepInst_mapOps c default st (transOp blk p) (e₁ := e) (e₂ := e₁) i fun o _ => evalOp_transOp he hnd o]

/-- The phis' facts at the point before statement `k` of block `b`: each phi of `Φ` in scope there holds the value its instruction
    gives at `e` and `st`, when it gives one. -/
def PhiFacts (c : H.Ctx) (Φ : List (Nat × HInst)) (f : HFunc) (b k : Nat) (e : HEnv) (st : H.State) : Prop :=
  ∀ x i, (x, i) ∈ Φ → DomAt f.skel f.dom b k x → ∀ w, pureVal c e st i = some w → e[x]? = some w

/-- On entering a block from `prev` (before its phis): the phis' facts at the end of `prev`. -/
def PhiBlk (c : H.Ctx) (Φ : List (Nat × HInst)) (f : HFunc) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ pblk, f.block? p = some pblk → PhiFacts c Φ f p pblk.body.length e st

/-- **The one judgement's obligation**, at any point of a run: where the aliases, the pure definitions, the phis' facts, `EnvFits` and
    `IntVars (intSrcs f)` hold, an instruction whose variables are in scope gives the value of each of its targets in scope.  Each kind
    of target reads the instruction through the aliases (`AliasPoint`, the aliases of variables in scope being in scope,
    `LocatedMix.target`): a G2c rule or a rule G3 adds is an equality of values on it; a representative holds the value of its own
    instruction (`DefPoint`), read through the aliases where it is used (its variables are in scope there: they were where it was
    defined); a phi of `Φ` holds that of its instruction (`PhiFacts`), whose variables are in scope where the phi is. -/
theorem target_val (hP : hPre f = true) (hN : AliasGen.LocatedMix f L) (hΦ : ∀ x i, (x, i) ∈ Φ → PhiWf f L Φ x i)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv}
    {st : H.State} (hα : AliasPoint f L b k e) (hd : DefPoint (pureSpec c) f b k e st) (hφ : PhiFacts c Φ f b k e st)
    (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e) {i : HInst}
    (hops : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b k y) {ty : Ty} {t : Operand}
    (ht : targetOk f L Φ ty i t = true) (htd : ∀ x, t = .var x → DomAt f.skel f.dom b k x) {w : H.Val}
    (hw : pureVal c e st i = some w) : H.evalOp e t = some w := by
  have hU := MemLeg.uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hread : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      ∀ o ∈ j.ops, H.evalOp e (aliasOp L o) = H.evalOp e o := fun j hj o ho =>
    AliasGen.aliasOp_agree hα (fun u hu => hj u (hu ▸ ho)) fun u x hu hl => hN.target hP hl hb hr (hj u (hu ▸ ho))
  have hval : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      pureVal c e st (j.mapOps (aliasOp L)) = pureVal c e st j := fun j hj => by
    unfold pureVal
    rw [Cfg.stepInst_mapOps c default st (aliasOp L) j (hread j hj)]
  simp only [targetOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hp, ht⟩ := ht
  have hiw : H.stepInst c default e st i = .ok [w] st := stepInst_of_pureVal hp hw
  have hm : H.stepInst c default e st (i.mapOps (aliasOp L)) = .ok [w] st := by
    rw [Cfg.stepInst_mapOps c default st (aliasOp L) i (hread i hops)]
    exact hiw
  have hmops : ∀ y, Operand.var y ∈ (i.mapOps (aliasOp L)).ops → DomAt f.skel f.dom b k y := by
    intro y hy
    rw [RenameDef.ops_mapOps] at hy
    obtain ⟨a, ha, hu⟩ := List.mem_map.mp hy
    cases a with
    | imm _ _ => simp [aliasOp] at hu
    | var x =>
      cases hl : L.lookup x with
      | none =>
        simp only [aliasOp, hl, Option.getD_none, Operand.var.injEq] at hu
        subst hu
        exact hops x ha
      | some o =>
        simp only [aliasOp, hl, Option.getD_some] at hu
        subst hu
        exact hN.target hP hl hb hr (hops x ha)
  have hD : DefVals c f (i.mapOps (aliasOp L)) e st := fun y j hy hj hpj => by
    obtain ⟨by', ky, blky, sy, tyy, hby, hsy, hdy, rfl⟩ := defInst_spec hP hj
    have hsupp : (pureSpec c).supp sy = true := by simp [pureSpec, pureSupp, hdy, hpj]
    obtain ⟨-, Y, hY, hv⟩ := hd by' ky blky sy hby hsy hsupp y (by simp [hdy]) (hmops y hy)
    exact ⟨Y, hY, hv⟩
  have hft := fitAt_tysOf hfit
  have one : ∀ {x : H.Val}, [w] = [x] → H.evalOp e t = some x → H.evalOp e t = some w := fun h hx => by
    rw [List.singleton_inj.mp h]; exact hx
  rcases ht with (hrule | hmore) | hvar
  · simp only [ruleTargets_of, List.mem_cons, List.not_mem_nil, or_false] at hrule
    rcases hrule with h | h | h | h | h
    · obtain ⟨x, hx, hxe⟩ := const_val h.symm hm; exact one hx hxe
    · obtain ⟨⟨v', o⟩, hid, he⟩ := Option.map_eq_some_iff.mp h.symm
      obtain rfl : o = t := he
      obtain ⟨t', op, a, a', hse, hrec⟩ := identR_eq hid
      simp only [HStmt.mk.injEq] at hse
      obtain ⟨-, rfl⟩ := hse
      have ha : a ∈ (HInst.base (.bin op a a')).ops := by simp [HInst.ops, Inst.args]
      have ha' : a' ∈ (HInst.base (.bin op a a')).ops := by simp [HInst.ops, Inst.args]
      obtain ⟨x, hx, hxe⟩ := FoldRules.hid_identity (ds := [(0, ty)]) hft (hread _ hops a ha) (hread _ hops a' ha') hrec
        (.ok hiw)
      exact one hx hxe
    · obtain ⟨x, hx, hxe⟩ := cancel_val h.symm hm hD hft; exact one hx hxe
    · obtain ⟨x, hx, hxe⟩ := subSelf_val h.symm hm hD hft; exact one hx hxe
    · obtain ⟨x, hx, hxe⟩ := shift_val h.symm hm hX hft; exact one hx hxe
  · simp only [moreTargets_of, List.mem_cons, List.not_mem_nil, or_false] at hmore
    rcases hmore with h | h | h
    · obtain ⟨x, hx, hxe⟩ := subZero_val h.symm hm hft; exact one hx hxe
    · obtain ⟨x, hx, hxe⟩ := castBack_val h.symm hm hD hft; exact one hx hxe
    · obtain ⟨x, hx, hxe⟩ := andMask_val h.symm hm hD; exact one hx hxe
  · have hwm : pureVal c e st (i.mapOps (aliasOp L)) = some w := by rw [hval i hops]; exact hw
    cases t with
    | imm _ _ => simp at hvar
    | var r =>
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvar
      rcases hvar with hrep | ⟨⟨x, ix⟩, hmem, rfl, hix⟩
      · unfold repOk at hrep
        rw [Bool.and_eq_true, Scope.inst_of] at hrep
        replace hrep := hrep.2
        split at hrep
        · rename_i ir hdef
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrep
          obtain ⟨hpr, hrep⟩ := hrep
          obtain ⟨br, kr, blkr, sr, tyr, hbr, hsr, hdr, rfl⟩ := defInst_spec hP hdef
          have hsupp : (pureSpec c).supp sr = true := pureSupp_of hdr hpr
          obtain ⟨hopd, Y, hY, hv⟩ := hd br kr blkr sr hbr hsr hsupp r (by simp [hdr]) (htd r rfl)
          have hv' : pureVal c e st sr.inst = some Y := hv
          have hSr := MemLeg.stmtAt_of_hblock hbr hsr (by simp [hdr] : r ∈ sr.dsts.map (·.1))
          have hrops : ∀ y, Operand.var y ∈ sr.inst.ops → DomAt f.skel f.dom b k y := fun y hy =>
            AliasGen.domAt_after hU hroot hre hSr (htd r rfl) (.inr (hopd _ hy y rfl))
          have hsame : pureVal c e st sr.inst = pureVal c e st (i.mapOps (aliasOp L)) := by
            rcases hrep with h | h
            · rw [h]
            · rw [← h, hval _ hrops]
          rw [hsame, hwm] at hv'
          obtain rfl := Option.some.inj hv'
          exact hY
        · cases hrep
      · obtain ⟨Q, bq, ψ, hbq, hψ, hx, -, hvars, -⟩ := hΦ x ix hmem
        have hPx : DefinedH.PhiAt f.skel Q x := hx ▸ AliasGen.phiAt_of_hblock hbq hψ
        have hxops : ∀ y, Operand.var y ∈ ix.ops → DomAt f.skel f.dom b k y := fun y hy =>
          AliasGen.domAt_after_entry hU hroot hre hPx (htd x rfl) (hvars y hy)
        refine hφ x ix hmem (htd x rfl) w ?_
        rw [← hval _ hxops, hix, hwm]

/-- The phis' facts through a statement or a call (from `st` to a later `st'`): no statement defines a phi, nor a variable of a
    phi's instruction where the phi is in scope (those are in scope there), and the values do not change with the state. -/
theorem phiFacts_succ (hP : hPre f = true) (hΦ : ∀ x i, (x, i) ∈ Φ → PhiWf f L Φ x i) {structs : List (String × List Ty)}
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hφ : PhiFacts c Φ f b k e st)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st') (hbv : H.bindVals structs e s.dsts vals = some e₁) :
    PhiFacts c Φ f b (k + 1) e₁ st' := by
  intro x i hxi hdom w hw
  obtain ⟨Q, bq, ψ, hbq, hψ, hx, hpi, hvars, -⟩ := hΦ x i hxi
  have hU := MemLeg.uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [DefinedH.skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hPx : DefinedH.PhiAt f.skel Q x := hx ▸ AliasGen.phiAt_of_hblock hbq hψ
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hxn : x ∉ s.dsts.map (·.1) := fun h => hPx.not_stmt hU (MemLeg.stmtAt_of_hblock hb hs h)
  have hdk : DomAt f.skel f.dom b k x := (DefinedH.domAt_succ hbs hss hdom).resolve_right hxn
  have hag : ∀ y, Operand.var y ∈ i.ops → e₁[y]? = e[y]? := fun y hy => hframe y fun hym =>
    DefinedH.Before.irrefl ((DefinedH.domAt_stmt hU (MemLeg.stmtAt_of_hblock hb hs hym)).mp
      (AliasGen.domAt_after_entry hU hroot hre hPx hdk (hvars y hy)))
  rw [pureVal_agree hag, pureVal_stab hpi hV hext] at hw
  rw [hframe x hxn]
  exact hφ x i hxi hdk w hw

/-- The variables of an instruction translated to the predecessor `p` of `Q` are in scope at `p`'s end: the operands of `Q`'s phis
    from `p` (strict SSA), and the variables in scope at `Q`'s entry that are no phi of `Q`. -/
theorem trans_ops_domAt (hP : hPre f = true) {structs : List (String × List Ty)} {e e₁ : HEnv} {Q p : Nat} {blk pb : HBlock}
    (hb : f.block? Q = some blk) (hr : (f.dom.reach.find? Q).isSome = true) (hpb : f.block? p = some pb)
    (hpr : (f.dom.reach.find? p).isSome = true) (hedge : Steps.Edge f.skel p Q)
    (he : H.enter structs e (some p) blk = some e₁) (hnd : (blk.phis.map (·.dst)).Nodup) {i : HInst}
    (hvars : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom Q 0 y) :
    ∀ u, Operand.var u ∈ (i.mapOps (transOp blk p)).ops → DomAt f.skel f.dom p pb.body.length u := by
  intro u hu
  rw [RenameDef.ops_mapOps] at hu
  obtain ⟨o, ho, hou⟩ := List.mem_map.mp hu
  cases o with
  | imm _ _ => simp [transOp] at hou
  | var y =>
    rcases hf : blk.phis.find? (·.dst == y) with _ | φ
    · have hn : transOp blk p (.var y) = .var y := by simp only [transOp, hf]
      rw [hn] at hou
      cases hou
      refine domAt_pred_end hP hb hpb hpr hedge (hvars u ho) fun hm => ?_
      obtain ⟨φ, hφ, hφu⟩ := List.mem_map.mp hm
      have := List.find?_eq_none.mp hf φ hφ
      simp [hφu] at this
    · have hφ := List.mem_of_find?_eq_some hf
      obtain ⟨vals, hpv, hbv⟩ : ∃ vals, phiVals e (some p) blk.phis = some vals ∧
          H.bindVals structs e (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = some e₁ := by
        rw [enter_phiVals] at he
        rcases hvs : phiVals e (some p) blk.phis with _ | vals
        · rw [hvs] at he; cases he
        · rw [hvs] at he; exact ⟨vals, rfl, he⟩
      obtain ⟨w, hw, -, -⟩ := MemLeg.enter_phis_get blk.phis vals e e₁ hpv hbv hnd φ hφ
      unfold phiVal at hw
      rcases hfq : φ.incoming.find? (·.2 == p) with _ | q
      · simp only [hfq, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hw
      · have hn : transOp blk p (.var y) = q.1 := by simp only [transOp, hf, hfq, Option.map_some, Option.getD_some]
        rw [hn] at hou
        have hq2 : q.2 = p := by simpa using List.find?_some hfq
        have := AliasGen.phi_op_domAt hP hb hr hφ (List.mem_of_find?_eq_some hfq) (hq2 ▸ hpb) (hq2 ▸ hpr) hou
        rwa [hq2] at this

/-- **The phis' facts entering a block.**  Entering `Q` from `p`, the phi `ψ` of a fact `(ψ, i)` takes its operand `a` from `p` and the
    phis of `Q` theirs, all read at `p`'s end; so `i` after the entry is `i` translated to `p` before it (`pureVal_trans`), and the check
    makes `a` a target of that instruction at `p`'s end (`target_val`, from the facts at `p`'s end: the aliases, the pure definitions,
    the phis' facts, which held there earlier in the run).  Entering another block, a phi in scope at its entry and the variables of
    its instruction are no phis of it, and the facts at the predecessor's end carry over. -/
theorem phiFacts_zero (hP : hPre f = true) (hW : GvnWf f L Φ) {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hi : DefinedH.BlockInv f c.structs env prev b) (ha : AliasGen.AliasBlk f L env prev)
    (hdb : DefBlk (pureSpec c) f env st prev) (hpb : PhiBlk c Φ f env st prev) (hfit : EnvFits c.structs f env)
    (hX : IntVars (intSrcs f) env) (he : H.enter c.structs env prev blk = some env₁) : PhiFacts c Φ f b 0 env₁ st := by
  intro x i hxi hdom w hw
  obtain ⟨Q, bq, ψ, hbq, hψ, hx, hpi, hvars, hpred⟩ := hW.2 x i hxi
  subst hx
  have hU := MemLeg.uniqueDefs_of hP
  have hr := hi.reach
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [DefinedH.skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hnd : (blk.phis.map (·.dst)).Nodup := by simpa [H.HBlock.skel] using hU.phis hmem
  have hPx := AliasGen.phiAt_of_hblock hbq hψ
  have hanc := (DefinedH.domAt_phi hU hPx).mp hdom
  obtain ⟨vals, hpv, hbv⟩ : ∃ vals, phiVals env prev blk.phis = some vals ∧
      H.bindVals c.structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁ := by
    rw [enter_phiVals] at he
    rcases hvs : phiVals env prev blk.phis with _ | vals
    · rw [hvs] at he; cases he
    · rw [hvs] at he; exact ⟨vals, rfl, he⟩
  obtain ⟨-, -, hprev⟩ := hi
  by_cases hQ : Q = b
  · subst hQ
    obtain rfl : blk = bq := Option.some.inj (hb.symm.trans hbq)
    obtain ⟨w', hw', -, hget⟩ := MemLeg.enter_phis_get blk.phis vals env env₁ hpv hbv hnd ψ hψ
    cases prev with
    | none => cases hw'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      obtain ⟨pb, hpb', hsucc⟩ := DefinedH.edge_skel.mp hedge
      obtain ⟨q, hq, rfl, hqw⟩ := AliasGen.phiVal_some hw'
      have hok := hpred q hq ⟨pb, hpb', hsucc⟩
      have hval := target_val hP hW.mix hW.2 hpb' hpr (ha q.2 rfl pb hpb') (defBlk_point (pblk := pb) hP hdb) (hpb q.2 rfl pb hpb')
        hfit hX (trans_ops_domAt hP hb hr hpb' hpr hedge he hnd hvars) hok
        (fun u hu => AliasGen.phi_op_domAt hP hb hr hψ hq hpb' hpr hu)
        (by rw [← pureVal_trans he hnd]; exact hw)
      rw [hqw] at hval
      rw [hget, hval]
  · -- `Q` strictly above `b`: what is in scope at `Q`'s entry is no phi of `b`
    have hnp : ∀ u, DomAt f.skel f.dom Q 0 u → u ∉ blk.phis.map (·.dst) := fun u hu hup =>
      hQ (Steps.DomTree.anc_antisymm hroot hre hanc ((DefinedH.domAt_phi hU ⟨blk.skel, hbs, hup⟩).mp hu))
    have hag : ∀ y, Operand.var y ∈ i.ops → env₁[y]? = env[y]? := fun y hy => MemLeg.enter_get he y (hnp y (hvars y hy))
    rw [pureVal_agree hag] at hw
    rw [MemLeg.enter_get he ψ.dst (hnp _ ((DefinedH.domAt_phi hU hPx).mpr .refl))]
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨j, hj', _⟩
      · exact absurd h hQ
      · rw [hprev] at hj'; cases hj'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      obtain ⟨pb, hpb', -⟩ := DefinedH.edge_skel.mp hedge
      have hanc' := (Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc).resolve_left hQ
      exact hpb p rfl pb hpb' ψ.dst i hxi ((DefinedH.domAt_phi hU hPx).mpr hanc') w hw

/-- A statement that gives values and defines `w`, of an entry `w ↦ t` with `StmtWf`: `t`'s value (`target_val` with the statement's
    operands, in scope by strict SSA, and `pureSpec`'s `run`). -/
theorem hid_rule (hP : hPre f = true) (hW : GvnWf f L Φ) {w : Nat} {t : Operand} (hE : StmtWf f L Φ w t)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hd : DefPoint (pureSpec c) f b k e st) (hφ : PhiFacts c Φ f b k e st) (hfit : EnvFits c.structs f e)
    (hX : IntVars (intSrcs f) e) (hst : HStep c I e st s (.ok vals st')) {j : Nat} (hj : (s.dsts[j]?).map (·.1) = some w) :
    ∃ x, vals[j]? = some x ∧ H.evalOp e t = some x := by
  obtain ⟨bw, kw, blkw, sw, ty, hbw, hsw, hdw, hok, hdom⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [hdw] at hj
  have hp : pureCls s.inst = true := by
    simp only [targetOk, Bool.and_eq_true] at hok
    exact hok.1
  have hsupp : (pureSpec c).supp s = true := pureSupp_of hdw hp
  obtain ⟨w', hw', hvals⟩ := (pureSpec c).run hsupp trivial hst
  have hw'' : pureVal c e st s.inst = some w' := hw'
  exact ⟨w', by simp [hvals], target_val hP hW.mix hW.2 hb hr hα hd hφ hfit hX
    (fun y hy => MemLeg.ops_domAt hP hb hr hs _ (by rw [← MemLeg.HInst.ops_eq_args]; exact hy) y rfl) hok hdom hw''⟩

/-- No statement defines the value of an entry located at a block entry (a phi). -/
theorem enter_not_stmt (hP : hPre f = true) {ba w : Nat} {o : Operand} (hE : AliasGen.AtEnter f L ba w o) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hw : w ∈ s.dsts.map (·.1)) :
    False := by
  obtain ⟨bl, φ, hbl, hφ, rfl, -, -⟩ := hE
  exact (AliasGen.phiAt_of_hblock hbl hφ).not_stmt (MemLeg.uniqueDefs_of hP) (MemLeg.stmtAt_of_hblock hb hs hw)

/-- A call defines no aliased id. -/
theorem hid_call (hP : hPre f = true) (hW : GvnWf f L Φ) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  rcases hW.1 v o hl with ⟨r, rfl, hE⟩ | ⟨bw, kw, blkw, sw, ty, hbw, hsw, hdw, hok, -⟩ | ⟨ba, hE⟩
  · obtain ⟨bw, kw, blkw, sw, -, -, -, -, _, hbw, hsw, hdw, hcw, -⟩ := hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    rw [hsi] at hcw
    simp [classOk] at hcw
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    simp only [targetOk, Bool.and_eq_true] at hok
    have := hok.1
    rw [hsi] at this
    simp [pureCls, pureOne, aggOne, refOne] at this
  · exact enter_not_stmt hP hE hb hs hvm

/-- The definitions of G1's statements (at every state: `hoistVal` reads none), the declared types, the definitions of the
    `pureCls` statements at the run's state, the integers of `intSrcs`, and the phis' facts, along a run: the client of the aliases at
    `SimInv.eqSubV`.  Through a statement or a call, the state-reading facts move to the new state first (`DefFacts.defPoint_stab`,
    `pureVal_stab`, with `EnvValid` of the environment before it), then past the statement. -/
def client (hP : hPre f = true) (hW : GvnWf f L Φ) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ st, DefPoint (hoistSpec c f) f b k e st) ∧ EnvFits c.structs f e ∧ DefPoint (pureSpec c) f b k e st ∧
    IntVars (intSrcs f) e ∧ PhiFacts c Φ f b k e st
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        let ⟨w, hw, hv⟩ := (hoistSpec c f).run hsupp hd.2.1 hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      intSrcs_step hP hb hs hd.2.2.2.1 hst hbv,
      phiFacts_succ hP hW.2 hb hr hs hd.2.2.2.2 hV.1 hadv hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        (LicmHoist.hoistSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      intSrcs_call hP hb hs hsi hd.2.2.2.1 hbv,
      phiFacts_succ hP hW.2 hb hr hs hd.2.2.2.2 hV.1 hadv hbv⟩
  hidStep hb hr hs hα _ hd hst hbv :=
    completes_of_idx hP hW.mix hb hr hs hbv fun w o hl _ hj => by
      rcases hW.1 w o hl with ⟨r, rfl, hE⟩ | hE | ⟨ba, hE⟩
      · exact LicmHoist.hid_entry hP (hW.mix.covered hP) hE hb hr hs hα (hd.1 _) hd.2.1 hst hj
      · exact hid_rule hP hW hE hb hr hs hα hd.2.2.1 hd.2.2.2.2 hd.2.1 hd.2.2.2.1 hst hj
      · exact (enter_not_stmt hP hE hb hs (mem_of_idx hj)).elim
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e st prev _ := (∀ st, DefBlk (hoistSpec c f) f e st prev) ∧ EnvFits c.structs f e ∧ DefBlk (pureSpec c) f e st prev ∧
    IntVars (intSrcs f) e ∧ PhiBlk c Φ f e st prev
  zero hb hi ha _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.2.1 he,
      intSrcs_enter hP hb hpb.2.2.2.1 he,
      phiFacts_zero hP hW hb hi ha hpb.2.2.1 hpb.2.2.2.2 hpb.2.1 hpb.2.2.2.1 he⟩
  edge hb _ _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2.1, DefFacts.defPoint_edge hb hd.2.2.1, hd.2.2.2.1,
    fun p hp pb hpb => by
      cases hp
      obtain rfl : pb = _ := Option.some.inj (hpb.symm.trans hb)
      exact hd.2.2.2.2⟩
  init _ hbv _ := ⟨(fun _ _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, (fun _ hp => by cases hp),
    intSrcs_init hP hbv, fun _ hp => by cases hp⟩

/-- Hop A: the uses of each aliased value replaced by its alias, at `Rel.eqSubV`. -/
theorem aliasSimV (hP : hPre f = true) (hW : GvnWf f L Φ) (c : H.Ctx) (I : ExecutionEnv) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.mix.located (hW.mix.covered hP) (client hP hW)

/-! ### Frame-invariant EVM read extension (`GvnWfFI`) -/

/-- `targetOk` extended to frame-invariant EVM reads (`frameInvOne`) and operand matching modulo
    `opEqFI` (`fiSubstOp` / `repOkFI`). -/
def targetOkFI (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (ty : Ty)
    (i : HInst) (t : Operand) (S : Scope := Scope.of f) : Bool :=
  if !pureOrFrameInv i then false
  else
    let m := i.mapOps (fiSubstOp S L i.ops)
    (pureCls i && (decide (some t ∈ ruleTargetsFI S L ⟨[(0, ty)], i⟩) ||
      decide (some t ∈ moreTargets S m))) ||
      match t with
      | .var r => repOkFI S L ty i r ||
          (pureCls i && Φ.any fun p => p.1 == r &&
            (decide (p.2.mapOps (aliasOp L) = i.mapOps (aliasOp L)) ||
             decide (p.2.mapOps (fiSubstOp S L i.ops) = m)))
      | .imm _ _ => false

def targetOkFIM (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst)) (ty : Ty)
    (i : HInst) (t : Operand) : Bool :=
  if !pureOrFrameInv i then false
  else
    let m := i.mapOps (fiSubstOpM S LM i.ops)
    (pureCls i && (decide (some t ∈ ruleTargetsFIM S LM ⟨[(0, ty)], i⟩) ||
      decide (some t ∈ moreTargets S m))) ||
      match t with
      | .var r => repOkFIM S LM ty i r ||
          (pureCls i && Φ.any fun p => p.1 == r &&
            (decide (p.2.mapOps (ImmFold.aliasOpM LM) = i.mapOps (ImmFold.aliasOpM LM)) ||
             decide (p.2.mapOps (fiSubstOpM S LM i.ops) = m)))
      | .imm _ _ => false

theorem targetOkFIM_eq (f : HFunc) (S : Scope) (L : List (Nat × Operand)) (Φ : List (Nat × HInst))
    (ty : Ty) (i : HInst) (t : Operand) :
    targetOkFIM S (.ofList L) Φ ty i t = targetOkFI f L Φ ty i t S := by
  have hf : fiSubstOpM S (.ofList L) i.ops = fiSubstOp S L i.ops :=
    funext (fiSubstOpM_eq S L i.ops)
  unfold targetOkFIM targetOkFI
  cases pureOrFrameInv i <;>
    simp [hf, ruleTargetsFIM_eq, repOkFIM_eq, ImmFold.aliasOpM_eq]

def stmtEntryOkFI (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst))
    (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => match s.dsts with
    | [(w', ty)] => w' == w && targetOkFI f L Φ ty s.inst t S && Steps.useOk S.defs S.dom b k t
    | _ => false
  | none => false

def stmtEntryOkFIM (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst))
    (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => match s.dsts with
    | [(w', ty)] => w' == w && targetOkFIM S LM Φ ty s.inst t && Steps.useOk S.defs S.dom b k t
    | _ => false
  | none => false

theorem stmtEntryOkFIM_eq (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst))
    (w : Nat) (t : Operand) :
    stmtEntryOkFIM S (.ofList L) Φ w t = stmtEntryOkFI S f L Φ w t := by
  unfold stmtEntryOkFIM stmtEntryOkFI
  cases S.stmtDefs.find? w with
  | none => rfl
  | some p =>
    obtain ⟨b, k, s⟩ := p
    dsimp only
    cases s.dsts with
    | nil => rfl
    | cons d ds =>
      cases ds with
      | cons _ _ => rfl
      | nil => simp only [targetOkFIM_eq f]

def StmtWfFI (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) : Prop :=
  ∃ b k blk s ty, f.block? b = some blk ∧ blk.body[k]? = some s ∧ s.dsts = [(w, ty)] ∧
    targetOkFI f L Φ ty s.inst t = true ∧ ∀ x, t = .var x → DomAt f.skel f.dom b k x

theorem stmtWfFI_of {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    {w : Nat} {t : Operand} (h : stmtEntryOkFI (Scope.of f) f L Φ w t = true) :
    StmtWfFI f L Φ w t := by
  unfold stmtEntryOkFI at h
  cases hdm : (Scope.of f).stmtDefs.find? w with
  | none => simp [hdm] at h
  | some q =>
    obtain ⟨b, k, s⟩ := q
    simp only [hdm] at h
    obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
    split at h
    · rename_i w' ty hd
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hok⟩, huse⟩ := h
      exact ⟨b, k, blk, s, ty, hbId ▸ MemLeg.hblock?_of_mem hP hbm, hs, hd, hok, fun x hx => by
        subst hx; exact Steps.useOk_sound (DefinedH.hPre_ids hP) huse⟩
    · cases h

def phiOkFI (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Bool :=
  f.blocks.any fun b => b.phis.any fun ψ =>
    ψ.dst == x && pureCls i && i.ops.all (Steps.useOk S.defs S.dom b.id 0) &&
      f.blocks.all fun pb => !pb.term.succs.contains b.id ||
        ψ.incoming.all fun q => q.2 != pb.id || targetOkFI f L Φ ψ.ty (i.mapOps (transOp b pb.id)) q.1 S

def phiOkFIM (S : Scope) (f : HFunc) (pm : NatMap (HBlock × Phi)) (LM : NatMap Operand)
    (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Bool :=
  match pm.find? x with
  | none => false
  | some (b, ψ) =>
    ψ.dst == x && pureCls i && i.ops.all (Steps.useOk S.defs S.dom b.id 0) &&
      f.blocks.all fun pb => !pb.term.succs.contains b.id ||
        ψ.incoming.all fun q => q.2 != pb.id || targetOkFIM S LM Φ ψ.ty (i.mapOps (transOp b pb.id)) q.1

theorem phiOkFI_of_phiOkFIM {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    {x : Nat} {i : HInst}
    (h : phiOkFIM (Scope.of f) f (AliasGen.phiMap f) (.ofList L) Φ x i = true) :
    phiOkFI (Scope.of f) f L Φ x i = true := by
  unfold phiOkFIM at h
  cases hpm : (AliasGen.phiMap f).find? x with
  | none => rw [hpm] at h; cases h
  | some p =>
    obtain ⟨b, ψ⟩ := p
    rw [hpm] at h
    obtain ⟨hbm, hψ, -⟩ := AliasGen.phiMap_mem hpm
    refine List.any_eq_true.mpr ⟨b, hbm, List.any_eq_true.mpr ⟨ψ, hψ, ?_⟩⟩
    simpa only [targetOkFIM_eq f] using h

def PhiWfFI (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Prop :=
  ∃ b blk ψ, f.block? b = some blk ∧ ψ ∈ blk.phis ∧ ψ.dst = x ∧ pureCls i = true ∧
    (∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b 0 y) ∧
    ∀ q ∈ ψ.incoming, (∃ pb, f.block? q.2 = some pb ∧ b ∈ pb.term.succs) →
      targetOkFI f L Φ ψ.ty (i.mapOps (transOp blk q.2)) q.1 = true

theorem phiWfFI_of {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    {x : Nat} {i : HInst} (h : phiOkFI (Scope.of f) f L Φ x i = true) : PhiWfFI f L Φ x i := by
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
  obtain ⟨ψ, hψ, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hx, hpi⟩, hvars⟩, hpreds⟩ := h
  refine ⟨b.id, b, ψ, MemLeg.hblock?_of_mem hP hb, hψ, hx, hpi, fun y hy =>
    Steps.useOk_sound (DefinedH.hPre_ids hP) (hvars (.var y) hy), fun q hq ⟨pb, hpb, hsucc⟩ => ?_⟩
  have h1 := hpreds pb (List.mem_of_find?_eq_some hpb)
  have hpbId : pb.id = q.2 := by
    have := List.find?_some hpb
    simpa using this
  have h2 := h1.resolve_left (by simp [hsucc]) q hq
  rcases h2 with hne | hok
  · exact absurd hpbId.symm (by simpa [bne_iff_ne] using hne)
  · rw [← hpbId]; exact hok

def aliasesOkStFIM (S : Scope) (f : HFunc) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi))
    (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Bool :=
  let LM : NatMap Operand := .ofList L
  hPreWith S.skel S.dom && L.all (fun p => (match p.2 with
    | .var r => LicmHoist.entryOkM S.stmtDefs S.defs S.dom S.tys LM p.1 r
    | .imm .. => false) || stmtEntryOkFIM S LM Φ p.1 p.2 || AliasGen.atEnterBM bm pm S.defs S.dom LM p.1 p.2) &&
    Φ.all fun p => phiOkFIM S f pm LM Φ p.1 p.2

def GvnWfFI (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Prop :=
  (∀ w t, L.lookup w = some t →
      (∃ r, t = .var r ∧ LicmHoist.EntryWf f L w r) ∨ StmtWfFI f L Φ w t ∨ ∃ b, AliasGen.AtEnter f L b w t) ∧
    ∀ x i, (x, i) ∈ Φ → PhiWfFI f L Φ x i

theorem gvnWfFI_of_aliasesOkStFIM {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    (h : aliasesOkStFIM (Scope.of f) f f.blockMap (AliasGen.phiMap f) L Φ = true) :
    hPre f = true ∧ GvnWfFI f L Φ := by
  simp only [aliasesOkStFIM, Bool.and_eq_true, List.all_eq_true] at h
  have hP : hPre f = true := by simpa [Scope.of, DomScope.hPreWith_of] using h.1.1
  obtain ⟨⟨-, hL⟩, hΦ⟩ := h
  refine ⟨hP, fun w o hl => ?_, fun x i hxi => phiWfFI_of hP (phiOkFI_of_phiOkFIM (hΦ (x, i) hxi))⟩
  have hw := hL (w, o) (Steps.mem_of_lookup hl)
  simp only [Bool.or_eq_true] at hw
  rcases hw with (hw | hw) | hw
  · cases o with
    | imm bits n => cases hw
    | var r =>
      dsimp only at hw
      rw [LicmHoist.entryOkM_eq] at hw
      exact .inl ⟨r, rfl, LicmHoist.entryWf_of_entryOk hP hw⟩
  · rw [stmtEntryOkFIM_eq (Scope.of f) f L Φ w o] at hw
    exact .inr (.inl (stmtWfFI_of hP hw))
  · exact .inr (.inr (AliasGen.atEnter_of_BM hP hw))

theorem GvnWfFI.mix {f : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    (hW : GvnWfFI f L Φ) : AliasGen.LocatedMix f L := fun w o hl => by
  rcases hW.1 w o hl with ⟨r, rfl, hE⟩ | ⟨b, k, blk, s, ty, hb, hs, hd, -, hdom⟩ | hE
  · exact .inl (LicmHoist.EntryWfBy.defLocated hE)
  · exact .inl ⟨b, k, blk, s, hb, hs, by simp [hd], hdom⟩
  · exact .inr hE

private theorem opEqFI_agree {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}
    (hP : hPre f = true) (hN : AliasGen.LocatedMix f L) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {e : HEnv} {st : H.State} (hα : AliasPoint f L b k e)
    (hfi : DefPoint (frameInvSpec c I) f b k e st)
    {o₁ o₂ : Operand}
    (h1 : ∀ x, o₁ = .var x → DomAt f.skel f.dom b k x)
    (h2 : ∀ x, o₂ = .var x → DomAt f.skel f.dom b k x)
    (heq : opEqFI (Scope.of f) L o₁ o₂ = true) :
    H.evalOp e o₁ = H.evalOp e o₂ := by
  have hU := MemLeg.uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hag1 : H.evalOp e (aliasOp L o₁) = H.evalOp e o₁ :=
    AliasGen.aliasOp_agree hα h1 fun u x hu hl => hN.target hP hl hb hr (h1 u hu)
  have hag2 : H.evalOp e (aliasOp L o₂) = H.evalOp e o₂ :=
    AliasGen.aliasOp_agree hα h2 fun u x hu hl => hN.target hP hl hb hr (h2 u hu)
  have hdomA : ∀ o, (∀ x, o = .var x → DomAt f.skel f.dom b k x) →
      ∀ y, aliasOp L o = .var y → DomAt f.skel f.dom b k y := fun o ho y hy => by
    cases o with
    | imm _ _ => simp [aliasOp] at hy
    | var u =>
      cases hl : L.lookup u with
      | none =>
        simp only [aliasOp, hl, Option.getD_none, Operand.var.injEq] at hy
        subst hy; exact ho u rfl
      | some o' =>
        simp only [aliasOp, hl, Option.getD_some] at hy
        subst hy; exact hN.target hP hl hb hr (ho u rfl)
  unfold opEqFI at heq
  dsimp only at heq
  split at heq
  · rename_i hab
    have hab' : aliasOp L o₁ = aliasOp L o₂ := beq_iff_eq.mp hab
    rw [← hag1, ← hag2, hab']
  · cases ha1 : aliasOp L o₁ with
    | imm _ _ => rw [ha1] at heq; cases heq
    | var x₁ =>
      cases ha2 : aliasOp L o₂ with
      | imm _ _ => rw [ha1, ha2] at heq; cases heq
      | var x₂ =>
        simp only [ha1, ha2, Scope.inst_of] at heq
        cases hi1 : defInst f x₁ with
        | none => rw [hi1] at heq; cases heq
        | some i₁ =>
          cases hi2 : defInst f x₂ with
          | none => rw [hi1, hi2] at heq; cases heq
          | some i₂ =>
            rw [hi1, hi2] at heq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
            obtain ⟨⟨hf1, hf2⟩, hmap⟩ := heq
            obtain ⟨b₁, k₁, blk₁, s₁, ty₁, hb₁, hs₁, hd₁, rfl⟩ := defInst_spec hP hi1
            obtain ⟨b₂, k₂, blk₂, s₂, ty₂, hb₂, hs₂, hd₂, rfl⟩ := defInst_spec hP hi2
            have hdom1 : DomAt f.skel f.dom b k x₁ := hdomA o₁ h1 x₁ ha1
            have hdom2 : DomAt f.skel f.dom b k x₂ := hdomA o₂ h2 x₂ ha2
            obtain ⟨hop1, w₁, hw₁, hv₁⟩ := hfi b₁ k₁ blk₁ s₁ hb₁ hs₁ (frameInvSupp_of hd₁ hf1) x₁ (by simp [hd₁]) hdom1
            obtain ⟨hop2, w₂, hw₂, hv₂⟩ := hfi b₂ k₂ blk₂ s₂ hb₂ hs₂ (frameInvSupp_of hd₂ hf2) x₂ (by simp [hd₂]) hdom2
            have hS1 := MemLeg.stmtAt_of_hblock hb₁ hs₁ (by simp [hd₁] : x₁ ∈ s₁.dsts.map (·.1))
            have hS2 := MemLeg.stmtAt_of_hblock hb₂ hs₂ (by simp [hd₂] : x₂ ∈ s₂.dsts.map (·.1))
            have hread : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
                envVal c I e st (j.mapOps (aliasOp L)) = envVal c I e st j := fun j hj => by
              unfold envVal
              rw [Cfg.stepInst_mapOps c I st (aliasOp L) j fun o ho =>
                AliasGen.aliasOp_agree hα (fun u hu => hj u (hu ▸ ho))
                  fun u x hu hl => hN.target hP hl hb hr (hj u (hu ▸ ho))]
            have hv1' : envVal c I e st s₁.inst = some w₁ := hv₁
            have hv2' : envVal c I e st s₂.inst = some w₂ := hv₂
            have hops1 : ∀ y, Operand.var y ∈ s₁.inst.ops → DomAt f.skel f.dom b k y := fun y hy =>
              AliasGen.domAt_after hU hroot hre hS1 hdom1 (.inr (hop1 _ hy y rfl))
            have hops2 : ∀ y, Operand.var y ∈ s₂.inst.ops → DomAt f.skel f.dom b k y := fun y hy =>
              AliasGen.domAt_after hU hroot hre hS2 hdom2 (.inr (hop2 _ hy y rfl))
            have heqv : envVal c I e st s₁.inst = envVal c I e st s₂.inst := by
              rw [← hread s₁.inst hops1, hmap, hread s₂.inst hops2]
            rw [hv1', hv2'] at heqv
            obtain rfl := Option.some.inj heqv
            rw [← hag1, ← hag2, ha1, ha2]
            simp only [H.evalOp, hw₁, hw₂]

private theorem fiSubstOp_agree {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}
    (hP : hPre f = true) (hN : AliasGen.LocatedMix f L) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {e : HEnv} {st : H.State} (hα : AliasPoint f L b k e)
    (hfi : DefPoint (frameInvSpec c I) f b k e st)
    {anchor : List Operand}
    (hanc : ∀ o ∈ anchor, ∀ x, o = .var x → DomAt f.skel f.dom b k x)
    {o : Operand} (ho : ∀ x, o = .var x → DomAt f.skel f.dom b k x) :
    H.evalOp e (fiSubstOp (Scope.of f) L anchor o) = H.evalOp e o := by
  have hag : ∀ o', (∀ x, o' = .var x → DomAt f.skel f.dom b k x) →
      H.evalOp e (aliasOp L o') = H.evalOp e o' := fun o' ho' =>
    AliasGen.aliasOp_agree hα ho' fun u x hu hl => hN.target hP hl hb hr (ho' u hu)
  unfold fiSubstOp
  dsimp only
  cases ha : aliasOp L o with
  | imm _ _ => simp only; rw [← ha, hag o ho]
  | var _ =>
    simp only
    cases hf : anchor.find? fun o' => opEqFI (Scope.of f) L o' o with
    | none => simp only [Option.map_none, Option.getD_none]; rw [← ha, hag o ho]
    | some o' =>
      simp only [Option.map_some, Option.getD_some]
      have ho'm := List.mem_of_find?_eq_some hf
      have heq := List.find?_some hf
      rw [hag o' (hanc o' ho'm)]
      exact opEqFI_agree hP hN hb hr hα hfi (hanc o' ho'm) ho heq

private theorem fiSubstOp_domAt {f : HFunc} {L : List (Nat × Operand)}
    (hP : hPre f = true) (hN : AliasGen.LocatedMix f L) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {anchor : List Operand}
    (hanc : ∀ o ∈ anchor, ∀ x, o = .var x → DomAt f.skel f.dom b k x)
    {o : Operand} (ho : ∀ x, o = .var x → DomAt f.skel f.dom b k x)
    {y : Nat} (hy : fiSubstOp (Scope.of f) L anchor o = .var y) :
    DomAt f.skel f.dom b k y := by
  have hdomA : ∀ o', (∀ x, o' = .var x → DomAt f.skel f.dom b k x) →
      ∀ u, aliasOp L o' = .var u → DomAt f.skel f.dom b k u := fun o' ho' u hu => by
    cases o' with
    | imm _ _ => simp [aliasOp] at hu
    | var x =>
      cases hl : L.lookup x with
      | none =>
        simp only [aliasOp, hl, Option.getD_none, Operand.var.injEq] at hu
        subst hu; exact ho' x rfl
      | some o'' =>
        simp only [aliasOp, hl, Option.getD_some] at hu
        subst hu; exact hN.target hP hl hb hr (ho' x rfl)
  unfold fiSubstOp at hy
  dsimp only at hy
  cases ha : aliasOp L o with
  | imm _ _ => simp only [ha] at hy; cases hy
  | var x =>
    simp only [ha] at hy
    cases hf : anchor.find? fun o' => opEqFI (Scope.of f) L o' o with
    | none =>
      simp only [hf, Option.map_none, Option.getD_none, Operand.var.injEq] at hy
      subst hy; exact hdomA o ho x ha
    | some o' =>
      simp only [hf, Option.map_some, Option.getD_some] at hy
      exact hdomA o' (hanc o' (List.mem_of_find?_eq_some hf)) y hy

/-- `target_val` extended to frame-invariant EVM reads (`targetOkFI`), at fixed `I : ExecutionEnv`. -/
theorem target_val_fi (hP : hPre f = true) (hN : AliasGen.LocatedMix f L)
    (hΦ : ∀ x i, (x, i) ∈ Φ → PhiWfFI f L Φ x i)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    {e : HEnv} {st : H.State} (hα : AliasPoint f L b k e)
    (hd : DefPoint (pureSpec c) f b k e st)
    (hfi : DefPoint (frameInvSpec c I) f b k e st)
    (hφ : PhiFacts c Φ f b k e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e)
    {i : HInst} (hops : ∀ y, Operand.var y ∈ i.ops → DomAt f.skel f.dom b k y) {ty : Ty} {t : Operand}
    (ht : targetOkFI f L Φ ty i t = true) (htd : ∀ x, t = .var x → DomAt f.skel f.dom b k x)
    {w : H.Val} (hw : envVal c I e st i = some w) : H.evalOp e t = some w := by
  have hU := MemLeg.uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hancI : ∀ o ∈ i.ops, ∀ x, o = .var x → DomAt f.skel f.dom b k x := fun o ho x hx =>
    hops x (hx ▸ ho)
  have hread : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      ∀ o ∈ j.ops, H.evalOp e (aliasOp L o) = H.evalOp e o := fun j hj o ho =>
    AliasGen.aliasOp_agree hα (fun u hu => hj u (hu ▸ ho)) fun u x hu hl => hN.target hP hl hb hr (hj u (hu ▸ ho))
  have hreadFI : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      ∀ o ∈ j.ops, H.evalOp e (fiSubstOp (Scope.of f) L i.ops o) = H.evalOp e o := fun j hj o ho =>
    fiSubstOp_agree hP hN hb hr hα hfi hancI (fun u hu => hj u (hu ▸ ho))
  have hvalEnv : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      envVal c I e st (j.mapOps (aliasOp L)) = envVal c I e st j := fun j hj => by
    unfold envVal
    rw [Cfg.stepInst_mapOps c I st (aliasOp L) j (hread j hj)]
  have hvalEnvFI : ∀ j : HInst, (∀ y, Operand.var y ∈ j.ops → DomAt f.skel f.dom b k y) →
      envVal c I e st (j.mapOps (fiSubstOp (Scope.of f) L i.ops)) = envVal c I e st j := fun j hj => by
    unfold envVal
    rw [Cfg.stepInst_mapOps c I st (fiSubstOp (Scope.of f) L i.ops) j (hreadFI j hj)]
  unfold targetOkFI at ht
  cases hpf : pureOrFrameInv i with
  | false => simp [hpf] at ht
  | true =>
    simp only [hpf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    let g := fiSubstOp (Scope.of f) L i.ops
    let m := i.mapOps g
    have hmops : ∀ y, Operand.var y ∈ m.ops → DomAt f.skel f.dom b k y := fun y hy => by
      rw [RenameDef.ops_mapOps] at hy
      obtain ⟨a, ha, hu⟩ := List.mem_map.mp hy
      exact fiSubstOp_domAt hP hN hb hr hancI (hancI a ha) hu
    have hD : DefVals c f m e st := fun y j hy hj hpj => by
      obtain ⟨by', ky, blky, sy, tyy, hby, hsy, hdy, rfl⟩ := defInst_spec hP hj
      have hsupp : (pureSpec c).supp sy = true := by simp [pureSpec, pureSupp, hdy, hpj]
      obtain ⟨-, Y, hY, hv⟩ := hd by' ky blky sy hby hsy hsupp y (by simp [hdy]) (hmops y hy)
      exact ⟨Y, hY, hv⟩
    have hft := fitAt_tysOf hfit
    have one : ∀ {x : H.Val}, [w] = [x] → H.evalOp e t = some x → H.evalOp e t = some w := fun h hx => by
      rw [List.singleton_inj.mp h]; exact hx
    rcases ht with ⟨hp, hrule | hmore⟩ | hvar
    · have hpw : pureVal c e st i = some w := by rw [← envVal_of_pureVal (I := I) hp]; exact hw
      have hiw : H.stepInst c default e st i = .ok [w] st := stepInst_of_pureVal hp hpw
      have hm : H.stepInst c default e st m = .ok [w] st := by
        rw [Cfg.stepInst_mapOps c default st g i (hreadFI i hops)]; exact hiw
      simp only [ruleTargetsFI, Scope.ty_of, Scope.inst_of, Scope.ints_of,
        List.mem_cons, List.not_mem_nil, or_false] at hrule
      rcases hrule with h | h | h | h | h
      · obtain ⟨x, hx, hxe⟩ := const_val h.symm hm; exact one hx hxe
      · obtain ⟨⟨v', o⟩, hid, he⟩ := Option.map_eq_some_iff.mp h.symm
        obtain rfl : o = t := he
        obtain ⟨t', op, a, a', hse, hrec⟩ := identR_eq hid
        simp only [HStmt.mk.injEq] at hse
        obtain ⟨-, hmeq⟩ := hse
        have hm' : H.stepInst c default e st (.base (.bin op a a')) = .ok [w] st := hmeq ▸ hm
        have haid : ∀ u : Operand, H.evalOp e (aliasOp [] u) = H.evalOp e u := fun u => by
          cases u <;> rfl
        obtain ⟨x, hx, hxe⟩ := FoldRules.hid_identity (ds := [(0, ty)]) hft (haid a) (haid a') hrec (.ok hm')
        exact one hx hxe
      · obtain ⟨x, hx, hxe⟩ := cancel_val h.symm hm hD hft; exact one hx hxe
      · obtain ⟨x, hx, hxe⟩ := subSelf_val h.symm hm hD hft; exact one hx hxe
      · obtain ⟨x, hx, hxe⟩ := shift_val h.symm hm hX hft; exact one hx hxe
    · have hpw : pureVal c e st i = some w := by rw [← envVal_of_pureVal (I := I) hp]; exact hw
      have hiw : H.stepInst c default e st i = .ok [w] st := stepInst_of_pureVal hp hpw
      have hm : H.stepInst c default e st m = .ok [w] st := by
        rw [Cfg.stepInst_mapOps c default st g i (hreadFI i hops)]; exact hiw
      simp only [moreTargets_of, List.mem_cons, List.not_mem_nil, or_false] at hmore
      rcases hmore with h | h | h
      · obtain ⟨x, hx, hxe⟩ := subZero_val h.symm hm hft; exact one hx hxe
      · obtain ⟨x, hx, hxe⟩ := castBack_val h.symm hm hD hft; exact one hx hxe
      · obtain ⟨x, hx, hxe⟩ := andMask_val h.symm hm hD; exact one hx hxe
    · cases t with
      | imm _ _ => simp at hvar
      | var r =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hvar
        rcases hvar with hrep | ⟨hp, ⟨x, ix⟩, hmem, rfl, hix⟩
        · unfold repOkFI at hrep
          rw [Bool.and_eq_true, Scope.inst_of] at hrep
          replace hrep := hrep.2
          split at hrep
          · rename_i ir hdef
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrep
            obtain ⟨hpr, hrep⟩ := hrep
            obtain ⟨br, kr, blkr, sr, tyr, hbr, hsr, hdr, rfl⟩ := defInst_spec hP hdef
            have hSr := MemLeg.stmtAt_of_hblock hbr hsr (by simp [hdr] : r ∈ sr.dsts.map (·.1))
            have hget : ∃ Y, e[r]? = some Y ∧ envVal c I e st sr.inst = some Y ∧
                (∀ y, Operand.var y ∈ sr.inst.ops → DomAt f.skel f.dom b k y) := by
              simp only [pureOrFrameInv, Bool.or_eq_true] at hpr
              rcases hpr with hpc | hfc
              · obtain ⟨hopd, Y, hY, hv⟩ := hd br kr blkr sr hbr hsr (pureSupp_of hdr hpc) r (by simp [hdr]) (htd r rfl)
                refine ⟨Y, hY, ?_, fun y hy => AliasGen.domAt_after hU hroot hre hSr (htd r rfl) (.inr (hopd _ hy y rfl))⟩
                rw [envVal_of_pureVal (I := I) hpc]; exact hv
              · obtain ⟨hopd, Y, hY, hv⟩ := hfi br kr blkr sr hbr hsr (frameInvSupp_of hdr hfc) r (by simp [hdr]) (htd r rfl)
                exact ⟨Y, hY, hv, fun y hy => AliasGen.domAt_after hU hroot hre hSr (htd r rfl) (.inr (hopd _ hy y rfl))⟩
            obtain ⟨Y, hY, hv', hrops⟩ := hget
            have hsame : envVal c I e st sr.inst = envVal c I e st i := by
              rcases hrep with (h | h) | h
              · rw [h, hvalEnv i hops]
              · rw [← hvalEnv sr.inst hrops, h, hvalEnv i hops]
              · rw [← hvalEnvFI sr.inst hrops, h, hvalEnvFI i hops]
            rw [hsame, hw] at hv'
            obtain rfl := Option.some.inj hv'
            exact hY
          · cases hrep
        · obtain ⟨Q, bq, ψ, hbq, hψ, hx, hpi, hvars, -⟩ := hΦ x ix hmem
          have hPx : DefinedH.PhiAt f.skel Q x := hx ▸ AliasGen.phiAt_of_hblock hbq hψ
          have hxops : ∀ y, Operand.var y ∈ ix.ops → DomAt f.skel f.dom b k y := fun y hy =>
            AliasGen.domAt_after_entry hU hroot hre hPx (htd x rfl) (hvars y hy)
          refine hφ x ix hmem (htd x rfl) w ?_
          rw [← envVal_of_pureVal (I := I) hpi]
          rcases hix with hix | hix
          · rw [← hvalEnv ix hxops, hix, hvalEnv i hops, hw]
          · rw [← hvalEnvFI ix hxops, hix, hvalEnvFI i hops, hw]

theorem phiFacts_succ_fi (hP : hPre f = true) (hΦ : ∀ x i, (x, i) ∈ Φ → PhiWfFI f L Φ x i)
    {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hφ : PhiFacts c Φ f b k e st)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st') (hbv : H.bindVals structs e s.dsts vals = some e₁) :
    PhiFacts c Φ f b (k + 1) e₁ st' := by
  intro x i hxi hdom w hw
  obtain ⟨Q, bq, ψ, hbq, hψ, hx, hpi, hvars, -⟩ := hΦ x i hxi
  have hU := MemLeg.uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [DefinedH.skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hPx : DefinedH.PhiAt f.skel Q x := hx ▸ AliasGen.phiAt_of_hblock hbq hψ
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hxn : x ∉ s.dsts.map (·.1) := fun h => hPx.not_stmt hU (MemLeg.stmtAt_of_hblock hb hs h)
  have hdk : DomAt f.skel f.dom b k x := (DefinedH.domAt_succ hbs hss hdom).resolve_right hxn
  have hag : ∀ y, Operand.var y ∈ i.ops → e₁[y]? = e[y]? := fun y hy => hframe y fun hym =>
    DefinedH.Before.irrefl ((DefinedH.domAt_stmt hU (MemLeg.stmtAt_of_hblock hb hs hym)).mp
      (AliasGen.domAt_after_entry hU hroot hre hPx hdk (hvars y hy)))
  rw [pureVal_agree hag, pureVal_stab hpi hV hext] at hw
  rw [hframe x hxn]
  exact hφ x i hxi hdk w hw

theorem phiFacts_zero_fi (hP : hPre f = true) (hW : GvnWfFI f L Φ) {env env₁ : HEnv} {st : H.State}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : DefinedH.BlockInv f c.structs env prev b) (ha : AliasGen.AliasBlk f L env prev)
    (hdb : DefBlk (pureSpec c) f env st prev) (hfdb : DefBlk (frameInvSpec c I) f env st prev)
    (hpb : PhiBlk c Φ f env st prev) (hfit : EnvFits c.structs f env)
    (hX : IntVars (intSrcs f) env) (he : H.enter c.structs env prev blk = some env₁) :
    PhiFacts c Φ f b 0 env₁ st := by
  intro x i hxi hdom w hw
  obtain ⟨Q, bq, ψ, hbq, hψ, hx, hpi, hvars, hpred⟩ := hW.2 x i hxi
  subst hx
  have hU := MemLeg.uniqueDefs_of hP
  have hr := hi.reach
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [DefinedH.skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hnd : (blk.phis.map (·.dst)).Nodup := by simpa [H.HBlock.skel] using hU.phis hmem
  have hPx : DefinedH.PhiAt f.skel Q ψ.dst := AliasGen.phiAt_of_hblock hbq hψ
  have hanc : f.dom.Anc Q b := (DefinedH.domAt_phi hU hPx).mp hdom
  obtain ⟨vals, hpv, hbv⟩ : ∃ vals, phiVals env prev blk.phis = some vals ∧
      H.bindVals c.structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁ := by
    rw [enter_phiVals] at he
    rcases hvs : phiVals env prev blk.phis with _ | vals
    · rw [hvs] at he; cases he
    · rw [hvs] at he; exact ⟨vals, rfl, he⟩
  obtain ⟨-, -, hprev⟩ := hi
  by_cases hQ : Q = b
  · subst hQ
    obtain rfl : blk = bq := Option.some.inj (hb.symm.trans hbq)
    obtain ⟨w', hw', -, hget⟩ := MemLeg.enter_phis_get blk.phis vals env env₁ hpv hbv hnd ψ hψ
    cases prev with
    | none => cases hw'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      obtain ⟨pb, hpb', hsucc⟩ := DefinedH.edge_skel.mp hedge
      obtain ⟨q, hq, rfl, hqw⟩ := AliasGen.phiVal_some hw'
      have hok := hpred q hq ⟨pb, hpb', hsucc⟩
      have hval := target_val_fi hP hW.mix hW.2 hpb' hpr (ha q.2 rfl pb hpb')
        (defBlk_point (pblk := pb) hP hdb) (defBlk_point (pblk := pb) hP hfdb)
        (hpb q.2 rfl pb hpb') hfit hX (trans_ops_domAt hP hb hr hpb' hpr hedge he hnd hvars) hok
        (fun u hu => AliasGen.phi_op_domAt hP hb hr hψ hq hpb' hpr hu)
        (by
          have hpt : pureCls (i.mapOps (transOp blk q.2)) = true := by
            cases i with
            | base bi => cases bi <;> simp [HInst.mapOps, Inst.mapOps, pureCls, pureOne, aggOne, refOne] at hpi ⊢
            | _ => simp [HInst.mapOps, pureCls, pureOne, aggOne, refOne] at hpi ⊢
          rw [envVal_of_pureVal (I := I) hpt, ← pureVal_trans he hnd]; exact hw)
      rw [hqw] at hval
      rw [hget, hval]
  · have hnp : ∀ u, DomAt f.skel f.dom Q 0 u → u ∉ blk.phis.map (·.dst) := fun u hu hup =>
      hQ (Steps.DomTree.anc_antisymm hroot hre hanc ((DefinedH.domAt_phi hU ⟨blk.skel, hbs, hup⟩).mp hu))
    have hag : ∀ y, Operand.var y ∈ i.ops → env₁[y]? = env[y]? := fun y hy => MemLeg.enter_get he y (hnp y (hvars y hy))
    rw [pureVal_agree hag] at hw
    rw [MemLeg.enter_get he ψ.dst (hnp _ ((DefinedH.domAt_phi hU hPx).mpr .refl))]
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨j, hj', _⟩
      · exact absurd h hQ
      · rw [hprev] at hj'; cases hj'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      obtain ⟨pb, hpb', -⟩ := DefinedH.edge_skel.mp hedge
      have hanc' := (Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc).resolve_left hQ
      exact hpb p rfl pb hpb' ψ.dst i hxi ((DefinedH.domAt_phi hU hPx).mpr hanc') w hw

theorem hid_rule_fi (hP : hPre f = true) (hW : GvnWfFI f L Φ) {w : Nat} {t : Operand}
    (hE : StmtWfFI f L Φ w t) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hd : DefPoint (pureSpec c) f b k e st) (hfi : DefPoint (frameInvSpec c I) f b k e st)
    (hφ : PhiFacts c Φ f b k e st) (hfit : EnvFits c.structs f e) (hX : IntVars (intSrcs f) e)
    (hst : HStep c I e st s (.ok vals st')) {j : Nat} (hj : (s.dsts[j]?).map (·.1) = some w) :
    ∃ x, vals[j]? = some x ∧ H.evalOp e t = some x := by
  obtain ⟨bw, kw, blkw, sw, ty, hbw, hsw, hdw, hok, hdom⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [hdw] at hj
  have hpf : pureOrFrameInv s.inst = true := by
    unfold targetOkFI at hok
    cases h : pureOrFrameInv s.inst with
    | false => simp [h] at hok
    | true => rfl
  have hval : ∃ w', envVal c I e st s.inst = some w' ∧ vals = [w'] := by
    simp only [pureOrFrameInv, Bool.or_eq_true] at hpf
    rcases hpf with hpc | hfc
    · obtain ⟨w', hw', hvals⟩ := (pureSpec c).run (pureSupp_of hdw hpc) trivial hst
      exact ⟨w', by rw [envVal_of_pureVal (I := I) hpc]; exact hw', hvals⟩
    · exact frameInvSpec_run (frameInvSupp_of hdw hfc) hst
  obtain ⟨w', hw', hvals⟩ := hval
  exact ⟨w', by simp [hvals], target_val_fi hP hW.mix hW.2 hb hr hα hd hfi hφ hfit hX
    (fun y hy => MemLeg.ops_domAt hP hb hr hs _ (by rw [← MemLeg.HInst.ops_eq_args]; exact hy) y rfl)
    hok hdom hw'⟩

theorem hid_call_fi (hP : hPre f = true) (hW : GvnWfFI f L Φ) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  rcases hW.1 v o hl with ⟨r, rfl, hE⟩ | ⟨bw, kw, blkw, sw, ty, hbw, hsw, hdw, hok, -⟩ | ⟨ba, hE⟩
  · obtain ⟨bw, kw, blkw, sw, -, -, -, -, _, hbw, hsw, hdw, hcw, -⟩ := hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    rw [hsi] at hcw
    simp [classOk] at hcw
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    unfold targetOkFI at hok
    rw [hsi] at hok
    simp [pureOrFrameInv, pureCls, pureOne, aggOne, refOne, frameInvOne] at hok
  · exact enter_not_stmt hP hE hb hs hvm

def clientFI (hP : hPre f = true) (hW : GvnWfFI f L Φ) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ st, DefPoint (hoistSpec c f) f b k e st) ∧ EnvFits c.structs f e ∧
    DefPoint (pureSpec c) f b k e st ∧ DefPoint (frameInvSpec c I) f b k e st ∧
    IntVars (intSrcs f) e ∧ PhiFacts c Φ f b k e st
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        let ⟨w, hw, hv⟩ := (hoistSpec c f).run hsupp hd.2.1 hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.2.1 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := frameInvSpec_run hsupp hst
        exact ⟨w, by rw [(frameInvSpec c I).stab hsupp hV.1 hadv]; exact hw, hv⟩,
      intSrcs_step hP hb hs hd.2.2.2.2.1 hst hbv,
      phiFacts_succ_fi hP hW.2 hb hr hs hd.2.2.2.2.2 hV.1 hadv hbv⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        (LicmHoist.hoistSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.1 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2.2.1 hV.1 hadv) hbv fun hsupp =>
        (frameInvSpec_not_call hsi hsupp).elim,
      intSrcs_call hP hb hs hsi hd.2.2.2.2.1 hbv,
      phiFacts_succ_fi hP hW.2 hb hr hs hd.2.2.2.2.2 hV.1 hadv hbv⟩
  hidStep hb hr hs hα _ hd hst hbv :=
    completes_of_idx hP hW.mix hb hr hs hbv fun w o hl _ hj => by
      rcases hW.1 w o hl with ⟨r, rfl, hE⟩ | hE | ⟨ba, hE⟩
      · exact LicmHoist.hid_entry hP (hW.mix.covered hP) hE hb hr hs hα (hd.1 _) hd.2.1 hst hj
      · exact hid_rule_fi hP hW hE hb hr hs hα hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2 hd.2.1 hd.2.2.2.2.1 hst hj
      · exact (enter_not_stmt hP hE hb hs (mem_of_idx hj)).elim
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call_fi hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e st prev _ := (∀ st, DefBlk (hoistSpec c f) f e st prev) ∧ EnvFits c.structs f e ∧
    DefBlk (pureSpec c) f e st prev ∧ DefBlk (frameInvSpec c I) f e st prev ∧
    IntVars (intSrcs f) e ∧ PhiBlk c Φ f e st prev
  zero hb hi ha _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.2.1 he,
      DefFacts.defPoint_zero hP hb hi hpb.2.2.2.1 he,
      intSrcs_enter hP hb hpb.2.2.2.2.1 he,
      phiFacts_zero_fi hP hW hb hi ha hpb.2.2.1 hpb.2.2.2.1 hpb.2.2.2.2.2 hpb.2.1 hpb.2.2.2.2.1 he⟩
  edge hb _ _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2.1,
    DefFacts.defPoint_edge hb hd.2.2.1, DefFacts.defPoint_edge hb hd.2.2.2.1, hd.2.2.2.2.1,
    fun p hp pb hpb => by
      cases hp
      obtain rfl : pb = _ := Option.some.inj (hpb.symm.trans hb)
      exact hd.2.2.2.2.2⟩
  init _ hbv _ := ⟨(fun _ _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv,
    (fun _ hp => by cases hp), (fun _ hp => by cases hp),
    intSrcs_init hP hbv, fun _ hp => by cases hp⟩

theorem aliasSimV_fi (hP : hPre f = true) (hW : GvnWfFI f L Φ) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.mix.located (hW.mix.covered hP) (clientFI hP hW)

end sim

/-! ## The check -/

/-- The check of a pair: `f₁` (`f` with the phis `f'` inserts) is `f` with fresh phis (`AddFresh`), the lost statements are of the
    classes, the entries `aliasesOf` infers and the phis' facts `phisOf` infers are well formed in `f₁` (hop A, with `f₁` in strict SSA
    form), and `f'` is `f₁` with the entries substituted and its dead statements and phis removed (hop B, with the symbols `syms` the
    section declares). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Bool :=
  let f₁ := withPhis f f'
  if !AddFresh.addOkB f f₁ then false
  else
    let D' := defMap f'
    let S := Scope.of f₁
    if !lostOkWith D' S.tys f₁ then false
    else
      let bm := f₁.blockMap
      let pm := AliasGen.phiMap f₁
      let L := aliasesOfWith S bm pm D' f₁ f'
      aliasesOkStFIM S f₁ bm pm L (phisOfWith S f L) &&
        AdceH.checkFuncS structs globals syms (ImmFold.mapFuncM L f₁) f'

private theorem constOfPure_sound {ds : List (Nat × Ty)} {m : HInst} {o : Operand}
    (h : constOfPure ds m = some o) : constOf ds m = some o := by
  unfold constOfPure at h
  unfold constOf
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  cases hf : BranchPrune.foldOfPure ⟨ds, m⟩ with
  | some q =>
    rw [hf] at hp; cases hp
    rw [BranchPrune.foldOfPure_sound hf]; rfl
  | none =>
    rw [hf] at hp; simp only [Option.none_or] at hp
    have hfn : foldOf ⟨ds, m⟩ = none := by
      rcases ds with _ | ⟨⟨v, ty⟩, _ | ⟨_, _⟩⟩
      · simp [BranchPrune.selfOf] at hp
      · cases m with
        | base bi =>
          cases bi with
          | cmp cop a b =>
            cases a with
            | var _ => simp [foldOf]
            | imm _ _ => simp [BranchPrune.selfOf] at hp
          | _ => simp [BranchPrune.selfOf] at hp
        | _ => simp [BranchPrune.selfOf] at hp
      · simp [BranchPrune.selfOf] at hp
    rw [hfn, Option.none_or, hp]; rfl

private theorem targetOkFIM_of_pure {S : Scope} {LM : NatMap Operand} {Φ : List (Nat × HInst)}
    {ty : Ty} {i : HInst} {t : Operand}
    (h : targetOkPure S LM Φ ty i t = true) : targetOkFIM S LM Φ ty i t = true := by
  unfold targetOkPure at h
  unfold targetOkFIM
  cases hp : pureOrFrameInv i with
  | false => simp [hp] at h
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true] at h ⊢
    rcases h with ⟨hpc, h1 | h2⟩ | h3
    · left; refine ⟨hpc, Or.inl ?_⟩
      rw [decide_eq_true_eq]
      have hm := List.contains_iff_mem.mp h1
      simp only [ruleTargetsPureFI, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [ruleTargetsFIM, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with hc | hr
      · exact Or.inl (constOfPure_sound hc.symm).symm
      · exact Or.inr hr
    · left; exact ⟨hpc, Or.inr (decide_eq_true_eq.mpr (List.contains_iff_mem.mp h2))⟩
    · exact Or.inr h3

private theorem aliasesOkStFIM_of_pure {S : Scope} {f : HFunc} {bm : NatMap HBlock} {pm : NatMap (HBlock × Phi)}
    {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    (h : aliasesOkStPure S f bm pm L Φ = true) : aliasesOkStFIM S f bm pm L Φ = true := by
  unfold aliasesOkStPure at h
  unfold aliasesOkStFIM
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨h.1.1, fun p hp => ?_⟩, fun p hp => ?_⟩
  · have := h.1.2 p hp
    simp only [Bool.or_eq_true] at this ⊢
    rcases this with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · left; right
      unfold stmtEntryOkPure at h2
      unfold stmtEntryOkFIM
      cases hdm : S.stmtDefs.find? p.1 with
      | none => rw [hdm] at h2; cases h2
      | some q =>
        obtain ⟨b, k, s⟩ := q
        rw [hdm] at h2; dsimp only at h2 ⊢
        cases hd : s.dsts with
        | nil => rw [hd] at h2; cases h2
        | cons d ds =>
          cases ds with
          | cons _ _ => rw [hd] at h2; cases h2
          | nil =>
            rw [hd] at h2; simp only [Bool.and_eq_true] at h2 ⊢
            exact ⟨⟨h2.1.1, targetOkFIM_of_pure h2.1.2⟩, h2.2⟩
    · exact Or.inr h3
  · have hφ := h.2 p hp
    unfold phiOkPure at hφ
    unfold phiOkFIM
    cases hpm : pm.find? p.1 with
    | none => rw [hpm] at hφ; cases hφ
    | some q =>
      obtain ⟨b, ψ⟩ := q
      rw [hpm] at hφ; dsimp only at hφ ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hφ ⊢
      refine ⟨hφ.1, fun pb hpb => ?_⟩
      have h1 := hφ.2 pb hpb
      simp only [Bool.or_eq_true, List.all_eq_true] at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · right; intro q' hq'
        rcases h1 q' hq' with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (targetOkFIM_of_pure h2)

/-- Soundness of the witness-verified pure Mathlib-free GVN checker `checkWitnessPure`. -/
theorem checkWitnessPure_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String}
    {f f' : HFunc} {L : List (Nat × Operand)} {Φ : List (Nat × HInst)}
    (h : checkWitnessPure structs globals syms f f' L Φ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) :
    FuncSimV c I f' f := by
  unfold checkWitnessPure at h
  dsimp only at h
  split at h; · cases h
  rename_i hA'
  have hA : AddFresh.addOkB f (withPhis f f') = true := by simpa using hA'
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨hok, hB⟩ := h
  obtain ⟨hP, hW⟩ := gvnWfFI_of_aliasesOkStFIM (aliasesOkStFIM_of_pure hok)
  have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.mix.covered hP)
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncSNoPre_sound hP' hB c I hc hg hsyms))
    (FuncSimV.trans (aliasSimV_fi hP hW c I) (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA))))

/-- Soundness of the pure Mathlib-free GVN checker `checkFuncPure`. -/
theorem checkFuncPure_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String}
    {f f' : HFunc} (h : checkFuncPure structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) :
    FuncSimV c I f' f := by
  unfold checkFuncPure at h
  dsimp only at h
  split at h; · cases h
  rename_i hA'
  have hA : AddFresh.addOkB f (withPhis f f') = true := by simpa using hA'
  split at h; · cases h
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨hok, hB⟩ := h
  obtain ⟨hP, hW⟩ := gvnWfFI_of_aliasesOkStFIM (aliasesOkStFIM_of_pure hok)
  have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.mix.covered hP)
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncSNoPre_sound hP' hB c I hc hg hsyms))
    (FuncSimV.trans (aliasSimV_fi hP hW c I) (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA))))

/-- A pair `checkFunc` accepts is a refinement at `Rel.eqSubV`: the output refines the input, in every context that has the section's
    structs and globals and declares the symbols, for the calls that keep pointers valid. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String} {f f' : HFunc}
    (h : checkFunc structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) : FuncSimV c I f' f := by
  unfold checkFunc at h
  dsimp only at h
  split at h; · cases h
  rename_i hA'
  have hA : AddFresh.addOkB f (withPhis f f') = true := by simpa using hA'
  split at h; · cases h
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨hok, hB⟩ := h
  obtain ⟨hP, hW⟩ := gvnWfFI_of_aliasesOkStFIM hok
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncS_sound hB c I hc hg hsyms))
    (FuncSimV.trans (aliasSimV_fi hP hW c I) (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA))))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the symbols the
    section declares (`HSection.declared`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals S'.declared f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  refine H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_)
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I _ => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (AdceH.declared_symbols S')

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- The kind of an instruction, for a reason. -/
def instKind : HInst → String
  | .gep _ (.var _) idxs => if idxs.all LicmHoist.isImm then "a gep" else "a gep with a variable index"
  | .gep .. => "a gep of an immediate"
  | .base (.symAddr _) => "a sym_addr"
  | .base (.isZero _) => "an is_zero"
  | .base (.bin ..) => "an arithmetic instruction"
  | .base (.cmp ..) => "a comparison"
  | .base (.cast ..) => "a cast"
  | .base (.mload ..) => "an mload"
  | .base (.call ..) => "a call"
  | .base (.select ..) => "a select"
  | .base (.not _) | .base (.neg _) => "a not or neg"
  | .base (.evm ..) => "an evm instruction"
  | .base (.extractValue ..) => "an extract_value with a variable index"
  | .aggMake .. => "an agg.make"
  | .extractConst .. => "an extract_value"
  | .objLoad .. => "an obj.load"
  | .constLoad .. => "a const.load"
  | .constProj .. => "a const.proj"
  | _ => "another instruction"


/-- Why the entry `w ↦ o` of `L` is not well formed in `f` with the phis' facts `Φ` (`aliasesOkSt`; `S`, `Scope.of f`), as a short
    reason. -/
def whyEntry (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (p : Nat × Operand) : Option String :=
  let ok := (match p.2 with
    | .var r => entryOk S.stmtDefs S.defs S.dom S.tys L p.1 r
    | .imm .. => false) || stmtEntryOkFI S f L Φ p.1 p.2 || AliasGen.atEnterB f S.defs S.dom L p.1 p.2
  if ok then none else
  match locate f p.1 with
  | none => some s!"v{p.1}, a phi replaced by {repr p.2}, is not located at its block's entry: from some predecessor its operand is neither the one the replacement takes nor aliased to it, or the replacement is not in scope at the entry"
  | some (b, k, sw) =>
    match sw.dsts with
    | [_] =>
      if !(classOk (Cfg.declsOf f) sw.inst || pureOrFrameInv sw.inst) then
        some s!"v{p.1}, replaced by {repr p.2}, is {instKind sw.inst}, not a gep of a variable base with immediate indices, a sym_addr, an is_zero of a variable declared narrower than 256 bits, a pure instruction of one value, an agg.make, an extract_value with an immediate index, an obj.proj, an obj.index, a const.ref or a const.index"
      else if !Steps.useOk S.defs S.dom b k p.2 then
        some s!"{repr p.2} is not in scope where v{p.1} is defined (it does not dominate it, or comes after it)"
      else match p.2 with
        | .imm .. => some s!"v{p.1} is replaced by {repr p.2}, which no fold of immediates, comparison of a value with itself, identity or cancellation gives"
        | .var v => some s!"v{v} is not the same instruction as v{p.1} (another operand, index, symbol or type, read through the aliases), nor what an identity, a cancellation by an immediate, a shift by 0 of an integer, `sub x 0` or a cast round trip gives, nor a phi inserted for that instruction, so it cannot replace it"
    | _ => some s!"v{p.1}, replaced by {repr p.2}, has not exactly one result"

/-- Why the phi's fact `(x, i)` is not well formed (`phiOk`; `S`, `Scope.of f`), as a short reason. -/
def whyPhi (S : Scope) (f : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) (p : Nat × HInst) : Option String :=
  if phiOkFI S f L Φ p.1 p.2 then none else
  match f.blocks.findSome? fun b => (b.phis.find? (·.dst == p.1)).map (b, ·) with
  | none => some s!"v{p.1}, inserted for {instKind p.2}, is no phi"
  | some (b, ψ) =>
    if !pureCls p.2 then some s!"the phi v{p.1} is inserted for {instKind p.2}, not a pure instruction of one value, an agg.make, an extract_value with an immediate index, an obj.proj, an obj.index, a const.ref or a const.index"
    else if !(p.2.ops.all (Steps.useOk S.defs S.dom b.id 0)) then
      some s!"the phi v{p.1} is inserted for an instruction that reads a value not in scope at the entry of block{b.id}"
    else
      let bad := (f.blocks.filter (·.term.succs.contains b.id)).findSome? fun pb => ψ.incoming.findSome? fun q =>
        if q.2 != pb.id || targetOkFI f L Φ ψ.ty (p.2.mapOps (transOp b pb.id)) q.1 S then none else some (pb.id, q.1)
      match bad with
      | some (pb, a) => some s!"the operand {repr a} of the inserted phi v{p.1} from block{pb} is not the value of its instruction there ({repr (p.2.mapOps (transOp b pb))} read through the aliases)"
      | none => some s!"the phi v{p.1}: its fact is refused"

/-- Why `checkFunc structs globals syms f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Option String :=
  let f₁ := withPhis f f'
  let L := aliasesOfWith (Scope.of f₁) f₁.blockMap (AliasGen.phiMap f₁) (defMap f') f₁ f'
  let Φ := phisOf f f₁ L
  let S := Scope.of f₁
  let D := defMap f'
  let D₀ := defMap f
  if !hPre f₁ then some "the input with the phis the output inserts is not in strict SSA form (the input is not, or an operand of an inserted phi is not in scope at the end of its predecessor)"
  else if f'.blocks.map (·.id) != f.blocks.map (·.id) then some "the blocks differ (a block is added, removed or reordered)"
  else if !AddFresh.addOkB f f₁ then some "the phis the output inserts are not fresh phis in front of the phis of the input's blocks"
  else if f'.blocks.any (fun b => b.body.any fun s => s.dsts.any fun d => (D₀.find? d.1).isNone) then
    some "a statement is inserted (it defines a value the input lacks)"
  else
    (f₁.blocks.findSome? fun b => b.body.findSome? fun s =>
      if s.dsts.all (fun d => (D.find? d.1).isSome) then none else
      match s.dsts with
      | [(w, _)] => if classOk (Cfg.declsOf f₁) s.inst || pureOrFrameInv s.inst then none else
        some s!"v{w} is removed and is {instKind s.inst}, not a gep of a variable base with immediate indices, a sym_addr, an is_zero of a variable declared narrower than 256 bits, a pure instruction of one value, an agg.make, an extract_value with an immediate index, an obj.proj, an obj.index, a const.ref or a const.index"
      | _ => some "a removed statement has not exactly one result") <|>
    L.findSome? (whyEntry S f₁ L Φ) <|> Φ.findSome? (whyPhi S f₁ L Φ) <|>
    (AdceH.whyFuncS structs globals syms (mapFunc L f₁) f').map fun r =>
      s!"the output is not the input with the aliases substituted and the lost statements and phis removed (AdceH): {r}"

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses, as the function's
    name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs S'.module.globals S'.declared f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Gvn
