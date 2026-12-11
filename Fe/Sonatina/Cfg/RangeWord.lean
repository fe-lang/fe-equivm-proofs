import Fe.Sonatina.Cfg.RangeDecide
import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Cfg.PtrValid
import Fe.Sonatina.Cfg.RunFacts

/-!
# Claims of the word of a value (`s3/wordclaims`)

The range library (`Cfg/Range{Iv,Facts,Step,Edge,Hint,Decide}.lean`) claims that a value is an *integer* of 256 bits in an interval
(`Facts.Holds`).  In H an `i256` variable may hold a pointer, of which no such claim can be made, yet every comparison reads its
*word* (`State.word (.ptr b o) = (addrOf b + o) % 2 ^ 256`), and so does every binary operation that drops the pointer.  This file
reads the same claims, `Facts`, a second way: `Facts.WHolds st e F`, each listed value is a scalar of 256 bits (an integer of 256
bits or a pointer) whose word **at the state `st`** is in its interval, and each condition holds of the words.

* An integer claim is a word claim at every state (`Facts.Holds.word`).
* A word claim is kept along a run: the word of a value valid at the state's blocks does not change when the state extends
  (`Facts.WHolds.ext`, by `State.Ext.word`); so the claims are carried by a client of the alias layer at `SimInv.eqSubV`, which
  hands the client `EnvValid` and `State.Ext`.
* The word of a binary operation that is not a generic division, on two scalars of 256 bits, is `op.eval 256` of their words,
  whatever operand is a pointer (`binVal_word`): `binIv`'s rules hold of words unchanged.
* The transfer is the integer one (`stepFacts`, `refine`, `edgeFacts`, `enterFacts`, `decideCond`, `decidedBy`: the same
  definitions), and a single result bound at a 256-bit type (`Ty.word256`) that no rule bounds has the whole word, as has each result of a
  statement of several results (a call's, `ovf`'s) every declaration of whose id is at a 256-bit type (`wstep`); the entry
  block claims the whole word of the 256-bit parameters (`wentry`).  `Transfer.word` is this transfer for the hint functions of
  `Cfg/RangeHint.lean`, with the integer claims' derivation (`deriveHintT`, `wordHint`) and check (`hintOkW`).
  Their soundness at `WHolds`: `stepFacts_wholds`, `wstep_wholds`, `refine_wholds`, `edgeFacts_wholds`, `enterFacts_wholds`,
  `decideCond_wsound`, `decidedBy_wsound`.

A word claim never says that a value is an integer: `and x m` of a pointer `x` whose word is below `m` is the integer of the word, not
`x` (`ptrBin` keeps a pointer for the full mask only), so a mask or another identity that drops a pointer is no alias on a word claim.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A type whose values are scalars of 256 bits: `i256`, a pointer type, an object reference (`Val.fitsIn`: an integer of 256 bits or
    a pointer). -/
def _root_.Fe.Sonatina.Ty.word256 : Ty → Bool
  | .int n => n == 256
  | .ptr _ => true
  | .objRef _ => true
  | _ => false

/-- `x` is a scalar of 256 bits whose word at `st` is in `i`. -/
def WSat (st : H.State) (x : H.Val) (i : Iv) : Prop := x.bits = 256 ∧ st.word x < 2 ^ 256 ∧ i.Sat (st.word x)

/-- The condition holds of the words at `st`: its operands are scalars of 256 bits and `c` is the comparison of their words. -/
def Cond.WHolds (st : H.State) (e : HEnv) : Cond → Prop
  | .cmp c op a b => ∃ x y, evalOp e a = some x ∧ evalOp e b = some y ∧ x.bits = 256 ∧ y.bits = 256 ∧
      e[c]? = some (.int 1 (if op.eval 256 (st.word x) (st.word y) then 1 else 0))
  | .isZero c a => ∃ x, evalOp e a = some x ∧ x.bits = 256 ∧ e[c]? = some (.int 1 (if st.word x == 0 then 1 else 0))

/-- Every listed value is a scalar of 256 bits whose word at `st` is in its interval, and every condition holds of the words. -/
def Facts.WHolds (st : H.State) (e : HEnv) (F : Facts) : Prop :=
  (∀ v i, F.iv.lookup v = some i → ∃ x, e[v]? = some x ∧ WSat st x i) ∧ ∀ k ∈ F.cond, k.WHolds st e

/-! ## Integer claims, and the run -/

theorem wsat_int {st : H.State} {n : Nat} {i : Iv} (hn : n < 2 ^ 256) (hs : i.Sat n) : WSat st (.int 256 n) i :=
  ⟨rfl, hn, hs⟩

/-- An integer claim is a word claim at every state. -/
theorem Facts.Holds.word {F : Facts} {e : HEnv} (hF : F.Holds e) (st : H.State) : F.WHolds st e := by
  obtain ⟨hiv, hc⟩ := hF
  refine ⟨fun v i hl => ?_, fun k hk => ?_⟩
  · obtain ⟨n, hn, hlt, hs⟩ := hiv v i hl
    exact ⟨_, hn, wsat_int hlt hs⟩
  · have hkh := hc k hk
    cases k with
    | cmp c op a b =>
      obtain ⟨x, y, ha, hb, hcv⟩ := hkh
      exact ⟨_, _, ha, hb, rfl, rfl, hcv⟩
    | isZero c a =>
      obtain ⟨x, ha, hcv⟩ := hkh
      exact ⟨_, ha, rfl, hcv⟩

/-- The word of a value valid at the blocks of `st` is the same in a state that extends `st`. -/
theorem word_ext {st st' : H.State} (hext : st.Ext st') {x : H.Val} (hx : x.Valid st.blocks.size) :
    st'.word x = st.word x :=
  hext.word hx.inBlocks

theorem wsat_ext {st st' : H.State} (hext : st.Ext st') {x : H.Val} (hx : x.Valid st.blocks.size) {i : Iv}
    (h : WSat st x i) : WSat st' x i := by
  obtain ⟨hb, hlt, hs⟩ := h
  rw [← word_ext hext hx] at hlt hs
  exact ⟨hb, hlt, hs⟩

theorem Cond.WHolds.ext {st st' : H.State} {e : HEnv} (hV : EnvValid st.blocks.size e) (hext : st.Ext st') {k : Cond}
    (h : k.WHolds st e) : k.WHolds st' e := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, ha, hb, hx, hy, hcv⟩ := h
    refine ⟨x, y, ha, hb, hx, hy, ?_⟩
    rw [word_ext hext (evalOp_valid hV ha), word_ext hext (evalOp_valid hV hb)]
    exact hcv
  | isZero c a =>
    obtain ⟨x, ha, hx, hcv⟩ := h
    refine ⟨x, ha, hx, ?_⟩
    rw [word_ext hext (evalOp_valid hV ha)]
    exact hcv

/-- The claims about the words hold in a state that extends `st`, of an environment of values valid at `st`. -/
theorem Facts.WHolds.ext {F : Facts} {st st' : H.State} {e : HEnv} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (h : F.WHolds st e) : F.WHolds st' e := by
  obtain ⟨hiv, hc⟩ := h
  refine ⟨fun v i hl => ?_, fun k hk => (hc k hk).ext hV hext⟩
  obtain ⟨x, hx, hs⟩ := hiv v i hl
  exact ⟨x, hx, wsat_ext hext (hV v x hx) hs⟩

/-! ## The list operations -/

theorem Facts.wholds_erase {F : Facts} {st : H.State} {e e' : HEnv} {ds : List Nat} (hF : F.WHolds st e)
    (hframe : ∀ x, x ∉ ds → e'[x]? = e[x]?) : (F.erase ds).WHolds st e' := by
  obtain ⟨hiv, hc⟩ := hF
  refine And.intro (fun v i hl => ?_) (fun k hk => ?_)
  · obtain ⟨hf, hl'⟩ := lookup_filter_key (f := fun u => !ds.contains u) F.iv hl
    have hv : v ∉ ds := fun hmem => by simp [hmem] at hf
    obtain ⟨x, hx, hs⟩ := hiv v i hl'
    exact ⟨x, by rw [hframe v hv]; exact hx, hs⟩
  · obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    have hv : ∀ u ∈ k.vars, u ∉ ds := by
      intro u hu hud
      have hany : k.vars.any ds.contains = true :=
        List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr hud⟩
      simp [hany] at hk2
    have hfr : ∀ u ∈ k.vars, e'[u]? = e[u]? := fun u hu => hframe u (hv u hu)
    have hkh := hc k hk1
    cases k with
    | cmp c op a b =>
      obtain ⟨x, y, ha, hb, hx, hy, hcv⟩ := hkh
      have hA : evalOp e' a = evalOp e a :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      have hB : evalOp e' b = evalOp e b :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      exact ⟨x, y, hA.trans ha, hB.trans hb, hx, hy, (hfr c (by simp [Cond.vars])).trans hcv⟩
    | isZero c a =>
      obtain ⟨x, ha, hx, hcv⟩ := hkh
      have hA : evalOp e' a = evalOp e a :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      exact ⟨x, hA.trans ha, hx, (hfr c (by simp [Cond.vars])).trans hcv⟩

theorem Facts.wholds_erase_insert {F : Facts} {st : H.State} {e e' : HEnv} {v : Nat} {val : H.Val} (hF : F.WHolds st e)
    (he : e' = e.insert v val) : (F.erase [v]).WHolds st e' := by
  refine Facts.wholds_erase hF fun u hu => ?_
  have hne : ¬ v = u := fun h => hu (List.mem_singleton.mpr h.symm)
  rw [he, insert_get, ite_eq_right hne]

theorem Facts.wholds_mono {F : Facts} {G : List (Nat × Iv)} {st : H.State} {e : HEnv} (hF : F.WHolds st e)
    (h : Facts.impliesIv F.iv G = true) : Facts.WHolds st e ⟨G, []⟩ := by
  obtain ⟨hiv, -⟩ := hF
  refine And.intro (fun v i hl => ?_) (fun k hk => by simp at hk)
  have hmem : (v, i) ∈ G := lookup_mem hl
  unfold Facts.impliesIv at h
  have h1 : (match F.iv.lookup v with | some j => j.subset i | none => false) = true :=
    List.all_eq_true.mp h (v, i) hmem
  cases hlk : F.iv.lookup v with
  | none => simp [hlk] at h1
  | some j =>
    simp only [hlk] at h1
    obtain ⟨x, hx, hb, hlt, hs⟩ := hiv v j hlk
    exact ⟨x, hx, hb, hlt, Iv.sat_of_subset h1 hs⟩

theorem Facts.wholds_setIv {F : Facts} {st : H.State} {e : HEnv} {o : Operand} {i : Iv} (hF : F.WHolds st e)
    (h : ∀ v, o = .var v → ∃ x, e[v]? = some x ∧ WSat st x i) : (F.setIv o i).WHolds st e := by
  cases o with
  | imm w c => exact hF
  | var v =>
    obtain ⟨hiv, hc⟩ := hF
    refine And.intro (fun u j hl => ?_) hc
    by_cases huv : u = v
    · have hl' : ((v, i) :: F.iv).lookup u = some j := hl
      rw [huv, List.lookup_cons_self] at hl'
      obtain rfl : i = j := Option.some.inj hl'
      rw [huv]
      exact h v rfl
    · have hl' : ((v, i) :: F.iv).lookup u = some j := hl
      rw [lookup_cons_ne huv] at hl'
      exact hiv u j hl'

/-- Claims set one after another, each of which holds. -/
theorem Facts.wholds_setIvs {F : Facts} {st : H.State} {e : HEnv} :
    ∀ (l : List (Nat × Iv)), F.WHolds st e → (∀ p ∈ l, ∃ x, e[p.1]? = some x ∧ WSat st x p.2) →
      (l.foldr (fun p G => G.setIv (.var p.1) p.2) F).WHolds st e
  | [], hF, _ => hF
  | p :: l, hF, hl => by
    simp only [List.foldr_cons]
    exact Facts.wholds_setIv (Facts.wholds_setIvs l hF fun q hq => hl q (List.mem_cons_of_mem _ hq)) fun v hv => by
      obtain rfl := Operand.var.inj hv
      exact hl p (by simp)

theorem Facts.wholds_cons_cond {F : Facts} {st : H.State} {e : HEnv} {k : Cond} (hF : F.WHolds st e) (hk : k.WHolds st e) :
    Facts.WHolds st e ⟨F.iv, k :: F.cond⟩ := by
  obtain ⟨hiv, hc⟩ := hF
  refine And.intro hiv (fun k' hk' => ?_)
  rcases List.mem_cons.mp hk' with rfl | hm
  · exact hk
  · exact hc k' hm

/-- An operand with a claim is a scalar of 256 bits whose word is in the interval (an immediate of 256 bits: its value). -/
theorem Facts.wholds_opIv {F : Facts} {st : H.State} {e : HEnv} (hF : F.WHolds st e) {o : Operand} {i : Iv}
    (h : F.opIv o = some i) : ∃ x, evalOp e o = some x ∧ WSat st x i := by
  obtain ⟨hiv, -⟩ := hF
  cases o with
  | var v =>
    obtain ⟨x, hx, hs⟩ := hiv v i h
    exact ⟨x, by simp [evalOp, hx], hs⟩
  | imm w c =>
    by_cases hw : w = 256
    · subst hw
      have h' : F.opIv (.imm 256 c) = if c < 2 ^ 256 then some ⟨c, c⟩ else none := rfl
      rw [h'] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨_, by simp [evalOp], wsat_int hc Iv.sat_point⟩
      · cases h
    · have h' : F.opIv (.imm w c) = none := by simp [Facts.opIv]
      rw [h'] at h
      cases h

/-- The value of an operand with a claim is a scalar of 256 bits whose word is in the interval. -/
theorem wsat_of_eval {F : Facts} {st : H.State} {e : HEnv} {o : Operand} {i : Iv} {x : H.Val} (hF : F.WHolds st e)
    (hi : F.opIv o = some i) (hx : evalOp e o = some x) : WSat st x i := by
  obtain ⟨x', hx', hs⟩ := Facts.wholds_opIv hF hi
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  exact hs

/-! ## The word of a binary operation -/

/-- The word of `ptr b ((o + k) % 2 ^ 256)` (`ptrBin .add`) is the sum of the words, wrapped; the pointer first or second. -/
theorem word_add_r (A o k : Nat) :
    (A + (o + k) % 2 ^ 256) % 2 ^ 256 = wrap 256 (((A + o) % 2 ^ 256 : Nat) + (k : Int)) := by
  have h := wrap256_cast (((A + o) % 2 ^ 256 : Nat) + (k : Int))
  omega

theorem word_add_l (A o k : Nat) :
    (A + (o + k) % 2 ^ 256) % 2 ^ 256 = wrap 256 ((k : Int) + ((A + o) % 2 ^ 256 : Nat)) := by
  have h := wrap256_cast ((k : Int) + ((A + o) % 2 ^ 256 : Nat))
  omega

/-- The word of `ptr b ((o + (2 ^ 256 − k % 2 ^ 256)) % 2 ^ 256)` (`ptrBin .sub`, the pointer first) is the difference of the words,
    wrapped. -/
theorem word_sub_r (A o k : Nat) :
    (A + (o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = wrap 256 (((A + o) % 2 ^ 256 : Nat) - (k : Int)) := by
  have h := wrap256_cast (((A + o) % 2 ^ 256 : Nat) - (k : Int))
  omega

/-- The word of a binary operation (not a generic division) on two scalars of 256 bits is the operation on their words, whatever
    operand is a pointer: `ptrBin` keeps a pointer's origin exactly where the word of the result is that of the operation on the
    words (`add`, `sub` with the pointer first, `or`/`xor` with `0`, `and` with the full mask), and every other case computes on the
    words.  The result is a scalar of 256 bits. -/
theorem binVal_word {st : H.State} {op : BinOp} {x y r : H.Val} (hx : x.bits = 256) (hy : y.bits = 256)
    (h : H.binVal st op x y = some r) : r.bits = 256 ∧ st.word r = op.eval 256 (st.word x) (st.word y) := by
  have hg : op.generic = false := by
    cases hgo : op.generic
    · rfl
    · simp [H.binVal, hgo] at h
  have hM : (0 : Nat) < 2 ^ 256 := Nat.two_pow_pos 256
  cases x with
  | int bx a =>
    simp only [H.Val.bits] at hx
    subst hx
    cases y with
    | int bz b =>
      simp only [H.Val.bits] at hy
      subst hy
      simp [H.binVal, hg, H.Val.bits] at h
      subst h
      exact ⟨rfl, rfl⟩
    | ptr bl o =>
      have hb : H.binVal st op (.int 256 a) (.ptr bl o) =
          some ((H.ptrBin op bl o a false).getD (.int 256 (op.eval 256 a (st.word (.ptr bl o))))) := by
        simp [H.binVal, hg, H.Val.bits]
      rw [hb] at h
      obtain rfl := Option.some.inj h
      cases op <;> simp only [H.ptrBin, Option.getD_none, Option.getD_some] <;> try exact ⟨rfl, rfl⟩
      -- add
      · exact ⟨rfl, word_add_l _ _ _⟩
      -- and
      · split
        · rename_i ha0
          subst ha0
          refine ⟨rfl, ?_⟩
          simp only [Option.getD_some, H.State.word, H.Val.word, BinOp.eval]
          rw [Nat.and_comm]
          exact (Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ hM)).symm
        · exact ⟨rfl, rfl⟩
      -- or
      · split
        · rename_i ha0
          subst ha0
          refine ⟨rfl, ?_⟩
          simp [H.State.word, H.Val.word, BinOp.eval]
        · exact ⟨rfl, rfl⟩
      -- xor
      · split
        · rename_i ha0
          subst ha0
          refine ⟨rfl, ?_⟩
          simp [H.State.word, H.Val.word, BinOp.eval]
        · exact ⟨rfl, rfl⟩
    | agg fs => simp [H.Val.bits] at hy
    | cref ty g p => simp [H.Val.bits] at hy
  | ptr bl o =>
    cases y with
    | int bz k =>
      simp only [H.Val.bits] at hy
      subst hy
      have hb : H.binVal st op (.ptr bl o) (.int 256 k) =
          some ((H.ptrBin op bl o k true).getD (.int 256 (op.eval 256 (st.word (.ptr bl o)) k))) := by
        simp [H.binVal, hg, H.Val.bits]
      rw [hb] at h
      obtain rfl := Option.some.inj h
      cases op <;> simp only [H.ptrBin, Option.getD_none, Option.getD_some] <;> try exact ⟨rfl, rfl⟩
      -- add
      · exact ⟨rfl, word_add_r _ _ _⟩
      -- sub
      · exact ⟨rfl, word_sub_r _ _ _⟩
      -- and
      · split
        · rename_i hk0
          subst hk0
          refine ⟨rfl, ?_⟩
          simp only [Option.getD_some, H.State.word, H.Val.word, BinOp.eval]
          exact (Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ hM)).symm
        · exact ⟨rfl, rfl⟩
      -- or
      · split
        · rename_i hk0
          subst hk0
          refine ⟨rfl, ?_⟩
          simp [H.State.word, H.Val.word, BinOp.eval]
        · exact ⟨rfl, rfl⟩
      -- xor
      · split
        · rename_i hk0
          subst hk0
          refine ⟨rfl, ?_⟩
          simp [H.State.word, H.Val.word, BinOp.eval]
        · exact ⟨rfl, rfl⟩
    | ptr bl' o' =>
      simp [H.binVal, hg, H.Val.bits] at h
      subst h
      exact ⟨rfl, rfl⟩
    | agg fs => simp [H.Val.bits] at hy
    | cref ty g p => simp [H.Val.bits] at hy
  | agg fs => simp [H.Val.bits] at hx
  | cref ty g p => simp [H.Val.bits] at hx

/-- The word of a scalar of 256 bits bound to a declared type is a word: a pointer's always is, an integer's fits the type. -/
theorem bindVals_word_lt {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {x : H.Val} (st : H.State)
    (hx : x.bits = 256) (h : H.bindVals structs e [d] [x] = some e₁) : st.word x < 2 ^ 256 := by
  cases x with
  | int bits n =>
    simp only [H.Val.bits] at hx
    subst hx
    exact bindVals_int_lt h
  | ptr b o => exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  | agg fs => simp [H.Val.bits] at hx
  | cref ty g p => simp [H.Val.bits] at hx

/-- A result every declaration of whose id is at a 256-bit type, bound by `H.bindVals`: its value is a scalar of 256 bits, with
    the whole word (`Val.fitsIn`). -/
theorem bindVals_wtop {structs : List (String × List Ty)} {e e' : HEnv} {ds : List (Nat × Ty)} {vals : List H.Val}
    (st : H.State) (hbv : H.bindVals structs e ds vals = some e') {d : Nat × Ty} (hd : d ∈ ds)
    (hall : (ds.all fun q => q.1 != d.1 || q.2.word256) = true) : ∃ x, e'[d.1]? = some x ∧ WSat st x Iv.word := by
  obtain ⟨x, d', hd', hd1, hx, hfit⟩ := (DefinedH.bindVals_get hbv).2 d hd
  have hty : d'.2.word256 = true := by
    have := List.all_eq_true.mp hall d' hd'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · exact absurd hd1 h
    · exact h
  have hb : x.bits = 256 := by
    rcases d' with ⟨u, ty⟩
    cases x <;> cases ty <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.word256, Ty.fieldTys]
  have hlt : st.word x < 2 ^ 256 := by
    cases x with
    | int bits n =>
      rcases d' with ⟨u, ty⟩
      cases ty <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.word256, H.State.word, H.Val.word]
    | ptr b o => exact Nat.mod_lt _ (Nat.two_pow_pos 256)
    | agg fs => simp [H.Val.bits] at hb
    | cref ty g p => simp [H.Val.bits] at hb
  exact ⟨x, hx, hb, hlt, Iv.sat_word hlt⟩

/-! ## A statement -/

/-- The results of a statement of the results `ds` whose whole word is claimed: each every declaration of whose id is at a 256-bit
    type (`H.bindVals` typed it). -/
def wtops (ds : List (Nat × Ty)) : List (Nat × Iv) :=
  ds.filterMap fun d => if ds.all (fun q => q.1 != d.1 || q.2.word256) then some (d.1, Iv.word) else none

/-- The claims after the statement `s` about the words: the integer transfer (`stepFacts`); a single result bound at a 256-bit type
    that no rule bounds has the whole word, and so has each result of a statement of several results (a call's three, `ovf`'s two)
    every declaration of whose id is at a 256-bit type (`wtops`). -/
def wstep (F : Facts) (s : HStmt) : Facts :=
  match s.dsts with
  | [(v, ty)] => if (resultIv F s).isNone && ty.word256 then (stepFacts F s).setIv (.var v) Iv.word else stepFacts F s
  | ds => (wtops ds).foldr (fun p G => G.setIv (.var p.1) p.2) (stepFacts F s)

/-- A statement whose results no rule bounds: the claims about the other values, in the state after it. -/
theorem stepFacts_werase {structs : List (String × List Ty)} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hV : EnvValid st.blocks.size e) (hext : st.Ext st') (hF : F.WHolds st e)
    (hbv : H.bindVals structs e s.dsts vals = some e') (hr : resultIv F s = none) (hk : resultCond F s = none) :
    (stepFacts F s).WHolds st' e' := by
  rw [stepFacts_eq_erase hr hk]
  exact Facts.wholds_erase (hF.ext hV hext) (DefinedH.bindVals_get hbv).1

/-- A statement of one result that a rule gives an interval: its value is a scalar of 256 bits whose word is in it. -/
theorem stepFacts_wiv {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {i : Iv} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e)
    (hext : st.Ext st') (hF : F.WHolds st e) (hsd : s.dsts = [(v, ty)]) (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = some i) :
    (stepFacts F s).WHolds st' e' := by
  have hres : ∃ r, vals = [r] ∧ r.bits = 256 ∧ (st'.word r < 2 ^ 256 → i.Sat (st'.word r)) ∧ resultCond F s = none := by
    rcases resultIv_some hr with ⟨op, a, b, hsi, hcase⟩ | ⟨a, b, w, hsi, hdst, rfl⟩ | ⟨hsi, rfl⟩ |
        ⟨op, args, hsi, hw, rfl⟩ | ⟨sym, hsi, rfl⟩ | ⟨a, len, hsi, hlen, rfl⟩ <;>
      have hk : resultCond F s = none := resultCond_none (fun _ _ _ h => by rw [hsi] at h; cases h)
        (fun _ h => by rw [hsi] at h; cases h) <;>
      rw [hsi] at hi
    · obtain ⟨x, y, r, hxa, hyb, hbin, hvals, rfl⟩ := stepInst_bin hi
      rcases hcase with ⟨ia, ib, hia, hib, hcl⟩ | ⟨hop, hmi⟩ | ⟨hop, hsh⟩
      · obtain ⟨hxb, hxl, hxs⟩ := wsat_of_eval hF hia hxa
        obtain ⟨hyb', hyl, hys⟩ := wsat_of_eval hF hib hyb
        obtain ⟨hrb, hrw⟩ := binVal_word hxb hyb' hbin
        refine ⟨r, hvals, hrb, fun _ => ?_, hk⟩
        rw [hrw]
        rcases hcl with hbi | ⟨-, rfl⟩
        · exact binIv_sound hbi hxs hys hxl hyl
        · exact Iv.sat_word (eval_lt_two_pow256 hxl hyl)
      · subst hop
        obtain ⟨m, hm', rfl, hab⟩ := maskIv_eq hmi
        have hxy : y = .int 256 m ∨ x = .int 256 m := by
          rcases hab with rfl | rfl
          · left; simpa [evalOp] using hyb.symm
          · right; simpa [evalOp] using hxa.symm
        obtain ⟨n, rfl, hnm⟩ := binVal_and_mask hm' hbin hxy
        exact ⟨_, hvals, rfl, fun _ => ⟨Nat.zero_le _, hnm⟩, hk⟩
      · subst hop
        obtain ⟨k, rfl, rfl⟩ := shlImmIv_eq hsh
        obtain rfl : x = .int 256 k := by simpa [evalOp] using hxa.symm
        obtain ⟨n, rfl, -, hs⟩ := binVal_shl_imm hbin
        exact ⟨_, hvals, rfl, fun _ => hs, hk⟩
    · obtain ⟨x, y, r, hxa, hyb, hbin, hvals, -⟩ := stepInst_bin hi
      obtain ⟨bits, m, rfl, hm⟩ := binVal_evmByte hbin
      rw [hdst, hvals] at hbv
      obtain ⟨rfl, -⟩ := bindVals_i256 hbv
      exact ⟨_, hvals, rfl, fun _ => ⟨Nat.zero_le _, hm⟩, hk⟩
    · have hv := stepInst_calldataSize hi
      have hcf' : I.calldata.size < 2 ^ 64 := hcf
      have hu : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size := by
        have h1 : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size % 2 ^ 256 := rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨_, hv, rfl, fun _ => ?_, hk⟩
      show 0 ≤ (UInt256.ofNat I.calldata.size).toNat ∧ (UInt256.ofNat I.calldata.size).toNat ≤ 2 ^ 64 - 1
      omega
    · obtain ⟨vs, hvs⟩ := stepInst_evm hi
      obtain ⟨n, rfl, -⟩ := evmH_word hw hvs
      exact ⟨_, rfl, rfl, Iv.sat_word, hk⟩
    · obtain ⟨n, rfl⟩ := stepInst_symSize hi
      exact ⟨_, rfl, rfl, Iv.sat_word, hk⟩
    · obtain ⟨n, rfl, hn⟩ := stepInst_mloadBytes hi
      refine ⟨_, rfl, rfl, fun _ => ?_, hk⟩
      show 0 ≤ n ∧ n ≤ 2 ^ (8 * len) - 1
      omega
  obtain ⟨r, rfl, hrb, hs, hk⟩ := hres
  rw [hsd] at hbv
  have hlt := bindVals_word_lt st' hrb hbv
  have he' : e' = e.insert v r := bindVals_single_env hbv
  rw [stepFacts_single_iv hsd hr hk]
  refine Facts.wholds_setIv (o := .var v) (Facts.wholds_erase_insert (hF.ext hV hext) he') fun w hw => ?_
  obtain rfl := Operand.var.inj hw
  exact ⟨r, by rw [he', insert_get, ite_eq_left rfl], hrb, hlt, hs hlt⟩

/-- A comparison a statement makes on operands with claims: it holds of the words, in the state after it. -/
theorem stepFacts_wcond {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {ty : Ty} {k : Cond} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hF : F.WHolds st e) (hsd : s.dsts = [(v, ty)]) (hi : H.stepInst c I e st s.inst = .ok vals st')
    (hbv : H.bindVals c.structs e s.dsts vals = some e') (hr : resultIv F s = none)
    (hk : resultCond F s = some k) : (stepFacts F s).WHolds st' e' := by
  rw [stepFacts_single_cond hsd hr hk]
  rcases resultCond_some hsd hk with ⟨op, a, b, hsi, rfl, hsa, hsb, hna, hnb⟩ | ⟨a, hsi, rfl, hsa, hna⟩
  · rw [hsi] at hi
    obtain ⟨x, y, hxa, hyb, hvals⟩ := stepInst_cmp hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    rcases hib : F.opIv b with _ | ib
    · simp [hib] at hsb
    obtain ⟨hxb, -, -⟩ := wsat_of_eval hF hia hxa
    obtain ⟨hyb', -, -⟩ := wsat_of_eval hF hib hyb
    subst hvals
    have he' : e' = e.insert v (.int 1 (if op.eval x.bits (st.word x) (st.word y) then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.wholds_cons_cond (Facts.wholds_erase_insert (hF.ext hV hext) he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    have hB : evalOp e' b = evalOp e b := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hnb u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    refine ⟨x, y, hA.trans hxa, hB.trans hyb, hxb, hyb', ?_⟩
    rw [he', insert_get, ite_eq_left rfl, hxb, word_ext hext (evalOp_valid hV hxa), word_ext hext (evalOp_valid hV hyb)]
  · rw [hsi] at hi
    obtain ⟨x, hxa, hvals⟩ := stepInst_isZero hi
    rcases hia : F.opIv a with _ | ia
    · simp [hia] at hsa
    obtain ⟨hxb, -, -⟩ := wsat_of_eval hF hia hxa
    subst hvals
    have he' : e' = e.insert v (.int 1 (if st.word x == 0 then 1 else 0)) := by
      rw [hsd] at hbv
      exact bindVals_single_env hbv
    refine Facts.wholds_cons_cond (Facts.wholds_erase_insert (hF.ext hV hext) he') ?_
    have hA : evalOp e' a = evalOp e a := evalOp_frame fun u hu => by
      have hne : ¬ v = u := fun h => hna u hu h.symm
      rw [he', insert_get, ite_eq_right hne]
    refine ⟨x, hA.trans hxa, hxb, ?_⟩
    rw [he', insert_get, ite_eq_left rfl, word_ext hext (evalOp_valid hV hxa)]

/-- A statement that gives values and binds them: the claims about the words after it hold in the state after it, of an environment
    of values valid at the state before it, under the bound on the calldata. -/
theorem stepFacts_wholds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e) (hF : F.WHolds st e)
    (hs : Cfg.HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e') :
    (stepFacts F s).WHolds st' e' := by
  have hext := HStep.ext hs
  cases hs with
  | alloca hsi _ _ _ =>
    exact stepFacts_werase hV hext hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | objAlloc hsi _ _ _ =>
    exact stepFacts_werase hV hext hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | malloc hsi _ _ _ _ _ =>
    exact stepFacts_werase hV hext hF hbv (resultIv_none (fun _ _ _ => by simp [hsi]) fun h => by rw [hsi] at h; cases h)
      (resultCond_none (fun _ _ _ => by simp [hsi]) (fun _ => by simp [hsi]))
  | ok hi =>
    by_cases hsd : ∃ v ty, s.dsts = [(v, ty)]
    · obtain ⟨v, ty, hsd⟩ := hsd
      rcases hr : resultIv F s with _ | i
      · rcases hk : resultCond F s with _ | k
        · exact stepFacts_werase hV hext hF hbv hr hk
        · exact stepFacts_wcond hV hext hF hsd hi hbv hr hk
      · exact stepFacts_wiv hcf hV hext hF hsd hi hbv hr
    · rw [stepFacts_not_single fun v ty h => hsd ⟨v, ty, h⟩]
      exact Facts.wholds_erase (hF.ext hV hext) (DefinedH.bindVals_get hbv).1

/-- The integer transfer's claims, and the whole word for each result that `wstep` claims it of. -/
theorem wstep_of {F : Facts} {s : HStmt} {st : H.State} {e : HEnv} (h : (stepFacts F s).WHolds st e)
    (htop : ∀ d ∈ s.dsts, (s.dsts.all fun q => q.1 != d.1 || q.2.word256) = true →
      ∃ x, e[d.1]? = some x ∧ WSat st x Iv.word) :
    (wstep F s).WHolds st e := by
  unfold wstep
  generalize s.dsts = ds at htop ⊢
  split
  · rename_i v ty
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Facts.wholds_setIv h fun w hw => by
        obtain rfl := Operand.var.inj hw
        exact htop (v, ty) (by simp) (by simp [hc.2])
    · exact h
  · exact Facts.wholds_setIvs _ h fun p hp => by
      obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hp
      split at hf
      · rename_i hall
        cases hf
        exact htop d hd hall
      · cases hf

theorem wstep_wholds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e) (hF : F.WHolds st e)
    (hs : Cfg.HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e') :
    (wstep F s).WHolds st' e' :=
  wstep_of (stepFacts_wholds hcf hV hF hs hbv) fun _ hd hall => bindVals_wtop st' hbv hd hall

/-- A call that returns, whatever it returns, in a state that extends the one it was made in. -/
theorem wstep_wholds_call {structs : List (String × List Ty)} {F : Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {g : String} {as : List Operand} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hF : F.WHolds st e) (hsi : s.inst = .base (.call g as)) (hbv : H.bindVals structs e s.dsts vals = some e') :
    (wstep F s).WHolds st' e' := by
  have hr : resultIv F s = none :=
    resultIv_none (fun _ _ _ h => by rw [hsi] at h; cases h) fun h => by rw [hsi] at h; cases h
  have hk : resultCond F s = none :=
    resultCond_none (fun _ _ _ h => by rw [hsi] at h; cases h) fun _ h => by rw [hsi] at h; cases h
  exact wstep_of (stepFacts_werase hV hext hF hbv hr hk) fun _ hd hall => bindVals_wtop st' hbv hd hall

/-! ## An edge, a block's entry -/

theorem Cond.wholds_dst {st : H.State} {e : HEnv} {k : Cond} (hk : k.WHolds st e) :
    ∃ b : Bool, e[k.dst]? = some (.int 1 (if b then 1 else 0)) := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, -, -, -, -, hc⟩ := hk
    exact ⟨_, hc⟩
  | isZero c a =>
    obtain ⟨x, -, -, hc⟩ := hk
    exact ⟨_, hc⟩

theorem wholds_setIv_pair {F : Facts} {st : H.State} {e : HEnv} {a b : Operand} {ia ib ia' ib' : Iv} {x y : H.Val}
    (hF : F.WHolds st e) (hia : F.opIv a = some ia) (hib : F.opIv b = some ib) (hx : evalOp e a = some x)
    (hy : evalOp e b = some y) (hs : ia'.Sat (st.word x) ∧ ib'.Sat (st.word y)) :
    ((F.setIv a ia').setIv b ib').WHolds st e := by
  obtain ⟨hxb, hxl, -⟩ := wsat_of_eval hF hia hx
  obtain ⟨hyb, hyl, -⟩ := wsat_of_eval hF hib hy
  refine Facts.wholds_setIv (Facts.wholds_setIv hF fun v hv => ⟨x, ?_, hxb, hxl, hs.1⟩) fun v hv => ⟨y, ?_, hyb, hyl, hs.2⟩
  · rw [hv] at hx
    simpa [evalOp] using hx
  · rw [hv] at hy
    simpa [evalOp] using hy

/-- The comparison `k` has the value `pol`: the claims about the words after it hold. -/
theorem Facts.refine_wholds {F : Facts} {st : H.State} {e : HEnv} {k : Cond} {pol : Bool} (hF : F.WHolds st e)
    (hk : k.WHolds st e) (hpol : e[k.dst]? = some (.int 1 (if pol then 1 else 0))) : (F.refine k pol).WHolds st e := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, hx, hy, -, -, hc⟩ := hk
    have hev : op.eval 256 (st.word x) (st.word y) = pol :=
      ite_bool_inj (H.Val.int.inj (Option.some.inj (hc.symm.trans hpol))).2
    cases hia : F.opIv a with
    | none => simpa only [Facts.refine, hia] using hF
    | some ia =>
      cases hib : F.opIv b with
      | none => simpa only [Facts.refine, hia, hib] using hF
      | some ib =>
        obtain ⟨-, -, hsx⟩ := wsat_of_eval hF hia hx
        obtain ⟨-, -, hsy⟩ := wsat_of_eval hF hib hy
        cases op <;> cases pol <;> simp only [Facts.refine, hia, hib] <;> try exact hF
        all_goals first
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refLt_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refGe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refLe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refGt_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refEq_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact wholds_setIv_pair hF hia hib hx hy (Iv.refNe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
  | isZero c a =>
    obtain ⟨x, hx, -, hc⟩ := hk
    have hev : (st.word x == 0) = pol := ite_bool_inj (H.Val.int.inj (Option.some.inj (hc.symm.trans hpol))).2
    cases hia : F.opIv a with
    | none => simpa only [Facts.refine, hia] using hF
    | some ia =>
      obtain ⟨hxb, hxl, hsx⟩ := wsat_of_eval hF hia hx
      simp only [Facts.refine, hia]
      refine Facts.wholds_setIv hF fun v hv => ⟨x, ?_, hxb, hxl, ?_⟩
      · rw [hv] at hx
        simpa [evalOp] using hx
      · cases pol
        · have hx0 : st.word x ≠ 0 := by simpa using hev
          simp only [Iv.Sat] at hsx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, Iv.meet]
          omega
        · have hx0 : st.word x = 0 := by simpa using hev
          simp only [Iv.Sat] at hsx ⊢
          simp only [↓reduceIte, Iv.meet]
          omega

/-- Along an edge: a branch on a comparison the block made refines the claims about the words (a `goto` keeps the state). -/
theorem edgeFacts_wholds {I : ExecutionEnv} {F : Facts} {e : HEnv} {st : H.State} {t : HTerm} {dest : Nat}
    (hF : F.WHolds st e) (h : H.stepTerm I e st t = .goto dest) : (edgeFacts F t dest).WHolds st e := by
  by_cases ht : ∃ cv nz z, t = .base (.br (.var cv) nz z)
  · obtain ⟨cv, nz, z, rfl⟩ := ht
    by_cases hnz : nz = z
    · simpa only [edgeFacts, hnz, ↓reduceIte] using hF
    · simp only [edgeFacts, hnz, ↓reduceIte]
      cases hfind : F.cond.find? (·.dst == cv) with
      | none => simpa only [hfind] using hF
      | some k =>
        dsimp only
        have hk : k ∈ F.cond := List.mem_of_find?_eq_some hfind
        have hkd : k.dst = cv := by simpa using List.find?_some hfind
        have hkh := hF.2 k hk
        obtain ⟨b, hb⟩ := Cond.wholds_dst hkh
        have hb' := hb
        rw [hkd] at hb'
        cases b
        · simp [H.stepTerm, evalOp, hb', Val.isScalar, State.word, Val.word] at h
          subst h
          rw [ite_eq_right (fun h => hnz h.symm), ite_eq_left rfl]
          exact Facts.refine_wholds hF hkh hb
        · simp [H.stepTerm, evalOp, hb', Val.isScalar, State.word, Val.word] at h
          subst h
          rw [ite_eq_left rfl]
          exact Facts.refine_wholds hF hkh hb
  · have : edgeFacts F t dest = F := by
      cases t with
      | base b =>
        cases b with
        | br c nz z =>
          cases c with
          | var cv => exact absurd ⟨cv, nz, z, rfl⟩ ht
          | imm n m => rfl
        | _ => rfl
      | _ => rfl
    rw [this]
    exact hF

/-- Entering a block whose phis define distinct values: a phi's value is its operand's, of the same word. -/
theorem enterFacts_wholds {structs : List (String × List Ty)} {G : Facts} {st : H.State} {e e₁ : HEnv} {blk : HBlock}
    {p : Nat} (hG : G.WHolds st e) (hnd : (blk.phis.map (·.dst)).Nodup) (h : H.enter structs e (some p) blk = some e₁) :
    Facts.WHolds st e₁ ⟨enterFacts G blk p, []⟩ := by
  obtain ⟨vals, hm, hbind⟩ := enter_vals h
  have hframe := Fe.Sonatina.Stage3.Place.MemLeg.enter_get h
  refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
  unfold enterFacts at hl
  rcases lookup_append_some hl with hA | hB
  · obtain ⟨φ, hφ, hf⟩ := List.mem_filterMap.mp (lookup_mem hA)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hφ
    cases hfind : φ.incoming.find? (·.2 == p) with
    | none => simp [hfind] at hf
    | some oo =>
      obtain ⟨o, n⟩ := oo
      cases hiv : G.opIv o with
      | none => simp [hfind, hiv] at hf
      | some i' =>
        simp [hfind, hiv] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨x, hx, hs⟩ := Facts.wholds_opIv hG hiv
        have hvj := mapM_getElem?_eq _ blk.phis vals hm hj
        simp only [hfind, Option.bind_some] at hvj
        rw [hx] at hvj
        exact ⟨x, bindVals_at (by simpa [List.map_map, Function.comp_def] using hnd) hbind
          (j := j) (d := (φ.dst, φ.ty)) (by simp [hj]) hvj, hs⟩
  · exact (Facts.wholds_erase hG hframe).1 v i hB

/-! ## Decisions -/

theorem Facts.decideCmp_wsound {F : Facts} {st : H.State} {e : HEnv} (hF : F.WHolds st e) {op a b t}
    (h : F.decideCmp op a b = some t) :
    ∃ x y, evalOp e a = some x ∧ evalOp e b = some y ∧ op.eval 256 (st.word x) (st.word y) = t := by
  unfold Facts.decideCmp at h
  cases hia : F.opIv a with
  | none => simp [hia] at h
  | some ia =>
    cases hib : F.opIv b with
    | none => simp [hia, hib] at h
    | some ib =>
      simp only [hia, hib] at h
      obtain ⟨x, hx, -, -, hsx⟩ := Facts.wholds_opIv hF hia
      obtain ⟨y, hy, -, -, hsy⟩ := Facts.wholds_opIv hF hib
      exact ⟨x, y, hx, hy, Iv.decideCmp_sound hsx hsy h⟩

theorem Facts.decideIsZero_wsound {F : Facts} {st : H.State} {e : HEnv} (hF : F.WHolds st e) {a t}
    (h : F.decideIsZero a = some t) : ∃ x, evalOp e a = some x ∧ (st.word x == 0) = t := by
  unfold Facts.decideIsZero at h
  cases hia : F.opIv a with
  | none => simp [hia] at h
  | some i =>
    simp only [hia] at h
    obtain ⟨x, hx, -, -, hxl, hxh⟩ := Facts.wholds_opIv hF hia
    refine ⟨x, hx, ?_⟩
    split at h
    · cases h
      simp
      omega
    · split at h
      · cases h
        simp
        omega
      · cases h

/-- A comparison that the claims about the words decide has the value they say. -/
theorem decideCond_wsound {F : Facts} {st : H.State} {e : HEnv} {k : Cond} {bb : Bool} (hd : decideCond F k = some bb)
    (hF : F.WHolds st e) (hk : k.WHolds st e) : e[k.dst]? = some (.int 1 (if bb then 1 else 0)) := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, ha, hb, -, -, hc⟩ := hk
    obtain ⟨x', y', ha', hb', hev⟩ := Facts.decideCmp_wsound hF (show F.decideCmp op a b = some bb from hd)
    rw [ha] at ha'
    rw [hb] at hb'
    obtain rfl := Option.some.inj ha'
    obtain rfl := Option.some.inj hb'
    show e[c]? = _
    rw [hc, hev]
  | isZero c a =>
    obtain ⟨x, ha, -, hc⟩ := hk
    obtain ⟨x', ha', hev⟩ := Facts.decideIsZero_wsound hF (show F.decideIsZero a = some bb from hd)
    rw [ha] at ha'
    obtain rfl := Option.some.inj ha'
    show e[c]? = _
    rw [hc, hev]

/-- A statement the claims about the words decide gives that value. -/
theorem decidedBy_wsound {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {e e₁ : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v : Nat} {bb : Bool} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e)
    (hF : F.WHolds st e) (hd : decidedBy F s v = some bb) (h : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, hsd⟩ := decidedBy_dsts hd
  unfold decidedBy at hd
  simp only [hsd] at hd
  cases hk : resultCond F s with
  | none => simp [hk] at hd
  | some k =>
    simp only [hk, beq_self_eq_true, ite_true] at hd
    have hS := stepFacts_wholds hcf hV hF h hbv
    have hkH := hS.2 k (cond_mem_stepFacts hsd hk)
    have hdst : k.dst = v := by
      rcases resultCond_some hsd hk with ⟨op, a, b, -, rfl, -⟩ | ⟨a, -, rfl, -⟩ <;> rfl
    have hval := decideCond_wsound hd hS hkH
    rw [hdst] at hval
    refine ⟨ty, hsd, ?_⟩
    rw [hsd] at hbv
    rcases vals with _ | ⟨val, _ | ⟨v2, vs⟩⟩
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)
    · have he := bindVals_single_env hbv
      rw [he, insert_get] at hval
      simp only [ite_true] at hval
      rw [Option.some.injEq] at hval
      rw [hval]
    · exact absurd (AdceH.bindVals_iff.mp hbv).1 (by simp)

/-! ## The word claims of a function: the transfer `Transfer.word` of `Cfg/RangeHint.lean` -/

/-- The entry block claims the whole word for a parameter every declaration of whose id is at a 256-bit type (`H.bindVals` typed
    it). -/
def wentry (f : HFunc) : List (Nat × Iv) :=
  f.params.filterMap fun p => if f.params.all (fun q => q.1 != p.1 || q.2.word256) then some (p.1, Iv.word) else none

/-- The claims about the words: `wstep`, and the entry block claims `wentry`. -/
def Transfer.word : Transfer := ⟨wstep, wentry⟩

/-- The claims about the words before statement `k` of a block. -/
def factsTakeW (R : Hint) (blk : HBlock) (k : Nat) : Facts := factsTakeT .word R blk k

def exitFactsW (R : Hint) (blk : HBlock) : Facts := exitFactsT .word R blk

theorem factsTakeW_succ {R : Hint} {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsTakeW R blk (k + 1) = wstep (factsTakeW R blk k) s :=
  factsTakeT_succ hs

/-- The claims about the words are inductive. -/
def hintOkW (f : HFunc) (R : Hint) : Bool := hintOkT .word f R

theorem hintOkW_nodup {f : HFunc} {R : Hint} (h : hintOkW f R = true) {blk : HBlock} (hb : blk ∈ f.blocks) :
    (blk.phis.map (·.dst)).Nodup :=
  hintOkT_nodup h hb

theorem hintOkW_entry {f : HFunc} {R : Hint} (h : hintOkW f R = true) {e : HBlock} (he : f.blocks.head? = some e) :
    Facts.impliesIv (wentry f) (R.get e.id) = true :=
  hintOkT_entry h he

theorem hintOkW_pred {f : HFunc} {R : Hint} (h : hintOkW f R = true) {blk p : HBlock} (hb : blk ∈ f.blocks)
    (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    Facts.impliesIv (enterFacts (edgeFacts (exitFactsW R p) p.term blk.id) blk p.id) (R.get blk.id) = true :=
  hintOkT_pred h hb hp hr

/-- Where the integer claims of a function are inductive (by any transfer), no claim about the words is: the check `hintOkW` holds
    of the empty hint (the phis' check is `hintOkT`'s), so the word claims never make a checker refuse what it accepted on the
    integer claims. -/
theorem hintOkW_nil {T : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T f R = true) : hintOkW f [] = true := by
  refine List.all_eq_true.mpr fun blk hb => ?_
  have := hintOkT_nodup h hb
  simp [Steps.NatMap.find?_ofList, Facts.impliesIv, this]

/-- Map-backed `wstep` (`wstepM_sound`), avoiding redundant `resultIvM` evaluation. -/
def wstepM (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match s.dsts with
  | [(v, ty)] =>
    let M1 := stepFactsM target M s
    if (M1.getIv v).isNone && ty.word256 then M1.setIv (.var v) Iv.word
    else M1
  | ds => (wtops ds).foldr (fun p G => G.setIv (.var p.1) p.2) (stepFactsM target M s)

private theorem foldr_setIv_equiv {target : Option Nat} :
    ∀ (ps : List (Nat × Iv)) {M : FactsM} {F : Facts},
      M.Equiv target F →
      (ps.foldr (fun p G => G.setIv (.var p.1) p.2) M).Equiv target
        (ps.foldr (fun p G => G.setIv (.var p.1) p.2) F)
  | [], _, _, h => h
  | p :: ps, _, _, h => (foldr_setIv_equiv ps h).setIv_equiv (.var p.1) p.2

private theorem stepFacts_lookup_dst (F : Facts) (s : HStmt) {v : Nat} {ty : Ty} (hsd : s.dsts = [(v, ty)]) :
    (stepFacts F s).iv.lookup v = resultIv F s := by
  unfold stepFacts
  rw [hsd]
  dsimp only
  cases hr : resultIv F s with
  | some i =>
    cases resultCond F s <;> simp [List.lookup]
  | none =>
    have he : ((F.erase [(v, ty).1]).iv).lookup v = none := by
      have h1 : (FactsM.ofList F.iv).Equiv none ⟨F.iv, []⟩ := FactsM.ofList_equiv none F.iv
      have h2 := (h1.erase_equiv [v]).1 v
      rw [FactsM.getIv_erase] at h2
      simpa [Facts.erase] using h2.symm
    cases resultCond F s <;> simpa using he

theorem wstepM_sound : StepM.Sound wstepM .word := by
  intro target M F s h
  have hs := stepFactsM_equiv h s
  change (wstepM target M s).Equiv target (wstep F s)
  unfold wstepM wstep
  cases hsd : s.dsts with
  | nil => exact foldr_setIv_equiv _ hs
  | cons d ds =>
    cases ds with
    | cons d2 ds2 => exact foldr_setIv_equiv _ hs
    | nil =>
      rcases d with ⟨v, ty⟩
      have hget : (stepFactsM target M s).getIv v = resultIv F s := by
        rw [hs.1 v, stepFacts_lookup_dst F s hsd]
      simp only [hget]
      split
      · exact hs.setIv_equiv (.var v) Iv.word
      · exact hs

/-- The claims about the words of `f`, derived and checked with map-backed `wstepM` reusing `pre.reach` and `pre.preds` (`wordHintWith_ok`). -/
def wordHintWith (f : HFunc) (pre : HintPre) (record : Hint) : Hint :=
  let RW := deriveHintTM wstepM .word f pre record
  if hintOkWithM wstepM .word f pre.reach pre.preds RW then RW else []

theorem wordHintWith_ok {T : Transfer} {f : HFunc} {pre : HintPre} {R record : Hint} (hP : Cfg.hPre f = true)
    (hr : pre.reach = f.dom.reach) (hp : pre.preds = predMap f) (h : hintOkT T f R = true) :
    hintOkW f (wordHintWith f pre record) = true := by
  unfold wordHintWith
  dsimp only
  split
  · rename_i hc
    rw [hr, hp] at hc
    exact hintOkT_of_hintOkWithM_hPre wstepM_sound hP hc
  · exact hintOkW_nil h

/-- The claims about the words of `f`, found as the integer ones are (`deriveHintT`: the record-free claims met with those seeded by the
    record, so that the record only adds), and checked (`hintOkW`); the empty hint if the result is not inductive (`hintOkW_nil`).
    `pre` is `hintPre f`, which a check computes once for the integer and the word claims. -/
def wordHint (f : HFunc) (pre : HintPre) (record : Hint) : Hint :=
  let RW := deriveHintT .word f pre record
  if hintOkW f RW then RW else []

theorem wordHint_ok {T : Transfer} {f : HFunc} {pre : HintPre} {R record : Hint} (h : hintOkT T f R = true) :
    hintOkW f (wordHint f pre record) = true := by
  unfold wordHint
  dsimp only
  split
  · assumption
  · exact hintOkW_nil h

end Fe.Sonatina.Cfg.RangeH
