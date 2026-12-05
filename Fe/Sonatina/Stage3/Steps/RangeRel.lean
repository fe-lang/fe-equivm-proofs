import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Stage3.Steps.PureSpec
import Fe.Sonatina.Stage3.Steps.MemLegInv

/-!
# Comparisons decided by the definitions of their operands (`s3/rangerel`, `range_branch_simplify`)

An interval of each operand does not decide `lt (x + c) x` when the intervals of `x` and `x + c` overlap; the definition of the left
operand does: if the sum does not wrap, it is at least `x`.  `offOf f p q = some c` says that `p` is `q + c` modulo `2 ^ 256` by a
statement of `f`: `p = add q c`, `p = add c q`, or `q = sub p c`, with `c` an immediate of 256 bits below `2 ^ 256`.  The claims at the
comparison (integer or word, `ivOf`) exclude the wrap when a claim of `q` ends below `2 ^ 256 - c` or one of `p` starts at `c` or above (a
wrapped sum is below `c`); then `word p = word q + c` and `decideOff` gives the comparison (`decidedRel`).

Everything is read on the WORDS: `add` of a pointer `ptr b o` and `c` is `ptr b ((o + c) mod 2 ^ 256)`, whose word is the sum of the words
wrapped (`binVal_word`); `sub` with the pointer first likewise; a comparison reads the words of its operands.  So the rule holds for a
pointer operand whose word the claims bound, and it creates no claim, only the constant of an `i1`.

The value of a definition at the comparison is its value now: `DefFacts.DefPoint (Gvn.pureSpec c)` (a statement of one pure result whose
result is in scope holds the value of its instruction at the current state, by strict SSA and `State.Ext`), which the range client carries.
`decidedRel_sound` is the soundness, from it, the claims, and the fit of the environment (`BoundFit`: every word is below `2 ^ 256`).
-/

namespace Fe.Sonatina.Stage3.Place.RangeRel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureSupp pureVal pureVal_bin)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem ops_domAt)

/-! ## The definitions -/

/-- The statement of `f` that defines `x`, with its block and index. -/
def defOf (f : HFunc) (x : Nat) : Option (Nat × Nat × HStmt) :=
  f.blocks.findSome? fun b => (b.body.zipIdx.find? fun q => q.1.dsts.any (·.1 == x)).map fun q => (b.id, q.2, q.1)

theorem defOf_spec {f : HFunc} (hP : hPre f = true) {x ba ka : Nat} {s : HStmt} (h : defOf f x = some (ba, ka, s)) :
    ∃ blk, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ x ∈ s.dsts.map (·.1) := by
  obtain ⟨b, hbm, hb⟩ := List.exists_of_findSome?_eq_some h
  cases hq : b.body.zipIdx.find? (fun q => q.1.dsts.any (·.1 == x)) with
  | none => rw [hq] at hb; cases hb
  | some q =>
    rw [hq] at hb
    obtain ⟨s', k'⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    have hmem := List.mem_of_find?_eq_some hq
    have hany := List.find?_some hq
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨d, hd, rfl⟩ := hany
    exact ⟨b, hblock?_of_mem hP hbm, List.mem_zipIdx_iff_getElem?.mp hmem, List.mem_map_of_mem hd⟩

/-- `s` is `add q c` or `add c q` of one result, `c` an immediate of 256 bits below `2 ^ 256`: `c`. -/
def addImmOf (s : HStmt) (q : Nat) : Option Nat :=
  match s.dsts, s.inst with
  | [_], .base (.bin .add (.var y) (.imm 256 c)) => if y = q ∧ c < 2 ^ 256 then some c else none
  | [_], .base (.bin .add (.imm 256 c) (.var y)) => if y = q ∧ c < 2 ^ 256 then some c else none
  | _, _ => none

/-- `s` is `sub p c` of one result, `c` an immediate of 256 bits below `2 ^ 256`: `c`. -/
def subImmOf (s : HStmt) (p : Nat) : Option Nat :=
  match s.dsts, s.inst with
  | [_], .base (.bin .sub (.var y) (.imm 256 c)) => if y = p ∧ c < 2 ^ 256 then some c else none
  | _, _ => none

/-- `p` is `q + c` modulo `2 ^ 256` by a statement of `f`: `p = add q c`, `p = add c q`, or `q = sub p c`. -/
def offOf (f : HFunc) (p q : Nat) : Option Nat :=
  ((defOf f p).bind fun d => addImmOf d.2.2 q).or ((defOf f q).bind fun d => subImmOf d.2.2 p)

/-- The intervals the claims give `x`: the integer one and the word one. -/
def ivOf (F FW : RangeH.Facts) (x : Nat) : List Iv := (F.opIv (.var x)).toList ++ (FW.opIv (.var x)).toList

/-- `p = q + c` does not wrap: a claim of `q` ends below `2 ^ 256 - c`, or a claim of `p` starts at `c` or above. -/
def noWrap (F FW : RangeH.Facts) (p q c : Nat) : Bool :=
  (ivOf F FW q).any (fun i => i.hi + c < 2 ^ 256) || (ivOf F FW p).any (fun i => c ≤ i.lo)

/-- `op p q` where `word p = word q + c`. -/
def decideOff : CmpOp → Nat → Option Bool
  | .lt, _ => some false
  | .le, c => some (c == 0)
  | .gt, c => some (c != 0)
  | .ge, _ => some true
  | .eq, c => some (c == 0)
  | .ne, c => some (c != 0)
  | _, _ => none

/-- `op p q` where `word q = word p + c`. -/
def decideOffRev : CmpOp → Nat → Option Bool
  | .lt, c => some (c != 0)
  | .le, _ => some true
  | .gt, _ => some false
  | .ge, c => some (c == 0)
  | .eq, c => some (c == 0)
  | .ne, c => some (c != 0)
  | _, _ => none

/-- `op p q` decided by `p = q + c` without a wrap. -/
def relFwd (f : HFunc) (F FW : RangeH.Facts) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOf f p q with
  | some c => if noWrap F FW p q c then decideOff op c else none
  | none => none

/-- `op p q` decided by `q = p + c` without a wrap. -/
def relRev (f : HFunc) (F FW : RangeH.Facts) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOf f q p with
  | some c => if noWrap F FW q p c then decideOffRev op c else none
  | none => none

/-- The value of the comparison `v` the statement `s` makes, decided by the definition of one operand as the other plus an immediate,
    where the claims `F` (integer) and `FW` (words) before it exclude the wrap. -/
def decidedRel (f : HFunc) (F FW : RangeH.Facts) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.cmp op (.var p) (.var q)) => if v' = v then (relFwd f F FW op p q).or (relRev f F FW op p q) else none
  | _, _ => none

theorem decidedRel_dsts {f : HFunc} {F FW : RangeH.Facts} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedRel f F FW s v = some bb) :
    ∃ ty op p q, s.dsts = [(v, ty)] ∧ s.inst = .base (.cmp op (.var p) (.var q)) ∧
      (relFwd f F FW op p q).or (relRev f F FW op p q) = some bb := by
  unfold decidedRel at h
  split at h
  · rename_i v' ty op p q hsd hsi
    split at h
    · rename_i hv
      subst hv
      exact ⟨ty, op, p, q, hsd, hsi, h⟩
    · cases h
  · cases h

/-! ## Soundness -/

theorem decideOff_sound {op : CmpOp} {c wp wq : Nat} {t : Bool} (hd : decideOff op c = some t) (h : wp = wq + c) :
    op.eval 256 wp wq = t := by
  subst h
  cases op <;> simp only [decideOff, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
    rw [Bool.eq_iff_iff] <;> simp [CmpOp.eval, Nat.pos_iff_ne_zero]

theorem decideOffRev_sound {op : CmpOp} {c wp wq : Nat} {t : Bool} (hd : decideOffRev op c = some t) (h : wq = wp + c) :
    op.eval 256 wp wq = t := by
  subst h
  cases op <;> simp only [decideOffRev, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
    rw [Bool.eq_iff_iff] <;> simp [CmpOp.eval, Nat.pos_iff_ne_zero]

/-- A binary operation that gives a value has operands of one width. -/
theorem binVal_bits {st : H.State} {op : BinOp} {x y r : H.Val} (h : H.binVal st op x y = some r) : x.bits = y.bits := by
  unfold H.binVal at h
  by_contra hne
  have hb : (x.bits != y.bits) = true := bne_iff_ne.mpr hne
  simp [hb] at h

/-- The word of a scalar of 256 bits that fits is below `2 ^ 256`. -/
theorem word_lt {st : H.State} {X : H.Val} (hb : X.bits = 256) (hf : X.Fits) : st.word X < 2 ^ 256 := by
  cases X with
  | int bits n =>
    simp only [H.Val.bits] at hb
    subst hb
    exact hf
  | ptr b o => exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  | agg fs => simp [H.Val.bits] at hb
  | cref ty g p => simp [H.Val.bits] at hb

theorem addImmOf_spec {s : HStmt} {q c : Nat} (h : addImmOf s q = some c) :
    pureSupp s = true ∧ c < 2 ^ 256 ∧
      (s.inst = .base (.bin .add (.var q) (.imm 256 c)) ∨ s.inst = .base (.bin .add (.imm 256 c) (.var q))) := by
  rcases s with ⟨ds, i⟩
  unfold addImmOf at h
  simp only at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := hc
      cases h
      exact ⟨by simp [pureSupp, Gvn.pureOne], hlt, .inl rfl⟩
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := hc
      cases h
      exact ⟨by simp [pureSupp, Gvn.pureOne], hlt, .inr rfl⟩
    · cases h
  · cases h

theorem subImmOf_spec {s : HStmt} {p c : Nat} (h : subImmOf s p = some c) :
    pureSupp s = true ∧ c < 2 ^ 256 ∧ s.inst = .base (.bin .sub (.var p) (.imm 256 c)) := by
  rcases s with ⟨ds, i⟩
  unfold subImmOf at h
  simp only at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := hc
      cases h
      exact ⟨by simp [pureSupp, Gvn.pureOne], hlt, rfl⟩
    · cases h
  · cases h

/-- The value now of a definition whose result is in scope: its instruction's value at the state (`DefPoint`). -/
theorem defOf_val {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {e : HEnv} {st : H.State}
    (hd : DefPoint (pureSpec c) f b k e st) {t ba ka : Nat} {s : HStmt} (hdef : defOf f t = some (ba, ka, s))
    (hdom : DomAt f.skel f.dom b k t) (hsupp : pureSupp s = true) {T : H.Val} (hT : e[t]? = some T) :
    pureVal c e st s.inst = some T := by
  obtain ⟨blk, hblk, hs, ht⟩ := defOf_spec hP hdef
  obtain ⟨-, w, hw, hv⟩ := hd ba ka blk s hblk hs hsupp t ht hdom
  rw [hT] at hw
  cases hw
  exact hv

/-- What `offOf` says at a point where the definitions hold: the words of `p` and `q`, scalars of 256 bits, satisfy
    `word p ≡ word q + c` modulo `2 ^ 256`. -/
theorem offOf_word {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {e : HEnv} {st : H.State}
    (hd : DefPoint (pureSpec c) f b k e st) {p q n : Nat} (hp : DomAt f.skel f.dom b k p) (hq : DomAt f.skel f.dom b k q)
    (h : offOf f p q = some n) {X Y : H.Val} (hX : e[p]? = some X) (hY : e[q]? = some Y) :
    X.bits = 256 ∧ Y.bits = 256 ∧ n < 2 ^ 256 ∧ st.word X % 2 ^ 256 = (st.word Y + n) % 2 ^ 256 := by
  unfold offOf at h
  cases hA : (defOf f p).bind fun d => addImmOf d.2.2 q with
  | some n' =>
    rw [hA, Option.some_or] at h
    cases h
    obtain ⟨⟨ba, ka, s⟩, hdef, hadd⟩ := Option.bind_eq_some_iff.mp hA
    obtain ⟨hsupp, hlt, hsi⟩ := addImmOf_spec hadd
    have hv := defOf_val hP hd hdef hp hsupp hX
    rcases hsi with hsi | hsi <;> rw [hsi] at hv <;> obtain ⟨X', B, hX', -, hB, hbin⟩ := pureVal_bin hv
    · have hX'' : X' = Y := by simpa [H.evalOp, hY] using hX'.symm
      have hB' : B = .int 256 n := by simpa [H.evalOp] using hB.symm
      subst hX'' hB'
      have hYb : X'.bits = 256 := binVal_bits hbin
      obtain ⟨hXb, hw⟩ := RangeH.binVal_word hYb rfl hbin
      have h1 := wrap256_cast ((st.word X' : Int) + ((st.word (H.Val.int 256 n) : Nat) : Int))
      have h2 : st.word (H.Val.int 256 n) = n := rfl
      simp only [BinOp.eval] at hw
      refine ⟨hXb, hYb, hlt, ?_⟩
      rw [hw]
      omega
    · have hX'' : B = Y := by simpa [H.evalOp, hY] using hB.symm
      have hB' : X' = .int 256 n := by simpa [H.evalOp] using hX'.symm
      subst hX'' hB'
      have hYb : B.bits = 256 := (binVal_bits hbin).symm
      obtain ⟨hXb, hw⟩ := RangeH.binVal_word rfl hYb hbin
      have h1 := wrap256_cast (((st.word (H.Val.int 256 n) : Nat) : Int) + (st.word B : Int))
      have h2 : st.word (H.Val.int 256 n) = n := rfl
      simp only [BinOp.eval] at hw
      refine ⟨hXb, hYb, hlt, ?_⟩
      rw [hw]
      omega
  | none =>
    rw [hA, Option.none_or] at h
    obtain ⟨⟨ba, ka, s⟩, hdef, hsub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hsupp, hlt, hsi⟩ := subImmOf_spec hsub
    have hv := defOf_val hP hd hdef hq hsupp hY
    rw [hsi] at hv
    obtain ⟨X', B, hX', -, hB, hbin⟩ := pureVal_bin hv
    have hX'' : X' = X := by simpa [H.evalOp, hX] using hX'.symm
    have hB' : B = .int 256 n := by simpa [H.evalOp] using hB.symm
    subst hX'' hB'
    have hXb : X'.bits = 256 := binVal_bits hbin
    obtain ⟨hYb, hw⟩ := RangeH.binVal_word hXb rfl hbin
    have h1 := wrap256_cast ((st.word X' : Int) - ((st.word (H.Val.int 256 n) : Nat) : Int))
    have h2 : st.word (H.Val.int 256 n) = n := rfl
    simp only [BinOp.eval] at hw
    refine ⟨hXb, hYb, hlt, ?_⟩
    rw [hw]
    omega

/-- A claim of `x` bounds its word. -/
theorem ivOf_sat {F FW : RangeH.Facts} {e : HEnv} {st : H.State} (hF : F.Holds e) (hW : FW.WHolds st e) {x : Nat} {X : H.Val}
    (hX : e[x]? = some X) {i : Iv} (hi : i ∈ ivOf F FW x) : i.Sat (st.word X) := by
  unfold ivOf at hi
  rcases List.mem_append.mp hi with h | h
  · have h' : F.opIv (.var x) = some i := by simpa using h
    obtain ⟨n, hn, -, hs⟩ := Facts.holds_opIv hF h'
    have : X = .int 256 n := by simpa [H.evalOp, hX] using hn
    subst this
    exact hs
  · have h' : FW.opIv (.var x) = some i := by simpa using h
    obtain ⟨Y, hY, -, -, hs⟩ := Facts.wholds_opIv hW h'
    have : X = Y := by simpa [H.evalOp, hX] using hY
    subst this
    exact hs

/-- `noWrap` and the claims make the sum exact. -/
theorem noWrap_eq {F FW : RangeH.Facts} {e : HEnv} {st : H.State} (hF : F.Holds e) (hW : FW.WHolds st e) {p q n : Nat}
    {X Y : H.Val} (hX : e[p]? = some X) (hY : e[q]? = some Y) (hXl : st.word X < 2 ^ 256) (hYl : st.word Y < 2 ^ 256)
    (hrel : st.word X % 2 ^ 256 = (st.word Y + n) % 2 ^ 256) (hn : n < 2 ^ 256) (h : noWrap F FW p q n = true) :
    st.word X = st.word Y + n := by
  unfold noWrap at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp h
    have hs := ivOf_sat hF hW hY hi
    simp only [decide_eq_true_eq] at hc
    unfold Iv.Sat at hs
    omega
  · obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp h
    have hs := ivOf_sat hF hW hX hi
    simp only [decide_eq_true_eq] at hc
    unfold Iv.Sat at hs
    omega

theorem relFwd_spec {f : HFunc} {F FW : RangeH.Facts} {op : CmpOp} {p q : Nat} {t : Bool} (h : relFwd f F FW op p q = some t) :
    ∃ n, offOf f p q = some n ∧ noWrap F FW p q n = true ∧ decideOff op n = some t := by
  unfold relFwd at h
  split at h
  · rename_i n hn
    split at h
    · exact ⟨n, hn, ‹_›, h⟩
    · cases h
  · cases h

theorem relRev_spec {f : HFunc} {F FW : RangeH.Facts} {op : CmpOp} {p q : Nat} {t : Bool} (h : relRev f F FW op p q = some t) :
    ∃ n, offOf f q p = some n ∧ noWrap F FW q p n = true ∧ decideOffRev op n = some t := by
  unfold relRev at h
  split at h
  · rename_i n hn
    split at h
    · exact ⟨n, hn, ‹_›, h⟩
    · cases h
  · cases h

/-- A comparison the definitions of its operands decide gives that value: at a point where the definitions hold now
    (`DefPoint`), the integer claims and the claims about the words hold, and every value fits its kind. -/
theorem decidedRel_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {F FW : RangeH.Facts} {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hd : DefPoint (pureSpec c) f b k e st) (hF : F.Holds e) (hW : FW.WHolds st e) (hE : BoundFit e)
    (hdec : decidedRel f F FW s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, op, p, q, hsd, hsi, hrest⟩ := decidedRel_dsts hdec
  refine ⟨ty, hsd, ?_⟩
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases h with
    | ok hi => exact hi
    | alloca hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hsi] at hs'; cases hs'
  rw [hsi] at hi
  obtain ⟨X, Y, hX, hY, rfl⟩ := stepInst_cmp hi
  have hX' : e[p]? = some X := by simpa [H.evalOp] using hX
  have hY' : e[q]? = some Y := by simpa [H.evalOp] using hY
  have hdom := ops_domAt hP hb hr hs
  have hpd : DomAt f.skel f.dom b k p := hdom (.var p) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) p rfl
  have hqd : DomAt f.skel f.dom b k q := hdom (.var q) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) q rfl
  cases hfw : relFwd f F FW op p q with
  | some t =>
    rw [hfw, Option.some_or] at hrest
    cases hrest
    obtain ⟨n, hoff, hnw, hdo⟩ := relFwd_spec hfw
    obtain ⟨hXb, hYb, hn, hrel⟩ := offOf_word hP hd hpd hqd hoff hX' hY'
    have heq := noWrap_eq hF hW hX' hY' (word_lt hXb (hE _ _ hX')) (word_lt hYb (hE _ _ hY')) hrel hn hnw
    rw [hXb, decideOff_sound hdo heq]
  | none =>
    rw [hfw, Option.none_or] at hrest
    obtain ⟨n, hoff, hnw, hdo⟩ := relRev_spec hrest
    obtain ⟨hYb, hXb, hn, hrel⟩ := offOf_word hP hd hqd hpd hoff hY' hX'
    have heq := noWrap_eq hF hW hY' hX' (word_lt hYb (hE _ _ hY')) (word_lt hXb (hE _ _ hX')) hrel hn hnw
    rw [hXb, decideOffRev_sound hdo heq]

/-- A statement that is a call decides nothing. -/
theorem decidedRel_ne_call {f : HFunc} {F FW : RangeH.Facts} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedRel f F FW s v = some bb)
    {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) : False := by
  obtain ⟨ty, op, p, q, hsd, hsi', hor⟩ := decidedRel_dsts h
  rw [hsi] at hsi'
  cases hsi'

end Fe.Sonatina.Stage3.Place.RangeRel
