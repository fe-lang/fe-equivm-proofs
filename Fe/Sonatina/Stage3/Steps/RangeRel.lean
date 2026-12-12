import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck
import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Cfg.Scope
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
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem ops_domAt stmtAt_of_hblock)

/-! ## The definitions -/

/-- The statement of `f` that defines `x`, with its block and index. -/
def defOf (f : HFunc) (x : Nat) : Option (Nat × Nat × HStmt) :=
  f.blocks.findSome? fun b => (b.body.zipIdx.find? fun q => q.1.dsts.any (·.1 == x)).map fun q => (b.id, q.2, q.1)

theorem defMap_find?_eq_defOf (f : HFunc) (x : Nat) : f.defMap.find? x = defOf f x :=
  HFunc.defMap_find? f x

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

/-- `p` is `q + c` modulo `2 ^ 256` by a statement of `f`: `p = add q c`, `p = add c q`, or `q = sub p c`. -/
def offOf (f : HFunc) (p q : Nat) : Option Nat :=
  ((defOf f p).bind fun d => addImmOf d.2.2 q).or ((defOf f q).bind fun d => subImmOf d.2.2 p)

/-- The intervals the claims give `x`: the integer one and the word one. -/
def ivOf (F FW : RangeH.Facts) (x : Nat) : List Iv := (F.opIv (.var x)).toList ++ (FW.opIv (.var x)).toList

/-- `p = q + c` does not wrap: a claim of `q` ends below `2 ^ 256 - c`, or a claim of `p` starts at `c` or above. -/
def noWrap (F FW : RangeH.Facts) (p q c : Nat) : Bool :=
  (ivOf F FW q).any (fun i => i.hi + c < 2 ^ 256) || (ivOf F FW p).any (fun i => c ≤ i.lo)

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

def relFwdM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.Facts) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOfM dm p q with
  | some c => if noWrap F FW p q c then decideOff op c else none
  | none => none

def relRevM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.Facts) (op : CmpOp) (p q : Nat) : Option Bool :=
  match offOfM dm q p with
  | some c => if noWrap F FW q p c then decideOffRev op c else none
  | none => none

def decidedRelM (dm : Steps.NatMap (Nat × Nat × HStmt)) (F FW : RangeH.Facts) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.cmp op (.var p) (.var q)) => if v' = v then (relFwdM dm F FW op p q).or (relRevM dm F FW op p q) else none
  | _, _ => none

theorem decidedRelM_eq (f : HFunc) (F FW : RangeH.Facts) (s : HStmt) (v : Nat) :
    decidedRelM f.defMap F FW s v = decidedRel f F FW s v := by
  have hoff : ∀ p q, offOfM f.defMap p q = offOf f p q := fun p q => by
    simp [offOfM, offOf, defMap_find?_eq_defOf]
  simp only [decidedRelM, decidedRel, relFwdM, relFwd, relRevM, relRev, hoff]

theorem noWrapM_eq {t1 t2 : Option Nat} {FM FWM : RangeH.FactsM} {F FW : RangeH.Facts}
    (h1 : FM.Equiv t1 F) (h2 : FWM.Equiv t2 FW) (p q c : Nat) :
    noWrapM FM FWM p q c = noWrap F FW p q c := by
  have h1q : FM.getIv q = F.opIv (.var q) := h1.1 q
  have h2q : FWM.getIv q = FW.opIv (.var q) := h2.1 q
  have h1p : FM.getIv p = F.opIv (.var p) := h1.1 p
  have h2p : FWM.getIv p = FW.opIv (.var p) := h2.1 p
  unfold noWrapM noWrap ivOf
  rw [h1q, h2q, h1p, h2p]
  cases F.opIv (.var q) <;> cases FW.opIv (.var q) <;> cases F.opIv (.var p) <;> cases FW.opIv (.var p) <;>
    simp [Bool.or_assoc]

theorem decidedRelFM_eq {t1 t2 : Option Nat} {FM FWM : RangeH.FactsM} {F FW : RangeH.Facts}
    (h1 : FM.Equiv t1 F) (h2 : FWM.Equiv t2 FW) (f : HFunc) (s : HStmt) (v : Nat) :
    decidedRelFM f.defMap FM FWM s v = decidedRel f F FW s v := by
  rw [← decidedRelM_eq]
  have hfwd : ∀ op p q, relFwdFM f.defMap FM FWM op p q = relFwdM f.defMap F FW op p q := fun op p q => by
    simp only [relFwdFM, relFwdM, noWrapM_eq h1 h2]; rfl
  have hrev : ∀ op p q, relRevFM f.defMap FM FWM op p q = relRevM f.defMap F FW op p q := fun op p q => by
    simp only [relRevFM, relRevM, noWrapM_eq h1 h2]; rfl
  unfold decidedRelFM decidedRelM
  cases s.dsts with
  | nil => rfl
  | cons d ds =>
    cases ds with
    | cons _ _ => rfl
    | nil =>
      cases s.inst with
      | base bi =>
        cases bi with
        | cmp op a b =>
          cases a <;> cases b <;> try rfl
          dsimp only
          split
          · rw [hfwd, hrev]; cases relFwdM f.defMap F FW op _ _ <;> rfl
          · rfl
        | _ => rfl
      | _ => rfl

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

/-! ## Alignment: a mask below `2 ^ t` of a multiple of `2 ^ t`

`v = is_zero a` with `a = and x m` is true when `x`'s word is a multiple of `2 ^ t` and `m < 2 ^ t`.  `tzOf f n x` is such a `t` by the
definitions (`n` levels): an immediate's trailing zero bits, `shl k y` adds `k` to `y`'s, `add c y` with an immediate `c` keeps the fewer.
Anything else (a parameter, a phi, a load, a call, a pointer) has none: nothing is assumed about the addresses of the blocks. -/

theorem tzNat_dvd : ∀ n c, 2 ^ tzNat n c ∣ c
  | 0, c => by simp [tzNat]
  | n + 1, c => by
    unfold tzNat
    split
    · obtain ⟨q, hq⟩ := tzNat_dvd n (c / 2)
      refine ⟨q, ?_⟩
      have h2 : 2 ^ tzNat n (c / 2) * 2 * q = 2 * (2 ^ tzNat n (c / 2) * q) := by ring
      rw [Nat.pow_succ, h2, ← hq]
      omega
    · simp

theorem tzNat_le : ∀ n c, tzNat n c ≤ n
  | 0, c => by simp [tzNat]
  | n + 1, c => by
    unfold tzNat
    split
    · have := tzNat_le n (c / 2)
      omega
    · omega

/-- Known low zero bits of the word of `o` by the definitions of `f`, `n` levels. -/
def tzOf (f : HFunc) : Nat → Operand → Nat
  | 0, _ => 0
  | _ + 1, .imm 256 c => tzNat 256 c
  | _ + 1, .imm _ _ => 0
  | n + 1, .var x =>
    match defOf f x with
    | some (_, _, s) => tzStmt (tzOf f n) s
    | none => 0

/-- `a` is `and x m` (either order) with `m` an immediate below `2 ^ t`, `t` the known low zero bits of `x`: its word is 0. -/
def alignedZero (f : HFunc) (a : Nat) : Bool :=
  match defOf f a with
  | some (_, _, s) => match s.dsts, s.inst with
    | [_], .base (.bin .and x (.imm 256 m)) => decide (m < 2 ^ tzOf f tzDepth x)
    | [_], .base (.bin .and (.imm 256 m) x) => decide (m < 2 ^ tzOf f tzDepth x)
    | _, _ => false
  | none => false

/-- `v = is_zero a` where `a` is a mask below the known low zero bits of its operand: true. -/
def decidedAlign (f : HFunc) (s : HStmt) (v : Nat) : Option Bool :=
  match s.dsts, s.inst with
  | [(v', _)], .base (.isZero (.var a)) => if v' = v ∧ alignedZero f a = true then some true else none
  | _, _ => none

theorem tzOfM_eq (f : HFunc) : ∀ n o, tzOfM f.defMap n o = tzOf f n o
  | 0, _ => rfl
  | _ + 1, .imm w _ => by
    by_cases h : w = 256
    · subst h; rfl
    · simp [tzOfM, tzOf]
  | n + 1, .var x => by
    simp only [tzOfM, tzOf, defMap_find?_eq_defOf]
    cases defOf f x with
    | none => rfl
    | some d =>
      have ih : tzOfM f.defMap n = tzOf f n := funext (tzOfM_eq f n)
      rw [ih]

theorem decidedAlignM_eq (f : HFunc) (s : HStmt) (v : Nat) :
    decidedAlignM f.defMap s v = decidedAlign f s v := by
  have htz : tzOfM f.defMap tzDepth = tzOf f tzDepth := funext (tzOfM_eq f tzDepth)
  have ha : ∀ a, alignedZeroM f.defMap a = alignedZero f a := fun a => by
    simp only [alignedZeroM, alignedZero, defMap_find?_eq_defOf, htz]; rfl
  simp only [decidedAlignM, decidedAlign, ha]; rfl

theorem decidedAlign_spec {f : HFunc} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedAlign f s v = some bb) :
    ∃ ty a, s.dsts = [(v, ty)] ∧ s.inst = .base (.isZero (.var a)) ∧ alignedZero f a = true ∧ bb = true := by
  unfold decidedAlign at h
  split at h
  · rename_i v' ty a hsd hsi
    split at h
    · rename_i hc
      obtain ⟨rfl, hz⟩ := hc
      cases h
      exact ⟨ty, a, hsd, hsi, hz, rfl⟩
    · cases h
  · cases h

theorem decidedAlign_ne_call {f : HFunc} {s : HStmt} {v : Nat} {bb : Bool} (h : decidedAlign f s v = some bb) {g : String}
    {as : List Operand} (hsi : s.inst = .base (.call g as)) : False := by
  obtain ⟨ty, a, hsd, hsi', hz, hb⟩ := decidedAlign_spec h
  rw [hsi] at hsi'
  cases hsi'

/-- `2 ^ t` divides the remainder by `2 ^ 256` of a multiple of `2 ^ t`, for `t ≤ 256`. -/
theorem dvd_mod256 {t n : Nat} (ht : t ≤ 256) (h : 2 ^ t ∣ n) : 2 ^ t ∣ n % 2 ^ 256 :=
  (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 ht)).2 h

/-- A multiple of `2 ^ t` and a mask below `2 ^ t` have no bit in common. -/
theorem and_eq_zero_of_dvd {t w m : Nat} (hw : 2 ^ t ∣ w) (hm : m < 2 ^ t) : w &&& m = 0 := by
  have h1 : m &&& (2 ^ t - 1) = m := Nat.and_two_pow_sub_one_of_lt_two_pow hm
  have h2 : w &&& (2 ^ t - 1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd hw
  rw [← h1, Nat.and_comm m, ← Nat.and_assoc, h2, Nat.zero_and]

/-- What `tzStmt` says of the value of a statement, from what its operands' words are multiples of. -/
theorem tzStmt_dvd {c : H.Ctx} {e : HEnv} {st : H.State} {s : HStmt} {X : H.Val} {tz : Operand → Nat}
    (hv : pureSupp s = true → pureVal c e st s.inst = some X)
    (hop : pureSupp s = true → ∀ y, y ∈ s.inst.ops → ∀ Y, H.evalOp e y = some Y → Y.bits = 256 → 2 ^ tz y ∣ st.word Y) :
    2 ^ tzStmt tz s ∣ st.word X := by
  unfold tzStmt
  split
  · rename_i d k y hsd hsi
    have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, Gvn.pureOne]
    have hv' := hv hsupp
    rw [hsi] at hv'
    obtain ⟨A, Y, hA, -, hY, hbin⟩ := pureVal_bin hv'
    obtain rfl : A = .int 256 k := by simpa [H.evalOp] using hA.symm
    have hYb : Y.bits = 256 := (binVal_bits hbin).symm
    obtain ⟨-, hw⟩ := RangeH.binVal_word rfl hYb hbin
    have ih := hop hsupp y (by simp [hsi, H.HInst.ops, Inst.args]) Y hY hYb
    have h2 : st.word (H.Val.int 256 k) = k := rfl
    rw [hw, h2]
    split
    · rename_i hk
      have hlt : ¬ k ≥ 256 := by omega
      simp only [BinOp.eval, ite_eq_right hlt]
      have h1 := wrap256_cast ((st.word Y <<< k : Nat) : Int)
      have heq : wrap 256 ((st.word Y <<< k : Nat) : Int) = (st.word Y <<< k) % 2 ^ 256 := by omega
      rw [heq]
      refine dvd_mod256 (Nat.min_le_left _ _) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)) ?_)
      rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ k)]
      exact Nat.mul_dvd_mul_right ih _
    · rename_i hk
      have hge : k ≥ 256 := by omega
      simp [BinOp.eval, hge]
  · rename_i d cc y hsd hsi
    have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, Gvn.pureOne]
    have hv' := hv hsupp
    rw [hsi] at hv'
    obtain ⟨A, Y, hA, -, hY, hbin⟩ := pureVal_bin hv'
    obtain rfl : A = .int 256 cc := by simpa [H.evalOp] using hA.symm
    have hYb : Y.bits = 256 := (binVal_bits hbin).symm
    obtain ⟨-, hw⟩ := RangeH.binVal_word rfl hYb hbin
    have ih := hop hsupp y (by simp [hsi, H.HInst.ops, Inst.args]) Y hY hYb
    have h2 : st.word (H.Val.int 256 cc) = cc := rfl
    rw [hw, h2]
    simp only [BinOp.eval]
    have h1 := wrap256_cast ((cc : Int) + (st.word Y : Int))
    have heq : wrap 256 ((cc : Int) + (st.word Y : Int)) = (cc + st.word Y) % 2 ^ 256 := by omega
    rw [heq]
    refine dvd_mod256 (le_trans (Nat.min_le_left _ _) (tzNat_le 256 cc)) (Nat.dvd_add ?_ ?_)
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) (tzNat_dvd 256 cc)
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)) ih
  · rename_i d x cc hsd hsi
    have hsupp : pureSupp s = true := by simp [pureSupp, hsd, hsi, Gvn.pureOne]
    have hv' := hv hsupp
    rw [hsi] at hv'
    obtain ⟨Y, B, hY, -, hB, hbin⟩ := pureVal_bin hv'
    obtain rfl : B = .int 256 cc := by simpa [H.evalOp] using hB.symm
    have hYb : Y.bits = 256 := binVal_bits hbin
    obtain ⟨-, hw⟩ := RangeH.binVal_word hYb rfl hbin
    have ih := hop hsupp (.var x) (by simp [hsi, H.HInst.ops, Inst.args]) Y hY hYb
    have h2 : st.word (H.Val.int 256 cc) = cc := rfl
    rw [hw, h2]
    simp only [BinOp.eval]
    have h1 := wrap256_cast ((st.word Y : Int) + (cc : Int))
    have heq : wrap 256 ((st.word Y : Int) + (cc : Int)) = (st.word Y + cc) % 2 ^ 256 := by omega
    rw [heq]
    refine dvd_mod256 (le_trans (Nat.min_le_left _ _) (tzNat_le 256 cc)) (Nat.dvd_add ?_ ?_)
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)) ih
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) (tzNat_dvd 256 cc)
  · simp

/-- The operands of a definition whose result is in scope are in scope, where they are defined by a statement. -/
theorem defOf_op_dom {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st) {x ba ka : Nat}
    {s : HStmt} (hdef : defOf f x = some (ba, ka, s)) (hsupp : pureSupp s = true) (hx : DomAt f.skel f.dom b k x) {y : Nat}
    (hy : Operand.var y ∈ s.inst.ops) {d : Nat × Nat × HStmt} (hdy : defOf f y = some d) : DomAt f.skel f.dom b k y := by
  obtain ⟨bx, hbx, hsx, hxm⟩ := defOf_spec hP hdef
  obtain ⟨hops, -⟩ := hd ba ka bx s hbx hsx hsupp x hxm hx
  obtain ⟨by', ky, sy⟩ := d
  obtain ⟨bly, hbly, hsy, hym⟩ := defOf_spec hP hdy
  exact MemLeg.domAt_trans hP hr hb (stmtAt_of_hblock hbx hsx hxm) (stmtAt_of_hblock hbly hsy hym)
    (hops _ hy y rfl) hx

/-- What `tzOf` says at a point where the definitions hold: `2 ^ t` divides the word of a scalar of 256 bits. -/
theorem tzOf_dvd {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hd : DefPoint (pureSpec c) f b k e st) :
    ∀ (n : Nat) (o : Operand) (X : H.Val), (∀ x d, o = .var x → defOf f x = some d → DomAt f.skel f.dom b k x) →
      H.evalOp e o = some X → X.bits = 256 → 2 ^ tzOf f n o ∣ st.word X
  | 0, _, _, _, _, _ => by simp [tzOf]
  | n + 1, .imm w m, X, _, hX, _ => by
    by_cases hw : w = 256
    · subst hw
      obtain rfl : X = .int 256 m := by simpa [H.evalOp] using hX.symm
      simp only [tzOf]
      exact tzNat_dvd 256 m
    · simp [tzOf]
  | n + 1, .var x, X, hdom, hX, hXb => by
    have hXe : e[x]? = some X := by simpa [H.evalOp] using hX
    cases hdef : defOf f x with
    | none => simp [tzOf, hdef]
    | some d =>
      obtain ⟨ba, ka, s⟩ := d
      have hx := hdom x _ rfl hdef
      simp only [tzOf, hdef]
      exact tzStmt_dvd (fun hsupp => defOf_val hP hd hdef hx hsupp hXe)
        (fun hsupp y hy Y hY hYb => tzOf_dvd hP hb hr hd n y Y (fun x' d' hyx hdy => by
          subst hyx
          exact defOf_op_dom hP hb hr hd hdef hsupp hx hy hdy) hY hYb)

/-- A comparison decided by the alignment of a masked value gives that value. -/
theorem decidedAlign_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hd : DefPoint (pureSpec c) f b k e st) (hdec : decidedAlign f s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, a, hsd, hsi, hz, rfl⟩ := decidedAlign_spec hdec
  refine ⟨ty, hsd, ?_⟩
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases h with
    | ok hi => exact hi
    | alloca hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hsi] at hs'; cases hs'
  rw [hsi] at hi
  obtain ⟨A, hA, rfl⟩ := stepInst_isZero hi
  have hAe : e[a]? = some A := by simpa [H.evalOp] using hA
  have hadom : DomAt f.skel f.dom b k a :=
    ops_domAt hP hb hr hs (.var a) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) a rfl
  -- the mask's word is 0
  have h0 : ∀ {ba ka : Nat} {sa : HStmt} {x : Operand} {m : Nat}, defOf f a = some (ba, ka, sa) → pureSupp sa = true →
      (sa.inst = .base (.bin .and x (.imm 256 m)) ∨ sa.inst = .base (.bin .and (.imm 256 m) x)) →
      m < 2 ^ tzOf f tzDepth x → st.word A = 0 := by
    intro ba ka sa x m hdef hsupp hsi' hm
    have hv := defOf_val hP hd hdef hadom hsupp hAe
    have hxs : ∀ x' d', x = .var x' → defOf f x' = some d' → DomAt f.skel f.dom b k x' := by
      intro x' d' hx' hdx
      subst hx'
      exact defOf_op_dom hP hb hr hd hdef hsupp hadom (by rcases hsi' with h' | h' <;> simp [h', H.HInst.ops, Inst.args]) hdx
    rcases hsi' with hsi' | hsi' <;> rw [hsi'] at hv
    · obtain ⟨X, M, hX, -, hM, hbin⟩ := pureVal_bin hv
      obtain rfl : M = .int 256 m := by simpa [H.evalOp] using hM.symm
      have hXb : X.bits = 256 := binVal_bits hbin
      obtain ⟨-, hw⟩ := RangeH.binVal_word hXb rfl hbin
      rw [hw]
      exact and_eq_zero_of_dvd (tzOf_dvd hP hb hr hd tzDepth x X hxs hX hXb) hm
    · obtain ⟨M, X, hM, -, hX, hbin⟩ := pureVal_bin hv
      obtain rfl : M = .int 256 m := by simpa [H.evalOp] using hM.symm
      have hXb : X.bits = 256 := (binVal_bits hbin).symm
      obtain ⟨-, hw⟩ := RangeH.binVal_word rfl hXb hbin
      rw [hw]
      show m &&& st.word X = 0
      rw [Nat.and_comm]
      exact and_eq_zero_of_dvd (tzOf_dvd hP hb hr hd tzDepth x X hxs hX hXb) hm
  unfold alignedZero at hz
  cases hdef : defOf f a with
  | none => rw [hdef] at hz; cases hz
  | some d =>
    obtain ⟨ba, ka, sa⟩ := d
    rw [hdef] at hz
    simp only at hz
    split at hz
    · rename_i dd x m hsd' hsi'
      have hsupp : pureSupp sa = true := by simp [pureSupp, hsd', hsi', Gvn.pureOne]
      simp [h0 hdef hsupp (.inl hsi') (by simpa using hz)]
    · rename_i dd m x hsd' hsi'
      have hsupp : pureSupp sa = true := by simp [pureSupp, hsd', hsi', Gvn.pureOne]
      simp [h0 hdef hsupp (.inr hsi') (by simpa using hz)]
    · cases hz

/-- Witness-parameterized `defOf_spec`. -/
theorem defOf_specW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {x ba ka : Nat} {s : HStmt} (h : defOf f x = some (ba, ka, s)) :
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
    exact ⟨b, MemLeg.hblock?_of_memW hP hbm, List.mem_zipIdx_iff_getElem?.mp hmem, List.mem_map_of_mem hd⟩

/-- Witness-parameterized `defOf_val`. -/
theorem defOf_valW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) {t ba ka : Nat} {s : HStmt}
    (hdef : defOf f t = some (ba, ka, s))
    (hdom : DomAt f.skel TD b k t) (hsupp : pureSupp s = true) {T : H.Val} (hT : e[t]? = some T) :
    pureVal c e st s.inst = some T := by
  obtain ⟨blk, hblk, hs, ht⟩ := defOf_specW hP hdef
  obtain ⟨-, w, hw, hv⟩ := hd ba ka blk s hblk hs hsupp t ht hdom
  rw [hT] at hw
  cases hw
  exact hv

/-- Witness-parameterized `offOf_word`. -/
theorem offOf_wordW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) {p q n : Nat}
    (hp : DomAt f.skel TD b k p) (hq : DomAt f.skel TD b k q)
    (h : offOf f p q = some n) {X Y : H.Val} (hX : e[p]? = some X) (hY : e[q]? = some Y) :
    X.bits = 256 ∧ Y.bits = 256 ∧ n < 2 ^ 256 ∧ st.word X % 2 ^ 256 = (st.word Y + n) % 2 ^ 256 := by
  unfold offOf at h
  cases hA : (defOf f p).bind fun d => addImmOf d.2.2 q with
  | some n' =>
    rw [hA, Option.some_or] at h
    cases h
    obtain ⟨⟨ba, ka, s⟩, hdef, hadd⟩ := Option.bind_eq_some_iff.mp hA
    obtain ⟨hsupp, hlt, hsi⟩ := addImmOf_spec hadd
    have hv := defOf_valW hP hd hdef hp hsupp hX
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
    have hv := defOf_valW hP hd hdef hq hsupp hY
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

/-- Witness-parameterized `decidedRel_sound`. -/
theorem decidedRel_soundW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree}
    (hP : hPreWith f.skel TD = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {F FW : RangeH.Facts} {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hF : F.Holds e) (hW : FW.WHolds st e) (hE : BoundFit e)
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
  have hdom := MemLeg.ops_domAtW hP hb hr hs
  have hpd : DomAt f.skel TD b k p := hdom (.var p) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) p rfl
  have hqd : DomAt f.skel TD b k q := hdom (.var q) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) q rfl
  cases hfw : relFwd f F FW op p q with
  | some t =>
    rw [hfw, Option.some_or] at hrest
    cases hrest
    obtain ⟨n, hoff, hnw, hdo⟩ := relFwd_spec hfw
    obtain ⟨hXb, hYb, hn, hrel⟩ := offOf_wordW hP hd hpd hqd hoff hX' hY'
    have heq := noWrap_eq hF hW hX' hY' (word_lt hXb (hE _ _ hX')) (word_lt hYb (hE _ _ hY')) hrel hn hnw
    rw [hXb, decideOff_sound hdo heq]
  | none =>
    rw [hfw, Option.none_or] at hrest
    obtain ⟨n, hoff, hnw, hdo⟩ := relRev_spec hrest
    obtain ⟨hYb, hXb, hn, hrel⟩ := offOf_wordW hP hd hqd hpd hoff hY' hX'
    have heq := noWrap_eq hF hW hY' hX' (word_lt hYb (hE _ _ hY')) (word_lt hXb (hE _ _ hX')) hrel hn hnw
    rw [hXb, decideOffRev_sound hdo heq]

/-- Witness-parameterized `defOf_op_dom`. -/
theorem defOf_op_domW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) {x ba ka : Nat}
    {s : HStmt} (hdef : defOf f x = some (ba, ka, s)) (hsupp : pureSupp s = true) (hx : DomAt f.skel TD b k x)
    {y : Nat} (hy : Operand.var y ∈ s.inst.ops) {d : Nat × Nat × HStmt} (hdy : defOf f y = some d) :
    DomAt f.skel TD b k y := by
  obtain ⟨bx, hbx, hsx, hxm⟩ := defOf_specW hP hdef
  obtain ⟨hops, -⟩ := hd ba ka bx s hbx hsx hsupp x hxm hx
  obtain ⟨by', ky, sy⟩ := d
  obtain ⟨bly, hbly, hsy, hym⟩ := defOf_specW hP hdy
  exact MemLeg.domAt_transW hP hr hb (stmtAt_of_hblock hbx hsx hxm) (stmtAt_of_hblock hbly hsy hym)
    (hops _ hy y rfl) hx

/-- Witness-parameterized `tzOf_dvd`. -/
theorem tzOf_dvdW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) :
    ∀ (n : Nat) (o : Operand) (X : H.Val), (∀ x d, o = .var x → defOf f x = some d → DomAt f.skel TD b k x) →
      H.evalOp e o = some X → X.bits = 256 → 2 ^ tzOf f n o ∣ st.word X
  | 0, _, _, _, _, _ => by simp [tzOf]
  | n + 1, .imm w m, X, _, hX, _ => by
    by_cases hw : w = 256
    · subst hw
      obtain rfl : X = .int 256 m := by simpa [H.evalOp] using hX.symm
      simp only [tzOf]
      exact tzNat_dvd 256 m
    · simp [tzOf]
  | n + 1, .var x, X, hdom, hX, hXb => by
    have hXe : e[x]? = some X := by simpa [H.evalOp] using hX
    cases hdef : defOf f x with
    | none => simp [tzOf, hdef]
    | some d =>
      obtain ⟨ba, ka, s⟩ := d
      have hx := hdom x _ rfl hdef
      simp only [tzOf, hdef]
      exact tzStmt_dvd (fun hsupp => defOf_valW hP hd hdef hx hsupp hXe)
        (fun hsupp y hy Y hY hYb => tzOf_dvdW hP hb hr hd n y Y (fun x' d' hyx hdy => by
          subst hyx
          exact defOf_op_domW hP hb hr hd hdef hsupp hx hy hdy) hY hYb)

/-- Witness-parameterized `decidedAlign_sound`. -/
theorem decidedAlign_soundW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree}
    (hP : hPreWith f.skel TD = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hdec : decidedAlign f s v = some bb)
    (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, a, hsd, hsi, hz, rfl⟩ := decidedAlign_spec hdec
  refine ⟨ty, hsd, ?_⟩
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases h with
    | ok hi => exact hi
    | alloca hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hsi] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hsi] at hs'; cases hs'
  rw [hsi] at hi
  obtain ⟨A, hA, rfl⟩ := stepInst_isZero hi
  have hAe : e[a]? = some A := by simpa [H.evalOp] using hA
  have hadom : DomAt f.skel TD b k a :=
    MemLeg.ops_domAtW hP hb hr hs (.var a) (by simp [hsi, HInst.args, HInst.skel, Inst.args]) a rfl
  have h0 : ∀ {ba ka : Nat} {sa : HStmt} {x : Operand} {m : Nat}, defOf f a = some (ba, ka, sa) → pureSupp sa = true →
      (sa.inst = .base (.bin .and x (.imm 256 m)) ∨ sa.inst = .base (.bin .and (.imm 256 m) x)) →
      m < 2 ^ tzOf f tzDepth x → st.word A = 0 := by
    intro ba ka sa x m hdef hsupp hsi' hm
    have hv := defOf_valW hP hd hdef hadom hsupp hAe
    have hxs : ∀ x' d', x = .var x' → defOf f x' = some d' → DomAt f.skel TD b k x' := by
      intro x' d' hx' hdx
      subst hx'
      exact defOf_op_domW hP hb hr hd hdef hsupp hadom (by rcases hsi' with h' | h' <;> simp [h', H.HInst.ops, Inst.args]) hdx
    rcases hsi' with hsi' | hsi' <;> rw [hsi'] at hv
    · obtain ⟨X, M, hX, -, hM, hbin⟩ := pureVal_bin hv
      obtain rfl : M = .int 256 m := by simpa [H.evalOp] using hM.symm
      have hXb : X.bits = 256 := binVal_bits hbin
      obtain ⟨-, hw⟩ := RangeH.binVal_word hXb rfl hbin
      rw [hw]
      exact and_eq_zero_of_dvd (tzOf_dvdW hP hb hr hd tzDepth x X hxs hX hXb) hm
    · obtain ⟨M, X, hM, -, hX, hbin⟩ := pureVal_bin hv
      obtain rfl : M = .int 256 m := by simpa [H.evalOp] using hM.symm
      have hXb : X.bits = 256 := (binVal_bits hbin).symm
      obtain ⟨-, hw⟩ := RangeH.binVal_word rfl hXb hbin
      rw [hw]
      show m &&& st.word X = 0
      rw [Nat.and_comm]
      exact and_eq_zero_of_dvd (tzOf_dvdW hP hb hr hd tzDepth x X hxs hX hXb) hm
  unfold alignedZero at hz
  cases hdef : defOf f a with
  | none => rw [hdef] at hz; cases hz
  | some d =>
    obtain ⟨ba, ka, sa⟩ := d
    rw [hdef] at hz
    simp only at hz
    split at hz
    · rename_i dd x m hsd' hsi'
      have hsupp : pureSupp sa = true := by simp [pureSupp, hsd', hsi', Gvn.pureOne]
      simp [h0 hdef hsupp (.inl hsi') (by simpa using hz)]
    · rename_i dd m x hsd' hsi'
      have hsupp : pureSupp sa = true := by simp [pureSupp, hsd', hsi', Gvn.pureOne]
      simp [h0 hdef hsupp (.inr hsi') (by simpa using hz)]
    · cases hz

end Fe.Sonatina.Stage3.Place.RangeRel
