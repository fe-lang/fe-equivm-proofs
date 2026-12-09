import Fe.Sonatina.Cfg.RangeIv
import Fe.Sonatina.Cfg.DefinedH

/-!
# Facts about the values of a function at a point (tier 3 of `known_bits_simplify`, `s3/kb3`)

A `Facts` is what the range checker claims at a point of a function: an interval for some values, each *bound to an integer
of 256 bits* in the interval (`Holds`: a pointer never satisfies it, because `and p MASK` strips a pointer's origin in H and
removing it for a pointer would be unsound), and the comparisons the current block has made, kept to refine the facts along
the edges of a branch on them.

The facts of a value are erased where the value is defined again (`Facts.erase`): a statement binds its results, and no
other value changes (`DefinedH.bindVals_get`).  So the soundness of a step needs no dominance.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A comparison a block has made: `c = op a b`, or `c = is_zero a`, on operands that had intervals. -/
inductive Cond where
  | cmp (c : Nat) (op : CmpOp) (a b : Operand)
  | isZero (c : Nat) (a : Operand)
  deriving Repr, BEq

def Cond.dst : Cond → Nat
  | .cmp c _ _ _ | .isZero c _ => c

/-- The variables a condition mentions. -/
def Cond.vars : Cond → List Nat
  | .cmp c _ a b => c :: ([a, b].filterMap fun | .var v => some v | _ => none)
  | .isZero c a => c :: ([a].filterMap fun | .var v => some v | _ => none)

/-- The condition holds of the values in `e`: its operands are integers of 256 bits and `c` is their comparison. -/
def Cond.Holds (e : HEnv) : Cond → Prop
  | .cmp c op a b => ∃ x y, evalOp e a = some (.int 256 x) ∧ evalOp e b = some (.int 256 y) ∧
      e[c]? = some (.int 1 (if op.eval 256 x y then 1 else 0))
  | .isZero c a => ∃ x, evalOp e a = some (.int 256 x) ∧ e[c]? = some (.int 1 (if x == 0 then 1 else 0))

/-- The claims at a point: intervals for values (a value listed more than once has the first), and conditions. -/
structure Facts where
  iv : List (Nat × Iv)
  cond : List Cond

def Facts.empty : Facts := ⟨[], []⟩

/-- Every listed value is bound to an integer of 256 bits in its interval, and every condition holds. -/
def Facts.Holds (e : HEnv) (F : Facts) : Prop :=
  (∀ v i, F.iv.lookup v = some i → ∃ n, e[v]? = some (.int 256 n) ∧ n < 2 ^ 256 ∧ i.Sat n) ∧
    ∀ k ∈ F.cond, k.Holds e

/-- The interval of an operand: an immediate of 256 bits is a point, a value has its fact. -/
def Facts.opIv (F : Facts) : Operand → Option Iv
  | .imm 256 c => if c < 2 ^ 256 then some ⟨c, c⟩ else none
  | .imm _ _ => none
  | .var v => F.iv.lookup v

/-- The facts without those about the values `ds`: the interval of one, a condition that mentions one. -/
def Facts.erase (F : Facts) (ds : List Nat) : Facts :=
  ⟨F.iv.filter fun p => !ds.contains p.1, F.cond.filter fun k => !k.vars.any ds.contains⟩

/-- The interval of the operand `o` is `i`, if it is a value (an immediate has its own). -/
def Facts.setIv (F : Facts) (o : Operand) (i : Iv) : Facts :=
  match o with
  | .var v => ⟨(v, i) :: F.iv, F.cond⟩
  | _ => F

/-- `F` claims at least what `G` does about the intervals. -/
def Facts.impliesIv (F G : List (Nat × Iv)) : Bool :=
  G.all fun p => match F.lookup p.1 with
    | some j => j.subset p.2
    | none => false

/-- `F` claims at least what `G` does about the intervals, indexing `F` in a `NatMap` when `G` has several entries (`impliesIvM_eq`). -/
def Facts.impliesIvM (F G : List (Nat × Iv)) : Bool :=
  match G with
  | [] => true
  | [p] => match F.lookup p.1 with
    | some j => j.subset p.2
    | none => false
  | _ =>
    let M := Steps.NatMap.ofList F
    G.all fun p => match M.find? p.1 with
      | some j => j.subset p.2
      | none => false

theorem Facts.impliesIvM_eq (F G : List (Nat × Iv)) : Facts.impliesIvM F G = Facts.impliesIv F G := by
  cases G with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => simp [Facts.impliesIvM, Facts.impliesIv]
    | cons q qs => simp only [Facts.impliesIvM, Facts.impliesIv, Steps.NatMap.find?_ofList]

/-- The operands of a variable are read the same in two environments. -/
theorem evalOp_frame {e e' : HEnv} {o : Operand} (h : ∀ v, o = .var v → e'[v]? = e[v]?) :
    evalOp e' o = evalOp e o := by
  cases o with
  | var v => simp [evalOp, h v rfl]
  | imm n m => rfl

theorem lookup_cons_ne {β : Type} {k v : Nat} {j : β} {l : List (Nat × β)} (hv : v ≠ k) :
    ((k, j) :: l).lookup v = l.lookup v := by
  have hb : (v == k) = false := by simpa using hv
  simp [List.lookup_cons, hb, hv]

/-- The lookup of a key in a list filtered by a test on keys. -/
theorem lookup_filter_key {β : Type} {f : Nat → Bool} {v : Nat} {b : β} (l : List (Nat × β))
    (h : (l.filter fun p => f p.1).lookup v = some b) : f v = true ∧ l.lookup v = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k, j⟩ := p
    by_cases hf : f k = true
    · have hfl : ((k, j) :: l).filter (fun p => f p.1) = (k, j) :: l.filter (fun p => f p.1) := by
        simp [List.filter_cons, hf]
      rw [hfl] at h
      by_cases hv : v = k
      · subst hv
        simp at h
        subst h
        exact ⟨hf, by simp⟩
      · rw [lookup_cons_ne hv] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, by rw [lookup_cons_ne hv]; exact h2⟩
    · have hfl : ((k, j) :: l).filter (fun p => f p.1) = l.filter (fun p => f p.1) := by
        simp [List.filter_cons, hf]
      rw [hfl] at h
      obtain ⟨h1, h2⟩ := ih h
      have hv : v ≠ k := fun hvk => by subst hvk; exact hf h1
      exact ⟨h1, by rw [lookup_cons_ne hv]; exact h2⟩

theorem Facts.holds_erase {F : Facts} {e e' : HEnv} {ds : List Nat} (hF : F.Holds e)
    (hframe : ∀ x, x ∉ ds → e'[x]? = e[x]?) : (F.erase ds).Holds e' := by
  obtain ⟨hiv, hc⟩ := hF
  refine And.intro (fun v i hl => ?_) (fun k hk => ?_)
  · obtain ⟨hf, hl'⟩ := lookup_filter_key (f := fun u => !ds.contains u) F.iv hl
    have hv : v ∉ ds := fun hmem => by simp [hmem] at hf
    obtain ⟨n, hn, hlt, hsat⟩ := hiv v i hl'
    exact ⟨n, by rw [hframe v hv]; exact hn, hlt, hsat⟩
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
      obtain ⟨x, y, ha, hb, hcv⟩ := hkh
      have hA : evalOp e' a = evalOp e a :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      have hB : evalOp e' b = evalOp e b :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      unfold Cond.Holds
      exact ⟨x, y, hA.trans ha, hB.trans hb, (hfr c (by simp [Cond.vars])).trans hcv⟩
    | isZero c a =>
      obtain ⟨x, ha, hcv⟩ := hkh
      have hA : evalOp e' a = evalOp e a :=
        evalOp_frame fun u hu => hfr u (by subst hu; simp [Cond.vars])
      unfold Cond.Holds
      exact ⟨x, hA.trans ha, (hfr c (by simp [Cond.vars])).trans hcv⟩

theorem Facts.holds_mono {F : Facts} {G : List (Nat × Iv)} {e : HEnv} (hF : F.Holds e)
    (h : Facts.impliesIv F.iv G = true) : Facts.Holds e ⟨G, []⟩ := by
  obtain ⟨hiv, -⟩ := hF
  refine And.intro (fun v i hl => ?_) (fun k hk => by simp at hk)
  obtain ⟨l₁, l₂, hGl, -⟩ := List.lookup_eq_some_iff.mp hl
  have hGl' : G = l₁ ++ (v, i) :: l₂ := hGl
  have hmem : (v, i) ∈ G := by rw [hGl']; simp
  unfold Facts.impliesIv at h
  have h1 : (match F.iv.lookup v with | some j => j.subset i | none => false) = true :=
    List.all_eq_true.mp h (v, i) hmem
  cases hlk : F.iv.lookup v with
  | none => simp [hlk] at h1
  | some j =>
    simp only [hlk] at h1
    obtain ⟨n, hn, hlt, hs⟩ := hiv v j hlk
    exact ⟨n, hn, hlt, Iv.sat_of_subset h1 hs⟩

theorem Facts.holds_setIv {F : Facts} {e : HEnv} {o : Operand} {i : Iv} (hF : F.Holds e)
    (h : ∀ v, o = .var v → ∃ n, e[v]? = some (.int 256 n) ∧ n < 2 ^ 256 ∧ i.Sat n) : (F.setIv o i).Holds e := by
  cases o with
  | imm w c => exact hF
  | var v =>
    obtain ⟨hiv, hc⟩ := hF
    refine And.intro (fun u j hl => ?_) hc
    by_cases huv : u = v
    · have hl' : ((v, i) :: F.iv).lookup u = some j := hl
      rw [huv, List.lookup_cons_self] at hl'
      have hj : i = j := Option.some.inj hl'
      subst hj
      rw [huv]
      exact h v rfl
    · have hl' : ((v, i) :: F.iv).lookup u = some j := hl
      rw [lookup_cons_ne huv] at hl'
      exact hiv u j hl'

theorem Facts.holds_opIv {F : Facts} {e : HEnv} (hF : F.Holds e) {o : Operand} {i : Iv} (h : F.opIv o = some i) :
    ∃ n, evalOp e o = some (.int 256 n) ∧ n < 2 ^ 256 ∧ i.Sat n := by
  obtain ⟨hiv, -⟩ := hF
  cases o with
  | var v =>
    obtain ⟨n, hn, hlt, hs⟩ := hiv v i h
    exact ⟨n, by simp [evalOp, hn], hlt, hs⟩
  | imm w c =>
    by_cases hw : w = 256
    · subst hw
      have h' : F.opIv (.imm 256 c) = if c < 2 ^ 256 then some ⟨c, c⟩ else none := rfl
      rw [h'] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨c, by simp [evalOp], hc, Iv.sat_point⟩
      · cases h
    · have h' : F.opIv (.imm w c) = none := by simp [Facts.opIv, hw]
      rw [h'] at h
      cases h

end Fe.Sonatina.Cfg.RangeH
