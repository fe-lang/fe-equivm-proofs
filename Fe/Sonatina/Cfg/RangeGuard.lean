import Fe.Sonatina.Cfg.RangeWord
import Fe.Sonatina.Cfg.DefinedH

/-!
# The guarded difference (tier 2 of `s3/wordclaims`)

A decoder checks `gt b a` (the words of an offset `b`, possibly a pointer, and of a length `a`, an integer below `2 ^ 64`) and, on the
edge where it is false, computes `x = sub a b` and masks it, `and x (2 ^ 64 - 1)`.  No interval of `b` is known, so the integer claims
say nothing of `x`; but on that edge `word b ≤ word a`, and `a` is an integer, so `x` is the integer `a - word b` (`sub` with an
integer first gives an integer: `binVal_sub_int`), below `a`'s bound, and the mask is redundant when that bound is below it.

The relation is read where the claims about the words keep it: a comparison `c = op a b` is among the conditions of the word claims
at the end of a block (`exitFactsW`), and the block's branch on `c` to `t` says which way it went (`relAt`).  `guardOf f RW t` is that
relation for a block `t` with a unique predecessor (so the relation holds on every entry), that is not the entry block (entered from
no block) and whose phis define neither value.  Inside `t`, `GFacts` carry the relation until either value is redefined, and the
integer claim of each guarded difference until it is redefined (`gstep`, `gTake`).  A claim needs `a`'s INTEGER claim: a word claim
never says that a value is an integer, so it never removes a mask on its own.  `GFacts.Holds st e` reads the relation of the words at
the state `st`, which a run keeps for values valid at the state's blocks (`GFacts.Holds.ext`), so a client that carries it is at
`SimInv.eqSubV`.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## The relation on entry -/

/-- From the comparison `op a b` that took the value `pol`: `(x, y)` with `word y ≤ word x`. -/
def leOf (op : CmpOp) (a b : Nat) (pol : Bool) : Option (Nat × Nat) :=
  match op, pol with
  | .lt, false | .ge, true | .gt, true | .le, false => some (a, b)
  | .lt, true | .ge, false | .gt, false | .le, true => some (b, a)
  | _, _ => none

theorem leOf_sound {op : CmpOp} {a b x y : Nat} {pol : Bool} {wa wb : Nat} (h : leOf op a b pol = some (x, y))
    (hev : op.eval 256 wa wb = pol) : (x = a ∧ y = b ∧ wb ≤ wa) ∨ (x = b ∧ y = a ∧ wa ≤ wb) := by
  cases op <;> cases pol <;> simp only [leOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [CmpOp.eval] at hev <;> omega

/-- The relation the branch of block `p` gives on its edge to `d`: `p` ends in `br c nz z` (`nz ≠ z`) and `c = op a b` is among
    the conditions of the word claims `RW` at the end of `p`. -/
def relAt (RW : Hint) (p : HBlock) (d : Nat) : Option (Nat × Nat) :=
  match p.term with
  | .base (.br (.var cv) nz z) =>
    if nz = z then none else
    match (exitFactsW RW p).cond.find? (·.dst == cv) with
    | some (.cmp _ op (.var a) (.var b)) => leOf op a b (d == nz)
    | _ => none
  | _ => none

/-- The relation `word y ≤ word x`, as `(x, y)`, on entering `t`: the one the branch of `t`'s unique predecessor gives, for a block
    that is not the entry block and whose phis define neither value. -/
def guardOf (f : HFunc) (RW : Hint) (t : HBlock) : Option (Nat × Nat) :=
  if f.blocks.head?.map (·.id) == some t.id then none else
  match predsOf f t.id with
  | [p] => (relAt RW p t.id).bind fun (x, y) =>
      if t.phis.any (fun φ => φ.dst == x || φ.dst == y) then none else some (x, y)
  | _ => none

/-! ## The facts inside a block -/

/-- The relation (`rel = some (a, b)`: `word b ≤ word a`) and the integer claims of the guarded differences. -/
structure GFacts where
  rel : Option (Nat × Nat)
  iv : List (Nat × Iv)

/-- `a` and `b` are scalars of 256 bits with `word b ≤ word a` at `st`, and each listed value is an integer of 256 bits in its
    interval. -/
def GFacts.Holds (st : H.State) (e : HEnv) (G : GFacts) : Prop :=
  (∀ a b, G.rel = some (a, b) → ∃ x y, e[a]? = some x ∧ e[b]? = some y ∧ x.bits = 256 ∧ y.bits = 256 ∧
    st.word y ≤ st.word x) ∧ Facts.Holds e ⟨G.iv, []⟩

/-- `x = sub a b` of two values: `(x, a, b)`. -/
def subOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(x, _)], .base (.bin .sub (.var a) (.var b)) => some (x, a, b)
  | _, _ => none

theorem subOf_some {s : HStmt} {x a b : Nat} (h : subOf s = some (x, a, b)) :
    (∃ ty, s.dsts = [(x, ty)]) ∧ s.inst = .base (.bin .sub (.var a) (.var b)) := by
  rcases s with ⟨ds, i⟩
  unfold subOf at h
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, rfl⟩
  · cases h

theorem subOf_call {s : HStmt} {g : String} {as : List Operand} (h : s.inst = .base (.call g as)) : subOf s = none := by
  rcases s with ⟨ds, i⟩
  simp only at h
  subst h
  unfold subOf
  split <;> simp_all

/-- The claim a statement adds: `x = sub a b` under the relation `word b ≤ word a` is in `[0, hi]` for `a`'s integer claim
    `[lo, hi]` in `F`, the integer claims before the statement. -/
def gnew (F : Facts) (G : GFacts) (s : HStmt) : List (Nat × Iv) :=
  match G.rel, subOf s with
  | some (a, b), some (x, a', b') =>
    if a' = a ∧ b' = b then ((F.opIv (.var a)).map fun ia => (x, (⟨0, ia.hi⟩ : Iv))).toList else []
  | _, _ => []

/-- The facts after the statement `s`: the relation while neither value is redefined, the new claim, and the claims of the values
    `s` does not define. -/
def gstep (F : Facts) (G : GFacts) (s : HStmt) : GFacts :=
  let ds := s.dsts.map (·.1)
  ⟨G.rel.bind (fun (a, b) => if ds.contains a || ds.contains b then none else some (a, b)),
    gnew F G s ++ G.iv.filter fun p => !ds.contains p.1⟩

/-- The integer claims by the transfer `T` and the facts of the guard before statement `k` of block `t`, in one pass. -/
def gTakeP (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) : Facts × GFacts :=
  (t.body.take k).foldl (fun FG s => (T.step FG.1 s, gstep FG.1 FG.2 s)) (⟨R.get t.id, []⟩, ⟨guardOf f RW t, []⟩)

/-- The facts of the guard before statement `k` of block `t`, beside the integer claims by the transfer `T`. -/
def gTake (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) : GFacts := (gTakeP T f R RW t k).2

theorem foldl_pair_fst {α β γ : Type} (g : α → γ → α) (h : α → β → γ → β) :
    ∀ (l : List γ) (a : α) (b : β), (l.foldl (fun ab s => (g ab.1 s, h ab.1 ab.2 s)) (a, b)).1 = l.foldl g a
  | [], _, _ => rfl
  | s :: l, a, b => foldl_pair_fst g h l (g a s) (h a b s)

theorem gTakeP_fst (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) (k : Nat) :
    (gTakeP T f R RW t k).1 = factsTakeT T R t k :=
  foldl_pair_fst T.step gstep _ _ _

theorem gTake_zero (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) : gTake T f R RW t 0 = ⟨guardOf f RW t, []⟩ := by
  simp [gTake, gTakeP]

theorem gTake_succ {T : Transfer} {f : HFunc} {R RW : Hint} {t : HBlock} {k : Nat} {s : HStmt} (hs : t.body[k]? = some s) :
    gTake T f R RW t (k + 1) = gstep (factsTakeT T R t k) (gTake T f R RW t k) s := by
  rw [← gTakeP_fst T f R RW t k]
  unfold gTake gTakeP
  rw [List.take_add_one, hs]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Soundness -/

/-- `sub` with an integer of 256 bits first is the integer of the difference of the words, wrapped (`ptrBin` keeps a pointer only
    for the pointer first). -/
theorem binVal_sub_int {st : H.State} {n : Nat} {y r : H.Val} (hy : y.bits = 256)
    (h : H.binVal st .sub (.int 256 n) y = some r) : r = .int 256 (BinOp.eval .sub 256 n (st.word y)) := by
  cases y with
  | int bz k =>
    simp only [H.Val.bits] at hy
    subst hy
    simp only [H.binVal, BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    rfl
  | ptr bl o =>
    simp only [H.binVal, BinOp.generic, H.Val.bits, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, H.ptrBin, Option.getD_none, Option.some.injEq] at h
    exact h.symm
  | agg fs => simp [H.Val.bits] at hy
  | cref ty g p => simp [H.Val.bits] at hy

theorem eval_sub_le {n w : Nat} (hn : n < 2 ^ 256) (hw : w ≤ n) : BinOp.eval .sub 256 n w = n - w := by
  have : ((n : Int) - (w : Int)) = ((n - w : Nat) : Int) := by omega
  simp only [BinOp.eval, this]
  exact wrap_natCast_of_lt (by omega)

/-- The facts of the guard hold in a state that extends `st`, of an environment valid at `st`. -/
theorem GFacts.Holds.ext {G : GFacts} {st st' : H.State} {e : HEnv} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (h : G.Holds st e) : G.Holds st' e := by
  refine ⟨fun a b hr => ?_, h.2⟩
  obtain ⟨x, y, hx, hy, hxb, hyb, hle⟩ := h.1 a b hr
  refine ⟨x, y, hx, hy, hxb, hyb, ?_⟩
  rw [word_ext hext (hV a x hx), word_ext hext (hV b y hy)]
  exact hle

/-- The relation and the claims of the values a binding does not define, in an environment that agrees outside them. -/
theorem gstep_erase {G : GFacts} {st : H.State} {e e' : HEnv} {ds : List Nat} (hG : G.Holds st e)
    (hframe : ∀ x, x ∉ ds → e'[x]? = e[x]?) :
    GFacts.Holds st e' ⟨G.rel.bind (fun (a, b) => if ds.contains a || ds.contains b then none else some (a, b)),
      G.iv.filter fun p => !ds.contains p.1⟩ := by
  refine ⟨fun a b hr => ?_, ?_⟩
  · cases hg : G.rel with
    | none => simp [hg] at hr
    | some ab =>
      obtain ⟨a', b'⟩ := ab
      simp only [hg, Option.bind_some] at hr
      split at hr
      · cases hr
      · rename_i hn
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hr)
        subst h1 h2
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hn
        obtain ⟨x, y, hx, hy, hxb, hyb, hle⟩ := hG.1 _ _ hg
        exact ⟨x, y, by rw [hframe _ hn.1]; exact hx, by rw [hframe _ hn.2]; exact hy, hxb, hyb, hle⟩
  · have := Facts.holds_erase (F := ⟨G.iv, []⟩) hG.2 hframe
    exact ⟨this.1, fun k hk => by simp at hk⟩

/-- What `gnew` adds: the claim of the result of `sub a b` under the relation, from `a`'s integer claim. -/
theorem gnew_lookup {F : Facts} {G : GFacts} {s : HStmt} {v : Nat} {i : Iv} (h : (gnew F G s).lookup v = some i) :
    ∃ a b ty ia, G.rel = some (a, b) ∧ s.dsts = [(v, ty)] ∧ s.inst = .base (.bin .sub (.var a) (.var b)) ∧
      F.opIv (.var a) = some ia ∧ i = ⟨0, ia.hi⟩ := by
  cases hr : G.rel with
  | none => simp [gnew, hr] at h
  | some ab =>
    obtain ⟨a, b⟩ := ab
    cases hs : subOf s with
    | none => simp [gnew, hr, hs] at h
    | some xab =>
      obtain ⟨x, a', b'⟩ := xab
      by_cases hab : a' = a ∧ b' = b
      · obtain ⟨rfl, rfl⟩ := hab
        cases hia : F.opIv (.var a') with
        | none => simp [gnew, hr, hs, hia] at h
        | some ia =>
          simp only [gnew, hr, hs, and_self, ↓reduceIte, hia, Option.map_some, Option.toList_some, List.lookup_cons,
            List.lookup_nil] at h
          split at h
          · rename_i hvx
            have hvx' : v = x := by simpa using hvx
            subst hvx'
            obtain ⟨⟨ty, hds⟩, hinst⟩ := subOf_some hs
            exact ⟨a', b', ty, ia, rfl, hds, hinst, hia, (Option.some.inj h).symm⟩
          · cases h
      · simp [gnew, hr, hs, hab] at h

/-- A statement that gives values keeps the facts of the guard, in the state after it (which extends the one before), where the
    integer claims `F` before it hold and the environment is valid at the state's blocks. -/
theorem gstep_holds {c : H.Ctx} {I : ExecutionEnv} {F : Facts} {G : GFacts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hF : F.Holds e) (hG : G.Holds st e) (hV : EnvValid st.blocks.size e)
    (hs : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e') (hext : st.Ext st') :
    (gstep F G s).Holds st' e' := by
  have hframe := (DefinedH.bindVals_get hbv).1
  have hE := gstep_erase (G := G) (hG.ext hV hext) hframe
  refine ⟨hE.1, fun v i hl => ?_, fun k hk => by simp at hk⟩
  rcases lookup_append_some hl with hA | hB
  · obtain ⟨a, b, ty, ia, hrel, hds, hinst, hia, rfl⟩ := gnew_lookup hA
    obtain ⟨na, hna, hlt, hsat⟩ := Facts.holds_opIv hF hia
    obtain ⟨xa, yb, hxa, hyb, -, hybits, hle⟩ := hG.1 a b hrel
    have hxa' : xa = .int 256 na := by
      have : H.evalOp e (.var a) = some xa := by simp [H.evalOp, hxa]
      rw [this] at hna
      exact Option.some.inj hna
    subst hxa'
    have hle' : st.word yb ≤ na := by simpa [H.State.word, H.Val.word] using hle
    cases hs with
    | ok hi =>
      rw [hinst] at hi
      obtain ⟨x', y', r, hx', hy', hb, rfl, -⟩ := stepInst_bin hi
      have hx'' : x' = .int 256 na := by simp [H.evalOp, hxa] at hx'; exact hx'.symm
      have hy'' : y' = yb := by simp [H.evalOp, hyb] at hy'; exact hy'.symm
      subst hx'' hy''
      have hr := binVal_sub_int hybits hb
      rw [eval_sub_le hlt hle'] at hr
      subst hr
      rw [hds] at hbv
      have he' := bindVals_single_env hbv
      subst he'
      refine ⟨na - st.word y', by rw [insert_get]; simp, by omega, ?_⟩
      simp only [Iv.Sat] at hsat ⊢
      omega
    | alloca hs' _ _ _ => rw [hinst] at hs'; cases hs'
    | objAlloc hs' _ _ _ => rw [hinst] at hs'; cases hs'
    | malloc hs' _ _ _ _ _ => rw [hinst] at hs'; cases hs'
  · exact hE.2.1 v i hB

/-- A call keeps the facts of the guard, whatever it returns, in a state that extends the one before. -/
theorem gstep_call {F : Facts} {G : GFacts} {e e' : HEnv} {st st' : H.State} {s : HStmt} {g : String} {as : List Operand}
    {vals : List H.Val} {structs : List (String × List Ty)} (hG : G.Holds st e) (hV : EnvValid st.blocks.size e)
    (hsi : s.inst = .base (.call g as)) (hbv : H.bindVals structs e s.dsts vals = some e') (hext : st.Ext st') :
    (gstep F G s).Holds st' e' := by
  have hframe := (DefinedH.bindVals_get hbv).1
  have hE := gstep_erase (G := G) (hG.ext hV hext) hframe
  have hn : gnew F G s = [] := by
    unfold gnew
    rw [subOf_call hsi]
    split <;> simp_all
  refine ⟨hE.1, fun v i hl => ?_, fun k hk => by simp at hk⟩
  simp only [gstep, hn, List.nil_append] at hl
  exact hE.2.1 v i hl

/-- Along the edge from `p` to `d`: the relation `relAt` gives holds of the words, from the claims about the words at the end of
    `p`. -/
theorem relAt_sound {I : ExecutionEnv} {RW : Hint} {p : HBlock} {e : HEnv} {st : H.State} {d x y : Nat}
    (hW : (exitFactsW RW p).WHolds st e) (ht : H.stepTerm I e st p.term = .goto d) (hr : relAt RW p d = some (x, y)) :
    ∃ vx vy, e[x]? = some vx ∧ e[y]? = some vy ∧ vx.bits = 256 ∧ vy.bits = 256 ∧ st.word vy ≤ st.word vx := by
  unfold relAt at hr
  split at hr
  · rename_i cv nz z hterm
    split at hr
    · cases hr
    · rename_i hnz
      cases hfind : (exitFactsW RW p).cond.find? (·.dst == cv) with
      | none => simp [hfind] at hr
      | some k =>
        rw [hfind] at hr
        cases k with
        | isZero c a => simp at hr
        | cmp c op oa ob =>
          cases oa with
          | imm _ _ => simp at hr
          | var a =>
            cases ob with
            | imm _ _ => simp at hr
            | var b =>
              simp only at hr
              have hk : Cond.cmp c op (.var a) (.var b) ∈ (exitFactsW RW p).cond := List.mem_of_find?_eq_some hfind
              have hkd : c = cv := by simpa [Cond.dst] using List.find?_some hfind
              subst hkd
              obtain ⟨va, vb, ha, hb, hab, hbb, hc⟩ := hW.2 _ hk
              have ha' : e[a]? = some va := by simpa [H.evalOp] using ha
              have hb' : e[b]? = some vb := by simpa [H.evalOp] using hb
              -- the branch went to `d`: the comparison's value is `d == nz`
              have hev : op.eval 256 (st.word va) (st.word vb) = (d == nz) := by
                rw [hterm] at ht
                cases hcv : op.eval 256 (st.word va) (st.word vb)
                · rw [hcv] at hc
                  simp [H.stepTerm, H.evalOp, hc, H.Val.isScalar, H.State.word, H.Val.word] at ht
                  subst ht
                  simp [Ne.symm hnz]
                · rw [hcv] at hc
                  simp [H.stepTerm, H.evalOp, hc, H.Val.isScalar, H.State.word, H.Val.word] at ht
                  subst ht
                  simp
              rcases leOf_sound hr hev with ⟨rfl, rfl, hle⟩ | ⟨rfl, rfl, hle⟩
              · exact ⟨va, vb, ha', hb', hab, hbb, hle⟩
              · exact ⟨vb, va, hb', ha', hbb, hab, hle⟩
  · cases hr

/-- The relation `guardOf` gives is that of the edge from `t`'s unique predecessor, and the phis of `t` define neither value. -/
theorem guardOf_some {f : HFunc} {RW : Hint} {t : HBlock} {x y : Nat} (h : guardOf f RW t = some (x, y)) :
    (∃ p, predsOf f t.id = [p] ∧ relAt RW p t.id = some (x, y)) ∧ x ∉ t.phis.map (·.dst) ∧ y ∉ t.phis.map (·.dst) := by
  unfold guardOf at h
  split at h
  · cases h
  split at h
  · rename_i p hp
    cases hr : relAt RW p t.id with
    | none => simp [hr] at h
    | some xy =>
      obtain ⟨x', y'⟩ := xy
      simp only [hr, Option.bind_some] at h
      split at h
      · cases h
      · rename_i hph
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, not_or] at hph
        refine ⟨⟨p, hp, hr⟩, fun hm => ?_, fun hm => ?_⟩
        · obtain ⟨φ, hφ, he⟩ := List.mem_map.mp hm
          exact (hph φ hφ).1 he
        · obtain ⟨φ, hφ, he⟩ := List.mem_map.mp hm
          exact (hph φ hφ).2 he
  · cases h

/-- The entry block (a block of the entry's id) has no relation. -/
theorem guardOf_head {f : HFunc} {RW : Hint} {t : HBlock} (h : f.blocks.head?.map (·.id) = some t.id) :
    guardOf f RW t = none := by
  simp [guardOf, h]

/-- Entering `t` binds only its phis, so the relation on entry still holds after them. -/
theorem guard_enter {structs : List (String × List Ty)} {f : HFunc} {RW : Hint} {t : HBlock} {env env₁ : HEnv} {st : H.State}
    {prev : Option Nat} (hG : GFacts.Holds st env ⟨guardOf f RW t, []⟩) (he : H.enter structs env prev t = some env₁) :
    GFacts.Holds st env₁ ⟨guardOf f RW t, []⟩ := by
  have hframe := Fe.Sonatina.Stage3.Place.MemLeg.enter_get he
  refine ⟨fun a b hr => ?_, ⟨fun v i hl => by simp at hl, fun k hk => by simp at hk⟩⟩
  obtain ⟨-, ha, hb⟩ := guardOf_some hr
  obtain ⟨x, y, hx, hy, hxb, hyb, hle⟩ := hG.1 a b hr
  exact ⟨x, y, by rw [hframe a ha]; exact hx, by rw [hframe b hb]; exact hy, hxb, hyb, hle⟩

/-- Along an edge from `blk` to `dest`: the relation `guardOf` gives for `dest` holds, from the claims about the words at the end of
    `blk` (the unique predecessor of `dest`, as `blk` ends in an edge to it). -/
theorem guard_edge {I : ExecutionEnv} {f : HFunc} {RW : Hint} {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {dest : Nat}
    (hb : f.block? b = some blk) (hW : (exitFactsW RW blk).WHolds st e) (ht : H.stepTerm I e st blk.term = .goto dest)
    {dblk : HBlock} (hd : f.block? dest = some dblk) : GFacts.Holds st e ⟨guardOf f RW dblk, []⟩ := by
  refine ⟨fun x y hr => ?_, ⟨fun v i hl => by simp at hl, fun k hk => by simp at hk⟩⟩
  obtain ⟨⟨p, hp, hrel⟩, -, -⟩ := guardOf_some hr
  have hdid : dblk.id = dest := by simpa using List.find?_some hd
  have hmem : blk ∈ predsOf f dblk.id := by
    simp only [predsOf, List.mem_filter, hdid]
    exact ⟨List.mem_of_find?_eq_some hb, by simpa using DefinedH.stepTerm_goto ht⟩
  rw [hp, List.mem_singleton] at hmem
  subst hmem
  rw [hdid] at hrel
  exact relAt_sound hW ht hrel

end Fe.Sonatina.Cfg.RangeH
