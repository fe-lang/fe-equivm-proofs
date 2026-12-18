import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.RangeDecide
import Fe.Sonatina.Cfg.RangeGuard
import Fe.Sonatina.Stage3.Steps.KbClaims
import Fe.Sonatina.Stage3.Steps.RangeClientV
import Fe.Sonatina.Stage3.Steps.KbDemand
import Fe.Sonatina.Stage3.Steps.KbBits
import Fe.Sonatina.Stage3.Steps.BranchPruneConst

/-!
# Identities, full and redundant masks, zero sums and differences, folds and decided comparisons that `known_bits_simplify` removes (`s3/kb1`, `s3/kb3`)

`known_bits_simplify` replaces the uses of a value `v` by an equal value `x` or by a constant, and removes the definition of `v`
(`change_to_alias`).  These kinds of statement define such a `v`:

* an identity, `v = or x 0` or `v = xor x 0` (and the same with the immediate first): the value is `x`'s, a pointer included
  (`H.ptrBin` keeps the origin of `or p 0` and `xor p 0`);
* an identity of a value that fits its kind (`fitIdOf`): a full mask, `v = and x m` (or `and m x`) with `m = 2 ^ w - 1` an
  immediate of `w` bits, or a zero sum or difference, `v = add x 0`, `v = add 0 x` or `v = sub x 0` (not `sub 0 x`) with an
  immediate zero of any width.  The value is `x`'s, as every value bound in the environment fits its type (`BoundFit`, kept
  along the run: `H.bindVals` checks it), so an integer of `w` bits is below `2 ^ w` (`wrap` keeps it), and `H.ptrBin` keeps
  the origin of `and p (2 ^ 256 - 1)`, `add p 0` and `sub p 0`; for any other operand the widths differ and the statement is
  stuck;
* a mask, `v = and x m` with `m` a low mask (`2 ^ k - 1`) that the claims at that point say `x` is below.  The claims
  (`Cfg/RangeHint.lean`) are an interval for each of some values, each bound to an integer of 256 bits in it (so never a pointer);
  the checker derives them from the statements, the comparisons of a branch and the phis (`deriveHintT`, not trusted) and checks
  that they are inductive (`hintOkT`).  The facts about the environment they use are that the calldata is shorter than `2 ^ 64`
  (`CalldataFits`), and, in a constructor, that the code is (`CodeFits`: the constructor's arguments follow its creation bytes,
  and `evm_code_size` is claimed below `2 ^ 64` by `Transfer.code`), so the soundness is under the conditions of the frame
  (`checkUpdate_soundIf`);
* a guarded difference under a mask, `v = and x m` with `x = sub a b` earlier in its block, whose unique predecessor branched on a
  comparison of the words of `a` and `b` (the claims about the words `RW` keep it: `Cfg/RangeWord.lean`) to the block on the
  edge where `word b ≤ word a`: `x` is the integer `a - word b` (`sub` with an integer first), and `a`'s INTEGER claim `[lo, hi]`
  with `hi ≤ m` makes the mask redundant (`Cfg/RangeGuard.lean`: `guardOf`, `gTake`).  `b` may be a pointer: the relation reads
  words at the state, which a run keeps for valid values, so the checker's client is at `SimInv.eqSubV`;
* a sign extension the known bits make an identity, `v = evm_signextend b x` where the bits of `x` from `8 b + 7` up are known zero
  (`KbBits`: known bits claimed along the block, from none at its entry): the value is `x`'s, an integer;
* a fold, a binary operation or a comparison of two immediates (`ImmFold.foldOf`): the value is the constant H computes;
* a decided comparison, `v = lt a b`, `v = is_zero a`, ... (`lt`, `gt`, `le`, `ge`, `eq`, `ne` and `is_zero`: the comparisons the
  claims record, `resultCond`) whose operands' intervals, from the claims at that point, decide it (`decidedBy`, `Cfg/RangeDecide.lean`,
  which the branch pruning of the ranges uses as well): the value is the constant `imm 1 (if bb then 1 else 0)` of the decision
  `bb`, under `CalldataFits` as the masks are (`decidedBy_sound`);
* a comparison decided whatever its operands hold (`cmpDecide`): `op x x` (`le`, `ge`, `sle`, `sge`, `eq` true; the others false),
  an unsigned comparison with an immediate zero (`gt 0 b`, `lt a 0` false; `ge a 0`, `le 0 b` true), as H compares the words
  of the operands, a pointer's included; or `eq`/`ne` of operands whose known bits along the block (`KbBits.kTake`) conflict
  (`KB.conflict`): the value is the constant of the decision (`stepInst_cmpConst`).

`checkFuncT T f₁ f₂` is, as `FoldConst`'s, two hops, with the integer claims of the transfer `T`:

* `mapFunc L f₁` (**hop A**, `aliasSim`): the uses of each `v` that `f₂` no longer defines, an alias statement of `f₁`, are
  replaced by its final alias, a value or an immediate.  The environments and the states are equal, so it is a refinement at
  `Rel.eqSubV` (equality where pointers are valid) with one environment.  The defining statements stay (hop B removes them), so
  they run, or are stuck, in both.  It is `AliasGen.aliasSimV_gen`: `AliasGen.AliasPoint`, at a point where `v` and its alias are
  in scope, they hold one value (a redefinition of an alias that is a value is impossible while `v` is in scope, and an immediate's
  value does not depend on the environment), with this checker's `client`: the integer claims, the claims about the words and the
  facts of the guard at the point hold of the environment at the state, and `BoundFit`, along the run (`holds_enter`,
  `RangeClientV.holds_enter_w`, `guard_enter`, `body_map`), from which a mask the claims say is redundant, a guarded difference, or
  a fit identity gives its operand's value, and a comparison the claims decide gives its constant (`hid_alias`);
* the removal of the dead statements (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`, lifted by `FuncSim.ofEqSub`).

`checkFunc codeFits` is `checkFuncT .int`, or else, in a constructor (`codeFits`), `checkFuncT .code`: the bound on the code only
adds to what is accepted, whatever the derivation of the claims does with it; or else `KbDemand.checkFunc`, a demand round of the
pass (masks removed because their uses read only bits inside them: no alias, a relation on the demanded bits, `s3/demand`).  The
pass applies demand rewrites only in a round with no other rewrite, so a step is one or the other.

`aliases T f₁ R f₂` infers `L`, a list `v ↦ t` of final aliases, from the claims `R` of `f₁` (`deriveHintT`: they say which
comparisons are decided); `aliasWf` checks what the proof uses of it: each entry is an
identity statement of `f₁`, a fit identity (a full mask, a zero sum or difference), or a mask that the claims there say is
redundant or that guards a guarded difference, its operand is `t` or an entry of
`L` with the final alias `t`, and both are in scope at the statement (`useOk`); or it is a fold of `f₁` to the immediate `t`; or
it is a comparison of `f₁` that the claims before it decide, and `t` is the constant of the decision.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx SimInv)
open Fe.Sonatina.Stage3.Place.RangeClientV (RBlkW holds_enter_w wentry_holds)
open Fe.Sonatina.Stage3.Place.KbBits (kTake kstep sextOf sextOk)

/-! ## The identities -/

theorem stepInst_zero_r {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    (hop : op = .or ∨ op = .xor) {x w : Nat} {vals : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st (.base (.bin op (.var x) (.imm w 0))) = .ok vals st') :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] ∧ st' = st := by
  rcases hx : e[x]? with _ | xv
  · rcases hop with rfl | rfl <;> simp [H.stepInst, H.evalOp, hx] at h
  refine ⟨xv, rfl, ?_⟩
  rcases hop with rfl | rfl <;>
  cases xv with
  | int bits a =>
    by_cases hb : bits = w
    · subst hb
      simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
      simp_all
    · simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, hb] at h
  | ptr b o =>
    by_cases hw : 256 = w
    · subst hw
      simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, H.ptrBin] at h
      simp_all
    · simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, hw] at h
  | agg fs => simp [H.stepInst, H.evalOp, hx, H.Val.isScalar] at h
  | cref g ty p => simp [H.stepInst, H.evalOp, hx, H.Val.isScalar] at h

theorem stepInst_zero_l {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {op : BinOp}
    (hop : op = .or ∨ op = .xor) {x w : Nat} {vals : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st (.base (.bin op (.imm w 0) (.var x))) = .ok vals st') :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] ∧ st' = st := by
  rcases hx : e[x]? with _ | xv
  · rcases hop with rfl | rfl <;> simp [H.stepInst, H.evalOp, hx, H.Val.isScalar] at h
  refine ⟨xv, rfl, ?_⟩
  rcases hop with rfl | rfl <;>
  cases xv with
  | int bits a =>
    by_cases hb : w = bits
    · subst hb
      simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
      simp_all
    · simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, hb] at h
  | ptr b o =>
    by_cases hw : w = 256
    · subst hw
      simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, H.ptrBin] at h
      simp_all
    · simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, hw] at h
  | agg fs => simp [H.stepInst, H.evalOp, hx, H.Val.isScalar] at h
  | cref g ty p => simp [H.stepInst, H.evalOp, hx, H.Val.isScalar] at h

/-- An identity that runs reads a value of `x`, and gives it. -/
theorem stepInst_identity {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt}
    {v x : Nat} (hid : identityOf s = some (v, x)) {vals : List H.Val} {st' : H.State}
    (h : H.stepInst c I e st s.inst = .ok vals st') :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] ∧ st' = st := by
  rcases s with ⟨ds, i⟩
  simp only at h
  unfold identityOf at hid
  simp only at hid
  split at hid
  · simp only [Option.some.injEq, Prod.mk.injEq] at hid
    obtain ⟨rfl, rfl⟩ := hid
    exact stepInst_zero_r (Or.inl rfl) h
  · simp only [Option.some.injEq, Prod.mk.injEq] at hid
    obtain ⟨rfl, rfl⟩ := hid
    exact stepInst_zero_l (Or.inl rfl) h
  · simp only [Option.some.injEq, Prod.mk.injEq] at hid
    obtain ⟨rfl, rfl⟩ := hid
    exact stepInst_zero_r (Or.inr rfl) h
  · simp only [Option.some.injEq, Prod.mk.injEq] at hid
    obtain ⟨rfl, rfl⟩ := hid
    exact stepInst_zero_l (Or.inr rfl) h
  · cases hid

/-! ## Comparisons decided whatever their operands hold, or by the known bits -/

theorem kConflictM_eq {KM : KbBits.KMap} {K : KbBits.KFacts} (h : ∀ v, KbBits.kmapGet KM v = K.lookup v)
    (a b : Operand) : kConflictM KM a b = kConflict K a b := by
  simp only [kConflictM, kConflict, KbBits.opKBM_eq h]

theorem cmpDecideM_eq {KM : KbBits.KMap} {K : KbBits.KFacts} (h : ∀ v, KbBits.kmapGet KM v = K.lookup v)
    (op : CmpOp) (a b : Operand) : cmpDecideM KM op a b = cmpDecide K op a b := by
  simp only [cmpDecideM, cmpDecide, kConflictM_eq h]

theorem cmpConstM_eq {KM : KbBits.KMap} {K : KbBits.KFacts} (h : ∀ v, KbBits.kmapGet KM v = K.lookup v)
    (s : HStmt) : cmpConstM KM s = cmpConst K s := by
  rcases s with ⟨ds, i⟩
  unfold cmpConstM cmpConst
  cases ds with
  | cons d ds' =>
    cases ds' with
    | nil =>
      cases i with
      | base bi =>
        cases bi with
        | cmp op a b => simp only [cmpDecideM_eq h]
        | _ => rfl
      | _ => rfl
    | cons _ _ => rfl
  | nil => rfl

theorem cmpConst_shape {K : KbBits.KFacts} {s : HStmt} {v : Nat} {bb : Bool} (h : cmpConst K s = some (v, bb)) :
    (∃ ty, s.dsts = [(v, ty)]) ∧ ∃ op a b, s.inst = .base (.cmp op a b) ∧ cmpDecide K op a b = some bb := by
  rcases s with ⟨ds, i⟩
  unfold cmpConst at h
  simp only at h
  split at h
  · rename_i v' ty op a b
    obtain ⟨bb', hd, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨ty, rfl⟩, op, a, b, rfl, hd⟩
  · cases h

theorem selfCmp_eval (op : CmpOp) (bits n : Nat) : op.eval bits n n = selfCmp op := by
  cases op <;> simp [CmpOp.eval, selfCmp]

theorem zeroImm_word {e : HEnv} {o : Operand} {z : H.Val} (h : zeroImm o = true) (hz : evalOp e o = some z) (st : H.State) :
    st.word z = 0 := by
  cases o with
  | var x => simp [zeroImm] at h
  | imm w n =>
    cases n with
    | zero => cases hz; rfl
    | succ n => simp [zeroImm] at h

/-- What `cmpDecide` decides is the comparison of the operands' words, where the known bits hold. -/
theorem cmpDecide_sound {e : HEnv} {K : KbBits.KFacts} (hK : K.Holds e) {op : CmpOp} {a b : Operand} {bb : Bool}
    (h : cmpDecide K op a b = some bb) {x y : H.Val} (hx : evalOp e a = some x) (hy : evalOp e b = some y) (st : H.State) :
    op.eval x.bits (st.word x) (st.word y) = bb := by
  unfold cmpDecide at h
  split at h
  · rename_i hab
    cases h
    obtain rfl := beq_iff_eq.mp hab
    rw [hx] at hy
    cases hy
    exact selfCmp_eval ..
  split at h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨hop, hz⟩ | ⟨hop, hz⟩ <;> cases op <;> simp at hop
    · simp [CmpOp.eval, zeroImm_word hz hx st]
    · simp [CmpOp.eval, zeroImm_word hz hy st]
  split at h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨hop, hz⟩ | ⟨hop, hz⟩ <;> cases op <;> simp at hop
    · simp [CmpOp.eval, zeroImm_word hz hy st]
    · simp [CmpOp.eval, zeroImm_word hz hx st]
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hop, hk⟩ := hc
    unfold kConflict at hk
    split at hk
    · rename_i ka kb hka hkb
      obtain ⟨n, hn, -, hsn⟩ := KbBits.opKB_sound hK hka
      obtain ⟨m, hm, -, hsm⟩ := KbBits.opKB_sound hK hkb
      rw [hn] at hx
      rw [hm] at hy
      cases hx
      cases hy
      have hne : n ≠ m := Steps.Schemas.conflict_ne hsn hsm hk
      rcases hop with hop | hop <;> cases op <;> simp at hop <;> simp [CmpOp.eval, H.State.word, H.Val.word, hne]
    · cases hk
  · cases h

/-- A comparison `cmpConst` decides gives its constant, where the known bits hold. -/
theorem stepInst_cmpConst {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {K : KbBits.KFacts}
    (hK : K.Holds e) {s : HStmt} {v : Nat} {bb : Bool} (h : cmpConst K s = some (v, bb)) {vals : List H.Val}
    (hi : H.stepInst c I e st s.inst = .ok vals st') : vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨-, op, a, b, hsi, hd⟩ := cmpConst_shape h
  rw [hsi] at hi
  obtain ⟨x, y, hx, hy, rfl⟩ := stepInst_cmp hi
  rw [cmpDecide_sound hK hd hx hy st]

/-! ## The aliases of a pair -/

/-- The statements of `f₁` whose value `f₂` no longer defines, each with its alias: the operand of an identity, of a fit
    identity or of a mask, the constant of a fold, or the constant of a comparison the claims `R` before it decide, or that
    `cmpConst` decides by the known bits along the block (the claims are only taken for a statement `f₂` lost that is none of
    the others).  The claims before a statement are the fold of the transfer `T` over the block so far (`factsTakeT`), and the
    known bits `kstep`'s, run only in a block that has such a statement. -/
def directs (T : Transfer) (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  let ids : Steps.NatMap Unit := .ofList (f₂.ids.map (·, ()))
  let lost (v : Nat) : Bool := (ids.find? v).isNone
  let shape (s : HStmt) : Option (Nat × Operand) :=
    match identityOf s <|> fitIdOf s <|> (maskOf s).map (fun (v, x, _) => (v, x)) <|> (sextOf s).map fun (v, _, x) => (v, x) with
    | some (v, x) => some (v, .var x)
    | none => (foldOf s).map fun (v, w, n) => (v, .imm w n)
  let pending (s : HStmt) : Option Nat :=
    match shape s, s.dsts with
    | none, [(v, _)] => if lost v then some v else none
    | _, _ => none
  let direct (F : RangeH.Facts) (KM : KbBits.KMap) (s : HStmt) : Option (Nat × Operand) :=
    match shape s with
    | some (v, t) => if lost v then some (v, t) else none
    | none => (pending s).bind fun v =>
      ((decidedBy F s v).map fun bb => (v, .imm 1 (if bb then 1 else 0))).orElse fun _ =>
        (cmpConstM KM s).bind fun (v', bb) => if v' == v then some (v, .imm 1 (if bb then 1 else 0)) else none
  f₁.blocks.flatMap fun b =>
    let claims := b.body.any fun s => (pending s).isSome
    (b.body.foldl (fun (F, KM, acc) s =>
        (if claims then T.step F s else F, if claims then KbBits.kstepM KM s else KM,
          match direct F KM s with | some p => p :: acc | none => acc))
      (factsTakeT T R b 0, (Steps.NatMap.empty : KbBits.KMap), [])).2.2.reverse

/-- Follow the aliases `D` from `t` through values, at most `n` steps: an immediate is its own. -/
def final (D : List (Nat × Operand)) : Nat → Operand → Operand
  | 0, t => t
  | n + 1, .var x => match D.lookup x with
    | some t => final D n t
    | none => .var x
  | _ + 1, .imm w n => .imm w n

/-- Map-backed `final` (O(log |D|) per hop). -/
def finalM (DM : Steps.NatMap Operand) : Nat → Operand → Operand
  | 0, t => t
  | n + 1, .var x => match DM.find? x with
    | some t => finalM DM n t
    | none => .var x
  | _ + 1, .imm w n => .imm w n

/-- Map-backed `directs` using `FactsM` and `f₂.idSet` for O(S log S) alias discovery. -/
def directsM (sm : StepM) (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  let ids : Steps.NatMap Unit := f₂.idSet
  let lost (v : Nat) : Bool := (ids.find? v).isNone
  let RM : Steps.NatMap (List (Nat × Iv)) := .ofList R
  let shape (s : HStmt) : Option (Nat × Operand) :=
    match identityOf s <|> fitIdOf s <|> (maskOf s).map (fun (v, x, _) => (v, x)) <|> (sextOf s).map fun (v, _, x) => (v, x) with
    | some (v, x) => some (v, .var x)
    | none => (foldOf s).map fun (v, w, n) => (v, .imm w n)
  let pending (s : HStmt) : Option Nat :=
    match shape s, s.dsts with
    | none, [(v, _)] => if lost v then some v else none
    | _, _ => none
  let direct (FM : RangeH.FactsM) (KM : KbBits.KMap) (s : HStmt) : Option (Nat × Operand) :=
    match shape s with
    | some (v, t) => if lost v then some (v, t) else none
    | none => (pending s).bind fun v =>
      ((decidedByM FM s v).map fun bb => (v, .imm 1 (if bb then 1 else 0))).orElse fun _ =>
        (cmpConstM KM s).bind fun (v', bb) => if v' == v then some (v, .imm 1 (if bb then 1 else 0)) else none
  f₁.blocks.flatMap fun b =>
    let claims := b.body.any fun s => (pending s).isSome
    let F0 : RangeH.FactsM := if claims then RangeH.FactsM.ofList ((RM.find? b.id).getD []) else ⟨.empty, []⟩
    (b.body.foldl (fun (FM, KM, acc) s =>
        (if claims then sm none FM s else FM, if claims then KbBits.kstepM KM s else KM,
          match direct FM KM s with | some p => p :: acc | none => acc))
      (F0, (Steps.NatMap.empty : KbBits.KMap), [])).2.2.reverse

/-- Map-backed `aliases` using `directsM` and `finalM`. -/
def aliasesM (sm : StepM) (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  let D := directsM sm f₁ R f₂
  let DM := Steps.NatMap.ofList D
  D.map fun p => (p.1, finalM DM D.length p.2)

def aliases (T : Transfer) (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  let D := directs T f₁ R f₂
  let DM := Steps.NatMap.ofList D
  D.map fun p => (p.1, finalM DM D.length p.2)

/-- `v ↦ t` is an entry of `L` the proof can use: `v` is the identity of a statement of `f` of operand `xd`, its fit identity
    (full mask, zero sum or difference), or the mask of one that is redundant there (`maskOk`), `xd` is `t` or has the
    final alias `t`, and both are in scope at that statement (`useOk` holds of an immediate); or `v` is the fold of a statement
    of `f` to the immediate `t`; or `v` is a comparison of `f` that the claims `R` before it decide (`decidedBy`), or that
    `cmpConst` decides by the known bits before it (`kTake`), and `t` is the constant of the decision.  The kinds are tried in this order (the statement of a kind is none of the others', but a
    comparison of two immediates is a fold and a decided comparison).  `D` and `dom` are `f`'s definitions and dominator tree, which
    `aliasWf` computes once for all the entries. -/
def entryOk (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint) (L : List (Nat × Operand))
    (v : Nat) (t : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p =>
    let ok (xd : Nat) : Bool := (t == .var xd || L.lookup xd == some t) &&
      useOk D dom b.id p.2 t && useOk D dom b.id p.2 (.var xd)
    match identityOf p.1 with
    | some (v', xd) => v' == v && ok xd
    | none => match fitIdOf p.1 with
      | some (v', xd) => v' == v && ok xd
      | none => match maskOf p.1 with
        | some (v', xd, m) => v' == v && maskOk T f R RW b p.2 xd m && ok xd
        | none => match sextOf p.1 with
          | some (v', bi, xd) => v' == v && sextOk (kTake b p.2) bi xd && ok xd
          | none => match foldOf p.1 with
            | some (v', w, n) => v' == v && t == .imm w n
            | none => p.1.dsts.map (·.1) == [v] &&
                (match decidedBy (factsTakeT T R b p.2) p.1 v with
                  | some bb => t == .imm 1 (if bb then 1 else 0)
                  | none => match cmpConst (kTake b p.2) p.1 with
                    | some (v', bb) => v' == v && t == .imm 1 (if bb then 1 else 0)
                    | none => false)

/-- Check `entryOk` at a specific statement `(b, k, s)` using a precomputed `NatMap` of `L` (`aliasWf_of_aliasWfM`). -/
def entryOkAt (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint)
    (LM : Steps.NatMap Operand) (b : HBlock) (k : Nat) (s : HStmt) (v : Nat) (t : Operand) : Bool :=
  let ok (xd : Nat) : Bool := (t == .var xd || LM.find? xd == some t) &&
    useOk D dom b.id k t && useOk D dom b.id k (.var xd)
  match identityOf s with
  | some (v', xd) => v' == v && ok xd
  | none => match fitIdOf s with
    | some (v', xd) => v' == v && ok xd
    | none => match maskOf s with
      | some (v', xd, m) => v' == v && maskOk T f R RW b k xd m && ok xd
      | none => match sextOf s with
        | some (v', bi, xd) => v' == v && sextOk (kTake b k) bi xd && ok xd
        | none => match foldOf s with
          | some (v', w, n) => v' == v && t == .imm w n
          | none => s.dsts.map (·.1) == [v] &&
              (match decidedBy (factsTakeT T R b k) s v with
                | some bb => t == .imm 1 (if bb then 1 else 0)
                | none => match cmpConst (kTake b k) s with
                  | some (v', bb) => v' == v && t == .imm 1 (if bb then 1 else 0)
                  | none => false)

/-- `aliasWf` using precomputed `blockMap`, `defs`, `dom`, `defMap`, and a `NatMap` for `L` (`aliasWf_of_aliasWfM`). -/
def aliasWfM (T : Transfer) (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree)
    (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let LM : Steps.NatMap Operand := .ofList L
  L.all fun p => match dm.find? p.1 with
    | some (bId, k, s) => match bm.find? bId with
      | some b => entryOkAt T f D dom R RW LM b k s p.1 p.2
      | none => false
    | none => false

/-- Check `entryOkAt` using already-stepped map-backed `FM` (`factsTakeT`) and `KM` (`kTake`) at statement `(b, k, s)`. -/
def entryOkAtStepped (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint)
    (LM : Steps.NatMap Operand) (FM : RangeH.FactsM) (KM : KbBits.KMap) (b : HBlock) (k : Nat) (s : HStmt)
    (v : Nat) (t : Operand) : Bool :=
  let ok (xd : Nat) : Bool := (t == .var xd || LM.find? xd == some t) &&
    useOk D dom b.id k t && useOk D dom b.id k (.var xd)
  match identityOf s with
  | some (v', xd) => v' == v && ok xd
  | none => match fitIdOf s with
    | some (v', xd) => v' == v && ok xd
    | none => match maskOf s with
      | some (v', xd, m) => v' == v &&
          ((FM.getIv xd).any (·.hi ≤ m) || maskRedundant ⟨(gTake T f R RW b k).iv, []⟩ xd m) && ok xd
      | none => match sextOf s with
        | some (v', bi, xd) => v' == v && KbBits.sextOkM KM bi xd && ok xd
        | none => match foldOf s with
          | some (v', w, n) => v' == v && t == .imm w n
          | none => s.dsts.map (·.1) == [v] &&
              (match decidedByM FM s v with
                | some bb => t == .imm 1 (if bb then 1 else 0)
                | none => match cmpConstM KM s with
                  | some (v', bb) => v' == v && t == .imm 1 (if bb then 1 else 0)
                  | none => false)

theorem entryOkAtStepped_eq {T : Transfer} {f : HFunc} {D : Steps.NatMap Steps.Def} {dom : Steps.DomTree}
    {R RW : Hint} {LM : Steps.NatMap Operand} {FM : RangeH.FactsM} {KM : KbBits.KMap} {b : HBlock} {k : Nat}
    {s : HStmt} {v : Nat} {t : Operand}
    (hF : FM.Equiv none (factsTakeT T R b k)) (hK : ∀ u, KbBits.kmapGet KM u = (kTake b k).lookup u) :
    entryOkAtStepped T f D dom R RW LM FM KM b k s v t = entryOkAt T f D dom R RW LM b k s v t := by
  have hmr : ∀ xd m, (FM.getIv xd).any (·.hi ≤ m) = maskRedundant (factsTakeT T R b k) xd m := fun xd m => by
    simp only [maskRedundant, Facts.opIv, hF.1 xd]
  simp only [entryOkAtStepped, entryOkAt, maskOk, hmr, decidedByM_eq hF, KbBits.sextOkM_eq hK, cmpConstM_eq hK]

/-- Single forward pass over `post` (starting at index `k` with map-backed facts `FM` and known bits `KM`), checking all entries
    recorded in `kMap` without replaying `factsTakeT`/`kTake` from 0. -/
def bodyWalkEntries (sm : StepM) (T : Transfer) (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (R RW : Hint)
    (LM : Steps.NatMap Operand) (b : HBlock) (kMap : Steps.NatMap (List (Nat × Operand))) :
    Nat → RangeH.FactsM → KbBits.KMap → List HStmt → Bool
  | _, _, _, [] => true
  | k, FM, KM, s :: rest =>
    let okHere := match kMap.find? k with
      | none => true
      | some es => es.all fun (v, t) => entryOkAtStepped T f D dom R RW LM FM KM b k s v t
    okHere && bodyWalkEntries sm T f D dom R RW LM b kMap (k + 1) (sm none FM s) (KbBits.kstepM KM s) rest

private theorem bodyWalkEntries_sound {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree)
    (R RW : Hint) (LM : Steps.NatMap Operand) (b : HBlock) (kMap : Steps.NatMap (List (Nat × Operand))) :
    ∀ (pre post : List HStmt) (FM : RangeH.FactsM) (KM : KbBits.KMap),
      b.body = pre ++ post →
      FM.Equiv none (factsTakeT T R b pre.length) →
      (∀ u, KbBits.kmapGet KM u = (kTake b pre.length).lookup u) →
      bodyWalkEntries sm T f D dom R RW LM b kMap pre.length FM KM post = true →
      ∀ (j : Nat) (s : HStmt), post[j]? = some s →
        ∀ (v : Nat) (t : Operand), (v, t) ∈ (kMap.find? (pre.length + j)).getD [] →
          entryOkAt T f D dom R RW LM b (pre.length + j) s v t = true
  | _, [], _, _, _, _, _, _, j, _, hs, _, _, _ => by simp at hs
  | pre, s :: rest, FM, KM, hbody, hF, hK, hwalk, j, s', hs', v, t, hmem => by
    simp only [bodyWalkEntries, Bool.and_eq_true] at hwalk
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hs' hmem ⊢
      subst hs'
      cases hf : kMap.find? pre.length with
      | none => rw [hf] at hmem; simp at hmem
      | some es =>
        rw [hf] at hmem hwalk
        have he := List.all_eq_true.mp hwalk.1 (v, t) hmem
        rwa [entryOkAtStepped_eq hF hK] at he
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hs'
      have hbody' : b.body = (pre ++ [s]) ++ rest := by simpa [List.append_assoc] using hbody
      have hsAt : b.body[pre.length]? = some s := by rw [hbody, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hlen : (pre ++ [s]).length = pre.length + 1 := by simp
      have hF' : (sm none FM s).Equiv none (factsTakeT T R b (pre ++ [s]).length) := by
        rw [hlen, factsTakeT_succ hsAt]
        exact hsm none FM _ s hF
      have hK' : ∀ u, KbBits.kmapGet (KbBits.kstepM KM s) u = (kTake b (pre ++ [s]).length).lookup u := by
        intro u
        rw [hlen, KbBits.kTake_succ hsAt]
        exact KbBits.kstepM_get hK s u
      have hwalk' : bodyWalkEntries sm T f D dom R RW LM b kMap (pre ++ [s]).length (sm none FM s) (KbBits.kstepM KM s) rest = true := by
        simpa [hlen] using hwalk.2
      have hrec := bodyWalkEntries_sound hsm f D dom R RW LM b kMap (pre ++ [s]) rest (sm none FM s) (KbBits.kstepM KM s)
        hbody' hF' hK' hwalk' j' s' hs' v t
      have hidx : pre.length + (j' + 1) = (pre ++ [s]).length + j' := by omega
      rw [hidx] at hmem ⊢
      exact hrec hmem

/-- Single-pass `aliasWfM`: checks `identityOf`/`fitIdOf`/`foldOf` entries directly in O(1), and verifies all
    remaining entries in a single forward pass per block using map-backed `FactsM` (`aliasWfM_of_aliasWfFast`). -/
def aliasWfFast (sm : StepM) (T : Transfer) (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree)
    (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let LM : Steps.NatMap Operand := .ofList L
  let RM : Steps.NatMap (List (Nat × Iv)) := .ofList R
  let isDirect (s : HStmt) : Bool :=
    (identityOf s).isSome || (fitIdOf s).isSome || (foldOf s).isSome
  let byBlk : Steps.NatMap (Steps.NatMap (List (Nat × Operand))) :=
    L.foldl (fun acc (v, t) =>
      match dm.find? v with
      | some (bId, k, s) =>
        if isDirect s then acc
        else
          let km := (acc.find? bId).getD .empty
          acc.insert bId (km.insert k ((v, t) :: (km.find? k).getD []))
      | none => acc) .empty
  let okWalk := f.blocks.all fun b =>
    match byBlk.find? b.id with
    | none => true
    | some kMap => bodyWalkEntries sm T f D dom R RW LM b kMap 0 (RangeH.FactsM.ofList ((RM.find? b.id).getD [])) .empty b.body
  okWalk && L.all fun (v, t) =>
    match dm.find? v with
    | some (bId, k, s) =>
      match bm.find? bId with
      | some b =>
        if isDirect s then entryOkAt T f D dom R RW LM b k s v t
        else match byBlk.find? bId with
          | some kMap => ((kMap.find? k).getD []).contains (v, t)
          | none => false
      | none => false
    | none => false

theorem aliasWfM_of_aliasWfFast {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}
    (hP : hPre f = true) (h : aliasWfFast sm T f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap R RW L = true) :
    aliasWfM T f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap R RW L = true := by
  unfold aliasWfFast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hwalk, hall⟩ := h
  unfold aliasWfM
  refine List.all_eq_true.mpr fun ⟨v, t⟩ hp => ?_
  have he := List.all_eq_true.mp hall (v, t) hp
  dsimp only at he ⊢
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at he; cases he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    rw [hdm] at he; dsimp only at he ⊢
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at he; cases he
    | some b =>
      rw [hbm] at he; dsimp only at he ⊢
      split at he
      · exact he
      · cases hby : (L.foldl _ Steps.NatMap.empty).find? bId with
        | none => rw [hby] at he; cases he
        | some kMap =>
          rw [hby] at he
          have hmem : (v, t) ∈ (kMap.find? k).getD [] := by simpa using he
          obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
          have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
          have hfb : f.block? bId = some b := HFunc.blockMap_find? f bId ▸ hbm
          have hbk : blk' = b := Option.some.inj (hfb'.symm.trans hfb)
          subst hbk
          have hw := List.all_eq_true.mp hwalk blk' hbm'
          rw [hbId, hby] at hw
          dsimp only at hw
          rw [← hbId] at hw
          have hF0 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])).Equiv none
              (factsTakeT T R blk' 0) := by
            rw [Steps.NatMap.find?_ofList]
            exact RangeH.FactsM.ofList_equiv none (R.get blk'.id)
          have hres := bodyWalkEntries_sound hsm f (Steps.defsOf f.skel) f.dom R RW (Steps.NatMap.ofList L) blk' kMap
            [] blk'.body (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])) .empty
            rfl hF0 (fun _ => rfl) hw k s hs' v t
          simpa using hres (by simpa using hmem)

def aliasWf (T : Transfer) (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Bool :=
  let D := Steps.defsOf f.skel
  let dom := f.dom
  L.all fun p => entryOk T f D dom R RW L p.1 p.2

theorem aliasWf_of_aliasWfM {T : Transfer} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}
    (hP : hPre f = true) (h : aliasWfM T f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap R RW L = true) :
    aliasWf T f R RW L = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have he := List.all_eq_true.mp h p hp
  cases hdm : f.defMap.find? p.1 with
  | none => simp [hdm] at he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    simp only [hdm] at he
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at he
    | some b =>
      simp only [hbm] at he
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some b := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = b := Option.some.inj (hfb'.symm.trans hfb)
      subst hbk
      refine List.any_eq_true.mpr ⟨blk', hbm', List.any_eq_true.mpr ⟨(s, k), List.mem_zipIdx_iff_getElem?.mpr hs', ?_⟩⟩
      simpa only [entryOkAt, Steps.NatMap.find?_ofList] using he

/-! ## What the check gives -/

theorem identityOf_dsts {s : HStmt} {v x : Nat} (h : identityOf s = some (v, x)) :
    s.dsts.map (·.1) = [v] := by
  rcases s with ⟨ds, i⟩
  unfold identityOf at h
  simp only at h
  split at h <;> simp_all

/-- The statement `s` at `(blk, k)` defines `v` as `t`: an identity of the value `t`, a fit identity of it, or a mask of it that
    is redundant at that point (`maskOk`), or a fold to the immediate `t`, or a comparison the claims `R` at that point decide or
    `cmpConst` decides by the known bits there, `t` the constant of the decision. -/
def AliasAt (T : Transfer) (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) (t : Operand) : Prop :=
  (∃ xd, t = .var xd ∧ (identityOf s = some (v, xd) ∨ fitIdOf s = some (v, xd) ∨
    (∃ m, maskOf s = some (v, xd, m) ∧ maskOk T f R RW blk k xd m = true) ∨
    ∃ bi, sextOf s = some (v, bi, xd) ∧ sextOk (kTake blk k) bi xd = true)) ∨
  (∃ w n, t = .imm w n ∧ foldOf s = some (v, w, n)) ∨
  (∃ bb, decidedBy (factsTakeT T R blk k) s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)) ∨
  ∃ bb, cmpConst (kTake blk k) s = some (v, bb) ∧ t = .imm 1 (if bb then 1 else 0)

theorem AliasAt.dsts {T : Transfer} {f : HFunc} {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {t : Operand}
    (h : AliasAt T f R RW blk k s v t) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases h with ⟨xd, -, h | h | ⟨m, h, -⟩ | ⟨bi, h, -⟩⟩ | ⟨w, n, -, h⟩ | ⟨bb, h, -⟩ | ⟨bb, h, -⟩
  · have := identityOf_dsts h
    cases hd : s.dsts with
    | nil => simp [hd] at this
    | cons d ds =>
      rcases d with ⟨v', ty⟩
      simp [hd] at this
      exact ⟨ty, by rw [this.1, this.2]⟩
  · exact fitIdOf_dsts h
  · exact maskOf_dsts h
  · exact KbBits.sextOf_dsts h
  · exact foldOf_dsts h
  · exact decidedBy_dsts h
  · exact (cmpConst_shape h).1

/-- An entry `v ↦ t` of `L`: the statement of `f` that defines `v` aliases it to `t₀` (`AliasAt`, by the claims `R` of the transfer
    `T` and `RW`), which is `t` or a value with the final alias `t`, and the values among `t` and `t₀` are in scope at it. -/
def WfW (T : Transfer) (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s t₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    AliasAt T f R RW blk k s v t₀ ∧ (t₀ = t ∨ ∃ xd, t₀ = .var xd ∧ L.lookup xd = some t) ∧
    (∀ x, t = .var x → DomAt f.skel f.dom b k x) ∧ (∀ xd, t₀ = .var xd → DomAt f.skel f.dom b k xd)

/-- The entries of `L` are aliases by the integer claims `R` of the transfer `T` and some inductive claims about the words. -/
def Wf (T : Transfer) (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Prop := ∃ RW, hintOkW f RW = true ∧ WfW T f R RW L

theorem wf_of_aliasWf {T : Transfer} {f : HFunc} {R RW : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : aliasWf T f R RW L = true) : WfW T f R RW L := by
  intro v t hl
  have hm := Steps.mem_of_lookup hl
  have he : entryOk T f (Steps.defsOf f.skel) f.dom R RW L v t = true := by
    unfold aliasWf at h
    exact List.all_eq_true.mp h (v, t) hm
  unfold entryOk at he
  obtain ⟨b, hbm, he⟩ := List.any_eq_true.mp he
  obtain ⟨⟨s, k⟩, hsk, he⟩ := List.any_eq_true.mp he
  have hs : b.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  have hb := hblock?_of_mem hP hbm
  -- the operand `xd` of an identity or a mask, and its alias `t`
  have hvar : ∀ xd, ((t == .var xd || L.lookup xd == some t) &&
      useOk (Steps.defsOf f.skel) f.dom b.id k t && useOk (Steps.defsOf f.skel) f.dom b.id k (.var xd)) = true →
      ((Operand.var xd = t ∨ ∃ xd', Operand.var xd = .var xd' ∧ L.lookup xd' = some t) ∧
        (∀ x, t = .var x → DomAt f.skel f.dom b.id k x) ∧
        (∀ xd', Operand.var xd = .var xd' → DomAt f.skel f.dom b.id k xd')) := by
    intro xd hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hxd, hu⟩, hu'⟩ := hok
    refine ⟨?_, fun x hx => ?_, fun xd' hx => ?_⟩
    · rcases hxd with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr ⟨xd, rfl, h1⟩
    · subst hx
      exact Steps.useOk_sound (hPre_ids hP) hu
    · cases hx
      exact Steps.useOk_sound (hPre_ids hP) hu'
  cases hid : identityOf s with
  | none =>
    cases hfm : fitIdOf s with
    | none =>
      cases hmk : maskOf s with
      | none =>
        cases hsx : sextOf s with
        | none =>
          cases hfo : foldOf s with
          | none =>
            cases hdc : decidedBy (factsTakeT T R b k) s v with
            | none =>
              cases hcc : cmpConst (kTake b k) s with
              | none => simp [hid, hfm, hmk, hsx, hfo, hdc, hcc] at he
              | some p =>
                obtain ⟨v', bb⟩ := p
                simp only [hid, hfm, hmk, hsx, hfo, hdc, hcc, Bool.and_eq_true, beq_iff_eq] at he
                obtain ⟨-, rfl, rfl⟩ := he
                exact ⟨b.id, k, b, s, .imm 1 (if bb then 1 else 0), hb, hs, Or.inr (Or.inr (Or.inr ⟨bb, hcc, rfl⟩)),
                  Or.inl rfl, (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
            | some bb =>
              simp only [hid, hfm, hmk, hsx, hfo, hdc, Bool.and_eq_true, beq_iff_eq] at he
              obtain ⟨-, rfl⟩ := he
              exact ⟨b.id, k, b, s, .imm 1 (if bb then 1 else 0), hb, hs, Or.inr (Or.inr (Or.inl ⟨bb, hdc, rfl⟩)), Or.inl rfl,
                (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
          | some p =>
            obtain ⟨v', w, n⟩ := p
            simp only [hid, hfm, hmk, hsx, hfo, Bool.and_eq_true, beq_iff_eq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨b.id, k, b, s, .imm w n, hb, hs, Or.inr (Or.inl ⟨w, n, rfl, hfo⟩), Or.inl rfl, (fun x hx => by cases hx),
              (fun xd hx => by cases hx)⟩
        | some p =>
          obtain ⟨v', bi, xd⟩ := p
          simp only [hid, hfm, hmk, hsx, Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨⟨rfl, hsk⟩, hok⟩ := he
          exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inr (Or.inr (Or.inr ⟨bi, hsx, hsk⟩))⟩,
            hvar xd (by simpa using hok)⟩
      | some p =>
        obtain ⟨v', xd, m⟩ := p
        simp only [hid, hfm, hmk, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨⟨rfl, hr⟩, hok⟩ := he
        exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inr (Or.inr (Or.inl ⟨m, hmk, hr⟩))⟩,
          hvar xd (by simpa using hok)⟩
    | some p =>
      obtain ⟨v', xd⟩ := p
      simp only [hid, hfm, Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, hok⟩ := he
      exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inr (Or.inl hfm)⟩, hvar xd (by simpa using hok)⟩
  | some p =>
    obtain ⟨v', xd⟩ := p
    simp only [hid, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, hok⟩ := he
    exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inl hid⟩, hvar xd (by simpa using hok)⟩

/-! ## The aliases, a client of `AliasGen` -/

section inv

variable {T : Transfer} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- What `AliasGen` needs of an entry of `L`: `v` is the result of its alias statement, and its final alias is in scope
    there. -/
theorem WfW.locatedDef (hW : WfW T f R RW L) : LocatedDef f L := fun v t hl => by
  obtain ⟨b, k, blk, s, t₀, hb, hs, hid, -, hdx, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], hdx⟩

/-- A statement that gives values and is an identity gives its operand's. -/
theorem hstep_identity {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v xd : Nat} (h : HStep c I e st s (.ok vals st')) (hid : identityOf s = some (v, xd)) :
    ∃ xv, e[xd]? = some xv ∧ vals = [xv] := by
  cases h with
  | ok hi =>
    obtain ⟨xv, hx, hv, -⟩ := stepInst_identity hid hi
    exact ⟨xv, hx, hv⟩
  | alloca hs _ _ _ => rcases s with ⟨ds, i⟩; simp only at hs; subst hs; simp [identityOf] at hid
  | objAlloc hs _ _ _ => rcases s with ⟨ds, i⟩; simp only at hs; subst hs; simp [identityOf] at hid
  | malloc hs _ _ _ _ _ => rcases s with ⟨ds, i⟩; simp only at hs; subst hs; simp [identityOf] at hid

/-- A statement that gives values and is an alias entry (an identity, a fit identity, a mask the claims or the guard say is
    redundant, a fold, or a comparison the claims or the known bits decide) gives its alias's value, where the environment fits and the calldata
    fits. -/
theorem hstep_alias {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st' : H.State} {blk : HBlock} {k : Nat} {s : HStmt}
    {vals : List H.Val} {v : Nat} {t : Operand} (hcf : CalldataFits I) (hF : (factsTakeT T R blk k).Holds e)
    (hG : Facts.Holds e ⟨(gTake T f R RW blk k).iv, []⟩) (hK : (kTake blk k).Holds e) (hE : BoundFit e)
    (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hid : AliasAt T f R RW blk k s v t) :
    ∃ tv, H.evalOp e t = some tv ∧ vals = [tv] := by
  rcases hid with ⟨xd, rfl, hid | hfm | ⟨m, hm, hr⟩ | ⟨bi, hsx, hsk⟩⟩ | ⟨w, n, rfl, hf⟩ | ⟨bb, hd, rfl⟩ | ⟨bb, hc, rfl⟩
  · exact hstep_identity h hid
  · cases h with
    | ok hi =>
      obtain ⟨xv, hx, hv, -⟩ := stepInst_fitId_env hfm hE hi
      exact ⟨xv, hx, hv⟩
    | alloca hs _ _ _ => rw [fitIdOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hfm; cases hfm
    | objAlloc hs _ _ _ => rw [fitIdOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hfm; cases hfm
    | malloc hs _ _ _ _ _ => rw [fitIdOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hfm; cases hfm
  · cases h with
    | ok hi =>
      unfold maskOk at hr
      rcases Bool.or_eq_true_iff.mp hr with hr | hr
      · exact stepInst_mask hm hr hF hi
      · exact stepInst_mask hm hr hG hi
    | alloca hs _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
    | objAlloc hs _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
    | malloc hs _ _ _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
  · cases h with
    | ok hi =>
      exact KbBits.stepInst_sext hK hsx hsk hi fun r hr n hn => by
        subst hr hn
        obtain ⟨ty, hty⟩ := KbBits.sextOf_dsts hsx
        rw [hty] at hbv
        exact bindVals_int_lt hbv
    | alloca hs _ _ _ => rw [KbBits.sextOf_inst hsx] at hs; cases hs
    | objAlloc hs _ _ _ => rw [KbBits.sextOf_inst hsx] at hs; cases hs
    | malloc hs _ _ _ _ _ => rw [KbBits.sextOf_inst hsx] at hs; cases hs
  · exact ⟨.int w n, rfl, (hstep_fold h hf).1⟩
  · obtain ⟨-, -, rfl⟩ := decidedBy_sound hcf hF hd h hbv
    exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
  · obtain ⟨-, op, a, b, hsi, -⟩ := cmpConst_shape hc
    cases h with
    | ok hi => exact ⟨_, rfl, stepInst_cmpConst hK hc hi⟩
    | alloca hs _ _ _ => rw [hsi] at hs; cases hs
    | objAlloc hs _ _ _ => rw [hsi] at hs; cases hs
    | malloc hs _ _ _ _ _ => rw [hsi] at hs; cases hs

/-- A statement that gives values and defines a value that has an alias is its alias statement, and gives the final alias's
    value: its alias `t₀` is the final alias, or a value in scope whose final alias it is. -/
theorem hid_alias {c : H.Ctx} {I : ExecutionEnv} (hP : hPre f = true) (hW : WfW T f R RW L) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hcf : CalldataFits I)
    (hF : (factsTakeT T R blk k).Holds e) (hG : Facts.Holds e ⟨(gTake T f R RW blk k).iv, []⟩) (hK : (kTake blk k).Holds e)
    (hE : BoundFit e) (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∀ v t, L.lookup v = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro v t hl j hj
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hidv, ht₀, -, hdxd⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hidv.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
  obtain ⟨tv, htv, rfl⟩ := hstep_alias hcf hF hG hK hE h hbv hidv
  obtain rfl : j = 0 := by
    rw [hty] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  refine ⟨tv, by simp, ?_⟩
  rcases ht₀ with rfl | ⟨xd, rfl, hxl⟩
  · exact htv
  · obtain ⟨val, h1, h2⟩ := hα xd t hxl (hdxd xd rfl) (hW.locatedDef.target hP hxl hb hr (hdxd xd rfl))
    have h3 : e[xd]? = some tv := htv
    rw [h3] at h1
    cases h1
    exact h2

/-- A statement that is a call defines no value that has an alias. -/
theorem hid_call (hP : hPre f = true) (hW : WfW T f R RW L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand} (hl : L.lookup v = some t)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hid, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs hvm
  rcases hid with ⟨xd, -, hid | hfm | ⟨m, hm, -⟩ | ⟨bi, hsx, -⟩⟩ | ⟨w, n, -, hf⟩ | ⟨bb, hd, -⟩ | ⟨bb, hc, -⟩
  · rcases s with ⟨ds, i⟩
    simp only at hsi
    subst hsi
    simp [identityOf] at hid
  · rw [fitIdOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hfm
    cases hfm
  · rw [maskOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hm
    cases hm
  · rw [KbBits.sextOf_inst hsx] at hsi
    cases hsi
  · rw [foldOf_eq_none (fun op a b h => by rw [hsi] at h; cases h)
      (fun op a b h => by rw [hsi] at h; cases h) (fun a h => by rw [hsi] at h; cases h)
      (fun op a ty h => by rw [hsi] at h; cases h) (fun ws h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · exact decidedBy_ne_call hd hsi
  · obtain ⟨-, op, a, b, hsi', -⟩ := cmpConst_shape hc
    rw [hsi] at hsi'
    cases hsi'

end inv

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {T : Transfer} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- The claims at the point before statement `k` of `blk`, in `e` at `st`: the integer claims `R` of the transfer `T`, the claims
    about the words `RW`, the facts of the guard and the known bits. -/
def ClaimsAt (T : Transfer) (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (e : HEnv) (st : H.State) : Prop :=
  (factsTakeT T R blk k).Holds e ∧ (factsTakeW RW blk k).WHolds st e ∧ (gTake T f R RW blk k).Holds st e ∧ (kTake blk k).Holds e

/-- The claims along the statements of a block, and the environment fits: the client of the aliases at `SimInv.eqSubV`, where the
    calldata fits and the transfer `T` keeps its claims. -/
def bodyClient (hP : hPre f = true) (hW : WfW T f R RW L) (hcf : CalldataFits I) (hT : T.IntSound I) :
    AliasGen.BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAt T f R RW blk k e st) ∧ BoundFit e
  stepOk hb _ hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg, hFk⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
    exact ⟨hT.step hFi hst hbv, wstep_wholds hcf hV.1 hFw hst hbv, gstep_holds hFi hFg hV.1 hst hbv hadv,
      KbBits.kstep_holds hFk hst hbv⟩),
    hF.2.bindVals hbv⟩
  stepCall hb _ hs _ hV hF hsi hbv _ hadv _ := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg, hFk⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
    exact ⟨hT.call hFi hsi hbv, wstep_wholds_call hV.1 hadv hFw hsi hbv, gstep_call hFg hV.1 hsi hbv hadv,
      KbBits.kstep_call hFk hsi hbv⟩),
    hF.2.bindVals hbv⟩
  hidStep hb hr hs hα _ hF hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
      (hid_alias hP hW hb hr hs hα hcf (hF.1 _ hb).1 (hF.1 _ hb).2.2.1.2 (hF.1 _ hb).2.2.2 hF.2 hst hbv)
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases and the claims
    hold, the environment fits and is valid at the state's blocks and the memory is valid, and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : WfW T f R RW L) (hcf : CalldataFits I)
    (hT : T.IntSound I) (hCk : CallValid C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → (SimInv.eqSubV c I).V e st → ClaimsAt T f R RW blk k e st →
        BoundFit e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L b (k + l.length) e₂ ∧ (SimInv.eqSubV c I).V e₂ st₂ ∧ ClaimsAt T f R RW blk (k + l.length) e₂ st₂ ∧
            BoundFit e₂ := by
  intro l k post e st o hd hα hV hF hE h
  have hK : (bodyClient (c := c) hP hW hcf hT).P b k e st := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact hF, hE⟩
  obtain ⟨hrun, hend⟩ := AliasGen.body_mapV hP (hW.locatedDef.covered hP) (bodyClient hP hW hcf hT) hCk hb hr l hd hα hV hK h
  exact ⟨hrun, fun e₂ st₂ ho => ⟨(hend e₂ st₂ ho).1, (hend e₂ st₂ ho).2.1, (hend e₂ st₂ ho).2.2.1 blk hb,
    (hend e₂ st₂ ho).2.2.2⟩⟩

/-- On entering block `b` in `env` at `st`, before its phis: the relation the guard of `b` names holds. -/
def RBlkG (f : HFunc) (RW : Hint) (env : HEnv) (st : H.State) (b : Nat) : Prop :=
  ∀ blk, f.block? b = some blk → GFacts.Holds st env ⟨guardOf f RW blk, []⟩

/-- The claims along a run, and the environment fits: the client of the aliases at `SimInv.eqSubV`, where the integer claims of the
    transfer `T` and the claims about the words are inductive, the calldata fits and `T` keeps its claims. -/
def client (hP : hPre f = true) (hW : WfW T f R RW L) (hok : hintOkT T f R = true) (hokW : hintOkW f RW = true)
    (hcf : CalldataFits I) (hT : T.IntSound I) : AliasGen.ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hW hcf hT
  Pb env st prev b := RBlkT T f R env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    refine ⟨holds_enterT hok hb hi hR.1 he, holds_enter_w hokW hb hi hR.2.1 he, ?_,
      by rw [KbBits.kTake_zero]; exact KbBits.holds_nil _⟩
    rw [gTake_zero]
    exact guard_enter (hR.2.2.1 _ hb) he, hR.2.2.2.enter he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_wholds (hF.1 _ hb).2.1 ht⟩, fun _ hd => guard_edge hb (hF.1 _ hb).2.1 ht hd, hF.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOkT_entry_nil (hT.entry f) hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp⟩

/-- The aliases substituted: the same behaviour at the relation that carries pointer validity, for the call relations that keep
    pointers valid, where the calldata fits and the transfer `T` keeps its claims. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf T f R L) (hok : hintOkT T f R = true) (c : H.Ctx) (I : ExecutionEnv)
    (hcf : CalldataFits I) (hT : T.IntSound I) : FuncSimV c I (mapFunc L f) f := by
  obtain ⟨RW, hokW, hW⟩ := hW
  exact AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW hok hokW hcf hT)

/-! ### Guard-propagated integer claims (`hintOkG`, `aliasSimG`) -/

private theorem setIv_foldl_holds {e : HEnv} :
    ∀ (ps : List (Nat × Iv)) {F : RangeH.Facts}, F.Holds e →
      (∀ v i, (v, i) ∈ ps → ∃ n, e[v]? = some (.int 256 n) ∧ n < 2 ^ 256 ∧ i.Sat n) →
      (ps.foldl (fun F p => F.setIv (.var p.1) p.2) F).Holds e
  | [], _, hF, _ => hF
  | (x, ix) :: ps, F, hF, hp => by
    refine setIv_foldl_holds ps ?_ (fun v i hm => hp v i (List.mem_cons_of_mem _ hm))
    refine ⟨fun v i hl => ?_, hF.2⟩
    simp only [RangeH.Facts.setIv, List.lookup] at hl
    by_cases hvx : v = x
    · subst hvx
      simp only [beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      exact hp v ix (List.mem_cons_self ..)
    · have hne : (v == x) = false := beq_false_of_ne hvx
      simp only [hne] at hl
      exact hF.1 v i hl

private theorem takeG_zero (T : Transfer) (f : HFunc) (R RW : Hint) (t : HBlock) :
    takeG T f R RW t 0 = (⟨R.get t.id, []⟩, ⟨guardOf f RW t, []⟩) := by
  simp [takeG]

private theorem takeG_succ {T : Transfer} {f : HFunc} {R RW : Hint} {t : HBlock} {k : Nat}
    {s : HStmt} (hs : t.body[k]? = some s) :
    takeG T f R RW t (k + 1) = stepG T (takeG T f R RW t k) s := by
  unfold takeG
  rw [List.take_add_one, hs]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem stepG_holds {T : Transfer} {I : ExecutionEnv} (hT : T.IntSound I)
    {c : H.Ctx} {e e₁ : HEnv} {st st₁ : H.State} {FG : RangeH.Facts × GFacts} {s : HStmt}
    {vals : List H.Val} (hF : FG.1.Holds e) (hG : FG.2.Holds st e) (hV : EnvValid st.blocks.size e)
    (hst : HStep c I e st s (.ok vals st₁)) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hadv : st.Ext st₁) :
    (stepG T FG s).1.Holds e₁ ∧ (stepG T FG s).2.Holds st₁ e₁ := by
  have hF₁ := hT.step hF hst hbv
  have hG₁ := gstep_holds hF hG hV hst hbv hadv
  refine ⟨setIv_foldl_holds _ hF₁ fun v i hm => ?_, hG₁⟩
  unfold gnew at hm
  split at hm
  · rename_i a b x a' b' hrel hsub
    split at hm
    · rename_i heq
      cases hia : FG.1.opIv (.var a) with
      | none => simp [hia] at hm
      | some ia =>
        simp only [hia, Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hlu : (gstep FG.1 FG.2 s).iv.lookup v = some ⟨0, ia.hi⟩ := by
          simp [gstep, gnew, hrel, hsub, heq, hia]
        exact hG₁.2.1 v ⟨0, ia.hi⟩ hlu
    · simp at hm
  · simp at hm

private theorem stepG_call {T : Transfer} {I : ExecutionEnv} (hT : T.IntSound I)
    {c : H.Ctx} {e e₁ : HEnv} {st st₁ : H.State} {FG : RangeH.Facts × GFacts} {s : HStmt}
    {g : String} {as : List Operand} {vals : List H.Val}
    (hF : FG.1.Holds e) (hG : FG.2.Holds st e) (hV : EnvValid st.blocks.size e)
    (hsi : s.inst = .base (.call g as)) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hadv : st.Ext st₁) :
    (stepG T FG s).1.Holds e₁ ∧ (stepG T FG s).2.Holds st₁ e₁ := by
  have hgn : gnew FG.1 FG.2 s = [] := by
    simp [gnew, subOf_call hsi]
  refine ⟨by simp only [stepG, hgn, List.foldl_nil]; exact hT.call hF hsi hbv,
    gstep_call hG hV hsi hbv hadv⟩

private theorem hintOkG_entry_nil {T : Transfer} {f : HFunc} {R RW : Hint}
    (he : T.entry f = []) (hok : hintOkG T f R RW = true) {b : Nat} {blk : HBlock}
    (hb : f.blocks.head? = some blk) (hid : blk.id = b) : R.get b = [] := by
  have hmem : blk ∈ f.blocks := List.mem_of_head? hb
  have hall := List.all_eq_true.mp hok blk hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  have himp : Facts.impliesIv (T.entry f) ((Steps.NatMap.ofList R).find? blk.id |>.getD []) = true :=
    hall.1.1.resolve_left (by simp [hb])
  rw [he] at himp
  have hget : ((Steps.NatMap.ofList R).find? blk.id).getD [] = R.get b := by
    rw [Steps.NatMap.find?_ofList, hid]; rfl
  rw [hget] at himp
  cases hR : R.get b with
  | nil => rfl
  | cons p ps =>
    rw [hR] at himp
    have hp := List.all_eq_true.mp himp p (List.mem_cons_self ..)
    simp at hp

private theorem hintOkG_nodup {T : Transfer} {f : HFunc} {R RW : Hint}
    (hok : hintOkG T f R RW = true) {blk : HBlock} (hb : blk ∈ f.blocks) :
    (blk.phis.map (·.dst)).Nodup := by
  have hall := List.all_eq_true.mp hok blk hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall.1.2

private theorem hintOkG_pred {T : Transfer} {f : HFunc} {R RW : Hint}
    (hok : hintOkG T f R RW = true) {blk p : HBlock} (hb : blk ∈ f.blocks)
    (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    Facts.impliesIv (enterFacts (edgeFacts (exitFactsG T f R RW p) p.term blk.id) blk p.id) (R.get blk.id) = true := by
  have hall := List.all_eq_true.mp hok blk hb
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  have hpm : p ∈ ((predMap f).find? blk.id).getD [] := by
    rw [predMap_find]; exact hp
  have h1 := hall.2 p hpm
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at h1
  have h2 := h1.resolve_left (by intro hn; simp [hn] at hr)
  rw [Steps.NatMap.find?_ofList] at h2
  exact h2

def RBlkTG (T : Transfer) (f : HFunc) (R RW : Hint) (env : HEnv) (prev : Option Nat) (b : Nat) : Prop :=
  (prev = none → R.get b = []) ∧
    ∀ p pb, prev = some p → f.block? p = some pb → (edgeFacts (exitFactsG T f R RW pb) pb.term b).Holds env

private theorem holds_enterG {T : Transfer} {f : HFunc} {R RW : Hint}
    (hok : hintOkG T f R RW = true) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (hR : RBlkTG T f R RW env prev b)
    (he : H.enter structs env prev blk = some env₁) : (factsTakeT T R blk 0).Holds env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTakeT T R blk 0 = ⟨R.get b, []⟩ := by simp [factsTakeT, hid]
  rw [h0]
  cases prev with
  | none =>
    have h : R.get b = [] := hR.1 rfl
    refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
    simp [h] at hl
  | some p =>
    obtain ⟨hpr, hedge, -⟩ := hi.2.2
    obtain ⟨pb, hpb, hsucc⟩ := edge_skel.mp hedge
    have hblm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hpm : pb ∈ f.blocks := List.mem_of_find?_eq_some hpb
    have hpid : pb.id = p := by simpa using List.find?_some hpb
    have hpreds : pb ∈ predsOf f blk.id := by
      simp only [predsOf, List.mem_filter, hid]
      exact ⟨hpm, by simpa using hsucc⟩
    have hG := hR.2 p pb rfl hpb
    have hEF := enterFacts_holds hG (hintOkG_nodup hok hblm) he
    have himp := hintOkG_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.holds_mono hEF himp

def ClaimsAtG (T : Transfer) (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (e : HEnv) (st : H.State) : Prop :=
  ClaimsAt T f R RW blk k e st ∧
    (takeG T f R RW blk k).1.Holds e ∧ (takeG T f R RW blk k).2.Holds st e

def bodyClientG (hP : hPre f = true) (hW : WfW T f R RW L) (hcf : CalldataFits I) (hT : T.IntSound I) :
    AliasGen.BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAtG T f R RW blk k e st) ∧ BoundFit e
  stepOk hb _ hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨⟨hFi, hFw, hFg, hFk⟩, hFG1, hFG2⟩ := hF.1 _ hb
    refine ⟨?_, ?_⟩
    · rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
      exact ⟨hT.step hFi hst hbv, wstep_wholds hcf hV.1 hFw hst hbv, gstep_holds hFi hFg hV.1 hst hbv hadv,
        KbBits.kstep_holds hFk hst hbv⟩
    · rw [takeG_succ hs]
      exact stepG_holds hT hFG1 hFG2 hV.1 hst hbv hadv),
    hF.2.bindVals hbv⟩
  stepCall hb _ hs _ hV hF hsi hbv _ hadv _ := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨⟨hFi, hFw, hFg, hFk⟩, hFG1, hFG2⟩ := hF.1 _ hb
    refine ⟨?_, ?_⟩
    · rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
      exact ⟨hT.call hFi hsi hbv, wstep_wholds_call hV.1 hadv hFw hsi hbv, gstep_call hFg hV.1 hsi hbv hadv,
        KbBits.kstep_call hFk hsi hbv⟩
    · rw [takeG_succ hs]
      exact stepG_call hT hFG1 hFG2 hV.1 hsi hbv hadv),
    hF.2.bindVals hbv⟩
  hidStep hb hr hs hα _ hF hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
      (hid_alias hP hW hb hr hs hα hcf (hF.1 _ hb).1.1 (hF.1 _ hb).1.2.2.1.2 (hF.1 _ hb).1.2.2.2 hF.2 hst hbv)
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim

def clientG (hP : hPre f = true) (hW : WfW T f R RW L) (hokG : hintOkG T f R RW = true)
    (hokW : hintOkW f RW = true) (hcf : CalldataFits I) (hT : T.IntSound I) :
    AliasGen.ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClientG hP hW hcf hT
  Pb env st prev b := RBlkTG T f R RW env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    have h0 := holds_enterG hokG hb hi hR.1 he
    have hg0 := guard_enter (hR.2.2.1 _ hb) he
    refine ⟨⟨h0, holds_enter_w hokW hb hi hR.2.1 he, by rw [gTake_zero]; exact hg0,
      by rw [KbBits.kTake_zero]; exact KbBits.holds_nil _⟩, ?_, ?_⟩
    · rw [takeG_zero]; simpa [factsTakeT] using h0
    · rw [takeG_zero]; exact hg0, hR.2.2.2.enter he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_holds (hF.1 _ hb).2.1 ht⟩,
    ⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_wholds (hF.1 _ hb).1.2.1 ht⟩,
    fun _ hd => guard_edge hb (hF.1 _ hb).1.2.1 ht hd, hF.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOkG_entry_nil (hT.entry f) hokG hb rfl, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp⟩

theorem aliasSimG (hP : hPre f = true) (hW : WfW T f R RW L) (hokG : hintOkG T f R RW = true)
    (hokW : hintOkW f RW = true) (c : H.Ctx) (I : ExecutionEnv)
    (hcf : CalldataFits I) (hT : T.IntSound I) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP)
    (clientG hP hW hokG hokW hcf hT)

end sim

/-! ## The check -/

/-- Map-backed `checkFuncT` using `deriveHintTM`, `hintOkWithM`, `aliasesM`, and `aliasWfFast` (`checkFuncTM_sound`). -/
def checkFuncTM (sm : StepM) (T : Transfer) (structs : List (String × List Ty)) (globals : List HGlobal)
    (record : Hint) (f₁ f₂ : HFunc) : Bool :=
  let S := DomScope.of f₁
  if !hPreWith S.skel S.dom then false
  else
    let okNil := f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
    if !okNil then false
    else
      let bm := f₁.blockMap
      let dm := f₁.defMap
      let L0 := aliasesM sm f₁ [] f₂
      if aliasWfFast sm T f₁ bm S.defs S.dom dm [] [] L0 && AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L0 f₁) f₂ then true
      else
        let pre := hintPreWith f₁ bm S.dom.reach
        let R := deriveHintTM sm T f₁ pre record
        if !hintOkWithM sm T f₁ S.dom.reach pre.preds R then false
        else
          let L := aliasesM sm f₁ R f₂
          if aliasWfFast sm T f₁ bm S.defs S.dom dm R [] L then
            AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂
          else
            let RW := wordHintWith f₁ pre record
            if aliasWfFast sm T f₁ bm S.defs S.dom dm R RW L &&
                AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂ then true
            else
              let RG := deriveHintG T f₁ pre R RW
              let LG := aliasesM sm f₁ RG f₂
              hintOkG T f₁ RG RW && aliasWfFast sm T f₁ bm S.defs S.dom dm RG RW LG &&
                AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM LG f₁) f₂

theorem checkFuncTM_sound {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f₁ f₂ : HFunc}
    (h : checkFuncTM sm T structs globals record f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) (hT : T.IntSound I) : FuncSimV c I f₂ f₁ := by
  unfold checkFuncTM at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hP
  have hP' : hPre f₁ = true := by
    have hp : hPreWith f₁.skel (Steps.domTree f₁.skel) = true := by simpa using hP
    exact hp
  split at h; · cases h
  rename_i hnil
  have hokNil : (f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  split at h
  · rename_i h0
    simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h0
    have h0a := h0.2
    rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at h0a
    have hok0 : hintOkT T f₁ [] = true := hintOkT_of_phis_nodup hokNil
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound h0a c I hc hg))
      (aliasSim hP' ⟨[], hintOkT_of_phis_nodup hokNil, wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFast hsm hP' h0.1))⟩ hok0 c I hcf hT)
  split at h; · cases h
  rename_i hokR
  have hokR' : hintOkT T f₁ (deriveHintTM sm T f₁ (hintPreWith f₁ f₁.blockMap f₁.dom.reach) record) = true :=
    hintOkT_of_hintOkWithM_hPre hsm hP' (by simpa [hintPreWith, HFunc.dom] using hokR)
  split at h
  · rename_i hW1
    simp only [ImmFold.mapFuncM_eq] at h
    rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at h
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound h c I hc hg))
      (aliasSim hP' ⟨[], hintOkT_of_phis_nodup hokNil, wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFast hsm hP' hW1))⟩ hokR' c I hcf hT)
  · split at h
    · rename_i h3
      simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h3
      have ha := h3.2
      rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at ha
      exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound ha c I hc hg))
        (aliasSim hP' ⟨_, wordHintWith_ok hP' rfl rfl hokR', wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFast hsm hP' h3.1))⟩ hokR' c I hcf hT)
    · simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
      obtain ⟨⟨hokG, hW4⟩, ha⟩ := h
      rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at ha
      exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound ha c I hc hg))
        (aliasSimG hP' (wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFast hsm hP' hW4)))
          hokG (wordHintWith_ok hP' rfl rfl hokR') c I hcf hT)

/-- `f₂` is `f₁` with the identities, fit identities, redundant masks, folds and decided comparisons it lost substituted by their
    aliases (hop A) and the dead statements removed (hop B), by the integer claims of the transfer `T`.
    `record` is the compiler's claims for `f₁`, which the check does not trust. -/
def checkFuncT (T : Transfer) (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) :
    Bool :=
  let S := DomScope.of f₁
  if !hPreWith S.skel S.dom then false
  else
    let okNil := f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
    if !okNil then false
    else
      let bm := f₁.blockMap
      let dm := f₁.defMap
      let L0 := aliases T f₁ [] f₂
      if aliasWfM T f₁ bm S.defs S.dom dm [] [] L0 && AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L0 f₁) f₂ then true
      else
        let pre := hintPreWith f₁ bm S.dom.reach
        let R := deriveHintT T f₁ pre record
        if !hintOkWith T f₁ S.dom.reach pre.preds R then false
        else
          let L := aliases T f₁ R f₂
          if aliasWfM T f₁ bm S.defs S.dom dm R [] L then
            AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂
          else
            let RW := wordHintWith f₁ pre record
            if aliasWfM T f₁ bm S.defs S.dom dm R RW L &&
                AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM L f₁) f₂ then true
            else
              let RG := deriveHintG T f₁ pre R RW
              let LG := aliases T f₁ RG f₂
              hintOkG T f₁ RG RW && aliasWfM T f₁ bm S.defs S.dom dm RG RW LG &&
                AdceH.checkFuncWithDom structs globals S.dom (ImmFold.mapFuncM LG f₁) f₂

/-- An accepted pair is a refinement at `Rel.eqSubV`, where the calldata fits and the transfer keeps its claims. -/
theorem checkFuncT_sound {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f₁ f₂ : HFunc}
    (h : checkFuncT T structs globals record f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) (hT : T.IntSound I) : FuncSimV c I f₂ f₁ := by
  unfold checkFuncT at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hP
  have hP' : hPre f₁ = true := by
    have hp : hPreWith f₁.skel (Steps.domTree f₁.skel) = true := by simpa using hP
    exact hp
  split at h; · cases h
  rename_i hnil
  have hokNil : (f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  split at h
  · rename_i h0
    simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h0
    have h0a := h0.2
    rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at h0a
    have hok0 : hintOkT T f₁ [] = true := hintOkT_of_phis_nodup hokNil
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound h0a c I hc hg))
      (aliasSim hP' ⟨[], hintOkT_of_phis_nodup hokNil, wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' h0.1)⟩ hok0 c I hcf hT)
  split at h; · cases h
  rename_i hokR
  have hokR' : hintOkT T f₁ (deriveHintT T f₁ (hintPreWith f₁ f₁.blockMap f₁.dom.reach) record) = true :=
    hintOkT_of_hintOkWith_hPre hP' (by simpa [hintPreWith, HFunc.dom] using hokR)
  split at h
  · rename_i hW1
    simp only [ImmFold.mapFuncM_eq] at h
    rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at h
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound h c I hc hg))
      (aliasSim hP' ⟨[], hintOkT_of_phis_nodup hokNil, wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' hW1)⟩ hokR' c I hcf hT)
  · split at h
    · rename_i h3
      simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h3
      have ha := h3.2
      rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at ha
      exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound ha c I hc hg))
        (aliasSim hP' ⟨_, wordHintWith_ok hP' rfl rfl hokR', wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' h3.1)⟩ hokR' c I hcf hT)
    · simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
      obtain ⟨⟨hokG, hW4⟩, ha⟩ := h
      rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at ha
      exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound ha c I hc hg))
        (aliasSimG hP' (wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' hW4))
          hokG (wordHintWith_ok hP' rfl rfl hokR') c I hcf hT)

/-- The check by the integer claims, or else, in a constructor (`codeFits`), the check by the integer claims with the size of the
    code below `2 ^ 64` (`Transfer.code`), or else the check of a demand round (`KbDemand.checkFunc`). -/
def checkFunc (codeFits : Bool) (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) :
    Bool :=
  checkFuncTM stepFactsM .int structs globals record f₁ f₂ ||
    codeFits && checkFuncTM codeStepM .code structs globals record f₁ f₂ ||
    KbDemand.checkFunc structs globals f₁ f₂

/-- An accepted pair is a refinement at `Rel.eqSubV`, where the calldata fits, and the code fits if `codeFits`. -/
theorem checkFunc_sound {codeFits : Bool} {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint}
    {f₁ f₂ : HFunc} (h : checkFunc codeFits structs globals record f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) (hcs : codeFits = true → CodeFits I) :
    FuncSimV c I f₂ f₁ := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact checkFuncTM_sound stepFactsM_sound h c I hc hg hcf (Transfer.int_sound hcf)
    · simp only [Bool.and_eq_true] at h
      exact checkFuncTM_sound codeStepM_sound h.2 c I hc hg hcf (Transfer.code_sound hcf (hcs h.1))
  · exact KbDemand.checkFunc_sound h c I hc hg

theorem entryOkAtPure_imp_entryOkAt {T : Transfer} {f : HFunc} {D : Steps.NatMap Steps.Def} {dom : Steps.DomTree}
    {R RW : Hint} {LM : Steps.NatMap Operand} {b : HBlock} {k : Nat} {s : HStmt} {v : Nat} {t : Operand}
    (h : entryOkAtPure T f D dom R RW LM b k s v t = true) :
    entryOkAt T f D dom R RW LM b k s v t = true := by
  unfold entryOkAtPure at h
  unfold entryOkAt
  cases hid : identityOf s <;> simp only [hid] at h ⊢
  · cases hfi : fitIdOf s <;> simp only [hfi] at h ⊢
    · cases hmk : maskOf s <;> simp only [hmk] at h ⊢
      · cases hsx : sextOf s <;> simp only [hsx] at h ⊢
        · cases hfp : BranchPrune.foldOfPure s with
          | some r =>
            rw [hfp] at h
            rw [BranchPrune.foldOfPure_sound hfp]
            exact h
          | none =>
            rw [hfp] at h
            cases hf : foldOf s with
            | some r =>
              exfalso
              simp only [Bool.and_eq_true] at h
              have hcmp : (∃ op a b, s.inst = .base (.cmp op a b)) ∨ ∃ a, s.inst = .base (.isZero a) := by
                cases hd : decidedBy (factsTakeT T R b k) s v with
                | some bb =>
                  rcases s with ⟨ds, i⟩
                  unfold decidedBy at hd
                  cases ds with
                  | nil => simp at hd
                  | cons d ds' =>
                    cases ds' with
                    | cons _ _ => simp at hd
                    | nil =>
                      cases i with
                      | base bi =>
                        cases bi with
                        | cmp op a b => exact .inl ⟨op, a, b, rfl⟩
                        | isZero a => exact .inr ⟨a, rfl⟩
                        | _ => simp [resultCond] at hd
                      | _ => simp [resultCond] at hd
                | none =>
                  rw [hd] at h
                  cases hc : cmpConst (kTake b k) s with
                  | none => rw [hc] at h; cases h.2
                  | some q =>
                    obtain ⟨-, op, a, b, hsi, -⟩ := cmpConst_shape hc
                    exact .inl ⟨op, a, b, hsi⟩
              rcases s with ⟨ds, i⟩
              rcases hcmp with ⟨op, a, b, hsi⟩ | ⟨a, hsi⟩
              · subst hsi
                cases ds with
                | nil => simp [foldOf] at hf
                | cons d ds' =>
                  cases ds' with
                  | cons _ _ => simp [foldOf] at hf
                  | nil =>
                    cases a <;> cases b <;> simp [foldOf, BranchPrune.foldOfPure] at hf hfp
                    rename_i w1 a1 w2 a2
                    by_cases hw : w1 = w2
                    · subst hw; simp at hfp
                    · simp [hw] at hf
              · subst hsi
                cases ds with
                | nil => simp [foldOf] at hf
                | cons d ds' =>
                  cases ds' with
                  | cons _ _ => simp [foldOf] at hf
                  | nil =>
                    cases a <;> simp [foldOf, BranchPrune.foldOfPure] at hf hfp
            | none => exact h
        · exact h
      · exact h
    · exact h
  · exact h

theorem entryOkAtSteppedPure_eq {T : Transfer} {f : HFunc} {D : Steps.NatMap Steps.Def} {dom : Steps.DomTree}
    {R RW : Hint} {LM : Steps.NatMap Operand} {FM : RangeH.FactsM} {KM : KbBits.KMap} {b : HBlock} {k : Nat}
    {s : HStmt} {v : Nat} {t : Operand}
    (hF : FM.Equiv none (factsTakeT T R b k)) (hK : ∀ u, KbBits.kmapGet KM u = (kTake b k).lookup u) :
    entryOkAtSteppedPure T f D dom R RW LM FM KM b k s v t = entryOkAtPure T f D dom R RW LM b k s v t := by
  have hmr : ∀ xd m, (FM.getIv xd).any (·.hi ≤ m) = maskRedundant (factsTakeT T R b k) xd m := fun xd m => by
    simp only [maskRedundant, Facts.opIv, hF.1 xd]
  simp only [entryOkAtSteppedPure, entryOkAtPure, maskOk, hmr, decidedByM_eq hF, KbBits.sextOkM_eq hK, cmpConstM_eq hK]

private theorem bodyWalkEntriesPure_sound {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree)
    (R RW : Hint) (LM : Steps.NatMap Operand) (b : HBlock) (kMap : Steps.NatMap (List (Nat × Operand))) :
    ∀ (pre post : List HStmt) (FM : RangeH.FactsM) (KM : KbBits.KMap),
      b.body = pre ++ post →
      FM.Equiv none (factsTakeT T R b pre.length) →
      (∀ u, KbBits.kmapGet KM u = (kTake b pre.length).lookup u) →
      bodyWalkEntriesPure sm T f D dom R RW LM b kMap pre.length FM KM post = true →
      ∀ (j : Nat) (s : HStmt), post[j]? = some s →
        ∀ (v : Nat) (t : Operand), (v, t) ∈ (kMap.find? (pre.length + j)).getD [] →
          entryOkAt T f D dom R RW LM b (pre.length + j) s v t = true
  | _, [], _, _, _, _, _, _, j, _, hs, _, _, _ => by simp at hs
  | pre, s :: rest, FM, KM, hbody, hF, hK, hwalk, j, s', hs', v, t, hmem => by
    simp only [bodyWalkEntriesPure, Bool.and_eq_true] at hwalk
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hs' hmem ⊢
      subst hs'
      cases hf : kMap.find? pre.length with
      | none => rw [hf] at hmem; simp at hmem
      | some es =>
        rw [hf] at hmem hwalk
        have he := List.all_eq_true.mp hwalk.1 (v, t) hmem
        rw [entryOkAtSteppedPure_eq hF hK] at he
        exact entryOkAtPure_imp_entryOkAt he
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hs'
      have hbody' : b.body = (pre ++ [s]) ++ rest := by simpa [List.append_assoc] using hbody
      have hsAt : b.body[pre.length]? = some s := by rw [hbody, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hlen : (pre ++ [s]).length = pre.length + 1 := by simp
      have hF' : (sm none FM s).Equiv none (factsTakeT T R b (pre ++ [s]).length) := by
        rw [hlen, factsTakeT_succ hsAt]
        exact hsm none FM _ s hF
      have hK' : ∀ u, KbBits.kmapGet (KbBits.kstepM KM s) u = (kTake b (pre ++ [s]).length).lookup u := by
        intro u
        rw [hlen, KbBits.kTake_succ hsAt]
        exact KbBits.kstepM_get hK s u
      have hwalk' : bodyWalkEntriesPure sm T f D dom R RW LM b kMap (pre ++ [s]).length (sm none FM s) (KbBits.kstepM KM s) rest = true := by
        simpa [hlen] using hwalk.2
      have hrec := bodyWalkEntriesPure_sound hsm f D dom R RW LM b kMap (pre ++ [s]) rest (sm none FM s) (KbBits.kstepM KM s)
        hbody' hF' hK' hwalk' j' s' hs' v t
      have hidx : pre.length + (j' + 1) = (pre ++ [s]).length + j' := by omega
      rw [hidx] at hmem ⊢
      exact hrec hmem

theorem aliasWfM_of_aliasWfFastPure {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}
    (hP : hPre f = true) (h : aliasWfFastPure sm T f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap R RW L = true) :
    aliasWfM T f f.blockMap (Steps.defsOf f.skel) f.dom f.defMap R RW L = true := by
  unfold aliasWfFastPure at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hwalk, hall⟩ := h
  unfold aliasWfM
  refine List.all_eq_true.mpr fun ⟨v, t⟩ hp => ?_
  have he := List.all_eq_true.mp hall (v, t) hp
  dsimp only at he ⊢
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at he; cases he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    rw [hdm] at he; dsimp only at he ⊢
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at he; cases he
    | some b =>
      rw [hbm] at he; dsimp only at he ⊢
      split at he
      · exact entryOkAtPure_imp_entryOkAt he
      · cases hby : (L.foldl _ Steps.NatMap.empty).find? bId with
        | none => rw [hby] at he; cases he
        | some kMap =>
          rw [hby] at he
          have hmem : (v, t) ∈ (kMap.find? k).getD [] := by simpa using he
          obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
          have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
          have hfb : f.block? bId = some b := HFunc.blockMap_find? f bId ▸ hbm
          have hbk : blk' = b := Option.some.inj (hfb'.symm.trans hfb)
          subst hbk
          have hw := List.all_eq_true.mp hwalk blk' hbm'
          rw [hbId, hby] at hw
          dsimp only at hw
          rw [← hbId] at hw
          have hF0 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])).Equiv none
              (factsTakeT T R blk' 0) := by
            rw [Steps.NatMap.find?_ofList]
            exact RangeH.FactsM.ofList_equiv none (R.get blk'.id)
          have hres := bodyWalkEntriesPure_sound hsm f (Steps.defsOf f.skel) f.dom R RW (Steps.NatMap.ofList L) blk' kMap
            [] blk'.body (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])) .empty
            rfl hF0 (fun _ => rfl) hw k s hs' v t
          simpa using hres (by simpa using hmem)

/-- Witness-verified `KbAlias.checkWitness` is sound (`FuncSimV`). -/
theorem checkWitness_sound {code : Bool} {structs : List (String × List Ty)} {globals : List HGlobal}
    {f₁ f₂ : HFunc} {R RW : Hint} {L : List (Nat × Operand)}
    (h : checkWitness code structs globals f₁ f₂ R RW L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I)
    (hcs : code = true → CodeFits I) : FuncSimV c I f₂ f₁ := by
  unfold checkWitness at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hP
  have hP' : hPre f₁ = true := by
    have hp : hPreWith f₁.skel (Steps.domTree f₁.skel) = true := by simpa using hP
    exact hp
  split at h; · cases h
  rename_i hnil
  have hokNil : (f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hokR, hokRW⟩, hW⟩, hAdce⟩ := h
  rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at hAdce
  have hRW' : hintOkW f₁ RW = true := by
    cases RW with
    | nil => exact hintOkT_of_phis_nodup hokNil
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, and_false, ↓reduceIte] at hokRW
      exact hintOkT_of_hintOkWithM_hPre wstepM_sound hP' hokRW
  cases code with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hokR hW
    have hR' : hintOkT .int f₁ R = true := by
      cases R with
      | nil => exact hintOkT_of_phis_nodup hokNil
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, false_and, ↓reduceIte] at hokR
        exact hintOkT_of_hintOkWithM_hPre stepFactsM_sound hP' hokR
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hAdce c I hc hg))
      (aliasSim hP' ⟨RW, hRW', wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFastPure stepFactsM_sound hP' hW))⟩
        hR' c I hcf (Transfer.int_sound hcf))
  | true =>
    simp only [↓reduceIte] at hokR hW
    have hR' : hintOkT .code f₁ R = true := by
      cases R with
      | nil => exact hintOkT_of_phis_nodup hokNil
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, false_and, ↓reduceIte] at hokR
        exact hintOkT_of_hintOkWithM_hPre codeStepM_sound hP' hokR
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hAdce c I hc hg))
      (aliasSim hP' ⟨RW, hRW', wf_of_aliasWf hP' (aliasWf_of_aliasWfM hP' (aliasWfM_of_aliasWfFastPure codeStepM_sound hP' hW))⟩
        hR' c I hcf (Transfer.code_sound hcf (hcs rfl)))

/-- Witness-parameterized `WfW` at an explicit dominator tree `TD`. -/
def WfWW (T : Transfer) (f : HFunc) (TD : Steps.DomTree) (R RW : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s t₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    AliasAt T f R RW blk k s v t₀ ∧ (t₀ = t ∨ ∃ xd, t₀ = .var xd ∧ L.lookup xd = some t) ∧
    (∀ x, t = .var x → DomAt f.skel TD b k x) ∧ (∀ xd, t₀ = .var xd → DomAt f.skel TD b k xd)

private theorem wfWW_of_aliasWfM {T : Transfer} {f : HFunc} {TD : Steps.DomTree} {R RW : Hint}
    (hP : hPreWith f.skel TD = true) {L : List (Nat × Operand)}
    (h : aliasWfM T f f.blockMap (Steps.defsOf f.skel) TD f.defMap R RW L = true) :
    WfWW T f TD R RW L := by
  intro v t hl
  have hm := Steps.mem_of_lookup hl
  have he := List.all_eq_true.mp h (v, t) hm
  dsimp only at he
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at he; cases he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    rw [hdm] at he; dsimp only at he
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at he; cases he
    | some b =>
      rw [hbm] at he; dsimp only at he
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some b := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = b := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs' hbId
      have hbid : b.id = bId := hbId
      have hvar : ∀ xd, ((t == .var xd || (Steps.NatMap.ofList L).find? xd == some t) &&
          useOk (Steps.defsOf f.skel) TD b.id k t && useOk (Steps.defsOf f.skel) TD b.id k (.var xd)) = true →
          ((Operand.var xd = t ∨ ∃ xd', Operand.var xd = .var xd' ∧ L.lookup xd' = some t) ∧
            (∀ x, t = .var x → DomAt f.skel TD b.id k x) ∧
            (∀ xd', Operand.var xd = .var xd' → DomAt f.skel TD b.id k xd')) := by
        intro xd hok
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Steps.NatMap.find?_ofList] at hok
        obtain ⟨⟨hxd, hu⟩, hu'⟩ := hok
        refine ⟨?_, fun x hx => ?_, fun xd' hx => ?_⟩
        · rcases hxd with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr ⟨xd, rfl, h1⟩
        · subst hx
          exact Steps.useOk_sound (hPreWith_ids hP) hu
        · cases hx
          exact Steps.useOk_sound (hPreWith_ids hP) hu'
      unfold entryOkAt at he
      cases hid : identityOf s with
      | none =>
        cases hfm : fitIdOf s with
        | none =>
          cases hmk : maskOf s with
          | none =>
            cases hsx : sextOf s with
            | none =>
              cases hfo : foldOf s with
              | none =>
                cases hdc : decidedBy (factsTakeT T R b k) s v with
                | none =>
                  cases hcc : cmpConst (kTake b k) s with
                  | none => simp [hid, hfm, hmk, hsx, hfo, hdc, hcc] at he
                  | some p =>
                    obtain ⟨v', bb⟩ := p
                    simp only [hid, hfm, hmk, hsx, hfo, hdc, hcc, Bool.and_eq_true, beq_iff_eq] at he
                    obtain ⟨-, rfl, rfl⟩ := he
                    exact ⟨b.id, k, b, s, .imm 1 (if bb then 1 else 0), hbid ▸ hfb, hs',
                      Or.inr (Or.inr (Or.inr ⟨bb, hcc, rfl⟩)), Or.inl rfl,
                      (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
                | some bb =>
                  simp only [hid, hfm, hmk, hsx, hfo, hdc, Bool.and_eq_true, beq_iff_eq] at he
                  obtain ⟨-, rfl⟩ := he
                  exact ⟨b.id, k, b, s, .imm 1 (if bb then 1 else 0), hbid ▸ hfb, hs',
                    Or.inr (Or.inr (Or.inl ⟨bb, hdc, rfl⟩)), Or.inl rfl,
                    (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
              | some p =>
                obtain ⟨v', w, n⟩ := p
                simp only [hid, hfm, hmk, hsx, hfo, Bool.and_eq_true, beq_iff_eq] at he
                obtain ⟨rfl, rfl⟩ := he
                exact ⟨b.id, k, b, s, .imm w n, hbid ▸ hfb, hs', Or.inr (Or.inl ⟨w, n, rfl, hfo⟩),
                  Or.inl rfl, (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
            | some p =>
              obtain ⟨v', bi, xd⟩ := p
              simp only [hid, hfm, hmk, hsx, Bool.and_eq_true, beq_iff_eq] at he
              obtain ⟨⟨rfl, hsk⟩, hok⟩ := he
              exact ⟨b.id, k, b, s, .var xd, hbid ▸ hfb, hs',
                Or.inl ⟨xd, rfl, Or.inr (Or.inr (Or.inr ⟨bi, hsx, hsk⟩))⟩, hvar xd (by simpa using hok)⟩
          | some p =>
            obtain ⟨v', xd, m⟩ := p
            simp only [hid, hfm, hmk, Bool.and_eq_true, beq_iff_eq] at he
            obtain ⟨⟨rfl, hr⟩, hok⟩ := he
            exact ⟨b.id, k, b, s, .var xd, hbid ▸ hfb, hs',
              Or.inl ⟨xd, rfl, Or.inr (Or.inr (Or.inl ⟨m, hmk, hr⟩))⟩, hvar xd (by simpa using hok)⟩
        | some p =>
          obtain ⟨v', xd⟩ := p
          simp only [hid, hfm, Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, hok⟩ := he
          exact ⟨b.id, k, b, s, .var xd, hbid ▸ hfb, hs',
            Or.inl ⟨xd, rfl, Or.inr (Or.inl hfm)⟩, hvar xd (by simpa using hok)⟩
      | some p =>
        obtain ⟨v', xd⟩ := p
        simp only [hid, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨rfl, hok⟩ := he
        exact ⟨b.id, k, b, s, .var xd, hbid ▸ hfb, hs',
          Or.inl ⟨xd, rfl, Or.inl hid⟩, hvar xd (by simpa using hok)⟩

private theorem aliasWfM_of_aliasWfFastPureW {sm : StepM} {T : Transfer} (hsm : StepM.Sound sm T)
    {f : HFunc} {TD : Steps.DomTree} {R RW : Hint} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true)
    (h : aliasWfFastPure sm T f f.blockMap (Steps.defsOf f.skel) TD f.defMap R RW L = true) :
    aliasWfM T f f.blockMap (Steps.defsOf f.skel) TD f.defMap R RW L = true := by
  unfold aliasWfFastPure at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hwalk, hall⟩ := h
  unfold aliasWfM
  refine List.all_eq_true.mpr fun ⟨v, t⟩ hp => ?_
  have he := List.all_eq_true.mp hall (v, t) hp
  dsimp only at he ⊢
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at he; cases he
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    rw [hdm] at he; dsimp only at he ⊢
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at he; cases he
    | some b =>
      rw [hbm] at he; dsimp only at he ⊢
      split at he
      · exact entryOkAtPure_imp_entryOkAt he
      · cases hby : (L.foldl _ Steps.NatMap.empty).find? bId with
        | none => rw [hby] at he; cases he
        | some kMap =>
          rw [hby] at he
          have hmem : (v, t) ∈ (kMap.find? k).getD [] := by simpa using he
          obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
          have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
          have hfb : f.block? bId = some b := HFunc.blockMap_find? f bId ▸ hbm
          have hbk : blk' = b := Option.some.inj (hfb'.symm.trans hfb)
          subst hbk
          have hw := List.all_eq_true.mp hwalk blk' hbm'
          rw [hbId, hby] at hw
          dsimp only at hw
          rw [← hbId] at hw
          have hF0 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])).Equiv none
              (factsTakeT T R blk' 0) := by
            rw [Steps.NatMap.find?_ofList]
            exact RangeH.FactsM.ofList_equiv none (R.get blk'.id)
          have hres := bodyWalkEntriesPure_sound hsm f (Steps.defsOf f.skel) TD R RW (Steps.NatMap.ofList L) blk' kMap
            [] blk'.body (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? blk'.id).getD [])) .empty
            rfl hF0 (fun _ => rfl) hw k s hs' v t
          simpa using hres (by simpa using hmem)

private theorem WfWW.locatedDefW {T : Transfer} {f : HFunc} {TD : Steps.DomTree} {R RW : Hint}
    {L : List (Nat × Operand)} (hW : WfWW T f TD R RW L) : AliasGen.LocatedDefW f TD L := fun v t hl => by
  obtain ⟨b, k, blk, s, t₀, hb, hs, hid, -, hdx, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun _ => hdx⟩

private theorem hid_aliasW {c : H.Ctx} {I : ExecutionEnv} {T : Transfer} {f : HFunc} {TD : Steps.DomTree}
    {R RW : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true) (hW : WfWW T f TD R RW L)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasGen.AliasPointW f TD L b k e)
    (hcf : CalldataFits I) (hF : (factsTakeT T R blk k).Holds e)
    (hG : Facts.Holds e ⟨(gTake T f R RW blk k).iv, []⟩) (hK : (kTake blk k).Holds e)
    (hE : BoundFit e) (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∀ v t, L.lookup v = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro v t hl j hj
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hidv, ht₀, -, hdxd⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hidv.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
  obtain ⟨tv, htv, rfl⟩ := hstep_alias hcf hF hG hK hE h hbv hidv
  obtain rfl : j = 0 := by
    rw [hty] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  refine ⟨tv, by simp, ?_⟩
  rcases ht₀ with rfl | ⟨xd, rfl, hxl⟩
  · exact htv
  · obtain ⟨val, h1, h2⟩ := hα xd t hxl (hdxd xd rfl) (hW.locatedDefW.target hP hxl hb hr (hdxd xd rfl))
    have h3 : e[xd]? = some tv := htv
    rw [h3] at h1
    cases h1
    exact h2

private theorem hid_callW {T : Transfer} {f : HFunc} {TD : Steps.DomTree} {R RW : Hint}
    {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true) (hW : WfWW T f TD R RW L)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand}
    (hl : L.lookup v = some t) (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hid, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs hvm
  rcases hid with ⟨xd, -, hid | hfm | ⟨m, hm, -⟩ | ⟨bi, hsx, -⟩⟩ | ⟨w, n, -, hf⟩ | ⟨bb, hd, -⟩ | ⟨bb, hc, -⟩
  · rcases s with ⟨ds, i⟩; simp only at hsi; subst hsi; simp [identityOf] at hid
  · rw [fitIdOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hfm; cases hfm
  · rw [maskOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hm; cases hm
  · rw [KbBits.sextOf_inst hsx] at hsi; cases hsi
  · rw [foldOf_eq_none (fun op a b h => by rw [hsi] at h; cases h)
      (fun op a b h => by rw [hsi] at h; cases h) (fun a h => by rw [hsi] at h; cases h)
      (fun op a ty h => by rw [hsi] at h; cases h) (fun ws h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · exact decidedBy_ne_call hd hsi
  · obtain ⟨-, op, a, b, hsi', -⟩ := cmpConst_shape hc
    rw [hsi] at hsi'; cases hsi'

private def clientW {c : H.Ctx} {I : ExecutionEnv} {T : Transfer} {f : HFunc} {TD : Steps.DomTree}
    {R RW : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true)
    (hW : WfWW T f TD R RW L) (hok : hintOkTW T f TD.reach R = true) (hokW : hintOkTW .word f TD.reach RW = true)
    (hcf : CalldataFits I) (hT : T.IntSound I) :
    AliasGen.ClientVW f TD L c I (SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAt T f R RW blk k e st) ∧ BoundFit e
  stepOk hb _ hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg, hFk⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
    exact ⟨hT.step hFi hst hbv, wstep_wholds hcf hV.1 hFw hst hbv, gstep_holds hFi hFg hV.1 hst hbv hadv,
      KbBits.kstep_holds hFk hst hbv⟩),
    hF.2.bindVals hbv⟩
  stepCall hb _ hs _ hV hF hsi hbv _ hadv _ := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg, hFk⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, gTake_succ hs, KbBits.kTake_succ hs]
    exact ⟨hT.call hFi hsi hbv, wstep_wholds_call hV.1 hadv hFw hsi hbv, gstep_call hFg hV.1 hsi hbv hadv,
      KbBits.kstep_call hFk hsi hbv⟩),
    hF.2.bindVals hbv⟩
  hidStep hb hr hs hα _ hF hst hbv :=
    AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv
      (hid_aliasW hP hW hb hr hs hα hcf (hF.1 _ hb).1 (hF.1 _ hb).2.2.1.2 (hF.1 _ hb).2.2.2 hF.2 hst hbv)
  hidCall hb hr hs _ _ _ hsi hbv := AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_callW hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb env st prev b := RBlkT T f R env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    refine ⟨holds_enterTW hok hb hi hR.1 he, RangeClientV.holds_enter_wW hokW hb hi hR.2.1 he, ?_,
      by rw [KbBits.kTake_zero]; exact KbBits.holds_nil _⟩
    rw [gTake_zero]
    exact guard_enter (hR.2.2.1 _ hb) he, hR.2.2.2.enter he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_wholds (hF.1 _ hb).2.1 ht⟩, fun _ hd => guard_edge hb (hF.1 _ hb).2.1 ht hd, hF.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOkTW_entry_nil (hT.entry f) hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkTW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp⟩

private theorem hintOkTW_nil_of_phis_nodup {T : Transfer} {f : HFunc} {reach : Steps.NatMap Unit}
    (h : (f.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true) :
    hintOkTW T f reach [] = true := by
  unfold hintOkTW
  refine List.all_eq_true.mpr fun blk hbm => ?_
  have hnd := List.all_eq_true.mp h blk hbm
  simp [Steps.NatMap.find?_ofList, Facts.impliesIv, hnd]

/-- Soundness of `KbAlias.checkWitnessWithDom` (`FuncSimV`). -/
theorem checkWitnessWithDom_sound {code : Bool} {structs : List (String × List Ty)} {globals : List HGlobal}
    {TD : Steps.DomTree} {f₁ f₂ : HFunc} {R RW : Hint} {L : List (Nat × Operand)}
    (h : checkWitnessWithDom code structs globals TD f₁ f₂ R RW L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I)
    (hcs : code = true → CodeFits I) : FuncSimV c I f₂ f₁ := by
  unfold checkWitnessWithDom at h
  dsimp only [DomScope.ofWithDom] at h
  split at h; · cases h
  rename_i hP
  have hP' : hPreWith f₁.skel TD = true := by simpa using hP
  split at h; · cases h
  rename_i hnil
  have hokNil : (f₁.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hokR, hokRW⟩, hW⟩, hAdce⟩ := h
  have hRW' : hintOkTW .word f₁ TD.reach RW = true := by
    cases RW with
    | nil => exact hintOkTW_nil_of_phis_nodup hokNil
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, and_false, ↓reduceIte] at hokRW
      exact hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP' hokRW
  cases code with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hokR hW
    have hR' : hintOkTW .int f₁ TD.reach R = true := by
      cases R with
      | nil => exact hintOkTW_nil_of_phis_nodup hokNil
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, false_and, ↓reduceIte] at hokR
        exact hintOkTW_of_hintOkWithM_hPreWith stepFactsM_sound hP' hokR
    have hwf := wfWW_of_aliasWfM hP' (aliasWfM_of_aliasWfFastPureW stepFactsM_sound hP' hW)
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncWithDom_sound hAdce c I hc hg))
      (AliasGen.aliasSimV_genW hP' hwf.locatedDefW.located (hwf.locatedDefW.covered hP')
        (clientW hP' hwf hR' hRW' hcf (Transfer.int_sound hcf)))
  | true =>
    simp only [↓reduceIte] at hokR hW
    have hR' : hintOkTW .code f₁ TD.reach R = true := by
      cases R with
      | nil => exact hintOkTW_nil_of_phis_nodup hokNil
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, false_and, ↓reduceIte] at hokR
        exact hintOkTW_of_hintOkWithM_hPreWith codeStepM_sound hP' hokR
    have hwf := wfWW_of_aliasWfM hP' (aliasWfM_of_aliasWfFastPureW codeStepM_sound hP' hW)
    exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncWithDom_sound hAdce c I hc hg))
      (AliasGen.aliasSimV_genW hP' hwf.locatedDefW.located (hwf.locatedDefW.covered hP')
        (clientW hP' hwf hR' hRW' hcf (Transfer.code_sound hcf (hcs rfl))))

/-- Why an entry of `L` is refused (a diagnostic): the statement `v = ...` that defines it, and for an alias `x` that is a value,
    what the claims say of `x` there and how `x` is defined; for an immediate, the constant. -/
def whyEntry (T : Transfer) (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Option String :=
  let D := Steps.defsOf f.skel
  let dom := f.dom
  (L.find? fun p => !entryOk T f D dom R RW L p.1 p.2).bind fun (v, t) =>
    f.blocks.findSome? fun b => b.body.zipIdx.findSome? fun (s, k) =>
      if s.dsts.map (·.1) == [v] then
        let about : String := match t with
          | .var x =>
            let dx := f.blocks.findSome? fun b' => b'.body.findSome? fun s' =>
              if s'.dsts.any (·.1 == x) then some s'.inst else none
            s!"claim for v{x}: {repr ((factsTakeT T R b k).iv.lookup x)}; v{x} = {repr dx}"
          | .imm w n => s!"the constant {n}.i{w}"
        some (s!"v{v} = {repr s.inst}; {about}".replace "\n" " ")
      else none

/-- Why `checkFuncT` refuses a pair (a diagnostic). -/
def whyFuncT (T : Transfer) (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) :
    Option String :=
  let pre := hintPre f₁
  let R := deriveHintT T f₁ pre record
  let RW := wordHint f₁ pre record
  let L := aliases T f₁ R f₂
  if !hPre f₁ then some "the input fails hPre"
  else if !hintOkT T f₁ R then some "the claims about the values' intervals are not inductive"
  else if !aliasWf T f₁ R RW L then
    some ("a value the output lost is not an identity, a full mask, a zero sum or difference or a redundant mask of a value " ++
      "in scope, nor a sign extension the known bits make an identity, nor a fold of immediates, " ++
      "nor a comparison the range claims decide, nor one decided whatever its operands hold or by the known bits: " ++
      (whyEntry T f₁ R RW L).getD "")
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

/-- Why `checkFunc` refuses a pair (a diagnostic): in a constructor, the reason of the check with the bound on the code; and why the
    check of a demand round refuses it. -/
def whyFunc (codeFits : Bool) (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) :
    Option String :=
  if checkFunc codeFits structs globals record f₁ f₂ then none
  else
    ((whyFuncT .int structs globals record f₁ f₂).bind fun r =>
      if codeFits then whyFuncT .code structs globals record f₁ f₂ else some r).bind fun r =>
        (KbDemand.whyFunc structs globals f₁ f₂).map fun r' => r ++ "; as a demand round: " ++ r'

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its aliases substituted (`checkFunc codeFits`).
    `recs` has the compiler's claims of the functions it names. -/
def secCheckUpdate (codeFits : Bool) (S' : HSection) (recs : List (String × Hint)) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) ||
        checkFunc codeFits S'.module.structs S'.module.globals ((recs.lookup f.name).getD []) f f'

/-- The step: `recsI` and `recsR` are the claims of the functions of the constructor section and of the runtime.  The
    constructor's code is shorter than `2 ^ 64` bytes under the conditions of the frame (`QI`), the runtime's is not known to be. -/
def checkUpdate (h' : H.Object) (recsI recsR : List (String × Hint)) (init runtime : List HFunc) : Bool :=
  secCheckUpdate true h'.init recsI init && secCheckUpdate false h'.runtime recsR runtime

/-- The section `S'`, with the functions `pre` put back, is refined by `S'` for the calls whose execution environment satisfies
    `Q`, when the calldata of those calls fits, their code fits if `codeFits`, and `secCheckUpdate` accepts `pre`. -/
theorem secCheckUpdate_soundIf {Q : ExecutionEnv → Prop} {codeFits : Bool} (hQ : ∀ I, Q I → CalldataFits I)
    (hQc : codeFits = true → ∀ I, Q I → CodeFits I) {S' : HSection}
    {recs : List (String × Hint)} {pre : List HFunc} (h : secCheckUpdate codeFits S' recs pre = true) :
    H.SecRefinesIf Q (S'.update pre) S' := by
  refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I hQI => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI) fun hcode => hQc hcode I hQI

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions
    of the frame, when `checkUpdate` accepts them. -/
theorem checkUpdate_soundIf (rc ic : ByteArray) {h' : H.Object} {recsI recsR : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdate h' recsI recsR init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact (ObjRefinesIf.of_secs (secCheckUpdate_soundIf (fun _ hI => hI.1) (fun _ _ hI => hI.2.1) he.1)
    (secCheckUpdate_soundIf (fun _ hI => hI.1) (fun h => by cases h) he.2)).toQ

end Fe.Sonatina.Stage3.Place.KbAlias
