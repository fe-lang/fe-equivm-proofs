import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.RangeDecide
import Fe.Sonatina.Cfg.RangeGuard
import Fe.Sonatina.Stage3.Steps.KbClaims
import Fe.Sonatina.Stage3.Steps.RangeClientV

/-!
# Identities, full and redundant masks, zero sums and differences, folds and decided comparisons that `known_bits_simplify` removes (`s3/kb1`, `s3/kb3`)

`known_bits_simplify` replaces the uses of a value `v` by an equal value `x` or by a constant, and removes the definition of `v`
(`change_to_alias`).  Five kinds of statement define such a `v`:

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
  the checker derives them from the statements, the comparisons of a branch and the phis (`deriveHint`, not trusted) and checks
  that they are inductive (`hintOk`).  The only fact about the environment they use is that the calldata is shorter than `2 ^ 64`
  (`CalldataFits`), so the soundness is under the conditions of the frame (`checkUpdate_soundIf`);
* a guarded difference under a mask, `v = and x m` with `x = sub a b` earlier in its block, whose unique predecessor branched on a
  comparison of the words of `a` and `b` (the claims about the words `RW` keep it: `Cfg/RangeWord.lean`) to the block on the
  edge where `word b ≤ word a`: `x` is the integer `a - word b` (`sub` with an integer first), and `a`'s INTEGER claim `[lo, hi]`
  with `hi ≤ m` makes the mask redundant (`Cfg/RangeGuard.lean`: `guardOf`, `gTake`).  `b` may be a pointer: the relation reads
  words at the state, which a run keeps for valid values, so the checker's client is at `SimInv.eqSubV`;
* a fold, a binary operation or a comparison of two immediates (`ImmFold.foldOf`): the value is the constant H computes;
* a decided comparison, `v = lt a b`, `v = is_zero a`, ... (`lt`, `gt`, `le`, `ge` and `is_zero`: the comparisons the claims
  record, `resultCond`) whose operands' intervals, from the claims at that point, decide it (`decidedBy`, `Cfg/RangeDecide.lean`,
  which the branch pruning of the ranges uses as well): the value is the constant `imm 1 (if bb then 1 else 0)` of the decision
  `bb`, under `CalldataFits` as the masks are (`decidedBy_sound`).

`checkFunc f₁ f₂` is, as `FoldConst`'s, two hops:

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

`aliases f₁ R f₂` infers `L`, a list `v ↦ t` of final aliases, from the claims `R` of `f₁` (`deriveHint`: they say which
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

/-! ## The identities -/

/-- `v = or x 0`, `v = or 0 x`, `v = xor x 0`, `v = xor 0 x`, with `x` a value and any width of immediate zero. -/
def identityOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .or (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .or (.imm _ 0) (.var x)) => some (v, x)
  | [(v, _)], .base (.bin .xor (.var x) (.imm _ 0)) => some (v, x)
  | [(v, _)], .base (.bin .xor (.imm _ 0) (.var x)) => some (v, x)
  | _, _ => none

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

/-! ## The aliases of a pair -/

/-- The statements of `f₁` whose value `f₂` no longer defines, each with its alias: the operand of an identity, of a fit
    identity or of a mask, the constant of a fold, or the constant of a comparison the claims `R` before it decide (the claims
    are only taken for a statement `f₂` lost that is none of the others). -/
def directs (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  f₁.blocks.flatMap fun b => b.body.zipIdx.filterMap fun (s, k) =>
    let d : Option (Nat × Operand) :=
      match identityOf s <|> fitIdOf s <|> (maskOf s).map fun (v, x, _) => (v, x) with
      | some (v, x) => some (v, .var x)
      | none => match foldOf s with
        | some (v, w, n) => some (v, .imm w n)
        | none => match s.dsts with
          | [(v, _)] => if f₂.ids.contains v then none else
              (decidedBy (factsTake R b k) s v).map fun bb => (v, .imm 1 (if bb then 1 else 0))
          | _ => none
    d.bind fun (v, t) => if f₂.ids.contains v then none else some (v, t)

/-- Follow the aliases `D` from `t` through values, at most `n` steps: an immediate is its own. -/
def final (D : List (Nat × Operand)) : Nat → Operand → Operand
  | 0, t => t
  | n + 1, .var x => match D.lookup x with
    | some t => final D n t
    | none => .var x
  | _ + 1, .imm w n => .imm w n

def aliases (f₁ : HFunc) (R : Hint) (f₂ : HFunc) : List (Nat × Operand) :=
  let D := directs f₁ R f₂
  D.map fun p => (p.1, final D D.length p.2)

/-- The mask `and xd m` at statement `k` of block `b` is redundant: by the integer claims `R` there, or by the guarded difference
    the facts of the guard (`gTake`, from the claims about the words `RW` at the end of the block's predecessor) give `xd`. -/
def maskOk (f : HFunc) (R RW : Hint) (b : HBlock) (k xd m : Nat) : Bool :=
  maskRedundant (factsTake R b k) xd m || maskRedundant ⟨(gTake f R RW b k).iv, []⟩ xd m

/-- `v ↦ t` is an entry of `L` the proof can use: `v` is the identity of a statement of `f` of operand `xd`, its fit identity
    (full mask, zero sum or difference), or the mask of one that is redundant there (`maskOk`), `xd` is `t` or has the
    final alias `t`, and both are in scope at that statement (`useOk` holds of an immediate); or `v` is the fold of a statement
    of `f` to the immediate `t`; or `v` is a comparison of `f` that the claims `R` before it decide (`decidedBy`), and `t` is the
    constant of the decision.  The kinds are tried in this order (the statement of a kind is none of the others', but a
    comparison of two immediates is a fold and a decided comparison). -/
def entryOk (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) (v : Nat) (t : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p =>
    let ok (xd : Nat) : Bool := (t == .var xd || L.lookup xd == some t) &&
      useOk (Steps.defsOf f.skel) f.dom b.id p.2 t && useOk (Steps.defsOf f.skel) f.dom b.id p.2 (.var xd)
    match identityOf p.1 with
    | some (v', xd) => v' == v && ok xd
    | none => match fitIdOf p.1 with
      | some (v', xd) => v' == v && ok xd
      | none => match maskOf p.1 with
        | some (v', xd, m) => v' == v && maskOk f R RW b p.2 xd m && ok xd
        | none => match foldOf p.1 with
          | some (v', w, n) => v' == v && t == .imm w n
          | none => p.1.dsts.map (·.1) == [v] &&
              (match decidedBy (factsTake R b p.2) p.1 v with
                | some bb => t == .imm 1 (if bb then 1 else 0)
                | none => false)

def aliasWf (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Bool := L.all fun p => entryOk f R RW L p.1 p.2

/-! ## What the check gives -/

theorem identityOf_dsts {s : HStmt} {v x : Nat} (h : identityOf s = some (v, x)) :
    s.dsts.map (·.1) = [v] := by
  rcases s with ⟨ds, i⟩
  unfold identityOf at h
  simp only at h
  split at h <;> simp_all

/-- The statement `s` at `(blk, k)` defines `v` as `t`: an identity of the value `t`, a fit identity of it, or a mask of it that
    is redundant at that point (`maskOk`), or a fold to the immediate `t`, or a comparison the claims `R` at that point decide, `t`
    the constant of the decision. -/
def AliasAt (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) (t : Operand) : Prop :=
  (∃ xd, t = .var xd ∧ (identityOf s = some (v, xd) ∨ fitIdOf s = some (v, xd) ∨
    ∃ m, maskOf s = some (v, xd, m) ∧ maskOk f R RW blk k xd m = true)) ∨
  (∃ w n, t = .imm w n ∧ foldOf s = some (v, w, n)) ∨
  ∃ bb, decidedBy (factsTake R blk k) s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)

theorem AliasAt.dsts {f : HFunc} {R RW : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {t : Operand}
    (h : AliasAt f R RW blk k s v t) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases h with ⟨xd, -, h | h | ⟨m, h, -⟩⟩ | ⟨w, n, -, h⟩ | ⟨bb, h, -⟩
  · have := identityOf_dsts h
    cases hd : s.dsts with
    | nil => simp [hd] at this
    | cons d ds =>
      rcases d with ⟨v', ty⟩
      simp [hd] at this
      exact ⟨ty, by rw [this.1, this.2]⟩
  · exact fitIdOf_dsts h
  · exact maskOf_dsts h
  · exact foldOf_dsts h
  · exact decidedBy_dsts h

/-- An entry `v ↦ t` of `L`: the statement of `f` that defines `v` aliases it to `t₀` (`AliasAt`, by the claims `R` and `RW`),
    which is `t` or a value with the final alias `t`, and the values among `t` and `t₀` are in scope at it. -/
def WfW (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s t₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    AliasAt f R RW blk k s v t₀ ∧ (t₀ = t ∨ ∃ xd, t₀ = .var xd ∧ L.lookup xd = some t) ∧
    (∀ x, t = .var x → DomAt f.skel f.dom b k x) ∧ (∀ xd, t₀ = .var xd → DomAt f.skel f.dom b k xd)

/-- The entries of `L` are aliases by the integer claims `R` and some inductive claims about the words. -/
def Wf (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Prop := ∃ RW, hintOkW f RW = true ∧ WfW f R RW L

theorem wf_of_aliasWf {f : HFunc} {R RW : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : aliasWf f R RW L = true) : WfW f R RW L := by
  intro v t hl
  have hm := Steps.mem_of_lookup hl
  have he : entryOk f R RW L v t = true := by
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
        cases hfo : foldOf s with
        | none =>
          cases hdc : decidedBy (factsTake R b k) s v with
          | none => simp [hid, hfm, hmk, hfo, hdc] at he
          | some bb =>
            simp only [hid, hfm, hmk, hfo, hdc, Bool.and_eq_true, beq_iff_eq] at he
            obtain ⟨-, rfl⟩ := he
            exact ⟨b.id, k, b, s, .imm 1 (if bb then 1 else 0), hb, hs, Or.inr (Or.inr ⟨bb, hdc, rfl⟩), Or.inl rfl,
              (fun x hx => by cases hx), (fun xd hx => by cases hx)⟩
        | some p =>
          obtain ⟨v', w, n⟩ := p
          simp only [hid, hfm, hmk, hfo, Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b.id, k, b, s, .imm w n, hb, hs, Or.inr (Or.inl ⟨w, n, rfl, hfo⟩), Or.inl rfl, (fun x hx => by cases hx),
            (fun xd hx => by cases hx)⟩
      | some p =>
        obtain ⟨v', xd, m⟩ := p
        simp only [hid, hfm, hmk, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨⟨rfl, hr⟩, hok⟩ := he
        exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inr (Or.inr ⟨m, hmk, hr⟩)⟩,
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

variable {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- What `AliasGen` needs of an entry of `L`: `v` is the result of its alias statement, and its final alias is in scope
    there. -/
theorem WfW.locatedDef (hW : WfW f R RW L) : LocatedDef f L := fun v t hl => by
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
    redundant, a fold, or a comparison the claims decide) gives its alias's value, where the environment fits and the calldata
    fits. -/
theorem hstep_alias {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st' : H.State} {blk : HBlock} {k : Nat} {s : HStmt}
    {vals : List H.Val} {v : Nat} {t : Operand} (hcf : CalldataFits I) (hF : (factsTake R blk k).Holds e)
    (hG : Facts.Holds e ⟨(gTake f R RW blk k).iv, []⟩) (hE : BoundFit e) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hid : AliasAt f R RW blk k s v t) :
    ∃ tv, H.evalOp e t = some tv ∧ vals = [tv] := by
  rcases hid with ⟨xd, rfl, hid | hfm | ⟨m, hm, hr⟩⟩ | ⟨w, n, rfl, hf⟩ | ⟨bb, hd, rfl⟩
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
  · exact ⟨.int w n, rfl, (hstep_fold h hf).1⟩
  · obtain ⟨-, -, rfl⟩ := decidedBy_sound hcf hF hd h hbv
    exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩

/-- A statement that gives values and defines a value that has an alias is its alias statement, and gives the final alias's
    value: its alias `t₀` is the final alias, or a value in scope whose final alias it is. -/
theorem hid_alias {c : H.Ctx} {I : ExecutionEnv} (hP : hPre f = true) (hW : WfW f R RW L) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hcf : CalldataFits I)
    (hF : (factsTake R blk k).Holds e) (hG : Facts.Holds e ⟨(gTake f R RW blk k).iv, []⟩) (hE : BoundFit e)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    ∀ v t, L.lookup v = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro v t hl j hj
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hidv, ht₀, -, hdxd⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hidv.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
  obtain ⟨tv, htv, rfl⟩ := hstep_alias hcf hF hG hE h hbv hidv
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
theorem hid_call (hP : hPre f = true) (hW : WfW f R RW L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {t : Operand} (hl : L.lookup v = some t)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hid, -⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs hvm
  rcases hid with ⟨xd, -, hid | hfm | ⟨m, hm, -⟩⟩ | ⟨w, n, -, hf⟩ | ⟨bb, hd, -⟩
  · rcases s with ⟨ds, i⟩
    simp only at hsi
    subst hsi
    simp [identityOf] at hid
  · rw [fitIdOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hfm
    cases hfm
  · rw [maskOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hm
    cases hm
  · rw [foldOf_eq_none (fun op a b h => by rw [hsi] at h; cases h)
      (fun op a b h => by rw [hsi] at h; cases h) (fun a h => by rw [hsi] at h; cases h)
      (fun op a ty h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · exact decidedBy_ne_call hd hsi

end inv

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R RW : Hint} {L : List (Nat × Operand)}

/-- The claims at the point before statement `k` of `blk`, in `e` at `st`: the integer claims `R`, the claims about the words `RW`
    and the facts of the guard. -/
def ClaimsAt (f : HFunc) (R RW : Hint) (blk : HBlock) (k : Nat) (e : HEnv) (st : H.State) : Prop :=
  (factsTake R blk k).Holds e ∧ (factsTakeW RW blk k).WHolds st e ∧ (gTake f R RW blk k).Holds st e

/-- The claims along the statements of a block, and the environment fits: the client of the aliases at `SimInv.eqSubV`, where the
    calldata fits. -/
def bodyClient (hP : hPre f = true) (hW : WfW f R RW L) (hcf : CalldataFits I) :
    AliasGen.BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAt f R RW blk k e st) ∧ BoundFit e
  stepOk hb _ hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTake_succ hs, factsTakeW_succ hs, gTake_succ hs]
    exact ⟨stepFacts_holds hcf hFi hst hbv, wstep_wholds hcf hV.1 hFw hst hbv, gstep_holds hFi hFg hV.1 hst hbv hadv⟩),
    hF.2.bindVals hbv⟩
  stepCall hb _ hs _ hV hF hsi hbv _ hadv := ⟨fun _ hb' => (by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨hFi, hFw, hFg⟩ := hF.1 _ hb
    rw [ClaimsAt, factsTake_succ hs, factsTakeW_succ hs, gTake_succ hs]
    refine ⟨?_, wstep_wholds_call hV.1 hadv hFw hsi hbv, gstep_call hFg hV.1 hsi hbv hadv⟩
    refine stepFacts_erase hFi hbv (resultIv_none (fun _ _ _ h => ?_) fun h => ?_)
      (resultCond_none (fun _ _ _ h => ?_) fun _ h => ?_) <;> rw [hsi] at h <;> cases h), hF.2.bindVals hbv⟩
  hidStep hb hr hs hα _ hF hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
      (hid_alias hP hW hb hr hs hα hcf (hF.1 _ hb).1 (hF.1 _ hb).2.2.2 hF.2 hst hbv)
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases and the claims
    hold, the environment fits and is valid at the state's blocks and the memory is valid, and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : WfW f R RW L) (hcf : CalldataFits I)
    (hCk : CallValid C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → (SimInv.eqSubV c I).V e st → ClaimsAt f R RW blk k e st →
        BoundFit e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L b (k + l.length) e₂ ∧ (SimInv.eqSubV c I).V e₂ st₂ ∧ ClaimsAt f R RW blk (k + l.length) e₂ st₂ ∧
            BoundFit e₂ := by
  intro l k post e st o hd hα hV hF hE h
  have hK : (bodyClient (c := c) hP hW hcf).P b k e st := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact hF, hE⟩
  obtain ⟨hrun, hend⟩ := AliasGen.body_mapV hP (hW.locatedDef.covered hP) (bodyClient hP hW hcf) hCk hb hr l hd hα hV hK h
  exact ⟨hrun, fun e₂ st₂ ho => ⟨(hend e₂ st₂ ho).1, (hend e₂ st₂ ho).2.1, (hend e₂ st₂ ho).2.2.1 blk hb,
    (hend e₂ st₂ ho).2.2.2⟩⟩

/-- On entering block `b` in `env` at `st`, before its phis: the relation the guard of `b` names holds. -/
def RBlkG (f : HFunc) (RW : Hint) (env : HEnv) (st : H.State) (b : Nat) : Prop :=
  ∀ blk, f.block? b = some blk → GFacts.Holds st env ⟨guardOf f RW blk, []⟩

/-- The claims along a run, and the environment fits: the client of the aliases at `SimInv.eqSubV`, where the integer claims and
    the claims about the words are inductive and the calldata fits. -/
def client (hP : hPre f = true) (hW : WfW f R RW L) (hok : hintOk f R = true) (hokW : hintOkW f RW = true)
    (hcf : CalldataFits I) : AliasGen.ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hW hcf
  Pb env st prev b := RBlk f R env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    refine ⟨holds_enter hP hok hb hi hR.1 he, holds_enter_w hokW hb hi hR.2.1 he, ?_⟩
    rw [gTake_zero]
    exact guard_enter (hR.2.2.1 _ hb) he, hR.2.2.2.enter he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj (hb.symm.trans hpb)
    exact edgeFacts_wholds (hF.1 _ hb).2.1 ht⟩, fun _ hd => guard_edge hb (hF.1 _ hb).2.1 ht hd, hF.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOk_entry hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp⟩

/-- The aliases substituted: the same behaviour at the relation that carries pointer validity, for the call relations that keep
    pointers valid, where the calldata fits. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf f R L) (hok : hintOk f R = true) (c : H.Ctx) (I : ExecutionEnv)
    (hcf : CalldataFits I) : FuncSimV c I (mapFunc L f) f := by
  obtain ⟨RW, hokW, hW⟩ := hW
  exact AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW hok hokW hcf)

end sim

/-! ## The check -/

/-- `f₂` is `f₁` with the identities, fit identities, redundant masks, folds and decided comparisons it lost substituted by their
    aliases (hop A) and the dead statements removed (hop B).
    `record` is the compiler's claims for `f₁`, which the check does not trust. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) : Bool :=
  let R := deriveHint f₁ record
  let RW := wordHint f₁ record
  let L := aliases f₁ R f₂
  hPre f₁ && hintOk f₁ R && aliasWf f₁ R RW L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

/-- An accepted pair is a refinement at `Rel.eqSubV`, where the calldata fits. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals record f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f₂ f₁ := by
  simp only [checkFunc, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hP, hok⟩, hW⟩, hA⟩ := h
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hA c I hc hg))
    (aliasSim hP ⟨_, wordHint_ok hok, wf_of_aliasWf hP hW⟩ hok c I hcf)

/-- Why an entry of `L` is refused (a diagnostic): the statement `v = ...` that defines it, and for an alias `x` that is a value,
    what the claims say of `x` there and how `x` is defined; for an immediate, the constant. -/
def whyEntry (f : HFunc) (R RW : Hint) (L : List (Nat × Operand)) : Option String :=
  (L.find? fun p => !entryOk f R RW L p.1 p.2).bind fun (v, t) =>
    f.blocks.findSome? fun b => b.body.zipIdx.findSome? fun (s, k) =>
      if s.dsts.map (·.1) == [v] then
        let about : String := match t with
          | .var x =>
            let dx := f.blocks.findSome? fun b' => b'.body.findSome? fun s' =>
              if s'.dsts.any (·.1 == x) then some s'.inst else none
            s!"claim for v{x}: {repr ((factsTake R b k).iv.lookup x)}; v{x} = {repr dx}"
          | .imm w n => s!"the constant {n}.i{w}"
        some (s!"v{v} = {repr s.inst}; {about}".replace "\n" " ")
      else none

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) : Option String :=
  let R := deriveHint f₁ record
  let RW := wordHint f₁ record
  let L := aliases f₁ R f₂
  if !hPre f₁ then some "the input fails hPre"
  else if !hintOk f₁ R then some "the claims about the values' intervals are not inductive"
  else if !aliasWf f₁ R RW L then
    some ("a value the output lost is not an identity, a full mask, a zero sum or difference or a redundant mask of a value " ++
      "in scope, nor a fold of immediates, nor a comparison the range claims decide: " ++
      (whyEntry f₁ R RW L).getD "")
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its aliases substituted.  `recs` has the
    compiler's claims of the functions it names. -/
def secCheckUpdate (S' : HSection) (recs : List (String × Hint)) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) ||
        checkFunc S'.module.structs S'.module.globals ((recs.lookup f.name).getD []) f f'

/-- The step: `recsI` and `recsR` are the claims of the functions of the constructor section and of the runtime. -/
def checkUpdate (h' : H.Object) (recsI recsR : List (String × Hint)) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init recsI init && secCheckUpdate h'.runtime recsR runtime

/-- The section `S'`, with the functions `pre` put back, is refined by `S'` for the calls whose execution environment satisfies
    `Q`, when the calldata of those calls fits and `secCheckUpdate` accepts `pre`. -/
theorem secCheckUpdate_soundIf {Q : ExecutionEnv → Prop} (hQ : ∀ I, Q I → CalldataFits I) {S' : HSection}
    {recs : List (String × Hint)} {pre : List HFunc} (h : secCheckUpdate S' recs pre = true) :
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
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions
    of the frame, when `checkUpdate` accepts them. -/
theorem checkUpdate_soundIf (rc ic : ByteArray) {h' : H.Object} {recsI recsR : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdate h' recsI recsR init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefinesIf.of_secs (secCheckUpdate_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdate_soundIf (fun _ hI => hI.1) he.2)

end Fe.Sonatina.Stage3.Place.KbAlias
