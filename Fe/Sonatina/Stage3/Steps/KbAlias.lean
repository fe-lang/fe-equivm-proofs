import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.RangeHint
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# Identities, redundant masks and folds that `known_bits_simplify` removes (`s3/kb1`, `s3/kb3`)

`known_bits_simplify` replaces the uses of a value `v` by an equal value `x` or by a constant, and removes the definition of `v`
(`change_to_alias`).  Three kinds of statement define such a `v`:

* an identity, `v = or x 0` or `v = xor x 0` (and the same with the immediate first): the value is `x`'s, a pointer included
  (`H.ptrBin` keeps the origin of `or p 0` and `xor p 0`);
* a mask, `v = and x m` with `m` a low mask (`2 ^ k - 1`) that the claims at that point say `x` is below.  The claims
  (`Cfg/RangeHint.lean`) are an interval for each of some values, each bound to an integer of 256 bits in it (so never a pointer);
  the checker derives them from the statements, the comparisons of a branch and the phis (`deriveHint`, not trusted) and checks
  that they are inductive (`hintOk`).  The only fact about the environment they use is that the calldata is shorter than `2 ^ 64`
  (`CalldataFits`), so the soundness is under the conditions of the frame (`checkUpdate_soundIf`);
* a fold, a binary operation or a comparison of two immediates (`ImmFold.foldOf`): the value is the constant H computes.

`checkFunc f₁ f₂` is, as `FoldConst`'s, two hops:

* `mapFunc L f₁` (**hop A**, `aliasSim`): the uses of each `v` that `f₂` no longer defines, an alias statement of `f₁`, are
  replaced by its final alias, a value or an immediate.  The environments and the states are equal, so it is a refinement at
  `Rel.eqSub` with one environment.  The defining statements stay (hop B removes them), so they run, or are stuck, in both.  It
  needs `AliasPoint`: at a point `v`'s definition dominates, `v` and its alias hold one value; a redefinition of an alias that
  is a value is impossible while `v` is in scope (`DomFacts.no_clobber_*`), and an immediate's value does not depend on the
  environment; and `Holds`: the claims at the point hold of the environment, along the run (`holds_enter`, `body_map`,
  `oneBlock_map`);
* the removal of the dead statements (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`).

`aliases f₁ f₂` infers `L`, a list `v ↦ t` of final aliases; `aliasWf` checks what the proof uses of it: each entry is an
identity statement of `f₁`, or a mask that the claims there say is redundant, its operand is `t` or an entry of `L` with the
final alias `t`, and both are in scope at the statement (`useOk`); or it is a fold of `f₁` to the immediate `t`.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.ImmFold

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

/-- The statements of `f₁` whose value `f₂` no longer defines, each with its alias: the operand of an identity or of a mask, or
    the constant of a fold. -/
def directs (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  f₁.blocks.flatMap fun b => b.body.filterMap fun s =>
    let d : Option (Nat × Operand) := match identityOf s <|> (maskOf s).map fun (v, x, _) => (v, x) with
      | some (v, x) => some (v, .var x)
      | none => (foldOf s).map fun (v, w, n) => (v, .imm w n)
    d.bind fun (v, t) => if f₂.ids.contains v then none else some (v, t)

/-- Follow the aliases `D` from `t` through values, at most `n` steps: an immediate is its own. -/
def final (D : List (Nat × Operand)) : Nat → Operand → Operand
  | 0, t => t
  | n + 1, .var x => match D.lookup x with
    | some t => final D n t
    | none => .var x
  | _ + 1, .imm w n => .imm w n

def aliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let D := directs f₁ f₂
  D.map fun p => (p.1, final D D.length p.2)

/-- `v ↦ t` is an entry of `L` the proof can use: `v` is the identity of a statement of `f` of operand `xd`, or the mask of one
    that the claims `R` say is redundant there, `xd` is `t` or has the final alias `t`, and both are in scope at that statement
    (`useOk` holds of an immediate); or `v` is the fold of a statement of `f` to the immediate `t`. -/
def entryOk (f : HFunc) (R : Hint) (L : List (Nat × Operand)) (v : Nat) (t : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p =>
    let ok (xd : Nat) : Bool := (t == .var xd || L.lookup xd == some t) &&
      useOk (Steps.defsOf f.skel) f.dom b.id p.2 t && useOk (Steps.defsOf f.skel) f.dom b.id p.2 (.var xd)
    match identityOf p.1 with
    | some (v', xd) => v' == v && ok xd
    | none => match maskOf p.1 with
      | some (v', xd, m) => v' == v && maskRedundant (factsTake R b p.2) xd m && ok xd
      | none => match foldOf p.1 with
        | some (v', w, n) => v' == v && t == .imm w n
        | none => false

def aliasWf (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Bool := L.all fun p => entryOk f R L p.1 p.2

/-! ## What the check gives -/

theorem identityOf_dsts {s : HStmt} {v x : Nat} (h : identityOf s = some (v, x)) :
    s.dsts.map (·.1) = [v] := by
  rcases s with ⟨ds, i⟩
  unfold identityOf at h
  simp only at h
  split at h <;> simp_all

/-- The statement `s` at `(blk, k)` defines `v` as `t`: an identity of the value `t`, or a mask of it the claims `R` at that
    point say is redundant, or a fold to the immediate `t`. -/
def AliasAt (R : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) (t : Operand) : Prop :=
  (∃ xd, t = .var xd ∧ (identityOf s = some (v, xd) ∨
    ∃ m, maskOf s = some (v, xd, m) ∧ maskRedundant (factsTake R blk k) xd m = true)) ∨
  ∃ w n, t = .imm w n ∧ foldOf s = some (v, w, n)

theorem AliasAt.dsts {R : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {t : Operand}
    (h : AliasAt R blk k s v t) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases h with ⟨xd, -, h | ⟨m, h, -⟩⟩ | ⟨w, n, -, h⟩
  · have := identityOf_dsts h
    cases hd : s.dsts with
    | nil => simp [hd] at this
    | cons d ds =>
      rcases d with ⟨v', ty⟩
      simp [hd] at this
      exact ⟨ty, by rw [this.1, this.2]⟩
  · exact maskOf_dsts h
  · exact foldOf_dsts h

/-- An entry `v ↦ t` of `L`: the statement of `f` that defines `v` aliases it to `t₀` (`AliasAt`), which is `t` or a value with
    the final alias `t`, and the values among `t` and `t₀` are in scope at it. -/
def Wf (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → ∃ b k blk s t₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    AliasAt R blk k s v t₀ ∧ (t₀ = t ∨ ∃ xd, t₀ = .var xd ∧ L.lookup xd = some t) ∧
    (∀ x, t = .var x → DomAt f.skel f.dom b k x) ∧ (∀ xd, t₀ = .var xd → DomAt f.skel f.dom b k xd)

theorem wf_of_aliasWf {f : HFunc} {R : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : aliasWf f R L = true) : Wf f R L := by
  intro v t hl
  have hm := Steps.mem_of_lookup hl
  have he : entryOk f R L v t = true := by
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
    cases hmk : maskOf s with
    | none =>
      cases hfo : foldOf s with
      | none => simp [hid, hmk, hfo] at he
      | some p =>
        obtain ⟨v', w, n⟩ := p
        simp only [hid, hmk, hfo, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨b.id, k, b, s, .imm w n, hb, hs, Or.inr ⟨w, n, rfl, hfo⟩, Or.inl rfl, (fun x hx => by cases hx),
          (fun xd hx => by cases hx)⟩
    | some p =>
      obtain ⟨v', xd, m⟩ := p
      simp only [hid, hmk, Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨rfl, hr⟩, hok⟩ := he
      exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inr ⟨m, hmk, hr⟩⟩, hvar xd (by simpa using hok)⟩
  | some p =>
    obtain ⟨v', xd⟩ := p
    simp only [hid, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, hok⟩ := he
    exact ⟨b.id, k, b, s, .var xd, hb, hs, Or.inl ⟨xd, rfl, Or.inl hid⟩, hvar xd (by simpa using hok)⟩

/-! ## The invariant -/

section inv

variable {f : HFunc} {R : Hint} {L : List (Nat × Operand)}

/-- At the point before statement `k` of block `b` (before the terminator for `k` the statement count): each value in
    scope that has an alias holds the value of its alias. -/
def AliasPoint (f : HFunc) (L : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ v t, L.lookup v = some t → DomAt f.skel f.dom b k v → ∃ val, e[v]? = some val ∧ H.evalOp e t = some val

/-- On entering a block from `prev` (before its phis): the same for the values defined in an ancestor-or-self of `prev`. -/
def AliasBlk (f : HFunc) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ v t, L.lookup v = some t → ∀ d, f.dom.Anc d p → DefinedIn f.skel d v →
    ∃ val, e[v]? = some val ∧ H.evalOp e t = some val

theorem stmtAt_definedIn {F : Func} {b k v : Nat} (h : StmtAt F b k v) : DefinedIn F b v := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  exact ⟨blk, hb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩

/-- What the check says of an entry of `L`, with where `v` is defined. -/
theorem Wf.stmt (hW : Wf f R L) {v : Nat} {t : Operand} (hl : L.lookup v = some t) :
    ∃ ba ka blk s t₀, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ AliasAt R blk ka s v t₀ ∧
      (t₀ = t ∨ ∃ xd, t₀ = .var xd ∧ L.lookup xd = some t) ∧ StmtAt f.skel ba ka v ∧
      (∀ x, t = .var x → DomAt f.skel f.dom ba ka x) ∧ (∀ xd, t₀ = .var xd → DomAt f.skel f.dom ba ka xd) := by
  obtain ⟨ba, ka, blk, s, t₀, hb, hs, hid, ht₀, hdx, hdxd⟩ := hW v t hl
  obtain ⟨ty, hty⟩ := hid.dsts
  exact ⟨ba, ka, blk, s, t₀, hb, hs, hid, ht₀, stmtAt_of_hblock hb hs (by simp [hty]), hdx, hdxd⟩

theorem bindVals_single {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v := by
  obtain ⟨-, h'⟩ := bindVals_cons h
  simp [H.bindVals] at h'
  exact h'.symm

/-- Entering a block: the point before its first statement. -/
theorem alias_zero (hP : hPre f = true) (hW : Wf f R L) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev)
    (he : H.enter structs env prev blk = some env₁) : AliasPoint f L b 0 env₁ := by
  intro v t hl hdom
  obtain ⟨ba, ka, bk, s, t₀, hbl, hs, hid, ht₀, hSv, hdx, hdxd⟩ := hW.stmt hl
  have hU := uniqueDefs_of hP
  rcases (domAt_stmt hU hSv).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hvn : v ∉ blk.phis.map (·.dst) := fun hv => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
    exact hSv.not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  -- the phis do not bind the alias: a value is not clobbered while `v` is in scope, an immediate reads no value
  have htn : H.evalOp env₁ t = H.evalOp env t := by
    cases t with
    | imm w n => rfl
    | var x =>
      have hxn : x ∉ blk.phis.map (·.dst) := fun hx' =>
        no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hx') hSv hdom (hdx x rfl)
      exact enter_get he x hxn
  obtain ⟨val, hv, hx⟩ : ∃ val, env[v]? = some val ∧ H.evalOp env t = some val := by
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hne
      · exact ha p rfl v t hl ba hanc' (stmtAt_definedIn hSv)
  exact ⟨val, by rw [enter_get he v hvn]; exact hv, by rw [htn]; exact hx⟩

/-- A statement of the block: from the point before it to the point after it. -/
theorem alias_succ (hP : hPre f = true) (hW : Wf f R L) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v t, AliasAt R blk k s v t → ∃ tv, H.evalOp e t = some tv ∧ vals = [tv]) :
    AliasPoint f L b (k + 1) e₁ := by
  intro v t hl hdom
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨ba, ka, bk, sv, t₀, hbl, hsv, hidv, ht₀, hSv, hdx, hdxd⟩ := hW.stmt hl
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  by_cases hvm : v ∈ s.dsts.map (·.1)
  · have hSs : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvm
    obtain ⟨rfl, rfl⟩ := hSv.unique hU hSs
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsv' : sv = s := by rw [hs] at hsv; exact (Option.some.inj hsv).symm
    subst hsv'
    obtain ⟨tv, htv, hvals⟩ := hid v t₀ hidv
    have het : H.evalOp e t = some tv := by
      rcases ht₀ with rfl | ⟨xd, rfl, hxl⟩
      · exact htv
      · obtain ⟨val, h1, h2⟩ := hα xd t hxl (hdxd xd rfl)
        have h3 : e[xd]? = some tv := htv
        rw [h3] at h1
        cases h1
        exact h2
    -- the statement does not bind the alias: a value in scope before it, or an immediate
    have htn : H.evalOp e₁ t = H.evalOp e t := by
      cases t with
      | imm w n => rfl
      | var x =>
        have hxn : x ∉ sv.dsts.map (·.1) := fun hxm =>
          Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp (hdx x rfl))
        exact hframe x hxn
    obtain ⟨ty, hty⟩ := hidv.dsts
    rw [hty, hvals] at hbv
    have he₁ := bindVals_single hbv
    refine ⟨tv, ?_, ?_⟩
    · rw [he₁]; simp
    · rw [htn]; exact het
  · have hd : DomAt f.skel f.dom b k v := (domAt_succ hbs hss hdom).resolve_right hvm
    obtain ⟨val, hv, hx⟩ := hα v t hl hd
    have htn : H.evalOp e₁ t = H.evalOp e t := by
      cases t with
      | imm w n => rfl
      | var x =>
        have hxn : x ∉ s.dsts.map (·.1) := fun hxm =>
          no_clobber_stmt hU hroot hre hSv (stmtAt_of_hblock hb hs hxm) hd (hdx x rfl)
        exact hframe x hxn
    exact ⟨val, by rw [hframe v hvm]; exact hv, by rw [htn]; exact hx⟩

/-- The end of a block: the entry condition of its successors. -/
theorem alias_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv}
    (hα : AliasPoint f L b blk.body.length e) : AliasBlk f L e (some b) := by
  intro p hp v t hl d hanc hdef
  cases hp
  exact hα v t hl (domAt_end hb hanc hdef)

theorem aliasOp_agree {b k : Nat} {e : HEnv} (hα : AliasPoint f L b k e) {o : Operand}
    (hdom : ∀ u, o = .var u → DomAt f.skel f.dom b k u) : H.evalOp e (aliasOp L o) = H.evalOp e o :=
  evalOp_aliasOp fun u t hu hl => hα u t hl (hdom u hu)

/-- The operands a statement reads are the same through the aliases. -/
theorem stmt_agree (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    (hα : AliasPoint f L b k e) : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agree hα fun u hu =>
    ops_domAt hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) u hu

/-- The operands the terminator reads are the same through the aliases. -/
theorem term_agree (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} (hα : AliasPoint f L b blk.body.length e) :
    ∀ o ∈ blk.term.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agree hα fun u hu => term_ops_domAt hP hb hr o ho u hu

/-- The operand a phi takes from the predecessor is the same through the aliases. -/
theorem phi_agree (hP : hPre f = true) (hW : Wf f R L) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b)
    (ha : AliasBlk f L env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
  intro φ hφ q hq hq2
  have hq2' : q.2 = p := (Option.some.inj hq2).symm
  refine evalOp_aliasOp fun u t hqo hl => ?_
  obtain ⟨hpar, hr, hpr, hedge, -⟩ := hi
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
  have hu := hphis φ (by simpa [H.HBlock.skel] using hφ) q (by simpa [H.HBlock.skel] using hq)
    (by rw [hq2']; exact hpr)
  rw [hqo] at hu
  obtain ⟨ba, ka, bk, s, t₀, hbl, hs, hidv, ht₀, hSv, hdx, hdxd⟩ := hW.stmt hl
  rcases Steps.phiUseOk_sound (hPre_ids hP) hu with hpar' | ⟨d, hanc, hdef⟩
  · obtain ⟨pp, hpp, hppv⟩ := List.mem_map.mp hpar'
    exact absurd hppv (fun h => hSv.not_param (uniqueDefs_of hP) hpp h)
  · exact ha p rfl u t hl d (by rw [← hq2']; exact hanc) hdef

/-- Entering a block, its phis aliased take the values they took. -/
theorem enter_map (hP : hPre f = true) (hW : Wf f R L) {structs : List (String × List Ty)} {env : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev) :
    H.enter structs env prev (mapBlock L blk) = H.enter structs env prev blk := by
  rw [enter_phiVals, enter_phiVals]
  have hphis : (mapBlock L blk).phis = blk.phis.map (mapPhi (aliasOp L)) := rfl
  rw [hphis]
  have hagree : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
    intro φ hφ q hq hp
    cases prev with
    | none => cases hp
    | some p => exact phi_agree hP hW hb hi ha φ hφ q hq hp
  rw [phiVals_mapOps' prev blk.phis hagree]
  simp [List.map_map, Function.comp_def, mapPhi]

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

/-- A statement that gives values and is an alias entry (an identity, a mask the claims say is redundant, or a fold) gives its
    alias's value. -/
theorem hstep_alias {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {blk : HBlock} {k : Nat} {s : HStmt}
    {vals : List H.Val} {v : Nat} {t : Operand} (hF : (factsTake R blk k).Holds e)
    (h : HStep c I e st s (.ok vals st')) (hid : AliasAt R blk k s v t) : ∃ tv, H.evalOp e t = some tv ∧ vals = [tv] := by
  rcases hid with ⟨xd, rfl, hid | ⟨m, hm, hr⟩⟩ | ⟨w, n, rfl, hf⟩
  · exact hstep_identity h hid
  · cases h with
    | ok hi => exact stepInst_mask hm hr hF hi
    | alloca hs _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
    | objAlloc hs _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
    | malloc hs _ _ _ _ _ => rw [maskOf_eq_none fun op a b h => by rw [hs] at h; cases h] at hm; cases hm
  · exact ⟨.int w n, rfl, (hstep_fold h hf).1⟩

end inv

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Hint} {L : List (Nat × Operand)}

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases and the claims
    hold, and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f R L) (hcf : CalldataFits I) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → (factsTake R blk k).Holds e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L b (k + l.length) e₂ ∧ (factsTake R blk (k + l.length)).Holds e₂
  | [], k, post, e, st, o, hd, hα, hF, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hα, hF⟩⟩
  | s :: rest, k, post, e, st, o, hd, hα, hF, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hag := stmt_agree hP hb hr hsk hα
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      have hbv' : H.bindVals c.structs e s.dsts vs = some e₁ := hbv
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' fun v t hid => hstep_alias hF hs' hid
      have hF₁ : (factsTake R blk (k + 1)).Holds e₁ := by
        rw [factsTake_succ hsk]
        exact stepFacts_holds hcf hF hs' hbv'
      obtain ⟨hr', hend⟩ := body_map hP hW hcf hb hr rest hd' hα₁ hF₁ hrr
      refine ⟨.step hs' hbv' hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      have hbv' : H.bindVals c.structs e s.dsts rs = some e₁ := hbv
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' fun v t hid => by
        rcases hid with ⟨xd, -, hid | ⟨m, hm, -⟩⟩ | ⟨w, n, -, hf⟩
        · rcases s with ⟨ds, i⟩
          simp only at hsi
          subst hsi
          simp [identityOf] at hid
        · rw [maskOf_eq_none fun op a b h => by rw [hsi] at h; cases h] at hm
          cases hm
        · rw [foldOf_eq_none (fun op a b h => by rw [hsi] at h; cases h)
            (fun op a b h => by rw [hsi] at h; cases h)] at hf
          cases hf
      have hF₁ : (factsTake R blk (k + 1)).Holds e₁ := by
        rw [factsTake_succ hsk]
        refine stepFacts_erase hF hbv' (resultIv_none (fun _ _ _ h => ?_) fun h => ?_)
          (resultCond_none (fun _ _ _ h => ?_) fun _ h => ?_) <;> rw [hsi] at h <;> cases h
      obtain ⟨hr', hend⟩ := body_map hP hW hcf hb hr rest hd' hα₁ hF₁ hrr
      refine ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

/-- On entering block `b` from `prev` in `env`, before its phis: the first block claims nothing, and from `p` the claim at the end of
    `p`, along the edge to `b`, holds. -/
def RBlk (f : HFunc) (R : Hint) (env : HEnv) (prev : Option Nat) (b : Nat) : Prop :=
  (prev = none → R.get b = []) ∧
    ∀ p pb, prev = some p → f.block? p = some pb → (edgeFacts (exitFacts R pb) pb.term b).Holds env

/-- What a block state of a run of `f` has: the definedness, the aliases and the claims. -/
def AInv (f : HFunc) (R : Hint) (L : List (Nat × Operand)) (structs : List (String × List Ty))
    (s : (HLang c I).BState) : Prop :=
  BlockInv f structs s.1 s.2.1 s.2.2.1 ∧ AliasBlk f L s.1 s.2.1 ∧ RBlk f R s.1 s.2.1 s.2.2.1

/-- Entering a block: the claim at its entry holds after its phis (the claims are inductive: `hintOk`). -/
theorem holds_enter (hP : hPre f = true) (hok : hintOk f R = true) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env prev b)
    (hR : RBlk f R env prev b) (he : H.enter structs env prev blk = some env₁) : (factsTake R blk 0).Holds env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTake R blk 0 = ⟨R.get b, []⟩ := by simp [factsTake, hid]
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
    have hEF := enterFacts_holds hG (hintOk_nodup hok hblm) he
    have himp := hintOk_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.holds_mono hEF himp

/-- One block of the output is one of the input, from the same state, and the next state has the invariant. -/
theorem oneBlock_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f R L) (hok : hintOk f R = true)
    (hcf : CalldataFits I) {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hinv : AInv (c := c) (I := I) f R L c.structs s) (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInv (c := c) (I := I) f R L c.structs t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal, hrb⟩ := hinv
  -- the part the four cases share
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → AliasPoint f L id b.body.length e₂ ∧ (exitFacts R b).Holds e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_map hP hW hb₀' hbi hal, enter_eq c I]; exact he
    have hα₀ := alias_zero hP hW hb₀' hbi hal he₀
    have hF₀ := holds_enter hP hok hb₀' hbi hrb he₀
    have hrch := hbi.reach
    obtain ⟨hbody', hend⟩ := body_map hP hW hcf hb₀' hrch b.body (k := 0) (post := []) (by simp) hα₀ hF₀ hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by
      simpa [exitFacts] using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, hF⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    exact ⟨hone, fun t ht => by
      cases ht
      refine ⟨oneBlock_inv hP hbi hone, alias_edge hb₀ hα, ⟨(fun h => by cases h), fun p pb hp hpb => ?_⟩⟩
      obtain rfl : id = p := Option.some.inj hp
      obtain rfl : b = pb := by rw [hb₀] at hpb; exact Option.some.inj hpb
      exact edgeFacts_holds hF (hTRes_goto ht').1⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

theorem execBlocks_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f R L) (hok : hintOk f R = true)
    (hcf : CalldataFits I) {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) :
    AInv (c := c) (I := I) f R L c.structs s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_map hP hW hok hcf hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_map hP hW hok hcf hinv h₁).1

/-- The aliases substituted: the same behaviour, for any calls, where the calldata fits. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf f R L) (hok : hintOk f R = true) (c : H.Ctx) (I : ExecutionEnv)
    (hcf : CalldataFits I) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc L f) C C' hC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  refine ⟨og, ⟨b, env, hb, hp, execBlocks_map hP hW hok hcf hr
    ⟨entry_inv hP hb hp', (fun p hp => by cases hp), ⟨fun _ => hintOk_entry hok hb, fun p pb hp => by cases hp⟩⟩⟩, hog⟩

end sim

/-! ## The check -/

/-- `f₂` is `f₁` with the identities, redundant masks and folds it lost substituted by their aliases (hop A) and the dead
    statements removed (hop B).
    `record` is the compiler's claims for `f₁`, which the check does not trust. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (record : Hint) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  let R := deriveHint f₁ record
  hPre f₁ && hintOk f₁ R && aliasWf f₁ R L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {record : Hint} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals record f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  simp only [checkFunc, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hP, hok⟩, hW⟩, hA⟩ := h
  exact FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg) (aliasSim hP (wf_of_aliasWf hP hW) hok c I hcf)

/-- Why an entry of `L` is refused (a diagnostic): the statement `v = ...` that defines it, and for an alias `x` that is a value,
    what the claims say of `x` there and how `x` is defined; for an immediate, the constant. -/
def whyEntry (f : HFunc) (R : Hint) (L : List (Nat × Operand)) : Option String :=
  (L.find? fun p => !entryOk f R L p.1 p.2).bind fun (v, t) =>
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
  let L := aliases f₁ f₂
  let R := deriveHint f₁ record
  if !hPre f₁ then some "the input fails hPre"
  else if !hintOk f₁ R then some "the claims about the values' intervals are not inductive"
  else if !aliasWf f₁ R L then
    some ("a value the output lost is not an identity or a redundant mask of a value in scope, nor a fold of immediates: " ++
      (whyEntry f₁ R L).getD "")
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its aliases substituted.  `recs` has the
    compiler's claims of the functions it names. -/
def secCheckUpdate (S' : HSection) (recs : List (String × Hint)) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) ||
        checkFunc S'.module.structs S'.module.globals ((recs.lookup f.name).getD []) f f'

def checkUpdate (h' : H.Object) (recs : List (String × Hint)) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init recs init && secCheckUpdate h'.runtime recs runtime

/-- The section `S'`, with the functions `pre` put back, is refined by `S'` for the calls whose execution environment satisfies
    `Q`, when the calldata of those calls fits and `secCheckUpdate` accepts `pre`. -/
theorem secCheckUpdate_soundIf {Q : ExecutionEnv → Prop} (hQ : ∀ I, Q I → CalldataFits I) {S' : HSection}
    {recs : List (String × Hint)} {pre : List HFunc} (h : secCheckUpdate S' recs pre = true) :
    H.SecRefinesIf Q (S'.update pre) S' := by
  refine secRefinesIfH_of_funcSim_conv (R := fun I _ => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ _ => ()) (fun _ _ _ => rfl)
    (fun I _ out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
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
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI) _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions
    of the frame, when `checkUpdate` accepts them. -/
theorem checkUpdate_soundIf (rc ic : ByteArray) {h' : H.Object} {recs : List (String × Hint)}
    {init runtime : List HFunc} (he : checkUpdate h' recs init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefinesIf.of_secs (secCheckUpdate_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdate_soundIf (fun _ hI => hI.1) he.2)

end Fe.Sonatina.Stage3.Place.KbAlias
