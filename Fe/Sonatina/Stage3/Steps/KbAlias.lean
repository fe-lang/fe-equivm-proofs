import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals

/-!
# Identities that `known_bits_simplify` removes (`s3/kb1`)

`known_bits_simplify` replaces the uses of a value `v` by an equal value `x` and removes the definition of `v`
(`change_to_alias`).  The identities a statement of H has no facts for are `v = or x 0` and `v = xor x 0` (and the same
with the immediate first): the value is `x`'s, a pointer included (`H.ptrBin` keeps the origin of `or p 0` and `xor p 0`).
`checkFunc f₁ f₂` is, as `FoldConst`'s, two hops:

* `mapFunc L f₁` (**hop A**, `aliasSim`): the uses of each `v` that `f₂` no longer defines, an identity of `f₁`, are replaced by
  its final alias.  The environments and the states are equal, so it is a refinement at `Rel.eqSub` with one
  environment.  It needs `AliasPoint`: at a point `v`'s definition dominates, `v` and its alias hold one value;
  a redefinition of the alias is impossible while `v` is in scope (`DomFacts.no_clobber_*`);
* the removal of the dead identities (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`).

`aliases f₁ f₂` infers `L`, a list `v ↦ x` of final aliases; `aliasWf` checks what the proof uses of it: each entry is an identity
statement of `f₁`, its operand is `x` or an entry of `L` with the final alias `x`, and `x` is in scope at the statement
(`useOk`).
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg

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

/-! ## The map -/

def aliasOp (L : List (Nat × Nat)) : Operand → Operand
  | .var v => match L.lookup v with
    | some x => .var x
    | none => .var v
  | o => o

def mapBlock (L : List (Nat × Nat)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ x` of `L` replaced by `x`. -/
def mapFunc (L : List (Nat × Nat)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

/-! ## The aliases of a pair -/

/-- The identities of `f₁` whose value `f₂` no longer defines, each with its operand. -/
def directs (f₁ f₂ : HFunc) : List (Nat × Nat) :=
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match identityOf s with
    | some (v, x) => if f₂.ids.contains v then none else some (v, x)
    | none => none

/-- Follow the aliases `D` from `x`, at most `n` steps. -/
def final (D : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => match D.lookup x with
    | some y => final D n y
    | none => x

def aliases (f₁ f₂ : HFunc) : List (Nat × Nat) :=
  let D := directs f₁ f₂
  D.map fun p => (p.1, final D D.length p.2)

/-- `v ↦ x` is an entry of `L` the proof can use: `v` is the identity of a statement of `f` of operand `xd`, which is `x` or has
    the final alias `x`, and both are in scope at that statement. -/
def entryOk (f : HFunc) (L : List (Nat × Nat)) (v x : Nat) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p => match identityOf p.1 with
    | some (v', xd) => v' == v && (xd == x || L.lookup xd == some x) &&
        useOk (Steps.defsOf f.skel) f.dom b.id p.2 (.var x) && useOk (Steps.defsOf f.skel) f.dom b.id p.2 (.var xd)
    | none => false

def aliasWf (f : HFunc) (L : List (Nat × Nat)) : Bool := L.all fun p => entryOk f L p.1 p.2

/-! ## What the check gives -/

theorem identityOf_dsts {s : HStmt} {v x : Nat} (h : identityOf s = some (v, x)) :
    s.dsts.map (·.1) = [v] := by
  rcases s with ⟨ds, i⟩
  unfold identityOf at h
  simp only at h
  split at h <;> simp_all

/-- An entry of `L`: the statement of `f` that defines `v` is an identity of `xd`, which is `x` or has the final alias
    `x`, and `x` and `xd` are in scope at it. -/
def Wf (f : HFunc) (L : List (Nat × Nat)) : Prop :=
  ∀ v x, L.lookup v = some x → ∃ b k blk s xd, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    identityOf s = some (v, xd) ∧ (xd = x ∨ L.lookup xd = some x) ∧ DomAt f.skel f.dom b k x ∧
    DomAt f.skel f.dom b k xd

theorem wf_of_aliasWf {f : HFunc} (hP : hPre f = true) {L : List (Nat × Nat)} (h : aliasWf f L = true) :
    Wf f L := by
  intro v x hl
  have hm := Steps.mem_of_lookup hl
  have he : entryOk f L v x = true := by
    unfold aliasWf at h
    exact List.all_eq_true.mp h (v, x) hm
  unfold entryOk at he
  obtain ⟨b, hbm, he⟩ := List.any_eq_true.mp he
  obtain ⟨⟨s, k⟩, hsk, he⟩ := List.any_eq_true.mp he
  have hs : b.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  have hb := hblock?_of_mem hP hbm
  cases hid : identityOf s with
  | none => simp [hid] at he
  | some p =>
    obtain ⟨v', xd⟩ := p
    simp only [hid, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at he
    obtain ⟨⟨⟨hv, hxd⟩, hu⟩, hu'⟩ := he
    subst hv
    refine ⟨b.id, k, b, s, xd, hb, hs, hid, ?_, ?_, ?_⟩
    · rcases hxd with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simpa using h1)
    · exact Steps.useOk_sound (hPre_ids hP) hu
    · exact Steps.useOk_sound (hPre_ids hP) hu'

/-! ## The invariant -/

section inv

variable {f : HFunc} {L : List (Nat × Nat)}

/-- At the point before statement `k` of block `b` (before the terminator for `k` the statement count): each value in
    scope that has an alias holds the value of its alias. -/
def AliasPoint (f : HFunc) (L : List (Nat × Nat)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ v x, L.lookup v = some x → DomAt f.skel f.dom b k v → ∃ val, e[v]? = some val ∧ e[x]? = some val

/-- On entering a block from `prev` (before its phis): the same for the values defined in an ancestor-or-self of `prev`. -/
def AliasBlk (f : HFunc) (L : List (Nat × Nat)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ v x, L.lookup v = some x → ∀ d, f.dom.Anc d p → DefinedIn f.skel d v →
    ∃ val, e[v]? = some val ∧ e[x]? = some val

theorem stmtAt_definedIn {F : Func} {b k v : Nat} (h : StmtAt F b k v) : DefinedIn F b v := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  exact ⟨blk, hb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩

/-- What the check says of an entry of `L`, with where `v` is defined. -/
theorem Wf.stmt (hW : Wf f L) {v x : Nat} (hl : L.lookup v = some x) :
    ∃ ba ka blk s xd, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ identityOf s = some (v, xd) ∧
      (xd = x ∨ L.lookup xd = some x) ∧ StmtAt f.skel ba ka v ∧ DomAt f.skel f.dom ba ka x ∧
      DomAt f.skel f.dom ba ka xd := by
  obtain ⟨ba, ka, blk, s, xd, hb, hs, hid, hxd, hdx, hdxd⟩ := hW v x hl
  exact ⟨ba, ka, blk, s, xd, hb, hs, hid, hxd, stmtAt_of_hblock hb hs (by simp [identityOf_dsts hid]), hdx, hdxd⟩

theorem bindVals_single {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v := by
  obtain ⟨-, h'⟩ := bindVals_cons h
  simp [H.bindVals] at h'
  exact h'.symm

/-- Entering a block: the point before its first statement. -/
theorem alias_zero (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev)
    (he : H.enter structs env prev blk = some env₁) : AliasPoint f L b 0 env₁ := by
  intro v x hl hdom
  obtain ⟨ba, ka, bk, s, xd, hbl, hs, hid, hxd, hSv, hdx, hdxd⟩ := hW.stmt hl
  have hU := uniqueDefs_of hP
  rcases (domAt_stmt hU hSv).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hvn : v ∉ blk.phis.map (·.dst) := fun hv => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
    exact hSv.not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  have hxn : x ∉ blk.phis.map (·.dst) := fun hx' =>
    no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hx') hSv hdom hdx
  obtain ⟨val, hv, hx⟩ : ∃ val, env[v]? = some val ∧ env[x]? = some val := by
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
      · exact ha p rfl v x hl ba hanc' (stmtAt_definedIn hSv)
  exact ⟨val, by rw [enter_get he v hvn]; exact hv, by rw [enter_get he x hxn]; exact hx⟩

/-- A statement of the block: from the point before it to the point after it. -/
theorem alias_succ (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v xd, identityOf s = some (v, xd) → ∃ xv, e[xd]? = some xv ∧ vals = [xv]) :
    AliasPoint f L b (k + 1) e₁ := by
  intro v x hl hdom
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨ba, ka, bk, sv, xd, hbl, hsv, hidv, hxd, hSv, hdx, hdxd⟩ := hW.stmt hl
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  by_cases hvm : v ∈ s.dsts.map (·.1)
  · have hSs : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvm
    obtain ⟨rfl, rfl⟩ := hSv.unique hU hSs
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsv' : sv = s := by rw [hs] at hsv; exact (Option.some.inj hsv).symm
    subst hsv'
    obtain ⟨xv, hxv, hvals⟩ := hid v xd hidv
    have hex : e[x]? = some xv := by
      rcases hxd with rfl | hxl
      · exact hxv
      · obtain ⟨val, h1, h2⟩ := hα xd x hxl hdxd
        rw [hxv] at h1
        cases h1
        exact h2
    have hxn : x ∉ sv.dsts.map (·.1) := fun hxm =>
      Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp hdx)
    obtain ⟨ty, hty⟩ : ∃ ty, sv.dsts = [(v, ty)] := by
      have := identityOf_dsts hidv
      cases hd : sv.dsts with
      | nil => simp [hd] at this
      | cons d ds =>
        rcases d with ⟨v', ty⟩
        simp [hd] at this
        exact ⟨ty, by rw [this.1, this.2]⟩
    rw [hty, hvals] at hbv
    have he₁ := bindVals_single hbv
    refine ⟨xv, ?_, ?_⟩
    · rw [he₁]; simp
    · rw [hframe x hxn]; exact hex
  · have hd : DomAt f.skel f.dom b k v := (domAt_succ hbs hss hdom).resolve_right hvm
    obtain ⟨val, hv, hx⟩ := hα v x hl hd
    have hxn : x ∉ s.dsts.map (·.1) := fun hxm =>
      no_clobber_stmt hU hroot hre hSv (stmtAt_of_hblock hb hs hxm) hd hdx
    exact ⟨val, by rw [hframe v hvm]; exact hv, by rw [hframe x hxn]; exact hx⟩

/-- The end of a block: the entry condition of its successors. -/
theorem alias_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv}
    (hα : AliasPoint f L b blk.body.length e) : AliasBlk f L e (some b) := by
  intro p hp v x hl d hanc hdef
  cases hp
  exact hα v x hl (domAt_end hb hanc hdef)

theorem aliasOp_agree {b k : Nat} {e : HEnv} (hα : AliasPoint f L b k e) {o : Operand}
    (hdom : ∀ u, o = .var u → DomAt f.skel f.dom b k u) : H.evalOp e (aliasOp L o) = H.evalOp e o := by
  cases o with
  | imm n m => rfl
  | var u =>
    simp only [aliasOp]
    cases hl : L.lookup u with
    | none => rfl
    | some x =>
      obtain ⟨val, hv, hx⟩ := hα u x hl (hdom u rfl)
      simp [H.evalOp, hv, hx]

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
theorem phi_agree (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b)
    (ha : AliasBlk f L env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
  intro φ hφ q hq hq2
  have hq2' : q.2 = p := (Option.some.inj hq2).symm
  cases hqo : q.1 with
  | imm n m => rfl
  | var u =>
    simp only [aliasOp]
    cases hl : L.lookup u with
    | none => rfl
    | some x =>
      obtain ⟨hpar, hr, hpr, hedge, -⟩ := hi
      have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
      have hid : blk.id = b := by simpa using List.find?_some hb
      have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
        simpa [H.HBlock.skel, hid] using hr
      obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
      have hu := hphis φ (by simpa [H.HBlock.skel] using hφ) q (by simpa [H.HBlock.skel] using hq)
        (by rw [hq2']; exact hpr)
      rw [hqo] at hu
      obtain ⟨ba, ka, bk, s, xd, hbl, hs, hidv, hxd, hSv, hdx, hdxd⟩ := hW.stmt hl
      rcases Steps.phiUseOk_sound (hPre_ids hP) hu with hpar' | ⟨d, hanc, hdef⟩
      · obtain ⟨pp, hpp, hppv⟩ := List.mem_map.mp hpar'
        exact absurd hppv (fun h => by
          exact (hSv.not_param (uniqueDefs_of hP) hpp h))
      · obtain ⟨val, hv, hx⟩ := ha p rfl u x hl d (by rw [← hq2']; exact hanc) hdef
        simp [H.evalOp, hv, hx]

/-- Entering a block, its phis aliased take the values they took. -/
theorem enter_map (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env : HEnv}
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

end inv

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Nat)}

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases hold,
    and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → AliasPoint f L b (k + l.length) e₂
  | [], k, post, e, st, o, hd, hα, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using hα⟩
  | s :: rest, k, post, e, st, o, hd, hα, h => by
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
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' fun v xd hid => hstep_identity hs' hid
      obtain ⟨hr', hend⟩ := body_map hP hW hb hr rest hd' hα₁ hrr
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
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' fun v xd hid => by
        rcases s with ⟨ds, i⟩
        simp only at hsi
        subst hsi
        simp [identityOf] at hid
      obtain ⟨hr', hend⟩ := body_map hP hW hb hr rest hd' hα₁ hrr
      refine ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

theorem block_mapFunc {id : Nat} {b' : HBlock} (h : hSyn.block? (mapFunc L f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock L b := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- What a block state of a run of `f` has: the definedness and the aliases. -/
def AInv (f : HFunc) (L : List (Nat × Nat)) (structs : List (String × List Ty)) (s : (HLang c I).BState) : Prop :=
  BlockInv f structs s.1 s.2.1 s.2.2.1 ∧ AliasBlk f L s.1 s.2.1

/-- One block of the output is one of the input, from the same state, and the next state has the invariant. -/
theorem oneBlock_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hinv : AInv (c := c) (I := I) f L c.structs s)
    (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInv (c := c) (I := I) f L c.structs t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal⟩ := hinv
  -- the part the four cases share
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → AliasPoint f L id b.body.length e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_map hP hW hb₀' hbi hal, enter_eq c I]; exact he
    have hα₀ := alias_zero hP hW hb₀' hbi hal he₀
    have hrch := hbi.reach
    obtain ⟨hbody', hend⟩ := body_map hP hW hb₀' hrch b.body (k := 0) (post := []) (by simp) hα₀ hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by
      simpa using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_inv hP hbi hone, alias_edge hb₀ hα⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

theorem execBlocks_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) :
    AInv (c := c) (I := I) f L c.structs s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_map hP hW hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_map hP hW hinv h₁).1

/-- The aliases substituted: the same behaviour, for any calls. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf f L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f := by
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
  refine ⟨og, ⟨b, env, hb, hp, execBlocks_map hP hW hr ⟨entry_inv hP hb hp', fun p hp => by cases hp⟩⟩, hog⟩

end sim

/-! ## The check -/

/-- `f₂` is `f₁` with the identities it lost substituted by their aliases (hop A) and the dead statements removed (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  hPre f₁ && aliasWf f₁ L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  simp only [checkFunc, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hW⟩, hA⟩ := h
  exact FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg) (aliasSim hP (wf_of_aliasWf hP hW) c I)

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let L := aliases f₁ f₂
  if !hPre f₁ then some "the input fails hPre"
  else if !aliasWf f₁ L then some "a value the output lost is not an identity of a value in scope"
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its identities substituted. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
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
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.KbAlias
