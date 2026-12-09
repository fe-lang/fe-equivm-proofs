import Fe.Sonatina.Cfg.Tunnel
import Fe.Sonatina.Cfg.DefinedH

/-!
# A branch whose targets are one block is a jump (`s3/adce3`)

`CfgCleanup` and `AdceSolver::run_dce` retarget the edges into the blocks they remove, and `rewrite_edges_to_block`
makes a `br` or `br_table` a `jump` when every target has become the same block (`adce.rs` `modify_branch`
to `replace_succ_allow_existing_pred`; review 68 §3B).  `Cfg/Tunnel.lean` does not accept that: its terminator
relation is slot by slot.  `checkFunc g c` is the check of the collapse alone: `c` is `g` with some terminators
replaced by a `jump`, and nothing else (the same name, parameters, block ids, phis and statements).  A terminator
of `c` is `g`'s or `jump x` for the `x` that

* `br cnd nz z`: both targets reach, and
* `br_table s (some d₀) cases`: the default and every case's target reach,

where a target `d` of the block `q` **reaches** `x` if `d = x`, or `d` is a block of `g` with no phi and no
statement that jumps to a block that reaches `x` (a chain of empty blocks, `Collapse.chaseEnd`), and, when the
chain has a block, `x`'s phis take the same operand from `q` as from the last block of the chain
(`phisAgree`: `x` is entered from `q` in `c` and from that block in `g`).

**What the input must do.**  `g` evaluates the condition, or the scrutinee and every case key, and `c` does not,
so none may be stuck there: each is an immediate, or a value the block itself defines once (a phi or a
statement, `Collapse.localOp`) at a value type.  The block's run binds it to a value that fits its declared
type (`bindVals`), which is a scalar, so H's `br` and `br_table` go to a target whatever the value is.  A
condition defined elsewhere (a parameter, a dominating block) is refused: it would need `hPre`'s definedness,
and every collapsed branch of corpus v18 (55 of 55) has an immediate or a local operand.

**The phis.**  A target that is `x` itself needs no check: `x` is entered from `q` in both.  A target that
reaches `x` through empty blocks makes `g` enter `x` from the last of them and `c` from `q`, so `x`'s phis must
take the same operand from both (`phisAgree q last`): `x` has no phi, or `q` is a predecessor of `x` as well,
with the same operand as the empty block gives.  This is what the compiler does too: `modify_branch`
(`adce.rs`, review 68 §3B) retargets an edge into a dead block to its nearest living post-dominator `p` only
if `p` has no phi left (`safe_no_phi`) or the block already branches to `p` (`safe_succ`), and `rewrite_edges_to_block`
then makes the branch a `jump` when every target is `p`; otherwise it falls back to `remove_succ`
(`cfg_edit.rs`, review 67 §3), which deletes the edge, may change the terminator's kind and arity and
simplifies trivial phis.  `remove_succ` is not checked (it occurs 0 times in corpus v18 at `-O0`, review 68);
a collapse that needs a phi of `x` to gain an entry for `q` is refused.

The relation is `Rel.eq` (`Collapse.collapse_funcSim`): equal environments, states and outcomes.
-/

namespace Fe.Sonatina.Cfg.Collapse

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The values a block defines, with their declared types: its phis', then its statements'. -/
def defs (b : HBlock) : List (Nat × Ty) :=
  b.phis.map (fun φ => (φ.dst, φ.ty)) ++ b.body.flatMap (·.dsts)

/-- The operand is an immediate, or a value the block defines exactly once, at a value type. -/
def localOp (b : HBlock) : Operand → Bool
  | .imm _ _ => true
  | .var v => match (defs b).filter (·.1 == v) with
    | [d] => Ty.value d.2
    | _ => false

/-- From the block `last`, which jumped to `d`: the empty blocks of `g` (no phi, no statement, a `jump`) from
    `d` to `x`; the block that jumps to `x`. -/
def chaseEnd (g : HFunc) (x : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, last, d =>
    if d == x then some last
    else match g.block? d with
      | some r =>
        if r.phis.isEmpty && r.body.isEmpty then
          match r.term with
          | .base (.jump d₂) => chaseEnd g x n d d₂
          | _ => none
        else none
      | none => none

/-- `x`'s phis take the same operands from `q` and from `last`. -/
def agreeAt (g : HFunc) (q last x : Nat) : Bool :=
  match g.block? x with
  | some bx => phisAgree q last bx.phis bx.phis
  | none => false

/-- The target `d` of a slot of the block `q` reaches `x`. -/
def reaches (g : HFunc) (q d x : Nat) : Bool :=
  match chaseEnd g x g.blocks.length q d with
  | some last => last == q || agreeAt g q last x
  | none => false

/-- The terminator `t'` of the output's block is the input block `b`'s, or the `jump` it collapses to. -/
def termOk (g : HFunc) (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br cnd nz z), .base (.jump x) =>
      localOp b cnd && reaches g b.id nz x && reaches g b.id z x
    | .base (.brTable s (some d₀) cases), .base (.jump x) =>
      localOp b s && reaches g b.id d₀ x && cases.all fun k => localOp b k.1 && reaches g b.id k.2 x
    | _, _ => false

def blockOk (g : HFunc) (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termOk g b b'.term

/-- `chaseEnd` backed by a precomputed block map `B`. -/
def chaseEndM (B : Steps.NatMap HBlock) (x : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, last, d =>
    if d == x then some last
    else match B.find? d with
      | some r =>
        if r.phis.isEmpty && r.body.isEmpty then
          match r.term with
          | .base (.jump d₂) => chaseEndM B x n d d₂
          | _ => none
        else none
      | none => none

/-- `agreeAt` backed by a precomputed block map `B`. -/
def agreeAtM (B : Steps.NatMap HBlock) (q last x : Nat) : Bool :=
  match B.find? x with
  | some bx => phisAgree q last bx.phis bx.phis
  | none => false

/-- `reaches` backed by a precomputed block map `B` and block count `n`. -/
def reachesM (B : Steps.NatMap HBlock) (n q d x : Nat) : Bool :=
  match chaseEndM B x n q d with
  | some last => last == q || agreeAtM B q last x
  | none => false

/-- `termOk` backed by a precomputed block map `B` and block count `n`. -/
def termOkM (B : Steps.NatMap HBlock) (n : Nat) (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br cnd nz z), .base (.jump x) =>
      localOp b cnd && reachesM B n b.id nz x && reachesM B n b.id z x
    | .base (.brTable s (some d₀) cases), .base (.jump x) =>
      localOp b s && reachesM B n b.id d₀ x && cases.all fun k => localOp b k.1 && reachesM B n b.id k.2 x
    | _, _ => false

theorem chaseEndM_eq (g : HFunc) (x : Nat) :
    ∀ (n last d : Nat), chaseEndM (Steps.NatMap.ofListBy (·.id) g.blocks) x n last d = chaseEnd g x n last d
  | 0, _, _ => rfl
  | n + 1, last, d => by
    unfold chaseEndM chaseEnd
    cases hdx : (d == x) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Steps.NatMap.find?_ofListBy]
      show (match g.block? d with
        | some r =>
          if r.phis.isEmpty && r.body.isEmpty then
            match r.term with
            | .base (.jump d₂) => chaseEndM (Steps.NatMap.ofListBy (·.id) g.blocks) x n d d₂
            | _ => none
          else none
        | none => none) = _
      cases g.block? d with
      | none => rfl
      | some r =>
        dsimp only
        cases hr : (r.phis.isEmpty && r.body.isEmpty) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases r.term with
          | base t => cases t <;> try rfl
                      exact chaseEndM_eq g x n d _
          | _ => rfl

theorem termOkM_eq (g : HFunc) (b : HBlock) (t' : HTerm) :
    termOkM (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b t' = termOk g b t' := by
  have hre : ∀ q d x, reachesM (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length q d x = reaches g q d x := by
    intro q d x
    unfold reachesM reaches agreeAtM agreeAt
    rw [chaseEndM_eq, Steps.NatMap.find?_ofListBy]; rfl
  unfold termOkM termOk
  cases b.term <;> cases t' <;> simp [hre]

/-- `c` is `g` with some branches whose targets are one block made jumps to it. -/
def checkFunc (g c : HFunc) : Bool :=
  let B := Steps.NatMap.ofListBy (·.id) g.blocks
  let n := g.blocks.length
  c.name == g.name && decide (c.params = g.params) && c.blocks.length == n &&
    (c.blocks.zip g.blocks).all fun p =>
      p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.body = p.2.body) && termOkM B n p.2 p.1.term

/-- Why a branch of the block `b` is not collapsed to `jump x`: its operands, its targets, or `x`'s phis. -/
def whyBranch (g : HFunc) (b : HBlock) (x : Nat) : String :=
  let slots : List Nat := match b.term with
    | .base (.br _ nz z) => [nz, z]
    | .base (.brTable _ d cs) => d.toList ++ cs.map (·.2)
    | _ => []
  let ops : List Operand := match b.term with
    | .base (.br c _ _) => [c]
    | .base (.brTable s _ cs) => s :: cs.map (·.1)
    | _ => []
  if (match b.term with | .base (.brTable _ none _) => true | _ => false) then
    "a br_table with no default can be stuck: it is not a branch to one block"
  else if !(ops.all (localOp b)) then
    "the branch's condition or keys are not immediates or values the block defines once at a value type"
  else if slots.any fun d => (chaseEnd g x g.blocks.length b.id d).isNone then
    s!"a target does not reach block{x} through empty blocks"
  else s!"the phis of block{x} take other operands from the block than from the empty block the input enters it from"

/-- Why `checkFunc` refuses the pair, if it does. -/
def whyFunc (g c : HFunc) : Option String :=
  if c.name != g.name then some "the name differs"
  else if !decide (c.params = g.params) then some "the parameters differ"
  else if c.blocks.length != g.blocks.length then some "the block lists differ in length"
  else (c.blocks.zip g.blocks).findSome? fun p =>
    if p.1.id != p.2.id then some s!"block {p.2.id}: the ids differ"
    else if !decide (p.1.phis = p.2.phis) then some s!"block {p.2.id}: the phis differ"
    else if !decide (p.1.body = p.2.body) then some s!"block {p.2.id}: the statements differ"
    else if termOk g p.2 p.1.term then none
    else match p.2.term, p.1.term with
      | .base (.br ..), .base (.jump x) | .base (.brTable ..), .base (.jump x) =>
        some s!"block {p.2.id}: {whyBranch g p.2 x}"
      | _, _ => some s!"block {p.2.id}: the terminator differs and is not a collapse"

/-! ## What an accepted pair is -/

structure Spec (g c : HFunc) : Prop where
  params : c.params = g.params
  blocks : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
    termOk g b b'.term = true) c.blocks g.blocks

theorem checkFunc_spec {g c : HFunc} (h : checkFunc g c = true) : Spec g c := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hparams⟩, hlen⟩, hall⟩ := h
  refine ⟨hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, termOkM_eq] at hb
  obtain ⟨⟨⟨hid, hphis⟩, hbody⟩, hterm⟩ := hb
  exact ⟨hid, hphis, hbody, hterm⟩

theorem blocks_find {g : HFunc} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk g b b'.term = true) l' l → ∀ {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOk g b b'.term = true
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr.2⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {g : HFunc} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk g b b'.term = true) l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

end Fe.Sonatina.Cfg.Collapse
