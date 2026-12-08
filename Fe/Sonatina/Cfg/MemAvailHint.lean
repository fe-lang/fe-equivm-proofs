import Fe.Sonatina.Cfg.MemAvail
import Fe.Sonatina.Cfg.RangeHint

/-!
# The facts at the entry of a block: the checker's hint (`s3/loops`, `load_store`, tier B)

`MemAvail.scanBody` takes the facts a block starts with: tier A's were none, tier B's are the facts claimed for its entry:
an `Entry` gives each block the facts (`MemAvail.Fact`) that hold at its entry, after its phis.  `hintOk` checks the claims are
inductive, as `RangeH.hintOk` does for intervals: the entry block claims nothing, every fact claimed at a block is a fact at the
end of each reachable predecessor (`exitOf`: the claims at the predecessor's entry, run through its statements by `tr`, so a call or
a write the analysis cannot read has killed them), and its root and its value are in scope at the entry of the block and no phi of
the block (a phi is rebound on entering, a statement of the block is defined after the entry).  Tier A is the empty hint.

`availHint` is how the checker finds the claims (`entryCandidate`, then `entryFix`): it is not trusted, only its result is checked by
`hintOk`.  Each block starts with the facts every predecessor earlier in the reverse postorder has at its end (a back edge is
ignored), and passes in that order then delete the facts some predecessor does not have until none is left to delete.
-/

namespace Fe.Sonatina.Cfg.MemAvail

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Cfg.RangeH (predsOf rpo)

/-- The facts claimed at the entry of each block, after its phis. -/
abbrev Entry := List (Nat × List Fact)

def Entry.get (R : Entry) (b : Nat) : List Fact := (R.lookup b).getD []

/-- The facts at the end of a block that claims `R` at its entry. -/
def exitOf (structs : List (String × List Ty)) (f : HFunc) (R : Entry) (blk : HBlock) : List Fact :=
  blk.body.foldl (tr structs f) (R.get blk.id)

/-- A value is in scope at the entry of `blk` and is no phi of it: a parameter, or defined by a statement of a strict
    dominator. -/
def inScopeAt (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (x : Nat) : Bool :=
  Steps.useOk D T blk.id 0 (.var x) && !(blk.phis.any (·.dst == x))

/-- The fact's root and value are in scope at the entry of `blk`. -/
def Fact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : Fact) : Bool :=
  inScopeAt D T blk φ.root && match φ.val with
    | .var x => inScopeAt D T blk x
    | .imm .. => true

/-- The facts at the end of a predecessor that `blk` can claim at its entry. -/
def edgeFacts (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (F : List Fact) : List Fact :=
  F.filter (·.entryOk D T blk)

/-- The claims are inductive: the entry block claims nothing, and each block's claims are in scope at its entry and facts at the
    end of each reachable predecessor. -/
def hintOk (structs : List (String × List Ty)) (f : HFunc) (R : Entry) : Bool :=
  let D := Steps.defsOf f.skel
  let T := f.dom
  f.blocks.all fun blk =>
    ((f.blocks.head?.map (·.id)) != some blk.id || (R.get blk.id).isEmpty) &&
    (R.get blk.id).all (·.entryOk D T blk) &&
    (predsOf f blk.id).all fun p =>
      (T.reach.find? p.id).isNone || (R.get blk.id).all (exitOf structs f R p).contains

theorem hintOk_entry {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (h : hintOk structs f R = true)
    {e : HBlock} (he : f.blocks.head? = some e) : R.get e.id = [] := by
  have hm : e ∈ f.blocks := List.mem_of_mem_head? he
  have := (List.all_eq_true.mp h) e hm
  simp only [Bool.and_eq_true, he, Option.map_some, bne_self_eq_false, Bool.false_or] at this
  exact List.isEmpty_iff.mp this.1.1

theorem hintOk_scope {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (h : hintOk structs f R = true)
    {blk : HBlock} (hb : blk ∈ f.blocks) : ∀ φ ∈ R.get blk.id, φ.entryOk (Steps.defsOf f.skel) f.dom blk = true := fun φ hφ => by
  have := (List.all_eq_true.mp h) blk hb
  simp only [Bool.and_eq_true] at this
  exact List.all_eq_true.mp this.1.2 φ hφ

theorem hintOk_pred {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (h : hintOk structs f R = true)
    {blk p : HBlock} (hb : blk ∈ f.blocks) (hp : p ∈ predsOf f blk.id) (hr : (f.dom.reach.find? p.id).isSome = true) :
    ∀ φ ∈ R.get blk.id, φ ∈ exitOf structs f R p := fun φ hφ => by
  have := (List.all_eq_true.mp h) blk hb
  simp only [Bool.and_eq_true] at this
  have h2 := (List.all_eq_true.mp this.2) p hp
  simp only [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have hn : f.dom.reach.find? p.id = none := Option.isNone_iff_eq_none.mp h2
    rw [hn] at hr
    simp at hr
  · simpa using List.all_eq_true.mp h2 φ hφ

/-! ## Finding the claims -/

/-- The claims from the facts at the end of the predecessors that come earlier in the order (a back edge is ignored); the entry
    block claims nothing.  With the facts at the end of each block that results. -/
def entryCandidate (structs : List (String × List Ty)) (f : HFunc) : Entry × List (Nat × List Fact) :=
  let D := Steps.defsOf f.skel
  let T := f.dom
  let order := rpo f
  let pos (b : Nat) : Nat := order.idxOf b
  order.foldl (fun (st : Entry × List (Nat × List Fact)) b => match f.block? b with
    | none => st
    | some blk =>
      let (R, X) := st
      let facts : List Fact :=
        if f.blocks.head?.map (·.id) == some b then []
        else
          match ((predsOf f b).filter fun p => pos p.id < pos b).map
              (fun p => edgeFacts D T blk ((X.lookup p.id).getD [])) with
          | [] => []
          | g :: gs => gs.foldl (fun acc h => acc.filter h.contains) g
      let R' := (b, facts) :: R
      (R', (b, exitOf structs f R' blk) :: X)) ([], [])

/-- One pass over the blocks in the order: each block drops the facts some reachable predecessor lacks, at the end of the
    predecessor as it is by then; a block that lost a fact has its end facts found again. -/
def entryPass (structs : List (String × List Ty)) (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (order : List Nat)
    (st : Entry × List (Nat × List Fact) × Bool) : Entry × List (Nat × List Fact) × Bool :=
  order.foldl (fun (st : Entry × List (Nat × List Fact) × Bool) b => match f.block? b with
    | none => st
    | some blk =>
      let (R, X, _) := st
      let gs := ((predsOf f b).filter fun q => (T.reach.find? q.id).isSome).map fun q =>
        edgeFacts D T blk ((X.lookup q.id).getD [])
      let old := R.get b
      let new := old.filter fun φ => gs.all (·.contains φ)
      if new.length == old.length then st
      else
        let R' := R.map fun p => if p.1 == b then (b, new) else p
        (R', (b, exitOf structs f R' blk) :: X.filter (·.1 != b), true)) st

/-- Passes until none deletes a fact (at most `n`). -/
def entryFix (structs : List (String × List Ty)) (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (order : List Nat) :
    Nat → Entry → List (Nat × List Fact) → Entry
  | 0, R, _ => R
  | n + 1, R, X =>
    let (R', X', ch) := entryPass structs f D T order (R, X, false)
    if ch then entryFix structs f D T order n R' X' else R'

/-- The checker's claims for the entry of each block of `f` (untrusted: `hintOk` checks them). -/
def availHint (structs : List (String × List Ty)) (f : HFunc) : Entry :=
  let (R, X) := entryCandidate structs f
  entryFix structs f (Steps.defsOf f.skel) f.dom (rpo f) (f.blocks.length + 2) R X

/-! ## The forwardable loads from the claims -/

/-- The forwardable loads of a function that `rm` names, with the field values `X` proposes: each block from the facts claimed
    at its entry. -/
def fwdOf (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (R : Entry) (rm : Nat → Bool) :
    List (Nat × Operand) :=
  f.blocks.flatMap fun b => scanBody structs f X rm (R.get b.id) b.body

end Fe.Sonatina.Cfg.MemAvail
