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

`availHint` is how the checker finds the claims (`entryCandidate`, then `entryPrune`): it is not trusted, only its result is checked by
`hintOk`.  Each block starts with the facts every predecessor earlier in the reverse postorder has at its end (a back edge is
ignored), and `entryPrune` then deletes the facts some predecessor does not have until none is left to delete.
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
def inScopeAt (D : Steps.NatMap Steps.Def) (f : HFunc) (blk : HBlock) (x : Nat) : Bool :=
  Steps.useOk D f.dom blk.id 0 (.var x) && !(blk.phis.any (·.dst == x))

/-- The fact's root and value are in scope at the entry of `blk`. -/
def Fact.entryOk (D : Steps.NatMap Steps.Def) (f : HFunc) (blk : HBlock) (φ : Fact) : Bool :=
  inScopeAt D f blk φ.root && match φ.val with
    | .var x => inScopeAt D f blk x
    | .imm .. => true

/-- The facts at the end of a predecessor that `blk` can claim at its entry. -/
def edgeFacts (D : Steps.NatMap Steps.Def) (f : HFunc) (blk : HBlock) (F : List Fact) : List Fact :=
  F.filter (·.entryOk D f blk)

/-- The claims are inductive: the entry block claims nothing, and each block's claims are in scope at its entry and facts at the
    end of each reachable predecessor. -/
def hintOk (structs : List (String × List Ty)) (f : HFunc) (R : Entry) : Bool :=
  let D := Steps.defsOf f.skel
  f.blocks.all fun blk =>
    ((f.blocks.head?.map (·.id)) != some blk.id || (R.get blk.id).isEmpty) &&
    (R.get blk.id).all (·.entryOk D f blk) &&
    (predsOf f blk.id).all fun p =>
      (f.dom.reach.find? p.id).isNone || (R.get blk.id).all (exitOf structs f R p).contains

theorem hintOk_entry {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (h : hintOk structs f R = true)
    {e : HBlock} (he : f.blocks.head? = some e) : R.get e.id = [] := by
  have hm : e ∈ f.blocks := List.mem_of_mem_head? he
  have := (List.all_eq_true.mp h) e hm
  simp only [Bool.and_eq_true, he, Option.map_some, bne_self_eq_false, Bool.false_or] at this
  exact List.isEmpty_iff.mp this.1.1

theorem hintOk_scope {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (h : hintOk structs f R = true)
    {blk : HBlock} (hb : blk ∈ f.blocks) : ∀ φ ∈ R.get blk.id, φ.entryOk (Steps.defsOf f.skel) f blk = true := fun φ hφ => by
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

/-- The facts at the end of each block. -/
def exitsOf (structs : List (String × List Ty)) (f : HFunc) (R : Entry) : List (Nat × List Fact) :=
  f.blocks.map fun blk => (blk.id, exitOf structs f R blk)

/-- The claims from the facts at the end of the predecessors that come earlier in the order (a back edge is ignored); the entry
    block claims nothing. -/
def entryCandidate (structs : List (String × List Ty)) (f : HFunc) : Entry :=
  let D := Steps.defsOf f.skel
  let order := rpo f
  let pos (b : Nat) : Nat := order.idxOf b
  (order.foldl (fun (st : Entry × List (Nat × List Fact)) b => match f.block? b with
    | none => st
    | some blk =>
      let (R, X) := st
      let facts : List Fact :=
        if f.blocks.head?.map (·.id) == some b then []
        else
          match ((predsOf f b).filter fun p => pos p.id < pos b).map
              (fun p => edgeFacts D f blk ((X.lookup p.id).getD [])) with
          | [] => []
          | g :: gs => gs.foldl (fun acc h => acc.filter h.contains) g
      let R' := (b, facts) :: R
      (R', (b, exitOf structs f R' blk) :: X)) ([], [])).1

/-- Delete the facts some reachable predecessor lacks, until none is left to delete (at most `n` rounds). -/
def entryPrune (structs : List (String × List Ty)) (f : HFunc) : Nat → Entry → Entry
  | 0, R => R
  | n + 1, R =>
    let D := Steps.defsOf f.skel
    let X := exitsOf structs f R
    let R' := R.map fun (b, facts) => match f.block? b with
      | none => (b, [])
      | some blk =>
        let gs := ((predsOf f b).filter fun q => (f.dom.reach.find? q.id).isSome).map fun q =>
          edgeFacts D f blk ((X.lookup q.id).getD [])
        (b, facts.filter fun φ => gs.all (·.contains φ))
    if R' == R then R else entryPrune structs f n R'

/-- The checker's claims for the entry of each block of `f` (untrusted: `hintOk` checks them). -/
def availHint (structs : List (String × List Ty)) (f : HFunc) : Entry :=
  entryPrune structs f (f.blocks.length + 2) (entryCandidate structs f)

/-! ## The forwardable loads from the claims -/

/-- The forwardable loads of a function that `rm` names: each block from the facts claimed at its entry. -/
def fwdOfE (structs : List (String × List Ty)) (f : HFunc) (R : Entry) (rm : Nat → Bool) : List (Nat × Operand) :=
  f.blocks.flatMap fun b => scanBody structs f rm (R.get b.id) b.body

end Fe.Sonatina.Cfg.MemAvail
