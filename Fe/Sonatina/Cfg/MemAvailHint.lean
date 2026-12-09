import Fe.Sonatina.Cfg.MemAvail
import Fe.Sonatina.Cfg.EntryHint

/-!
# The facts at the entry of a block: the checker's hint (`s3/loops`, `load_store`, tier B)

`MemAvail.scanBody` takes the facts a block starts with: tier A's were none, tier B's are the facts claimed for its entry:
an `Entry` gives each block the facts (`MemAvail.Fact`) that hold at its entry, after its phis.  `hintOk` checks the claims are
inductive (`EntryHint.hintOk`): the entry block claims nothing, every fact claimed at a block is a fact at the end of each
reachable predecessor (`EntryHint.exitOf`: the claims at the predecessor's entry, run through its statements by `tr`, so a call or
a write the analysis cannot read has killed them), and its root and its value are in scope at the entry of the block and no phi of
the block (a phi is rebound on entering, a statement of the block is defined after the entry).  Tier A is the empty hint.

`availHint` is how the checker finds the claims (`EntryHint.hint`: passes in reverse postorder recompute each block's claims from
its predecessors' ends until they settle, so a loop header keeps a fact its back edge gives back): it is not trusted, only its
result is checked by `hintOk`.
-/

namespace Fe.Sonatina.Cfg.MemAvail

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- A value is in scope at the entry of `blk` and is no phi of it: a parameter, or defined by a statement of a strict
    dominator. -/
def inScopeAt (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (x : Nat) : Bool :=
  Steps.useOkE D T blk.id 0 (.var x) && !(blk.phis.any (·.dst == x))

/-- The fact's root and value are in scope at the entry of `blk`. -/
def Fact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : Fact) : Bool :=
  inScopeAt D T blk φ.root && match φ.val with
    | .var x => inScopeAt D T blk x
    | .imm .. => true

/-- The facts claimed at the entry of each block, after its phis. -/
abbrev Entry := EntryHint.Entry Fact

/-- The claims are inductive (`EntryHint.hintOk`) using precomputed scope and `defMap`. -/
def hintOkM (structs : List (String × List Ty)) (f : HFunc) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) : Bool :=
  EntryHint.hintOkM (trWith (accessM structs dm)) (Fact.entryOk D T) f T.reach R

/-- The claims are inductive (`EntryHint.hintOk`): none at the entry block, each in scope at its block, and each a fact at the
    end of every reachable predecessor, back edges included. -/
def hintOk (structs : List (String × List Ty)) (f : HFunc) (R : Entry) : Bool :=
  let S := DomScope.of f
  hintOkM structs f f.defMap S.defs S.dom R

theorem hintOkM_eq (structs : List (String × List Ty)) (f : HFunc) (R : Entry) :
    hintOkM structs f f.defMap (Steps.defsOf f.skel) f.dom R =
      EntryHint.hintOk (tr structs f) (Fact.entryOk (Steps.defsOf f.skel) f.dom) f R := by
  simp only [hintOkM, trWith_accessM_eq, EntryHint.hintOkM_eq]

theorem hintOk_eq (structs : List (String × List Ty)) (f : HFunc) (R : Entry) :
    hintOk structs f R = EntryHint.hintOk (tr structs f) (Fact.entryOk (Steps.defsOf f.skel) f.dom) f R :=
  hintOkM_eq structs f R

/-- The checker's claims for the entry of each block of `f` (untrusted: `hintOk` checks them). -/
def availHint (structs : List (String × List Ty)) (f : HFunc) : Entry :=
  let S := DomScope.of f
  EntryHint.hintWith (trWith (accessM structs f.defMap)) (Fact.entryOk S.defs S.dom) f S.dom.reach

/-! ## The forwardable loads from the claims -/

/-- The forwardable loads of a function that `rm` names, with the field values `X` proposes: each block from the facts claimed
    at its entry. -/
def fwdOf (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (R : Entry) (rm : Nat → Bool) :
    List (Nat × Operand) :=
  let dm := f.defMap
  let rmM := Steps.NatMap.ofList R
  f.blocks.flatMap fun b => scanBodyM structs dm X rm ((rmM.find? b.id).getD []) b.body

end Fe.Sonatina.Cfg.MemAvail
