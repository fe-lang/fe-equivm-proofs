import Fe.Sonatina.Cfg.Syntax
import Fe.Sonatina.Steps.NatMap

/-!
# Edge-split checker definitions

Pure syntactic edge-split checker split from `Fe/Sonatina/Cfg/EdgeSplit.lean` and
`Fe/Sonatina/Cfg/HInst.lean` so `S13Check` and `MemLeg` can run in the kernel without
importing `Cfg.Sim` / `H.Refines` / `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type}

/-- What the check reads of a pair of functions: the input's and the output's blocks by id, and
    for each block the output's terminator slots target, the one block they are slots of
    (`predsOf`). -/
structure ESCtx (Blk : Type) where
  B : Steps.NatMap Blk
  B' : Steps.NatMap Blk
  preds : Steps.NatMap (Option Nat)

/-- The entry of a target after one more slot to it, from the block `p`, given its entry before:
    `some p` if it had none or `some p`, none (several sources) otherwise. -/
def ESCtx.predNext (p : Nat) : Option (Option Nat) → Option Nat
  | none => some p
  | some (some q) => if q == p then some q else none
  | some none => none

/-- The sources of output slots `(block, target)`, by target, in one pass: a target's entry is
    `some p` if every slot to it is from the block `p`, none if slots from two blocks target it,
    and absent if no slot does (`predsOf_spec`). -/
def ESCtx.predsOf (slots : List (Nat × Nat)) : Steps.NatMap (Option Nat) :=
  slots.foldl (fun m s => m.insert s.2 (ESCtx.predNext s.1 (m.find? s.2))) .empty

/-- Build an edge-split checking context from input `f` and output `f'`. -/
def ESCtx.of (Y : Syn F B S T) (f f' : F) : ESCtx B :=
  ⟨.ofListBy Y.bid (Y.blocks f), .ofListBy Y.bid (Y.blocks f'),
    ESCtx.predsOf ((Y.blocks f').flatMap fun b => (Y.succs (Y.term b)).map (Y.bid b, ·))⟩

namespace ESCtx

variable (Y : Syn F B S T) (X : ESCtx B)

/-- An input block. -/
def orig (id : Nat) : Bool := (X.B.find? id).isSome

/-- The one block whose output slots target `n` (one or more of them): `predOf_of`. -/
def predOf (n : Nat) : Option Nat := (X.preds.find? n).getD none

/-- `n` is a new block that only jumps to the input block `t`. -/
def split (n t : Nat) : Bool :=
  !X.orig n && X.orig t && match X.B'.find? n with
    | some nb => (Y.phis nb).isEmpty && (Y.body nb).isEmpty && Y.jumpTo (Y.term nb) (· == t)
    | none => false

/-- The input block an output block stands for as a predecessor. -/
def lab (p : Nat) : Option Nat := if X.orig p then some p else X.predOf p

/-- An output slot of block `b` targeting `t'` where the input's targets `t`. -/
def tgt (b t' t : Nat) : Bool := (t' == t && X.orig t) || (X.split Y t' t && X.predOf t' == some b)

/-- An output phi against the input's: same value and type, and each operand the input's from
    the block its predecessor stands for. -/
def phiOk (p' p : Phi) : Bool :=
  p'.dst == p.dst && decide (p'.ty = p.ty) && p'.incoming.all fun (o, q') =>
    match X.lab q' with
    | some q => decide ((p.incoming.find? (·.2 == q)).map (·.1) = some o)
    | none => false

/-- Pairwise phi check for an edge-split block. -/
def phisOk : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => X.phiOk p' p && phisOk ps' ps
  | _, _ => false

/-- An output block: an input block's, or a new one. -/
def blockOk [DecidableEq S] (b' : B) : Bool :=
  match X.B.find? (Y.bid b') with
  | some b => decide (Y.body b' = Y.body b) && X.phisOk (Y.phis b') (Y.phis b) &&
    Y.termRel (X.tgt Y (Y.bid b)) (Y.term b') (Y.term b)
  | none => Y.jumpTo (Y.term b') (X.split Y (Y.bid b')) && (X.predOf (Y.bid b')).any X.orig

end ESCtx

/-- The check of an edge split of `f` to `f'`, with the stage's check `pre` of the input. -/
def checkEdgeSplit (Y : Syn F B S T) [DecidableEq S] (pre : F → Bool) (f f' : F) : Bool :=
  let X := ESCtx.of Y f f'
  Y.name f' == Y.name f && decide (Y.params f' = Y.params f) &&
    (match (Y.blocks f).head?, (Y.blocks f').head? with
      | some e, some e' => Y.bid e == Y.bid e'
      | _, _ => false) &&
    pre f && (Y.blocks f').all (X.blockOk Y)

/-- H's edge-split check: the generic check at H's syntax, which has no collapse
    (`termRelH`), and nothing to check of the input alone. -/
def checkEdgeSplitH (f f' : H.HFunc) : Bool := checkEdgeSplit hSyn (fun _ => true) f f'

end Fe.Sonatina.Cfg
