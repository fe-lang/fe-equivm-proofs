import Fe.Sonatina.Cfg.Syntax

/-!
# Lightweight tunnel check definitions

Pure executable definitions for `checkTunnel` and `checkTunnelH`, with no dependency on
`H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type}

/-- What the check reads of a pair of functions: the input's and the output's blocks by id, and the
    fuel for following empty blocks. -/
structure TCtx (Blk : Type) where
  B : Steps.NatMap Blk
  B' : Steps.NatMap Blk
  fuel : Nat

def TCtx.of (Y : Syn F B S T) (f f' : F) : TCtx B :=
  ⟨.ofListBy Y.bid (Y.blocks f), .ofListBy Y.bid (Y.blocks f'), (Y.blocks f).length⟩

/-- The destinations and types of two lists of phis are the same, in order. -/
def phisAligned : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => p'.dst == p.dst && decide (p'.ty = p.ty) && phisAligned ps' ps
  | _, _ => false

/-- Phi by phi, the first takes from the block `q` the operand the second takes from `last`. -/
def phisAgree (q last : Nat) : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => decide (Steps.inc p' q = Steps.inc p last) && phisAgree q last ps' ps
  | _, _ => false

namespace TCtx

variable (Y : Syn F B S T) (X : TCtx B)

/-- The output has a block of this id. -/
def kept (n : Nat) : Bool := (X.B'.find? n).isSome

/-- `r` is a block of the input that the output lacks, with no phi and no statement, that jumps to
    `d`. -/
def tunnel (r : Nat) : Option Nat :=
  if X.kept r then none
  else match X.B.find? r with
    | some rb =>
      if (Y.phis rb).isEmpty && (Y.body rb).isEmpty then
        match Y.succs (Y.term rb) with
        | [d] => if Y.jumpTo (Y.term rb) (· == d) then some d else none
        | _ => none
      else none
    | none => none

/-- From the block `q`, the target `d` of one of its slots in the input, through the empty blocks
    the output lacks, to the first block it has, `t`, and the block the input enters it from. -/
def chase : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | n + 1, q, d => if X.kept d then some (d, q) else (X.tunnel Y d).bind fun d₂ => chase n d d₂

/-- On the edge into `t` from the block `q` in the output, which is from `last` in the input, the
    phis of `t` take the same operands. -/
def edgeOk (q last t : Nat) : Bool :=
  match X.B'.find? t, X.B.find? t with
  | some tb', some tb => phisAgree q last (Y.phis tb') (Y.phis tb)
  | _, _ => false

/-- An output slot of the block `q` targeting `d'` where the input's targets `d`. -/
def tgt (q d' d : Nat) : Bool :=
  match X.chase Y X.fuel q d with
  | some (t, last) => t == d' && X.edgeOk Y q last t
  | none => false

/-- An output block: an input block's, with its statements and phis' destinations and types, and its
    terminator the input's slot by slot. -/
def blockOk [DecidableEq S] (b' : B) : Bool :=
  match X.B.find? (Y.bid b') with
  | some b => decide (Y.body b' = Y.body b) && phisAligned (Y.phis b') (Y.phis b) &&
    Y.termRel (X.tgt Y (Y.bid b')) (Y.term b') (Y.term b)
  | none => false

end TCtx

/-- The check of the removal of empty blocks from `f` to `f'`. -/
def checkTunnel (Y : Syn F B S T) [DecidableEq S] (f f' : F) : Bool :=
  let X := TCtx.of Y f f'
  Y.name f' == Y.name f && decide (Y.params f' = Y.params f) &&
    (match (Y.blocks f).head?, (Y.blocks f').head? with
      | some e, some e' => Y.bid e == Y.bid e'
      | _, _ => false) &&
    (Y.blocks f').all (X.blockOk Y)

theorem phisAligned_dsts :
    ∀ {ps' ps : List Phi}, phisAligned ps' ps = true →
      ps'.map (fun phi => (phi.dst, phi.ty)) = ps.map (fun phi => (phi.dst, phi.ty))
  | [], [], _ => rfl
  | p' :: ps', p :: ps, h => by
    simp only [phisAligned, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1.1, h.1.2, phisAligned_dsts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [phisAligned] at h

theorem phisAligned_length :
    ∀ {ps' ps : List Phi}, phisAligned ps' ps = true → ps'.length = ps.length := fun h => by
  simpa using congrArg List.length (phisAligned_dsts h)

/-- H's removal of empty blocks: the generic check at H's syntax. -/
def checkTunnelH (f f' : H.HFunc) : Bool := checkTunnel hSyn f f'

end Fe.Sonatina.Cfg
