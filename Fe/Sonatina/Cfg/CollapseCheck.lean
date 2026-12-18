import Fe.Sonatina.Cfg.TunnelCheck
import Fe.Sonatina.H.Skel

/-!
# Lightweight branch-collapse checker definitions

Pure executable definitions for `Collapse.checkFunc` and `Collapse.whyFunc`, with no dependency
on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.Collapse

open Fe.Sonatina Fe.Sonatina.H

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

def agreeAtM (B : Steps.NatMap HBlock) (q last x : Nat) : Bool :=
  match B.find? x with
  | some bx => phisAgree q last bx.phis bx.phis
  | none => false

def reachesM (B : Steps.NatMap HBlock) (n q d x : Nat) : Bool :=
  match chaseEndM B x n q d with
  | some last => last == q || agreeAtM B q last x
  | none => false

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


/-! ## Collapsing branches whose condition or keys are defined in a dominating block -/

/-- The operand is an immediate, or a value declared at a value type whose definition dominates the end of block `b`. -/
def domOpM (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty) (b : HBlock) : Operand → Bool
  | .imm _ _ => true
  | .var v =>
    match tys.find? v with
    | some ty => Ty.value ty && Steps.useOk D T b.id b.body.length (.var v)
    | none => false

/-- `termOkM`, also accepting operands accepted by `domOpM` (under `hPreWith g.skel T`). -/
def termOkDomM (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (B : Steps.NatMap HBlock) (n : Nat) (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br cnd nz z), .base (.jump x) =>
      (localOp b cnd || domOpM D T tys b cnd) && reachesM B n b.id nz x && reachesM B n b.id z x
    | .base (.brTable s (some d₀) cases), .base (.jump x) =>
      (localOp b s || domOpM D T tys b s) && reachesM B n b.id d₀ x &&
        cases.all fun k => (localOp b k.1 || domOpM D T tys b k.1) && reachesM B n b.id k.2 x
    | _, _ => false

/-- `c` is `g` with some branches whose targets reach one block made jumps to it, allowing dominating value-typed
    conditions/keys under `hPreWith g.skel T`. -/
def checkFuncDomWith (T : Steps.DomTree) (g c : HFunc) : Bool :=
  let sk := g.skel
  let D := Steps.defsOf sk
  let tys := g.tyMap
  let B := Steps.NatMap.ofListBy (·.id) g.blocks
  let n := g.blocks.length
  hPreWith sk T &&
    c.name == g.name && decide (c.params = g.params) && c.blocks.length == n &&
    (c.blocks.zip g.blocks).all fun p =>
      p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.body = p.2.body) &&
        termOkDomM D T tys B n p.2 p.1.term

/-- `checkFuncDomWith` using `g.dom`. -/
def checkFuncDom (g c : HFunc) : Bool :=
  checkFuncDomWith g.dom g c

end Fe.Sonatina.Cfg.Collapse
