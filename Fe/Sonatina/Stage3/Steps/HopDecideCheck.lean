import Fe.Sonatina.Cfg.HopCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck

/-!
# Pure executable branch-knowledge definitions for `HopDecide` and `Hop.checkPairHopKb`

Split from `Fe/Sonatina/Stage3/Steps/HopDecide.lean` and `Fe/Sonatina/Stage3/Steps/Hop.lean`
so kernel leaf modules can run `Hop.checkPairHopKb` without importing `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.HopDecide

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop
open Fe.Sonatina.Stage3.Place.BranchPrune (Konst foldKPure)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp)

/-- `v = gt 0 x` or `v = lt x 0`: false, whatever `x` is. -/
def zeroCmp (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp .gt (.imm _ 0) _) => some (v, 1, 0)
  | [(v, _)], .base (.cmp .lt _ (.imm _ 0)) => some (v, 1, 0)
  | _, _ => none

/-- The constant a copy computes from the constants `K` of the copies before it: a fold, or a comparison with zero that is
    false once the constants are substituted. -/
def knownOf (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldKPure K s).or (zeroCmp (s.mapOps (aliasOp K.alias)))

/-- The constants of the copies, the last copy first. -/
def poolConsts (pool : List HStmt) : Konst :=
  pool.foldl (fun K s => (knownOf K s).toList ++ K) []

/-- What the output block's own branch says of its condition on the slot `i` it takes. -/
def pinOf (t' : HTerm) (i y : Nat) : Option Fact :=
  match t' with
  | .base (.br (.var r) _ _) => if r == y then some (if i == 0 then .nonzero else .word 0) else none
  | _ => none

/-- The variant `s` makes: `x = enum.make @E #k …`. -/
def makeOf (s : HStmt) : List (Nat × Nat) :=
  match s.inst, s.dsts with
  | .enumMake _ k _, [(x, _)] => [(x, k)]
  | _, _ => []

/-- The variants of the enum values a block's statements make, at the block's end: each statement drops the names it binds,
    then adds the one it makes. -/
def variants (body : List HStmt) : List (Nat × Nat) :=
  body.foldl (fun M s => makeOf s ++ M.filter fun e => !(s.dsts.map (·.1)).contains e.1) []

/-- The word of `y` a copy `y = enum.tag x` or `y = enum.is_variant x #j` gives, `x` of a variant `M` lists. -/
def variantOf (M : List (Nat × Nat)) (y : Nat) (s : HStmt) : Option Nat :=
  match s.inst, s.dsts with
  | .enumTag (.var x), [(y', _)] => if y' == y then (M.find? (·.1 == x)).map (·.2) else none
  | .enumIsVariant (.var x) j, [(y', _)] =>
    if y' == y then (M.find? (·.1 == x)).map fun e => if e.2 == j then 1 else 0 else none
  | _, _ => none

/-- `t` is `br r X z` with `z ≠ X` (`nz`), or `br r n X` with `n ≠ X` (not `nz`). -/
def brOn (r X : Nat) (nz : Bool) : HTerm → Bool
  | .base (.br (.var r') a b) => r' == r && if nz then a == X && b != X else b == X && a != X
  | _ => false

/-- An integer type narrower than a word: no pointer fits it (`Val.fitsIn`). -/
def narrow : Ty → Bool
  | .int n => n != 256
  | _ => false

/-- What the edges into the block `X` of `f'` say of `r`: `X` is not the entry, its phis and statements do not bind `r`, every
    declaration of `r` is of a narrow integer type, and every block that goes to `X` branches on `r` to `X` on the same side
    only. -/
def edgePin (f' : HFunc) (X r : Nat) : Option Fact :=
  match f'.blocks.head?, f'.block? X with
  | some e, some blk =>
    if e.id != X && blk.phis.all (·.dst != r) && (blk.body.flatMap (·.dsts)).all (·.1 != r) &&
        (Cfg.declsOf f').all (fun d => d.1 != r || narrow d.2) then
      let ts := (f'.blocks.filter fun b => b.term.succs.contains X).map (·.term)
      if ts.all (brOn r X true) then some .nonzero
      else if ts.all (brOn r X false) then some (.word 0) else none
    else none
  | _, _ => none

/-- Precompute incoming terminators for each block id in a single pass over `f'.blocks`. -/
def predTermsOf (f' : HFunc) : Steps.NatMap (List HTerm) :=
  f'.blocks.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.term :: (m.find? s).getD [])) m) .empty

/-- Precompute the set of variables that have any non-narrow declaration in `f'`. -/
def nonNarrowOf (f' : HFunc) : Steps.NatMap Unit :=
  (Cfg.declsOf f').foldl (fun m d => if narrow d.2 then m else m.insert d.1 ()) .empty

/-- Fast `edgePin` using precomputed `headId`, `B'`, `predTerms`, and `nonNarrow`, checking the
    incoming branch terminators first so non-pinned queries reject in O(1). -/
def edgePinFast (headId : Option Nat) (B' : Steps.NatMap HBlock)
    (predTerms : Steps.NatMap (List HTerm)) (nonNarrow : Steps.NatMap Unit) (X r : Nat) : Option Fact :=
  match headId, B'.find? X with
  | some eid, some blk =>
    if eid == X then none
    else
      let ts := (predTerms.find? X).getD []
      let f? := if ts.all (brOn r X true) then some .nonzero
        else if ts.all (brOn r X false) then some (.word 0) else none
      match f? with
      | none => none
      | some fact =>
        if (nonNarrow.find? r).isNone && blk.phis.all (·.dst != r) && (blk.body.flatMap (·.dsts)).all (·.1 != r) then
          some fact
        else none
  | _, _ => none

/-- Whether `pool` contains an `enum.tag` or `enum.is_variant` defining `y`. -/
def poolHasVariant (pool : List HStmt) (y : Nat) : Bool :=
  pool.any fun s => match s.inst, s.dsts with
    | .enumTag (.var _), [(y', _)] => y' == y
    | .enumIsVariant (.var _) _, [(y', _)] => y' == y
    | _, _ => false

/-- Precomputed per-function tables for `hopKb`, stored in a structure so Lean evaluates `HopKbCtx.of f'`
    once per function rather than re-running it on every branch query. -/
structure HopKbCtx where
  headId : Option Nat
  B' : Steps.NatMap HBlock
  predTerms : Steps.NatMap (List HTerm)
  nonNarrow : Steps.NatMap Unit

/-- Precompute the `HopKbCtx` tables for `f'` in a single pass over its blocks and declarations. -/
def HopKbCtx.of (f' : HFunc) : HopKbCtx :=
  ⟨f'.blocks.head?.map (·.id), f'.blockMap, predTermsOf f', nonNarrowOf f'⟩

/-- Query branch knowledge using precomputed `HopKbCtx` and lazy fallback order. -/
def HopKbCtx.query (ctx : HopKbCtx) (b : Nat) (pool : List HStmt) (t' : HTerm) (i : Nat) (o : Operand) :
    Option Fact :=
  match o with
  | .imm _ n => some (.word n)
  | .var y =>
    (pinOf t' i y).orElse fun _ =>
      (if pool.isEmpty then none else ((poolConsts pool).find? (·.1 == y)).map fun e => .word e.2.2).orElse fun _ =>
        (if !poolHasVariant pool y then none else
          ((ctx.B'.find? b).bind fun blk => pool.findSome? (variantOf (variants blk.body) y)).map .word).orElse fun _ =>
            edgePinFast ctx.headId ctx.B' ctx.predTerms ctx.nonNarrow b y

/-- The knowledge of `jump_thread`'s branches: immediates, the constants of the copies, the output block's own branch, the
    variants of the enum values the block makes, the edges into the block. -/
def hopKb : KB := fun f' => (HopKbCtx.of f').query

end Fe.Sonatina.Stage3.Place.HopDecide

namespace Fe.Sonatina.Stage3.Place.Hop

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.Hop

/-- Witness-passing `Hop` pair check with `HopDecide.hopKb`, building `HopKbCtx.of f'` once
    and verifying an explicit `Witness` without running `Hop.infer` in the kernel. -/
def checkPairHopKb (f f' : HFunc) (W : Witness) : Bool :=
  let ctx := HopDecide.HopKbCtx.of f'
  checkPairWith ctx.query f f' W

/-- Same as `checkPairHopKb`, verifying an explicit dominator tree `T` instead of computing `f.dom`. -/
def checkPairHopKbWithDom (T : Steps.DomTree) (f f' : HFunc) (W : Witness) : Bool :=
  let ctx := HopDecide.HopKbCtx.of f'
  checkPairWithDomF ctx.query T f f' W

end Fe.Sonatina.Stage3.Place.Hop
