import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals

/-!
# The fields `aggregate_combine` reads off an `agg.make` (`s3/aggcomb`)

`aggregate_combine` removes the `v = extract_value A k` whose source `A` is an `agg.make T … x … ` (or the field of one that
is itself such a make) and uses the field operand `x` where `v` was used.  `checkFunc f₁ f₂` is, as `KbAlias`'s, two hops:

* `mapFunc L f₁` (**hop A**): the uses of each `v` that `f₂` no longer defines, an `extract_value` of a make, are replaced by the
  field operand (an immediate or a value); the environments and the states are equal;
* the removal of the dead statements (**hop B**) is `AdceH.checkFunc`.

The identity is read off the definition of `A`, which `KbAlias`'s is not: at a point `v`'s definition dominates, `v` holds the
field of the aggregate `A` holds (`A` is in scope), and the field is the value the operand has there (`DefFacts.DefPoint`:
the definition of a pure statement gives its value at every point it dominates, as the operands are not redefined).

`aliases f₁ f₂` infers `L`, a list `v ↦ o` of final aliases; `aliasWf` checks what the proof uses of it: each entry is an
`extract_value` of `f₁` of a value `u` that is the make `A` or has the final alias `.var A`, with the field `j` of the make
`A` an operand `om` whose final alias is `o`, and `A`, `om` and `o` in scope at the extract (`useOk`).  A `zero.T` field is no
operand: H has no operand for it, and the extract of it is refused.
-/

namespace Fe.Sonatina.Stage3.Place.AggAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg

/-! ## The extracts and the makes -/

/-- `v = extract_value u j`, `u` a value. -/
def extractOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .extractConst (.var u) j => some (v, u, j)
  | _, _ => none

/-- The fields of each `a = agg.make T fields` of the function. -/
def makesOf (f : HFunc) : List (Nat × List AggArg) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(a, _)], .aggMake _ args => some (a, args)
    | _, _ => none

/-! ## The map -/

def aliasOp (L : List (Nat × Operand)) : Operand → Operand
  | .var v => (L.lookup v).getD (.var v)
  | o => o

def mapBlock (L : List (Nat × Operand)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ o` of `L` replaced by `o`. -/
def mapFunc (L : List (Nat × Operand)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

/-! ## The aliases of a pair -/

/-- The extracts of `f₁` whose value `f₂` no longer defines: `(v, u, j)` for `v = extract_value u j`. -/
def lost (f₁ f₂ : HFunc) : List (Nat × Nat × Nat) :=
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match extractOf s with
    | some (v, u, j) => if f₂.ids.contains v then none else some (v, u, j)
    | none => none

/-- The make an extract of `u` reads: `u` itself, or the value `u` has the alias of. -/
def srcOf (L : List (Nat × Operand)) (u : Nat) : Option Nat :=
  match L.lookup u with
  | some (.var a) => some a
  | some _ => none
  | none => some u

/-- The field `j` of the make `a`, if it is an operand. -/
def fieldOf (M : List (Nat × List AggArg)) (a j : Nat) : Option Operand :=
  match M.lookup a with
  | some args => match args[j]? with
    | some (.op o) => some o
    | _ => none
  | none => none

/-- The alias of the lost extract `(v, u, j)` under the aliases `L` so far: the field operand, followed through `L`. -/
def resolve (M : List (Nat × List AggArg)) (L : List (Nat × Operand)) (t : Nat × Nat × Nat) : Option (Nat × Operand) :=
  (srcOf L t.2.1).bind fun a => (fieldOf M a t.2.2).map fun om => (t.1, aliasOp L om)

/-- Rounds of `resolve` until the aliases stop changing, at most `n`. -/
def inferAux (M : List (Nat × List AggArg)) (lost : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := lost.filterMap (resolve M L)
    if L' == L then L else inferAux M lost n L'

/-- The aliases of the extracts `f₂` lost. -/
def aliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let l := lost f₁ f₂
  inferAux (makesOf f₁) l (l.length + 1) []

/-- `v ↦ o` is an entry of `L` the proof can use: `v = extract_value u j` is a statement of `f`; `u` is the make `a`, or has the
    alias `.var a`; the field `j` of `a` is the operand `om`, whose alias is `o`; and `a`, `om` and `o` are in scope at the
    extract. -/
def entryOk (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : List (Nat × List AggArg)) (L : List (Nat × Operand))
    (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p => match extractOf p.1 with
    | some (v', u, j) => v' == v && (srcOf L u).any fun a => (fieldOf M a j).any fun om =>
        aliasOp L om == o && useOk D T b.id p.2 (.var a) && useOk D T b.id p.2 om && useOk D T b.id p.2 o
    | none => false

def aliasWf (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let D := Steps.defsOf f.skel
  let M := makesOf f
  L.all fun p => entryOk f D f.dom M L p.1 p.2

/-! ## The check -/

/-- `f₂` is `f₁` with the extracts it lost substituted by their field operands (hop A) and the dead statements removed
    (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  hPre f₁ && aliasWf f₁ L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let L := aliases f₁ f₂
  if !hPre f₁ then some "the input fails hPre"
  else if !aliasWf f₁ L then some "a value the output lost is not the extract of a field of an agg.make in scope"
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

end Fe.Sonatina.Stage3.Place.AggAlias
