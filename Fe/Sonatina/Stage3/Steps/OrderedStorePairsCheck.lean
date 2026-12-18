import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.H.Skel

/-!
# Ordered store pairs (`ordered_store_pairs`, sidecar version 17): pure checker

Sinks a 2-predecessor diamond whose two arms contain only matching `mstore` instructions to the same
addresses and types followed by `jump join`:

```text
armA: mstore a₀ v₀ T₀; mstore a₁ v₁ T₁; jump join;
armB: mstore a₀ w₀ T₀; mstore a₁ w₁ T₁; jump join;
join: <phis>; <body>
```

into empty jump arms and leading phis + stores at the start of `join`:

```text
armA: jump join;
armB: jump join;
join: <phis>; p₀ = phi (v₀ armA) (w₀ armB); p₁ = phi (v₁ armA) (w₁ armB);
      mstore a₀ p₀ T₀; mstore a₁ p₁ T₁; <body>
```

Store order is strictly preserved.
-/

namespace Fe.Sonatina.Stage3.Place.OrderedStorePairs

open Fe.Sonatina Fe.Sonatina.H

/-- One sunk store-pair diamond. -/
structure Diamond where
  armA : Nat
  armB : Nat
  join : Nat
  k : Nat
  deriving Repr, DecidableEq

/-- Predecessors of block `j` in `f`. -/
def predsOf (f : HFunc) (j : Nat) : List Nat :=
  f.blocks.filterMap fun b => if b.term.succs.contains j then some b.id else none

/-- Incoming operand of phi `φ` from predecessor `p`. -/
def phiInc (φ : Phi) (p : Nat) : Option Operand :=
  (φ.incoming.find? (·.2 == p)).map (·.1)

/-- Check that one sunk store `sJ` matches `sA` (from `armA`) and `sB` (from `armB`) via a phi in `jPhis`
    whose dst is not overwritten, and whose address does not read any phi dst of `jPhis`. -/
def storeTripleOk (armA armB : Nat) (jPhis : List Phi) (sA sB sJ : HStmt) : Bool :=
  match sA, sB, sJ with
  | ⟨[], .base (.mstore addrA valA tyA)⟩,
    ⟨[], .base (.mstore addrB valB tyB)⟩,
    ⟨[], .base (.mstore addrJ (.var vJ) tyJ)⟩ =>
      addrA == addrJ && addrB == addrJ && tyA == tyJ && tyB == tyJ &&
      addrJ.ids.all (fun x => !(jPhis.any (·.dst == x))) &&
      match jPhis.find? (·.dst == vJ) with
      | some φ => phiInc φ armA == some valA && phiInc φ armB == some valB
      | none => false
  | _, _, _ => false

/-- Check a single diamond against `(f, f')` and the set `idSet` of ids appearing in `f`. -/
def diamondOk (f f' : HFunc) (idSet : Steps.NatMap Unit) (d : Diamond) : Bool :=
  d.armA != d.armB && d.armA != d.join && d.armB != d.join && d.k > 0 &&
  f.blocks.head?.map (·.id) != some d.join &&
  (predsOf f d.join).all (fun p => p == d.armA || p == d.armB) &&
  match f.block? d.armA, f'.block? d.armA, f.block? d.armB, f'.block? d.armB,
        f.block? d.join, f'.block? d.join with
  | some bA, some bA', some bB, some bB', some bJ, some bJ' =>
    bA.phis.isEmpty && bB.phis.isEmpty &&
    bA.term == .base (.jump d.join) && bB.term == .base (.jump d.join) &&
    bA' == ⟨d.armA, [], [], .base (.jump d.join)⟩ &&
    bB' == ⟨d.armB, [], [], .base (.jump d.join)⟩ &&
    bA.body.length == d.k && bB.body.length == d.k &&
    bJ'.term == bJ.term &&
    bJ'.phis.take bJ.phis.length == bJ.phis &&
    bJ'.body.length == d.k + bJ.body.length &&
    bJ'.body.drop d.k == bJ.body &&
    decide ((bJ'.phis.map (·.dst)).Nodup) &&
    (bJ'.phis.drop bJ.phis.length).all (fun φ => (idSet.find? φ.dst).isNone) &&
    ((bA.body.zip bB.body).zip (bJ'.body.take d.k)).all fun ((sA, sB), sJ) =>
      storeTripleOk d.armA d.armB bJ'.phis sA sB sJ
  | _, _, _, _, _, _ => false

/-- Infer candidate diamonds from `(f, f')`. -/
def inferDiamonds (f f' : HFunc) : List Diamond :=
  (f.blocks.zip f'.blocks).filterMap fun (bJ, bJ') =>
    if bJ.id == bJ'.id && bJ'.body.length > bJ.body.length then
      match predsOf f bJ.id with
      | [a, b] => some ⟨a, b, bJ.id, bJ'.body.length - bJ.body.length⟩
      | _ => none
    else none

/-- Every block id mentioned in a diamond (`armA`, `armB`, `join`). -/
def Diamond.blocks (d : Diamond) : List Nat := [d.armA, d.armB, d.join]

/-- Check `f'` against `f` with explicit diamonds `ds`. -/
def checkWith (ds : List Diamond) (f f' : HFunc) : Bool :=
  let idSet := f.idSet
  let roleBlocks := ds.flatMap Diamond.blocks
  f'.name == f.name && f'.params == f.params && f'.rets == f.rets &&
  f.blocks.length == f'.blocks.length &&
  (f.blocks.zip f'.blocks).all (fun (b, b') => b.id == b'.id) &&
  decide ((f.blocks.map (·.id)).Nodup) &&
  decide roleBlocks.Nodup &&
  ds.all (diamondOk f f' idSet) &&
  (f.blocks.zip f'.blocks).all fun (b, b') => roleBlocks.contains b.id || b == b'

/-- Check whether `f'` is `f` after `ordered_store_pairs`. -/
def checkFunc (f f' : HFunc) : Bool :=
  if f == f' then true else checkWith (inferDiamonds f f') f f'

/-- Check every listed function of a section against the section after the pass. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun _ => checkFunc) S' pre

/-- Check both sections of `h'`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun _ => checkFunc) h' init runtime

end Fe.Sonatina.Stage3.Place.OrderedStorePairs
