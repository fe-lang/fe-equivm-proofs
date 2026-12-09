import Fe.Sonatina.Cfg.MemAvailHint
import Fe.Sonatina.Cfg.AdceNorm
import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# The functions between the hops of `load_store` (untrusted), and the write-only roots (`s3/loops`)

`load_store`'s checker (`LoadStore.checkFunc`) has four hops for memory, from the input `f` to the output `f'` (and others for
`memzero`s and storage, between them):

1. `f₁ = mapFunc L f`: the uses of each forwarded load replaced by the value `fwdOf` finds for it (`MemAvail`, `MemAvailHint`);
2. `f₂`: `f₁` without those loads (`AdceH.checkFunc`);
3. `f₃`: `f₂` without the stores into write-only roots (`deadOk`, an injection with private blocks);
4. `f'`: `f₃` without the dead statements and allocations (`AdceNorm.checkFunc`).

This file builds `L`, `f₂` and `f₃` from the pair; each hop is then checked by its own checker, so none of it is trusted.  A
**write-only root** is a root (`MemAvail.isRoot`) whose derived values (`derive`: the closure of the roots under the address
statements) are used only as the base of an address statement or as the address of an `mstore`; no value read from its
block can be observed, so the stores into it are dead.
-/

namespace Fe.Sonatina.Stage3.Place.LsPlan

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.ImmFold

/-- The loads `f'` lacks and the scan can forward from the facts `R` claimed at the entry of each block, with their values. -/
def fwdListFrom (structs : List (String × List Ty)) (f f' : HFunc) (R : Entry) : List (Nat × Operand) :=
  let ids := f'.ids
  fwdOf structs f [] R fun y => !ids.contains y

/-- The loads `f'` lacks and the scan can forward from the facts the checker claims (`availHint`). -/
def fwdList (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Operand) :=
  fwdListFrom structs f f' (availHint structs f)

/-- `f` without the statements that define a value of `L`. -/
def dropDefs (L : List (Nat × Operand)) (f : HFunc) : HFunc :=
  { f with blocks := f.blocks.map fun b =>
      { b with body := b.body.filter fun s => !(s.dsts.any fun d => (L.lookup d.1).isSome) } }

/-! ## Write-only roots -/

/-- One round of the closure: the results of the address statements whose base is in `D`. -/
def deriveStep (structs : List (String × List Ty)) (f : HFunc) (D : List Nat) : List Nat :=
  f.blocks.foldl (fun D b => b.body.foldl (fun D s =>
    match s.dsts, addrStep structs s with
    | [(y, _)], some a => if D.contains a.base && !D.contains y then y :: D else D
    | _, _ => D) D) D

/-- The values derived from the root `r` by the address statements (a few rounds: the nesting of the derivations). -/
def derive (structs : List (String × List Ty)) (f : HFunc) (r : Nat) : List Nat :=
  deriveStep structs f (deriveStep structs f (deriveStep structs f (deriveStep structs f [r])))

/-- The operand is a value of `D`. -/
def inD (D : List Nat) : Operand → Bool
  | .var x => D.contains x
  | .imm _ _ => false

/-- The statement uses the values of `D` only as the base of an address statement whose results are in `D` and as the
    address of an `mstore` or `obj.store`. -/
def stmtUseOk (structs : List (String × List Ty)) (D : List Nat) (s : HStmt) : Bool :=
  match addrStep structs s with
  | some a => !D.contains a.base || s.dsts.all fun d => D.contains d.1
  | none =>
    match s.inst with
    | .base (.mstore _ v _) | .objStore _ _ v => !inD D v
    | i => !(i.ops.any (inD D))

/-- Every use in `f` of a value of `D` is one `stmtUseOk` allows: no phi, terminator or other statement names one. -/
def usesOk (structs : List (String × List Ty)) (D : List Nat) (f : HFunc) : Bool :=
  f.blocks.all fun b =>
    b.phis.all (fun φ => !(φ.incoming.any fun q => inD D q.1)) && b.body.all (stmtUseOk structs D) &&
      !(b.term.ops.any (inD D))

/-- The roots of `f`. -/
def roots (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.body.flatMap fun s => if isRoot s then s.dsts.map (·.1) else []


/-- A store the output may lack: an `mstore` or `obj.store` at an address of `D`. -/
def isDeadStore (D : List Nat) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.mstore a _ _) | .objStore _ a _ => inD D a
  | _ => false

/-- The statements of `f₂`'s block with the dead stores the output's block lacks removed: a statement the output has next is
    kept; a dead store it lacks is dropped; any other statement is kept (a later hop removes it or refuses). -/
def mergeStores (D : List Nat) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, [] => if isDeadStore D s then mergeStores D ss [] else s :: mergeStores D ss []
  | s :: ss, t :: ts =>
    if s = t then s :: mergeStores D ss ts
    else if isDeadStore D s then mergeStores D ss (t :: ts)
    else s :: mergeStores D ss (t :: ts)

/-- `f₂` without the dead stores `f'` lacks. -/
def dropStores (D : List Nat) (f₂ f' : HFunc) : HFunc :=
  { f₂ with blocks := f₂.blocks.map fun b =>
    { b with body := mergeStores D b.body ((f'.blocks.find? (·.id == b.id)).map (·.body) |>.getD []) } }

/-- The write-only roots' derived values: the union of the closures of the roots whose own closure passes `usesOk` and none of
    whose stores the output `f'` keeps (`dropStores` of the closure leaves no store at it).  A root whose stores the output
    keeps is left out, so its stores stay for the later hops to compare.  A plan: `LsDead.deadOk` checks whatever it gives. -/
def deadVals (structs : List (String × List Ty)) (f f' : HFunc) : List Nat :=
  (roots f).foldl (fun D r =>
    let Dr := derive structs f r
    if usesOk structs Dr f && (dropStores Dr f f').blocks.all (·.body.all fun s => !isDeadStore Dr s) then Dr ++ D else D) []

end Fe.Sonatina.Stage3.Place.LsPlan
