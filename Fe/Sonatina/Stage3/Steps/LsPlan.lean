import Fe.Sonatina.Cfg.MemAvailHint
import Fe.Sonatina.Cfg.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck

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

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.ImmFold

/-- The loads `f'` lacks and the scan can forward, with the private roots `P`, from the facts `R` claimed at the entry of each
    block, with their values. -/
def fwdListFrom (structs : List (String × List Ty)) (f f' : HFunc) (P : Steps.NatMap Unit) (R : Entry) :
    List (Nat × Operand) :=
  let ids := f'.ids
  fwdOf structs f P [] R fun y => !ids.contains y

/-- The loads `f'` lacks and the scan can forward from the facts the checker claims (`availHint`), with `f`'s private roots. -/
def fwdList (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Operand) :=
  let P := privRoots structs f
  fwdListFrom structs f f' P (availHint structs f P)

/-- `f` without the statements that define a value of `L`. -/
def dropDefs (L : List (Nat × Operand)) (f : HFunc) : HFunc :=
  if L.isEmpty then f
  else
    let S := natSet (L.map (·.1))
    { f with blocks := f.blocks.map fun b =>
        { b with body := b.body.filter fun s => !(s.dsts.any fun d => inSet S d.1) } }

theorem dropDefs_name (L : List (Nat × Operand)) (f : HFunc) : (dropDefs L f).name = f.name := by
  unfold dropDefs
  split <;> rfl

theorem dropDefs_nil (f : HFunc) : dropDefs [] f = f := rfl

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

/-- `inD` reading membership from a `NatMap` set (`inDM_eq`). -/
def inDM (dset : Steps.NatMap Unit) : Operand → Bool
  | .var x => inSet dset x
  | .imm _ _ => false

theorem inDM_eq (D : List Nat) : inDM (natSet D) = inD D := by
  funext o
  cases o <;> simp [inDM, inD, natSet_find?_isSome]

/-- The statement uses the values of `D` only as the base of an address statement whose results are in `D` and as the
    address of an `mstore` or `obj.store`. -/
def stmtUseOk (structs : List (String × List Ty)) (D : List Nat) (s : HStmt) : Bool :=
  match addrStep structs s with
  | some a => !D.contains a.base || s.dsts.all fun d => D.contains d.1
  | none =>
    match s.inst with
    | .base (.mstore _ v _) | .objStore _ _ v => !inD D v
    | i => !(i.ops.any (inD D))

/-- `stmtUseOk` reading membership from a `NatMap` set (`stmtUseOkM_eq`). -/
def stmtUseOkM (structs : List (String × List Ty)) (dset : Steps.NatMap Unit) (s : HStmt) : Bool :=
  match addrStep structs s with
  | some a => !inSet dset a.base || s.dsts.all fun d => inSet dset d.1
  | none =>
    match s.inst with
    | .base (.mstore _ v _) | .objStore _ _ v => !inDM dset v
    | i => !(i.ops.any (inDM dset))

theorem stmtUseOkM_eq (structs : List (String × List Ty)) (D : List Nat) :
    stmtUseOkM structs (natSet D) = stmtUseOk structs D := by
  funext s
  simp only [stmtUseOkM, stmtUseOk, natSet_find?_isSome, inDM_eq]

/-- Every use in `f` of a value of `D` is one `stmtUseOk` allows: no phi, terminator or other statement names one. -/
def usesOk (structs : List (String × List Ty)) (D : List Nat) (f : HFunc) : Bool :=
  f.blocks.all fun b =>
    b.phis.all (fun φ => !(φ.incoming.any fun q => inD D q.1)) && b.body.all (stmtUseOk structs D) &&
      !(b.term.ops.any (inD D))

/-- `usesOk` reading membership from a `NatMap` set (`usesOkM_eq`). -/
def usesOkM (structs : List (String × List Ty)) (dset : Steps.NatMap Unit) (f : HFunc) : Bool :=
  f.blocks.all fun b =>
    b.phis.all (fun φ => !(φ.incoming.any fun q => inDM dset q.1)) && b.body.all (stmtUseOkM structs dset) &&
      !(b.term.ops.any (inDM dset))

theorem usesOkM_eq (structs : List (String × List Ty)) (D : List Nat) (f : HFunc) :
    usesOkM structs (natSet D) f = usesOk structs D f := by
  simp only [usesOkM, usesOk, inDM_eq, stmtUseOkM_eq]

/-- The roots of `f`. -/
def roots (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.body.flatMap fun s => if isRoot s then s.dsts.map (·.1) else []


/-- A store the output may lack: an `mstore` or `obj.store` at an address of `D`. -/
def isDeadStore (D : List Nat) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.mstore a _ _) | .objStore _ a _ => inD D a
  | _ => false

/-- `isDeadStore` reading membership from a `NatMap` set (`isDeadStoreM_eq`). -/
def isDeadStoreM (dset : Steps.NatMap Unit) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.mstore a _ _) | .objStore _ a _ => inDM dset a
  | _ => false

theorem isDeadStoreM_eq (D : List Nat) : isDeadStoreM (natSet D) = isDeadStore D := by
  funext s
  simp only [isDeadStoreM, isDeadStore, inDM_eq]

/-- The statements of `f₂`'s block with the dead stores the output's block lacks removed: a statement the output has next is
    kept; a dead store it lacks is dropped; any other statement is kept (a later hop removes it or refuses). -/
def mergeStores (D : List Nat) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, [] => if isDeadStore D s then mergeStores D ss [] else s :: mergeStores D ss []
  | s :: ss, t :: ts =>
    if s = t then s :: mergeStores D ss ts
    else if isDeadStore D s then mergeStores D ss (t :: ts)
    else s :: mergeStores D ss (t :: ts)

/-- `mergeStores` reading membership from a `NatMap` set. -/
def mergeStoresM (dset : Steps.NatMap Unit) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, [] => if isDeadStoreM dset s then mergeStoresM dset ss [] else s :: mergeStoresM dset ss []
  | s :: ss, t :: ts =>
    if s = t then s :: mergeStoresM dset ss ts
    else if isDeadStoreM dset s then mergeStoresM dset ss (t :: ts)
    else s :: mergeStoresM dset ss (t :: ts)

/-- `f₂` without the dead stores `f'` lacks. -/
def dropStores (D : List Nat) (f₂ f' : HFunc) : HFunc :=
  if D.isEmpty then f₂
  else
    let dset := natSet D
    let B' := f'.blockMap
    { f₂ with blocks := f₂.blocks.map fun b =>
      { b with body := mergeStoresM dset b.body ((B'.find? b.id).map (·.body) |>.getD []) } }

theorem dropStores_name (D : List Nat) (f₂ f' : HFunc) : (dropStores D f₂ f').name = f₂.name := by
  unfold dropStores
  split <;> rfl

theorem dropStores_nil (f₂ f' : HFunc) : dropStores [] f₂ f' = f₂ := rfl

/-- Follow `addrChildren` up to `fuel` hops from `frontier` to compute the derived closure of a root. -/
private def deriveBFS (children : Steps.NatMap (List Nat)) :
    Nat → List Nat → Steps.NatMap Unit → List Nat → List Nat
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | fuel + 1, front, seen, acc =>
    let (next, seen', acc') := front.foldl (fun (st : List Nat × Steps.NatMap Unit × List Nat) x =>
      ((children.find? x).getD []).foldl (fun (st : List Nat × Steps.NatMap Unit × List Nat) y =>
        if inSet st.2.1 y then st else (y :: st.1, st.2.1.insert y (), y :: st.2.2)) st) ([], seen, acc)
    deriveBFS children fuel next seen' acc'

/-- The write-only roots' derived values: the union of the closures of the roots whose own closure passes `usesOk` and none of
    whose stores the output `f'` keeps (`dropStores` of the closure leaves no store at it).  A root whose stores the output
    keeps is left out, so its stores stay for the later hops to compare.  A plan: `LsDead.deadOk` checks whatever it gives. -/
def deadVals (structs : List (String × List Ty)) (f f' : HFunc) : List Nat :=
  let rs := roots f
  if rs.isEmpty then []
  else
    let addVar (m : Steps.NatMap Unit) : Operand → Steps.NatMap Unit
      | .var x => m.insert x ()
      | .imm _ _ => m
    let (children, badUse, storeBlks) := f.blocks.foldl
      (fun (st : Steps.NatMap (List Nat) × Steps.NatMap Unit × Steps.NatMap (List Nat)) b =>
        let (ch, bad, sb) := st
        let bad := b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => addVar m q.1) m) bad
        let bad := b.term.ops.foldl addVar bad
        b.body.foldl (fun (st : Steps.NatMap (List Nat) × Steps.NatMap Unit × Steps.NatMap (List Nat)) s =>
          let (ch, bad, sb) := st
          match addrStep structs s with
          | some a =>
            match s.dsts with
            | [(y, _)] => (ch.insert a.base (y :: (ch.find? a.base).getD []), bad, sb)
            | _ => (ch, bad.insert a.base (), sb)
          | none =>
            match s.inst with
            | .base (.mstore a v _) | .objStore _ a v =>
              let bad := addVar bad v
              let sb := match a with
                | .var ax =>
                  let bs := (sb.find? ax).getD []
                  if bs.head? == some b.id then sb else sb.insert ax (b.id :: bs)
                | .imm _ _ => sb
              (ch, bad, sb)
            | i => (ch, i.ops.foldl addVar bad, sb)) (ch, bad, sb))
      (.empty, .empty, .empty)
    let B := f.blockMap
    let B' := f'.blockMap
    rs.foldl (fun D r =>
      let Dr := deriveBFS children 16 [r] (Steps.NatMap.empty.insert r ()) [r]
      if !Dr.all (fun x => !inSet badUse x) then D
      else
        let dset := natSet Dr
        let blks := Dr.flatMap fun x => (storeBlks.find? x).getD []
        let ok := blks.all fun bid =>
          match B.find? bid with
          | none => true
          | some b =>
            let b'Body := ((B'.find? bid).map (·.body)).getD []
            (mergeStoresM dset b.body b'Body).all (fun s => !isDeadStoreM dset s)
        if ok then Dr ++ D else D) []

end Fe.Sonatina.Stage3.Place.LsPlan
