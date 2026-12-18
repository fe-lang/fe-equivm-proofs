import Fe.Sonatina.Link2.Templates

/-!
# The slot templates (`s4/link2/POC-PLAN.md` §3.4: C6, C8, C9; tip T4c)

The statements of a body that read or write its roots beyond A1 and A2: a local slot promoted to SSA (C8), a load
through a view passed by value (C6), a view of the `Evm` root (C9).  `slotOk` checks one statement against the U
instructions that carry it (at most one), from the checker's state `Abs` before it to the one after it, like the other
templates (`tmplOk`, `Link2/Templates.lean`); the dispatcher `stmtOk` (`Link2/FuncCheck.lean`) tries it after them.

C8, a statement on the whole of a local slot `k` U promotes to SSA values (`ssaSlot`), carried by no U instruction:
- `store (root k) [] ← src`: `src` defined, of a class (the checker state's, `Abs.cls`) that reads no cell, held as
  `o`: the slot state names `o` and that class for `k` (`slotStoreOk`).  The values whose class reads a cell (views,
  one of which may be of the slot) are no longer known: U holds a view of a promoted slot as the slot's value when the
  view is made;
- `define v = load (root k) []`: the slot state names `o` and class `c` for `k`: `v` of class `c`, held as `o`;
- `define v = makeView (root k) []`: likewise, `v` a view of class `snap c`, held as `o` (`slotReadOk`).

The classes are the slot state's, set by the store from the source's, not read from the N types.

C6, a load through a view `c` passed by value: `c` of class `snap C` (the checker state's), U holding the value it
reaches as `o`, `c` of a capability type of target `T` (`viewTarget?`, what `placeBase` requires):
- `define v = load (capabilityTarget c) []`, carried by no U instruction: `v` of class `C`, held as `o`
  (`viewLoad0Ok`);
- `define v = load (capabilityTarget c) [.field k]` against U `u = extract_value o k`, `C` an aggregate's class with a
  field `k`, `T` a product type with a field `k`: `v` of that field's class, held as `u`, a U value not yet bound
  (`viewLoad1Ok`).

The carrier must be in the state: a store to a slot drops every value whose class reads a cell, the view among them
(the snapshot condition; U holds what the view reached when it was made).  A path of two steps (two `extract_value`)
needs a template of two U instructions.

C9, `define v = makeView (capabilityTarget c) []`, carried by no U instruction (`capView0Ok`), `c` of a capability
type whose target is `T` (`viewTarget?`):
- `c` of class `zeroRef`: `v` of class `erased` held nowhere, or `c` held as `o` and `v` of class `zeroRef` held as `o`;
- `c` of class `snap C`: `c` held as `o` and `v` of class `snap C` held as `o`;
- `c` of class `stateRef sp` (`T` pinned to no other space): `c` held as `o` and `v` of class `stateRef sp` held as `o`.

What `funcSim` uses of it (the interface; the statements are fixed, the proofs are this file's):

- `slot0_sound`: a statement no U instruction carries, `Sim` of it;
- `slot1_sound`: a statement one U instruction carries, `Sim` of the instruction's run (`InstRun`: every instruction
  but a call);
- `slot1_noCall`: that instruction is no call.

What the block graph (C11, `Link2/Blocks.lean`) uses of the slot state:

- `RootsInv.jump`: `RootsInv` holds at the head of the block a jump enters;
- `SlotAbs.le` with `RootsInv.weaken`: a block's base knows no more of the slots than an exit state, checked on every
  edge into the block;
- `SlotAbs.meet`: a finder for the bases, untrusted: nothing rests on it, as every edge is checked by `SlotAbs.le`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HEnv HSection BOut evalOp stepInst)

/-! ## The checks -/

/-- A class whose relation reads no promoted local slot cell: either cell-free or an object-held cell (`Class.obj`),
    whose cell is in `G.objs` and disjoint from every promoted slot by `RootsInv.slots`. -/
def slotSafe : Class → Bool
  | .obj _ => true
  | c => c.cellFree

/-- Whether a value `u` of class `c` reads no promoted local slot cell of this frame: either `slotSafe c`, or
    `c = .snap c0` with `slotSafe c0` and `u` an external snap (not redefined) whose cell is disjoint from every
    promoted slot of this frame. -/
def slotSafeVal (dN : List (ValueId × Class)) (extSnaps : List ValueId) (u : ValueId) : Class → Bool
  | .snap c => extSnaps.contains u && (dN.countP (·.1 == u) == 1) && slotSafe c
  | c => slotSafe c

/-- The entries of `dN` of the values whose class, their latest entry's, reads no promoted local slot cell: by value,
    so that no entry a later one shadows comes back. -/
def slotSafeVals (dN : List (ValueId × Class)) (extSnaps : List ValueId := []) : List (ValueId × Class) :=
  dN.filter fun e => (dN.lookup e.1).all (slotSafeVal dN extSnaps e.1)

/-- C8 `store place ← op`, `place` the whole of a promoted slot `k`, no U instruction (see the header). -/
def slotStoreOk (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) (op : Operand) : Option Abs :=
  match place.base, r.val op.value, a.cls op.value with
  | .root k, some o, some c =>
    if place.path.isEmpty ∧ ssaSlot b r k = true ∧ c.cellFree = true then
      let dN' := slotSafeVals a.dN a.slots.extSnaps
      some { a with
        dN := dN'
        slots := {
          slots := (k, o, c) :: a.slots.slots.filter (·.1 != k)
          extSnaps := a.slots.extSnaps.filter fun v => (dN'.lookup v).isSome } }
    else none
  | _, _, _ => none

/-- The class of what reads a slot's value of class `c`: a view of it (`view`), or a copy of it. -/
def viewClass (view : Bool) (c : Class) : Class := if view then .snap c else c

/-- C8 `define v = load place` (`view` false) or `define v = makeView place` (`view` true), `place` the whole of a
    promoted slot `k`, no U instruction (see the header). -/
def slotReadOk (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (view : Bool) : Option Abs :=
  match place.base with
  | .root k =>
    match a.slots.slots.lookup k with
    | some (o, c) =>
      if place.path.isEmpty ∧ ssaSlot b r k = true ∧ v < b.values.size ∧ valIs r v (some o) = true then
        some { a with dN := (v, viewClass view c) :: a.dN }
      else none
    | none => none
  | _ => none

/-- The target type of the view `c`: `c`'s N type a capability of target `T`, which `placeBase` requires of the
    carrier of a capability target. -/
def viewTarget? (P : Program) (b : Body) (c : ValueId) : Option TypeId := do
  let info ← b.values[c]?
  let tinfo ← P.types[info.ty]?
  match tinfo.kind with
  | .capability _ T => some T
  | _ => none

/-- C6 `define v = load (capabilityTarget c) []`, no U instruction: `c` a view of class `snap C`, U holding the value
    it reaches as `o`: `v` of class `C`, held as `o`. -/
def viewLoad0Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) : Option Abs :=
  match place.base with
  | .capabilityTarget c =>
    match a.cls c, r.val c with
    | some (.snap C), some o =>
      if place.path.isEmpty ∧ (viewTarget? P b c).isSome ∧ v < b.values.size ∧ valIs r v (some o) = true then
        some { a with dN := (v, C) :: a.dN }
      else none
    | _, _ => none
  | _ => none

/-- Shared C9 / zero-instruction capability borrow check on `(capabilityTarget c) []`.
    `isMut` is false for `makeView` and non-`mut` borrows (a `mut` borrow on `zeroRef` might copy a partial lane).
    When U holds `v` nowhere (`r.val v = none`), `v` is related as `.erased`. -/
def capRef0Ok (isMut : Bool) (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) :
    Option Abs :=
  match place.base with
  | .capabilityTarget c =>
    match viewTarget? P b c with
    | some T =>
      if place.path.isEmpty ∧ v < b.values.size then
        match a.cls c with
        | some .erasedCap =>
          if valIs r v none = true then
            some { a with dN := (v, .erasedCap) :: a.dN }
          else none
        | some .zeroRef =>
          if isMut then none
          else if valIs r v none = true then
            some { a with dN := (v, .erasedCap) :: a.dN }
          else
            match r.val c with
            | some o => if valIs r v (some o) = true then some { a with dN := (v, .zeroRef) :: a.dN } else none
            | none => none
        | some (.snap C) =>
          if valIs r v none = true then
            some { a with dN := (v, .erasedCap) :: a.dN }
          else
            match r.val c with
            | some o => if valIs r v (some o) = true then some { a with dN := (v, .snap C) :: a.dN } else none
            | none => none
        | some (.stateRef sp) =>
          if valIs r v none = true then
            some { a with dN := (v, .erasedCap) :: a.dN }
          else
            match r.val c with
            | some o =>
              if pinnedSpace P T sp == sp ∧ valIs r v (some o) = true then
                some { a with dN := (v, .stateRef sp) :: a.dN }
              else none
            | none => none
        | _ => none
      else none
    | none => none
  | _ => none

/-- C9 `define v = makeView (capabilityTarget c) []`, no U instruction (see the header). -/
def capView0Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) : Option Abs :=
  capRef0Ok false P b r a v place

/-- C6 `define v = load (capabilityTarget c) [.field k]` against U `u = extract_value o k`: `c` a view of class
    `snap (agg Cs)`, U holding the aggregate it reaches as `o`, its target type a product with a field `k`: `v` of
    class `Cs[k]`, held as `u`, a U value the state does not hold yet. -/
def viewLoad1Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (i : HStmt) :
    Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .capabilityTarget c, [.field k], [(u, _)], .extractConst o' k' =>
    match a.cls c, r.val c with
    | some (.snap (.agg Cs)), some o =>
      match Cs.get? k with
      | some Ck =>
        if opEq o' o = true ∧ k' = k ∧
            (((viewTarget? P b c).bind fun T => (P.types[T]?).bind fieldTys).bind (·[k]?)).isSome ∧
            v < b.values.size ∧ u ∉ a.dU ∧ valIs r v (some (.var u)) = true then
          some { a with dN := (v, Ck) :: a.dN, dU := u :: a.dU }
        else none
      | none => none
    | some (.snap .dynString), some o =>
      if (k = 1 ∨ k = 2) ∧ opEq o' o = true ∧ k' = k ∧
          (((viewTarget? P b c).bind fun T => (P.types[T]?).bind fieldTys).bind (·[k]?)).isSome ∧
          v < b.values.size ∧ u ∉ a.dU ∧ valIs r v (some (.var u)) = true then
        some { a with dN := (v, .word 256 false) :: a.dN, dU := u :: a.dU }
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- C8 field load: `define v = load (root k) [.field idx]` of a promoted slot holding an aggregate `o` of class
    `agg Cs`, against `u = extract_value o idx`. -/
def slotLoad1Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (i : HStmt) :
    Option Abs :=
  match place.base, place.path.toList, i.dsts, i.inst with
  | .root k, [.field idx], [(u, _)], .extractConst o' k' =>
    match a.slots.slots.lookup k with
    | some (o, .agg Cs) =>
      match Cs.get? idx with
      | some Ci =>
        if ssaSlot b r k = true ∧ opEq o' o = true ∧ k' = idx ∧
            ((b.roots[k]?.bind fun info => (P.types[info.ty]?).bind fieldTys).bind (·[idx]?)).isSome ∧
            v < b.values.size ∧ u ∉ a.dU ∧ valIs r v (some (.var u)) = true then
          some { a with dN := (v, Ci) :: a.dN, dU := u :: a.dU }
        else none
      | none => none
    | _ => none
  | _, _, _, _ => none

/-- The base of a contract state place (`.root k` provider or `.capabilityTarget c` `stateRef`): the pinned base
    address space, base type, and U operand holding the base slot. -/
def statePlaceBase? (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) :
    Option (AddressSpace × TypeId × Fe.Sonatina.Operand) :=
  match place.base with
  | .root k =>
    match r.root k, b.roots[k]? with
    | some (.param p), some info =>
      match info.kind with
      | .provider _ => some (pinnedSpace P info.ty info.space, info.ty, .var p)
      | _ => none
    | _, _ => none
  | .capabilityTarget c =>
    match a.cls c, r.val c, viewTarget? P b c with
    | some (.stateRef sp), some o, some T => some (pinnedSpace P T sp, T, o)
    | _, _, _ => none
  | _ => none

/-- A whole-slot contract state place (`.root k` or `.capabilityTarget c` in `.storage` or `.transient`) along a
    zero-offset non-newtype field path: the leaf space and the U operand holding the base slot. -/
def statePlace0? (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) :
    Option (AddressSpace × Fe.Sonatina.Operand) :=
  match statePlaceBase? P b r a place with
  | some (sp, ty, addrOp) =>
    match walkState0? P sp ty place.path.toList with
    | some (sp', _) => some (sp', addrOp)
    | none => none
  | none => none

/-- The U operand for a `256`-bit unsigned array index `idx`, if known in `(r, a)`. -/
def indexOp? (r : FnRec) (a : Abs) : Index → Option Fe.Sonatina.Operand
  | .const k => if k < 2 ^ 256 then some (.imm 256 k) else none
  | .value v =>
    match a.cls v, r.val v with
    | some (.word bits false), some op => if bits == 256 then some op else none
    | _, _ => none

/-- A whole-slot contract state place (`.root k` or `.capabilityTarget c` in `.storage` or `.transient`) along a
    non-newtype field path or single-slot-stride array `.index` path: the leaf space, the base slot U operand, and
    the offset U operand (`imm 256 off` or array index operand). -/
def statePlaceOp? (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) :
    Option (AddressSpace × Fe.Sonatina.Operand × Fe.Sonatina.Operand) :=
  match statePlaceBase? P b r a place with
  | some (sp, ty, baseOp) =>
    match walkStateOff? P sp ty place.path.toList with
    | some (sp', _, off) => if off < 2 ^ 256 then some (sp', baseOp, .imm 256 off) else none
    | none =>
      match walkStateArr? P sp ty place.path.toList with
      | some (sp', _, idx) => (indexOp? r a idx).map fun idxOp => (sp', baseOp, idxOp)
      | none => none
  | none => none

/-- Whether `i1` is `u1 = add baseOp offOp` (in either operand order) with `u1 ∉ a.dU`. -/
def stateAddrAdd? (a : Abs) (baseOp offOp : Fe.Sonatina.Operand) (i1 : HStmt) : Option Nat :=
  match i1.dsts, i1.inst with
  | [(u1, _)], .base (.bin .add a1 a2) =>
    if (opEq a1 baseOp && opEq a2 offOp || opEq a1 offOp && opEq a2 baseOp) = true ∧ u1 ∉ a.dU then
      some u1
    else none
  | _, _ => none

/-- `define v = load place` of a 256-bit integer at a whole-slot `.storage` or `.transient` place along a
    zero-offset field path, carried by `evm_sload` / `evm_tload`. -/
def stateLoadOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (i : HStmt) :
    Option Abs :=
  match statePlace0? P b r a place, int256? P place.ty, valClass P b v, i.dsts, i.inst with
  | some (sp, addrOp), some sg, some (.word 256 sg'), [(x, .int 256)], .base (.evm eop [aop]) =>
    let opOk := match sp, eop with
      | .storage, .sload => true
      | .transient, .tload => true
      | _, _ => false
    if opOk = true ∧ sg' = sg ∧ opEq aop addrOp = true ∧ v < b.values.size ∧ x ∉ a.dU ∧
        valIs r v (some (.var x)) = true then
      some { a with dN := (v, .word 256 sg') :: a.dN, dU := x :: a.dU }
    else none
  | _, _, _, _, _ => none

/-- `store place ← op` of a 256-bit integer at a whole-slot `.storage` or `.transient` place along a zero-offset
    field path, carried by `evm_sstore` / `evm_tstore`. -/
def stateStoreOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) (op : Operand) (i : HStmt) :
    Option Abs :=
  match statePlace0? P b r a place, int256? P place.ty, a.cls op.value, i.dsts, i.inst with
  | some (sp, addrOp), some _, some (.word 256 _), [], .base (.evm eop [aop, vop]) =>
    let opOk := match sp, eop with
      | .storage, .sstore => true
      | .transient, .tstore => true
      | _, _ => false
    if opOk = true ∧ opEq aop addrOp = true ∧ valIs r op.value (some vop) = true then some a else none
  | _, _, _, _, _ => none

/-- `define v = load place` of a 256-bit integer at a whole-slot `.storage` or `.transient` place along a field or
    single-slot-stride array index path, carried by `u1 = add baseOp offOp` and `x = evm_sload/evm_tload u1`. -/
def stateLoad2Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place)
    (i1 i2 : HStmt) : Option Abs :=
  match statePlaceOp? P b r a place, int256? P place.ty, valClass P b v with
  | some (sp, baseOp, offOp), some sg, some (.word 256 sg') =>
    match stateAddrAdd? a baseOp offOp i1, i2.dsts, i2.inst with
    | some u1, [(x, .int 256)], .base (.evm eop [aop]) =>
      let opOk := match sp, eop with
        | .storage, .sload => true
        | .transient, .tload => true
        | _, _ => false
      if opOk = true ∧ sg' = sg ∧ opEq aop (.var u1) = true ∧ v < b.values.size ∧ x ∉ u1 :: a.dU ∧
          valIs r v (some (.var x)) = true then
        some { a with dN := (v, .word 256 sg') :: a.dN, dU := x :: u1 :: a.dU }
      else none
    | _, _, _ => none
  | _, _, _ => none

/-- `store place ← op` of a 256-bit integer at a whole-slot `.storage` or `.transient` place along a field or
    single-slot-stride array index path, carried by `u1 = add baseOp offOp` and `evm_sstore/evm_tstore u1 vop`. -/
def stateStore2Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) (op : Operand)
    (i1 i2 : HStmt) : Option Abs :=
  match statePlaceOp? P b r a place, int256? P place.ty, a.cls op.value with
  | some (sp, baseOp, offOp), some _, some (.word 256 _) =>
    match stateAddrAdd? a baseOp offOp i1, i2.dsts, i2.inst with
    | some u1, [], .base (.evm eop [aop, vop]) =>
      let opOk := match sp, eop with
        | .storage, .sstore => true
        | .transient, .tstore => true
        | _, _ => false
      if opOk = true ∧ opEq aop (.var u1) = true ∧ valIs r op.value (some vop) = true then
        some { a with dU := u1 :: a.dU }
      else none
    | _, _, _ => none
  | _, _, _ => none

/-- The slot offset and leaf state space of field `i` of type `ty` in state space `sp` (`.storage` or `.transient`)
    that a borrow reaches as a whole-slot place: no newtype lane, no partial lane. -/
def stateField? (P : Program) (sp : AddressSpace) (ty : TypeId) (i : Nat) : Option (Nat × AddressSpace) := do
  if !stateSpace sp then none
  let info ← P.types[ty]?
  let part ← (fieldTys info).bind (·[i]?)
  let p ← (info.storage.bind (·.fields)).bind (·[i]?)
  if (newtype? info).isNone ∧ (placementLane p).all (!·.partial) = true then
    some (p.slot, pinnedSpace P part sp)
  else none

/-- The base state space, target type, and U operand of a place `.root k` or `.capabilityTarget c` in `.storage` or
    `.transient` for a 1-instruction field-offset borrow. -/
def stateBorrowBase? (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) :
    Option (AddressSpace × TypeId × Fe.Sonatina.Operand) :=
  match place.base with
  | .root k =>
    match r.root k, b.roots[k]? with
    | some (.param vp), some info =>
      match info.kind with
      | .provider _ =>
        if stateSpace info.space then some (pinnedSpace P info.ty info.space, info.ty, .var vp) else none
      | _ => none
    | _, _ => none
  | .capabilityTarget c =>
    match a.cls c, r.val c, viewTarget? P b c with
    | some (.stateRef sp), some o, some T =>
      if stateSpace sp then some (pinnedSpace P T sp, T, o) else none
    | _, _, _ => none
  | _ => none

/-- Leaf state space and offset operand of a 1-instruction borrow/view path in `.storage` or `.transient`:
    either a single non-newtype, non-partial-lane field `[.field i]` or a single-slot-stride array `.index` path. -/
def stateBorrowOp? (P : Program) (r : FnRec) (a : Abs) (sp : AddressSpace) (baseTy : TypeId)
    (path : List Step) : Option (AddressSpace × Fe.Sonatina.Operand) :=
  match path with
  | [.field i] => (stateField? P sp baseTy i).map fun (n, sp') => (sp', .imm 256 n)
  | _ =>
    match walkStateArr? P sp baseTy path with
    | some (sp', _, idx) => (indexOp? r a idx).map fun idxOp => (sp', idxOp)
    | none => none

/-- S4a and capability borrows:
    - no U instruction: a `.storage`/`.transient` root (or its field at slot offset `0`), or a `capabilityTarget` on
      `[]` (`snap`, non-`mut` `zeroRef`, or `stateRef` pinned to no other space);
    - one U instruction (`u = add baseOp (imm 256 n)`): field `i` at slot offset `n` of a `.storage`/`.transient` root
      or `capabilityTarget`. -/
def provBorrowOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place)
    (kind : BorrowKind := .mut) : List HStmt → Option Abs
  | [] =>
    match place.base with
    | .root k =>
      match r.root k, b.roots[k]? with
      | some (.param vp), some info =>
        match info.kind with
        | .provider _ =>
          if stateSpace info.space then
            let rootSp := pinnedSpace P info.ty info.space
            let outSp? := match place.path.toList with
              | [] => some rootSp
              | [.field i] =>
                match stateField? P rootSp info.ty i with
                | some (0, sp') => some sp'
                | _ => none
              | _ => none
            match outSp? with
            | some sp' =>
              if v < b.values.size && valIs r v (some (.var vp)) = true then
                some { a with dN := (v, .stateRef sp') :: a.dN }
              else none
            | none => none
          else none
        | _ => none
      | some .erased, some info =>
        match info.kind with
        | .provider bd =>
          match bd.source with
          | .rootProvider =>
            if place.path.isEmpty && v < b.values.size && valIs r v none = true then
              some { a with dN := (v, .erasedCap) :: a.dN }
            else none
          | _ => none
        | _ => none
      | _, _ => none
    | .capabilityTarget _ => capRef0Ok (kind == .mut) P b r a v place
    | _ => none
  | [⟨[(u, _)], .base (.bin .add a1 a2)⟩] =>
    match stateBorrowBase? P b r a place with
    | some (sp, baseTy, baseOp) =>
      match stateBorrowOp? P r a sp baseTy place.path.toList with
      | some (sp', offOp) =>
        if (opEq a1 baseOp && opEq a2 offOp || opEq a1 offOp && opEq a2 baseOp) &&
            v < b.values.size && u ∉ a.dU && valIs r v (some (.var u)) = true then
          some { a with dN := (v, .stateRef sp') :: a.dN, dU := u :: a.dU }
        else none
      | none => none
    | none => none
  | _ => none

/-- The slot templates: the statement `st` against the U instructions that carry it, from the checker's state `a`
    before it: the state after it, if a slot template accepts the pair. -/
def slotOk (_P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) : List HStmt → Option Abs
  | [] =>
    match st.kind with
    | .store place op => slotStoreOk b r a place op
    | .define v (.load place _) =>
      match place.base with
      | .capabilityTarget _ => viewLoad0Ok _P b r a v place
      | _ => slotReadOk b r a v place false
    | .define v (.makeView place _) =>
      match slotReadOk b r a v place true with
      | some a' => some a'
      | none => provBorrowOk _P b r a v place .ref []
    | .define v (.borrow place kind _) => provBorrowOk _P b r a v place kind []
    | .end _ => some a
    | _ => none
  | [i] =>
    match st.kind with
    | .store place op => stateStoreOk _P b r a place op i
    | .define v (.load place _) =>
      match viewLoad1Ok _P b r a v place i with
      | some a' => some a'
      | none =>
        match slotLoad1Ok _P b r a v place i with
        | some a' => some a'
        | none => stateLoadOk _P b r a v place i
    | .define v (.makeView place _) => provBorrowOk _P b r a v place .ref [i]
    | .define v (.borrow place kind _) => provBorrowOk _P b r a v place kind [i]
    | _ => none
  | [i1, i2] =>
    match st.kind with
    | .store place op => stateStore2Ok _P b r a place op i1 i2
    | .define v (.load place _) => stateLoad2Ok _P b r a v place i1 i2
    | _ => none
  | _ => none

/-! ## What the checks give -/

theorem slotStoreOk_some {b : Body} {r : FnRec} {a a' : Abs} {place : IR.Place} {op : Operand}
    (h : slotStoreOk b r a place op = some a') :
    ∃ k pty o c, place = ⟨.root k, #[], pty⟩ ∧ ssaSlot b r k = true ∧ a.cls op.value = some c ∧
      r.val op.value = some o ∧ c.cellFree = true ∧
      a' = { a with
        dN := slotSafeVals a.dN a.slots.extSnaps
        slots := {
          slots := (k, o, c) :: a.slots.slots.filter (·.1 != k)
          extSnaps := a.slots.extSnaps.filter fun v => ((slotSafeVals a.dN a.slots.extSnaps).lookup v).isSome } } := by
  obtain ⟨base, path, pty⟩ := place
  unfold slotStoreOk at h
  split at h
  · next k o c hb ho hc =>
    split at h
    · next hcond =>
      obtain ⟨hp, hs, hcf⟩ := hcond
      cases h
      simp only [Array.isEmpty_iff] at hp
      simp only at hb
      subst hb hp
      exact ⟨k, pty, o, c, rfl, hs, hc, ho, hcf, rfl⟩
    · cases h
  · cases h

theorem slotReadOk_some {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place} {view : Bool}
    (h : slotReadOk b r a v place view = some a') :
    ∃ k pty o c, place = ⟨.root k, #[], pty⟩ ∧ ssaSlot b r k = true ∧ a.slots.slots.lookup k = some (o, c) ∧
      v < b.values.size ∧ r.val v = some o ∧ a' = { a with dN := (v, viewClass view c) :: a.dN } := by
  obtain ⟨base, path, pty⟩ := place
  unfold slotReadOk at h
  split at h
  · next k hb =>
    split at h
    · next o c hl =>
      split at h
      · next hcond =>
        obtain ⟨hp, hs, hv, hvi⟩ := hcond
        cases h
        simp only [Array.isEmpty_iff] at hp
        simp only at hb
        subst hb hp
        exact ⟨k, pty, o, c, rfl, hs, hl, hv, valIs_eq hvi, rfl⟩
      · cases h
    · cases h
  · cases h

theorem viewTarget?_some {P : Program} {b : Body} {c : ValueId} {T : TypeId} (h : viewTarget? P b c = some T) :
    ∃ cinfo tinfo kind, b.values[c]? = some cinfo ∧ P.types[cinfo.ty]? = some tinfo ∧
      tinfo.kind = .capability kind T := by
  simp only [viewTarget?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cinfo, hc, tinfo, ht, hk⟩ := h
  split at hk
  · next kind T' hkind =>
    cases hk
    exact ⟨cinfo, tinfo, kind, hc, ht, hkind⟩
  · cases hk

theorem viewLoad0Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    (h : viewLoad0Ok P b r a v place = some a') :
    ∃ c pty C o T, place = ⟨.capabilityTarget c, #[], pty⟩ ∧ a.cls c = some (.snap C) ∧ r.val c = some o ∧
      viewTarget? P b c = some T ∧ v < b.values.size ∧ r.val v = some o ∧ a' = { a with dN := (v, C) :: a.dN } := by
  obtain ⟨base, path, pty⟩ := place
  unfold viewLoad0Ok at h
  split at h
  · next c hb =>
    split at h
    · next C o hcls hval =>
      split at h
      · next hcond =>
        obtain ⟨hp, ht, hv, hvi⟩ := hcond
        cases h
        simp only [Array.isEmpty_iff] at hp
        simp only at hb
        subst hb hp
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
        exact ⟨c, pty, C, o, T, rfl, hcls, hval, hT, hv, valIs_eq hvi, rfl⟩
      · cases h
    · cases h
  · cases h

theorem capRef0Ok_some {isMut : Bool} {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId}
    {place : IR.Place} (h : capRef0Ok isMut P b r a v place = some a') :
    ∃ c pty T vc, place = ⟨.capabilityTarget c, #[], pty⟩ ∧ viewTarget? P b c = some T ∧
      v < b.values.size ∧ a' = { a with dN := (v, vc) :: a.dN } ∧
      (((a.cls c = some .zeroRef ∧ isMut = false) ∨ (∃ C, a.cls c = some (.snap C)) ∨
          (∃ sp, a.cls c = some (.stateRef sp))) ∧ r.val v = none ∧ vc = .erasedCap ∨
        (a.cls c = some .erasedCap ∧ r.val v = none ∧ vc = .erasedCap) ∨
        (∃ o, a.cls c = some .zeroRef ∧ isMut = false ∧ r.val c = some o ∧ r.val v = some o ∧
          vc = .zeroRef) ∨
        (∃ C o, a.cls c = some (.snap C) ∧ r.val c = some o ∧ r.val v = some o ∧ vc = .snap C) ∨
        (∃ sp o, a.cls c = some (.stateRef sp) ∧ r.val c = some o ∧ pinnedSpace P T sp = sp ∧
          r.val v = some o ∧ vc = .stateRef sp)) := by
  obtain ⟨base, path, pty⟩ := place
  unfold capRef0Ok at h
  cases base with
  | capabilityTarget c =>
    simp only at h
    cases hT : viewTarget? P b c with
    | none => simp [hT] at h
    | some T =>
      simp only [hT] at h
      split at h
      · next hcond =>
        obtain ⟨hp, hv⟩ := hcond
        simp only [Array.isEmpty_iff] at hp
        subst hp
        cases hcls : a.cls c with
        | none => simp [hcls] at h
        | some cls =>
          cases cls with
          | erasedCap =>
            simp only [hcls] at h
            split at h
            · next hvn =>
              cases h
              exact ⟨c, pty, T, .erasedCap, rfl, hT, hv, rfl, .inr (.inl ⟨hcls, valIs_eq hvn, rfl⟩)⟩
            · cases h
          | zeroRef =>
            simp only [hcls] at h
            split at h
            · simp at h
            · next hm =>
              have hmf : isMut = false := by simpa using hm
              split at h
              · next hvn =>
                cases h
                exact ⟨c, pty, T, .erasedCap, rfl, hT, hv, rfl, .inl ⟨.inl ⟨hcls, hmf⟩, valIs_eq hvn, rfl⟩⟩
              · cases hval : r.val c with
                | none => simp [hval] at h
                | some o =>
                  simp only [hval] at h
                  split at h
                  · next hvv =>
                    cases h
                    exact ⟨c, pty, T, .zeroRef, rfl, hT, hv, rfl,
                      .inr (.inr (.inl ⟨o, hcls, hmf, hval, valIs_eq hvv, rfl⟩))⟩
                  · cases h
          | snap C =>
            simp only [hcls] at h
            split at h
            · next hvn =>
              cases h
              exact ⟨c, pty, T, .erasedCap, rfl, hT, hv, rfl, .inl ⟨.inr (.inl ⟨C, hcls⟩), valIs_eq hvn, rfl⟩⟩
            · cases hval : r.val c with
              | none => simp [hval] at h
              | some o =>
                simp only [hval] at h
                split at h
                · next hvv =>
                  cases h
                  exact ⟨c, pty, T, .snap C, rfl, hT, hv, rfl,
                    .inr (.inr (.inr (.inl ⟨C, o, hcls, hval, valIs_eq hvv, rfl⟩)))⟩
                · cases h
          | stateRef sp =>
            simp only [hcls] at h
            split at h
            · next hvn =>
              cases h
              exact ⟨c, pty, T, .erasedCap, rfl, hT, hv, rfl, .inl ⟨.inr (.inr ⟨sp, hcls⟩), valIs_eq hvn, rfl⟩⟩
            · cases hval : r.val c with
              | none => simp [hval] at h
              | some o =>
                simp only [hval] at h
                split at h
                · next hcond' =>
                  simp only [beq_iff_eq] at hcond'
                  cases h
                  exact ⟨c, pty, T, .stateRef sp, rfl, hT, hv, rfl,
                    .inr (.inr (.inr (.inr ⟨sp, o, hcls, hval, hcond'.1, valIs_eq hcond'.2, rfl⟩)))⟩
                · cases h
          | _ => simp [hcls] at h
      · cases h
  | _ => simp at h

theorem viewLoad1Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {i : HStmt} (h : viewLoad1Ok P b r a v place i = some a') :
    ∃ c k pty u uty o Ck T Tinfo part, place = ⟨.capabilityTarget c, #[.field k], pty⟩ ∧
      i = ⟨[(u, uty)], .extractConst o k⟩ ∧ r.val c = some o ∧
      ((∃ Cs, a.cls c = some (.snap (.agg Cs)) ∧ Cs.get? k = some Ck) ∨
        (a.cls c = some (.snap .dynString) ∧ (k = 1 ∨ k = 2) ∧ Ck = .word 256 false)) ∧
      viewTarget? P b c = some T ∧ P.types[T]? = some Tinfo ∧
      (fieldTys Tinfo).bind (·[k]?) = some part ∧ v < b.values.size ∧ u ∉ a.dU ∧ r.val v = some (.var u) ∧
      a' = { a with dN := (v, Ck) :: a.dN, dU := u :: a.dU } := by
  obtain ⟨base, path, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold viewLoad1Ok at h
  split at h
  · next c k u uty o' k' hb hp hd hi =>
    split at h
    · next Cs o hcls hval =>
      split at h
      · next Ck hCk =>
        split at h
        · next hcond =>
          obtain ⟨ho, hk, ht, hv, hu, hvi⟩ := hcond
          cases h
          subst hk
          simp only at hb hd hi
          subst hb hd hi
          obtain ⟨l⟩ := path
          simp only at hp
          subst hp
          simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at ht
          obtain ⟨part, fs, ⟨T, hT, Tinfo, hTi, hfs⟩, hf⟩ := ht
          exact ⟨c, k', pty, u, uty, o, Ck, T, Tinfo, part, rfl, by rw [opEq_eq ho], hval,
            .inl ⟨Cs, hcls, hCk⟩, hT, hTi, by rw [hfs]; exact hf, hv, hu, valIs_eq hvi, rfl⟩
        · cases h
      · cases h
    · next o hcls hval =>
      split at h
      · next hcond =>
        obtain ⟨hk12, ho, hk, ht, hv, hu, hvi⟩ := hcond
        cases h
        subst hk
        simp only at hb hd hi
        subst hb hd hi
        obtain ⟨l⟩ := path
        simp only at hp
        subst hp
        simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at ht
        obtain ⟨part, fs, ⟨T, hT, Tinfo, hTi, hfs⟩, hf⟩ := ht
        exact ⟨c, k', pty, u, uty, o, .word 256 false, T, Tinfo, part, rfl, by rw [opEq_eq ho], hval,
          .inr ⟨hcls, hk12, rfl⟩, hT, hTi, by rw [hfs]; exact hf, hv, hu, valIs_eq hvi, rfl⟩
      · cases h
    · cases h
  · cases h

theorem slotLoad1Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {i : HStmt} (h : slotLoad1Ok P b r a v place i = some a') :
    ∃ k idx pty u uty o Cs Ci info Tinfo part, place = ⟨.root k, #[.field idx], pty⟩ ∧
      i = ⟨[(u, uty)], .extractConst o idx⟩ ∧ ssaSlot b r k = true ∧
      a.slots.slots.lookup k = some (o, .agg Cs) ∧ Cs.get? idx = some Ci ∧ b.roots[k]? = some info ∧
      P.types[info.ty]? = some Tinfo ∧ (fieldTys Tinfo).bind (·[idx]?) = some part ∧ v < b.values.size ∧
      u ∉ a.dU ∧ r.val v = some (.var u) ∧ a' = { a with dN := (v, Ci) :: a.dN, dU := u :: a.dU } := by
  obtain ⟨base, path, pty⟩ := place
  obtain ⟨dsts, inst⟩ := i
  unfold slotLoad1Ok at h
  split at h
  · next k idx u uty o' k' hb hp hd hi =>
    split at h
    · next o Cs hl =>
      split at h
      · next Ci hCi =>
        split at h
        · next hcond =>
          obtain ⟨hsl, ho, hk, ht, hv, hu, hvi⟩ := hcond
          cases h
          subst hk
          simp only at hb hd hi
          subst hb hd hi
          obtain ⟨l⟩ := path
          simp only at hp
          subst hp
          simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at ht
          obtain ⟨part, fs, ⟨info, hbk, Tinfo, hTi, hfs⟩, hf⟩ := ht
          exact ⟨k, k', pty, u, uty, o, Cs, Ci, info, Tinfo, part, rfl, by rw [opEq_eq ho], hsl, hl, hCi, hbk, hTi,
            by rw [hfs]; exact hf, hv, hu, valIs_eq hvi, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem stateField?_some {P : Program} {sp sp' : AddressSpace} {ty : TypeId} {i n : Nat}
    (h : stateField? P sp ty i = some (n, sp')) :
    stateSpace sp = true ∧ ∃ info part p, P.types[ty]? = some info ∧ (fieldTys info).bind (·[i]?) = some part ∧
      (info.storage.bind (·.fields)).bind (·[i]?) = some p ∧ newtype? info = none ∧
      (placementLane p).all (!·.partial) = true ∧ p.slot = n ∧ sp' = pinnedSpace P part sp := by
  unfold stateField? at h
  cases hsp : stateSpace sp
  · simp [hsp] at h
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    cases hi : P.types[ty]? <;> simp [hi] at h
    next info =>
    cases hft : (fieldTys info).bind (·[i]?) <;> simp [hft] at h
    next part =>
    cases hpl : (info.storage.bind (·.fields)).bind (·[i]?) <;> simp [hpl] at h
    next p =>
    obtain ⟨⟨hnt, hlane⟩, rfl, rfl⟩ := h
    exact ⟨rfl, info, part, p, rfl, hft, hpl, hnt, hlane, rfl, rfl⟩

theorem statePlaceBase?_some {P : Program} {b : Body} {r : FnRec} {a : Abs} {place : IR.Place}
    {sp0 : AddressSpace} {baseTy : TypeId} {baseOp : Fe.Sonatina.Operand}
    (h : statePlaceBase? P b r a place = some (sp0, baseTy, baseOp)) :
    (∃ k p info, place.base = .root k ∧ r.root k = some (.param p) ∧ b.roots[k]? = some info ∧
      (∃ bd, info.kind = .provider bd) ∧ sp0 = pinnedSpace P info.ty info.space ∧ baseTy = info.ty ∧
      baseOp = .var p) ∨
    (∃ c sp T, place.base = .capabilityTarget c ∧ a.cls c = some (.stateRef sp) ∧ r.val c = some baseOp ∧
      viewTarget? P b c = some T ∧ sp0 = pinnedSpace P T sp ∧ baseTy = T) := by
  unfold statePlaceBase? at h
  cases hbase : place.base with
  | root k =>
    simp only [hbase] at h
    cases hr : r.root k <;> simp [hr] at h
    next src =>
    cases src <;> try simp at h
    next p =>
    cases hbk : b.roots[k]? <;> simp [hbk] at h
    next info =>
    cases hkind : info.kind <;> (rw [hkind] at h; dsimp only at h)
    case localSlot | paramPlace | temporary | capabilityRepresentation => cases h
    case provider bd =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨k, p, info, rfl, hr, hbk, ⟨bd, hkind⟩, rfl, rfl, rfl⟩
  | capabilityTarget c =>
    simp only [hbase] at h
    cases hcls : a.cls c <;> simp [hcls] at h
    next cls =>
    cases cls <;> try simp at h
    next sp =>
    cases hval : r.val c <;> simp [hval] at h
    next o =>
    cases hT : viewTarget? P b c <;> simp [hT] at h
    next T =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inr ⟨c, sp, T, rfl, hcls, hval, hT, rfl, rfl⟩
  | deref _ => simp [hbase] at h

theorem statePlace0?_some {P : Program} {b : Body} {r : FnRec} {a : Abs} {place : IR.Place}
    {sp' : AddressSpace} {addrOp : Fe.Sonatina.Operand}
    (h : statePlace0? P b r a place = some (sp', addrOp)) :
    ∃ sp0 baseTy leaf, statePlaceBase? P b r a place = some (sp0, baseTy, addrOp) ∧
      walkState0? P sp0 baseTy place.path.toList = some (sp', leaf) := by
  unfold statePlace0? at h
  cases hb : statePlaceBase? P b r a place <;> simp [hb] at h
  next res =>
  rcases res with ⟨sp0, baseTy, ao⟩
  cases hw : walkState0? P sp0 baseTy place.path.toList <;> simp [hw] at h
  next res2 =>
  rcases res2 with ⟨sp'', leaf⟩
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨sp0, baseTy, leaf, rfl, hw⟩

theorem statePlaceOp?_some {P : Program} {b : Body} {r : FnRec} {a : Abs} {place : IR.Place}
    {sp' : AddressSpace} {baseOp offOp : Fe.Sonatina.Operand}
    (h : statePlaceOp? P b r a place = some (sp', baseOp, offOp)) :
    ∃ sp0 baseTy, statePlaceBase? P b r a place = some (sp0, baseTy, baseOp) ∧
      ((∃ leaf off, walkStateOff? P sp0 baseTy place.path.toList = some (sp', leaf, off) ∧
          off < 2 ^ 256 ∧ offOp = .imm 256 off) ∨
        (∃ leaf idx, walkStateArr? P sp0 baseTy place.path.toList = some (sp', leaf, idx) ∧
          indexOp? r a idx = some offOp)) := by
  unfold statePlaceOp? at h
  cases hb : statePlaceBase? P b r a place <;> simp [hb] at h
  next res =>
  rcases res with ⟨sp0, baseTy, bo⟩
  cases hw : walkStateOff? P sp0 baseTy place.path.toList with
  | some res2 =>
    rcases res2 with ⟨sp'', leaf, off⟩
    simp only [hw] at h
    split at h
    · next hlt =>
      cases h
      exact ⟨sp0, baseTy, rfl, .inl ⟨leaf, off, hw, hlt, rfl⟩⟩
    · cases h
  | none =>
    simp only [hw] at h
    cases ha : walkStateArr? P sp0 baseTy place.path.toList with
    | none => simp [ha] at h
    | some res2 =>
      rcases res2 with ⟨sp'', leaf, idx⟩
      simp only [ha, Option.map_eq_some_iff] at h
      obtain ⟨idxOp, hiop, heq⟩ := h
      cases heq
      exact ⟨sp0, baseTy, rfl, .inr ⟨leaf, idx, ha, hiop⟩⟩

theorem stateAddrAdd?_some {a : Abs} {baseOp offOp : Fe.Sonatina.Operand} {i1 : HStmt} {u1 : Nat}
    (h : stateAddrAdd? a baseOp offOp i1 = some u1) :
    ∃ ty1 a1 a2, i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ ∧
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) ∧
      u1 ∉ a.dU := by
  unfold stateAddrAdd? at h
  rcases i1 with ⟨dsts, inst⟩
  rcases dsts with _ | ⟨⟨u, ty1⟩, _ | _⟩
  · simp at h
  · cases inst with
    | base bi =>
      cases bi with
      | bin bop a1 a2 =>
        cases bop <;> simp at h
        obtain ⟨⟨hor, hu⟩, rfl⟩ := h
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ty1, a1, a2, rfl, .inl ⟨opEq_eq h1, opEq_eq h2⟩, hu⟩
        · exact ⟨ty1, a1, a2, rfl, .inr ⟨opEq_eq h1, opEq_eq h2⟩, hu⟩
      | _ => simp at h
    | _ => simp at h
  · simp at h

theorem stateLoadOk_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {i : HStmt} (h : stateLoadOk P b r a v place i = some a') :
    ∃ sp addrOp sg x eop aop, statePlace0? P b r a place = some (sp, addrOp) ∧ int256? P place.ty = some sg ∧
      valClass P b v = some (.word 256 sg) ∧ i = ⟨[(x, .int 256)], .base (.evm eop [aop])⟩ ∧
      ((sp = .storage ∧ eop = .sload) ∨ (sp = .transient ∧ eop = .tload)) ∧
      aop = addrOp ∧ v < b.values.size ∧ x ∉ a.dU ∧ r.val v = some (.var x) ∧
      a' = { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU } := by
  unfold stateLoadOk at h
  cases hsp : statePlace0? P b r a place
  · simp [hsp] at h
  next p =>
  simp only [hsp] at h
  rcases p with ⟨sp, addrOp⟩
  cases hsg : int256? P place.ty <;> simp [hsg] at h
  next sg =>
  cases hvc : valClass P b v <;> simp [hvc] at h
  next vc =>
  cases vc with
  | word wbits sg' =>
    by_cases hw256 : wbits = 256
    · subst hw256
      rcases i with ⟨dsts, inst⟩
      rcases dsts with _ | ⟨⟨x, ty⟩, _ | _⟩
      · simp at h
      · cases ty with
        | int bits =>
          by_cases hb256 : bits = 256
          · subst hb256
            cases inst with
            | base bi =>
              cases bi with
              | evm eop ops =>
                rcases ops with _ | ⟨aop, _ | _⟩
                · simp at h
                · simp only at h
                  split at h
                  · simp only [true_and] at h
                    split at h
                    · next hcond =>
                      obtain ⟨hsg', haop, hv, hu, hvi⟩ := hcond
                      cases h
                      subst hsg'
                      exact ⟨.storage, addrOp, sg', x, .sload, aop, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
                        opEq_eq haop, hv, hu, valIs_eq hvi, rfl⟩
                    · cases h
                  · simp only [true_and] at h
                    split at h
                    · next hcond =>
                      obtain ⟨hsg', haop, hv, hu, hvi⟩ := hcond
                      cases h
                      subst hsg'
                      exact ⟨.transient, addrOp, sg', x, .tload, aop, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩,
                        opEq_eq haop, hv, hu, valIs_eq hvi, rfl⟩
                    · cases h
                  · simp at h
                · simp at h
              | _ => simp at h
            | _ => simp at h
          · simp [hb256] at h
        | _ => simp at h
      · simp at h
    · simp [hw256] at h
  | _ => simp at h

theorem stateStoreOk_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {place : IR.Place} {op : Operand}
    {i : HStmt} (h : stateStoreOk P b r a place op i = some a') :
    ∃ sp addrOp sg sg' eop aop vop, statePlace0? P b r a place = some (sp, addrOp) ∧ int256? P place.ty = some sg ∧
      a.cls op.value = some (.word 256 sg') ∧ i = ⟨[], .base (.evm eop [aop, vop])⟩ ∧
      ((sp = .storage ∧ eop = .sstore) ∨ (sp = .transient ∧ eop = .tstore)) ∧
      aop = addrOp ∧ r.val op.value = some vop ∧ a' = a := by
  unfold stateStoreOk at h
  cases hsp : statePlace0? P b r a place
  · simp [hsp] at h
  next p =>
  simp only [hsp] at h
  rcases p with ⟨sp, addrOp⟩
  cases hsg : int256? P place.ty <;> simp [hsg] at h
  next sg =>
  cases hcls : a.cls op.value <;> simp [hcls] at h
  next vc =>
  cases vc with
  | word wbits sg' =>
    by_cases hw256 : wbits = 256
    · subst hw256
      rcases i with ⟨dsts, inst⟩
      cases dsts with
      | nil =>
        cases inst with
        | base bi =>
          cases bi with
          | evm eop ops =>
            rcases ops with _ | ⟨aop, _ | ⟨vop, _ | _⟩⟩
            · simp at h
            · simp at h
            · simp only at h
              split at h
              · simp only [true_and] at h
                split at h
                · next hcond =>
                  obtain ⟨haop, hvi⟩ := hcond
                  cases h
                  exact ⟨.storage, addrOp, sg, sg', .sstore, aop, vop, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
                    opEq_eq haop, valIs_eq hvi, rfl⟩
                · cases h
              · simp only [true_and] at h
                split at h
                · next hcond =>
                  obtain ⟨haop, hvi⟩ := hcond
                  cases h
                  exact ⟨.transient, addrOp, sg, sg', .tstore, aop, vop, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩,
                    opEq_eq haop, valIs_eq hvi, rfl⟩
                · cases h
              · simp at h
            · simp at h
          | _ => simp at h
        | _ => simp at h
      | cons _ _ => simp at h
    · simp [hw256] at h
  | _ => simp at h

theorem stateLoad2Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {i1 i2 : HStmt} (h : stateLoad2Ok P b r a v place i1 i2 = some a') :
    ∃ sp baseOp offOp sg u1 ty1 a1 a2 x eop aop,
      statePlaceOp? P b r a place = some (sp, baseOp, offOp) ∧ int256? P place.ty = some sg ∧
      valClass P b v = some (.word 256 sg) ∧
      i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ ∧
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) ∧
      u1 ∉ a.dU ∧
      i2 = ⟨[(x, .int 256)], .base (.evm eop [aop])⟩ ∧
      ((sp = .storage ∧ eop = .sload) ∨ (sp = .transient ∧ eop = .tload)) ∧
      aop = .var u1 ∧ v < b.values.size ∧ x ∉ u1 :: a.dU ∧ r.val v = some (.var x) ∧
      a' = { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: u1 :: a.dU } := by
  unfold stateLoad2Ok at h
  cases hsp : statePlaceOp? P b r a place
  · simp [hsp] at h
  next p =>
  simp only [hsp] at h
  rcases p with ⟨sp, baseOp, offOp⟩
  cases hsg : int256? P place.ty <;> simp [hsg] at h
  next sg =>
  cases hvc : valClass P b v <;> simp [hvc] at h
  next vc =>
  cases vc with
  | word wbits sg' =>
    by_cases hw256 : wbits = 256
    · subst hw256
      cases hadd : stateAddrAdd? a baseOp offOp i1 <;> simp [hadd] at h
      next u1 =>
      obtain ⟨ty1, a1, a2, rfl, hord, hu1⟩ := stateAddrAdd?_some hadd
      rcases i2 with ⟨dsts, inst⟩
      rcases dsts with _ | ⟨⟨x, ty2⟩, _ | _⟩
      · simp at h
      · cases ty2 with
        | int bits =>
          by_cases hb256 : bits = 256
          · subst hb256
            cases inst with
            | base bi =>
              cases bi with
              | evm eop ops =>
                rcases ops with _ | ⟨aop, _ | _⟩
                · simp at h
                · simp only at h
                  split at h
                  · simp only [true_and] at h
                    split at h
                    · next hcond =>
                      obtain ⟨rfl, haop, hv, hx, hvr⟩ := hcond
                      cases h
                      exact ⟨.storage, baseOp, offOp, sg', u1, ty1, a1, a2, x, .sload, aop, rfl, rfl, rfl, rfl, hord,
                        hu1, rfl, .inl ⟨rfl, rfl⟩, opEq_eq haop, hv, by simpa using hx, valIs_eq hvr, rfl⟩
                    · cases h
                  · simp only [true_and] at h
                    split at h
                    · next hcond =>
                      obtain ⟨rfl, haop, hv, hx, hvr⟩ := hcond
                      cases h
                      exact ⟨.transient, baseOp, offOp, sg', u1, ty1, a1, a2, x, .tload, aop, rfl, rfl, rfl, rfl, hord,
                        hu1, rfl, .inr ⟨rfl, rfl⟩, opEq_eq haop, hv, by simpa using hx, valIs_eq hvr, rfl⟩
                    · cases h
                  · simp at h
                · simp at h
              | _ => simp at h
            | _ => simp at h
          · simp [hb256] at h
        | _ => simp at h
      · simp at h
    · simp [hw256] at h
  | _ => simp at h

theorem stateStore2Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {place : IR.Place} {op : Operand}
    {i1 i2 : HStmt} (h : stateStore2Ok P b r a place op i1 i2 = some a') :
    ∃ sp baseOp offOp sg sg' u1 ty1 a1 a2 eop aop vop,
      statePlaceOp? P b r a place = some (sp, baseOp, offOp) ∧ int256? P place.ty = some sg ∧
      a.cls op.value = some (.word 256 sg') ∧
      i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ ∧
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) ∧
      u1 ∉ a.dU ∧
      i2 = ⟨[], .base (.evm eop [aop, vop])⟩ ∧
      ((sp = .storage ∧ eop = .sstore) ∨ (sp = .transient ∧ eop = .tstore)) ∧
      aop = .var u1 ∧ r.val op.value = some vop ∧
      a' = { a with dU := u1 :: a.dU } := by
  unfold stateStore2Ok at h
  cases hsp : statePlaceOp? P b r a place
  · simp [hsp] at h
  next p =>
  simp only [hsp] at h
  rcases p with ⟨sp, baseOp, offOp⟩
  cases hsg : int256? P place.ty <;> simp [hsg] at h
  next sg =>
  cases hcls : a.cls op.value <;> simp [hcls] at h
  next vc =>
  cases vc with
  | word wbits sg' =>
    by_cases hw256 : wbits = 256
    · subst hw256
      cases hadd : stateAddrAdd? a baseOp offOp i1 <;> simp [hadd] at h
      next u1 =>
      obtain ⟨ty1, a1, a2, rfl, hord, hu1⟩ := stateAddrAdd?_some hadd
      rcases i2 with ⟨dsts, inst⟩
      cases dsts with
      | nil =>
        cases inst with
        | base bi =>
          cases bi with
          | evm eop ops =>
            rcases ops with _ | ⟨aop, _ | ⟨vop, _ | _⟩⟩
            · simp at h
            · simp at h
            · simp only at h
              split at h
              · simp only [true_and] at h
                split at h
                · next hcond =>
                  obtain ⟨haop, hvi⟩ := hcond
                  cases h
                  exact ⟨.storage, baseOp, offOp, sg, sg', u1, ty1, a1, a2, .sstore, aop, vop, rfl, rfl, rfl, rfl, hord,
                    hu1, rfl, .inl ⟨rfl, rfl⟩, opEq_eq haop, valIs_eq hvi, rfl⟩
                · cases h
              · simp only [true_and] at h
                split at h
                · next hcond =>
                  obtain ⟨haop, hvi⟩ := hcond
                  cases h
                  exact ⟨.transient, baseOp, offOp, sg, sg', u1, ty1, a1, a2, .tstore, aop, vop, rfl, rfl, rfl, rfl, hord,
                    hu1, rfl, .inr ⟨rfl, rfl⟩, opEq_eq haop, valIs_eq hvi, rfl⟩
                · cases h
              · simp at h
            · simp at h
          | _ => simp at h
        | _ => simp at h
      | cons _ _ => simp at h
    · simp [hw256] at h
  | _ => simp at h

theorem provBorrow0Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {kind : BorrowKind} (h : provBorrowOk P b r a v place kind [] = some a') :
    (∃ k pty vp info sp', place.base = .root k ∧ place.ty = pty ∧ r.root k = some (.param vp) ∧
      b.roots[k]? = some info ∧ (∃ bd, info.kind = .provider bd) ∧ stateSpace info.space = true ∧
      ((place.path = #[] ∧ sp' = pinnedSpace P info.ty info.space) ∨
        ∃ i, place.path = #[.field i] ∧ stateField? P (pinnedSpace P info.ty info.space) info.ty i = some (0, sp')) ∧
      v < b.values.size ∧ r.val v = some (.var vp) ∧ a' = { a with dN := (v, .stateRef sp') :: a.dN }) ∨
    (∃ k pty info bd, place = ⟨.root k, #[], pty⟩ ∧ r.root k = some .erased ∧ b.roots[k]? = some info ∧
      info.kind = .provider bd ∧ bd.source = .rootProvider ∧ v < b.values.size ∧ r.val v = none ∧
      a' = { a with dN := (v, .erasedCap) :: a.dN }) ∨
    capRef0Ok (kind == .mut) P b r a v place = some a' := by
  unfold provBorrowOk at h
  cases hbase : place.base with
  | root k =>
    simp only [hbase] at h
    cases hr : r.root k <;> simp [hr] at h
    next src =>
    cases src <;> try simp at h
    case param vp =>
      cases hbk : b.roots[k]?
      · simp [hbk] at h
      next info =>
      simp only [hbk] at h
      cases hkind : info.kind <;> (rw [hkind] at h; dsimp only at h)
      case localSlot | paramPlace | temporary | capabilityRepresentation => cases h
      case provider bd =>
      split at h
      · next hsp =>
        rcases place with ⟨base, path, pty⟩
        simp only at hbase
        subst hbase
        rcases path with ⟨l⟩
        cases l with
        | nil =>
          simp only at h
          split at h
          · next hcond =>
            have ⟨hvs, hvi⟩ : v < b.values.size ∧ valIs r v (some (.var vp)) = true := by simpa using hcond
            cases h
            exact .inl ⟨k, pty, vp, info, pinnedSpace P info.ty info.space, rfl, rfl, hr, hbk, ⟨bd, hkind⟩, hsp,
              .inl ⟨rfl, rfl⟩, hvs, valIs_eq hvi, rfl⟩
          · cases h
        | cons step more =>
          cases step with
          | field i =>
            cases more with
            | nil =>
              simp only at h
              cases hsf : stateField? P (pinnedSpace P info.ty info.space) info.ty i with
              | none => simp [hsf] at h
              | some res =>
                rcases res with ⟨n, sp'⟩
                cases n with
                | zero =>
                  simp only [hsf] at h
                  split at h
                  · next hcond =>
                    have ⟨hvs, hvi⟩ : v < b.values.size ∧ valIs r v (some (.var vp)) = true := by simpa using hcond
                    cases h
                    exact .inl ⟨k, pty, vp, info, sp', rfl, rfl, hr, hbk, ⟨bd, hkind⟩, hsp,
                      .inr ⟨i, rfl, hsf⟩, hvs, valIs_eq hvi, rfl⟩
                  · cases h
                | succ _ => simp [hsf] at h
            | cons _ _ => simp at h
          | _ => simp at h
      · cases h
    case erased =>
      cases hbk : b.roots[k]?
      · simp [hbk] at h
      next info =>
      simp only [hbk] at h
      cases hkind : info.kind <;> simp [hkind] at h
      next bd =>
      cases hsrc : bd.source <;> simp [hsrc] at h
      obtain ⟨⟨⟨hp, hv⟩, hvi⟩, rfl⟩ := h
      rcases place with ⟨base, path, pty⟩
      simp only at hbase
      subst hbase hp
      exact .inr (.inl ⟨k, pty, info, bd, rfl, hr, hbk, hkind, hsrc, hv, valIs_eq hvi, rfl⟩)
  | capabilityTarget c => simp only [hbase] at h; exact .inr (.inr h)
  | deref _ => simp [hbase] at h

theorem stateBorrowBase?_some {P : Program} {b : Body} {r : FnRec} {a : Abs} {place : IR.Place}
    {sp : AddressSpace} {baseTy : TypeId} {baseOp : Fe.Sonatina.Operand}
    (h : stateBorrowBase? P b r a place = some (sp, baseTy, baseOp)) :
    (∃ k vp info, place.base = .root k ∧ r.root k = some (.param vp) ∧ b.roots[k]? = some info ∧
      (∃ bd, info.kind = .provider bd) ∧ stateSpace info.space = true ∧ sp = pinnedSpace P info.ty info.space ∧ baseTy = info.ty ∧
      baseOp = .var vp) ∨
    (∃ c sp₀ T, place.base = .capabilityTarget c ∧ a.cls c = some (.stateRef sp₀) ∧ stateSpace sp₀ = true ∧
      r.val c = some baseOp ∧ viewTarget? P b c = some T ∧ sp = pinnedSpace P T sp₀ ∧ baseTy = T) := by
  unfold stateBorrowBase? at h
  cases hbase : place.base with
  | root k =>
    simp only [hbase] at h
    cases hr : r.root k <;> simp [hr] at h
    next src =>
    cases src <;> try simp at h
    next vp =>
    cases hbk : b.roots[k]?
    · simp [hbk] at h
    next info =>
    simp only [hbk] at h
    cases hkind : info.kind <;> simp [hkind] at h
    next bd =>
    obtain ⟨hsp, rfl, rfl, rfl⟩ := h
    exact .inl ⟨k, vp, info, rfl, hr, hbk, ⟨bd, hkind⟩, hsp, rfl, rfl, rfl⟩
  | capabilityTarget c =>
    simp only [hbase] at h
    cases hcls : a.cls c <;> simp [hcls] at h
    next cls =>
    cases cls <;> try simp at h
    next sp₀ =>
    cases hval : r.val c <;> simp [hval] at h
    next o =>
    cases hT : viewTarget? P b c
    · simp [hT] at h
    next T =>
    simp only [hT] at h
    split at h
    · next hsp => cases h; exact .inr ⟨c, sp₀, baseTy, rfl, hcls, hsp, hval, hT, rfl, rfl⟩
    · cases h
  | deref _ => simp [hbase] at h

theorem provBorrow1Ok_some {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place}
    {kind : BorrowKind} {stU : HStmt} (h : provBorrowOk P b r a v place kind [stU] = some a') :
    ∃ sp sp' baseTy baseOp offOp u uty a1 a2,
      stateBorrowBase? P b r a place = some (sp, baseTy, baseOp) ∧
      stateBorrowOp? P r a sp baseTy place.path.toList = some (sp', offOp) ∧
      stU = ⟨[(u, uty)], .base (.bin .add a1 a2)⟩ ∧
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) ∧
      v < b.values.size ∧ u ∉ a.dU ∧ r.val v = some (.var u) ∧
      a' = { a with dN := (v, .stateRef sp') :: a.dN, dU := u :: a.dU } := by
  rcases stU with ⟨dsts, inst⟩
  unfold provBorrowOk at h
  rcases dsts with _ | ⟨⟨u, uty⟩, _ | _⟩
  · simp at h
  · cases inst with
    | base bi =>
      cases bi with
      | bin bop a1 a2 =>
        cases bop with
        | add =>
          simp only at h
          cases hbb : stateBorrowBase? P b r a place with
          | none => simp [hbb] at h
          | some res =>
            rcases res with ⟨sp, baseTy, baseOp⟩
            simp only [hbb] at h
            cases hsb : stateBorrowOp? P r a sp baseTy place.path.toList with
            | none => simp [hsb] at h
            | some sf =>
              rcases sf with ⟨sp', offOp⟩
              simp only [hsb] at h
              split at h
              · next hcond =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨hadd, hv⟩, hu⟩, hvi⟩ := hcond
                cases h
                refine ⟨sp, sp', baseTy, baseOp, offOp, u, uty, a1, a2, rfl, hsb, rfl, ?_, hv, hu,
                  valIs_eq hvi, rfl⟩
                rcases hadd with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
                · exact .inl ⟨opEq_eq ha1, opEq_eq ha2⟩
                · exact .inr ⟨opEq_eq ha1, opEq_eq ha2⟩
              · cases h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · simp at h

/-- What a slot statement no U instruction carries is (C8, C6, D4, S4a). -/
theorem slot0_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement}
    (hok : slotOk P b r a st [] = some a') :
    (∃ k pty op o c, st.kind = .store ⟨.root k, #[], pty⟩ op ∧ ssaSlot b r k = true ∧ a.cls op.value = some c ∧
      r.val op.value = some o ∧ c.cellFree = true ∧
      a' = { a with
        dN := slotSafeVals a.dN a.slots.extSnaps
        slots := {
          slots := (k, o, c) :: a.slots.slots.filter (·.1 != k)
          extSnaps := a.slots.extSnaps.filter fun v => ((slotSafeVals a.dN a.slots.extSnaps).lookup v).isSome } }) ∨
    (∃ v k pty mode o c, st.kind = .define v (.load ⟨.root k, #[], pty⟩ mode) ∧ ssaSlot b r k = true ∧
      a.slots.slots.lookup k = some (o, c) ∧ v < b.values.size ∧ r.val v = some o ∧
      a' = { a with dN := (v, c) :: a.dN }) ∨
    (∃ v k pty acc o c, st.kind = .define v (.makeView ⟨.root k, #[], pty⟩ acc) ∧ ssaSlot b r k = true ∧
      a.slots.slots.lookup k = some (o, c) ∧ v < b.values.size ∧ r.val v = some o ∧
      a' = { a with dN := (v, .snap c) :: a.dN }) ∨
    (∃ v place mode, st.kind = .define v (.load place mode) ∧ viewLoad0Ok P b r a v place = some a') ∨
    (∃ v place acc, st.kind = .define v (.makeView place acc) ∧ provBorrowOk P b r a v place .ref [] = some a') ∨
    (∃ v place kind prov, st.kind = .define v (.borrow place kind prov) ∧ provBorrowOk P b r a v place kind [] = some a') ∨
    (∃ acc, st.kind = .end acc ∧ a' = a) := by
  obtain ⟨id, kind⟩ := st
  cases kind with
  | store place op =>
    obtain ⟨k, pty, o, c, rfl, hs, hc, ho, hcf, rfl⟩ := slotStoreOk_some (by simpa [slotOk] using hok)
    exact .inl ⟨k, pty, op, o, c, rfl, hs, hc, ho, hcf, rfl⟩
  | define v e =>
    cases e
    all_goals simp only [slotOk] at hok
    all_goals try contradiction
    case load place mode =>
      split at hok
      · exact .inr (.inr (.inr (.inl ⟨v, place, mode, rfl, hok⟩)))
      · obtain ⟨k, pty, o, c, rfl, hs, hl, hv, hvi, rfl⟩ := slotReadOk_some hok
        exact .inr (.inl ⟨v, k, pty, mode, o, c, rfl, hs, hl, hv, hvi, rfl⟩)
    case makeView place acc =>
      split at hok
      · next a1 h1 =>
        cases hok
        obtain ⟨k, pty, o, c, rfl, hs, hl, hv, hvi, rfl⟩ := slotReadOk_some h1
        exact .inr (.inr (.inl ⟨v, k, pty, acc, o, c, rfl, hs, hl, hv, hvi, rfl⟩))
      · exact .inr (.inr (.inr (.inr (.inl ⟨v, place, acc, rfl, hok⟩))))
    case borrow place bkind prov =>
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, place, bkind, prov, rfl, hok⟩)))))
  | «end» acc =>
    simp only [slotOk, Option.some.injEq] at hok
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨acc, rfl, hok.symm⟩)))))
  | _ => simp [slotOk] at hok

/-! ## Soundness -/

theorem lookup_filter_ne {β : Type} {k k' : Nat} (h : k' ≠ k) :
    ∀ (l : List (Nat × β)), (l.filter (·.1 != k)).lookup k' = l.lookup k'
  | [] => rfl
  | (j, y) :: l => by
    by_cases hj : j = k
    · subst hj
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, List.lookup_cons]
      rw [lookup_filter_ne h l]
      have : (k' == j) = false := by simpa using h
      simp [this]
    · have hb : (j != k) = true := by simpa using hj
      simp only [List.filter_cons, hb, ite_true, List.lookup_cons]
      rw [lookup_filter_ne h l]

/-- Filtering a list by a predicate of its keys: a key's lookup, if the key passes. -/
theorem lookup_filter_key {β : Type} (q : Nat → Bool) (u : Nat) :
    ∀ (l : List (Nat × β)), (l.filter fun e => q e.1).lookup u = if q u then l.lookup u else none
  | [] => by simp
  | (j, y) :: l => by
    have ih := lookup_filter_key q u l
    by_cases hj : u = j
    · subst hj
      by_cases hq : q u <;> simp [hq, ih]
    · have hb : (u == j) = false := by simpa using hj
      by_cases hq : q j <;> simp [hq, List.lookup_cons, hb, ih]

private theorem countP_filter_key (q : ValueId → Bool) (u : ValueId) :
    ∀ l : List (ValueId × Class),
      (l.filter fun e => q e.1).countP (·.1 == u) = if q u then l.countP (·.1 == u) else 0
  | [] => by simp
  | (j, c) :: l => by
    have ih := countP_filter_key q u l
    by_cases hj : j = u
    · subst hj
      by_cases hq : q j <;> simp [hq, ih]
    · have hb : (j == u) = false := beq_false_of_ne hj
      by_cases hq : q j <;> simp [hq, hb, ih]

/-- A value `slotSafeVals` keeps: of the class it had, one that reads no promoted local slot cell. -/
theorem slotSafeVals_lookup {dN : List (ValueId × Class)} {extSnaps : List ValueId} {u : ValueId} {c : Class}
    (h : (slotSafeVals dN extSnaps).lookup u = some c) :
    dN.lookup u = some c ∧ slotSafeVal dN extSnaps u c = true := by
  unfold slotSafeVals at h
  rw [lookup_filter_key (fun u => (dN.lookup u).all (slotSafeVal dN extSnaps u))] at h
  split at h
  · next hq =>
    rw [h] at hq
    exact ⟨h, by simpa using hq⟩
  · cases h

private theorem valRel_setCell_slotSafe {G : W} {s : InterpState} {id : Nat} {y : Value}
    (hno : ∀ e ∈ G.objs, e.cell ≠ id) {c : Class} (hc : slotSafe c = true) {x : Value}
    {h : Option Fe.Sonatina.H.Val} (hr : ValRel G s c x h) : ValRel G (s.setCell id y) c x h := by
  cases c with
  | obj C =>
    cases x with
    | ref r =>
      cases r with
      | cell cid path =>
        cases h with
        | some hv =>
          cases hv with
          | ptr blk o =>
            obtain ⟨hnf, ⟨xv, hxv⟩, e, he, hcid, hblk, hpart⟩ := hr
            exact ⟨hnf, ⟨xv, by rw [setCell_ne (hcid ▸ hno e he)]; exact hxv⟩, e, he, hcid, hblk, hpart⟩
          | _ => exact hr
        | none => exact hr
      | _ => exact hr
    | _ => exact hr
  | _ => exact ValRel.cells _ (by simpa [slotSafe] using hc) hr

/-- A U value the roots read after a store to slot `k` of operand `o`: one they read before, or `o`'s. -/
theorem rootVars_store {r : FnRec} {x : SlotAbs} {k j : Nat} {o : Fe.Sonatina.Operand} {c : Class} {es : List ValueId}
    (h : j ∈ rootVars r { slots := (k, o, c) :: x.slots.filter (·.1 != k), extSnaps := es }) : j ∈ rootVars r x ∨ o = .var j := by
  unfold rootVars at h ⊢
  have rest : ∀ j', j' ∈ (x.slots.filter (·.1 != k)).filterMap (fun (y : RootId × Fe.Sonatina.Operand × Class) =>
      match y.2.1 with
      | .var j => some j
      | .imm .. => none) → j' ∈ r.roots.filterMap (fun (_, src) => match src with
        | .param p => some p
        | _ => none) ++ x.slots.filterMap (fun (y : RootId × Fe.Sonatina.Operand × Class) => match y.2.1 with
          | .var j => some j
          | .imm .. => none) := by
    intro j' hj'
    obtain ⟨y, hy, hj⟩ := List.mem_filterMap.mp hj'
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, (List.mem_filter.mp hy).1, hj⟩)
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_append_left _ h)
  · rw [List.filterMap_cons] at h
    cases o with
    | var j' =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (rest j h)
    | imm => exact .inl (rest j h)

/-- A value related as a view: a reference to a part of a cell, the part related under the view's class. -/
theorem ValRel.snap_inv {G : W} {s : InterpState} {C : Class} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.snap C) x h) :
    ∃ id p y z, x = .ref (.cell id p) ∧ s.cells[id]? = some (some y) ∧ y.get p = .ok z ∧ ValRel G s C z h := by
  cases x with
  | ref r => cases r with
    | cell id p =>
      obtain ⟨_, y, z, hy, hz, hr'⟩ := hr
      exact ⟨id, p, y, z, rfl, hy, hz, hr'⟩
    | _ => cases h with
      | none => exact False.elim hr
      | some v => cases v <;> exact False.elim hr
  | _ => cases h with
    | none => exact False.elim hr
    | some v => cases v <;> exact False.elim hr

/-- A value related as an unread reference: a reference at no entry lane, held as an object reference. -/
theorem ValRel.zeroRef_inv {G : W} {s : InterpState} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s .zeroRef x h) :
    ∃ r blk off, x = .ref r ∧ plainRef r = true ∧ h = some (.ptr blk off) := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> exact False.elim hr
    | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases v with
      | ptr blk off => exact ⟨r, blk, off, rfl, hr, rfl⟩
      | _ => cases r <;> exact False.elim hr
    | _ => cases v <;> exact False.elim hr

/-- A value related as a state reference: a whole-slot reference in that space, held as the slot word. -/
theorem ValRel.stateRef_inv {G : W} {s : InterpState} {sp : AddressSpace} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.stateRef sp) x h) :
    ∃ a, x = .ref (.host sp a none) ∧ h = some (.int 256 a) := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> exact False.elim hr
    | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases r with
      | host sp' a lane => cases v with
        | int b a' =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
          exact ⟨a', rfl, rfl⟩
        | _ => exact False.elim hr
      | _ => cases v <;> exact False.elim hr
    | _ => cases v <;> exact False.elim hr

theorem entryLane?_wholeRef_pinRef {P : Program} {T : TypeId} {r : Ref} (h : entryLane? r = false) :
    entryLane? (wholeRef (pinRef P T r)) = false := by
  cases r with
  | cell id p => rfl
  | host sp a lane =>
    simp only [pinRef, wholeRef]
    cases lane with
    | none => rfl
    | some l => by_cases lp : l.partial <;> simp [lp, entryLane?]
  | entryLane _ _ _ _ _ _ _ => simp [entryLane?] at h

/-- A value related as an aggregate: an aggregate held as one, field by field. -/
theorem ValRel.agg_inv {G : W} {s : InterpState} {Cs : Fields} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.agg Cs) x h) :
    ∃ xs hs, x = .agg xs ∧ h = some (.agg hs) ∧ FieldsRel G s Cs xs.toList hs := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> exact False.elim hr
    | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> exact False.elim hr
    | agg xs => cases v with
      | agg hs => exact ⟨xs, hs, rfl, rfl, hr⟩
      | _ => exact False.elim hr
    | _ => cases v <;> exact False.elim hr

/-- Field `i` of related fields, under its class. -/
theorem FieldsRel.get {G : W} {s : InterpState} :
    ∀ {cs : Fields} {xs : List Value} {hs : List Fe.Sonatina.H.Val} {i : Nat} {c : Class},
      FieldsRel G s cs xs hs → cs.get? i = some c → ∃ x h, xs[i]? = some x ∧ hs[i]? = some h ∧ ValRel G s c x (some h)
  | .nil, _, _, _, _, _, hc => by simp [Fields.get?] at hc
  | .cons _ _, [], _, _, _, hr, _ => False.elim hr
  | .cons _ _, _ :: _, [], _, _, hr, _ => False.elim hr
  | .cons c cs, x :: xs, h :: hs, 0, c', hr, hc => by
    simp only [Fields.get?, Option.some.injEq] at hc
    subst hc
    exact ⟨x, h, rfl, rfl, hr.1⟩
  | .cons _ cs, _ :: xs, _ :: hs, i + 1, c', hr, hc => by
    simp only [Fields.get?] at hc
    exact FieldsRel.get (cs := cs) (xs := xs) (hs := hs) (i := i) hr.2 hc

/-- C6 with no U instruction: the whole of what the view reaches, which U holds as the view. -/
theorem viewLoad0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {id v : Nat}
    {place : IR.Place} {mode : ReadMode} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : viewLoad0Ok P b r a v place = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.load place mode)⟩) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨c, pty, C, o, T, rfl, hcls, hval, hT, hv, hvv, rfl⟩ := viewLoad0Ok_some hok
  obtain ⟨xc, hxc, hrc⟩ := hinv.vals c _ hcls
  rw [hval, Option.bind_some] at hrc
  obtain ⟨cid, p, y, z, rfl, hy, hz, hrz⟩ := ValRel.snap_inv hrc
  obtain ⟨cinfo, tinfo, kind, hci, hti, hk⟩ := viewTarget?_some hT
  have hv' : v < fr.env.size := hinv.envSize ▸ hv
  refine ⟨G, s, w, (fr.setVal v z).succ, W.le_refl G, CellsKeep.refl _ s G,
    steps_loadView0 P host I hat hxc (hinv.body ▸ hci) hti hk hy hz hv' (rest := rest), rfl, rfl,
    Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [hvv]; exact hrz) ?_, hrel⟩
  intro j hj
  rw [hvv] at hj
  exact hinv.rho c _ hcls j (hval.trans hj)

/-- Shared soundness of `capRef0Ok` for both `makeView` (`isMut = false`) and `borrow` (`isMut = (kind == .mut)`). -/
theorem capRef0_sound {isMut : Bool} {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v : ValueId}
    {place : IR.Place} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : capRef0Ok isMut P b r a v place = some a') (hinv : Inv G s base P b r fr env a)
    (hsteps : ∀ {c : Nat} {pty : TypeId} {cinfo : ValueInfo} {tinfo : TypeInfo} {kind : CapabilityKind} {T : TypeId} {ref : Ref},
      place = ⟨.capabilityTarget c, #[], pty⟩ → fr.env[c]? = some (some (.ref ref)) →
      fr.body.values[c]? = some cinfo → P.types[cinfo.ty]? = some tinfo → tinfo.kind = .capability kind T →
      (∀ sp slot off get set ty p, ref ≠ .entryLane sp slot off get set ty p) →
      (isMut = true → packedLane? (pinRef P T ref) = false) → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P T ref)))).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨c, pty, T, vc, rfl, hT, hv, rfl, hcase⟩ := capRef0Ok_some hok
  obtain ⟨cinfo, tinfo, kind, hci, hti, hk⟩ := viewTarget?_some hT
  have hv' : v < fr.env.size := hinv.envSize ▸ hv
  rcases hcase with ⟨hcls, hvn, rfl⟩ | ⟨hcls, hvn, rfl⟩ | ⟨o, hcls, hmf, hvc, hvv, rfl⟩ |
      ⟨C, o, hcls, hvc, hvv, rfl⟩ | ⟨sp, o, hcls, hvc, hpin, hvv, rfl⟩
  · have href : ∃ ref : Ref, fr.env[c]? = some (some (.ref ref)) ∧ plainRef ref = true := by
      rcases hcls with ⟨hcls, _⟩ | ⟨C, hcls⟩ | ⟨sp, hcls⟩
      · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c .zeroRef hcls
        obtain ⟨ref, _, _, rfl, hpl, _⟩ := ValRel.zeroRef_inv hrc
        exact ⟨ref, hxc, hpl⟩
      · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.snap C) hcls
        obtain ⟨cid, p, _, _, rfl, -⟩ := ValRel.snap_inv hrc
        exact ⟨.cell cid p, hxc, rfl⟩
      · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.stateRef sp) hcls
        obtain ⟨addr, rfl, -⟩ := ValRel.stateRef_inv hrc
        exact ⟨.host sp addr none, hxc, rfl⟩
    obtain ⟨ref, hxc, hpl⟩ := href
    obtain ⟨hlane, hpack, hpl'⟩ := plainRef_wholeRef_pinRef (P := P) (ty := T) hpl
    refine ⟨G, s, w, (fr.setVal v (.ref (wholeRef (pinRef P T ref)))).succ, W.le_refl G, CellsKeep.refl _ s G,
      hsteps rfl hxc (hinv.body ▸ hci) hti hk (fun _ _ _ _ _ _ _ he => by subst he; simp [entryLane?] at hlane)
        (fun _ => hpack) hv',
      rfl, rfl, Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [hvn]; exact hpl') ?_, hrel⟩
    intro j hj
    rw [hvn] at hj
    cases hj
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c .erasedCap hcls
    obtain ⟨ref, rfl, _, hpl⟩ := ValRel.erasedCap_inv hrc
    obtain ⟨hlane, hpack, hpl'⟩ := plainRef_wholeRef_pinRef (P := P) (ty := T) hpl
    refine ⟨G, s, w, (fr.setVal v (.ref (wholeRef (pinRef P T ref)))).succ, W.le_refl G, CellsKeep.refl _ s G,
      hsteps rfl hxc (hinv.body ▸ hci) hti hk (fun _ _ _ _ _ _ _ he => by subst he; simp [entryLane?] at hlane)
        (fun _ => hpack) hv',
      rfl, rfl, Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [hvn]; exact hpl') ?_, hrel⟩
    intro j hj
    rw [hvn] at hj
    cases hj
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c .zeroRef hcls
    rw [hvc, Option.bind_some] at hrc
    obtain ⟨ref, blk', off, rfl, hpl, hev⟩ := ValRel.zeroRef_inv hrc
    obtain ⟨hlane, hpack, hpl'⟩ := plainRef_wholeRef_pinRef (P := P) (ty := T) hpl
    refine ⟨G, s, w, (fr.setVal v (.ref (wholeRef (pinRef P T ref)))).succ, W.le_refl G, CellsKeep.refl _ s G,
      hsteps rfl hxc (hinv.body ▸ hci) hti hk (fun _ _ _ _ _ _ _ he => by subst he; simp [entryLane?] at hlane)
        (fun _ => hpack) hv',
      rfl, rfl, Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_, hrel⟩
    · rw [hvv, Option.bind_some, hev]
      exact hpl'
    · intro j hj
      rw [hvv] at hj
      exact hinv.rho c .zeroRef hcls j (hvc.trans hj)
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.snap C) hcls
    rw [hvc, Option.bind_some] at hrc
    obtain ⟨cid, p, y, z, rfl, hy, hz, hrz⟩ := ValRel.snap_inv hrc
    refine ⟨G, s, w, (fr.setVal v (.ref (.cell cid p))).succ, W.le_refl G, CellsKeep.refl _ s G,
      hsteps rfl hxc (hinv.body ▸ hci) hti hk (fun _ _ _ _ _ _ _ he => nomatch he) (fun _ => rfl) hv',
      rfl, rfl, Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_, hrel⟩
    · rw [hvv, Option.bind_some]
      exact hrc
    · intro j hj
      rw [hvv] at hj
      exact hinv.rho c (.snap C) hcls j (hvc.trans hj)
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.stateRef sp) hcls
    rw [hvc, Option.bind_some] at hrc
    obtain ⟨addr, rfl, hev⟩ := ValRel.stateRef_inv hrc
    have hwhole : wholeRef (pinRef P T (.host sp addr none)) = .host sp addr none := by
      simp [pinRef, wholeRef, hpin]
    refine ⟨G, s, w, (fr.setVal v (.ref (.host sp addr none))).succ, W.le_refl G, CellsKeep.refl _ s G,
      hwhole ▸ hsteps rfl hxc (hinv.body ▸ hci) hti hk (fun _ _ _ _ _ _ _ he => nomatch he)
        (fun _ => by simp [pinRef, packedLane?]) hv',
      rfl, rfl, Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_, hrel⟩
    · rw [hvv, Option.bind_some, hev]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro j hj
      rw [hvv] at hj
      exact hinv.rho c (.stateRef sp) hcls j (hvc.trans hj)

/-- C9 with no U instruction: a view of a capability target (`zeroRef`, `snap C`, `stateRef sp`, or erased `v`). -/
theorem capView0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {id v : Nat}
    {place : IR.Place} {acc : ViewAccess} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : capView0Ok P b r a v place = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.makeView place acc)⟩) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) :=
  capRef0_sound hok hinv (fun hpl hxc hci hti hk hlane _ hv' =>
    steps_capView0 P host I (hpl ▸ hat) hxc hci hti hk hlane hv' (rest := rest)) hrel

/-- Shared `extractConst` step for `viewLoad1_sound` and `slotLoad1_sound`. -/
theorem extractConst_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs}
    {v u k : Nat} {uty : Fe.Sonatina.Ty} {oc : Fe.Sonatina.Operand} {Ck : Class} {xk : Value}
    {hvk : Fe.Sonatina.H.Val} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hstep : stepInst S.ctx I env hs (.extractConst oc k) = .ok [hvk] hs)
    (hrun : InstRun S I env hs ⟨[(u, uty)], .extractConst oc k⟩ o) (hinv : Inv G s base P b r fr env a)
    (hv : v < b.values.size) (hu : u ∉ a.dU) (hvu : r.val v = some (.var u)) (hrk : ValRel G s Ck xk (some hvk))
    (hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v xk).succ :: rest⟩ s w) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr { a with dN := (v, Ck) :: a.dN, dU := u :: a.dU } 1 o := by
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    simp only [Fe.Sonatina.H.IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, (fr.setVal v xk).succ, W.le_refl G, CellsKeep.refl _ s G, hsteps, rfl, rfl,
      Inv.setVal hinv (fun j hj => insert_ne (fun he => hu (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvu]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hrk
    · intro j hj
      rw [hvu] at hj
      cases hj
      exact List.mem_cons_self
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-- C6 with one U instruction: field `k` of what the view reaches, against `extract_value` of what U holds for
    it. -/
theorem viewLoad1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {place : IR.Place} {mode : ReadMode} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : viewLoad1Ok P b r a v place i = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.load place mode)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨c, k, pty, u, uty, oc, Ck, T, Tinfo, part, rfl, rfl, hval, hclsCase, hT, hTi, hf, hv, hu, hvu, rfl⟩ :=
    viewLoad1Ok_some hok
  obtain ⟨cinfo, tinfo, kind, hci, hti, hkind⟩ := viewTarget?_some hT
  rcases hclsCase with ⟨Cs, hcls, hCk⟩ | ⟨hcls, hk12, rfl⟩
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c _ hcls
    rw [hval, Option.bind_some] at hrc
    obtain ⟨cid, p, y, z, rfl, hy, hz, hrz⟩ := ValRel.snap_inv hrc
    obtain ⟨xs, hvs, rfl, heo, hfr⟩ := ValRel.agg_inv hrz
    obtain ⟨xk, hvk, hxk, hhk, hrk⟩ := FieldsRel.get hfr hCk
    have hstep : stepInst S.ctx I env hs (.extractConst oc k) = .ok [hvk] hs := by
      simp only [stepInst, heo, hhk]
    have hg : y.get (p ++ [.field k]) = .ok xk := by
      rw [Value.get_append, hz]
      have hxk' : xs[k]? = some xk := by simpa using hxk
      show (Value.agg xs).get [.field k] = .ok xk
      simp only [Value.get, hxk']
      rfl
    exact extractConst_sound hstep hrun hinv hv hu hvu hrk
      (steps_loadView1 P host I hat hxc (hinv.body ▸ hci) hti hkind hTi hf hy hg (hinv.envSize ▸ hv) (rest := rest)) hrel
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c _ hcls
    rw [hval, Option.bind_some] at hrc
    obtain ⟨cid, p, y, z, rfl, hy, hz, hrz⟩ := ValRel.snap_inv hrc
    cases hze : evalOp env oc with
    | none => rw [hze] at hrz; cases z with | ref r => cases r <;> exact False.elim hrz | _ => exact False.elim hrz
    | some hvU =>
      rw [hze] at hrz
      cases z with
      | agg xs =>
        cases hvU with
        | agg hvs =>
          obtain ⟨ptrN, lenN, encN, blk, off, lenU, encU, e, rfl, rfl, -, -, -, rfl, rfl, hsz, -, hlt, -⟩ := hrz
          have hlenLt : lenU < 2 ^ 256 := by omega
          rcases hk12 with rfl | rfl
          · have hstep : stepInst S.ctx I env hs (.extractConst oc 1) = .ok [.int 256 lenU] hs := by
              simp [stepInst, hze]
            have hg : y.get (p ++ [.field 1]) = .ok (.int (lenU : Int)) := by
              rw [Value.get_append, hz]; rfl
            have hrk : ValRel G s (.word 256 false) (.int (lenU : Int)) (some (.int 256 lenU)) := by
              refine ⟨rfl, ?_, by decide, ?_⟩
              · simp [Sem.IntTy.pattern]; omega
              · simp [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max]; omega
            exact extractConst_sound hstep hrun hinv hv hu hvu hrk
              (steps_loadView1 P host I hat hxc (hinv.body ▸ hci) hti hkind hTi hf hy hg (hinv.envSize ▸ hv) (rest := rest)) hrel
          · have hstep : stepInst S.ctx I env hs (.extractConst oc 2) = .ok [.int 256 encU] hs := by
              simp [stepInst, hze]
            have hg : y.get (p ++ [.field 2]) = .ok (.int (encU : Int)) := by
              rw [Value.get_append, hz]; rfl
            have hrk : ValRel G s (.word 256 false) (.int (encU : Int)) (some (.int 256 encU)) := by
              refine ⟨rfl, ?_, by decide, ?_⟩
              · simp [Sem.IntTy.pattern]; omega
              · simp [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max]; omega
            exact extractConst_sound hstep hrun hinv hv hu hvu hrk
              (steps_loadView1 P host I hat hxc (hinv.body ▸ hci) hti hkind hTi hf hy hg (hinv.envSize ▸ hv) (rest := rest)) hrel
        | _ => exact False.elim hrz
      | ref r => cases r <;> cases hvU <;> exact False.elim hrz
      | _ => cases hvU <;> exact False.elim hrz

/-- C8 field load: field `idx` of a promoted aggregate slot, against `extract_value` of the slot's operand. -/
theorem slotLoad1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {place : IR.Place} {mode : ReadMode} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : slotLoad1Ok P b r a v place i = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.load place mode)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨k, idx, pty, u, uty, oc, Cs, Ci, info, Tinfo, part, rfl, rfl, hsl, hl, hCi, hbk, hTi, hf, hv, hu, hvu, rfl⟩ :=
    slotLoad1Ok_some hok
  obtain ⟨-, info', hk', -⟩ := ssaSlot_kind hsl
  rw [hk'] at hbk
  cases hbk
  obtain ⟨cid, hfr, -, -, -, hcont⟩ := hinv.roots.slots k hsl
  obtain ⟨-, y, hy, hry⟩ := hcont oc (.agg Cs) hl
  obtain ⟨xs, hvs, rfl, heo, hfr'⟩ := ValRel.agg_inv hry
  obtain ⟨xi, hvi, hxi, hhi, hri⟩ := FieldsRel.get hfr' hCi
  have hstep : stepInst S.ctx I env hs (.extractConst oc idx) = .ok [hvi] hs := by
    simp only [stepInst, heo, hhi]
  have hg : Value.get (.agg xs) [.field idx] = .ok xi := by
    have hxi' : xs[idx]? = some xi := by simpa using hxi
    simp only [Value.get, hxi']
    rfl
  exact extractConst_sound hstep hrun hinv hv hu hvu hri
    (steps_loadCell1 P host I hat (hinv.body ▸ hk') hfr hTi hf hy hg (hinv.envSize ▸ hv) (rest := rest)) hrel

/-- `statePlaceBase?` gives the spec's `placeBase` and the U slot address. -/
theorem statePlaceBase?_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {place : IR.Place} {sp0 : AddressSpace} {baseTy : TypeId} {baseOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (h : statePlaceBase? P b r a place = some (sp0, baseTy, baseOp)) :
    ∃ ad, (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp0 ad none, baseTy, place.path.toList, fr) ∧ evalOp env baseOp = some (.int 256 ad) := by
  rcases statePlaceBase?_some h with ⟨k, p, info, hb, hr, hbk, hprov, rfl, rfl, rfl⟩ |
      ⟨c, sp₀, T, hb, hcls, hvc, hT, rfl, rfl⟩
  · obtain ⟨ref, hfr, hrelp⟩ := hinv.roots.param hbk hr hprov
    obtain ⟨ad, rfl, henv⟩ := valRel_stateRef hrelp
    refine ⟨ad, ?_, henv⟩
    simp only [placeBase, hb, hinv.body ▸ hbk, expectSome_some, pure_bind, hfr, pinRef]
  · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.stateRef sp₀) hcls
    rw [hvc, Option.bind_some] at hrc
    obtain ⟨ad, rfl, hev⟩ := ValRel.stateRef_inv hrc
    obtain ⟨cinfo, tinfo, kind, hci, hti, hk⟩ := viewTarget?_some hT
    refine ⟨ad, ?_, hev⟩
    have hsel : (selectAccess P fr (.ref (.host sp₀ ad none)) cinfo.ty place.path.toList : InterpM Env World _) =
        pure (.ref (.host sp₀ ad none), cinfo.ty, place.path.toList) := by
      cases place.path.toList with
      | nil => rfl
      | cons step more => simp [selectAccess, Fold.typeInfo_eq hti, hk]
    simp only [placeBase, hb, Frame.value, hxc, Frame.valueTy, hinv.body ▸ hci, expectSome_some, map_pure, pure_bind,
      hsel, Fold.typeInfo_eq hti, hk, pinRef]

/-- `statePlace0?` gives the spec's `placeBase`, `walkState0?` and the U slot address. -/
theorem statePlace0?_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {place : IR.Place} {sp' : AddressSpace} {addrOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (h : statePlace0? P b r a place = some (sp', addrOp)) :
    ∃ sp ad baseTy leaf, (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp ad none, baseTy, place.path.toList, fr) ∧
      walkState0? P sp baseTy place.path.toList = some (sp', leaf) ∧ evalOp env addrOp = some (.int 256 ad) := by
  obtain ⟨sp0, baseTy, leaf, hb, hw⟩ := statePlace0?_some h
  obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hb
  exact ⟨sp0, ad, baseTy, leaf, hbase, hw, hev⟩

private theorem indexNat_env_eq {fr fr' : Frame} {idx : Index} (h : fr'.env = fr.env) :
    (indexNat fr' idx : InterpM Env World Nat) = indexNat fr idx := by
  cases idx <;> simp [indexNat, Frame.value, h]

/-- `indexOp?` gives `indexNat` and the U offset operand evaluation under `Inv`. -/
theorem indexOp?_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {idx : Index} {idxOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (h : indexOp? r a idx = some idxOp) :
    ∃ off, off < 2 ^ 256 ∧ evalOp env idxOp = some (.int 256 off) ∧
      (indexNat fr idx : InterpM Env World Nat) = pure off := by
  cases idx with
  | const k =>
    simp only [indexOp?] at h
    split at h
    · next hlt => cases h; exact ⟨k, hlt, by simp [evalOp], rfl⟩
    · cases h
  | value v =>
    simp only [indexOp?] at h
    cases hcls : a.cls v with
    | none => simp [hcls] at h
    | some c =>
      cases c with
      | word bits sg =>
        cases sg with
        | true => simp [hcls] at h
        | false =>
          cases hrv : r.val v with
          | none => simp [hcls, hrv] at h
          | some op =>
            simp only [hcls, hrv] at h
            split at h
            · next hb =>
              cases h
              simp only [beq_iff_eq] at hb
              subst hb
              obtain ⟨x, hx, hr⟩ := hinv.vals v (.word 256 false) hcls
              rw [hrv, Option.bind_some] at hr
              obtain ⟨n, rfl, hev⟩ := valRel_word256 hr
              have hf : (Sem.IntTy.mk 256 false).fits n = true := by
                rw [hev] at hr
                exact hr.2.2.2
              have hf' : 0 ≤ n ∧ n < (2 ^ 256 : Int) := by
                simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq] at hf
                omega
              have hpat : (Sem.IntTy.mk 256 false).pattern n = n.toNat := by
                simp only [Sem.IntTy.pattern]
                rw [Int.emod_eq_of_lt hf'.1 (by exact_mod_cast hf'.2)]
              refine ⟨n.toNat, by omega, ?_, ?_⟩
              · simpa [hpat] using hev
              · simp [indexNat, Fold.value_eq hx, hf'.1]
            · cases h
      | _ => simp [hcls] at h

/-- `statePlaceOp?` gives the spec's `placeBase`, `walkPlain`, `stateSpace sp'`, and U's base and offset operands. -/
theorem statePlaceOp?_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {place : IR.Place} {sp' : AddressSpace} {baseOp offOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (h : statePlaceOp? P b r a place = some (sp', baseOp, offOp)) :
    ∃ sp ad off baseTy leaf,
      (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
        pure (.host sp ad none, baseTy, place.path.toList, fr) ∧
      (∀ fr' : Frame, fr'.env = fr.env →
        (walkPlain P fr' (.host sp ad none) baseTy place.path.toList : InterpM Env World _) =
          pure (.host sp' (modIf (!place.path.toList.isEmpty) (ad + off)) none, leaf, [])) ∧
      stateSpace sp' = true ∧ evalOp env baseOp = some (.int 256 ad) ∧ evalOp env offOp = some (.int 256 off) := by
  obtain ⟨sp0, baseTy, hb, hwalk⟩ := statePlaceOp?_some h
  obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hb
  rcases hwalk with ⟨leaf, off, hw, _, rfl⟩ | ⟨leaf, idx, ha, hiop⟩
  · exact ⟨sp0, ad, off, baseTy, leaf, hbase, fun _ _ => walkPlain_stateOff P hw,
      (walkStateOff?_space hw).2, hev, by simp [evalOp]⟩
  · obtain ⟨off, -, hevOff, hn⟩ := indexOp?_inv hinv hiop
    have hne : place.path.toList.isEmpty = false := walkStateArr?_nonempty ha
    refine ⟨sp0, ad, off, baseTy, leaf, hbase, fun fr' hfr' => ?_, (walkStateArr?_space ha).2, hev, hevOff⟩
    simpa [modIf, hne] using walkPlain_stateArr P ha (by rw [indexNat_env_eq hfr', hn])

/-- `stateBorrowOp?` gives `walkPlain`, `stateSpace sp'`, `lane`, non-empty path, and U's offset operand evaluation. -/
theorem stateBorrowOp?_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {sp sp' : AddressSpace} {ad : Nat} {baseTy : TypeId} {path : List Step}
    {offOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (hsp : stateSpace sp = true)
    (h : stateBorrowOp? P r a sp baseTy path = some (sp', offOp)) :
    ∃ off leaf lane, path.isEmpty = false ∧ stateSpace sp' = true ∧ lane.all (!·.partial) = true ∧
      evalOp env offOp = some (.int 256 off) ∧
      (∀ fr' : Frame, fr'.env = fr.env →
        (walkPlain P fr' (.host sp ad none) baseTy path : InterpM Env World _) =
          pure (.host sp' ((ad + off) % wordMod) lane, leaf, [])) := by
  have walkArr : ∀ {sp'' leaf idx},
      walkStateArr? P sp baseTy path = some (sp'', leaf, idx) →
      indexOp? r a idx = some offOp →
      sp'' = sp' →
      path.isEmpty = false →
      ∃ off leaf lane, path.isEmpty = false ∧ stateSpace sp' = true ∧ lane.all (!·.partial) = true ∧
        evalOp env offOp = some (.int 256 off) ∧
        (∀ fr' : Frame, fr'.env = fr.env →
          (walkPlain P fr' (.host sp ad none) baseTy path : InterpM Env World _) =
            pure (.host sp' ((ad + off) % wordMod) lane, leaf, [])) := by
    intro sp'' leaf idx ha hiop hspEq hne
    subst hspEq
    obtain ⟨off, -, hevOff, hn⟩ := indexOp?_inv hinv hiop
    exact ⟨off, leaf, none, hne, (walkStateArr?_space ha).2, rfl, hevOff, fun fr' hfr' =>
      walkPlain_stateArr P ha (by rw [indexNat_env_eq hfr', hn])⟩
  cases path with
  | nil => simp [stateBorrowOp?, walkStateArr?] at h
  | cons step rest =>
    cases step with
    | field i =>
      cases rest with
      | nil =>
        simp only [stateBorrowOp?, Option.map_eq_some_iff] at h
        obtain ⟨⟨n, sp''⟩, hsf, heq⟩ := h
        cases heq
        obtain ⟨hspPin, tinfo, part, p, hT, hft, hfp, hnt, hlane, rfl, rfl⟩ := stateField?_some hsf
        obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hfp
        have hsp' : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hsp ⊢
        refine ⟨p.slot, part, placementLane p, rfl, stateSpace_pinned P part hsp, hlane, by simp [evalOp],
          fun fr' _ => ?_⟩
        have hstep : (refStep P fr' (.host sp ad none) baseTy (.field i) : InterpM Env World (Ref × TypeId)) =
            pure (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) (placementLane p), part) := by
          rcases hsp' with rfl | rfl <;>
            simp [refStep, stepTy_field hT hft, Fold.typeInfo_eq hT, hnt, hpls, hpi, pinRef]
        simp [walkPlain, hstep]
      | cons s2 r2 =>
        simp only [stateBorrowOp?] at h
        cases ha : walkStateArr? P sp baseTy (Step.field i :: s2 :: r2) with
        | none => simp [ha] at h
        | some res =>
          rcases res with ⟨sp'', leaf, idx⟩
          simp only [ha, Option.map_eq_some_iff] at h
          obtain ⟨idxOp, hiop, heq⟩ := h
          cases heq
          exact walkArr ha hiop rfl rfl
    | index idx0 =>
      simp only [stateBorrowOp?] at h
      cases ha : walkStateArr? P sp baseTy (Step.index idx0 :: rest) with
      | none => simp [ha] at h
      | some res =>
        rcases res with ⟨sp'', leaf, idx⟩
        simp only [ha, Option.map_eq_some_iff] at h
        obtain ⟨idxOp, hiop, heq⟩ := h
        cases heq
        exact walkArr ha hiop rfl rfl
    | variantField _ _ => simp [stateBorrowOp?, walkStateArr?] at h
    | entry _ => simp [stateBorrowOp?, walkStateArr?] at h

theorem stepInst_sload_ops {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {o0 : Fe.Sonatina.Operand} {a : Nat} (ho : evalOp env o0 = some (.int 256 a)) :
    stepInst c I env st (.base (.evm .sload [o0])) =
      .ok [.int 256 (slotWord I st.world.accounts (UInt256.ofNat a)).toNat] st := by
  simp [stepInst, ho, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.sload,
    Fe.Sonatina.H.ofSonatina, Fe.Sonatina.word, Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word]

theorem stepInst_tload_ops {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {o0 : Fe.Sonatina.Operand} {a : Nat} (ho : evalOp env o0 = some (.int 256 a)) :
    stepInst c I env st (.base (.evm .tload [o0])) =
      .ok [.int 256 ((st.world.accounts.get? I.codeOwner).option (UInt256.ofNat 0) fun acc =>
        acc.tstorage.getD (UInt256.ofNat a) (UInt256.ofNat 0)).toNat] st := by
  simp [stepInst, ho, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.tload,
    Fe.Sonatina.word, Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  rfl

theorem exec_tstore (I : ExecutionEnv) (w : World) (k v : UInt256) :
    (Fe.EVM.tstore k v).exec I w =
      if I.perm then
        let accs := (w.accounts.get? I.codeOwner).option w.accounts fun acc =>
          w.accounts.insert I.codeOwner (acc.updateTransientStorage k v)
        some (.ok ((), { w with accounts := accs }))
      else some (.error .static) := by
  by_cases hp : I.perm = true <;> simp [Fe.EVM.tstore, hp]

theorem stepInst_tstore_ops {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {o0 o1 : Fe.Sonatina.Operand} {a y : Nat}
    (h0 : evalOp env o0 = some (.int 256 a)) (h1 : evalOp env o1 = some (.int 256 y)) :
    stepInst c I env st (.base (.evm .tstore [o0, o1])) =
      if I.perm then
        let accs := (st.world.accounts.get? I.codeOwner).option st.world.accounts fun acc =>
          st.world.accounts.insert I.codeOwner (acc.updateTransientStorage (UInt256.ofNat a) (UInt256.ofNat y))
        .ok [] { st with world := { st.world with accounts := accs } }
      else .exit .static := by
  have hm : [o0, o1].mapM (evalOp env) = some [.int 256 a, .int 256 y] := by
    simp [List.mapM_cons, h0, h1]
  simp only [stepInst, hm]
  by_cases hperm : I.perm = true <;>
  simp [hperm, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, exec_tstore,
    Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]

/-- 1-instruction state load along a zero-offset field path (`evm_sload` / `evm_tload`). -/
theorem stateLoad_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {id v : Nat} {place : IR.Place} {mode : ReadMode} {i : HStmt} {rest : List Frame}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : stateLoadOk P b r a v place i = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.load place mode)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  obtain ⟨sp', addrOp, sg, x, eop, aop, hsp, hsg, hvc, rfl, hop, rfl, hv, hx, hvx, rfl⟩ := stateLoadOk_some hok
  obtain ⟨sp, ad, baseTy, leaf, hbase, hwalk, hev⟩ := statePlace0?_inv hinv hsp
  obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
  have hacc : w.accounts = hs.world.accounts := hrel.world.1
  have hstep : stepInst S.ctx I env hs (.base (.evm eop [aop])) =
      .ok [.int 256 (stateVal I sp' w ad)] hs := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [stepInst_sload_ops hev]
      simp [stateVal, hacc]
    · rw [stepInst_tload_ops hev]
      simp [stateVal, hacc]
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    simp only [Fe.Sonatina.H.IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, (fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern (stateVal I sp' w ad % 2 ^ 256)))).succ,
      W.le_refl G, CellsKeep.refl _ s G,
      steps_stateLoad P I hat hbase hwalk ht hint (hinv.envSize ▸ hv) (rest := rest), rfl, rfl,
      Inv.setVal hinv (fun j hj => insert_ne (fun he => hx (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvx]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      have hlt : stateVal I sp' w ad < 2 ^ 256 := by
        unfold stateVal
        split <;> exact toNat_lt_pow _
      exact ⟨rfl, (pattern_ofPattern sg sg hlt).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
    · intro j hj
      rw [hvx] at hj
      cases hj
      exact List.mem_cons_self
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-- 1-instruction state store along a zero-offset field path (`evm_sstore` / `evm_tstore`). -/
theorem stateStore_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {id : Nat} {place : IR.Place} {op : Operand} {i : HStmt} {rest : List Frame}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : stateStoreOk P b r a place op i = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .store place op⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  obtain ⟨sp', addrOp, sg, sg', eop, aop, vop, hsp, hsg, hcl, rfl, hop, rfl, hvo, rfl⟩ := stateStoreOk_some hok
  obtain ⟨sp, ad, baseTy, leaf, hbase, hwalk, hev⟩ := statePlace0?_inv hinv hsp
  obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
  obtain ⟨xv, hxv, hr'⟩ := hinv.vals _ _ hcl
  obtain ⟨n, rfl, hev1⟩ := valRel_word256 hr'
  rw [hvo, Option.bind_some] at hev1
  have hstep : stepInst S.ctx I env hs (.base (.evm eop [aop, vop])) =
      if I.perm then .ok [] { hs with world := stateStored I sp' hs.world ad ((Sem.IntTy.mk 256 sg').pattern n) }
      else .exit .static := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [stepInst_sstore_ops hev hev1]
      simp [stateStored, stored]
    · rw [stepInst_tstore_ops hev hev1]
      simp [stateStored]
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    by_cases hperm : I.perm = true
    · simp only [hperm, ite_true, Fe.Sonatina.H.IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv := bindVals_nil hbv
      subst henv
      refine ⟨G, s, stateStored I sp' w ad ((Sem.IntTy.mk 256 sg).pattern n), fr.succ, W.le_refl G,
        CellsKeep.refl _ s G, (steps_stateStore P I hat hbase hwalk ht hint hxv).1 hperm, rfl, rfl, hinv.succ, ?_⟩
      obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.world
      refine hrel.setWorld ?_ (by cases sp' <;> rfl) rfl rfl
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [stateStored, stored, ha', hl, hrd, hfd, hc, pattern_signed 256 sg sg']
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp [hperm] at hi
  | exit hi =>
    rw [hstep] at hi
    by_cases hperm : I.perm = true
    · simp [hperm] at hi
    · simp only [hperm, Bool.false_eq_true, ite_false, Fe.Sonatina.H.IRes.exit.injEq] at hi
      subst hi
      obtain ⟨m, hm, hx⟩ := (steps_stateStore P I hat hbase hwalk ht hint hxv (rest := rest) (s := s) (w := w)).2
        (by simpa using hperm)
      exact ⟨.static, ⟨m, s, w, hm, hx⟩, ⟨.static, rfl, .static⟩⟩
  | ub hi => rw [hstep] at hi; by_cases hp : I.perm = true <;> simp [hp] at hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

private theorem provAccess0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v : ValueId}
    {place : IR.Place} {kind : BorrowKind} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : provBorrowOk P b r a v place kind [] = some a') (hinv : Inv G s base P b r fr env a)
    (hsteps_state0 : ∀ {k : Nat} {pty : TypeId} {info : RootInfo} {sp : AddressSpace} {ad : Nat},
      place = ⟨.root k, #[], pty⟩ → fr.body.roots[k]? = some info →
      fr.roots[k]? = some (some (.host sp ad none)) → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.host (pinnedSpace P info.ty sp) ad none))).succ :: rest⟩ s w)
    (hsteps_state1 : ∀ {i : Nat} {sp : AddressSpace} {ad : Nat} {baseTy part : TypeId}
      {tinfo : TypeInfo} {p : Placement},
      (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
        pure (.host sp ad none, baseTy, [.field i], fr) →
      stateSpace sp = true → P.types[baseTy]? = some tinfo → (fieldTys tinfo).bind (·[i]?) = some part →
      newtype? tinfo = none → (tinfo.storage.bind (·.fields)).bind (·[i]?) = some p →
      (placementLane p).all (!·.partial) = true → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w
        ⟨(fr.setVal v (.ref (.host (pinnedSpace P part sp) ((ad + p.slot) % wordMod) none))).succ :: rest⟩ s w)
    (hsteps_plainRoot0 : ∀ {k : Nat} {pty : TypeId} {info : RootInfo} {ref : Ref},
      place = ⟨.root k, #[], pty⟩ → fr.body.roots[k]? = some info → fr.roots[k]? = some (some ref) →
      plainRef ref = true → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P info.ty ref)))).succ :: rest⟩ s w)
    (hsteps_cap0 : ∀ {c : Nat} {pty : TypeId} {cinfo : ValueInfo} {tinfo : TypeInfo} {ckind : CapabilityKind}
      {T : TypeId} {ref : Ref},
      place = ⟨.capabilityTarget c, #[], pty⟩ → fr.env[c]? = some (some (.ref ref)) →
      fr.body.values[c]? = some cinfo → P.types[cinfo.ty]? = some tinfo → tinfo.kind = .capability ckind T →
      (∀ sp slot off get set ty p, ref ≠ .entryLane sp slot off get set ty p) →
      ((kind == .mut) = true → packedLane? (pinRef P T ref) = false) → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P T ref)))).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  rcases provBorrow0Ok_some hok with ⟨k, pty, vp, info, sp', hbase, hpty, hr, hbk, hprov, hsp, hpath, hv, hvv, rfl⟩ |
      ⟨k, pty, info, bd, rfl, hr, hbk, hkind, hsrc, hv, hvn, rfl⟩ | hcap
  · obtain ⟨ref, hfr, hrelp⟩ := hinv.roots.param hbk hr hprov
    obtain ⟨ad, rfl, henv⟩ := valRel_stateRef hrelp
    have had : ad < 2 ^ 256 := hinv.roots.paramsLt k vp ad hr henv
    have hv' : v < fr.env.size := hinv.envSize ▸ hv
    have hrho : ∀ j, r.val v = some (.var j) → j ∈ a.dU := by
      intro j hj
      rw [hvv] at hj
      cases hj
      exact hinv.varsIn vp (param_mem_rootVars hr)
    have hval : ValRel G s (.stateRef sp') (.ref (.host sp' ad none)) ((r.val v).bind (evalOp env)) := by
      rw [hvv]
      simp only [Option.bind_some, evalOp, henv]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hpath with ⟨hp, rfl⟩ | ⟨i, hp, hsf⟩
    · have hpl : place = ⟨.root k, #[], pty⟩ := by
        rcases place with ⟨_, _, _⟩; cases hbase; cases hp; cases hpty; rfl
      subst hpl
      exact ⟨G, s, w, (fr.setVal v (.ref (.host (pinnedSpace P info.ty info.space) ad none))).succ, W.le_refl G,
        CellsKeep.refl _ s G, hsteps_state0 rfl (hinv.body ▸ hbk) hfr hv', rfl, rfl,
        Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hval hrho, hrel⟩
    · have hpl : place = ⟨.root k, #[.field i], pty⟩ := by
        rcases place with ⟨_, _, _⟩; cases hbase; cases hp; cases hpty; rfl
      subst hpl
      obtain ⟨hspPin, tinfo, part, p, hT, hft, hfp, hnt, hlane, hslot, rfl⟩ := stateField?_some hsf
      have hbase' : (placeBase P fr ⟨.root k, #[.field i], pty⟩ : InterpM Env World _) =
          pure (.host (pinnedSpace P info.ty info.space) ad none, info.ty, [.field i], fr) := by
        simp only [placeBase, hinv.body ▸ hbk, expectSome_some, pure_bind, hfr, pinRef]
      have hmod : (ad + p.slot) % wordMod = ad := by
        rw [wordMod, hslot, Nat.add_zero]
        exact Nat.mod_eq_of_lt had
      have hsteps := hsteps_state1 hbase' hspPin hT hft hnt hfp hlane hv'
      rw [hmod] at hsteps
      exact ⟨G, s, w, (fr.setVal v (.ref (.host (pinnedSpace P part (pinnedSpace P info.ty info.space)) ad none))).succ,
        W.le_refl G, CellsKeep.refl _ s G, hsteps, rfl, rfl,
        Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hval hrho, hrel⟩
  · obtain ⟨ref, hfr, hpl⟩ := hinv.roots.rootProvs k info bd hbk hkind hsrc
    have hv' : v < fr.env.size := hinv.envSize ▸ hv
    have ⟨_, _, hpl'⟩ := plainRef_wholeRef_pinRef (P := P) (ty := info.ty) hpl
    refine ⟨G, s, w, (fr.setVal v (.ref (wholeRef (pinRef P info.ty ref)))).succ, W.le_refl G,
      CellsKeep.refl _ s G, hsteps_plainRoot0 rfl (hinv.body ▸ hbk) hfr hpl hv', rfl, rfl,
      Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [hvn]; exact hpl') ?_, hrel⟩
    intro j hj
    rw [hvn] at hj
    cases hj
  · exact capRef0_sound hcap hinv hsteps_cap0 hrel

/-- S4a, `rootProvider`, and capability borrows with no U instruction. -/
theorem provBorrow0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {id v : Nat}
    {place : IR.Place} {kind : BorrowKind} {prov : Option AddressSpace} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} (hok : provBorrowOk P b r a v place kind [] = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk ⟨id, .define v (.borrow place kind prov)⟩)
    (hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) :=
  provAccess0_sound hok hinv
    (fun hpl hk hfr hv' => steps_stateBorrow0 P host I (hpl ▸ hat) hk hfr hv' (rest := rest))
    (fun hbase hsp hT hf hnt hfp hlane hv' =>
      steps_stateBorrow1 P host I hat hbase hsp hT hf hnt hfp hlane hv' (rest := rest))
    (fun hpl hk hfr hplain hv' => steps_plainRootBorrow0 P host I (hpl ▸ hat) hk hfr hplain hv' (rest := rest))
    (fun hpl hxc hci hti hk hlane hpack hv' =>
      steps_capBorrow0 P host I (hpl ▸ hat) hxc hci hti hk hlane (fun hm => hpack (by subst hm; rfl)) hv' (rest := rest))
    hrel

/-- S4a, `rootProvider`, and capability views with no U instruction. -/
theorem provView0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {id v : Nat}
    {place : IR.Place} {acc : ViewAccess} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} (hok : provBorrowOk P b r a v place .ref [] = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk ⟨id, .define v (.makeView place acc)⟩)
    (hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) :=
  provAccess0_sound hok hinv
    (fun hpl hk hfr hv' => steps_stateView0 P host I (hpl ▸ hat) hk hfr hv' (rest := rest))
    (fun hbase hsp hT hf hnt hfp hlane hv' =>
      steps_stateView1 P host I hat hbase hsp hT hf hnt hfp hlane hv' (rest := rest))
    (fun hpl hk hfr hplain hv' => steps_plainRootView0 P host I (hpl ▸ hat) hk hfr hplain hv' (rest := rest))
    (fun hpl hxc hci hti hk hlane _ hv' =>
      steps_capView0 P host I (hpl ▸ hat) hxc hci hti hk hlane hv' (rest := rest))
    hrel

private theorem provAccess1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs}
    {v : ValueId} {place : IR.Place} {kind : BorrowKind} {stU : HStmt} {rest : List Frame}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : provBorrowOk P b r a v place kind [stU] = some a') (hinv : Inv G s base P b r fr env a)
    (hsteps : ∀ {ad off : Nat} {sp sp' : AddressSpace} {baseTy leaf : TypeId} {lane : Option Sem.Lane},
      (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
        pure (.host sp ad none, baseTy, place.path.toList, fr) →
      (∀ fr' : Frame, fr'.env = fr.env →
        (walkPlain P fr' (.host sp ad none) baseTy place.path.toList : InterpM Env World _) =
          pure (.host sp' ((ad + off) % wordMod) lane, leaf, [])) →
      stateSpace sp' = true → lane.all (!·.partial) = true → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w
        ⟨(fr.setVal v (.ref (.host sp' ((ad + off) % wordMod) none))).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs stU o) :
    Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨sp, sp', baseTy, baseOp, offOp, u, uty, a1, a2, hbb, hsb, rfl, hadd, hv, hu, hvu, rfl⟩ :=
    provBorrow1Ok_some hok
  have hsp : stateSpace sp = true := by
    rcases stateBorrowBase?_some hbb with ⟨_, _, _, _, _, _, _, hsp0, rfl, -⟩ |
        ⟨_, _, _, _, _, hsp0, _, _, rfl, -⟩
    · exact stateSpace_pinned P _ hsp0
    · exact stateSpace_pinned P _ hsp0
  have hbaseInv : ∃ ad, (placeBase P fr place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host sp ad none, baseTy, place.path.toList, fr) ∧ evalOp env baseOp = some (.int 256 ad) := by
    rcases stateBorrowBase?_some hbb with ⟨k, vp, info, hb, hr, hbk, hprov, _, rfl, rfl, rfl⟩ |
        ⟨c, sp₀, T, hb, hcls, _, hvc, hT', rfl, rfl⟩
    · obtain ⟨ref, hfr, hrelp⟩ := hinv.roots.param hbk hr hprov
      obtain ⟨ad, rfl, henv⟩ := valRel_stateRef hrelp
      refine ⟨ad, ?_, henv⟩
      simp only [placeBase, hb, hinv.body ▸ hbk, expectSome_some, pure_bind, hfr, pinRef]
    · obtain ⟨xc, hxc, hrc⟩ := hinv.vals c (.stateRef sp₀) hcls
      rw [hvc, Option.bind_some] at hrc
      obtain ⟨ad, rfl, hev⟩ := ValRel.stateRef_inv hrc
      obtain ⟨cinfo, tinfo', ckind, hci, hti, hk⟩ := viewTarget?_some hT'
      refine ⟨ad, ?_, hev⟩
      have hsel : (selectAccess P fr (.ref (.host sp₀ ad none)) cinfo.ty place.path.toList : InterpM Env World _) =
          pure (.ref (.host sp₀ ad none), cinfo.ty, place.path.toList) := by
        cases place.path.toList with
        | nil => rfl
        | cons _ _ => simp [selectAccess, Fold.typeInfo_eq hti, hk]
      simp only [placeBase, hb, Frame.value, hxc, Frame.valueTy, hinv.body ▸ hci, expectSome_some, map_pure,
        pure_bind, hsel, Fold.typeInfo_eq hti, hk, pinRef]
  obtain ⟨ad, hbase, henv⟩ := hbaseInv
  obtain ⟨off, leaf, lane, -, hsp', hlane, hoff, hwalk⟩ := stateBorrowOp?_inv hinv hsp hsb
  have hwrap : Fe.Sonatina.wrap 256 ((ad : Int) + (off : Int)) = (ad + off) % wordMod := by
    simp only [Fe.Sonatina.wrap, wordMod]
    have hnat : ((ad : Int) + (off : Int)) = ((ad + off : Nat) : Int) := by omega
    rw [hnat]
    exact_mod_cast (rfl : ((ad + off) % 2 ^ 256) = ((ad + off) % 2 ^ 256))
  have hstep : stepInst S.ctx I env hs (.base (.bin .add a1 a2)) =
      .ok [.int 256 ((ad + off) % wordMod)] hs := by
    rcases hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [stepInst, henv, hoff]
      simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hwrap]
    · have hcomm : Fe.Sonatina.wrap 256 ((off : Int) + (ad : Int)) = (ad + off) % wordMod := by
        rw [Int.add_comm, hwrap]
      simp only [stepInst, henv, hoff]
      simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hcomm]
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    simp only [Fe.Sonatina.H.IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have henv' := bindVals_one hbv
    subst henv'
    have hv' : v < fr.env.size := hinv.envSize ▸ hv
    refine ⟨G, s, w, (fr.setVal v (.ref (.host sp' ((ad + off) % wordMod) none))).succ,
      W.le_refl G, CellsKeep.refl _ s G,
      hsteps hbase hwalk hsp' hlane hv',
      rfl, rfl, Inv.setVal hinv (fun j hj => insert_ne (fun he => hu (he ▸ hj)))
        (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_, hrel⟩
    · rw [hvu]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro j hj
      rw [hvu] at hj
      cases hj
      exact List.mem_cons_self
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-- S4a and capability borrows with one U instruction (`add baseOp offOp`). -/
theorem provBorrow1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {place : IR.Place} {kind : BorrowKind} {prov : Option AddressSpace} {stU : HStmt} {rest : List Frame}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : provBorrowOk P b r a v place kind [stU] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.borrow place kind prov)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs stU o) : Sim P host I base b r rest G s w fr a' 1 o :=
  provAccess1_sound hok hinv
    (fun hbase hwalk hsp hlane hv' =>
      steps_stateAccessWalk P host I (pty := place.ty) (isMut := (kind == .mut)) hat (by
        unfold StepTo; rw [step_atStmt P host hat]; simp only [execStatement, statementWork, hbase, pure_bind]; rfl)
        hwalk hsp hlane hv' (rest := rest))
    hrel hrun

/-- S4a and capability views with one U instruction (`add baseOp offOp`). -/
theorem provView1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {place : IR.Place} {acc : ViewAccess} {stU : HStmt} {rest : List Frame}
    {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : provBorrowOk P b r a v place .ref [stU] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.makeView place acc)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs stU o) : Sim P host I base b r rest G s w fr a' 1 o :=
  provAccess1_sound hok hinv
    (fun hbase hwalk hsp hlane hv' =>
      steps_stateAccessWalk P host I (pty := place.ty) (isMut := false) hat (by
        unfold StepTo; rw [step_atStmt P host hat]; simp only [execStatement, statementWork, hbase, pure_bind]; rfl)
        hwalk hsp hlane hv' (rest := rest))
    hrel hrun

/-- A slot statement no U instruction carries: `Sim`. -/
theorem slot0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : slotOk P b r a st [] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨sid, skind⟩ := st
  rcases slot0_cases hok with ⟨k, pty, op, o, c, hst, hsl, hc, ho, hcf, rfl⟩ |
    ⟨v, k, pty, mode, o, c, hst, hsl, hl, hv, ho, rfl⟩ | ⟨v, k, pty, acc, o, c, hst, hsl, hl, hv, ho, rfl⟩ |
    ⟨v, place, mode, hst, hv0⟩ | ⟨v, place, acc, hst, hcv⟩ | ⟨v, place, kind, prov, hst, hpb⟩ | ⟨acc, hst, rfl⟩
  · -- store: the slot's cell written
    simp only at hst
    subst hst
    obtain ⟨-, info, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, hbase, hid, hno, -⟩ := _hinv.roots.slots k hsl
    obtain ⟨y, hy, hry⟩ := _hinv.vals op.value c hc
    rw [ho] at hry
    have hst := steps_storeCell P host I _hat (_hinv.body ▸ hk) hfr hy hid (rest := rest) (w := w)
    have hkeep : CellsKeep base s (s.setCell id y) G G :=
      ⟨by rw [setCell_size], fun j hj _ => setCell_ne (by omega), fun e he _ => ⟨e, he, rfl⟩,
       fun j hj x hx => ⟨x, (setCell_ne (by omega)).trans hx⟩⟩
    refine ⟨G, s.setCell id y, w, fr.succ, W.le_refl G, hkeep, hst, rfl, rfl, ⟨rfl, _hinv.pending, _hinv.borrows,
      _hinv.sessions, ?_, ?_, ?_, ?_, _hinv.body, _hinv.flags, _hinv.envSize, by rw [setCell_size]; exact _hinv.baseLe,
      _hinv.written, _hinv.spent, ?_, ?_, ?_⟩,
      _hrel.cellsAgree fun e he => setCell_ne (hno e he)⟩
    · -- the values that read no promoted local slot cell
      intro u cu hu
      obtain ⟨hu, hcu⟩ := slotSafeVals_lookup hu
      obtain ⟨z, hz, hrz⟩ := _hinv.vals u cu hu
      cases cu with
      | snap c0 =>
        simp only [slotSafeVal, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcu
        obtain ⟨⟨huExt, hcnt⟩, hc0⟩ := hcu
        obtain ⟨cid, path, hfrU, hne⟩ := _hinv.extSnaps u huExt hcnt c0 hu
        have hcidNe : cid ≠ id := hne k hsl id hfr
        rw [hz] at hfrU
        simp only [Option.some.injEq] at hfrU
        subst hfrU
        obtain ⟨hdisj, x0, v0, hx0, hget, hrv0⟩ := hrz
        exact ⟨.ref (.cell cid path), hz,
          ⟨hdisj, x0, v0, by rw [setCell_ne hcidNe]; exact hx0, hget, valRel_setCell_slotSafe hno hc0 hrv0⟩⟩
      | _ =>
        exact ⟨z, hz, valRel_setCell_slotSafe hno (by simpa [slotSafeVal] using hcu) hrz⟩
    · intro u cu hu j hj
      exact _hinv.rho u cu (slotSafeVals_lookup hu).1 j hj
    · -- the roots: the slot's cell holds the value stored
      refine ⟨fun k' info' p hk' hr => ?_, fun k' hsl' => ?_, _hinv.roots.distinct,
        _hinv.roots.rootProvs, _hinv.roots.paramsLt, fun k' z u c'' hr' hl' => ?_⟩
      · obtain ⟨bd, ref, hkind, hfr', hv'⟩ := _hinv.roots.params k' info' p hk' hr
        exact ⟨bd, ref, hkind, hfr', fun hp => ValRel.cells _ rfl (hv' hp)⟩
      · obtain ⟨id', hfr', hbase', hid', hno', hcont⟩ := _hinv.roots.slots k' hsl'
        refine ⟨id', hfr', hbase', by rw [setCell_size]; exact hid', hno', fun o' c'' hl' => ?_⟩
        by_cases hkk : k' = k
        · subst hkk
          rw [hfr] at hfr'
          simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hfr'
          subst hfr'
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl'
          obtain ⟨rfl, rfl⟩ := hl'
          exact ⟨hcf, y, setCell_self hid, ValRel.cells _ hcf hry⟩
        · have hne : id' ≠ id := fun he => hkk (_hinv.roots.distinct k' k id hsl' hsl (he ▸ hfr') hfr)
          have hb : (k' == k) = false := by simpa using hkk
          simp only [List.lookup_cons, hb, lookup_filter_ne hkk] at hl'
          obtain ⟨hcf', z, hz, hrz⟩ := hcont o' c'' hl'
          exact ⟨hcf', z, by rw [setCell_ne hne]; exact hz, ValRel.cells _ hcf' hrz⟩
      · by_cases hkk : k' = k
        · subst hkk
          rcases (ssaSlot_kind hsl).1 with h | ⟨p, h⟩ <;> rw [hr'] at h <;> cases h
        · have hb : (k' == k) = false := by simpa using hkk
          simp only [List.lookup_cons, hb, lookup_filter_ne hkk] at hl'
          exact _hinv.roots.objSlots k' z u c'' hr' hl'
    · intro j hj
      rcases rootVars_store hj with hj | hj
      · exact _hinv.varsIn j hj
      · exact _hinv.rho op.value c hc j (ho.trans (congrArg some hj))
    · intro u hu
      exact (List.mem_filter.mp hu).2
    · intro u hu hcnt cu hcu
      have huExt : u ∈ a.slots.extSnaps := (List.mem_filter.mp hu).1
      obtain ⟨huOrig, hcuSafe⟩ := slotSafeVals_lookup hcu
      have hq : (a.dN.lookup u).all (slotSafeVal a.dN a.slots.extSnaps u) = true := by
        simp [huOrig, hcuSafe]
      have hcntOrig : a.dN.countP (·.1 == u) = 1 := by
        unfold slotSafeVals at hcnt
        rw [countP_filter_key (fun v => (a.dN.lookup v).all (slotSafeVal a.dN a.slots.extSnaps v)) u a.dN] at hcnt
        simpa [hq] using hcnt
      exact _hinv.extSnaps u huExt hcntOrig cu huOrig
    · exact _hinv.tags
  · -- load: the slot's value
    simp only at hst
    subst hst
    obtain ⟨-, info, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, -, -, -, hcont⟩ := _hinv.roots.slots k hsl
    obtain ⟨-, y, hy, hry⟩ := hcont o c hl
    have hv' : v < fr.env.size := _hinv.envSize ▸ hv
    refine ⟨G, s, w, (fr.setVal v y).succ, W.le_refl G, CellsKeep.refl _ s G,
      steps_loadCell P host I _hat (_hinv.body ▸ hk) hfr hy hv' (rest := rest), rfl, rfl,
      Inv.setVal _hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [ho]; exact hry) ?_, _hrel⟩
    intro j hj
    rw [ho] at hj
    cases hj
    exact _hinv.varsIn j (slot_mem_rootVars hl)
  · -- makeView: a view of the slot's cell
    simp only at hst
    subst hst
    obtain ⟨-, info, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, -, -, hno, hcont⟩ := _hinv.roots.slots k hsl
    obtain ⟨-, y, hy, hry⟩ := hcont o c hl
    have hv' : v < fr.env.size := _hinv.envSize ▸ hv
    refine ⟨G, s, w, (fr.setVal v (.ref (.cell id []))).succ, W.le_refl G, CellsKeep.refl _ s G,
      steps_viewCell P host I _hat (_hinv.body ▸ hk) hfr hv' (rest := rest), rfl, rfl,
      Inv.setVal _hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [ho]; exact ⟨.inr fun ⟨e, he, hc⟩ => hno e he hc, y, y, hy, rfl, hry⟩) ?_, _hrel⟩
    intro j hj
    rw [ho] at hj
    cases hj
    exact _hinv.varsIn j (slot_mem_rootVars hl)
  · -- C6: the whole of what a view reaches
    simp only at hst
    subst hst
    exact viewLoad0_sound hv0 _hinv _hat _hrel
  · -- C9 / S4a / `rootProvider`: a view of a capability target or provider root
    simp only at hst
    subst hst
    exact provView0_sound hcv _hinv _hat _hrel
  · -- S4a: a storage place
    simp only at hst
    subst hst
    exact provBorrow0_sound hpb _hinv _hat _hrel
  · -- D4: an access ended that opened nothing (`Inv.sessions`, `Inv.borrows`)
    simp only at hst
    subst hst
    exact ⟨G, s, w, fr.succ, W.le_refl G, CellsKeep.refl _ s G,
      .single (stepTo_end P host I _hat _hinv.sessions _hinv.borrows), rfl, rfl, _hinv.succ, _hrel⟩

/-- A slot statement one U instruction carries: `Sim` of the instruction's run. -/
theorem slot1_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : slotOk P b r a st [i] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) (_hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  obtain ⟨sid, skind⟩ := st
  cases skind with
  | store place op => exact stateStore_sound (by simpa [slotOk] using hok) _hinv _hat _hrel _hrun
  | define v e =>
    cases e with
    | load place mode =>
      simp only [slotOk] at hok
      split at hok
      · next a1 h1 => cases hok; exact viewLoad1_sound h1 _hinv _hat _hrel _hrun
      · split at hok
        · next a1 h1 => cases hok; exact slotLoad1_sound h1 _hinv _hat _hrel _hrun
        · exact stateLoad_sound hok _hinv _hat _hrel _hrun
    | makeView place acc => exact provView1_sound (by simpa [slotOk] using hok) _hinv _hat _hrel _hrun
    | borrow place kind prov => exact provBorrow1_sound (by simpa [slotOk] using hok) _hinv _hat _hrel _hrun
    | _ => simp [slotOk] at hok
  | _ => simp [slotOk] at hok

/-- A slot statement one U instruction carries: no call. -/
theorem slot1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : slotOk P b r a st [i] = some a') (_g : String) (_ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call _g _ops) := by
  obtain ⟨sid, skind⟩ := st
  cases skind with
  | store place op =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hi, -⟩ := stateStoreOk_some (by simpa [slotOk] using hok)
    rw [hi]
    simp
  | define v e =>
    cases e with
    | load place mode =>
      simp only [slotOk] at hok
      split at hok
      · next a1 h1 =>
        obtain ⟨c, k, pty, u, uty, o, Ck, T, Tinfo, part, -, hi, -⟩ := viewLoad1Ok_some h1
        rw [hi]
        simp
      · split at hok
        · next a1 h1 =>
          obtain ⟨k, idx, pty, u, uty, o, Cs, Ci, info, Tinfo, part, -, hi, -⟩ := slotLoad1Ok_some h1
          rw [hi]
          simp
        · obtain ⟨_, _, _, _, _, _, _, _, _, hi, -⟩ := stateLoadOk_some hok
          rw [hi]
          simp
    | makeView place acc =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, -⟩ :=
        provBorrow1Ok_some (by simpa [slotOk] using hok)
      rw [hi]
      simp
    | borrow place kind prov =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, -⟩ :=
        provBorrow1Ok_some (by simpa [slotOk] using hok)
      rw [hi]
      simp
    | _ => simp [slotOk] at hok
  | _ => simp [slotOk] at hok

/-! ## 2-instruction state loads and stores (`slotOk _ _ _ _ _ [i1, i2]`) -/

/-- Second instruction of a 2-instruction state access: `evm_sload`/`evm_tload` or `evm_sstore`/`evm_tstore`. -/
inductive HeadSlot2Kind where
  | load (v : ValueId) (x : Nat) (sg : Bool)
  | store (op : Operand) (vop : Fe.Sonatina.Operand) (sg sg' : Bool) (n : Int)

/-- Intermediate state after `u1 = add baseOp (imm 256 off)` of a 2-instruction state load or store. -/
structure HeadSlot2 where
  st : Statement
  place : IR.Place
  sp : AddressSpace
  sp' : AddressSpace
  baseTy : TypeId
  leaf : TypeId
  ad : Nat
  off : Nat
  u1 : Nat
  preExit : Abs
  postExit : Abs
  kind : HeadSlot2Kind

def HeadSlot2.inst (s2 : HeadSlot2) : HStmt :=
  match s2.kind with
  | .load _ x _ =>
    let eop := if s2.sp' == .storage then .sload else .tload
    ⟨[(x, .int 256)], .base (.evm eop [.var s2.u1])⟩
  | .store _ vop _ _ _ =>
    let eop := if s2.sp' == .storage then .sstore else .tstore
    ⟨[], .base (.evm eop [.var s2.u1, vop])⟩

def HeadSlot2.midAbs (s2 : HeadSlot2) : Abs :=
  { s2.preExit with dU := s2.u1 :: s2.preExit.dU }

def HeadSlot2.Valid (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv) (s2 : HeadSlot2) : Prop :=
  s2.u1 ∉ s2.preExit.dU ∧ (s2.sp' = .storage ∨ s2.sp' = .transient) ∧
    (placeBase P fr s2.place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (.host s2.sp s2.ad none, s2.baseTy, s2.place.path.toList, fr) ∧
    (∀ fr' : Frame, fr'.env = fr.env →
      (walkPlain P fr' (.host s2.sp s2.ad none) s2.baseTy s2.place.path.toList : InterpM Env World _) =
        pure (.host s2.sp' (modIf (!s2.place.path.toList.isEmpty) (s2.ad + s2.off)) none, s2.leaf, [])) ∧
    evalOp env (.var s2.u1) = some (.int 256 ((s2.ad + s2.off) % wordMod)) ∧
    match s2.kind with
    | .load v x sg =>
      v < b.values.size ∧ x ∉ s2.u1 :: s2.preExit.dU ∧ r.val v = some (.var x) ∧
        s2.postExit = { s2.preExit with dN := (v, .word 256 sg) :: s2.preExit.dN, dU := x :: s2.u1 :: s2.preExit.dU } ∧
        ∃ mode tinfo, s2.st.kind = .define v (.load s2.place mode) ∧ P.types[s2.place.ty]? = some tinfo ∧
          tinfo.kind = .int 256 sg
    | .store op vop sg sg' n =>
      s2.postExit = { s2.preExit with dU := s2.u1 :: s2.preExit.dU } ∧
        ∃ tinfo, s2.st.kind = .store s2.place op ∧ P.types[s2.place.ty]? = some tinfo ∧
          tinfo.kind = .int 256 sg ∧ fr.env[op.value]? = some (some (.int n)) ∧
          evalOp env vop = some (.int 256 ((Sem.IntTy.mk 256 sg').pattern n))

private theorem uInt256_ofNat_mod (n : Nat) : UInt256.ofNat (n % wordMod) = UInt256.ofNat n := by
  simpa [modIf] using uInt256_ofNat_modIf true n

private theorem stepInst_add_off {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State}
    {baseOp offOp a1 a2 : Fe.Sonatina.Operand} {ad off : Nat} (henv : evalOp env baseOp = some (.int 256 ad))
    (hoff : evalOp env offOp = some (.int 256 off))
    (hord : (a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) :
    stepInst c I env hs (.base (.bin .add a1 a2)) = .ok [.int 256 ((ad + off) % wordMod)] hs := by
  have hwrap : Fe.Sonatina.wrap 256 ((ad : Int) + (off : Int)) = (ad + off) % wordMod := by
    simp only [Fe.Sonatina.wrap, wordMod]
    have hnat : ((ad : Int) + (off : Int)) = ((ad + off : Nat) : Int) := by omega
    rw [hnat]
    exact_mod_cast (rfl : ((ad + off) % 2 ^ 256) = ((ad + off) % 2 ^ 256))
  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [stepInst, henv, hoff]
    simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hwrap]
  · have hcomm : Fe.Sonatina.wrap 256 ((off : Int) + (ad : Int)) = (ad + off) % wordMod := by
      rw [Int.add_comm, hwrap]
    simp only [stepInst, henv, hoff]
    simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hcomm]

/-- Second instruction of a 2-instruction `slotOk` statement: `Sim` of the instruction's run. -/
theorem HeadSlot2.step {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {blk : Block} {s2 : HeadSlot2} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hinv : Inv G s base P b r fr env s2.midAbs) (hval : s2.Valid P b r fr env) (hat : AtStmt fr blk s2.st)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs s2.inst o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 o := by
  obtain ⟨hu1, hsp', hbase, hwalk, hu1v, hkind⟩ := hval
  have hacc : w.accounts = hs.world.accounts := hrel.world.1
  rcases hsk : s2.kind with ⟨v, x, sg⟩ | ⟨op, vop, sg, sg', n⟩
  · simp only [hsk] at hkind
    obtain ⟨hv, hx, hvx, hpost, mode, tinfo, hst, ht, hint⟩ := hkind
    have hat' : AtStmt fr blk ⟨s2.st.id, .define v (.load s2.place mode)⟩ := by
      simpa [← hst] using hat
    have hstep : stepInst S.ctx I env hs s2.inst.inst =
        .ok [.int 256 (stateVal I s2.sp' w (s2.ad + s2.off))] hs := by
      rcases hsp' with hspE | hspE <;>
        simp [HeadSlot2.inst, hsk, hspE, stepInst_sload_ops hu1v, stepInst_tload_ops hu1v, stateVal, hacc,
          uInt256_ofNat_mod]
    cases hrun with
    | step hi hbv =>
      rw [hstep] at hi
      simp only [Fe.Sonatina.H.IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv := bindVals_one (by simpa [HeadSlot2.inst, hsk] using hbv)
      subst henv
      rw [hpost]
      refine ⟨G, s, w, (fr.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern
          (stateVal I s2.sp' w (s2.ad + s2.off) % 2 ^ 256)))).succ,
        W.le_refl G, CellsKeep.refl _ s G,
        steps_stateLoadWalk P I hat' hbase hwalk (by rcases hsp' with h | h <;> simp [h, stateSpace]) ht hint (hinv.envSize ▸ hv) (rest := rest), rfl, rfl,
        Inv.setVal (a := s2.midAbs) (dU' := x :: s2.u1 :: s2.preExit.dU) hinv
          (fun j hj => insert_ne (fun he => hx (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
        hrel⟩
      · rw [hvx]
        simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
        have hlt : stateVal I s2.sp' w (s2.ad + s2.off) < 2 ^ 256 := by
          unfold stateVal
          split <;> exact toNat_lt_pow _
        exact ⟨rfl, (pattern_ofPattern sg sg hlt).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
      · intro j hj
        rw [hvx] at hj
        cases hj
        exact List.mem_cons_self
    | exit hi => rw [hstep] at hi; cases hi
    | ub hi => rw [hstep] at hi; cases hi
    | alloca hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | objAlloc hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | malloc hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | exhausted hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
  · simp only [hsk] at hkind
    obtain ⟨hpost, tinfo, hst, ht, hint, hxv, hvop⟩ := hkind
    have hat' : AtStmt fr blk ⟨s2.st.id, .store s2.place op⟩ := by
      simpa [← hst] using hat
    have hstep : stepInst S.ctx I env hs s2.inst.inst =
        if I.perm then
          .ok [] { hs with world := stateStored I s2.sp' hs.world (s2.ad + s2.off) ((Sem.IntTy.mk 256 sg').pattern n) }
        else .exit .static := by
      rcases hsp' with hspE | hspE
      · have hbeq : (AddressSpace.storage == AddressSpace.storage) = true := rfl
        simp only [HeadSlot2.inst, hsk, hspE, hbeq, ite_true]
        rw [stepInst_sstore_ops hu1v hvop]
        simp [stateStored, stored, uInt256_ofNat_mod]
      · have hbeq : (AddressSpace.transient == AddressSpace.storage) = false := rfl
        simp only [HeadSlot2.inst, hsk, hspE, hbeq, Bool.false_eq_true, ite_false]
        rw [stepInst_tstore_ops hu1v hvop]
        simp [stateStored, uInt256_ofNat_mod]
    cases hrun with
    | step hi hbv =>
      rw [hstep] at hi
      by_cases hperm : I.perm = true
      · simp only [hperm, ite_true, Fe.Sonatina.H.IRes.ok.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have henv := bindVals_nil (by simpa [HeadSlot2.inst, hsk] using hbv)
        subst henv
        rw [hpost]
        refine ⟨G, s, stateStored I s2.sp' w (s2.ad + s2.off) ((Sem.IntTy.mk 256 sg).pattern n), fr.succ,
          W.le_refl G, CellsKeep.refl _ s G, (steps_stateStoreWalk P I hat' hbase hwalk (by rcases hsp' with h | h <;> simp [h, stateSpace]) ht hint hxv).1 hperm, rfl, rfl,
          hinv.succ, ?_⟩
        obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.world
        refine hrel.setWorld ?_ (by cases s2.sp' <;> rfl) rfl rfl
        rcases hsp' with hspE | hspE <;>
          simp [hspE, stateStored, stored, ha', hl, hrd, hfd, hc, pattern_signed 256 sg sg']
        all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp [hperm] at hi
    | exit hi =>
      rw [hstep] at hi
      by_cases hperm : I.perm = true
      · simp [hperm] at hi
      · simp only [hperm, Bool.false_eq_true, ite_false, Fe.Sonatina.H.IRes.exit.injEq] at hi
        subst hi
        obtain ⟨m, hm, hx⟩ := (steps_stateStoreWalk P I hat' hbase hwalk (by rcases hsp' with h | h <;> simp [h, stateSpace]) ht hint hxv (rest := rest) (s := s) (w := w)).2
          (by simpa using hperm)
        exact ⟨.static, ⟨m, s, w, hm, hx⟩, ⟨.static, rfl, .static⟩⟩
    | ub hi => rw [hstep] at hi; by_cases hp : I.perm = true <;> simp [hp] at hi
    | alloca hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | objAlloc hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | malloc hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi
    | exhausted hi => rcases hsp' with hspE | hspE <;> simp [HeadSlot2.inst, hsk, hspE] at hi

/-- The first instruction of a 2-instruction statement accepted by `slotOk` is always `add`. -/
theorem slot2_i1_add {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    (hok : slotOk P b r a st [i1, i2] = some a') :
    ∃ u1 ty1 a1 a2, i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ := by
  obtain ⟨sid, skind⟩ := st
  cases skind with
  | store place op =>
    obtain ⟨_, _, _, _, _, u1, ty1, a1, a2, _, _, _, _, _, _, rfl, -⟩ :=
      stateStore2Ok_some (by simpa [slotOk] using hok)
    exact ⟨u1, ty1, a1, a2, rfl⟩
  | define v e =>
    cases e with
    | load place mode =>
      obtain ⟨_, _, _, _, u1, ty1, a1, a2, _, _, _, _, _, _, rfl, -⟩ :=
        stateLoad2Ok_some (by simpa [slotOk] using hok)
      exact ⟨u1, ty1, a1, a2, rfl⟩
    | _ => simp [slotOk] at hok
  | _ => simp [slotOk] at hok

/-- First instruction of a 2-instruction `slotOk` statement: `hs` unchanged, `HeadSlot2` ready for the second
    instruction. -/
theorem slot2_step1 {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    {hs hs' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
    (hok : slotOk P b r a st [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : Fe.Sonatina.H.bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧ ∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a ∧ s2.postExit = a' ∧
      s2.Valid P b r fr env' ∧ Inv G s base P b r fr env' s2.midAbs := by
  have hadv : ∀ (u1 : Nat) (ty1 : Fe.Sonatina.Ty) (a1 a2 : Fe.Sonatina.Operand)
      (baseOp offOp : Fe.Sonatina.Operand) (ad off : Nat),
      i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ →
      evalOp env baseOp = some (.int 256 ad) →
      evalOp env offOp = some (.int 256 off) →
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) →
      u1 ∉ a.dU →
      hs' = hs ∧ env' = env.insert u1 (.int 256 ((ad + off) % wordMod)) ∧
        Inv G s base P b r fr (env.insert u1 (.int 256 ((ad + off) % wordMod))) { a with dU := u1 :: a.dU } := by
    intro u1 ty1 a1 a2 baseOp offOp ad off rfl hev hoff hord hu1
    have hsi := stepInst_add_off (c := S.ctx) (I := I) (hs := hs) hev hoff hord
    rw [hsi] at hstep
    simp only [Fe.Sonatina.H.IRes.ok.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have henv := bindVals_one hbv
    have hag : ∀ k ∈ a.dU, (env.insert u1 (.int 256 ((ad + off) % wordMod)))[k]? = env[k]? :=
      fun k hk => insert_ne (fun he => hu1 (he ▸ hk))
    refine ⟨rfl, henv, ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
      fun u cu hu => (hinv.vals u cu hu).imp fun _ hx =>
        ⟨hx.1, by rw [bind_evalOp_agree (hinv.rho u cu hu) hag]; exact hx.2⟩,
      fun u cu hu k hk => List.mem_cons_of_mem _ (hinv.rho u cu hu k hk),
      hinv.roots.agree fun j hj => hag j (hinv.varsIn j hj),
      fun j hj => List.mem_cons_of_mem _ (hinv.varsIn j hj),
      hinv.body, hinv.flags, hinv.envSize, hinv.baseLe,
      fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw; ⟨List.mem_cons_of_mem _ hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
      hinv.spent, hinv.extIn, hinv.extSnaps,
      fun u k ht => let ⟨hu, tb, hs', he⟩ := hinv.tags u k ht; ⟨List.mem_cons_of_mem _ hu, tb, hs', by rwa [hag u hu]⟩⟩⟩
  obtain ⟨sid, skind⟩ := st
  cases skind with
  | store place op =>
    obtain ⟨sp', baseOp, offOp, sg, sg', u1, ty1, a1, a2, eop, aop, vop,
      hsp, hsg, hcl, hi1, hord, hu1, hi2, hop, rfl, hvo, rfl⟩ :=
      stateStore2Ok_some (by simpa [slotOk] using hok)
    obtain ⟨sp, ad, off, baseTy, leaf, hbase, hwalk, hsp0, hev, hoff⟩ := statePlaceOp?_inv hinv hsp
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    obtain ⟨xv, hxv, hr'⟩ := hinv.vals _ _ hcl
    obtain ⟨n, rfl, hev1⟩ := valRel_word256 hr'
    rw [hvo, Option.bind_some] at hev1
    obtain ⟨rfl, rfl, hinv'⟩ := hadv u1 ty1 a1 a2 baseOp offOp ad off hi1 hev hoff hord hu1
    have hsp' : sp' = .storage ∨ sp' = .transient := by cases sp' <;> simp [stateSpace] at hsp0 ⊢
    have hev1' : evalOp (env.insert u1 (.int 256 ((ad + off) % wordMod))) vop =
        some (.int 256 ((Sem.IntTy.mk 256 sg').pattern n)) := by
      have hag : ∀ k ∈ a.dU, (env.insert u1 (.int 256 ((ad + off) % wordMod)))[k]? = env[k]? :=
        fun k hk => insert_ne (fun he => hu1 (he ▸ hk))
      have hag' := bind_evalOp_agree (hinv.rho op.value (.word 256 sg') hcl) hag
      rw [hvo, Option.bind_some, Option.bind_some] at hag'
      rw [hag', hev1]
    refine ⟨rfl, ⟨⟨sid, .store place op⟩, place, sp, sp', baseTy, leaf, ad, off, u1, a,
        { a with dU := u1 :: a.dU }, .store op vop sg sg' n⟩, ?_, rfl, rfl, rfl, ?_, hinv'⟩
    · rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [HeadSlot2.inst, hi2]
    · exact ⟨hu1, hsp', hbase, hwalk, by simp [evalOp], rfl, tinfo, rfl, ht, hint, hxv, hev1'⟩
  | define v e =>
    cases e with
    | load place mode =>
      obtain ⟨sp', baseOp, offOp, sg, u1, ty1, a1, a2, x, eop, aop,
        hsp, hsg, hvc, hi1, hord, hu1, hi2, hop, rfl, hv, hx, hvx, rfl⟩ :=
        stateLoad2Ok_some (by simpa [slotOk] using hok)
      obtain ⟨sp, ad, off, baseTy, leaf, hbase, hwalk, hsp0, hev, hoff⟩ := statePlaceOp?_inv hinv hsp
      obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
      obtain ⟨rfl, rfl, hinv'⟩ := hadv u1 ty1 a1 a2 baseOp offOp ad off hi1 hev hoff hord hu1
      have hsp' : sp' = .storage ∨ sp' = .transient := by cases sp' <;> simp [stateSpace] at hsp0 ⊢
      refine ⟨rfl, ⟨⟨sid, .define v (.load place mode)⟩, place, sp, sp', baseTy, leaf, ad, off, u1, a,
          { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: u1 :: a.dU }, .load v x sg⟩, ?_, rfl, rfl, rfl, ?_, hinv'⟩
      · rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [HeadSlot2.inst, hi2]
      · exact ⟨hu1, hsp', hbase, hwalk, by simp [evalOp], hv, hx, hvx, rfl, mode, tinfo, rfl, ht, hint⟩
    | _ => simp [slotOk] at hok
  | _ => simp [slotOk] at hok

/-- The first instruction of a 2-instruction `slotOk` statement never halts under `Inv`. -/
theorem slot2_noHalt {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hok : slotOk P b r a st [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  have hadv_noHalt : ∀ (u1 : Nat) (ty1 : Fe.Sonatina.Ty) (a1 a2 : Fe.Sonatina.Operand)
      (baseOp offOp : Fe.Sonatina.Operand) (ad off : Nat),
      i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩ →
      evalOp env baseOp = some (.int 256 ad) →
      evalOp env offOp = some (.int 256 off) →
      ((a1 = baseOp ∧ a2 = offOp) ∨ (a1 = offOp ∧ a2 = baseOp)) → False := by
    intro u1 ty1 a1 a2 baseOp offOp ad off hi1 hev hoff hord
    have hsi := stepInst_add_off (c := S.ctx) (I := I) (hs := hs) hev hoff hord
    cases hrun with
    | exit hi => rw [hi1] at hi; simp [hsi] at hi
    | ub hi => rw [hi1] at hi; simp [hsi] at hi
    | exhausted hi => rw [hi1] at hi; simp at hi
  obtain ⟨sid, skind⟩ := st
  cases skind with
  | store place op =>
    obtain ⟨_, baseOp, offOp, _, _, u1, ty1, a1, a2, _, _, _, hsp, _, _, hi1, hord, -⟩ :=
      stateStore2Ok_some (by simpa [slotOk] using hok)
    obtain ⟨_, ad, off, _, _, _, _, _, hev, hoff⟩ := statePlaceOp?_inv hinv hsp
    exact hadv_noHalt u1 ty1 a1 a2 baseOp offOp ad off hi1 hev hoff hord
  | define v e =>
    cases e with
    | load place mode =>
      obtain ⟨_, baseOp, offOp, _, u1, ty1, a1, a2, _, _, _, hsp, _, _, hi1, hord, -⟩ :=
        stateLoad2Ok_some (by simpa [slotOk] using hok)
      obtain ⟨_, ad, off, _, _, _, _, _, hev, hoff⟩ := statePlaceOp?_inv hinv hsp
      exact hadv_noHalt u1 ty1 a1 a2 baseOp offOp ad off hi1 hev hoff hord
    | _ => simp [slotOk] at hok
  | _ => simp [slotOk] at hok

/-! ## Blocks: the slot state at a block's head -/

/-- `x` knows no more of the slots than `x'`: each slot entry of `x` is the entry `x'` has for its root (the first
    one, which is what `RootsInv` reads), with the same U operand and class. -/
def SlotAbs.le (x x' : SlotAbs) : Bool :=
  x.slots.all fun (k, o, c) => match x'.slots.lookup k with
    | some (o', c') => opEq o' o && decide (c' = c)
    | none => false

theorem SlotAbs.le_lookup {x x' : SlotAbs} (h : x.le x' = true) {k : RootId} {e : Fe.Sonatina.Operand × Class}
    (hk : x.slots.lookup k = some e) : x'.slots.lookup k = some e := by
  rcases e with ⟨o, c⟩
  have hall := List.all_eq_true.mp h _ (mem_of_lookup hk)
  cases hl : x'.slots.lookup k with
  | none => simp [hl] at hall
  | some e' =>
    rcases e' with ⟨o', c'⟩
    simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨ho, rfl⟩ := hall
    rw [opEq_eq ho]

/-- A finder, untrusted: the slot entries of `x` that `y` has alike, a candidate for the base of a block that `x` and
    `y` both jump to.  Nothing rests on it: every edge is checked by `SlotAbs.le`. -/
def SlotAbs.meet (x y : SlotAbs) : SlotAbs :=
  { slots := x.slots.filter fun (k, o, c) => match y.slots.lookup k with
      | some (o', c') => opEq o' o && decide (c' = c)
      | none => false
    extSnaps := x.extSnaps.filter y.extSnaps.contains }

/-- `RootsInv` under a slot state that knows less. -/
theorem RootsInv.weaken {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {x x' : SlotAbs} {env : HEnv} (h : RootsInv G s base P b r fr x' env) (hle : SlotAbs.le x x' = true) :
    RootsInv G s base P b r fr x env := by
  refine ⟨h.params, fun k hk => ?_, h.distinct, h.rootProvs, h.paramsLt,
    fun k z u c hr hl => h.objSlots k z u c hr (SlotAbs.le_lookup hle hl)⟩
  obtain ⟨id, hfr, hb, hlt, hno, hc⟩ := h.slots k hk
  exact ⟨id, hfr, hb, hlt, hno, fun o c hl => hc o c (SlotAbs.le_lookup hle hl)⟩

/-- `RootsInv` across a jump, at the head of block `j`: it reads only the frame's roots. -/
theorem RootsInv.jump {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {x : SlotAbs} {env : HEnv} {j : BlockId} (h : RootsInv G s base P b r fr x env) :
    RootsInv G s base P b r { fr with block := j, stmt := 0, work := [] } x env :=
  ⟨h.params, h.slots, h.distinct, h.rootProvs, h.paramsLt, h.objSlots⟩

end Fe.Link2
