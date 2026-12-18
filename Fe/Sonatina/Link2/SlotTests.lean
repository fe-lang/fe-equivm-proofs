import Fe.Sonatina.Link2.FoldTests

/-!
# Local slots against hazards (tip T4c, slots 1)

C8 (`slotOk`, `Link2/Slots.lean`) and the entry of a body whose local slots U holds in SSA values (`entryOk`,
`Link2/Entry.lean`), on Reader's program (corpus v25 `top265-O0/const_trait_provider_contract`, `RecordTests.lean`'s
fixtures): `decode_runtime_args<Evm, Sol, Runtime>` (`decode_runtime_args__gfd19`), whose root 0 is the local slot
`input`, a `CallData` (one `u256`), that U promotes to SSA values.  Its statement 3 is `store (root 0) ← 3`, 3 the
decoded `CallData` U holds in `v1`; statements 6 and 11 are `define 6 = makeView (root 0)` and `define 11 = makeView
(root 0)`, each held in `v1`.  The checker refuses the plan at its statement 0, a view of the `Evm` (C9).

- Accepted: the entry; the store, from a state where 3 is defined; a view and a load of the slot after it, of the
  slot's class (the checker state's, not the N type's); a store that drops the views (classes that read a cell) the
  state had, every entry of a value whose latest class reads a cell.
- Refused, each a change to one thing the check reads.  A store: a path into the slot; a root the plan does not hold in
  SSA values, or one that is no local slot and no parameter's place; a place that is no root; a source not yet
  defined, held nowhere, or of a class that reads a cell (also when an earlier entry of it is of one that reads none);
  a U instruction carrying it.  A view or a load: a slot not yet stored; a path; a root the plan does not hold in SSA
  values; a value held elsewhere, or not of the body; a U instruction carrying it.  The entry: a local slot the plan
  holds nowhere, marks erased, or holds in an object.
- The entry's inputs (E1), on `draBody` with a parameter's place added: accepted, the place U promotes written by
  argument 0 (also with no value input), its slot state the U parameter carrying it, a store to it; an argument the
  plan erases whose value U holds nowhere.  Refused: that value held; the place not promoted, or of a view type; its
  argument carried by no plan parameter or at a class that reads a cell; a session copy, of a value or into the place;
  two inputs to one value or one root.
- Block bases (`SlotAbs.le`, a base against an exit state): accepted, no slot, the same entries, fewer; refused, a slot
  of another U operand, of another class, a root the exit state does not name.  `SlotAbs.meet` keeps the entries two
  states have alike.
- C6, loads through the view 6 (of the slot, class `snap CallData`, held in `v1`), a value 7 held in a fresh `v9`:
  accepted, its field 0 against `v9 = extract_value v1 0`, the whole of it with no instruction (7 held in `v1`);
  refused, each a change to one thing the check reads: a carrier not defined, of a class no view's, a view of no
  aggregate, a field past the class's fields or the target type's; another U operand, another index, a U value the
  state holds, a value held elsewhere, not of the body; a path of two steps, a whole load held elsewhere.  And the
  snapshot condition: a load through the view after a store to the slot dropped it.
-/

namespace Fe.Link2.Reader

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H

/-- `decode_runtime_args<Evm, Sol, Runtime>`'s plan. -/
def draRec : FnRec := records.«decode_runtime_args__gfd19»

/-- Its body. -/
def draBody : Body := bodyOf P (draRec.func?.getD 0)

/-- Its U function's parameters. -/
def draParams : List (Nat × Fe.Sonatina.Ty) := ((irU.module.func? draRec.symbol).map (·.params)).getD []

/-- The class of a `CallData`: one `u256`. -/
def callData : Class := .agg (.cons (.word 256 false) .nil)

/-- The slot state after the store: root 0 holds `v1`, a `CallData`. -/
def stored : SlotAbs := { slots := [(0, .var 1, callData)] }

/-- A slot statement of `draBody`, from the state `a`, carried by the U instructions `is`. -/
def slot (a : Abs) (st : Statement) (is : List HStmt := []) (r : FnRec := draRec) (b : Body := draBody) :
    Option Abs :=
  slotOk P b r a st is

/-- `store (root 0) path ← v`. -/
def storeRoot (v : ValueId) (path : Path := #[]) : Statement := ⟨v, .store ⟨.root 0, path, 15⟩ ⟨v, .move⟩⟩

/-- `define v = makeView (root 0) path`. -/
def viewRoot (v : ValueId) (path : Path := #[]) : Statement := ⟨v, .define v (.makeView ⟨.root 0, path, 15⟩ .read)⟩

/-- `define v = load (root 0)`. -/
def loadRoot (v : ValueId) : Statement := ⟨v, .define v (.load ⟨.root 0, #[], 15⟩ .copy)⟩

/-- A U instruction. -/
def anInst : HStmt := ⟨[(1, .struct "layout_1")], .base (.call "input" [])⟩

/-! ## Accepted -/

-- the fixture's statements are the ones named
#guard stmtAt draBody 3 == storeRoot 3
#guard stmtAt draBody 6 == viewRoot 6
#guard stmtAt draBody 11 == viewRoot 11

-- the entry: the local slot `input`, which the plan holds in SSA values
#guard entryOk P draBody draRec draParams

-- the store: the slot holds `v1`, a `CallData`
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3) = some ⟨[(3, callData)], [1], stored, [], 0, []⟩

-- a view of the slot: a snapshot of a `CallData`, held in `v1`
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (viewRoot 6) = some ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩
#guard slot ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (viewRoot 11) =
  some ⟨[(11, .snap callData), (6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩

-- a load of the slot into 2 (a `CallData` the plan holds in `v1`)
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (loadRoot 2) = some ⟨[(2, callData), (3, callData)], [1], stored, [], 0, []⟩

-- the class read is the slot state's, whatever the value's type: a view of a slot of words is a snapshot of a word
#guard slot ⟨[(3, callData)], [1], { slots := [(0, .var 1, .word 256 false)] }, [], 0, []⟩ (viewRoot 6) =
  some ⟨[(6, .snap (.word 256 false)), (3, callData)], [1], { slots := [(0, .var 1, .word 256 false)] }, [], 0, []⟩

-- a store drops the views the state had (6 and 11), and replaces the slot's entry
#guard slot ⟨[(11, .snap callData), (6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3) =
  some ⟨[(3, callData)], [1], stored, [], 0, []⟩

-- it drops every entry of a value whose latest is a view, so the earlier one does not come back
#guard slot ⟨[(6, .snap callData), (6, callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3) =
  some ⟨[(3, callData)], [1], stored, [], 0, []⟩

/-! ## A store, refused -/

-- a path into the slot
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3 #[.field 0]) = none

-- a root the plan holds in an object, or erased
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3) (r := { draRec with roots := [(0, .obj 0)] }) = none
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3) (r := { draRec with roots := [(0, .erased)] }) = none

-- a root that is no local slot and no parameter's place (a temporary)
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3)
  (b := { draBody with roots := #[⟨.temporary 3, 15, .memory, false⟩] }) = none

-- a place that is no root
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ ⟨3, .store ⟨.capabilityTarget 0, #[], 15⟩ ⟨3, .move⟩⟩ = none

-- a source not yet defined
#guard slot ⟨[], [1], {}, [], 0, []⟩ (storeRoot 3) = none

-- a source held nowhere
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3) (r := { draRec with values := draRec.values.filter (·.1 != 3) }) = none

-- a source of a class that reads a cell (a view), also when an earlier entry of it is of a `CallData`
#guard slot ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 6) = none
#guard slot ⟨[(3, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3) = none

-- a U instruction carrying it
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (storeRoot 3) [anInst] = none

/-! ## A view or a load, refused -/

-- a slot not yet stored
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (viewRoot 6) = none

-- a path into the slot
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (viewRoot 6 #[.field 0]) = none

-- a root the plan holds in an object
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (viewRoot 6) (r := { draRec with roots := [(0, .obj 0)] }) = none

-- a value U holds elsewhere than the slot
#guard slot ⟨[(3, callData)], [1], { slots := [(0, .var 3, callData)] }, [], 0, []⟩ (viewRoot 6) = none

-- a value not of the body
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (viewRoot 100) = none

-- a U instruction carrying it
#guard slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (viewRoot 6) [anInst] = none

/-! ## The entry, refused -/

-- a local slot the plan holds nowhere, marks erased, or holds in an object
#guard !entryOk P draBody { draRec with roots := [] } draParams
#guard !entryOk P draBody { draRec with roots := [(0, .erased)] } draParams
#guard !entryOk P draBody { draRec with roots := [(0, .obj 0)] } draParams

/-! ## The entry's inputs (E1) -/

/-- `draBody` with a parameter's place, root 1 (a `CallData`), that argument 0 starts out in, besides its value 0. -/
def placeBody : Body :=
  { draBody with
    roots := draBody.roots.push ⟨.paramPlace 0, 15, .memory, false⟩
    inputs := draBody.inputs.push ⟨.param 0 .memory false, .root 1⟩ }

/-- The same with the place's input only. -/
def placeOnly : Body := { placeBody with inputs := #[⟨.param 0 .memory false, .root 1⟩] }

/-- `draRec` promoting the place too. -/
def placeRec : FnRec := { draRec with roots := draRec.roots ++ [(1, .ssa)] }

/-- `draRec` erasing argument 0 (no plan parameter carries it, no U parameter), its value 0 held nowhere. -/
def erasedRec : FnRec := { draRec with params := [], values := draRec.values.filter (·.1 != 0) }

-- a parameter's place U promotes, written by argument 0, which `v0` carries as an unread reference
#guard entryOk P placeBody placeRec draParams
#guard entryOk P placeOnly placeRec draParams

-- the place holds what `v0` holds, of its class
#guard (entryAbs P placeBody placeRec draParams).slots == { slots := [(1, .var 0, .zeroRef)] }

-- a store to the place, like one to a local slot
#guard slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ ⟨3, .store ⟨.root 1, #[], 15⟩ ⟨3, .move⟩⟩ (r := placeRec)
  (b := placeBody) = some ⟨[(3, callData)], [1], { slots := [(1, .var 1, callData)] }, [], 0, []⟩

-- an argument the plan erases, its value held nowhere
#guard entryOk P draBody erasedRec []

-- refused: an argument the plan erases whose value U holds
#guard !entryOk P draBody { erasedRec with values := draRec.values } []

-- refused: a parameter's place the plan does not promote
#guard !entryOk P placeOnly { placeRec with roots := draRec.roots ++ [(1, .erased)] } draParams

-- refused: a parameter's place of a view type (`materialize` would copy the argument into a cell)
#guard !entryOk P { placeOnly with roots := draBody.roots.push ⟨.paramPlace 0, 28, .memory, false⟩ } placeRec
  draParams

-- refused: its argument carried by no plan parameter, or at a class that reads a cell
#guard !entryOk P placeOnly { placeRec with params := [] } []
#guard !entryOk P placeOnly { placeRec with params := [⟨.param 0, .snap callData⟩] } draParams

-- refused: a session copy, of a value or into a place
#guard !entryOk P { draBody with inputs := #[⟨.param 0 .memory true, .value 0⟩] } draRec draParams
#guard !entryOk P { placeOnly with inputs := #[⟨.param 0 .memory true, .root 1⟩] } placeRec draParams

-- refused: two inputs to one value, or to one root
#guard !entryOk P { draBody with inputs := draBody.inputs ++ draBody.inputs } draRec draParams
#guard !entryOk P { placeOnly with inputs := placeOnly.inputs ++ placeOnly.inputs } placeRec draParams

/-! ## Block bases -/

/-- An exit state with two slots: root 0 after the store, and a root 2 holding a byte. -/
def exitSlots : SlotAbs := { slots := [(0, .var 1, callData), (2, .imm 8 1, .word 8 false)] }

-- accepted: no slot, the same entries, fewer
#guard SlotAbs.le {} exitSlots
#guard SlotAbs.le exitSlots exitSlots
#guard SlotAbs.le stored exitSlots

-- refused: a slot of another U operand, of another class, a root the exit state does not name
#guard !SlotAbs.le { slots := [(0, .var 2, callData)] } exitSlots
#guard !SlotAbs.le { slots := [(0, .var 1, .word 256 false)] } exitSlots
#guard !SlotAbs.le { slots := [(1, .var 1, callData)] } exitSlots
#guard !SlotAbs.le exitSlots stored

-- the meet: the entries both have alike
#guard (SlotAbs.meet exitSlots { slots := [(0, .var 1, callData), (2, .imm 8 2, .word 8 false)] }).slots == stored.slots
#guard (SlotAbs.meet exitSlots exitSlots).slots == exitSlots.slots

/-! ## C6: loads through a view -/

/-- The place of a load through the view `c` along `path`. -/
def viewPlace (c : ValueId) (path : Path := #[.field 0]) : IR.Place := ⟨.capabilityTarget c, path, 15⟩

/-- The state after the view 6 of the slot. -/
def viewed : Abs := ⟨[(6, .snap callData)], [1], stored, [], 0, []⟩

/-- The plan with 7 held in `v9`. -/
def draRec7 : FnRec := { draRec with values := (7, .value 9) :: draRec.values }

/-- `v9 = extract_value o k`. -/
def extract (o : Fe.Sonatina.Operand := .var 1) (k : Nat := 0) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .extractConst o k⟩

-- the fixture: 6 is a view whose target is the slot's type, a product of one field, held in `v1`
#guard viewTarget? P draBody 6 == some 15
#guard draRec.val 6 == some (.var 1)

-- accepted: field 0 against `v9 = extract_value v1 0`; the whole, held in `v1` with no instruction
#guard viewLoad1Ok P draBody draRec7 viewed 7 (viewPlace 6) extract =
  some ⟨[(7, .word 256 false), (6, .snap callData)], [9, 1], stored, [], 0, []⟩
#guard viewLoad0Ok P draBody { draRec with values := (7, .value 1) :: draRec.values } viewed 7 (viewPlace 6 #[]) =
  some ⟨[(7, callData), (6, .snap callData)], [1], stored, [], 0, []⟩

-- refused: a carrier not defined, of a class no view's, a view of no aggregate
#guard viewLoad1Ok P draBody draRec7 ⟨[], [1], stored, [], 0, []⟩ 7 (viewPlace 6) extract = none
#guard viewLoad1Ok P draBody draRec7 ⟨[(6, callData)], [1], stored, [], 0, []⟩ 7 (viewPlace 6) extract = none
#guard viewLoad1Ok P draBody draRec7 ⟨[(6, .snap (.word 256 false))], [1], stored, [], 0, []⟩ 7 (viewPlace 6) extract = none

-- refused: a field past the class's fields; past the target type's (a class of two fields)
#guard viewLoad1Ok P draBody draRec7 viewed 7 (viewPlace 6 #[.field 1]) (extract (k := 1)) = none
#guard viewLoad1Ok P draBody draRec7 ⟨[(6, .snap (.agg (.cons (.word 256 false) (.cons (.word 8 false) .nil))))], [1],
  stored, [], 0, []⟩ 7 (viewPlace 6 #[.field 1]) (extract (k := 1)) = none

-- refused: another U operand, another index, a U value the state holds
#guard viewLoad1Ok P draBody draRec7 viewed 7 (viewPlace 6) (extract (o := .var 2)) = none
#guard viewLoad1Ok P draBody draRec7 viewed 7 (viewPlace 6) (extract (k := 1)) = none
#guard viewLoad1Ok P draBody { draRec with values := (7, .value 1) :: draRec.values } viewed 7 (viewPlace 6)
  (extract (u := 1)) = none

-- refused: a value held elsewhere, not of the body
#guard viewLoad1Ok P draBody draRec viewed 7 (viewPlace 6) extract = none
#guard viewLoad1Ok P draBody { draRec with values := (100, .value 9) :: draRec.values } viewed 100 (viewPlace 6)
  extract = none

-- refused: a path of two steps; a carrier of a type that is no capability (the slot's root, value 3)
#guard viewLoad1Ok P draBody draRec7 viewed 7 (viewPlace 6 #[.field 0, .field 0]) extract = none
#guard viewLoad1Ok P draBody draRec7 ⟨[(3, .snap callData)], [1], stored, [], 0, []⟩ 7 (viewPlace 3) extract = none

-- refused: the view after a store to the slot, which drops it (the store itself accepted)
#guard (slot ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3)).isSome
#guard ((slot ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3)).bind fun a =>
  viewLoad1Ok P draBody draRec7 a 7 (viewPlace 6) extract) = none
#guard ((slot ⟨[(6, .snap callData), (3, callData)], [1], stored, [], 0, []⟩ (storeRoot 3)).bind fun a =>
  slot a ⟨7, .define 7 (.load (viewPlace 6) .copy)⟩ [extract] (r := draRec7)) = none

-- the dispatcher takes both: field 0 with its instruction, the whole with none
#guard slot viewed ⟨7, .define 7 (.load (viewPlace 6) .copy)⟩ [extract] (r := draRec7) =
  some ⟨[(7, .word 256 false), (6, .snap callData)], [9, 1], stored, [], 0, []⟩
#guard slot viewed ⟨7, .define 7 (.load (viewPlace 6 #[]) .copy)⟩ (r := { draRec with values := (7, .value 1) ::
  draRec.values }) = some ⟨[(7, callData), (6, .snap callData)], [1], stored, [], 0, []⟩

-- refused: the whole, held elsewhere, or with a path
#guard viewLoad0Ok P draBody draRec7 viewed 7 (viewPlace 6 #[]) = none
#guard viewLoad0Ok P draBody { draRec with values := (7, .value 1) :: draRec.values } viewed 7 (viewPlace 6) = none

/-! ## D4 and S4a: `end` access and storage borrows -/

/-- A program with whole-slot (`Pair`) and packed (`Packed`) storage structs. -/
def stoProg : Program :=
  let u256Ty : TypeInfo :=
    { name := "u256", kind := .int 256 false, memory := none, storage := some ⟨1, none, none, #[]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let u8Ty : TypeInfo :=
    { name := "u8", kind := .int 8 false, memory := none, storage := some ⟨1, none, none, #[]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let pairTy : TypeInfo :=
    { name := "Pair", kind := .struct #[⟨some "a", 0⟩, ⟨some "b", 0⟩], memory := none,
      storage := some ⟨2, some #[⟨0, none, false, false, false⟩, ⟨1, none, false, false, false⟩], none,
        #[false, false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let packedTy : TypeInfo :=
    { name := "Packed", kind := .struct #[⟨some "x", 1⟩, ⟨some "y", 1⟩], memory := none,
      storage := some ⟨1, some #[⟨0, some ⟨0, 1⟩, true, false, true⟩, ⟨0, some ⟨1, 1⟩, true, false, true⟩], none,
        #[true, true]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let mutU256Ty : TypeInfo :=
    { name := "mut u256", kind := .capability .mut 0, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  { (default : Program) with types := #[u256Ty, u8Ty, pairTy, packedTy, mutU256Ty] }

/-- A body with a whole-slot storage provider (`root 0`), a packed storage provider (`root 1`), and an unmapped
    storage root (`root 2`). -/
def stoBody : Body :=
  let bd0 : ProviderBinding := ⟨0, 2, true, .contractField 0, .place, .storage, some 2⟩
  let bd1 : ProviderBinding := ⟨1, 3, true, .contractField 1, .place, .storage, some 3⟩
  { (default : Body) with
    roots := #[⟨.provider bd0, 2, .storage, true⟩, ⟨.provider bd1, 3, .storage, true⟩,
      ⟨.localSlot none, 2, .storage, true⟩]
    values := #[⟨4, false, .statement 0 0, none⟩, ⟨4, false, .statement 0 1, none⟩] }

/-- Its plan: `root 0` in `v3`, `root 1` in `v4`, `root 2` held nowhere; value 0 in `v3`, value 1 in `v9`. -/
def stoRec : FnRec :=
  { draRec with roots := [(0, .param 3), (1, .param 4)], values := [(0, .value 3), (1, .value 9)] }

/-- Initial checker state for the storage borrow tests. -/
def stoAbs : Abs := ⟨[], [3, 4], {}, [], 0, []⟩

/-- `u = add vp (imm 256 n)`. -/
def addOff (vp n : Nat) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .base (.bin .add (.var vp) (.imm 256 n))⟩

/-- `u = add (imm 256 n) vp`. -/
def addOffRev (vp n : Nat) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .base (.bin .add (.imm 256 n) (.var vp))⟩

/-- `define v = borrow (root k) path`. -/
def borrowStmt (v k : Nat) (path : Path := #[]) (kind : BorrowKind := .mut)
    (prov : Option AddressSpace := none) : Statement :=
  ⟨v, .define v (.borrow ⟨.root k, path, 4⟩ kind prov)⟩

-- accepted (D4): `end` with no U instruction
#guard slot stoAbs ⟨0, .end 0⟩ = some stoAbs

-- accepted (S4a): whole storage borrow (`path = []`, no U instruction)
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 0 0 #[] .ref (some .storage)) [] =
  some ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩

-- accepted (S4a): storage field borrow at offset 0 (no U instruction)
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 0 0 #[.field 0]) [] =
  some ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩

-- accepted (S4a): storage field borrow at nonzero offset `n = 1` (`add vp n`, either operand order)
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 1 0 #[.field 1]) [addOff 3 1] =
  some ⟨[(1, .stateRef .storage)], [9, 3, 4], {}, [], 0, []⟩
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 1 0 #[.field 1]) [addOffRev 3 1] =
  some ⟨[(1, .stateRef .storage)], [9, 3, 4], {}, [], 0, []⟩

-- refused (D4): `end` with a U instruction
#guard slot stoAbs ⟨0, .end 0⟩ [anInst] = none

-- refused (S4a): wrong slot constant
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 1 0 #[.field 1]) [addOff 3 2] = none
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 1 0 #[.field 0]) [addOff 3 1] = none

-- refused (S4a): nonzero offset with no `add`
#guard slotOk stoProg stoBody { stoRec with values := [(1, .value 3)] } stoAbs (borrowStmt 1 0 #[.field 1]) [] = none

-- refused (S4a): param holding no root
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 0 2 #[]) [] = none

-- refused (S4a): partial-lane borrow (packed field)
#guard slotOk stoProg stoBody { stoRec with values := [(0, .value 4)] } stoAbs (borrowStmt 0 1 #[.field 0]) [] = none
#guard slotOk stoProg stoBody stoRec stoAbs (borrowStmt 1 1 #[.field 0]) [addOff 4 0] = none

/-! ## C9: `makeView (capabilityTarget c) []` -/

/-- `define v = makeView (capabilityTarget c) path`. -/
def capViewStmt (v c : ValueId) (path : Path := #[]) (pty : TypeId := 0) (id : Nat := v) : Statement :=
  ⟨id, .define v (.makeView ⟨.capabilityTarget c, path, pty⟩ .read)⟩

-- the fixture: `draBody`'s statement 0 is `define 1 = makeView (capabilityTarget 0) []`
#guard stmtAt draBody 0 == capViewStmt 1 0 (pty := (viewTarget? P draBody 0).getD 0) (id := 0)

-- accepted (C9): `zeroRef` carrier (`Evm`), erased view (`r.val 1 = none`)
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (stmtAt draBody 0) =
  some ⟨[(1, .erasedCap), (0, .zeroRef)], [0], {}, [], 0, []⟩

-- accepted (C9): `zeroRef` carrier, non-erased view held in the carrier's operand
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (stmtAt draBody 0)
  (r := { draRec with values := (1, .value 0) :: draRec.values }) =
  some ⟨[(1, .zeroRef), (0, .zeroRef)], [0], {}, [], 0, []⟩

-- accepted (C9): `snap C` carrier, held in the carrier's operand
#guard slot viewed (capViewStmt 7 6)
  (r := { draRec with values := (7, .value 1) :: draRec.values }) =
  some ⟨[(7, .snap callData), (6, .snap callData)], [1], stored, [], 0, []⟩

-- accepted (C9): `stateRef .storage` carrier, target pinned to no other space, held in the carrier's operand
#guard slotOk stoProg stoBody { stoRec with values := [(0, .value 3), (1, .value 3)] }
  ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ (capViewStmt 1 0) [] =
  some ⟨[(1, .stateRef .storage), (0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩

-- refused (C9): non-empty path
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (capViewStmt 1 0 #[.field 0]) = none
#guard slot viewed (capViewStmt 7 6 #[.field 0])
  (r := { draRec with values := (7, .value 1) :: draRec.values }) = none
#guard slotOk stoProg stoBody { stoRec with values := [(0, .value 3), (1, .value 3)] }
  ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ (capViewStmt 1 0 #[.field 0]) [] = none

-- refused (C9): missing `viewTarget?` (non-capability type or missing value)
#guard slot ⟨[(3, .zeroRef)], [1], {}, [], 0, []⟩ (capViewStmt 1 3) = none
#guard slot ⟨[(99, .zeroRef)], [0], {}, [], 0, []⟩ (capViewStmt 1 99) = none

-- accepted (C9): `snap` and `stateRef` carriers with erased view (`r.val v = none`)
example : slot viewed (capViewStmt 7 6) (r := { draRec with values := draRec.values.filter (·.1 != 7) }) =
    some ⟨[(7, .erasedCap), (6, .snap callData)], [1], stored, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg stoBody { stoRec with values := [(0, .value 3)] }
    ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ (capViewStmt 1 0) [] =
    some ⟨[(1, .erasedCap), (0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ := by decide +kernel

-- refused (C9): wrong U value (different operand or immediate)
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (stmtAt draBody 0)
  (r := { draRec with values := (1, .value 2) :: draRec.values }) = none
#guard slot viewed (capViewStmt 7 6) (r := draRec7) = none
#guard slotOk stoProg stoBody stoRec ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ (capViewStmt 1 0) [] = none

-- refused (C9): `stateRef` target pinned to another space
#guard slotOk { stoProg with types := stoProg.types.modify 0 fun t => { t with pinned := some .transient } }
  stoBody { stoRec with values := [(0, .value 3), (1, .value 3)] }
  ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ (capViewStmt 1 0) [] = none

-- refused (C9): carrier not defined, or of unsupported class, or result out of bounds
#guard slot ⟨[], [0], {}, [], 0, []⟩ (stmtAt draBody 0) = none
#guard slot ⟨[(0, .word 256 false)], [0], {}, [], 0, []⟩ (stmtAt draBody 0) = none
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (capViewStmt 100 0) = none

-- refused (C9): 1 U instruction
#guard slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (stmtAt draBody 0) [anInst] = none
#guard slot viewed (capViewStmt 7 6) [extract]
  (r := { draRec with values := (7, .value 1) :: draRec.values }) = none


/-! ## C8 field loads: `load (root k) [.field i]` against `extract_value` -/

/-- `define v = load (root k) path`. -/
def rootLoadStmt (v k : ValueId) (path : Path := #[.field 0]) (pty : TypeId := 14) : Statement :=
  ⟨v, .define v (.load ⟨.root k, path, pty⟩ .copy)⟩

-- accepted (C8 field load): `load (root 0) [.field 0]` against `v9 = extract_value v1 0`
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract] (r := draRec7) =
    some ⟨[(7, .word 256 false), (3, callData)], [9, 1], stored, [], 0, []⟩ := by decide +kernel

-- refused (C8 field load): slot not stored, or holds non-aggregate class
example : slot ⟨[(3, callData)], [1], {}, [], 0, []⟩ (rootLoadStmt 7 0) [extract] (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], { slots := [(0, .var 1, .word 256 false)] }, [], 0, []⟩ (rootLoadStmt 7 0) [extract]
    (r := draRec7) = none := by decide +kernel

-- refused (C8 field load): field index past class's fields, or past root type's fields
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0 #[.field 1]) [extract (k := 1)]
    (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], { slots := [(0, .var 1, .agg (.cons (.word 256 false) (.cons (.word 8 false) .nil)))] }, [], 0, []⟩
    (rootLoadStmt 7 0 #[.field 1]) [extract (k := 1)] (r := draRec7) = none := by decide +kernel

-- refused (C8 field load): non-SSA slot root (`temporary`), wrong U operand, wrong index, U dst in `dU`
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract]
    (b := { draBody with roots := #[⟨.temporary 3, 15, .memory, false⟩] }) (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract (o := .var 2)]
    (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract (k := 1)]
    (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract (u := 1)]
    (r := { draRec with values := (7, .value 1) :: draRec.values }) = none := by decide +kernel

-- refused (C8 field load): value held elsewhere, out of bounds, 0 U instructions, wrong instruction
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [extract] = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 100 0) [extract]
    (r := { draRec with values := (100, .value 9) :: draRec.values }) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [] (r := draRec7) = none := by decide +kernel
example : slot ⟨[(3, callData)], [1], stored, [], 0, []⟩ (rootLoadStmt 7 0) [anInst] (r := draRec7) = none := by decide +kernel

/-! ## State field loads/stores (`evm_sload`, `evm_sstore`, `evm_tload`, `evm_tstore`) and capability borrows -/

/-- Extended storage/transient test program:
    0=`u256`, 1=`u8`, 2=`Pair` (slot 0: `u256`, slot 1: `u256`), 3=`Packed`, 4=`mut u256`,
    5=`Wrapper` (`Pair` at slot 0), 6=`mut Pair`, 7=`mut Wrapper`, 8=`NewtypeU256` (`laneBytes = 32`). -/
def stoProg2 : Program :=
  let pairRef : TypeInfo :=
    { name := "mut Pair", kind := .capability .mut 2, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let wrapTy : TypeInfo :=
    { name := "Wrapper", kind := .struct #[⟨some "inner", 2⟩], memory := none,
      storage := some ⟨2, some #[⟨0, none, false, false, false⟩], none, #[false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let wrapRef : TypeInfo :=
    { name := "mut Wrapper", kind := .capability .mut 5, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let newtypeTy : TypeInfo :=
    { name := "NewtypeU256", kind := .struct #[⟨some "w", 0⟩], memory := none,
      storage := some ⟨1, some #[⟨0, none, false, false, false⟩], some 32, #[false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  { stoProg with types := stoProg.types ++ #[wrapTy, pairRef, wrapRef, newtypeTy] }

/-- Body with storage `Pair` (`root 0`), packed (`root 1`), storage `Wrapper` (`root 2`),
    transient `Pair` (`root 3`), and storage `NewtypeU256` (`root 4`), plus capability carrier values `0..4`. -/
def stoBody2 : Body :=
  let bd0 : ProviderBinding := ⟨0, 2, true, .contractField 0, .place, .storage, some 2⟩
  let bd1 : ProviderBinding := ⟨1, 3, true, .contractField 1, .place, .storage, some 3⟩
  let bd2 : ProviderBinding := ⟨2, 5, true, .contractField 2, .place, .storage, some 5⟩
  let bd3 : ProviderBinding := ⟨3, 2, true, .contractField 3, .place, .transient, some 2⟩
  let bd4 : ProviderBinding := ⟨4, 8, true, .contractField 4, .place, .storage, some 8⟩
  { (default : Body) with
    roots := #[⟨.provider bd0, 2, .storage, true⟩, ⟨.provider bd1, 3, .storage, true⟩,
      ⟨.provider bd2, 5, .storage, true⟩, ⟨.provider bd3, 2, .transient, true⟩,
      ⟨.provider bd4, 8, .storage, true⟩]
    values := #[
      ⟨4, false, .statement 0 0, none⟩,   -- v0 : mut u256
      ⟨6, false, .statement 0 1, none⟩,   -- v1 : mut Pair
      ⟨7, false, .statement 0 2, none⟩,   -- v2 : mut Wrapper
      ⟨0, false, .statement 0 3, none⟩,   -- v3 : u256
      ⟨0, false, .statement 0 4, none⟩    -- v4 : u256
    ] }

def stoRec2 : FnRec :=
  { draRec with
    roots := [(0, .param 3), (1, .param 4), (2, .param 5), (3, .param 6), (4, .param 7)],
    values := [(0, .value 3), (1, .value 5), (2, .value 5), (3, .value 9), (4, .value 8)] }

def sloadInst (aop : Fe.Sonatina.Operand := .var 3) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .base (.evm .sload [aop])⟩

def tloadInst (aop : Fe.Sonatina.Operand := .var 6) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .base (.evm .tload [aop])⟩

def sstoreInst (aop vop : Fe.Sonatina.Operand) : HStmt :=
  ⟨[], .base (.evm .sstore [aop, vop])⟩

def tstoreInst (aop vop : Fe.Sonatina.Operand) : HStmt :=
  ⟨[], .base (.evm .tstore [aop, vop])⟩

def loadRootPath (v k : ValueId) (path : Path) : Statement :=
  ⟨v, .define v (.load ⟨.root k, path, 0⟩ .copy)⟩

def storeRootPath (k : ValueId) (path : Path) (src : ValueId) : Statement :=
  ⟨src, .store ⟨.root k, path, 0⟩ ⟨src, .copy⟩⟩

def loadCapPath (v c : ValueId) (path : Path) : Statement :=
  ⟨v, .define v (.load ⟨.capabilityTarget c, path, 0⟩ .copy)⟩

def storeCapPath (c : ValueId) (path : Path) (src : ValueId) : Statement :=
  ⟨src, .store ⟨.capabilityTarget c, path, 0⟩ ⟨src, .copy⟩⟩

def capBorrowStmt (v c : ValueId) (path : Path := #[]) (kind : BorrowKind := .mut) : Statement :=
  ⟨v, .define v (.borrow ⟨.capabilityTarget c, path, 4⟩ kind none)⟩

-- accepted (`stateLoadOk`): storage root `[.field 0]`, 2-step `[.field 0, .field 0]`, transient root `[.field 0]`
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3, 4, 5, 6, 7], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0]) [sloadInst (.var 3) 9] =
    some ⟨[(3, .word 256 false)], [9, 3, 4, 5, 6, 7], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3, 4, 5, 6, 7], {}, [], 0, []⟩
    (loadRootPath 3 2 #[.field 0, .field 0]) [sloadInst (.var 5) 9] =
    some ⟨[(3, .word 256 false)], [9, 3, 4, 5, 6, 7], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3, 4, 5, 6, 7], {}, [], 0, []⟩
    (loadRootPath 3 3 #[.field 0]) [tloadInst (.var 6) 9] =
    some ⟨[(3, .word 256 false)], [9, 3, 4, 5, 6, 7], {}, [], 0, []⟩ := by decide +kernel

-- accepted (`stateLoadOk`): capabilityTarget `[]`, `[.field 0]`, `[.field 0, .field 0]`, storage and transient
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(0, .stateRef .storage)], [3], {}, [], 0, []⟩
    (loadCapPath 3 0 #[]) [sloadInst (.var 3) 9] =
    some ⟨[(3, .word 256 false), (0, .stateRef .storage)], [9, 3], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage)], [5], {}, [], 0, []⟩
    (loadCapPath 3 1 #[.field 0]) [sloadInst (.var 5) 9] =
    some ⟨[(3, .word 256 false), (1, .stateRef .storage)], [9, 5], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(2, .stateRef .storage)], [5], {}, [], 0, []⟩
    (loadCapPath 3 2 #[.field 0, .field 0]) [sloadInst (.var 5) 9] =
    some ⟨[(3, .word 256 false), (2, .stateRef .storage)], [9, 5], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .transient)], [5], {}, [], 0, []⟩
    (loadCapPath 3 1 #[.field 0]) [tloadInst (.var 5) 9] =
    some ⟨[(3, .word 256 false), (1, .stateRef .transient)], [9, 5], {}, [], 0, []⟩ := by decide +kernel

-- accepted (`stateStoreOk`): root & capabilityTarget, storage & transient, `[]`, `[.field 0]`, `[.field 0, .field 0]`
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [3, 8], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0] 4) [sstoreInst (.var 3) (.var 8)] =
    some ⟨[(4, .word 256 false)], [3, 8], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [5, 8], {}, [], 0, []⟩
    (storeRootPath 2 #[.field 0, .field 0] 4) [sstoreInst (.var 5) (.var 8)] =
    some ⟨[(4, .word 256 false)], [5, 8], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [6, 8], {}, [], 0, []⟩
    (storeRootPath 3 #[.field 0] 4) [tstoreInst (.var 6) (.var 8)] =
    some ⟨[(4, .word 256 false)], [6, 8], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(0, .stateRef .storage), (4, .word 256 false)], [3, 8], {}, [], 0, []⟩
    (storeCapPath 0 #[] 4) [sstoreInst (.var 3) (.var 8)] =
    some ⟨[(0, .stateRef .storage), (4, .word 256 false)], [3, 8], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage), (4, .word 256 false)], [5, 8], {}, [], 0, []⟩
    (storeCapPath 1 #[.field 0] 4) [sstoreInst (.var 5) (.var 8)] =
    some ⟨[(1, .stateRef .storage), (4, .word 256 false)], [5, 8], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .transient), (4, .word 256 false)], [5, 8], {}, [], 0, []⟩
    (storeCapPath 1 #[.field 0] 4) [tstoreInst (.var 5) (.var 8)] =
    some ⟨[(1, .stateRef .transient), (4, .word 256 false)], [5, 8], {}, [], 0, []⟩ := by decide +kernel

-- refused (`stateLoadOk` / `stateStoreOk`): nonzero slot offset, packed lane, newtype, space/op mismatch, 0 insts
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 1]) [sloadInst (.var 3) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [4], {}, [], 0, []⟩
    (loadRootPath 3 1 #[.field 0]) [sloadInst (.var 4) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [7], {}, [], 0, []⟩
    (loadRootPath 3 4 #[.field 0]) [sloadInst (.var 7) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0]) [tloadInst (.var 3) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [6], {}, [], 0, []⟩
    (loadRootPath 3 3 #[.field 0]) [sloadInst (.var 6) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[], [3, 9], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0]) [sloadInst (.var 3) 9] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [3, 8], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 1] 4) [sstoreInst (.var 3) (.var 8)] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [3, 8], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0] 4) [tstoreInst (.var 3) (.var 8)] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 8 false)], [3, 8], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0] 4) [sstoreInst (.var 3) (.var 8)] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(4, .word 256 false)], [3, 8], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0] 4) [] = none := by decide +kernel

-- accepted (`provBorrowOk` capability & transient borrows)
example : slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (capBorrowStmt 1 0 #[] .ref) [] =
    some ⟨[(1, .erasedCap), (0, .zeroRef)], [0], {}, [], 0, []⟩ := by decide +kernel
example : slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (capBorrowStmt 1 0 #[] .ref) []
    (r := { draRec with values := (1, .value 0) :: draRec.values }) =
    some ⟨[(1, .zeroRef), (0, .zeroRef)], [0], {}, [], 0, []⟩ := by decide +kernel
example : slot viewed (capBorrowStmt 7 6 #[] .mut) []
    (r := { draRec with values := (7, .value 1) :: draRec.values }) =
    some ⟨[(7, .snap callData), (6, .snap callData)], [1], stored, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(0, .value 3), (1, .value 3)] }
    ⟨[(0, .stateRef .storage)], [3], {}, [], 0, []⟩ (capBorrowStmt 1 0 #[] .mut) [] =
    some ⟨[(1, .stateRef .storage), (0, .stateRef .storage)], [3], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage)], [5], {}, [], 0, []⟩
    (capBorrowStmt 3 1 #[.field 1] .mut) [addOff 5 1] =
    some ⟨[(3, .stateRef .storage), (1, .stateRef .storage)], [9, 5], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .transient)], [5], {}, [], 0, []⟩
    (capBorrowStmt 3 1 #[.field 1] .ref) [addOffRev 5 1] =
    some ⟨[(3, .stateRef .transient), (1, .stateRef .transient)], [9, 5], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(0, .value 6), (1, .value 9)] }
    ⟨[], [6], {}, [], 0, []⟩ (borrowStmt 0 3 #[] .mut) [] =
    some ⟨[(0, .stateRef .transient)], [6], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(0, .value 6), (1, .value 9)] }
    ⟨[], [6], {}, [], 0, []⟩ (borrowStmt 1 3 #[.field 1] .mut) [addOff 6 1] =
    some ⟨[(1, .stateRef .transient)], [9, 6], {}, [], 0, []⟩ := by decide +kernel

-- refused (`provBorrowOk`): `mut` borrow on `zeroRef`, 0-inst `[.field 0]` on `capabilityTarget`, wrong offset, `u ∈ dU`
example : slot ⟨[(0, .zeroRef)], [0], {}, [], 0, []⟩ (capBorrowStmt 1 0 #[] .mut) [] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(1, .value 5), (3, .value 5)] }
    ⟨[(1, .stateRef .storage)], [5], {}, [], 0, []⟩ (capBorrowStmt 3 1 #[.field 0] .mut) [] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage)], [5], {}, [], 0, []⟩
    (capBorrowStmt 3 1 #[.field 1] .mut) [addOff 5 2] = none := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage)], [5, 9], {}, [], 0, []⟩
    (capBorrowStmt 3 1 #[.field 1] .mut) [addOff 5 1] = none := by decide +kernel


-- accepted (`provBorrowOk` / `slotOk`): `rootProvider` root `makeView` and `borrow` (`ref` and `mut`), 0 instructions
def rootProvProg : Program := stoProg

def rootProvBody : Body :=
  let rpBd : ProviderBinding := ⟨0, 2, true, .rootProvider, .rootObject, .memory, none⟩
  let cfBd : ProviderBinding := ⟨1, 2, true, .contractField 0, .place, .storage, some 2⟩
  let upBd : ProviderBinding := ⟨2, 2, true, .usesParam 0, .place, .storage, some 2⟩
  { (default : Body) with
    roots := #[
      ⟨.provider rpBd, 2, .memory, true⟩,
      ⟨.provider cfBd, 2, .storage, true⟩,
      ⟨.provider upBd, 2, .storage, true⟩]
    values := #[⟨4, false, .statement 0 0, none⟩] }

def rootProvRec : FnRec :=
  { draRec with roots := [(0, .erased), (1, .erased), (2, .erased)], values := [] }

def viewRootStmt (v k : ValueId) (path : Path := #[]) : Statement :=
  ⟨v, .define v (.makeView ⟨.root k, path, 4⟩ .read)⟩

example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 0 0) [] =
    some ⟨[(0, .erasedCap)], [], {}, [], 0, []⟩ := by decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (borrowStmt 0 0 #[] .ref) [] =
    some ⟨[(0, .erasedCap)], [], {}, [], 0, []⟩ := by decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (borrowStmt 0 0 #[] .mut) [] =
    some ⟨[(0, .erasedCap)], [], {}, [], 0, []⟩ := by decide +kernel
example : slot ⟨[(0, .erasedCap)], [], {}, [], 0, []⟩ (capBorrowStmt 1 0 #[] .mut) [] =
    some ⟨[(1, .erasedCap), (0, .erasedCap)], [], {}, [], 0, []⟩ := by decide +kernel

-- refused (`rootProvider`): non-empty path, non-erased value, param root, non-`rootProvider` root, out-of-bounds, 1 inst
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 0 0 #[.field 0]) [] = none := by
  decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (borrowStmt 0 0 #[.field 0] .mut) [] = none := by
  decide +kernel
example : slotOk rootProvProg rootProvBody { rootProvRec with values := [(0, .value 0)] }
    ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 0 0) [] = none := by decide +kernel
example : slotOk rootProvProg rootProvBody { rootProvRec with values := [(0, .value 0)] }
    ⟨[], [], {}, [], 0, []⟩ (borrowStmt 0 0 #[] .mut) [] = none := by decide +kernel
example : slotOk rootProvProg rootProvBody { rootProvRec with roots := [(0, .param 3)] }
    ⟨[], [3], {}, [], 0, []⟩ (viewRootStmt 0 0) [] = none := by decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 0 1) [] = none := by decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (borrowStmt 0 2 #[] .mut) [] = none := by
  decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 1 0) [] = none := by decide +kernel
example : slotOk rootProvProg rootProvBody rootProvRec ⟨[], [], {}, [], 0, []⟩ (viewRootStmt 0 0) [anInst] = none := by
  decide +kernel

-- accepted (`slotOk`): storage/transient provider `makeView` (0 and 1 insts) and `capabilityTarget` 1-inst `makeView`
example : slotOk stoProg stoBody stoRec stoAbs (viewRootStmt 0 0 #[]) [] =
    some ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg stoBody stoRec stoAbs (viewRootStmt 0 0 #[.field 0]) [] =
    some ⟨[(0, .stateRef .storage)], [3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg stoBody stoRec stoAbs (viewRootStmt 1 0 #[.field 1]) [addOff 3 1] =
    some ⟨[(1, .stateRef .storage)], [9, 3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(0, .value 6), (1, .value 9)] }
    ⟨[], [6], {}, [], 0, []⟩ (viewRootStmt 0 3 #[]) [] =
    some ⟨[(0, .stateRef .transient)], [6], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 { stoRec2 with values := [(0, .value 6), (1, .value 9)] }
    ⟨[], [6], {}, [], 0, []⟩ (viewRootStmt 1 3 #[.field 1]) [addOff 6 1] =
    some ⟨[(1, .stateRef .transient)], [9, 6], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg2 stoBody2 stoRec2 ⟨[(1, .stateRef .storage)], [5], {}, [], 0, []⟩
    (capViewStmt 3 1 #[.field 1]) [addOff 5 1] =
    some ⟨[(3, .stateRef .storage), (1, .stateRef .storage)], [9, 5], {}, [], 0, []⟩ := by decide +kernel

-- refused (`makeView` on storage/transient): nonzero offset at 0 insts, packed lane, wrong offset
example : slotOk stoProg stoBody { stoRec with values := [(1, .value 3)] } stoAbs
    (viewRootStmt 1 0 #[.field 1]) [] = none := by decide +kernel
example : slotOk stoProg stoBody { stoRec with values := [(0, .value 4)] } stoAbs
    (viewRootStmt 0 1 #[.field 0]) [] = none := by decide +kernel
example : slotOk stoProg stoBody stoRec stoAbs
    (viewRootStmt 1 0 #[.field 1]) [addOff 3 2] = none := by decide +kernel



/-! ## 2-instruction non-zero-offset state loads and stores (`stateLoad2Ok`, `stateStore2Ok`) -/

/-- Extended storage/transient program with `Outer` (type 9: slot 0 = `Pair`, slot 2 = `Pair`), so
    `[.field 1, .field 1]` has cumulative slot offset `2 + 1 = 3`. -/
def stoProg3 : Program :=
  let outerTy : TypeInfo :=
    { name := "Outer", kind := .struct #[⟨some "fst", 2⟩, ⟨some "snd", 2⟩], memory := none,
      storage := some ⟨4, some #[⟨0, none, false, false, false⟩, ⟨2, none, false, false, false⟩], none,
        #[false, false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let outerRef : TypeInfo :=
    { name := "mut Outer", kind := .capability .mut 9, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  { stoProg2 with types := stoProg2.types ++ #[outerTy, outerRef] }

def stoBody3 : Body :=
  let bd0 : ProviderBinding := ⟨0, 9, true, .contractField 0, .place, .storage, some 9⟩
  let bd1 : ProviderBinding := ⟨1, 2, true, .contractField 1, .place, .transient, some 2⟩
  let bd2 : ProviderBinding := ⟨2, 3, true, .contractField 2, .place, .storage, some 3⟩
  let bd3 : ProviderBinding := ⟨3, 8, true, .contractField 3, .place, .storage, some 8⟩
  { (default : Body) with
    roots := #[⟨.provider bd0, 9, .storage, true⟩, ⟨.provider bd1, 2, .transient, true⟩,
      ⟨.provider bd2, 3, .storage, true⟩, ⟨.provider bd3, 8, .storage, true⟩]
    values := #[
      ⟨10, false, .statement 0 0, none⟩,  -- v0 : mut Outer
      ⟨6, false, .statement 0 1, none⟩,   -- v1 : mut Pair
      ⟨1, false, .statement 0 2, none⟩,   -- v2 : u8
      ⟨0, false, .statement 0 3, none⟩,   -- v3 : u256
      ⟨0, false, .statement 0 4, none⟩    -- v4 : u256
    ] }

def stoRec3 : FnRec :=
  { draRec with
    roots := [(0, .param 3), (1, .param 4), (2, .param 5), (3, .param 6)],
    values := [(0, .value 7), (1, .value 8), (2, .value 9), (3, .value 10), (4, .value 11)] }

def subOff (vp n : Nat) (u : Nat := 9) : HStmt :=
  ⟨[(u, .int 256)], .base (.bin .sub (.var vp) (.imm 256 n))⟩

-- accepted (`stateLoad2Ok`): `.root` storage (`[.field 1]`, `[.field 1, .field 1]`) & transient, both `add` orders
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false)], [10, 9, 3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 1, .field 1]) [addOffRev 3 3 9, sloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false)], [10, 9, 3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 1 #[.field 1]) [addOff 4 1 9, tloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false)], [10, 9, 3, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 1 #[.field 1]) [addOffRev 4 1 9, tloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false)], [10, 9, 3, 4], {}, [], 0, []⟩ := by decide +kernel

-- accepted (`stateLoad2Ok`): `.capabilityTarget` storage (multi-field) & transient, both `add` orders
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(0, .stateRef .storage)], [7], {}, [], 0, []⟩
    (loadCapPath 3 0 #[.field 1, .field 1]) [addOff 7 3 9, sloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false), (0, .stateRef .storage)], [10, 9, 7], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(1, .stateRef .transient)], [8], {}, [], 0, []⟩
    (loadCapPath 3 1 #[.field 1]) [addOffRev 8 1 9, tloadInst (.var 9) 10] =
    some ⟨[(3, .word 256 false), (1, .stateRef .transient)], [10, 9, 8], {}, [], 0, []⟩ := by decide +kernel

-- accepted (`stateStore2Ok`): `.root` and `.capabilityTarget`, storage & transient, multi-field, both `add` orders
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 1, .field 1] 4) [addOff 3 3 9, sstoreInst (.var 9) (.var 11)] =
    some ⟨[(4, .word 256 false)], [9, 3, 11], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [4, 11], {}, [], 0, []⟩
    (storeRootPath 1 #[.field 1] 4) [addOffRev 4 1 9, tstoreInst (.var 9) (.var 11)] =
    some ⟨[(4, .word 256 false)], [9, 4, 11], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(0, .stateRef .storage), (4, .word 256 false)], [7, 11], {}, [], 0, []⟩
    (storeCapPath 0 #[.field 1, .field 1] 4) [addOffRev 7 3 9, sstoreInst (.var 9) (.var 11)] =
    some ⟨[(0, .stateRef .storage), (4, .word 256 false)], [9, 7, 11], {}, [], 0, []⟩ := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(1, .stateRef .transient), (4, .word 256 false)], [8, 11], {}, [], 0, []⟩
    (storeCapPath 1 #[.field 1] 4) [addOff 8 1 9, tstoreInst (.var 9) (.var 11)] =
    some ⟨[(1, .stateRef .transient), (4, .word 256 false)], [9, 8, 11], {}, [], 0, []⟩ := by decide +kernel

-- refused (`stateLoad2Ok` / `stateStore2Ok`): wrong offset, wrong space, clobbered `u1`/`u2`, mismatched `u1`,
-- partial lane, newtype, wrong op, narrow integer
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 1, .field 1]) [addOff 3 2 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 1, .field 1] 4) [addOff 3 2 9, sstoreInst (.var 9) (.var 11)] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, tloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 1 #[.field 1]) [addOff 4 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0, .field 1] 4) [addOff 3 1 9, tstoreInst (.var 9) (.var 11)] = none := by
  decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [4, 11], {}, [], 0, []⟩
    (storeRootPath 1 #[.field 1] 4) [addOff 4 1 9, sstoreInst (.var 9) (.var 11)] = none := by decide +kernel
-- clobbered `u1` (`9 ∈ dU`)
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 9], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 9, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0, .field 1] 4) [addOff 3 1 9, sstoreInst (.var 9) (.var 11)] = none := by
  decide +kernel
-- clobbered `u2` (`10 ∈ dU`, or `u2 = u1`)
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 10], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 { stoRec3 with values := [(3, .value 9)] } ⟨[], [3], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sloadInst (.var 9) 9] = none := by decide +kernel
-- mismatched `u1`
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sloadInst (.var 99) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0, .field 1] 4) [addOff 3 1 9, sstoreInst (.var 99) (.var 11)] = none := by
  decide +kernel
-- partial lane (`root 2`) and newtype (`root 3`)
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [5], {}, [], 0, []⟩
    (loadRootPath 3 2 #[.field 1]) [addOff 5 0 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [6], {}, [], 0, []⟩
    (loadRootPath 3 3 #[.field 0]) [addOff 6 0 9, sloadInst (.var 9) 10] = none := by decide +kernel
-- wrong op (`sub`, `sload` on store, `sstore` on load) and narrow integer (`u8`)
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [subOff 3 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[(4, .word 256 false)], [3, 11], {}, [], 0, []⟩
    (storeRootPath 0 #[.field 0, .field 1] 4) [addOff 3 1 9, sloadInst (.var 9) 11] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    (loadRootPath 3 0 #[.field 0, .field 1]) [addOff 3 1 9, sstoreInst (.var 9) (.var 10)] = none := by decide +kernel
example : slotOk stoProg3 stoBody3 stoRec3 ⟨[], [3, 4], {}, [], 0, []⟩
    ⟨2, .define 2 (.load ⟨.root 0, #[.field 0, .field 1], 1⟩ .copy)⟩ [addOff 3 1 9, sloadInst (.var 9) 10] = none := by
  decide +kernel

/-! ### End-to-end `checkFns` + `checkFn_sound` for 2-instruction state loads and stores -/

private def slot2RootBody : Body :=
  let bd0 : ProviderBinding := ⟨0, 9, true, .contractField 0, .place, .storage, some 9⟩
  let bd1 : ProviderBinding := ⟨1, 2, true, .contractField 1, .place, .transient, some 2⟩
  { (default : Body) with
    paramCount := 0,
    roots := #[⟨.provider bd0, 9, .storage, true⟩, ⟨.provider bd1, 2, .transient, true⟩],
    values := #[⟨0, false, .statement 0 0, none⟩],
    blocks := #[⟨#[], #[
      ⟨0, .define 0 (.load ⟨.root 0, #[.field 1, .field 1], 0⟩ .copy)⟩,
      ⟨1, .store ⟨.root 1, #[.field 1], 0⟩ ⟨0, .copy⟩⟩
    ], .«return» (some ⟨0, .copy⟩)⟩] }

private def slot2CapBody : Body :=
  { (default : Body) with
    paramCount := 2,
    inputs := #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩],
    values := #[
      ⟨6, false, .entryParam 0, none⟩,  -- v0 : mut Pair
      ⟨0, false, .entryParam 1, none⟩,  -- v1 : u256
      ⟨0, false, .statement 0 0, none⟩  -- v2 : u256
    ],
    blocks := #[⟨#[], #[
      ⟨0, .define 2 (.load ⟨.capabilityTarget 0, #[.field 1], 0⟩ .copy)⟩,
      ⟨1, .store ⟨.capabilityTarget 0, #[.field 1], 0⟩ ⟨1, .copy⟩⟩
    ], .«return» (some ⟨2, .copy⟩)⟩] }

private def slot2E2EProg : Program :=
  { stoProg3 with
    funcs := #[
      { name := "slot2_root", mayReturn := true, kind := .body .func false false 0 slot2RootBody },
      { name := "slot2_cap", mayReturn := true, kind := .body .func false false 2 slot2CapBody }
    ] }

private def slot2RootFunc : HFunc :=
  { name := "slot2_root", params := [(0, .int 256), (1, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [
        addOff 0 3 10,
        sloadInst (.var 10) 11,
        addOffRev 1 1 12,
        tstoreInst (.var 12) (.var 11)
      ], .base (.ret [.var 11])⟩
    ] }

private def slot2CapFunc : HFunc :=
  { name := "slot2_cap", params := [(0, .int 256), (1, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [
        addOffRev 0 1 10,
        sloadInst (.var 10) 11,
        addOff 0 1 12,
        sstoreInst (.var 12) (.var 1)
      ], .base (.ret [.var 11])⟩
    ] }

private def slot2RootRec : FnRec :=
  { symbol := "slot2_root", origin := .body 0 [] false,
    params := [⟨.effect 0, .stateRef .storage⟩, ⟨.effect 1, .stateRef .transient⟩],
    ret := .word 256 false, prologue := [], blocks := [(0, [1])], helpers := [],
    values := [(0, .value 11)], roots := [(0, .param 0), (1, .param 1)],
    stmts := [(0, [⟨1, 0, 2⟩]), (1, [⟨1, 2, 4⟩])], phis := [], paramStores := [], edges := [], sides := [], terms := [] }

private def slot2CapRec : FnRec :=
  { symbol := "slot2_cap", origin := .body 1 [.stateRef .storage, .word 256 false] false,
    params := [⟨.param 0, .stateRef .storage⟩, ⟨.param 1, .word 256 false⟩],
    ret := .word 256 false, prologue := [], blocks := [(0, [1])], helpers := [],
    values := [(0, .value 0), (1, .value 1), (2, .value 11)], roots := [],
    stmts := [(0, [⟨1, 0, 2⟩]), (1, [⟨1, 2, 4⟩])], phis := [], paramStores := [], edges := [], sides := [], terms := [] }

private def slot2E2EMod : HModule :=
  { (default : HModule) with funcs := [slot2RootFunc, slot2CapFunc] }

theorem accept_slot2_e2e : checkFns slot2E2EProg slot2E2EMod [slot2RootRec, slot2CapRec] = true := by
  decide +kernel

theorem slot2_root_sim : FuncSim slot2E2EProg slot2E2EMod slot2RootRec :=
  checkFn_sound accept_slot2_e2e List.mem_cons_self

theorem slot2_cap_sim : FuncSim slot2E2EProg slot2E2EMod slot2CapRec :=
  checkFn_sound accept_slot2_e2e (List.mem_cons_of_mem _ List.mem_cons_self)

/-! ### Dynamic and constant single-slot-stride array `.index` (`load`, `store`, `borrow`, + `checkIndex` E2E) -/

/-- Types extend `stoProg3` (`0..10`):
    11=`[u256; 3]` (stride 1), 12=`[Pair; 3]` (stride 2), 13=`mut [u256; 3]`,
    14=`ArrBox` (`{ arr : [u256; 3] }` at slot 0), 15=`mut ArrBox`. -/
def arrProg : Program :=
  let arrU256Ty : TypeInfo :=
    { name := "[u256; 3]", kind := .array 0 3, memory := none,
      storage := some ⟨3, none, none, #[false, false, false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let arrPairTy : TypeInfo :=
    { name := "[Pair; 3]", kind := .array 2 3, memory := none,
      storage := some ⟨6, none, none, #[false, false, false, false, false, false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let arrU256Ref : TypeInfo :=
    { name := "mut [u256; 3]", kind := .capability .mut 11, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let arrBoxTy : TypeInfo :=
    { name := "ArrBox", kind := .struct #[⟨some "arr", 11⟩], memory := none,
      storage := some ⟨3, some #[⟨0, none, false, false, false⟩], none, #[false, false, false]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  let arrBoxRef : TypeInfo :=
    { name := "mut ArrBox", kind := .capability .mut 14, memory := none, storage := none,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none }
  { stoProg3 with types := stoProg3.types ++ #[arrU256Ty, arrPairTy, arrU256Ref, arrBoxTy, arrBoxRef] }

def arrBody : Body :=
  let bd0 : ProviderBinding := ⟨0, 11, true, .contractField 0, .place, .storage, some 11⟩
  let bd1 : ProviderBinding := ⟨1, 11, true, .contractField 1, .place, .transient, some 11⟩
  let bd2 : ProviderBinding := ⟨2, 12, true, .contractField 2, .place, .storage, some 12⟩
  let bd3 : ProviderBinding := ⟨3, 14, true, .contractField 3, .place, .storage, some 14⟩
  { (default : Body) with
    roots := #[⟨.provider bd0, 11, .storage, true⟩, ⟨.provider bd1, 11, .transient, true⟩,
      ⟨.provider bd2, 12, .storage, true⟩, ⟨.provider bd3, 14, .storage, true⟩]
    values := #[
      ⟨0, false, .entryParam 0, none⟩,   -- v0 : u256 index
      ⟨1, false, .entryParam 1, none⟩,   -- v1 : u8 index
      ⟨13, false, .statement 0 0, none⟩, -- v2 : mut [u256; 3]
      ⟨15, false, .statement 0 1, none⟩, -- v3 : mut ArrBox
      ⟨0, false, .statement 0 2, none⟩    -- v4 : u256
    ] }

def arrRec : FnRec :=
  { draRec with
    roots := [(0, .param 3), (1, .param 4), (2, .param 5), (3, .param 6)],
    values := [(0, .value 1), (1, .value 2), (2, .value 7), (3, .value 8), (4, .value 10)] }

def addVars (u1 u2 dst : Nat) : HStmt :=
  ⟨[(dst, .int 256)], .base (.bin .add (.var u1) (.var u2))⟩

-- accepted (`stateLoad2Ok`, `stateStore2Ok`, `provBorrowOk`): dynamic `.index (.value 0)` & constant `.index (.const 2)`
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 0)]) [addVars 3 1 9, sloadInst (.var 9) 10] =
    some ⟨[(4, .word 256 false), (0, .word 256 false)], [10, 9, 1, 3], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 0)]) [addVars 1 3 9, sloadInst (.var 9) 10] =
    some ⟨[(4, .word 256 false), (0, .word 256 false)], [10, 9, 1, 3], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 4], {}, [], 0, []⟩
    (loadRootPath 4 1 #[.index (.value 0)]) [addVars 4 1 9, tloadInst (.var 9) 10] =
    some ⟨[(4, .word 256 false), (0, .word 256 false)], [10, 9, 1, 4], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false), (4, .word 256 false)], [1, 3, 10], {}, [], 0, []⟩
    (storeRootPath 0 #[.index (.value 0)] 4) [addVars 1 3 9, sstoreInst (.var 9) (.var 10)] =
    some ⟨[(0, .word 256 false), (4, .word 256 false)], [9, 1, 3, 10], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false), (4, .word 256 false)], [1, 4, 10], {}, [], 0, []⟩
    (storeRootPath 1 #[.index (.value 0)] 4) [addVars 4 1 9, tstoreInst (.var 9) (.var 10)] =
    some ⟨[(0, .word 256 false), (4, .word 256 false)], [9, 1, 4, 10], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false), (2, .stateRef .storage)], [1, 7], {}, [], 0, []⟩
    (loadCapPath 4 2 #[.index (.value 0)]) [addVars 7 1 9, sloadInst (.var 9) 10] =
    some ⟨[(4, .word 256 false), (0, .word 256 false), (2, .stateRef .storage)], [10, 9, 1, 7], {}, [], 0, []⟩ := by
  decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[], [3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.const 2)]) [addOff 3 2 9, sloadInst (.var 9) 10] =
    some ⟨[(4, .word 256 false)], [10, 9, 3], {}, [], 0, []⟩ := by decide +kernel
example : slotOk arrProg arrBody { arrRec with values := (2, .value 9) :: arrRec.values }
    ⟨[(0, .word 256 false), (3, .stateRef .storage)], [1, 8], {}, [], 0, []⟩
    (capBorrowStmt 2 3 #[.field 0, .index (.value 0)] .mut) [addVars 8 1 9] =
    some ⟨[(2, .stateRef .storage), (0, .word 256 false), (3, .stateRef .storage)], [9, 1, 8], {}, [], 0, []⟩ := by
  decide +kernel
example : slotOk arrProg arrBody { arrRec with values := (2, .value 9) :: arrRec.values }
    ⟨[(0, .word 256 false)], [1, 4], {}, [], 0, []⟩
    (borrowStmt 2 1 #[.index (.value 0)] .ref) [addVars 1 4 9] =
    some ⟨[(2, .stateRef .transient), (0, .word 256 false)], [9, 1, 4], {}, [], 0, []⟩ := by decide +kernel

-- refused: multi-slot stride (`arrPairTy`), signed/narrow index, clobbered `u1`, wrong instruction/space
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 5], {}, [], 0, []⟩
    (loadRootPath 4 2 #[.index (.value 0)]) [addVars 5 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 true)], [1, 3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 0)]) [addVars 3 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(1, .word 8 false)], [2, 3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 1)]) [addVars 3 2 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 3, 9], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 0)]) [addVars 3 1 9, sloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false)], [1, 3], {}, [], 0, []⟩
    (loadRootPath 4 0 #[.index (.value 0)]) [addVars 3 1 9, tloadInst (.var 9) 10] = none := by decide +kernel
example : slotOk arrProg arrBody arrRec ⟨[(0, .word 256 false), (3, .stateRef .storage)], [1, 8], {}, [], 0, []⟩
    (capBorrowStmt 2 3 #[.field 0, .index (.value 0)] .mut) [subOff 8 1 9] = none := by decide +kernel

-- End-to-end `checkFns` + `checkFn_sound`: `checkIndex` split stage followed by dynamic storage load + transient store
private def arrE2EBody : Body :=
  let bd0 : ProviderBinding := ⟨0, 11, true, .contractField 0, .place, .storage, some 11⟩
  let bd1 : ProviderBinding := ⟨1, 11, true, .contractField 1, .place, .transient, some 11⟩
  { (default : Body) with
    paramCount := 1,
    inputs := #[⟨.param 0 .memory false, .value 0⟩],
    roots := #[⟨.provider bd0, 11, .storage, true⟩, ⟨.provider bd1, 11, .transient, true⟩],
    values := #[
      ⟨0, false, .entryParam 0, none⟩,   -- v0 : u256 index
      ⟨0, false, .statement 0 1, none⟩    -- v1 : u256 loaded elem
    ],
    blocks := #[⟨#[], #[
      ⟨0, .checkIndex (.value 0) 11⟩,
      ⟨1, .define 1 (.load ⟨.root 0, #[.index (.value 0)], 0⟩ .copy)⟩,
      ⟨2, .store ⟨.root 1, #[.index (.value 0)], 0⟩ ⟨1, .copy⟩⟩
    ], .«return» (some ⟨1, .copy⟩)⟩] }

private def arrE2EProg : Program :=
  { arrProg with
    funcs := #[{ name := "arr_e2e", mayReturn := true, kind := .body .func false false 1 arrE2EBody }] }

private def arrE2EFunc : HFunc :=
  { name := "arr_e2e", params := [(0, .int 256), (1, .int 256), (2, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [
        ⟨[(10, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 3))⟩,
        ⟨[(11, .int 1)], .base (.isZero (.var 10))⟩
      ], .base (.br (.var 11) 9 2)⟩,
      ⟨2, [], [
        addVars 1 0 12,
        sloadInst (.var 12) 13,
        addVars 0 2 14,
        tstoreInst (.var 14) (.var 13)
      ], .base (.ret [.var 13])⟩,
      ⟨9, [], [], .revertWord (.imm 32 1313373041) (.imm 256 50)⟩
    ] }

private def arrE2ERec : FnRec :=
  { symbol := "arr_e2e", origin := .body 0 [.word 256 false] false,
    params := [⟨.param 0, .word 256 false⟩, ⟨.effect 0, .stateRef .storage⟩, ⟨.effect 1, .stateRef .transient⟩],
    ret := .word 256 false, prologue := [], blocks := [(0, [1, 2])], helpers := [(9, .panic 50)],
    values := [(0, .value 0), (1, .value 13)], roots := [(0, .param 1), (1, .param 2)],
    stmts := [(0, [⟨1, 0, 2⟩]), (1, [⟨2, 0, 2⟩]), (2, [⟨2, 2, 4⟩])],
    phis := [], paramStores := [], edges := [], sides := [], terms := [] }

theorem accept_arr_e2e : checkFns arrE2EProg { (default : HModule) with funcs := [arrE2EFunc] } [arrE2ERec] = true := by
  decide +kernel

theorem arr_e2e_sim : FuncSim arrE2EProg { (default : HModule) with funcs := [arrE2EFunc] } arrE2ERec :=
  checkFn_sound accept_arr_e2e List.mem_cons_self

end Fe.Link2.Reader

