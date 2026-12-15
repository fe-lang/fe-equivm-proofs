import Fe.Sem.Theory.MemAggregate
import Fe.Host.Keccak

/-!
# A check of the layout and the entry plan a program records

The end-to-end theorems take the compiler's normalized program as the meaning of the contract, so
a wrong layout or a malformed entry plan in it would be proved correct.  `programOk` decides that
neither is there.  It is evaluated by the kernel for an instance; what it guarantees is stated in
terms of fe-spec's own functions in `Fe/Sonatina/Link2/ProgramOk.lean`, so that this file need not
be read to know it.

* `layoutOk`: the layout of contract state, of memory, and of the contract's fields;
* `planOk`: the entry plan of `init` and of the recv arms;
* `selectorsOk`: each selector that has a signature is the first four bytes of its Keccak-256.
-/

namespace Fe.Link2.ProgramOk

open Fe.IR Fe.Sem

/-! ## Layout of contract state -/

/-- The slots the type table says a value of `ty` spans. -/
def slotsOf (prog : Program) (ty : TypeId) : Nat :=
  (((prog.types[ty]?).bind (·.storage)).map (·.slots)).getD 0

def hasStorage (prog : Program) (ty : TypeId) : Bool :=
  ((prog.types[ty]?).bind (·.storage)).isSome

/-- Whether a value of `ty` in `space` takes slots of `sp`: its own space, or one that a part of it
    is pinned to.  A type with no parts of its own (a mapping) takes the slot that its entries'
    addresses are derived from. -/
def claims (prog : Program) : Nat → AddressSpace → TypeId → AddressSpace → Bool
  | fuel, space, ty, sp =>
    match prog.types[ty]? with
    | none => false
    | some info =>
      match info.kind with
      | .int .. | .bool | .ptr .. | .string _ => sp == space
      | .array elem len =>
        match fuel with
        | 0 => true
        | fuel + 1 => decide (0 < len) && claims prog fuel (pinnedSpace prog elem space) elem sp
      | .enum variants =>
        match fuel with
        | 0 => true
        | fuel + 1 => sp == space || variants.toList.any fun variant =>
            variant.fields.toList.any fun part => claims prog fuel (pinnedSpace prog part space) part sp
      | .tuple _ | .closure _ | .struct _ =>
        match fuel with
        | 0 => true
        | fuel + 1 =>
          match newtype? info with
          | some (_, field) => claims prog fuel space field sp
          | none =>
            let parts := ((fieldTys info).map (·.toList)).getD []
            let places := ((info.storage.bind (·.fields)).map (·.toList)).getD []
            (sp == space && (parts.isEmpty || info.pinned.isSome || places.any (·.lane.isSome))) ||
              parts.any fun part => claims prog fuel (pinnedSpace prog part space) part sp
      | _ => false

/-- Where a value of type `ty` lies in contract state: from `slot` of `space`, in `lane` if it has
    one. -/
structure Placed where
  space : AddressSpace
  slot : Nat
  lane : Option Lane
  ty : TypeId

/-- Two lanes that share their slots and take different bytes of them. -/
def lanesApart : Option Lane → Option Lane → Bool
  | some a, some b => a.shared && b.shared &&
      (decide (a.offset + a.width ≤ b.offset) || decide (b.offset + b.width ≤ a.offset))
  | _, _ => false

/-- Two values take no common byte: their slots differ, or their bytes of a slot they share, or
    their state spaces. -/
def apart (prog : Program) (a b : Placed) : Bool :=
  decide (a.slot + slotsOf prog a.ty ≤ b.slot) || decide (b.slot + slotsOf prog b.ty ≤ a.slot) ||
    lanesApart a.lane b.lane ||
    [AddressSpace.storage, .transient].all fun sp =>
      !(claims prog (typeFuel prog) a.space a.ty sp && claims prog (typeFuel prog) b.space b.ty sp)

/-- `apart` for every two of a list. -/
def allApart (prog : Program) : List Placed → Bool
  | [] => true
  | a :: rest => rest.all (apart prog a) && allApart prog rest

/-- The bytes of a lane a value of `ty` needs: an integer's or a `bool`'s, or those a newtype over
    one says it takes (fewer than its field's, for a narrowed one); `none` for a type that lies in
    no lane. -/
def laneNeed (prog : Program) : Nat → TypeId → Option Nat
  | fuel, ty =>
    match prog.types[ty]? with
    | none => none
    | some info =>
      match info.kind with
      | .int bits _ => if bits % 8 == 0 && decide (0 < bits) then some (bits / 8) else none
      | .bool => some 1
      | _ =>
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match newtype? info with
          | some (width, field) =>
            match laneNeed prog fuel field with
            | some need => if decide (0 < width) && decide (width ≤ need) then some width else none
            | none => none
          | none => none

def isAccess (prog : Program) (ty : TypeId) : Bool := kind? prog ty matches some (.capability ..)

/-- A lane lies within its slot and is as wide as its type needs; one that shares its slot is
    accessed apart from the rest of it; one that is not lies at the low end, where a value
    with no lane does.  What lies in a lane is pinned to no other space.  (A tuple of accesses, as a
    body passes around, is recorded with its targets' lanes; an access has no form in contract
    state, where the codecs refuse it, so it needs no width.) -/
def laneOk (prog : Program) (ty : TypeId) (lane : Lane) : Bool :=
  decide (lane.offset + lane.width ≤ 32) &&
    (isAccess prog ty || (laneNeed prog (typeFuel prog) ty).any fun need => decide (need ≤ lane.width)) &&
    (!lane.shared || lane.partial) && (lane.partial || lane.offset == 0) &&
    ((prog.types[ty]?).bind (·.pinned)).isNone

/-- The parts of a product as it places them, from slot 0 of `space`. -/
def placedParts (prog : Program) (space : AddressSpace) (parts : List TypeId) (places : List Placement) :
    List Placed :=
  (parts.zip places).map fun (part, p) =>
    { space := pinnedSpace prog part space, slot := p.slot, lane := placementLane p, ty := part }

/-- The lanes of one slot stand next to each other among the fields (but for fields of no slots):
    a store of the whole product writes the lanes of a slot as one word, which replaces the slot. -/
def laneRuns (prog : Program) : List Nat → Option Nat → List (TypeId × Placement) → Bool
  | _, _, [] => true
  | closed, current, (ty, p) :: rest =>
    if p.lane.isSome then
      !closed.contains p.slot &&
        (if current == some p.slot then laneRuns prog closed current rest
        else laneRuns prog (current.toList ++ closed) (some p.slot) rest)
    else if slotsOf prog ty == 0 then laneRuns prog closed current rest
    else laneRuns prog (current.toList ++ closed) none rest

/-- The layout of contract state that the table records for one type: its parts lie within its slots,
    take no common byte, and their lanes are `laneOk`.  (A closure may
    lack placements: one in contract state is not read.) -/
def stateTypeOk (prog : Program) (ty : TypeId) (info : TypeInfo) (layout : StorageLayout) : Bool :=
  decide (layout.slots ≤ 2 ^ 256) &&
  match info.kind with
  | .int bits _ => decide (1 ≤ layout.slots) && decide (0 < bits) && decide (bits ≤ 256)
  | .bool | .ptr .. | .string _ => decide (1 ≤ layout.slots)
  | .array elem len => hasStorage prog elem && decide (len * slotsOf prog elem ≤ layout.slots)
  | .enum variants => decide (1 ≤ layout.slots) && decide (variants.size ≤ min (2 ^ 256) (2 ^ enumTagBits variants.size)) &&
      variants.toList.all fun variant => variant.fields.toList.all (hasStorage prog) &&
        decide (1 + (variant.fields.toList.map (slotsOf prog)).sum ≤ layout.slots)
  | .tuple _ | .closure _ | .struct _ =>
    match newtype? info with
    | some (width, field) => layout.slots == 1 && slotsOf prog field == 1 && hasStorage prog field &&
        decide (width ≤ 32) && laneNeed prog (typeFuel prog) ty == some width &&
        ((prog.types[field]?).bind (·.pinned)).isNone
    | none =>
      match fieldTys info, layout.fields with
      | some parts, some places =>
        parts.size == places.size &&
        ((parts.toList.zip places.toList).all fun (part, p) =>
          hasStorage prog part && decide (p.slot + slotsOf prog part ≤ layout.slots) &&
            (p.lane.isNone || decide (p.slot < layout.slots)) &&
            (placementLane p).all (laneOk prog part)) &&
        allApart prog (placedParts prog .storage parts.toList places.toList) &&
        allApart prog (placedParts prog .transient parts.toList places.toList) &&
        laneRuns prog [] none (parts.toList.zip places.toList)
      | _, _ => (info.kind matches .closure _)
  | _ => true

/-- The layout of contract state of every type that has one. -/
def stateTypesOk (prog : Program) : Bool :=
  (List.range prog.types.size).all fun ty =>
    match prog.types[ty]? with
    | some info => info.storage.all (stateTypeOk prog ty info)
    | none => true

/-! ## The contract's fields -/

/-- The lane of a contract field as fe-spec's `fieldRef` gives it: none unless it is partial. -/
def fieldLane (field : ContractField) : Option Lane :=
  field.lane.bind fun lane =>
    if lane.partial then some ⟨lane.offset, lane.width, lane.shared, true⟩ else none

/-- Where a contract field of storage or transient storage lies. -/
def placedField (prog : Program) (field : ContractField) : Placed where
  space := pinnedSpace prog field.ty field.space
  slot := field.slot.val.toNat
  lane := fieldLane field
  ty := field.ty

def isState (space : AddressSpace) : Bool := space == .storage || space == .transient

/-- A type whose values contract state can hold: it has no access or closure in it. -/
def storable (prog : Program) : Nat → TypeId → Bool
  | fuel, ty =>
    match kind? prog ty with
    | some (.int ..) | some .bool | some (.ptr ..) | some (.string _) | some .item => true
    | some (.array elem _) =>
      match fuel with
      | 0 => false
      | fuel + 1 => storable prog fuel elem
    | some (.tuple fields) =>
      match fuel with
      | 0 => false
      | fuel + 1 => fields.toList.all (storable prog fuel)
    | some (.struct fields) =>
      match fuel with
      | 0 => false
      | fuel + 1 => fields.toList.all fun field => storable prog fuel field.ty
    | some (.enum variants) =>
      match fuel with
      | 0 => false
      | fuel + 1 => variants.toList.all fun variant => variant.fields.toList.all (storable prog fuel)
    | _ => false

/-- A field of contract state: its type is `storable`, its slots are those its type spans and end below `2 ^ 256`, and its
    lane is `laneOk`. -/
def stateFieldOk (prog : Program) (field : ContractField) : Bool :=
  decide (0 ≤ field.slot.val) && hasStorage prog field.ty && storable prog (typeFuel prog) field.ty &&
    field.slotCount == slotsOf prog field.ty &&
    decide (field.slot.val.toNat + slotsOf prog field.ty < 2 ^ 256) &&
    field.lane.all fun l => laneOk prog field.ty ⟨l.offset, l.width, l.shared, l.partial⟩

/-- An immutable field: its value's bytes fit its words, which lie among the contract's code
    words, themselves within `2 ^ 256` bytes. -/
def codeFieldOk (prog : Program) (field : ContractField) : Bool :=
  decide (0 ≤ field.slot.val) && ((prog.types[field.ty]?).bind (·.memory)).isSome && field.lane.isNone &&
    decide (memSize prog field.ty ≤ 32 * field.slotCount) &&
    decide (field.slot.val.toNat + field.slotCount ≤ prog.contract.codeSlotCount) &&
    decide (prog.contract.codeSlotCount * 32 ≤ 2 ^ 256)

def fieldOk (prog : Program) (field : ContractField) : Bool :=
  if isState field.space then stateFieldOk prog field
  else field.space == .code && codeFieldOk prog field

def stateFields (prog : Program) : List ContractField :=
  prog.contract.fields.toList.filter (isState ·.space)

def codeFields (prog : Program) : List ContractField :=
  prog.contract.fields.toList.filter (!isState ·.space)

/-- The code words of every two immutable fields differ. -/
def codeApart : List ContractField → Bool
  | [] => true
  | a :: rest => (rest.all fun b =>
      decide (a.slot.val.toNat + a.slotCount ≤ b.slot.val.toNat) ||
        decide (b.slot.val.toNat + b.slotCount ≤ a.slot.val.toNat)) && codeApart rest

/-! ## Collections -/

/-- The collections whose entries a body of the program reaches, by type. -/
def collections (prog : Program) : List TypeId :=
  prog.funcs.toList.flatMap fun f =>
    match f.kind with
    | .body _ _ _ _ body => body.entries.toList.map (·.collection)
    | .intrinsic .. => []

/-- A type whose values lie in no lane: no integer, `bool`, access or newtype. -/
def laneless (prog : Program) (ty : TypeId) : Bool :=
  (prog.types[ty]?).any fun info => (newtype? info).isNone &&
    match info.kind with
    | .int .. | .bool | .capability .. => false
    | _ => true

/-- A collection takes a slot of the space it lies in, which its entries' addresses are derived
    from, and lies in no lane. -/
def collectionOk (prog : Program) (ty : TypeId) : Bool :=
  decide (1 ≤ slotsOf prog ty) && laneless prog ty &&
    [AddressSpace.storage, .transient].all fun sp =>
      claims prog (typeFuel prog) (pinnedSpace prog ty sp) ty (pinnedSpace prog ty sp)

/-- The layout of the program: of contract state and memory for every type, and of the contract's
    fields. -/
def layoutOk (prog : Program) : Bool :=
  stateTypesOk prog && memWF? prog && prog.contract.fields.toList.all (fieldOk prog) &&
    allApart prog ((stateFields prog).map (placedField prog)) && codeApart (codeFields prog) &&
    (collections prog).all (collectionOk prog)

/-! ## The entry plan -/

/-- The body of the plan's function `f`, of owner `owner`, with its result type. -/
def planBody? (prog : Program) (owner : Owner) (f : FuncId) : Option (TypeId × Body) :=
  match prog.funcs[f]? with
  | some { kind := .body o _ _ result body, .. } => if o == owner then some (result, body) else none
  | _ => none

/-- The type a function gives. -/
def resultTy? (prog : Program) (f : FuncId) : Option TypeId := prog.funcs[f]?.map BodyCtx.funcResult

/-- The type of argument `i` of function `f`. -/
def paramTy? (prog : Program) (f : FuncId) (i : Nat) : Option TypeId :=
  ((prog.funcs[f]?).bind fun func => (BodyCtx.paramTys func)[i]?).join

/-- The entry passes the body each effect it needs: for each provider that the body takes from its
    caller, the entry's effect of that provider has the source the body says, and for a contract
    field the body's place has the field's type.  Each contract field named is one of the
    contract's, of the type named. -/
def effectsOk (prog : Program) (body : Body) (effects : List EntryEffect) : Bool :=
  let given := fun provider => (effects.find? (·.provider == provider)).map (·.source)
  (effects.all fun e =>
    match e.source with
    | .contractField f => (prog.contract.fields[f]?).any (·.ty == e.ty)
    | .rootProvider => true
    | .usesParam _ => false) &&
  (body.roots.toList.all fun root =>
    match root.kind with
    | .provider binding =>
      match binding.source with
      | .contractField f => given binding.provider == some (.contractField f) &&
          (prog.contract.fields[f]?).any (·.ty == root.ty)
      | .usesParam _ => (given binding.provider).isSome
      | .rootProvider => true
    | _ => true) &&
  body.inputs.toList.all fun input =>
    match input.input with
    | .effect provider => (given provider).isSome
    | .param .. => true

/-- The type of the value a parameter of type `ty` is given: a `view` parameter may be given a
    plain value, of its target (fe-spec's `materialize`). -/
def givenTy (prog : Program) (ty : TypeId) : TypeId :=
  match kind? prog ty with
  | some (.capability .view target) => target
  | _ => ty

/-- The arguments the entry passes the body: as many as it takes, each a field of the decoded
    arguments, of the type the body gives its parameter (`givenTy`) where it names one. -/
def argsOk (prog : Program) (func : FuncId) (body : Body) (argsTy : TypeId) (argFields : List Nat) : Bool :=
  argFields.length == body.paramCount &&
    argFields.zipIdx.all fun (field, i) =>
      match (productFields prog argsTy).bind (·[field]?) with
      | some ty => (paramTy? prog func i).all (givenTy prog · == ty)
      | none => false

/-- A recv arm's plan. -/
def armOk (prog : Program) (arm : ArmPlan) : Bool :=
  (if arm.fallback then arm.selector.isNone && arm.argFields.isEmpty
    else arm.selector.any (decide <| · < 2 ^ 32) && arm.decode.isSome) &&
  match planBody? prog .recv arm.func with
  | none => false
  | some (result, body) =>
    argsOk prog arm.func body arm.argsTy arm.argFields.toList &&
    effectsOk prog body arm.effects.toList &&
    (arm.decode.all fun d => prog.arity d == some 1 && resultTy? prog d == some arm.argsTy) &&
    -- A result is returned through `returnValue` if there is one, and there is one unless it is `()`.
    (match arm.returnValue with
    | some f => arm.retTy == some result && !isUnit prog result && prog.arity f == some 2 &&
        paramTy? prog f 1 == some result
    | none => arm.retTy.isNone && isUnit prog result)

def initOk (prog : Program) (init : InitPlan) : Bool :=
  match planBody? prog .init init.func with
  | none => false
  | some (_, body) =>
    argsOk prog init.func body init.argsTy init.argFields.toList &&
    effectsOk prog body init.effects.toList &&
    (match init.decode with
    | some d => prog.arity d.decode == some 3 && resultTy? prog d.decode == some init.argsTy
    | none => init.argFields.isEmpty && isUnit prog init.argsTy)

/-- The selectors of the arms that are not fallbacks. -/
def selectors (arms : List ArmPlan) : List (Option Nat) := (arms.filter (!·.fallback)).map (·.selector)

def distinct : List (Option Nat) → Bool
  | [] => true
  | a :: rest => !rest.contains a && distinct rest

def planOk (prog : Program) : Bool :=
  let arms := prog.contract.runtime.arms.toList
  initOk prog prog.contract.init && arms.all (armOk prog) && distinct (selectors arms) &&
    decide ((arms.filter (·.fallback)).length ≤ 1) &&
    (arms.isEmpty || prog.contract.runtime.rootProvider.isSome)

/-! ## Selectors and signatures -/

/-- The first four bytes of the Keccak-256 of `signature`, as a number. -/
def selectorOf (signature : String) : Nat :=
  bytesNat ((Fe.Host.Keccak.keccak256 signature.toUTF8).extract 0 4)

/-- An arm's selector is the one of its signature, if it records one. -/
def selectorOk (arm : ArmPlan) : Bool :=
  arm.signature.all fun signature => arm.selector == some (selectorOf signature)

def selectorsOk (prog : Program) : Bool := prog.contract.runtime.arms.toList.all selectorOk

/-- The check of a program: its layout and its entry plan. -/
def programOk (prog : Program) : Bool := layoutOk prog && planOk prog

end Fe.Link2.ProgramOk
