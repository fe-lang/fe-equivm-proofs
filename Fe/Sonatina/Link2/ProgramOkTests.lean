import Fe.Sonatina.Link2.ProgramOk
import Fe.Sonatina.Link2.O1v.FeConstant.ProgramOk

/-!
# The program check against hazards

`good` is FeConstant's program with state of every kind the layout check reads: a struct of two packed lanes and a
word, an array, an enum with a payload, a mapping, two contract fields packed in one slot, and two immutable fields.
It is accepted.  Each other program changes one thing and is refused:

- layout of the contract's fields: two fields in one slot, two lanes over the same bytes, a lane outside its slot, a lane
  narrower than its type, a lane that is not marked as shared beside another, a field that claims fewer slots than its
  type, a mapping at a plain field's slot, two immutable fields over the same words, one past the contract's words;
- layout of a type: two fields of a struct over the same bytes, in one slot, a lane outside its slot, a field past the
  struct's slots, an array whose slots are fewer than its elements', an enum whose payload does not fit, lanes of one
  slot that are not written together, a struct with no places, a field whose type is an access;
- memory: two fields of a struct at one offset;
- entry plan: two arms with one selector, no selector, a selector of more than four bytes, a fallback with one, two
  fallbacks, no `returnValue`, a result type that is not the body's, `init`'s body, no decoder, an argument the body does
  not take, a contract field out of range;
- a selector that is not its signature's hash (`selectorsOk`).
-/

namespace Fe.Link2.ProgramOk.Tests

open Fe.IR Fe.Link2.O1v.FeConstant

def plain : TypeInfo where
  name := ""
  kind := .tuple #[]
  memory := none
  storage := none
  pinned := none
  dynString := false
  dropGlue := false
  needsDrop := false
  dropImpl := none

/-- The first type of the test: FeConstant's types come before. -/
def n : Nat := P.types.size

def lane (slot offset width : Nat) (shared : Bool := true) : Placement :=
  ⟨slot, some ⟨offset, width⟩, shared, false, true⟩

def word (slot : Nat) : Placement := ⟨slot, none, false, false, false⟩

def u8 : TypeInfo := { plain with name := "u8", kind := .int 8 false, storage := some ⟨1, none, none, #[]⟩ }
def u256 : TypeInfo := { plain with name := "u256", kind := .int 256 false, storage := some ⟨1, none, none, #[]⟩ }
/-- A newtype of `u256` that takes 20 bytes, as `Address` is. -/
def address : TypeInfo :=
  { plain with
    name := "Address", kind := .struct #[⟨none, n + 1⟩], storage := some ⟨1, some #[lane 0 0 20], some 20, #[true]⟩ }
def structOf (slots : Nat) (places : Array Placement) : TypeInfo :=
  { plain with
    name := "S", kind := .struct #[⟨"a", n⟩, ⟨"b", n + 2⟩, ⟨"c", n + 1⟩]
    storage := some ⟨slots, some places, none, #[true, true, false]⟩ }
def arrayOf (slots : Nat) : TypeInfo :=
  { plain with name := "[u256; 3]", kind := .array (n + 1) 3, storage := some ⟨slots, none, none, #[]⟩ }
def enumOf (slots : Nat) : TypeInfo :=
  { plain with
    name := "E", kind := .enum #[⟨"A", #[n + 1, n]⟩, ⟨"B", #[]⟩], storage := some ⟨slots, none, none, #[]⟩ }
def mapping : TypeInfo :=
  { plain with name := "Map", kind := .struct #[], storage := some ⟨1, some #[], none, #[]⟩, pinned := some .storage }
/-- A pair of words in memory, its fields at `a` and `b`. -/
def pairAt (a b : Nat) : TypeInfo :=
  { plain with
    name := "Pair", kind := .tuple #[n + 8, n + 8], memory := some ⟨64, some (.product (some #[a, b]))⟩ }
def memWord : TypeInfo := { plain with name := "word", kind := .int 256 false, memory := some ⟨32, none⟩ }

def field (name : String) (ty slot count : Nat) (lane : Option FieldLane := none) (space := AddressSpace.storage) :
    ContractField := ⟨name, ty, space, true, ⟨slot⟩, count, lane⟩

def types (s : TypeInfo := structOf 2 #[lane 0 0 1, lane 0 1 20, word 1]) (a : TypeInfo := arrayOf 3)
    (e : TypeInfo := enumOf 3) (pair : TypeInfo := pairAt 0 32) : Array TypeInfo :=
  P.types ++ #[u8, u256, address, s, a, e, mapping, pair, memWord]

def fields (s : ContractField := field "s" (n + 3) 0 2) (map : ContractField := field "map" (n + 6) 8 1)
    (who : ContractField := field "who" (n + 2) 9 1 (some ⟨1, 20, true, true⟩))
    (imm : ContractField := field "imm" (n + 8) 1 1 none .code) : Array ContractField :=
  #[s, field "array" (n + 4) 2 3, field "e" (n + 5) 5 3, map, field "flag" n 9 1 (some ⟨0, 1, true, true⟩), who,
    field "first" (n + 8) 0 1 none .code, imm,
    -- Transient storage has slots of its own.
    field "guard" n 0 1 none .transient]

def withLayout (types : Array TypeInfo) (fields : Array ContractField) : Program :=
  { P with types, contract := { P.contract with fields, codeSlotCount := 2 } }

def good : Program := withLayout types fields

example : programOk good = true := by decide +kernel

/-! ## Contract fields -/

example : programOk (withLayout types (fields (s := field "s" (n + 3) 1 2))) = false := by decide +kernel
example : programOk (withLayout types (fields (who := field "who" (n + 2) 9 1 (some ⟨0, 20, true, true⟩)))) = false := by
  decide +kernel
example : programOk (withLayout types (fields (who := field "who" (n + 2) 9 1 (some ⟨13, 20, true, true⟩)))) = false := by
  decide +kernel
example : programOk (withLayout types (fields (who := field "who" (n + 2) 9 1 (some ⟨1, 19, true, true⟩)))) = false := by
  decide +kernel
example : programOk (withLayout types (fields (who := field "who" (n + 2) 9 1 (some ⟨1, 20, false, true⟩)))) = false := by
  decide +kernel
example : programOk (withLayout types (fields (s := field "s" (n + 3) 0 1))) = false := by decide +kernel
example : programOk (withLayout types (fields (map := field "map" (n + 6) 9 1))) = false := by decide +kernel
example : programOk (withLayout types (fields (imm := field "imm" (n + 8) 0 1 none .code))) = false := by decide +kernel
example : programOk (withLayout types (fields (imm := field "imm" (n + 8) 2 1 none .code))) = false := by decide +kernel

/-! ## Types -/

def withStruct (slots : Nat) (places : Array Placement) : Program :=
  withLayout (types (s := structOf slots places)) fields

example : programOk (withStruct 2 #[lane 0 0 1, lane 0 0 20, word 1]) = false := by decide +kernel
example : programOk (withStruct 2 #[lane 0 0 1, lane 0 1 20, word 0]) = false := by decide +kernel
example : programOk (withStruct 2 #[lane 0 0 1, lane 0 13 20, word 1]) = false := by decide +kernel
example : programOk (withStruct 2 #[lane 0 0 1, lane 0 1 20, word 2]) = false := by decide +kernel
example : programOk (withLayout (types (a := arrayOf 2)) fields) = false := by decide +kernel
example : programOk (withLayout (types (e := enumOf 2)) fields) = false := by decide +kernel

/-- `{a: u8, c: u256, b: Address}` with `a` and `b` in slot 0 and `c` between them in slot 1: the bytes are disjoint,
    but a store of the whole struct writes slot 0 twice, the second time without `a`. -/
def split : TypeInfo :=
  { structOf 2 #[lane 0 0 1, word 1, lane 0 1 20] with kind := .struct #[⟨"a", n⟩, ⟨"c", n + 1⟩, ⟨"b", n + 2⟩] }

example : programOk (withLayout (types (s := split)) fields) = false := by decide +kernel

/-- A field whose type is an access: contract state holds no such value. -/
example : programOk (withLayout (types (s := { structOf 2 #[lane 0 0 1, lane 0 1 20, word 1] with
    kind := .capability .ref (n + 1) })) fields) = false := by decide +kernel
/-- A struct whose layout records no place for its fields. -/
example : programOk (withLayout (types (s := { structOf 2 #[] with storage := some ⟨2, none, none, #[]⟩ })) fields) =
    false := by decide +kernel

/-! ## Memory -/

example : programOk (withLayout (types (pair := pairAt 0 0)) fields) = false := by decide +kernel

/-! ## Entry plan -/

def arm : ArmPlan := P.contract.runtime.arms[0]!

def withArms (arms : Array ArmPlan) : Program :=
  { P with contract := { P.contract with runtime := { P.contract.runtime with arms } } }

/-- A second arm, with its own selector. -/
def other : ArmPlan := { arm with name := "other", selector := some 7, signature := none }

example : programOk (withArms #[arm, other]) = true := by decide +kernel
example : programOk (withArms #[arm, { other with selector := arm.selector }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with selector := none }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with selector := some (2 ^ 32) }]) = false := by decide +kernel

/-- A fallback, as the compiler plans one: no selector, no decoder. -/
def fallback : ArmPlan := { other with fallback := true, selector := none, decode := none }

example : programOk (withArms #[arm, fallback]) = true := by decide +kernel
example : programOk (withArms #[arm, { fallback with selector := some 7 }]) = false := by decide +kernel
example : programOk (withArms #[arm, fallback, fallback]) = false := by decide +kernel
example : programOk (withArms #[{ arm with returnValue := none }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with returnValue := none, retTy := none }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with decode := none }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with argFields := #[0] }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with effects := #[⟨0, 0, .contractField 0⟩] }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with retTy := some 0 }]) = false := by decide +kernel
example : programOk (withArms #[{ arm with func := P.contract.init.func }]) = false := by decide +kernel

/-! ## Selectors -/

example : selectorsOk (withArms #[{ arm with selector := some 7 }]) = false := by decide +kernel

end Fe.Link2.ProgramOk.Tests
