import Fe.IR.Program
import Fe.Sonatina.Syntax

/-!
# Link 2's per-function plan (`s4/link2/POC-PLAN.md` §2.2)

The record the compiler writes (C2, `<Contract>.link2.json`, `fe build --emit link2`) for each function of the handover
module U: where each value and root of the normalized body it lowers lives in U, which U instructions carry each
statement, and how its parameters carry the body's inputs.  `Link2/Read.lean` reads it.  Everything here is a hint:
the checker (`Link2/FuncCheck.lean`) verifies every field it uses, and no soundness proof depends on a field being right.

The fields are §2.2's, with the four the record adds (`paramStores`, `edges`, `sides`, `terms`) and the phis a
statement's own code builds (`PhiSrc.built`).  One representation choice: `Origin.body` names the body by its `FuncId`
in the program, the index `fe_program` gives the spec-ir key, because the loaded `Program` keeps no key table; the
reader resolves the key.
-/

namespace Fe.Link2

open Fe.IR

mutual

/-- How a value of the specification is carried in U (`POC-PLAN` §3.1): given by the plan, checked against the value's
    N type.  The classes that need memory (`POC-PLAN`'s `obj` and `memWord`: an object reference, a memory address, a
    provider in memory) are T5's. -/
inductive Class where
  /-- An integer, or a `bool` at width 1: its bit pattern, as an `i{bits}`. -/
  | word (bits : Nat) (signed : Bool)
  /-- Nothing: unit, a zero-sized type. -/
  | erased
  /-- M4: an erased capability reference (`plainRef`: no entry lane and no partial lane), carried nowhere in U. -/
  | erasedCap
  /-- A whole-slot place in contract state space `space`, carried as its slot word (an `i256`). -/
  | stateRef (space : AddressSpace)
  /-- A struct or tuple by value, carried as an aggregate (`@layout_k`): per field of the N type, in order, how the
      field is carried (a zero-sized field as an empty aggregate). -/
  | agg (fields : Fields)
  /-- A `view` of a cell, passed by value: the value it reaches, carried in the class `target`. -/
  | snap (target : Class)
  /-- A fixed string `String<N>`: its word, as an `i256`. -/
  | str
  /-- A reference to a place of a zero-sized type (the `Evm` root object), carried as an object reference U does not
      read through. -/
  | zeroRef
  /-- T5b: a packed lane of a state word, carried as the slot word (`RefView::Lane`). -/
  | laneRef (space : AddressSpace) (offset width : Nat) (shared part : Bool)
  /-- T5b: a raw pointer into contract state or code (`*T` in storage, transient or code), carried as its word. -/
  | statePtr (space : AddressSpace)
  /-- T5c: a reference to a frame cell, or a part of one, held in an H object; `target` the class of what it reaches. -/
  | obj (target : Class)
  /-- T5d: a byte address in a heap allocation, carried as an H pointer into the block that holds it. -/
  | memWord
  /-- M5b: `core::abi::DynString` (`{ptr, len, encoded_size}`), carried as an aggregate with tracked written heap tail. -/
  | dynString
  /-- An enum by value, carried as a Sonatina enum value (`agg [tag, agg payload]`): per variant in order, the classes
      of its fields. -/
  | enum (variants : Variants)
  deriving Repr, DecidableEq, Inhabited

/-- The classes of an aggregate's fields, in order. -/
inductive Fields where
  | nil
  | cons (c : Class) (cs : Fields)
  deriving Repr, DecidableEq, Inhabited

/-- The field lists of an enum's variants, in order. -/
inductive Variants where
  | vnil
  | vcons (fs : Fields) (vs : Variants)
  deriving Repr, DecidableEq, Inhabited

end

/-- The fields of a list of classes. -/
def Fields.ofList : List Class → Fields
  | [] => .nil
  | c :: cs => .cons c (ofList cs)

/-- The variants of a list of field lists. -/
def Variants.ofList : List Fields → Variants
  | [] => .vnil
  | fs :: vs => .vcons fs (ofList vs)

/-- The field classes of variant `k` of an enum. -/
def Variants.get? : Variants → Nat → Option Fields
  | .vnil, _ => none
  | .vcons fs _, 0 => some fs
  | .vcons _ vs, k + 1 => vs.get? k

/-- The number of variants of an enum. -/
def Variants.length : Variants → Nat
  | .vnil => 0
  | .vcons _ vs => vs.length + 1

/-- What a U parameter carries (§2.2 `params[].input`): the body's argument `index`, or the caller's effect argument of
    provider `provider`. -/
inductive InputSrc where
  | param (index : Nat)
  | effect (provider : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A U parameter: what it carries, and how. -/
structure ParamRec where
  input : InputSrc
  cls : Class
  deriving Repr, DecidableEq, Inhabited

/-- The entry functions the compiler synthesizes (§2.2 `origin.synthetic`, templates B1–B5, tip T3). -/
inductive Synthetic where
  | initRoot
  | initAbi (userInit : Bool)
  | runtimeRoot
  | recvAbi (arm : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a U function lowers (§2.2 `origin`): a normalized body, with the class of each of its arguments and whether it
    unwinds, or an entry function.  `heap` is a body that takes or returns memory addresses: no statement about it holds
    by itself (`FnRec.func?` is none), a caller the heap tier checks reads its plan for the values it passes. -/
inductive Origin where
  | body (func : FuncId) (params : List Class) (unwinds : Bool)
  | synthetic (kind : Synthetic)
  | heap (func : FuncId) (params : List Class) (unwinds : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- What a U helper block is (§2.2 `helpers`): a panic with its code, or a revert with no data. -/
inductive Helper where
  | panic (code : Nat)
  | emptyRevert
  deriving Repr, DecidableEq, Inhabited

/-- Where U holds an N value (§2.2 `values[].u`): the U value `vk`, an immediate, or nothing. -/
inductive ValSrc where
  | value (k : Nat)
  | imm (bits word : Nat)
  | erased
  deriving Repr, DecidableEq, Inhabited

/-- Where U holds an N root (§2.2 `roots[].u`): the U parameter value `vk` (a whole-slot place in state space, as its
    slot word), a local slot promoted to SSA, the object the prologue allocates as U value `vk`, or nothing. -/
inductive RootSrc where
  | param (k : Nat)
  | ssa
  | obj (k : Nat)
  | erased
  deriving Repr, DecidableEq, Inhabited

/-- What a U block beside a chain, or a phi built inside one piece of code, belongs to: an N statement, or the
    terminator of an N block. -/
inductive SiteSrc where
  | stmt (id : Nat)
  | term (block : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a U phi carries (§2.2 `phis[].n`): an N block's parameter, a promoted slot's value, or a join the code of
    one statement or terminator builds itself (a `ReadPaddedWord`, a codec). -/
inductive PhiSrc where
  | blockParam (block param : Nat)
  | slot (root : Nat)
  | built (site : SiteSrc)
  deriving Repr, DecidableEq, Inhabited

/-- U instructions `start ≤ i < stop` of U block `block`. -/
structure URange where
  block : Nat
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The plan of one U function (§2.2). -/
structure FnRec where
  /-- The U function. -/
  symbol : String
  origin : Origin
  /-- Per U parameter, in order. -/
  params : List ParamRec
  /-- The class of the returned value. -/
  ret : Class
  /-- U block 0: the objects allocated for slot roots, as (root, U value). -/
  prologue : List (Nat × Nat)
  /-- Per N block, the chain of U blocks that carries it. -/
  blocks : List (Nat × List Nat)
  helpers : List (Nat × Helper)
  values : List (Nat × ValSrc)
  roots : List (Nat × RootSrc)
  /-- Per N statement (by its id), the U instructions that carry it. -/
  stmts : List (Nat × List URange)
  /-- Per U phi (U block, index), what it carries. -/
  phis : List ((Nat × Nat) × PhiSrc)
  /-- Per parameter of the body (its index), the prologue's instructions for it: its store into its slot root, its
      load from an argument pack. -/
  paramStores : List (Nat × List URange)
  /-- Per (N block, successor index) whose arguments a U block passes, that block's chain. -/
  edges : List ((Nat × Nat) × List Nat)
  /-- The U blocks one statement or terminator made beside its chain. -/
  sides : List (Nat × SiteSrc)
  /-- Per N block, the instructions its terminator emits before the U terminator. -/
  terms : List (Nat × List URange)
  deriving Repr, DecidableEq, Inhabited

namespace FnRec

/-- Where U holds the N value `v`: an operand, or nothing (erased, or not recorded). -/
def val (r : FnRec) (v : ValueId) : Option Fe.Sonatina.Operand :=
  match r.values.lookup v with
  | some (.value k) => some (.var k)
  | some (.imm bits word) => some (.imm bits word)
  | _ => none

/-- Where U holds the N root `k`. -/
def root (r : FnRec) (k : RootId) : Option RootSrc := r.roots.lookup k

/-- The body the function lowers, if it lowers one. -/
def func? (r : FnRec) : Option FuncId :=
  match r.origin with
  | .body f _ _ => some f
  | .synthetic _ | .heap .. => none

/-- Whether the record is read only for the heap tier (`Origin.heap`). -/
def isHeap (r : FnRec) : Bool :=
  match r.origin with
  | .heap .. => true
  | _ => false

/-- The number of the body's arguments (an erased one included). -/
def arity (r : FnRec) : Nat :=
  match r.origin with
  | .body _ ps _ | .heap _ ps _ => ps.length
  | .synthetic _ => 0

/-- The record of an entry function (`origin.synthetic`): what it is.  Its template reads the rest from the program's
    contract plan. -/
def ofEntry (symbol : String) (kind : Synthetic) : FnRec :=
  { symbol, origin := .synthetic kind, params := [], ret := .erased, prologue := [], blocks := [], helpers := [],
    values := [], roots := [], stmts := [], phis := [], paramStores := [], edges := [], sides := [], terms := [] }

end FnRec

/-- The plan of one compile (§2.2): a record per U function, and the arms of the program's runtime plan, by their index
    there, that the runtime claim leaves out (§2.2 `uncovered`, decision D-B). -/
structure Plan where
  fns : List FnRec
  uncovered : List Nat
  deriving Repr, DecidableEq, Inhabited

end Fe.Link2
