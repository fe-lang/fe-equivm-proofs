import Fe.Sonatina.Global
import Fe.Sonatina.Plan
import Fe.Sonatina.Steps.Eq

/-!
# The syntax of the handover dialect (H, Slice 1)

The IR H runs (design `s3/design.md` §3, §10 Slice 1) is the section IR machine lowering reads,
the sidecar's `source_ir`: scalar `i1`/`i256`/pointer values, `alloca`, `evm_malloc`, `gep`,
typed `mload`/`mstore`, `memzero`, `evm_mload_bytes`, `evm_keccak256`, calls with pointer
arguments, the `evm_*` operations and the terminals.  It is the machine IR's syntax
(`Fe/Sonatina/Syntax.lean`) plus what that syntax lacks: `HInst.base` and `HTerm.base` hold an
instruction or terminator of the existing syntax, and the other constructors are the
instructions of this dialect it has no constructor for.

- `gep` carries the type its base operand is declared with (`*T`): the offsets of a `gep`
  depend on it, and the text names the base by its value only.  The reader fills it in from
  the function's declarations (`H/Parse.lean`).
- `evm_mload_bytes addr len` (R4 of Sonatina's `docs/memory.md`, U5a of the design).
- `trunc_nuw x T` (§3.6, U2c).
- `agg.make T a₀ …` and `extract_value v k` with a constant index `k` (`HInst.aggMake`,
  `HInst.extractConst`): the aggregate values of the IR before the memory legalization
  (`Val.agg`), scoped to the features that IR has (`s3/agg/BRIEF.md`).  The machine IR's
  `extract_value` (a value index) and `insert_value` stay as `HInst.base`, stuck.
- `evm_udivo`, `evm_sdivo` (`HInst.divOvf`) and `bswap` (`HInst.bswap`): the instructions EVM
  legalization (S7a) expands, which `wfH` rejects (the machine IR has none, so Slice 1 lowers none).
- `obj.alloc`, `obj.proj`, `obj.index`, `obj.load`, `obj.store` and `obj.materialize.stack`
  (`HInst.objAlloc` … `HInst.objMaterializeStack`): the objects of the IR before `ObjectLowerToMemory` (S4d).  An `objref<T>` is a
  `Val.ptr` into an object block, of the type `Ty.objRef T` (a word, as `*T` is: `Val.fits`, `Ty.hType`,
  `State.loadTy` treat the two alike); `obj.proj`, `obj.index`, `obj.load` and `obj.store` carry the pointee type of their
  object operand, which the reader fills in from the function's declarations first
  (`H/Parse.lean`).  `wfH` rejects the instructions.
- `const.ref`, `const.proj`, `const.index` and `const.load` (`HInst.constRef` … `HInst.constLoad`):
  the constant references of the IR before `const_data` (S3).  A `constref<T>` is a `Val.cref`: a
  global and a path into its initializer, with no address; `const.load` reads the initializer
  (`H/Inst.lean`: `evalConstPath`, `ginitToVal`), so no memory or code is read until `const_data`
  turns them into code reads.  `const.proj`, `const.index` and `const.load` carry the pointee type
  of their operand, which the reader fills in from the function's declarations first
  (`H/Parse.lean`).  `wfH` rejects the instructions.
- `evm_return_code off len`, a terminal (E5, §3.6).
- `evm_revert_word sel word`, a terminal (decision 9.2, §3.6): the panic and error payload as
  operands.

Later slices add the instructions of the earlier dialects (enums, constant references); none of
them is in `source_ir`.  Aggregates (`agg.make`, `extract_value`, aggregate
`phi`, `mload` and `mstore`) are in the IR before the memory legalization, which H reads and
runs; `wfH` (`H/Wf.lean`) rejects them, and so does Slice 1.
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

/-- A field of `agg.make`: an ordinary operand, or `zero.T` for an aggregate type `T` (the
    value whose leaves are all zero).  `zero.` is read nowhere else, so the shared `Operand`
    has no such constructor. -/
inductive AggArg where
  | op (o : Operand)
  | zero (ty : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- The operand of a field, if it is one (`zero.T` reads none). -/
def AggArg.operand? : AggArg → Option Operand
  | .op o => some o
  | .zero _ => none

/-- The overflow-reporting divisions of EVM legalization's input (`evm_udivo`, `evm_sdivo`): the
    machine IR's `OvfOp` has none (expanded by S7a before the machine IR), so they are this
    dialect's own.  Each gives the quotient (as `evm_udiv`, `evm_sdiv`) and an `i1` that is set
    when the division is by zero, or, for the signed one, when the signed minimum is divided by
    `-1` (Sonatina's interpreter, `interpret/evm/mod.rs`, `EvmUdivo`, `EvmSdivo`). -/
inductive DivOvfOp where
  | udivo | sdivo
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An instruction of the dialect. -/
inductive HInst where
  /-- An instruction the machine IR's syntax has. -/
  | base (i : Inst)
  /-- `gep base idx…` with `base` declared at type `baseTy`, which is `*T`. -/
  | gep (baseTy : Ty) (base : Operand) (idxs : List Operand)
  /-- `evm_mload_bytes addr len`: the `len ≤ 32` bytes at `addr`, big-endian, zero-extended. -/
  | mloadBytes (addr len : Operand)
  /-- `trunc_nuw x T`: `x` as a `T`, undefined if a dropped bit is set. -/
  | truncNuw (arg : Operand) (ty : Ty)
  /-- `agg.make T a₀ …`: a value of the struct or array type `T`, one field or element for each
      argument, in order (`args` is `[]` for a type without fields). -/
  | aggMake (ty : Ty) (args : List AggArg)
  /-- `extract_value v k`: field or element `k` of the aggregate `v`, a constant index. -/
  | extractConst (agg : Operand) (idx : Nat)
  /-- `enum.make @E #V a₀ …`: the value of the enum `E` in its variant `V` (an index), one field
      for each argument: the tag and the fields, `agg [tag V, agg fields]` (V3). -/
  | enumMake (name : String) (variant : Nat) (args : List AggArg)
  /-- `enum.tag v`: the tag of the enum value `v`, an integer of the tag's width. -/
  | enumTag (arg : Operand)
  /-- `enum.is_variant v #V`: whether the tag of `v` is `V`, an `i1`. -/
  | enumIsVariant (arg : Operand) (variant : Nat)
  /-- `enum.assert_variant v #V`: no value; undefined if the tag of `v` is not `V` (U4c). -/
  | enumAssertVariant (arg : Operand) (variant : Nat)
  /-- `enum.extract v #V k`: field `k` of the payload of `v`, undefined if the tag is not `V`
      (U4c). -/
  | enumExtract (arg : Operand) (variant idx : Nat)
  /-- `enum.get_tag o` with `o : objref<E>`: the tag in the object, an integer of the tag's width
      (`State.enumTagAt`: `ub` for a reference out of its block, an unwritten tag, a tag that is no
      variant).  The text names the object by its value only; the reader gives `name`. -/
  | enumGetTag (name : String) (obj : Operand)
  /-- `enum.assert_variant_ref o #V` with `o : objref<E>`: the same reference, `ub` unless the tag in
      the object is `V` (U1, U2a, U2b, U4c); the payload's cells are not looked at. -/
  | enumAssertVariantRef (name : String) (obj : Operand) (variant : Nat)
  /-- `enum.proj o #V k` with `o : objref<E>`: the reference to field `k` of the payload as variant
      `V` has it: pure offset arithmetic, no tag check, as `obj.proj` (an integer base stays an
      integer). -/
  | enumProj (name : String) (obj : Operand) (variant idx : Nat)
  /-- `evm_udivo a b`, `evm_sdivo a b`: the quotient and the `i1` flag (`DivOvfOp`). -/
  | divOvf (op : DivOvfOp) (lhs rhs : Operand)
  /-- `bswap a`: the bytes of an integer of at least 16 bits in reverse order. -/
  | bswap (arg : Operand)
  /-- `obj.alloc T`: a fresh object of type `T`, every cell unwritten (O1); the value is an
      `objref<T>`.  Not counted in the heap budget (`s3/h1/HANDOFF.md`). -/
  | objAlloc (ty : Ty)
  /-- `obj.proj base i₁ … iₙ` with `base : objref<baseTy>`: the reference to the field the
      immediate indices name, through structs.  The text names the base by its value only; the
      reader gives `baseTy` from the function's declarations (as for `gep`). -/
  | objProj (baseTy : Ty) (base : Operand) (idxs : List Operand)
  /-- `obj.index base i` with `base : objref<baseTy>`, `baseTy` an array type: the reference to
      element `i`; for `i` not below the length, the word `gep` gives, with no origin (U4b: an
      access through it is `ub`; `obj.index` itself is not). -/
  | objIndex (baseTy : Ty) (base idx : Operand)
  /-- `obj.load p` with `p : objref<ty>`: the value of type `ty`, `ub` if a cell it spans is
      unwritten (U2a). -/
  | objLoad (ty : Ty) (obj : Operand)
  /-- `obj.store p v` with `p : objref<ty>`. -/
  | objStore (ty : Ty) (obj val : Operand)
  /-- `obj.store p v` with `p : objref<ty>` where `ty` holds an enum (`Ty.vType` and not `Ty.hType`): the
      same text as `objStore`, read to this constructor by the reader (`Parse.annotate`) from the
      pointee's type.  Its cells are `Val.cellsOf`, and the bytes of the inactive payload of an enum in
      it are the run's choice (`ExecBody.objStoreEnum`); `stepInst` is `ub` outside the object and
      stuck inside it, for the relation runs it. -/
  | objStoreV (ty : Ty) (obj val : Operand)
  /-- `obj.materialize.stack p` with `p : objref<ty>`: the raw pointer `*ty` to the object's
      storage, the pointer itself (`ObjectLowerToMemory` aliases the result to `p`).  A reference
      that is a word with no origin (an `obj.index` out of bounds, which H forms without a fault
      because a pass may hoist it) has no storage: `ub`.  Sonatina gives the instruction a write
      effect, so no pass hoists or speculates it above the bounds check that guards the index. -/
  | objMaterializeStack (ty : Ty) (obj : Operand)
  /-- `const.ref $g` declared at `constref<ty>`, with `$g` a global of the module of type `ty`
      (the reader fills `ty` in from the declared result type). -/
  | constRef (ty : Ty) (global : String)
  /-- `const.proj base i₁ … iₙ` with `base : constref<baseTy>`: the reference to the field the
      immediate indices name, through structs (the reader fills `baseTy` in). -/
  | constProj (baseTy : Ty) (base : Operand) (idxs : List Operand)
  /-- `const.index base i` with `base : constref<baseTy>`, `baseTy` an array type: the reference
      to element `i`.  An index not below the array's length is not a fault here, only at the
      `const.load` that reaches it (Sonatina's `dfg.rs`, `may_fault`). -/
  | constIndex (baseTy : Ty) (base idx : Operand)
  /-- `const.load p` with `p : constref<ty>`: the value of type `ty` the global's initializer has
      at the reference. -/
  | constLoad (ty : Ty) (ref : Operand)
  deriving Repr, BEq, Inhabited

/-- A terminator of the dialect. -/
inductive HTerm where
  | base (t : Term)
  /-- `evm_return_code off len`: return `code[off, off + len)`, touching no memory (E5). -/
  | returnCode (off len : Operand)
  /-- `evm_revert_word sel word` (`sel : i32`, `word : i256`): revert with the 36 bytes
      `be4(sel) ++ be32(word)`, touching no memory (decision 9.2). -/
  | revertWord (sel word : Operand)
  /-- `evm_return_word w` (`w : i256`): return the 32 bytes `be32(w)`, touching no memory.  What
      `reuse_terminal_word_buffers` makes of `p = evm_malloc 32; mstore p w; evm_return p 32`;
      machine lowering expands it to `evm_mstore 0 w; evm_return 0 32`. -/
  | returnWord (word : Operand)
  /-- `evm_revert_bare_word w` (`w : i256`): revert with the 32 bytes `be32(w)`, touching no memory;
      the revert twin of `returnWord`. -/
  | revertBareWord (word : Operand)
  deriving Repr, BEq, Inhabited

/-- An instruction and the values it defines. -/
structure HStmt where
  dsts : List (Nat × Ty)
  inst : HInst
  deriving Repr, BEq, Inhabited

/-- A basic block: its phis lead it. -/
structure HBlock where
  id : Nat
  phis : List Phi
  body : List HStmt
  term : HTerm
  deriving Repr, BEq, Inhabited

/-- A function; its first block is the entry. -/
structure HFunc where
  name : String
  params : List (Nat × Ty)
  rets : List Ty
  blocks : List HBlock
  deriving Repr, BEq, Inhabited

/-- A constant global of a section's module, `global private const T $g = init;`: its symbol
    (`$g`, as `sym_addr`/`sym_size` and the section's symbol table name it), its type and its
    initializer.  H's semantics reads none of it: `sym_addr $g` gives the offset the section's
    symbol table has, and the data is read from the running code.  What ties the code at that offset
    to the initializer is `Sidecar.embedsGlobals` (`Stage3/Place/Globals.lean`).

    `==` is `DecidableEq`'s (`instBEqOfDecidableEq`), not a derived `BEq`: `GInit` is a nested
    inductive, so a derived `BEq` on it is `partial`, opaque to the kernel, and unprovable. -/
structure HGlobal where
  name : String
  ty : Ty
  init : GInit
  deriving Repr, DecidableEq, Inhabited

/-- The struct types, functions and constant globals of a section's module, and the end `L` of
    the EVM fixed memory region `[0, L)` it declares (`evm_fixed_memory_limit`, Sonatina's
    `docs/memory.md` E2), `none` if it declares none.  H has no fixed region: it is the semantics
    of a module that declares `L = 0`, the only one `placeSec` admits.  Without a declaration, E2
    takes `L = 0xa0` and lets the module share the free pointer at `0x40`, which H does not
    model. -/
structure HModule where
  structs : List (String × List Ty)
  funcs : List HFunc
  fixedLimit : Option Nat
  globals : List HGlobal
  deriving Repr, BEq, Inhabited

def HModule.func? (m : HModule) (name : String) : Option HFunc := m.funcs.find? (·.name == name)

def HFunc.block? (f : HFunc) (id : Nat) : Option HBlock := f.blocks.find? (·.id == id)

/-- The blocks a terminator may go to. -/
def HTerm.succs : HTerm → List Nat
  | .base t => t.succs
  | .returnCode _ _ | .revertWord _ _ | .returnWord _ | .revertBareWord _ => []

/-- A section of the handover object: its module, entry function, and the place and size of
    each symbol of its compiled code (`sym_addr`, `sym_size`). -/
structure HSection where
  module : HModule
  entry : String
  symbols : List (String × Nat × Nat)
  deriving Repr, Inhabited

/-- The handover object of a contract: its constructor's section and its runtime's.  For
    Slice 1 each section's module is its `source_ir` (design §10): the IR machine lowering
    reads. -/
structure Object where
  init : HSection
  runtime : HSection
  deriving Repr, Inhabited

end Fe.Sonatina.H
