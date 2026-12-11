import Fe.Sonatina.H.Layout
import Fe.Sonatina.Interp

/-!
# Values and bytes of H (design §3.2, §3.3, §3.4)

- `Val` (§3.2, the design's `HVal`): an integer `int bits value` with `value < 2 ^ bits` (V2) and
  no origin, a pointer `ptr b off` with origin block `b` and offset `off < 2 ^ 256`, or an
  aggregate `agg fields` (a struct or array, V3).  A pointer stands at pointer, `objref` and
  `i256` types.  An `objref<T>` is a pointer into an object block (`obj.alloc`, `H/Inst.lean`) or the
  word `0` (`zero.objref<T>`, through which every access is `ub`): `Ty.objRef` is a type of H, a word
  as a pointer is (`Ty.bits`), that `Val.fits`, `Val.fitsIn`, `Ty.hType`, `Val.zeroOf` and
  `State.loadTy` treat as `*T` is treated.  It is not one of `Ty.value`'s types, so `wfH` rejects it,
  and `bitcast` or `int_to_ptr` to it is stuck, as Sonatina's verifier rejects them.
  The design's `enum`, `tag` and `cref` values belong to the dialects before S4d and S3 (§4.2);
  this dialect has none.  The aggregates are those of the IR before the memory
  legalization (`s3/agg`): `agg.make`, constant-index `extract_value`, aggregate `phi`, `mload`
  and `mstore`.  The well-formedness predicate (`H/Wf.lean`), which Slice 1 requires, still
  rejects every aggregate type and instruction.
- `Val.fitsIn` types a value against the module's struct table, `Val.zeroOf` is `zero.T`,
  `Val.cells` the cells a typed store writes, `Val.isScalar` the guard of every scalar
  instruction.
- `MByte` (§3.4): a memory cell, a byte, byte `i` of a stored pointer, a byte of an object that
  was never written (`unw`), or the poison of the inactive payload of an enum an object holds, which
  no read may see (`poison`).
- `MemBlock` (§3.3, the design's `HBlock`): an allocation, with its size, its cells (always
  concrete, R1), its address word and its kind.  The `init` ghost of §3.3 (O1: each cell of an
  object is written or not) is in the cells of an `.obj` block: a fresh `obj.alloc` holds `unw`
  cells, any write replaces the cells it covers by written ones, and `obj.load` is `ub` (U2a)
  on an `unw` cell (`MByte.written`).  A raw read takes an `unw` cell's byte as it is, and a raw read
  of a `poison` cell is `ub` (`MByte.val?`).

**The word of a pointer** (§3.2): `ptr b o` denotes `(addr b + o) mod 2 ^ 256`, where `addr b`
is block `b`'s address word; `Val.word` takes the address words as a function.
-/

namespace Fe.Sonatina.H

open Ethereum Fe.Sonatina

/-- A memory cell (§3.4): a byte, or byte `i` (big-endian) of the pointer `ptr b o` a typed
    store wrote.  Its value is byte `i` of the pointer's word. -/
inductive MByte where
  | byte (x : UInt8)
  | frag (b o : Nat) (i : Fin 32)
  /-- A byte of an object that no write has reached (O1).  Its byte `x` is arbitrary and stable
      (R2): a raw read gives it, `obj.load` of it is `ub`. -/
  | unw (x : UInt8)
  /-- A byte no read may see: the cells of the payload an enum does not use, after a store of a value of
      it (V3: the value says nothing of them).  Every read of the byte (a raw or a typed load of the cell,
      the bytes a world operation takes, `MByte.val?`) is `ub`, so is `obj.load` of it (it is unwritten,
      U2a); a copy of the cell (`evm_mcopy`) is a poison cell; a write over it replaces it. -/
  | poison
  deriving Repr, DecidableEq, Inhabited

/-- The 32 big-endian bytes of a word, as the machine IR's `mstore` writes them. -/
def wordBytes (w : Nat) : ByteArray := (UInt256.ofNat w).toByteArray

/-- The byte value of a cell, given each block's address word: `none` for poison, which no read may see,
    so that every read that takes the bytes of cells (`State.readBytes`, `State.load`) is `ub` on it. -/
def MByte.val? (addr : Nat → Nat) : MByte → Option UInt8
  | .byte x => some x
  | .frag b o i => some ((wordBytes ((addr b + o) % 2 ^ 256)).get! i)
  | .unw x => some x
  | .poison => none

/-- The cell has been written (O1): `obj.load` of an unwritten one is `ub` (U2a).  Poison is not written. -/
def MByte.written : MByte → Bool
  | .unw _ => false
  | .poison => false
  | _ => true

/-- The cell as a copy of it leaves it: an unwritten object byte is written, with the same value.
    A write of a cell sets its init bit (§3.5), and a block that is not an object has no unwritten
    cell (R1), so `evm_mcopy` writes `MByte.init` of the cells it copies.  Poison is copied as poison. -/
def MByte.init : MByte → MByte
  | .unw x => .byte x
  | c => c

theorem MByte.val?_init (addr : Nat → Nat) (c : MByte) : c.init.val? addr = c.val? addr := by
  cases c <;> rfl

theorem MByte.written_init {c : MByte} (h : c ≠ .poison) : c.init.written = true := by
  cases c <;> simp_all [MByte.init, MByte.written]

theorem MByte.init_poison_iff (c : MByte) : c.init = .poison ↔ c = .poison := by
  cases c <;> simp [MByte.init]

mutual
/-- The cells a typed store of `v` writes (§3.4): the 32 fragments of a pointer, in order, or
    the 32 big-endian bytes of an integer, zero-extended (an `i1` as 0 or 1); for an aggregate,
    the cells of its leaves in order, a struct's fields and an array's elements one after the
    other (the layout has no padding, `H/Memory.lean`). -/
def Val.cells : Val → List MByte
  | .int _ x => (wordBytes x).toList.map .byte
  | .ptr b o => (List.finRange 32).map (.frag b o)
  | .agg fs => Val.cellsAll fs
  | .cref .. => []

/-- The cells of values, one after the other. -/
def Val.cellsAll : List Val → List MByte
  | [] => []
  | v :: vs => v.cells ++ Val.cellsAll vs
end

/-- The pointer whose 32 fragments the cells are, in order (§3.4), if they are. -/
def fragsOf (cs : List MByte) : Option (Nat × Nat) :=
  match cs with
  | .frag b o _ :: _ => if cs = (List.finRange 32).map (.frag b o) then some (b, o) else none
  | _ => none

/-- How a block came to be. -/
inductive BlockKind where
  | alloca
  | malloc
  /-- An object, from `obj.alloc`: its cells start `unw` (O1). -/
  | obj
  deriving Repr, DecidableEq, Inhabited

/-- An allocation (§3.3): `size` bytes, its cells (`bytes.size = size`), its address word,
    chosen when it was allocated, and its kind.  Blocks never die (decision 1). -/
structure MemBlock where
  size : Nat
  bytes : Array MByte
  addr : Nat
  kind : BlockKind
  deriving Repr, Inhabited

end Fe.Sonatina.H
