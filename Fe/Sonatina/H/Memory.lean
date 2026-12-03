import Fe.Sonatina.H.Value

/-!
# The state of H and its memory (design §3.3, §3.4)

`State` is the design's `HWorld`: the model library's `World` for accounts, logs, return data,
the feed and the record of calls, and H's own memory: the blocks allocated so far and the heap
request counter.  The world's `memory` field is not H's memory: H never reads or writes it, and
`EndsAs` ignores it.  There is no fixed region (decision 9): nothing reads or writes memory
except through a block.

- **Allocation** (§3.3): `State.alloc` adds a block with id `blocks.size` (fresh, as blocks
  never die), the chosen address word and the chosen fresh bytes, each a plain byte (R2: a fresh
  allocation holds arbitrary bytes, no pointer fragment).  The choice is constrained by
  `AddrOk addr size`: `1 ≤ addr` and `addr + size < 2 ^ 256`, nothing else; blocks may get
  equal or overlapping words (decision 2).  The relation (`H/Sem.lean`) quantifies over both.
  `State.allocObj` is the same for an object (`obj.alloc`), whose cells start unwritten (O1).
- **The heap budget** (§3.3, decision 3): `heapReq` sums `align32 n` over the message call's
  `evm_malloc n`; a request that would bring it to `heapBudget = 2 ^ 255` or more ends the run
  as `exhausted` (`H/Sem.lean`).  `obj.alloc` is not counted (as `alloca` is not; `s3/h1/HANDOFF.md`
  settles why: counting it would make S4b, which adds `obj.alloc`s, unsound), and this dialect has no
  `mem.alloc_dynamic`.
- **Access** (§3.4, E1, U1): `State.range st a len` resolves an access of `len` bytes at `a`:
  `len = 0` touches nothing and is never `ub`; otherwise `a` must be `ptr b o` with
  `o + len ≤ size b` and `o + len < 2 ^ 256` (an access does not reach the end of the address
  space, whatever the block's size, as `AddrOk` keeps every allocated block), else the access is `ub` (`none`): U1a out of its block, U1b through an
  integer address.
- **Bytes** (§3.4): typed 32-byte stores write `Val.cells`; a typed 32-byte load of the 32
  fragments of one pointer, in order, gives the pointer at pointer and `i256` types; any other
  read uses the byte values (`MByte.val`) and has no origin; a narrow load of a word with upper
  bits set is `ub` (U2b), and so is the load of the fragments of a pointer whose offset is not a
  word (`≥ 2 ^ 256`: no run stores one, every value a variable holds fits its type).
-/

namespace Fe.Sonatina.H

open Ethereum Fe.EVM Fe.Sonatina

/-- The state of a run of H (the design's `HWorld`). -/
structure State where
  /-- Accounts, logs, return data, the feed and the calls made.  Its `memory` is unused. -/
  world : World
  blocks : Array MemBlock := #[]
  /-- The sum of `align32 n` over the `evm_malloc n` so far. -/
  heapReq : Nat := 0

/-- The state a section's run starts in. -/
def State.init (w : World) : State := { world := w }

/-- The address word of block `b`.  Every pointer of a run is into a block it allocated; the
    default is never read. -/
def State.addrOf (st : State) (b : Nat) : Nat := (st.blocks[b]?.map (·.addr)).getD 0

/-- The word of a value in the state (§3.2). -/
def State.word (st : State) (v : Val) : Nat := v.word st.addrOf

/-- The word of a value, as the EVM primitives take it. -/
def State.uword (st : State) (v : Val) : UInt256 := UInt256.ofNat (st.word v)

/-- The constraint on an address word chosen for a block of `size` bytes (§3.3, decision 2):
    at least 1, and the block's range does not wrap. -/
def AddrOk (addr size : Nat) : Prop := 1 ≤ addr ∧ addr + size < 2 ^ 256

instance (addr size : Nat) : Decidable (AddrOk addr size) := by
  unfold AddrOk; infer_instance

/-- A request rounded up to whole words, in the naturals. -/
def align32 (n : Nat) : Nat := (n + 31) / 32 * 32

/-- The heap budget (§3.3, decision 3). -/
def heapBudget : Nat := 2 ^ 255

/-- The state with a new block of `size` bytes at address word `addr`, holding the bytes
    `fresh`.  Its id is `st.blocks.size`. -/
def State.alloc (st : State) (kind : BlockKind) (size addr : Nat) (fresh : List UInt8) :
    State :=
  { st with blocks := st.blocks.push ⟨size, (fresh.map MByte.byte).toArray, addr, kind⟩ }

/-- The state with a new object of `size` bytes at address word `addr` (`obj.alloc`, O1): none of
    its cells is written (`MByte.unw`), each holding one of the fresh bytes `fresh` (R2).  Its id is
    `st.blocks.size`.  Not counted in the budget (`H/Sem.lean`). -/
def State.allocObj (st : State) (size addr : Nat) (fresh : List UInt8) : State :=
  { st with blocks := st.blocks.push ⟨size, (fresh.map MByte.unw).toArray, addr, .obj⟩ }

/-- Where an access goes (§3.4): nowhere, for zero bytes, or block `b` from offset `o`. -/
inductive Range where
  | empty
  | at (b o : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Resolve an access of `len` bytes at `a` (§3.4, E1, U1): `none` is `ub`.  An access is inside
    the block and below `2 ^ 256` (`o + len < 2 ^ 256`, which a block's offsets satisfy anyway when
    its `size` is below `2 ^ 256`, as `AddrOk` makes every allocated block's: `gep` adds modulo
    `2 ^ 256`, so an access that reached past the address space would wrap to the block's start
    there, and be another access than the one H makes). -/
def State.range (st : State) (a : Val) (len : Nat) : Option Range :=
  if len = 0 then some .empty
  else match a with
    | .ptr b o => match st.blocks[b]? with
      | some blk => if o + len ≤ blk.size ∧ o + len < 2 ^ 256 then some (.at b o) else none
      | none => none
    | .int _ _ | .agg _ | .cref .. => none

/-- An access of `len > 0` bytes at a pointer that resolves ends below `2 ^ 256`: it does not wrap
    the address space. -/
theorem State.range_no_wrap {st : State} {b o len : Nat} {r : Range} (hl : len ≠ 0)
    (h : st.range (.ptr b o) len = some r) : o + len < 2 ^ 256 := by
  unfold State.range at h
  rw [if_neg hl] at h
  dsimp only at h
  cases hb : st.blocks[b]? with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    dsimp only at h
    split at h
    · next hc => exact hc.2
    · cases h

/-- The `len` cells of block `b` from offset `o`. -/
def State.cellsAt (st : State) (b o len : Nat) : List MByte :=
  match st.blocks[b]? with
  | some blk => (List.range len).map fun i => blk.bytes.getD (o + i) (.byte 0)
  | none => []

/-- The cells of a range of `len` bytes. -/
def State.cells (st : State) (r : Range) (len : Nat) : List MByte :=
  match r with
  | .empty => []
  | .at b o => st.cellsAt b o len

/-- The byte values of a range of `len` bytes: what world operations read (§3.4, E3). -/
def State.bytes (st : State) (r : Range) (len : Nat) : ByteArray :=
  ⟨((st.cells r len).map (·.val st.addrOf)).toArray⟩

/-- Write cells at a range: block `b` from offset `o`.  An empty range writes nothing. -/
def State.write (st : State) (r : Range) (cs : List MByte) : State :=
  match r with
  | .empty => st
  | .at b o =>
    { st with blocks := st.blocks.modify b fun blk =>
        { blk with bytes := cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) blk.bytes } }

/-- Write plain bytes at a range: a copy from outside memory (§3.4). -/
def State.writeBytes (st : State) (r : Range) (bs : ByteArray) : State :=
  st.write r (bs.toList.map .byte)

/-- A typed 32-byte load at block `b`, offset `o`, of a scalar type (§3.4): the pointer whose
    fragments the cells are, at pointer, object reference and `i256` types, and `ub` (`none`) at a
    narrow type (U2b: a pointer is not a narrow integer, whatever address the block has); otherwise
    the word of the byte values, `ub` at a narrow type if a bit above its width is set (U2b), and at a
    pointer whose offset is not a word (`o' ≥ 2 ^ 256`; a typed store writes only pointers that fit,
    so no state a run reaches holds such fragments, and the load of one is `ub` as a narrow word
    with high bits is, so that a successful load always gives a value that fits: `load_fits`). -/
def State.load (st : State) (b o : Nat) (ty : Ty) : Option Val :=
  let cs := st.cellsAt b o 32
  let w := (uInt256OfByteArray ⟨(cs.map (·.val st.addrOf)).toArray⟩).toNat
  match fragsOf cs, ty with
  | some (b', o'), .ptr _ | some (b', o'), .objRef _ | some (b', o'), .int 256 =>
    if o' < 2 ^ 256 then some (.ptr b' o') else none
  | some _, .int _ => none
  | _, .int n => if w < 2 ^ n then some (.int n w) else none
  | _, _ => some (.int 256 w)

/-- The tag of the enum object at `x`, an enum of `n` variants whose tags are `tb` bits wide (O2, U1,
    U2a, U2b, R3): `none` is `ub`, for a reference that is out of its block or an integer, a tag
    cell that is unwritten, a tag word with a bit above its width or the fragments of a pointer, or
    a tag that is no variant (an invalid representation).  The payload's cells are not looked at. -/
def State.enumTagAt (st : State) (tb n : Nat) (x : Val) : Option Nat :=
  match st.range x 32 with
  | some (.at b o) =>
    if (st.cellsAt b o 32).all MByte.written then
      match st.load b o (.int tb) with
      | some (.int _ t) => if t < n then some t else none
      | _ => none
    else none
  | _ => none

/-- A typed load of type `ty` at block `b`, offset `o`, leaf by leaf (§3.4): a scalar leaf as
    `State.load` loads it, a struct or array the values of its fields one after the other, from
    the offset where the previous one ended (every leaf is 32 bytes and every alignment 1 or 32,
    so the layout has no padding: `sizeOf`).  It gives the value and the bytes it spans; `none`
    is `ub` (a narrow leaf with upper bits set, U2b) or, past `fuel` levels of nesting or for a
    type that is not one of H's values, a type the caller checked (`Ty.hType`) away. -/
def State.loadTy (structs : List (String × List Ty)) (st : State) (b : Nat) :
    Nat → Nat → Ty → Option (Val × Nat)
  | _, o, ty@(.int _) | _, o, ty@(.ptr _) | _, o, ty@(.objRef _) => (st.load b o ty).map (·, 32)
  | 0, _, _ => none
  | fuel + 1, o, ty => do
    let tys ← ty.fieldTys structs
    let (vs, n) ← tys.foldlM (fun (acc : List Val × Nat) t => do
      let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
      return (acc.1 ++ [v], acc.2 + m)) ([], 0)
    return (.agg vs, n)

/-- The bytes of a size, in Sonatina's EVM layout (`crates/ir/src/isa/evm.rs`): every scalar and
    pointer a word, a struct the sum of its fields, an array its length times its element's.
    `none` past `fuel` levels of nesting, for a struct the module does not declare, and for a
    `constref<_>`, which has no storage in H (Sonatina's layout gives it a word; no H value of a
    type that holds one is stored: `alloca`, `obj.alloc` and `evm_malloc` of one are stuck, as
    `mload`, `mstore` and `agg.make` are, `Ty.hType`). -/
def sizeOf (structs : List (String × List Ty)) : Nat → Ty → Option Nat
  | _, .int _ | _, .ptr _ | _, .objRef _ => some 32
  | _, .unit => some 0
  | _, .constRef _ => none
  | 0, _ => none
  | fuel + 1, .array elem len => (sizeOf structs fuel elem).map (len * ·)
  | fuel + 1, .enum name => do
    let (_, vs) ← enumEntry structs name
    let sizes ← vs.mapM fun t => sizeOf structs fuel t
    return 32 + sizes.foldl max 0
  | fuel + 1, .struct name => do
    let fields ← structs.lookup name
    fields.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) 0

/-- The nesting `sizeOf` allows: far more than any type of the corpus. -/
def sizeFuel : Nat := 64

/-! ## Values of types that hold an enum (E3b)

An enum value is `agg [tag, agg fields-of-its-variant]` (V3) and says nothing of the payload words its
variant does not use, whose number depends on the enum's type: so the cells of a value of such a type
are `Val.cellsOf`, type-directed, and an object's load of one demands the cells of the tag and of the
active variant only (O2). -/

/-- The cells of the inactive payload of an enum an object holds after a store: unwritten (`obj.load`
    and the enum instructions of them are `ub`, U2a), each holding a byte the run chose (R2, as the fresh
    bytes of an allocation).  **This is the one definition of what the inactive payload is.** -/
def enumPad (bytes : List UInt8) : List MByte := bytes.map .unw

/-- The cells of the fields `fs` of types `tys`, one after the other, each as `f` gives them (a fold that
    passes on the bytes `f` did not use); `none` for other numbers of fields and types. -/
def cellsFold (f : Ty → Val → List UInt8 → Option (List MByte × List UInt8)) (tys : List Ty)
    (fs : List Val) (pad : List UInt8) : Option (List MByte × List UInt8) :=
  if tys.length = fs.length then
    (tys.zip fs).foldlM (fun (acc : List MByte × List UInt8) (p : Ty × Val) => do
      let (c, rest) ← f p.1 p.2 acc.2
      return (acc.1 ++ c, rest)) ([], pad)
  else none

/-- The cells a value `v` of type `ty` is stored as, and the bytes of `pad` left over.  A scalar, a
    struct and an array are the cells of `Val.cells`; an enum is the tag's word, the cells of the fields
    of its active variant, and then the rest of its `sizeOf` (the payload words the variant does not
    use) as `enumPad` of the next bytes of `pad`, at every nesting level: an enum that is a field of
    the active variant is stored in its own right, one in an inactive variant is part of the padding.
    `none` for a value that is not of the type's shape, or too few bytes. -/
def Val.cellsOf (structs : List (String × List Ty)) :
    Nat → Ty → Val → List UInt8 → Option (List MByte × List UInt8)
  | _, .int _, v, pad | _, .ptr _, v, pad | _, .objRef _, v, pad => some (v.cells, pad)
  | 0, _, _, _ => none
  | fuel + 1, .enum name, v, pad => match v.enumParts with
    | some (bits, t, fs) => do
      let (_, vs) ← enumEntry structs name
      if t < vs.length then
        let tys ← structs.lookup (variantName name t)
        let (cs, rest) ← cellsFold (Val.cellsOf structs fuel) tys fs pad
        let total ← sizeOf structs (fuel + 1) (.enum name)
        let k := total - 32 - cs.length
        if k ≤ rest.length then
          return ((Val.int bits t).cells ++ cs ++ enumPad (rest.take k), rest.drop k)
        else none
      else none
    | none => none
  | fuel + 1, ty, .agg fs, pad => do
    let tys ← ty.fieldTys structs
    cellsFold (Val.cellsOf structs fuel) tys fs pad
  | _, _, _, _ => none

/-- A typed load of type `ty` at block `b`, offset `o` that demands the cells it reads to be written, and
    of an enum only the tag's and the active variant's (O2): the value and the bytes it spans.  `none` is
    `ub`: an unwritten cell (U2a), a narrow leaf with upper bits set (U2b), a tag that is no variant (R3),
    or past `fuel` levels of nesting, a type the caller checked (`Ty.vType`) away. -/
def State.loadV (structs : List (String × List Ty)) (st : State) (b : Nat) :
    Nat → Nat → Ty → Option (Val × Nat)
  | _, o, ty@(.int _) | _, o, ty@(.ptr _) | _, o, ty@(.objRef _) =>
    if (st.cellsAt b o 32).all MByte.written then (st.load b o ty).map (·, 32) else none
  | 0, _, _ => none
  | fuel + 1, o, .enum name => do
    let (tb, vs) ← enumEntry structs name
    let (tag, _) ← st.loadV structs b fuel o (.int tb)
    match tag with
    | .int _ t =>
      if t < vs.length then
        let tys ← structs.lookup (variantName name t)
        let (fs, _) ← tys.foldlM (fun (acc : List Val × Nat) ty => do
          let (v, m) ← st.loadV structs b fuel (o + 32 + acc.2) ty
          return (acc.1 ++ [v], acc.2 + m)) ([], 0)
        let n ← sizeOf structs (fuel + 1) (.enum name)
        return (.agg [tag, .agg fs], n)
      else none
    | _ => none
  | fuel + 1, o, ty => do
    let tys ← ty.fieldTys structs
    let (vs, n) ← tys.foldlM (fun (acc : List Val × Nat) t => do
      let (v, m) ← st.loadV structs b fuel (o + acc.2) t
      return (acc.1 ++ [v], acc.2 + m)) ([], 0)
    return (.agg vs, n)

end Fe.Sonatina.H
