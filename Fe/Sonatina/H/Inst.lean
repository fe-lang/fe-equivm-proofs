import Fe.Sonatina.H.World

/-!
# The instructions of H (design §3.2, §3.4, §3.6, §3.7)

`stepInst` runs every instruction but the three the relation (`H/Sem.lean`) runs itself: the
allocations `alloca` and `evm_malloc`, whose address word and bytes are a choice (§3.3), and
`call`.  `stepTerm` runs a terminator.  Both are functions: everything but allocation is
deterministic in H.  `IRes.stuck` is a construct H does not define (an ill-typed operand, a
missing symbol, an EVM operation with the wrong number of operands): the relation has no rule
for it, so a run that reaches one has no derivation, and the well-formedness predicate
(`H/Wf.lean`) rejects every such construct statically (§3.7, "static rejections").
`IRes.diverge` is a run of the model library that does not terminate, as the model means it
(a creation with more than 49152 bytes of init code, which runs out of gas on the EVM, or a
feed with no entry left): it has no rule either, and is told apart from `stuck` only so that
the differential tests count it apart (review 24, L4).

**Pointers** (§3.2, decision 2): `gep`; `add` of a pointer and an integer in either order;
`sub (ptr b o) (int k)`; `or p 0`, `xor p 0`, `and p (2 ^ 256 - 1)` in either order;
`ptr_to_int` to `i256`; `int_to_ptr` from `i256`; `bitcast` to a pointer type or to `i256`
(review 24, H1); `select` and `phi` keep the origin; the first result of `uaddo` and `saddo`, and of
`usubo` and `ssubo`, which is that of `add` and `sub` on the same operands (Sonatina's EVM
legalization and its `-O1` passes rewrite them to `add`, `sub` and a comparison).  Every other operation with a pointer
operand computes on the operand's word (`State.word`) and gives an integer (`binVal`,
`castVal`).  Comparisons of pointers are on their words, so those of different blocks depend
on the address words chosen.

**Memory** (§3.4): an access of `len > 0` bytes resolves through `State.range`; an access
outside a block, through an integer, or reaching `2 ^ 256` (it would wrap the address space) is `ub`.  An instruction decides the failures it has
besides memory first, in the order the model library (`Fe/EVM/World.lean`,
`Fe/EVM/Calls.lean`) and the EVM decide them, and resolves its ranges after (review 24, M2;
`I3` in `H/Sem.lean` lists the order of each instruction).  `evm_mcopy` copies cells,
fragments included, reading the whole source first (§3.4, review 22 H2), and writes them: an
unwritten object byte is copied as a written one (`MByte.init`), a poison cell as poison; copies from
calldata, code, return data and external code and a call's output write plain bytes; world operations
read byte values (E3), which is `ub` for a range that holds a poison cell (`State.readBytes`).

**`ub`** (§3.7) in this dialect: U1a/U1b (`State.range`), U2a (`obj.load` of an unwritten cell), U2b
(`State.load`), U2c (`trunc_nuw`), U2d (a read of a poison cell: `State.load`, `State.readBytes`), U5a
(`evm_mload_bytes` with `len > 32`).  U4b is the access
through an `obj.index` out of bounds, which has no origin, U1b.  U4a and U4c are about
annotations and enums, which H does not read or does not have (U4a).

**Memory-free terminals** (§3.6): `evm_return_code` returns code, `evm_revert_word` reverts
with the 36 bytes of its operands (`revertWordData`); `evm_return_word` and `evm_revert_bare_word`
return and revert with the 32 bytes of their operand's word (`wordBytes`); none touches memory.

**Aggregates**: `agg.make` builds a struct or array value from operands and `zero.T` fields (field
count and types checked against the type), constant-index `extract_value` projects a field, an
aggregate `phi` binds one (`enter`, `bindVals` check it with `Val.fitsIn`), and an aggregate `mload`
and `mstore` read and write it leaf by leaf at the layout of `sizeOf` and `gep`.  The types are
those of `Ty.hType`, which have a size and a zero (`Ty.hType_sizeOf`, `Ty.hType_zeroOf`): an array's
element type counts whatever the length.  An aggregate operand of any other instruction (`evm_malloc`,
which the relation runs, included) or of a terminator other than `ret` is `stuck`
(`Val.isScalar`), as is an aggregate passed to a callee's parameter of a scalar type or returned to
a call whose result is declared at a scalar type.  `ret` returns its operands' values as they are,
aggregates included: a function's results are typed where they are bound, by the caller's `bindVals`
(`Val.fitsIn` against the call statement's declared result types, in `ExecBody.call`), as its
arguments are typed by the callee's (`ExecFunc.mk`), so no check is made at the `ret`.

**Overflow-reporting divisions and `bswap`** (the input of EVM legalization, S7a): `evm_udivo` and
`evm_sdivo` give the EVM quotient (`BinOp.eval`: zero for a zero divisor, the signed minimum divided
by `-1` wraps to itself) and an `i1` flag set for a zero divisor and, signed, for that overflow
(`DivOvfOp.eval`); `bswap` reverses the bytes of an integer of 16 to 256 bits and leaves an `i1` or
`i8` as it is (`bswapNat`).  Both compute on the operand's word and width, as `ovf` and the other
integer instructions do (a pointer operand: its word, at 256 bits).  `wfH` rejects them: the machine
IR has no such instruction, so Slice 1 lowers none.

**Objects** (§3.5; before `ObjectLowerToMemory`, S4d): an object is a block (`State.allocObj`, kind
`.obj`) laid out by the target layout, each of whose cells is written or not (O1: `MByte.unw`).  An
`objref<T>` is a `Val.ptr` into it, or the word `0`.  `obj.alloc` (run by the relation, `H/Sem.lean`,
as `alloca` is, and not counted in the budget) starts every cell unwritten; `obj.proj` and
`obj.index` are `gep 0 …` on the pointer (`obj.index` of an array only).  An index not below the
array's length (U4b) gives a word with no origin (`int 256`, the word `gep` gives), so every access
through it, a projection's included, is `ub` where it is made, and the instruction itself never is
(Sonatina may hoist it above its bounds check, `dfg.rs` `can_speculate`);
`obj.load` is `mload` of the pointee type, `ub` if a cell it spans is unwritten (O2, U2a), and
`obj.store` is `mstore`, which writes the cells.  So S4d, which turns each into the raw instruction,
loses only the `ub` of O2.  An access through the word `0` is `ub` (U1b), as through every integer.
Raw accesses read an unwritten cell's byte and a raw write replaces it, as for any block.

**Not in H** (§3.6): `evm_msize`, `get_function_ptr`, generic `udiv`/`sdiv`/`umod`/`smod`
(outside the subset on EVM), `insert_value`, `extract_value` with a value index: each is `stuck`.  `unreachable` and `evm_invalid`
trap; EVM division is total, as the model library's `BinOp.eval` computes it.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- How a run of handover IR ends (§7.2).  There is no divergence outcome: a run that does not
    end has no derivation. -/
inductive Outcome where
  /-- It returns or exits.  The world's memory field is irrelevant: `EndsAs` ignores it. -/
  | ends (r : Except (Exit World) (ByteArray × World))
  /-- It breaks a promise of the frontend (§3.7). -/
  | ub
  /-- Its heap requests reach `2 ^ 255` bytes (§3.3). -/
  | exhausted

/-- The values a function has defined. -/
abbrev HEnv := Std.TreeMap Nat Val

/-- What an instruction needs besides its operands: the offset and size of each symbol of the
    section, and the module's struct types, for the sizes of `alloca` and `gep`. -/
structure Ctx where
  symbol : String → Option (Nat × Nat)
  structs : List (String × List Ty)
  /-- The module's constant globals, which `const.ref` names and `const.load` reads. -/
  globals : List HGlobal := []

/-- The global of the module named `name`: the one lookup `const.ref` and `const.load` make. -/
def Ctx.global? (c : Ctx) (name : String) : Option HGlobal :=
  c.globals.find? (·.name == name)

/-- How an instruction ends. -/
inductive IRes where
  /-- It gives these values, in this state. -/
  | ok (vals : List Val) (st : State)
  /-- It ends the run (`Exit World`): a static violation, a read past the return data, a
      callee's stop. -/
  | exit (e : Exit World)
  | ub
  /-- H does not define it: no derivation. -/
  | stuck (why : String)
  /-- The model library's run does not terminate: no derivation. -/
  | diverge

def evalOp (env : HEnv) : Operand → Option Val
  | .var id => env[id]?
  | .imm bits value => some (.int bits value)

/-- A field of `agg.make`: an operand's value, or the zero of an aggregate type (`zero.T`; at a
    scalar, an object reference (`zero.objref<T>`, as `zero.*T`) or a type that is not one of H's
    values it has none, so the instruction is stuck). -/
def evalAggArg (c : Ctx) (env : HEnv) : AggArg → Option Val
  | .op o => evalOp env o
  | .zero ty =>
    if Ty.value ty || Ty.isObjRef ty then none else Val.zeroOf c.structs sizeFuel ty

/-- A `zero.T` field has a value only at a type that is no word and no object reference: the
    zero of the type. -/
theorem evalAggArg_zero_some {c : Ctx} {env : HEnv} {ty : Ty} {v : Val}
    (h : evalAggArg c env (.zero ty) = some v) :
    Ty.value ty = false ∧ Ty.isObjRef ty = false ∧ Val.zeroOf c.structs sizeFuel ty = some v := by
  cases ty <;> simp_all [evalAggArg, Ty.value, Ty.isObjRef]

theorem evalAggArg_zero_of {c : Ctx} {env : HEnv} {ty : Ty} {v : Val}
    (hv : Ty.value ty = false) (ho : Ty.isObjRef ty = false)
    (hz : Val.zeroOf c.structs sizeFuel ty = some v) : evalAggArg c env (.zero ty) = some v := by
  cases ty <;> simp_all [evalAggArg, Ty.value, Ty.isObjRef]

/-- The generic divisions, outside the certified subset on EVM (§3.6). -/
def _root_.Fe.Sonatina.BinOp.generic : BinOp → Bool
  | .udiv | .sdiv | .umod | .smod => true
  | _ => false

/-- The quotient and flag of `evm_udivo` and `evm_sdivo` at width `bits` on the words `x` and `y`, as
    Sonatina's interpreter computes them (`interpret/evm/mod.rs`, `EvmUdivo`, `EvmSdivo`): the
    quotient is the EVM's (`BinOp.eval`: zero for a zero divisor, the signed minimum divided by `-1`
    wraps to itself) and the flag is set for a zero divisor and, signed, for the minimum
    (`2 ^ (bits - 1)`) divided by `-1` (`2 ^ bits - 1`). -/
def DivOvfOp.eval : DivOvfOp → (bits x y : Nat) → Nat × Bool
  | .udivo, bits, x, y => (BinOp.eval .evmUdiv bits x y, y == 0)
  | .sdivo, bits, x, y =>
    (BinOp.eval .evmSdiv bits x y, y == 0 || (x == 2 ^ (bits - 1) && y == 2 ^ bits - 1))

/-- The integer of `bits` bits whose bytes are those of `x` in reverse order, as Sonatina's
    `Immediate::bswap` computes it (`value.rs`): an integer of at most one byte (`i1`, `i8`) is
    unchanged. -/
def bswapNat (bits x : Nat) : Nat :=
  if bits ≤ 8 then x else (List.range (bits / 8)).foldl (fun acc i => acc * 256 + x / 256 ^ i % 256) 0

/-- A binary operation with a pointer `ptr b o` and an integer `k`, the pointer first if
    `ptrFirst`, that keeps the pointer's origin (§3.2), if it is one. -/
def ptrBin (op : BinOp) (b o k : Nat) (ptrFirst : Bool) : Option Val :=
  match op with
  | .add => some (.ptr b ((o + k) % 2 ^ 256))
  | .sub => if ptrFirst then some (.ptr b ((o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256)) else none
  | .or | .xor => if k = 0 then some (.ptr b o) else none
  | .and => if k = 2 ^ 256 - 1 then some (.ptr b o) else none
  | _ => none

/-- A binary operation (§3.2): on integers of one width as the machine IR's interpreter computes
    it; with a pointer operand (both 256 bits), the origin-keeping forms of `ptrBin`, else on
    the words, to an integer.  `none` for operands of different widths, for the generic
    divisions and for an aggregate. -/
def binVal (st : State) (op : BinOp) (x y : Val) : Option Val :=
  if op.generic || x.bits != y.bits then none
  else match x, y with
    | .int bits a, .int _ b => some (.int bits (op.eval bits a b))
    | .ptr b o, .int _ k => (ptrBin op b o k true).getD (.int 256 (op.eval 256 (st.word x) k))
    | .int _ k, .ptr b o => (ptrBin op b o k false).getD (.int 256 (op.eval 256 k (st.word y)))
    | .ptr .., .ptr .. => some (.int 256 (op.eval 256 (st.word x) (st.word y)))
    | _, _ => none

/-- A cast (§3.2): `ptr_to_int` to `i256`, `int_to_ptr` to a pointer type and `bitcast` to a
    pointer type or to `i256` keep a pointer (`bitcast *T i256` is the identity, as Sonatina's
    verifier admits it and `lower_bitcast` lowers it, review 24 H1); an integer `int_to_ptr` or
    `bitcast` to a pointer type is the 256-bit integer of its value; every other cast is on the
    word, as `CastOp.eval` computes it, to an integer of the target's width.  A `bitcast`
    between integer types truncates or zero-extends, as Sonatina's interpreter
    (`Immediate::bitcast`) and machine lowering (`lower_bitcast`) do.  `none` for a target
    that is not a value type. -/
def castVal (st : State) (op : CastOp) (x : Val) (ty : Ty) : Option Val :=
  let bits := ty.bits
  if !Ty.value ty then none
  else match op, x, ty with
    | .ptrToInt, .ptr .., .int 256 => some x
    | .intToPtr, .ptr .., .ptr _ => some x
    | .bitcast, .ptr .., .ptr _ | .bitcast, .ptr .., .int 256 => some x
    | .intToPtr, .int _ v, .ptr _ | .bitcast, .int _ v, .ptr _ => some (.int 256 v)
    | _, .agg _, _ | _, .cref .., _ => none
    | op, x, _ => some (.int bits (op.eval x.bits (st.word x) bits))

/-- The offset a `gep` adds, from the type `ty` it steps through and its indices (§3.2):
    through a pointer or an array, the index times the element's size; through a struct, the
    sizes of the fields before the index.  `none` through a scalar, out of a struct's fields,
    or for a size `sizeOf` does not give.  Indices are read as unsigned words, as machine
    lowering reads a dynamic one (`lower_gep`). -/
def gepOffset (structs : List (String × List Ty)) (word : Val → Nat) : Ty → List Val → Option Nat
  | _, [] => some 0
  | .ptr elem, i :: rest | .array elem _, i :: rest => do
    let size ← sizeOf structs sizeFuel elem
    let off ← gepOffset structs word elem rest
    return word i * size + off
  | .struct name, i :: rest => do
    let fields ← structs.lookup name
    let k := word i
    let field ← fields[k]?
    let before ← (fields.take k).foldlM (fun acc t => (acc + ·) <$> sizeOf structs sizeFuel t) 0
    let off ← gepOffset structs word field rest
    return before + off
  | _, _ :: _ => none

/-- The EVM operations that touch no memory: the machine IR's interpreter runs them
    (`EvmOp.run`), and so does H. -/
def _root_.Fe.Sonatina.EvmOp.memFree : EvmOp → Bool
  | .mload | .mstore | .mstore8 | .keccak256 | .mcopy | .log _ | .calldataCopy | .codeCopy
  | .extCodeCopy | .returnDataCopy | .create | .create2 | .call | .staticCall | .delegateCall
  | .callCode | .msize => false
  | _ => true

/-- The numbers of operands and of results of an EVM operation, as the machine IR's interpreter
    (`EvmOp.run`) takes them: `evm_log` with at most four topics, after its two memory
    operands.  `none` for `evm_msize`, which is not in H. -/
def _root_.Fe.Sonatina.EvmOp.arity : EvmOp → Option (Nat × Nat)
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize | .gasPrice
  | .returnDataSize | .coinbase | .timestamp | .number | .prevRandao | .gasLimit | .chainId
  | .selfBalance | .baseFee | .blobBaseFee | .gas => some (0, 1)
  | .balance | .calldataLoad | .extCodeSize | .extCodeHash | .blockHash | .blobHash | .codeLoad
  | .mload | .sload | .tload => some (1, 1)
  | .keccak256 => some (2, 1)
  | .mstore | .sstore | .tstore | .mstore8 => some (2, 0)
  | .calldataCopy | .codeCopy | .returnDataCopy | .mcopy => some (3, 0)
  | .extCodeCopy => some (4, 0)
  | .create | .addMod | .mulMod => some (3, 1)
  | .create2 => some (4, 1)
  | .call | .callCode => some (7, 1)
  | .staticCall | .delegateCall => some (6, 1)
  | .log k => if k ≤ 4 then some (k + 2, 0) else none
  | .msize => none

/-- A value of the machine IR's interpreter as one of H: an integer. -/
def ofSonatina : Sonatina.Val → Option Val
  | .int bits v => some (.int bits v)
  | .agg _ => none

/-- Run a computation of the model library on the state's world: it ends the run, or `k`
    continues from its result. -/
def liftFe {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes) :
    IRes :=
  match m.exec I st.world with
  | none => .diverge
  | some (.error e) => .exit e
  | some (.ok (a, w)) => k a { st with world := w }

/-- A message call of H: its input read from `ar` (`al` bytes), its output written at `rr`, the
    ranges already resolved (§3.4); the model library's call between, as `fe` builds it from
    `messageCore`. -/
def callH (I : ExecutionEnv) (st : State) (ar : Range) (al : Nat) (rr : Range) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) : IRes :=
  match st.readBytes ar al with
  | none => .ub
  | some input =>
    liftFe I st (fe input) fun (z, o) st =>
      .ok [.int 256 z.toNat] (st.writeBytes rr (o.extract 0 (retCount rl o)))

/-- An EVM operation of H on its operand values (§3.4, §3.6).  Each decides the failures it has
    besides memory before it resolves its ranges, in the model library's order (I3): `log`,
    `create` and `create2` under a static call, and `call` moving value under one, exit
    `static`; `return_data_copy` past the return data exits `oob`; a creation of more than
    49152 bytes of init code diverges, as `createWith` does.  The feed is consulted after the
    ranges (`messageCore`, `createCore`): an exhausted feed is the model's divergence, which a
    real feed never reaches. -/
def evmH (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) : IRes :=
  let w := st.word
  let uw := st.uword
  let some' {α : Type} (o : Option α) (k : α → IRes) : IRes := match o with
    | some a => k a
    | none => .ub
  if op.arity.map (·.1) != some args.length then
    .stuck "an EVM operation with the wrong number of operands"
  else if op.memFree then
    liftFe I st (op.run (args.map uw)) fun vals st =>
      match vals.mapM ofSonatina with
      | some vs => .ok vs st
      | none => .stuck "an aggregate result"
  else match op, args with
  | .mload, [a] => some' (st.range a 32) fun
      | .at b o => some' (st.load b o (.int 256)) fun v => .ok [v] st
      | .empty => .ub
  | .mstore, [a, v] => some' (st.range a 32) fun r => .ok [] (st.write r v.cells)
  | .mstore8, [p, v] => some' (st.range p 1) fun r =>
      .ok [] (st.writeBytes r ⟨#[UInt8.ofNat (w v)]⟩)
  | .keccak256, [p, l] => some' (st.range p (w l)) fun r => some' (st.readBytes r (w l)) fun bs =>
      .ok [.int 256 (fromByteArrayBigEndian (KEC bs) % 2 ^ 256)] st
  | .mcopy, [d, s, l] => some' (st.range d (w l)) fun rd => some' (st.range s (w l)) fun rs =>
      .ok [] (st.write rd ((st.cells rs (w l)).map MByte.init))
  | .log _, p :: l :: topics =>
      if I.perm = false then .exit .static
      else some' (st.range p (w l)) fun r => some' (st.readBytes r (w l)) fun bs =>
        liftFe I st (emit (topics.map uw).toArray bs) fun _ st => .ok [] st
  | .calldataCopy, [d, o, l] => some' (st.range d (w l)) fun r =>
      .ok [] (st.writeBytes r (I.calldata.readWithPadding (w o) (w l)))
  | .codeCopy, [d, o, l] => some' (st.range d (w l)) fun r =>
      .ok [] (st.writeBytes r (I.code.readWithPadding (w o) (w l)))
  | .extCodeCopy, [a, d, o, l] => some' (st.range d (w l)) fun r =>
      let code := st.world.accounts.get? (AccountAddress.ofUInt256 (uw a))
        |>.option ByteArray.empty (fun (acc : Account) => acc.code)
      .ok [] (st.writeBytes r (code.readWithPadding (w o) (w l)))
  | .returnDataCopy, [d, o, l] =>
      if w o + w l > st.world.returnData.size then .exit .oob
      else some' (st.range d (w l)) fun r =>
        .ok [] (st.writeBytes r (st.world.returnData.readWithPadding (w o) (w l)))
  | .create, [v, p, l] =>
      if I.perm = false then .exit .static
      else if w l > 49152 then .diverge
      else some' (st.range p (w l)) fun r => some' (st.readBytes r (w l)) fun bs =>
        liftFe I st (createCore none (uw v) bs) fun a st =>
          .ok [.int 256 a.toNat] st
  | .create2, [v, p, l, s] =>
      if I.perm = false then .exit .static
      else if w l > 49152 then .diverge
      else some' (st.range p (w l)) fun r => some' (st.readBytes r (w l)) fun bs =>
        liftFe I st (createCore (some (uw s).toByteArray) (uw v) bs) fun a st =>
          .ok [.int 256 a.toNat] st
  | .call, [g, a, v, ap, al, rp, rl] =>
    if I.perm = false ∧ uw v ≠ ⟨0⟩ then .exit .static
    else some' (st.range ap (w al)) fun ar => some' (st.range rp (w rl)) fun rr =>
      callH I st ar (w al) rr (uw rl) fun input => do
        let I ← read
        let t := AccountAddress.ofUInt256 (uw a)
        messageCore (uw g) I.codeOwner t t (uw v) (uw v) input I.perm
  | .staticCall, [g, a, ap, al, rp, rl] =>
    some' (st.range ap (w al)) fun ar => some' (st.range rp (w rl)) fun rr =>
      callH I st ar (w al) rr (uw rl) fun input => do
        let I ← read
        let t := AccountAddress.ofUInt256 (uw a)
        messageCore (uw g) I.codeOwner t t (⟨0⟩ : UInt256) (⟨0⟩ : UInt256) input false
  | .delegateCall, [g, a, ap, al, rp, rl] =>
    some' (st.range ap (w al)) fun ar => some' (st.range rp (w rl)) fun rr =>
      callH I st ar (w al) rr (uw rl) fun input => do
        let I ← read
        messageCore (uw g) I.source I.codeOwner (AccountAddress.ofUInt256 (uw a)) (⟨0⟩ : UInt256) I.weiValue
          input I.perm
  | .callCode, [g, a, v, ap, al, rp, rl] =>
    some' (st.range ap (w al)) fun ar => some' (st.range rp (w rl)) fun rr =>
      callH I st ar (w al) rr (uw rl) fun input => do
        let I ← read
        messageCore (uw g) I.codeOwner I.codeOwner (AccountAddress.ofUInt256 (uw a)) (uw v)
          (uw v) input I.perm
  | .msize, _ => .stuck "evm_msize is not in H (E4)"
  | _, _ => .stuck "an EVM operation with the wrong operands"

/-- The index a value is, if it is an integer that is not negative as a signed one of its width:
    `const.proj` takes no other (Sonatina's verifier: `const.proj index must be a non-negative
    immediate value`, where `1.i1` is negative, `true` being all ones).  The verifier asks for an
    immediate; H asks for the value only, so that the meaning of an instruction stays that of its
    operands' values, which every renaming of operands (`stepInst_mapOps`, SCCP, GVN) keeps: an
    instruction stuck on a variable and defined on the immediate it is folded to would not refine. -/
def Val.nonnegIdx : Val → Option Nat
  | .int bits n => if n < 2 ^ (bits - 1) then some n else none
  | _ => none

/-- Where a constant reference's path ends in its global's initializer. -/
inductive CPathRes where
  /-- The type and initializer at the path. -/
  | ok (ty : Ty) (init : GInit)
  /-- An array index at or past the array's length: `const.load` there is `ub`. -/
  | oob
  /-- The path or the initializer is not of the type: `const.load` there is stuck. -/
  | invalid
  deriving Repr, DecidableEq

/-- The type and initializer a path of struct-field and array-element indices leads to in an
    initializer `init` of type `ty` (Sonatina's `const.proj` and `const.index`).  An array index
    past the length is `oob`, whatever follows it. -/
def evalConstPath (structs : List (String × List Ty)) : Ty → GInit → List Nat → CPathRes
  | ty, init, [] => .ok ty init
  | .struct name, .struct fields, k :: rest =>
    match structs.lookup name with
    | some ftys =>
      match ftys[k]?, fields[k]? with
      | some fty, some finit => evalConstPath structs fty finit rest
      | _, _ => .invalid
    | none => .invalid
  | .array elem len, .array items, k :: rest =>
    if items.length != len then .invalid
    else if h : k < items.length then evalConstPath structs elem items[k] rest
    else .oob
  | _, _, _ :: _ => .invalid

/-- The value of an initializer of type `ty` (`const.load`): an integer leaf in the range of its
    type (`i1`: 0 or 1) as the integer of that width (a negative leaf wrapped to its two's
    complement), an array of exactly its length and a struct with one initializer per field, as the
    aggregates of their values; `none` for an initializer that is not of its type, within `fuel`
    levels of nesting. -/
def ginitToVal (structs : List (String × List Ty)) : Nat → Ty → GInit → Option Val
  | _, .int bits, .int n =>
    if widths.contains bits && intFits bits n then some (.int bits (wrap bits n)) else none
  | 0, _, _ => none
  | fuel + 1, .array elem len, .array items =>
    if items.length == len then .agg <$> items.mapM (ginitToVal structs fuel elem) else none
  | fuel + 1, .struct name, .struct fields => do
    let ftys ← structs.lookup name
    if ftys.length == fields.length then
      .agg <$> (ftys.zip fields).mapM fun (t, g) => ginitToVal structs fuel t g
    else none
  | _ + 1, _, _ => none

/-- The type `const.proj` reaches through the struct-field indices `ks` from `ty`: structs only
    (an array is indexed by `const.index`). -/
def constProjTy (structs : List (String × List Ty)) : Ty → List Nat → Option Ty
  | ty, [] => some ty
  | .struct name, k :: rest => do
    let ftys ← structs.lookup name
    let fty ← ftys[k]?
    constProjTy structs fty rest
  | _, _ :: _ => none

/-- Run an instruction other than `alloca`, `evm_malloc` and `call` (which the relation runs):
    the values it gives and the state after it, or how the run ends. -/
def stepInst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) : HInst → IRes
  | .base i =>
    let op (o : Operand) (k : Val → IRes) : IRes := match evalOp env o with
      | some v => if v.isScalar then k v else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    let opt (o : Option Val) : IRes := match o with
      | some v => .ok [v] st
      | none => .stuck "ill-typed operands"
    let w := st.word
    match i with
    | .bin bop a b => op a fun x => op b fun y => opt (binVal st bop x y)
    | .cmp cop a b => op a fun x => op b fun y =>
      if x.bits == y.bits then .ok [.int 1 (if cop.eval x.bits (w x) (w y) then 1 else 0)] st
      else .stuck "ill-typed operands"
    | .isZero a => op a fun x => .ok [.int 1 (if w x == 0 then 1 else 0)] st
    | .not a => op a fun x => .ok [.int x.bits (2 ^ x.bits - 1 - w x)] st
    | .neg a => op a fun x => .ok [.int x.bits (wrap x.bits (-(w x : Int)))] st
    | .clz a => op a fun x =>
      if I.header.fork = .Osaka then
        .ok [.int x.bits (if w x = 0 then x.bits else x.bits - 1 - (w x).log2)] st
      else .exit .trap
    | .ctz a => op a fun x =>
      if I.header.fork = .Osaka then
        .ok [.int x.bits (((List.range x.bits).find? (w x).testBit).getD x.bits)] st
      else .exit .trap
    | .ovf oop a b => op a fun x => op b fun y =>
      if x.bits == y.bits then
        let (r, f) := oop.eval x.bits (w x) (w y)
        let sum : Option Val := match oop with
          | .uaddo | .saddo => binVal st .add x y
          | .usubo | .ssubo => binVal st .sub x y
          | _ => some (.int x.bits r)
        match sum with
        | some s => .ok [s, .int 1 (if f then 1 else 0)] st
        | none => .stuck "ill-typed operands"
      else .stuck "ill-typed operands"
    | .sat sop a b ty => op a fun x => op b fun y =>
      if ty matches .int _ && Ty.value ty then
        .ok [.int 256 (sop.eval ty.bits (w x) (w y))] st
      else .stuck "a saturating operation at a type that is not an integer"
    | .cast cop a ty => op a fun x => opt (castVal st cop x ty)
    | .select cnd a b => op cnd fun x => op a fun va => op b fun vb =>
      .ok [if w x != 0 then va else vb] st
    | .evm eop args => match args.mapM (evalOp env) with
      | some vs =>
        if vs.all Val.isScalar then evmH I st eop vs
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | .mload a ty => op a fun x =>
      if Ty.value ty then match st.range x 32 with
        | some (.at b o) => match st.load b o ty with
          | some v => .ok [v] st
          | none => .ub
        | _ => .ub
      else if Ty.hType c.structs sizeFuel ty then match sizeOf c.structs sizeFuel ty with
        | some n => match st.range x n with
          | some (.at b o) => match st.loadTy c.structs b sizeFuel o ty with
            | some (v, _) => .ok [v] st
            | none => .ub
          | some .empty => match Val.zeroOf c.structs sizeFuel ty with
            | some z => .ok [z] st
            | none => .stuck "a load of a type with no value"
          | none => .ub
        | none => .stuck "a load of a type with no size"
      else .stuck "a load of a type that is not a value"
    | .mstore a v ty => op a fun x => match evalOp env v with
      | some y =>
        if Ty.value ty && y.fits ty then match st.range x 32 with
          | some r => .ok [] (st.write r y.cells)
          | none => .ub
        else if !Ty.value ty && Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty then
          match sizeOf c.structs sizeFuel ty with
          | some n => match st.range x n with
            | some r => .ok [] (st.write r y.cells)
            | none => .ub
          | none => .stuck "a store of a type with no size"
        else .stuck "a store of a type that is not a value, or of a value not of its type"
      | none => .stuck "an operand with no value"
    | .memzero d l => op d fun x => op l fun n => match st.range x (w n) with
      | some r => .ok [] (st.writeBytes r ⟨Array.replicate (w n) 0⟩)
      | none => .ub
    | .symAddr s => match c.symbol s with
      | some (offset, _) => .ok [.int 256 offset] st
      | none => .stuck "a symbol the section does not have"
    | .symSize s => match c.symbol s with
      | some (_, size) => .ok [.int 256 size] st
      | none => .stuck "a symbol the section does not have"
    | .blackBox a => op a fun x => .ok [x] st
    | .keccakWords ws => match ws.mapM (evalOp env) with
      | some vs =>
        if vs.all Val.isScalar then .ok [.int 256 (keccakOfWords (vs.map st.uword)).toNat] st
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | .funcPtr _ => .stuck "get_function_ptr is not in H"
    | .malloc _ | .alloca _ | .call _ _ => .stuck "an allocation or call outside the relation"
    | .insertValue .. | .extractValue .. => .stuck "an aggregate"
  | .gep baseTy base idxs =>
    match evalOp env base, idxs.mapM (evalOp env) with
    | some b, some is =>
      if b.isScalar && is.all Val.isScalar then
        match gepOffset c.structs st.word baseTy is, baseTy with
        | some off, .ptr _ => match b with
          | .ptr blk o => .ok [.ptr blk ((o + off) % 2 ^ 256)] st
          | .int _ n => .ok [.int 256 ((n + off) % 2 ^ 256)] st
          | .agg _ | .cref .. => .stuck "an aggregate operand of a scalar instruction"
        | _, _ => .stuck "a gep H does not define"
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .mloadBytes a l =>
    match evalOp env a, evalOp env l with
    | some x, some n =>
      if x.isScalar && n.isScalar then
        let len := st.word n
        if len > 32 then .ub
        else if len = 0 then .ok [.int 256 0] st
        else match st.range x len with
          | some r => match st.readBytes r len with
            | some bs => .ok [.int 256 (fromByteArrayBigEndian bs)] st
            | none => .ub
          | none => .ub
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .truncNuw a ty =>
    match evalOp env a with
    | some x =>
      if x.isScalar then
        if !(ty matches .int _ && Ty.value ty) then .stuck "trunc_nuw to a type that is not an integer"
        else if x.isPtr = true ∧ ty.bits < 256 then .ub
        else if st.word x < 2 ^ ty.bits then .ok [.int ty.bits (st.word x)] st else .ub
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .aggMake ty args =>
    match args.mapM (evalAggArg c env) with
    | some vals =>
      if Ty.hType c.structs sizeFuel ty && Val.fitsIn c.structs (.agg vals) ty then
        .ok [.agg vals] st
      else if !Ty.hType c.structs sizeFuel ty && Ty.vType c.structs sizeFuel ty &&
          Val.fitsIn c.structs (.agg vals) ty then .ok [.agg vals] st
      else .stuck "agg.make of a type that is not an aggregate type of H, or of fields that do not fit it"
    | none => .stuck "an operand with no value"
  | .extractConst agg k =>
    match evalOp env agg with
    | some (.agg fs) => match fs[k]? with
      | some v => .ok [v] st
      | none => .stuck "an extract_value index out of bounds"
    | some _ => .stuck "extract_value of a scalar"
    | none => .stuck "an operand with no value"
  | .enumMake name variant args =>
    match args.mapM (evalAggArg c env) with
    | some vals =>
      match enumTagBits c.structs name with
      | some tb =>
        let v := Val.agg [.int tb variant, .agg vals]
        if v.fitsIn c.structs (.enum name) then .ok [v] st
        else .stuck "enum.make of a variant the enum does not have, or of fields that do not fit it"
      | none => .stuck "enum.make of a type that is no enum"
    | none => .stuck "an operand with no value"
  | .enumTag a =>
    match evalOp env a with
    | some v => match v.enumParts with
      | some (bits, t, _) => .ok [.int bits t] st
      | none => .stuck "enum.tag of a value that is no enum"
    | none => .stuck "an operand with no value"
  | .enumIsVariant a variant =>
    match evalOp env a with
    | some v => match v.enumParts with
      | some (_, t, _) => .ok [.int 1 (if t == variant then 1 else 0)] st
      | none => .stuck "enum.is_variant of a value that is no enum"
    | none => .stuck "an operand with no value"
  | .enumAssertVariant a variant =>
    match evalOp env a with
    | some v => match v.enumParts with
      | some (_, t, _) => if t == variant then .ok [] st else .ub
      | none => .stuck "enum.assert_variant of a value that is no enum"
    | none => .stuck "an operand with no value"
  | .enumExtract a variant idx =>
    match evalOp env a with
    | some v => match v.enumParts with
      | some (_, t, fs) =>
        if t == variant then match fs[idx]? with
          | some x => .ok [x] st
          | none => .stuck "an enum.extract index out of bounds"
        else .ub
      | none => .stuck "enum.extract of a value that is no enum"
    | none => .stuck "an operand with no value"
  | .enumGetTag name obj =>
    match enumEntry c.structs name with
    | some (tb, vs) => match evalOp env obj with
      | some x =>
        if x.isScalar then match st.enumTagAt tb vs.length x with
          | some t => .ok [.int tb t] st
          | none => .ub
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | none => .stuck "enum.get_tag of a type that is no enum"
  | .enumAssertVariantRef name obj variant =>
    match enumEntry c.structs name with
    | some (tb, vs) => match evalOp env obj with
      | some x =>
        if x.isScalar then match st.enumTagAt tb vs.length x with
          | some t => if t == variant then .ok [x] st else .ub
          | none => .ub
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | none => .stuck "enum.assert_variant_ref of a type that is no enum"
  | .enumProj name obj variant idx =>
    match enumFieldOffset c.structs (sizeOf c.structs sizeFuel) name variant idx with
    | some off => match evalOp env obj with
      | some (.ptr blk o) => .ok [.ptr blk ((o + off) % 2 ^ 256)] st
      | some (.int _ n) => .ok [.int 256 ((n + off) % 2 ^ 256)] st
      | some (.agg _) | some (.cref ..) => .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | none => .stuck "an enum.proj H does not define"
  | .divOvf dop a b =>
    match evalOp env a with
    | some x =>
      if x.isScalar then match evalOp env b with
        | some y =>
          if y.isScalar then
            if x.bits == y.bits then
              let (r, f) := dop.eval x.bits (st.word x) (st.word y)
              .ok [.int x.bits r, .int 1 (if f then 1 else 0)] st
            else .stuck "ill-typed operands"
          else .stuck "an aggregate operand of a scalar instruction"
        | none => .stuck "an operand with no value"
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .bswap a =>
    match evalOp env a with
    | some x =>
      if x.isScalar then .ok [.int x.bits (bswapNat x.bits (st.word x))] st
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .objAlloc _ => .stuck "an allocation outside the relation"
  | .objProj baseTy base idxs =>
    match evalOp env base, idxs.mapM (evalOp env) with
    | some b, some is =>
      if b.isScalar && is.all Val.isScalar then
        match gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) with
        | some off => match b with
          | .ptr blk o => .ok [.ptr blk ((o + off) % 2 ^ 256)] st
          | .int _ n => .ok [.int 256 ((n + off) % 2 ^ 256)] st
          | .agg _ | .cref .. => .stuck "an aggregate operand of a scalar instruction"
        | none => .stuck "an obj.proj H does not define"
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .objIndex baseTy base idx =>
    match evalOp env base, evalOp env idx with
    | some b, some i =>
      if b.isScalar && i.isScalar then
        match baseTy, gepOffset c.structs st.word (.ptr baseTy) [.int 256 0, i] with
        | .array _ len, some off => match b with
          | .ptr blk o =>
            if st.word i < len then .ok [.ptr blk ((o + off) % 2 ^ 256)] st
            else .ok [.int 256 ((st.word b + off) % 2 ^ 256)] st
          | .int _ n => .ok [.int 256 ((n + off) % 2 ^ 256)] st
          | .agg _ | .cref .. => .stuck "an aggregate operand of a scalar instruction"
        | _, _ => .stuck "an obj.index H does not define"
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .objLoad ty obj =>
    match evalOp env obj with
    | some x =>
      if x.isScalar then
        if Ty.hType c.structs sizeFuel ty then match sizeOf c.structs sizeFuel ty with
          | some n => match st.range x n with
            | some (.at b o) =>
              if (st.cellsAt b o n).all MByte.written then
                match st.loadTy c.structs b sizeFuel o ty with
                | some (v, _) => .ok [v] st
                | none => .ub
              else .ub
            | some .empty => match Val.zeroOf c.structs sizeFuel ty with
              | some z => .ok [z] st
              | none => .stuck "a load of a type with no value"
            | none => .ub
          | none => .stuck "a load of a type with no size"
        else if Ty.vType c.structs sizeFuel ty then match sizeOf c.structs sizeFuel ty with
          | some n => match st.range x n with
            | some (.at b o) => match st.loadV c.structs b sizeFuel o ty with
              | some (v, _) => .ok [v] st
              | none => .ub
            | some .empty => .stuck "a load of a type that holds an enum and spans no cell"
            | none => .ub
          | none => .stuck "a load of a type with no size"
        else .stuck "a load of a type that is not a value"
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .objMaterializeStack _ obj =>
    match evalOp env obj with
    | some (.ptr b o) => .ok [.ptr b o] st
    | some (.int _ _) => .ub
    | some (.agg _) | some (.cref ..) => .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .objStore ty obj val =>
    match evalOp env obj with
    | some x =>
      if x.isScalar then match evalOp env val with
        | some y =>
          if Ty.hType c.structs sizeFuel ty && y.fitsIn c.structs ty then
            match sizeOf c.structs sizeFuel ty with
            | some n => match st.range x n with
              | some r => .ok [] (st.write r y.cells)
              | none => .ub
            | none => .stuck "a store of a type with no size"
          else .stuck "a store of a type that is not a value, or of a value not of its type"
        | none => .stuck "an operand with no value"
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"

  | .objStoreV ty obj val =>
    match evalOp env obj with
    | some x =>
      if x.isScalar then match evalOp env val with
        | some y =>
          if !Ty.hType c.structs sizeFuel ty && Ty.vType c.structs sizeFuel ty &&
              y.fitsIn c.structs ty then
            match sizeOf c.structs sizeFuel ty with
            | some n => match st.range x n with
              | some r => match Val.cellsOf c.structs sizeFuel ty y with
                | some cs => .ok [] (st.write r cs)
                | none => .stuck "a store of a value that has no cells at its type"
              | none => .ub
            | none => .stuck "a store of a type with no size"
          else .stuck "a store at a type that holds no enum, or of a value not of its type"
        | none => .stuck "an operand with no value"
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .constRef ty g =>
    match c.global? g with
    | some gl =>
      if gl.ty != ty then .stuck "const.ref declared at a type other than the global's"
      else if Ty.constData c.structs sizeFuel ty then .ok [.cref ty g []] st
      else .stuck "const.ref of a type that is not constant data"
    | none => .stuck "const.ref of an unknown global"
  | .constProj baseTy base idxs =>
    match evalOp env base, idxs.mapM (evalOp env) with
    | some (.cref vty g path), some is =>
      match is.mapM Val.nonnegIdx with
      | none => .stuck "const.proj with an index that is not a non-negative integer"
      | some ks =>
        if ks.isEmpty then .stuck "const.proj with no index"
        else if vty != baseTy then .stuck "const.proj of a reference to another type"
        else match constProjTy c.structs baseTy ks with
          | some fty => .ok [.cref fty g (path ++ ks)] st
          | none => .stuck "const.proj out of the fields of a struct"
    | _, _ => .stuck "const.proj on a non-constant-reference or an operand with no value"
  | .constIndex baseTy base idx =>
    match evalOp env base, evalOp env idx with
    | some (.cref vty g path), some i =>
      if !i.isScalar then .stuck "an aggregate or constant reference index of const.index"
      else if vty != baseTy then .stuck "const.index of a reference to another type"
      else match baseTy with
        | .array elem _ => .ok [.cref elem g (path ++ [st.word i])] st
        | _ => .stuck "const.index of a type that is not an array"
    | _, _ => .stuck "const.index on a non-constant-reference or an operand with no value"
  | .constLoad ty ref =>
    match evalOp env ref with
    | some (.cref vty g path) =>
      if vty != ty then .stuck "const.load at a type other than the reference's"
      else if !Ty.constData c.structs sizeFuel ty then .stuck "const.load of a type that is not constant data"
      else match c.global? g with
        | some gl =>
          match evalConstPath c.structs gl.ty gl.init path with
          | .oob => .ub
          | .invalid => .stuck "const.load where the path and the initializer disagree"
          | .ok leafTy leafInit =>
            if leafTy == ty then
              match ginitToVal c.structs sizeFuel leafTy leafInit with
              | some v => .ok [v] st
              | none => .stuck "const.load of an initializer that does not fit its type"
            else .stuck "const.load at a type other than the one the reference reaches"
        | none => .stuck "const.load of an unknown global"
    | _ => .stuck "const.load on a non-constant-reference or an operand with no value"

/-- `trunc_nuw` of a scalar to an integer value type: `ub` for a pointer at a narrow type (U2c; a
    pointer is no narrow integer, whatever address its block has), else the word at the type if it
    fits, `ub` if it does not. -/
theorem stepInst_truncNuw {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State} {a : Operand}
    {n : Nat} {x : Val} (hx : evalOp env a = some x) (hsc : x.isScalar = true)
    (hv : Ty.value (.int n) = true) :
    stepInst c I env st (.truncNuw a (.int n)) =
      if x.isPtr = true ∧ n < 256 then .ub
      else if st.word x < 2 ^ n then .ok [.int n (st.word x)] st else .ub := by
  simp [stepInst, hx, hsc, hv, Ty.bits]
  rfl

/-- How a terminator ends a block. -/
inductive TRes where
  | goto (dest : Nat)
  | ret (vals : List Val)
  | halt (o : Outcome)
  | stuck (why : String)
  /-- The model library's run does not terminate. -/
  | diverge

/-- The revert data of `evm_revert_word sel word` (decision 9.2), from the operands' words:
    `be4(sel) ++ be32(word)`, the low four bytes of the selector's big-endian word and the 32
    bytes of `word`'s, as the EVM's `MSTORE` lays a word out (`UInt256.toByteArray`).  Each
    operand is read as the value operands of the other EVM operations are (`State.word`, the
    `evm_sstore` value, a log topic): an integer's value, a pointer's address word.  For a
    selector of type `i32` the low four bytes are its value; of an `i256` (the width EVM
    legalization gives it; `wfH`'s `operandType` admits both) they are its value modulo
    `2 ^ 32`, which is what machine lowering keeps (`(sel & 0xffffffff) << 224`, or
    `shl 224 sel`). -/
def revertWordData (sel word : Nat) : ByteArray :=
  (UInt256.ofNat sel).toByteArray.extract 28 32 ++ (UInt256.ofNat word).toByteArray

/-- The word of a scalar value; an aggregate has none. -/
def scalarWord (w : Val → Nat) (v : Val) : Option Nat := if v.isScalar then some (w v) else none

/-- A case of a `br_table`: its key's word (none if it has no value, or is an aggregate) and its
    target. -/
def caseEval (w : Val → Nat) (env : HEnv) : Operand × Nat → Option (Nat × Nat)
  | (o, b) => ((evalOp env o).bind (scalarWord w)).map (·, b)

/-- Run a terminator (§3.6).  A terminator other than `ret` is stuck on an aggregate operand: a branch
    condition or scrutinee, a memory range, a selector.  `ret` returns aggregates as it returns
    scalars; the caller types what it gets (`bindVals`, see the header). -/
def stepTerm (I : ExecutionEnv) (env : HEnv) (st : State) : HTerm → TRes
  | .base t =>
    let w := st.word
    let data (a l : Operand) (k : ByteArray → TRes) : TRes :=
      match evalOp env a, evalOp env l with
      | some x, some n =>
        if x.isScalar && n.isScalar then match st.range x (w n) with
          | some r => match st.readBytes r (w n) with
            | some bs => k bs
            | none => .halt .ub
          | none => .halt .ub
        else .stuck "an aggregate operand of a scalar instruction"
      | _, _ => .stuck "an operand with no value"
    match t with
    | .jump d => .goto d
    | .br c nz z => match evalOp env c with
      | some x =>
        if x.isScalar then .goto (if w x != 0 then nz else z)
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
    | .brTable s d cases =>
      match evalOp env s, cases.mapM (caseEval w env) with
      | some x, some vals =>
        if x.isScalar then match (vals.find? (·.1 == w x)).map (·.2) <|> d with
          | some dest => .goto dest
          | none => .halt .ub
        else .stuck "an aggregate operand of a scalar instruction"
      | _, _ => .stuck "an operand with no value"
    | .ret vs => match vs.mapM (evalOp env) with
      | some vals => .ret vals
      | none => .stuck "an operand with no value"
    | .evmReturn a l => data a l fun d => .halt (.ends (.error (.stop d st.world)))
    | .evmRevert a l => data a l fun d => .halt (.ends (.error (.revert d)))
    | .evmStop => .halt (.ends (.error (.stop .empty st.world)))
    | .evmInvalid | .unreachable => .halt (.ends (.error .trap))
    | .evmSelfDestruct a => match evalOp env a with
      | some x =>
        if x.isScalar then match (Fe.EVM.selfdestruct (st.uword x)).exec I st.world with
          | some (.error e) => .halt (.ends (.error e))
          | some (.ok (e, _)) => nomatch e
          | none => .diverge
        else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value"
  | .returnCode o l => match evalOp env o, evalOp env l with
    | some x, some n =>
      if x.isScalar && n.isScalar then
        .halt (.ends (.error (.stop (I.code.readWithPadding (st.word x) (st.word n)) st.world)))
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .revertWord s w => match evalOp env s, evalOp env w with
    | some x, some y =>
      if x.isScalar && y.isScalar then
        .halt (.ends (.error (.revert (revertWordData (st.word x) (st.word y)))))
      else .stuck "an aggregate operand of a scalar instruction"
    | _, _ => .stuck "an operand with no value"
  | .returnWord w => match evalOp env w with
    | some x =>
      if x.isScalar then .halt (.ends (.error (.stop (wordBytes (st.word x)) st.world)))
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"
  | .revertBareWord w => match evalOp env w with
    | some x =>
      if x.isScalar then .halt (.ends (.error (.revert (wordBytes (st.word x)))))
      else .stuck "an aggregate operand of a scalar instruction"
    | none => .stuck "an operand with no value"

end Fe.Sonatina.H
