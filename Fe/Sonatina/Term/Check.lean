import Fe.Sonatina.Check

/-!
# A gas bound for bytecode, computed on the bytes

`Term.check lim code nodes = some G` says: on every call whose calldata and code sizes are within `lim`, a run of
`code` that starts with at least `G` gas is neither out of gas nor out of stack (`check_sound`, `Term/Sound.lean`).
Nothing here looks at the IR, a pass or the Fe program.

The checker runs the bytes on abstract words: an interval of naturals (`Iv`) for each stack entry and for each word it
knows in memory (`AState`).  The stack has its exact height, so return addresses are constants on it and an internal
call is followed to its callee and back, one copy of the callee for each place it returns to.

`nodes` is the certificate, from an untrusted finder (`Term/Find.lean`): abstract states at block starts, each with the
gas that suffices from there.  `checkNode` runs one block from a node: its cost bound, plus the gas of each successor's
node, must be within the node's gas.  Every instruction that goes on costs at least 1, so no table of finite numbers
passes for a cycle of nodes: a loop is accepted only if it unrolls into finitely many different nodes.

Memory expansion is paid once, not step by step: `lim.words` bounds the active memory of the whole run, and the bound
includes `memCost lim.words`.

What it refuses: an instruction outside `exec` (every `CALL` and `CREATE` among them), a jump to an address that is not
a constant, a memory access or copy whose offset and size are not bounded by `lim.words`, a stack that may pass 1024
words, and loops whose trip count is not a constant.  `GAS` is accepted: the word it pushes is unknown, and the bound
holds whatever it is.
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe.Sonatina.Check

/-- An interval of words, as naturals, both ends in it. -/
structure Iv where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Every word. -/
def Iv.top : Iv := ⟨0, 115792089237316195423570985008687907853269984665640564039457584007913129639935⟩

/-- One word. -/
def Iv.const (n : Nat) : Iv := ⟨n, n⟩

/-- 0 or 1. -/
def Iv.bool : Iv := ⟨0, 1⟩

def Iv.isConst (a : Iv) : Bool := a.lo == a.hi

/-- Every word of `a` is one of `b`. -/
def Iv.le (a b : Iv) : Bool := b.lo.ble a.lo && a.hi.ble b.hi

/-- What the bound assumes of a call, and the cap on its active memory. -/
structure Limits where
  /-- The calldata has at most this many bytes. -/
  calldata : Nat
  /-- The running code, the bytes checked and whatever follows them, has at most this many bytes. -/
  code : Nat
  /-- The running code has at least this many bytes: at most the size of the bytes checked, which `check` tests. -/
  codeLo : Nat
  /-- The run never has more active memory words; checked, not assumed. -/
  words : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An abstract state: the offset of the next instruction, the stack, top first, and the words known in memory, each
    with its byte address. -/
structure AState where
  pc : Nat
  stack : List Iv
  mem : List (Nat × Iv)
  deriving DecidableEq, Repr, Inhabited

/-- Why the checker refuses. -/
inductive Reason where
  /-- An offset with no instruction. -/
  | offCode
  /-- An instruction `exec` does not follow. -/
  | opcode (byte : Nat)
  /-- An instruction with too few operands. -/
  | underflow
  /-- The stack may pass 1024 words. -/
  | overflow
  /-- A jump to an address that is not a constant. -/
  | jump
  /-- A memory access or copy not within `lim.words`. -/
  | memory
  /-- A successor the certificate's node does not cover. -/
  | node
  /-- A block longer than the code. -/
  | fuel
  deriving DecidableEq, Repr, Inhabited

/-! ## Words -/

/-- The value of an operation on constants. -/
def absConst (op : Operation) (as : List Iv) : Option Iv :=
  if as.all Iv.isConst then (evalOp op (as.map fun a => UInt256.ofNat a.lo)).map fun w => .const w.toNat else none

/-- The value of an operation from its operands' intervals, top first, where they need not be constants. -/
def absRange (lim : Limits) (op : Operation) (as : List Iv) : Iv :=
  match op, as with
  | .ADD, [a, b] =>
    if a.hi + b.hi < UInt256.size then ⟨a.lo + b.lo, a.hi + b.hi⟩
    else if UInt256.size ≤ a.lo + b.lo then ⟨a.lo + b.lo - UInt256.size, a.hi + b.hi - UInt256.size⟩
    else .top
  | .SUB, [a, b] =>
    if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩
    else if a.hi < b.lo then ⟨a.lo + UInt256.size - b.hi, a.hi + UInt256.size - b.lo⟩
    else .top
  | .MUL, [a, b] => if a.hi * b.hi < UInt256.size then ⟨a.lo * b.lo, a.hi * b.hi⟩ else .top
  | .DIV, [a, b] => if 0 < b.lo then ⟨a.lo / b.hi, a.hi / b.lo⟩ else ⟨0, a.hi⟩
  | .MOD, [a, b] => ⟨0, min a.hi (b.hi - 1)⟩
  | .AND, [a, b] => ⟨0, min a.hi b.hi⟩
  | .LT, [a, b] => if a.hi < b.lo then .const 1 else if b.hi ≤ a.lo then .const 0 else .bool
  | .GT, [a, b] => if b.hi < a.lo then .const 1 else if a.hi ≤ b.lo then .const 0 else .bool
  | .EQ, [a, b] => if a.hi < b.lo then .const 0 else if b.hi < a.lo then .const 0 else .bool
  | .ISZERO, [a] => if 0 < a.lo then .const 0 else .bool
  | .SLT, [_, _] | .SGT, [_, _] => .bool
  | .SHL, [a, b] =>
    if a.isConst && a.lo < 256 && b.hi <<< a.lo < UInt256.size then ⟨b.lo <<< a.lo, b.hi <<< a.lo⟩ else .top
  | .SHR, [a, b] => if a.isConst then ⟨b.lo >>> a.lo, b.hi >>> a.lo⟩ else ⟨0, b.hi⟩
  | .CALLDATASIZE, [] => ⟨0, lim.calldata⟩
  | _, _ => .top

/-- The value of a pure operation. -/
def absOp (lim : Limits) (op : Operation) (as : List Iv) : Iv := (absConst op as).getD (absRange lim op as)

/-! ## Instructions -/

/-- The operands of a pure opcode and a bound on its cost. -/
def pureInfo : Operation → Option (Nat × Nat)
  | .ADD | .SUB | .LT | .GT | .SLT | .SGT | .EQ | .AND | .OR | .XOR | .BYTE | .SHL | .SHR | .SAR => some (2, 3)
  | .MUL | .DIV | .SDIV | .MOD | .SMOD | .SIGNEXTEND => some (2, 5)
  | .EXP => some (2, 1610)
  | .ADDMOD | .MULMOD => some (3, 8)
  | .ISZERO | .NOT | .CALLDATALOAD => some (1, 3)
  | .ADDRESS | .ORIGIN | .CALLER | .CALLVALUE | .CALLDATASIZE | .CHAINID | .TIMESTAMP | .NUMBER | .GASLIMIT
  | .BASEFEE | .COINBASE | .PREVRANDAO => some (0, 2)
  | _ => none

/-- The operands of an opcode whose result is taken as unknown, and a bound on its cost: the opcodes that read the
    state, the gas or the block. -/
def readInfo : Operation → Option (Nat × Nat)
  | .GASPRICE | .RETURNDATASIZE | .BLOBBASEFEE | .PC | .MSIZE | .GAS => some (0, 2)
  | .SELFBALANCE => some (0, 5)
  | .BALANCE | .EXTCODESIZE | .EXTCODEHASH => some (1, 2600)
  | .BLOBHASH => some (1, 3)
  | .BLOCKHASH => some (1, 20)
  | .CLZ => some (1, 5)
  | .SLOAD => some (1, 2100)
  | .TLOAD => some (1, 100)
  | _ => none

/-- The topics of a `LOG`. -/
def logTopics : Operation → Option Nat
  | .LOG0 => some 0 | .LOG1 => some 1 | .LOG2 => some 2 | .LOG3 => some 3 | .LOG4 => some 4
  | _ => none

/-- The bytes `[off, off + size)` are within the cap on active memory. -/
def within (lim : Limits) (off size : Iv) : Bool := size.hi == 0 || (off.hi + size.hi).ble (32 * lim.words)

/-- The words known after a write to `[off, off + size)`. -/
def forget (off size : Iv) (mem : List (Nat × Iv)) : List (Nat × Iv) :=
  if size.hi == 0 then mem else mem.filter fun p => (p.1 + 32).ble off.lo || (off.hi + size.hi).ble p.1

/-- The words known after `MSTORE` of `v` at `off`. -/
def store (off v : Iv) (mem : List (Nat × Iv)) : List (Nat × Iv) :=
  if off.isConst then (off.lo, v) :: forget off (.const 32) mem else forget off (.const 32) mem

/-- What `MLOAD` at `off` pushes. -/
def load (off : Iv) (mem : List (Nat × Iv)) : Iv :=
  if off.isConst then ((mem.find? fun p => p.1 == off.lo).map (·.2)).getD .top else .top

/-- A bound on the words of `size` bytes. -/
def sizeWords (size : Iv) : Nat := (size.hi + 31) / 32

/-- Where an instruction goes: the run ends, it goes on to the next instruction, or it jumps to one of some states. -/
inductive Out where
  | halt
  | next (s : AState)
  | jump (ts : List AState)
  deriving Repr, Inhabited

/-- An instruction that is neither pure, a read nor a `LOG`: see `exec`. -/
def execRest (lim : Limits) (op : Operation) (arg : Option Nat) (nx : Nat) (s : AState) :
    Except Reason (Nat × Out) :=
  match op with
  | .Push _ => match arg with
    | some v => .ok (3, .next ⟨nx, .const v :: s.stack, s.mem⟩)
    | none => .error (.opcode 0x5f)
  | .Dup d => match dupN (.Dup d) with
    | some n => match s.stack[n - 1]? with
      | some a => .ok (3, .next ⟨nx, a :: s.stack, s.mem⟩)
      | none => .error .underflow
    | none => .error .underflow
  | .Exchange x => match swapN (.Exchange x) with
    | some n => match s.stack[0]?, s.stack[n]? with
      | some a, some e => .ok (3, .next ⟨nx, (s.stack.set 0 e).set n a, s.mem⟩)
      | _, _ => .error .underflow
    | none => .error .underflow
  | .POP => match s.stack with
    | _ :: t => .ok (2, .next ⟨nx, t, s.mem⟩)
    | _ => .error .underflow
  | .JUMPDEST => .ok (1, .next ⟨nx, s.stack, s.mem⟩)
  | .JUMP => match s.stack with
    | a :: t => if a.isConst then .ok (8, .jump [⟨a.lo, t, s.mem⟩]) else .error .jump
    | _ => .error .underflow
  | .JUMPI => match s.stack with
    | a :: b :: t =>
      if b.hi == 0 then .ok (10, .jump [⟨nx, t, s.mem⟩])
      else if a.isConst then
        if b.lo == 0 then .ok (10, .jump [⟨a.lo, t, s.mem⟩, ⟨nx, t, s.mem⟩]) else .ok (10, .jump [⟨a.lo, t, s.mem⟩])
      else .error .jump
    | _ => .error .underflow
  | .MLOAD => match s.stack with
    | a :: t =>
      if within lim a (.const 32) then .ok (3, .next ⟨nx, load a s.mem :: t, s.mem⟩) else .error .memory
    | _ => .error .underflow
  | .MSTORE => match s.stack with
    | a :: b :: t =>
      if within lim a (.const 32) then .ok (3, .next ⟨nx, t, store a b s.mem⟩) else .error .memory
    | _ => .error .underflow
  | .MSTORE8 => match s.stack with
    | a :: _ :: t =>
      if within lim a (.const 1) then .ok (3, .next ⟨nx, t, forget a (.const 1) s.mem⟩) else .error .memory
    | _ => .error .underflow
  | .KECCAK256 => match s.stack with
    | a :: b :: t =>
      if within lim a b then .ok (30 + 6 * sizeWords b, .next ⟨nx, .top :: t, s.mem⟩) else .error .memory
    | _ => .error .underflow
  | .CALLDATACOPY | .CODECOPY | .RETURNDATACOPY => match s.stack with
    | a :: _ :: c :: t =>
      if within lim a c then .ok (3 + 3 * sizeWords c, .next ⟨nx, t, forget a c s.mem⟩) else .error .memory
    | _ => .error .underflow
  | .MCOPY => match s.stack with
    | a :: b :: c :: t =>
      if within lim a c && within lim b c then .ok (3 + 3 * sizeWords c, .next ⟨nx, t, forget a c s.mem⟩)
      else .error .memory
    | _ => .error .underflow
  | .SSTORE => match s.stack with
    | _ :: _ :: t => .ok (22100, .next ⟨nx, t, s.mem⟩)
    | _ => .error .underflow
  | .TSTORE => match s.stack with
    | _ :: _ :: t => .ok (100, .next ⟨nx, t, s.mem⟩)
    | _ => .error .underflow
  | .CODESIZE => .ok (2, .next ⟨nx, ⟨lim.codeLo, lim.code⟩ :: s.stack, s.mem⟩)
  | .STOP | .INVALID => .ok (0, .halt)
  | .RETURN | .REVERT => match s.stack with
    | a :: b :: _ => if within lim a b then .ok (0, .halt) else .error .memory
    | _ => .error .underflow
  | op => .error (.opcode (serializeInstr op).toNat)

/-- One instruction at `s`, its immediate `arg`, the next one at `nx`: a bound on its cost, memory expansion aside, and
    where it goes.  A run that ends with an error of its own (an invalid jump, a write in a static call, `INVALID`) has
    ended, so only the successors matter. -/
def exec (lim : Limits) (op : Operation) (arg : Option Nat) (nx : Nat) (s : AState) : Except Reason (Nat × Out) :=
  match pureInfo op with
  | some (n, c) =>
    if s.stack.length < n then .error .underflow
    else .ok (c, .next ⟨nx, absOp lim op (s.stack.take n) :: s.stack.drop n, s.mem⟩)
  | none => match readInfo op with
  | some (n, c) =>
    if s.stack.length < n then .error .underflow
    else .ok (c, .next ⟨nx, .top :: s.stack.drop n, s.mem⟩)
  | none => match logTopics op with
  | some n => match s.stack with
    | a :: b :: t =>
      if t.length < n then .error .underflow
      else if within lim a b then .ok (375 * (n + 1) + 8 * b.hi, .next ⟨nx, t.drop n, s.mem⟩)
      else .error .memory
    | _ => .error .underflow
  | none => execRest lim op arg nx s

/-! ## The certificate -/

/-- A block start of the certificate: its state, the gas that suffices from it, memory expansion aside, and the indices
    of the nodes its successors go to, in the order `exec` lists them. -/
structure Node where
  st : AState
  gas : Nat
  next : List Nat
  deriving DecidableEq, Repr, Inhabited

def stackLe : List Iv → List Iv → Bool
  | [], [] => true
  | a :: as, b :: bs => a.le b && stackLe as bs
  | _, _ => false

/-- Every run at `s` is at `t`: the same offset and height, each word within, and `t` knows no word `s` does not. -/
def AState.le (s t : AState) : Bool :=
  s.pc == t.pc && stackLe s.stack t.stack && t.mem.all fun q => s.mem.any fun p => p.1 == q.1 && p.2.le q.2

/-- The gas that suffices at each of the states `ts`, the `i`-th covered by the node `hs[i]`. -/
def enter (cert : PcTree Node) : List Nat → List AState → Except Reason Nat
  | _, [] => .ok 0
  | [], _ :: _ => .error .node
  | h :: hs, t :: ts => match cert.find h with
    | none => .error .node
    | some n =>
      if t.le n.st then
        match enter cert hs ts with
        | .ok g => .ok (max n.gas g)
        | .error e => .error e
      else .error .node

/-- The gas that suffices from `s` to the end of its block and from there by the nodes `hs`, memory expansion aside.  A
    block ends at a halt, at a jump and before a `JUMPDEST` that is not its first instruction. -/
def walk (lim : Limits) (code : ByteArray) (tree : PcTree (Operation × Option Nat × Nat)) (cert : PcTree Node) :
    Nat → Bool → List Nat → AState → Except Reason Nat
  | 0, _, _, _ => .error .fuel
  | fuel + 1, first, hs, s =>
    match opAt code tree s.pc with
    | none => .error .offCode
    | some (op, arg, nx) =>
      if !first && op == .JUMPDEST then enter cert hs [s]
      else if 1024 ≤ s.stack.length then .error .overflow
      else match exec lim op arg nx s with
        | .error e => .error e
        | .ok (c, .halt) => .ok c
        | .ok (c, .next t) => match walk lim code tree cert fuel false hs t with
          | .ok g => .ok (c + g)
          | .error e => .error e
        | .ok (c, .jump ts) => match enter cert hs ts with
          | .ok g => .ok (c + g)
          | .error e => .error e

/-- The node's gas covers its block and its successors' nodes. -/
def checkNode (lim : Limits) (code : ByteArray) (tree : PcTree (Operation × Option Nat × Nat)) (cert : PcTree Node)
    (n : Node) : Bool :=
  match walk lim code tree cert (code.size + 1) true n.next n.st with
  | .ok g => g.ble n.gas
  | .error _ => false

/-- The fee of `w` words of active memory (`Cₘ`). -/
def memCost (w : Nat) : Nat := 3 * w + w * w / 512

/-- The nodes, by their place in the list. -/
def index (nodes : List Node) : PcTree Node := .build 18 (nodes.mapIdx fun i n => (i, n)) nodes.length

/-- The limits are usable: the sizes are words, and the memory is below the `2 ^ 32` bytes EVMLean's byte arrays copy
    faithfully. -/
def Limits.ok (lim : Limits) (code : ByteArray) : Bool :=
  lim.codeLo.ble code.size && code.size < UInt256.size && lim.calldata < UInt256.size && lim.code < UInt256.size &&
    lim.words ≤ 2 ^ 27

/-- The gas that suffices for a run of `code` within `lim`, if the certificate `nodes` shows one: the gas of the node
    that covers the start, node 0, and the fee of `lim.words` words of memory. -/
def check (lim : Limits) (code : ByteArray) (nodes : List Node) : Option Nat :=
  let tree := codeTree code
  let cert := index nodes
  if lim.ok code && nodes.all (checkNode lim code tree cert) then
    match enter cert [0] [⟨0, [], []⟩] with
    | .ok g => some (g + memCost lim.words)
    | .error _ => none
  else none

end Fe.Sonatina.Term
