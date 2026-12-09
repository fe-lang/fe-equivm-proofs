import Lean.ToExpr

/-!
# Sonatina IR

The data of a Sonatina module as the EVM backend receives it after optimization: functions of
basic blocks in SSA form, and objects whose sections name an entry function and the sections
they embed, and the hints of how the backend lowered a function.  `Fe/Sonatina/README.md`
describes the subset and where it comes from.  The sidecar that holds them is in `Sidecar.lean`.

Values are typed integers.  An operand of type `iN` is held as its unsigned value below `2 ^ N`;
signed instructions read it in two's complement.  A pointer is a 256-bit integer.  A value of a
struct type is the list of its fields.
-/

namespace Fe.Sonatina

/-- A Sonatina type, as far as the interpreter needs it. -/
inductive Ty where
  /-- `i1` … `i256`. -/
  | int (bits : Nat)
  /-- `*T`: an address in memory, 256 bits on the EVM. -/
  | ptr (pointee : Ty)
  /-- A struct type declared by `type @name = {…}`. -/
  | struct (name : String)
  /-- `[T; n]`, a value of `n` elements like a struct's fields. -/
  | array (elem : Ty) (len : Nat)
  | unit
  /-- `objref<T>` and `constref<T>`: a reference to an object of type `T` in memory or to a
      constant.  The interpreter has no instruction on one; a machine IR keeps the struct types
      of its section IR, some with such fields, which no machine instruction uses. -/
  | objRef (pointee : Ty)
  | constRef (pointee : Ty)
  /-- An enum `@E`: a value of one of its variants, the tag and that variant's fields only.  `H`
      reads an enum declaration into its struct table (`H/Value.lean`, `enumEntry`) and `@E` as
      this type; the machine IR has none (lowered by `obj_lower`). -/
  | enum (name : String)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The bits a scalar of the type takes; a struct takes none of its own.  An object reference is a
    word as a pointer is (`sizeOf`, `H/Memory.lean`). -/
def Ty.bits : Ty → Nat
  | .int bits => bits
  | .ptr _ | .objRef _ => 256
  | .struct _ | .array _ _ | .unit | .constRef _ | .enum _ => 0

/-- An operand: a value the function defines, or an immediate. -/
inductive Operand where
  /-- The value `v<id>`. -/
  | var (id : Nat)
  /-- An immediate of `bits` bits, as its unsigned value. -/
  | imm (bits : Nat) (value : Nat)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Two operands of one integer type to one of that type. -/
inductive BinOp where
  | add | sub | mul | udiv | sdiv | umod | smod | shl | shr | sar | and | or | xor
  /-- The EVM's own forms, which give zero for a zero divisor. -/
  | evmUdiv | evmSdiv | evmUmod | evmSmod
  | evmExp | evmByte | evmSignExtend
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Comparisons, to `i1`. -/
inductive CmpOp where
  | lt | gt | le | ge | slt | sgt | sle | sge | eq | ne
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Arithmetic that also reports, as an `i1`, whether the result wrapped. -/
inductive OvfOp where
  | uaddo | saddo | usubo | ssubo | umulo | smulo
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Arithmetic at the width of a type that saturates instead of wrapping (`evm_uaddsat` …
    `evm_smulsat`): its result is a word. -/
inductive SatOp where
  | uadd | sadd | usub | ssub | umul | smul
  deriving Repr, BEq, Inhabited, Lean.ToExpr

inductive CastOp where
  | zext | sext | trunc | ptrToInt | intToPtr | bitcast
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The instructions that read or change the EVM state, other than memory and control. Each
    takes 256-bit operands; those that give a value give one. -/
inductive EvmOp where
  | address | balance | origin | caller | callValue | calldataLoad | calldataSize
  | calldataCopy | codeSize | codeCopy | gasPrice | extCodeSize | extCodeHash | extCodeCopy
  | returnDataSize | returnDataCopy | blockHash | coinbase | timestamp | number | prevRandao
  | gasLimit | chainId | selfBalance | baseFee | blobHash | blobBaseFee | gas | codeLoad
  /-- The machine IR's word load and store. -/
  | mload | mstore
  | sload | sstore | tload | tstore | keccak256 | mcopy | mstore8
  | log (topics : Nat)
  | create | create2 | call | staticCall | delegateCall | callCode
  | addMod | mulMod
  /-- `evm_msize`, the size of the bytes' memory: outside the subset Sonatina certifies
      (`docs/memory.md`, E4), as it observes the backend's memory placement and spills. -/
  | msize
  deriving Repr, BEq, Inhabited, Lean.ToExpr

inductive Inst where
  | bin (op : BinOp) (lhs rhs : Operand)
  | cmp (op : CmpOp) (lhs rhs : Operand)
  | isZero (arg : Operand)
  | not (arg : Operand)
  | neg (arg : Operand)
  /-- The zero bits above the highest set bit, or below the lowest, as a value of the type. -/
  | clz (arg : Operand)
  | ctz (arg : Operand)
  | ovf (op : OvfOp) (lhs rhs : Operand)
  /-- `evm_uaddsat lhs rhs T` …: at the width of `T`. -/
  | sat (op : SatOp) (lhs rhs : Operand) (ty : Ty)
  | cast (op : CastOp) (arg : Operand) (ty : Ty)
  | select (cond onTrue onFalse : Operand)
  | evm (op : EvmOp) (args : List Operand)
  /-- `mload addr T`: a value of type `T` read from memory. -/
  | mload (addr : Operand) (ty : Ty)
  /-- `mstore addr value T`. -/
  | mstore (addr value : Operand) (ty : Ty)
  | memzero (dest len : Operand)
  /-- `evm_malloc size`: fresh memory of `size` bytes. -/
  | malloc (size : Operand)
  /-- `alloca T`: fresh memory for a value of type `T`. -/
  | alloca (ty : Ty)
  /-- `sym_addr` and `sym_size` of a symbol as the IR writes it: `&embed`, `%func`, `$global`,
      or `.` for the running section. -/
  | symAddr (sym : String)
  | symSize (sym : String)
  /-- `get_function_ptr %func`: the address of the function's code. -/
  | funcPtr (func : String)
  /-- `black_box v`: `v`, which no pass may see through. -/
  | blackBox (arg : Operand)
  | insertValue (agg index value : Operand)
  | extractValue (agg index : Operand)
  /-- `evm_keccak256_words w…`: the hash of the words, each as 32 big-endian bytes. -/
  | keccakWords (words : List Operand)
  | call (callee : String) (args : List Operand)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

inductive Term where
  | jump (dest : Nat)
  /-- To `nz` if the condition is not zero, else to `z`. -/
  | br (cond : Operand) (nz z : Nat)
  /-- To the block of the first case whose value the scrutinee equals, else to the default. -/
  | brTable (scrutinee : Operand) (default : Option Nat) (cases : List (Operand × Nat))
  | ret (values : List Operand)
  | evmReturn (addr len : Operand)
  | evmRevert (addr len : Operand)
  | evmStop
  | evmInvalid
  /-- `evm_self_destruct addr`. -/
  | evmSelfDestruct (addr : Operand)
  | unreachable
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The successors of a terminator. -/
def Term.succs : Term → List Nat
  | .jump d => [d]
  | .br _ nz z => [nz, z]
  | .brTable _ d cases => d.toList ++ cases.map (·.2)
  | _ => []

/-- `v<dst>.T = phi (operand block)…`. -/
structure Phi where
  dst : Nat
  ty : Ty
  incoming : List (Operand × Nat)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- An instruction and the values it defines, none, one, or two for `ovf`. -/
structure Stmt where
  dsts : List (Nat × Ty)
  inst : Inst
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Block where
  id : Nat
  phis : List Phi
  body : List Stmt
  term : Term
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A function; its first block is the entry. -/
structure Func where
  name : String
  params : List (Nat × Ty)
  rets : List Ty
  blocks : List Block
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Section where
  name : String
  entry : String
  /-- The sections embedded in this one, as `(symbol, section)`, for `embed .s as &symbol`. -/
  embeds : List (String × String)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Object where
  name : String
  sections : List Section
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The struct types and functions of a module; its objects are the sidecar's. -/
structure Module where
  structs : List (String × List Ty)
  funcs : List Func
  deriving Repr, BEq, Inhabited, Lean.ToExpr

def Module.func? (m : Module) (name : String) : Option Func := m.funcs.find? (·.name == name)

/-- `a == b`, the byte sizes first: the kernel compares two strings by their bytes, which costs far more
    than comparing two numbers, and most names of a scan have another size than the one sought. -/
def nameEq (a b : String) : Bool := a.utf8ByteSize == b.utf8ByteSize && a == b

theorem nameEq_eq (a b : String) : nameEq a b = (a == b) := by
  unfold nameEq
  cases h : (a == b) with
  | false => exact Bool.and_false _
  | true =>
    obtain rfl : a = b := eq_of_beq h
    exact (Bool.and_true _).trans (Nat.beq_refl _)

/-- `Module.func?` with the names compared by `nameEq`, for the checkers decided by the kernel. -/
def Module.funcN (m : Module) (name : String) : Option Func := m.funcs.find? (nameEq ·.name name)

theorem Module.funcN_eq (m : Module) (name : String) : m.funcN name = m.func? name := by
  unfold Module.funcN Module.func?
  simp only [nameEq_eq]

def Func.block? (f : Func) (id : Nat) : Option Block := f.blocks.find? (·.id == id)

/-- The block the first `br_table` case of `f` on the value `k` goes to, or block 0 if no case
    is `k`: where a dispatcher's table sends selector `k`.  Proofs name an arm's block by its
    selector this way, not by the block's number, which the compiler is free to change;
    `sonatina_func` states its value for each case, as a `simp` lemma. -/
def Func.caseBlock (f : Func) (k : Nat) : Nat :=
  (f.blocks.findSome? fun b => match b.term with
    | .brTable _ _ cases => cases.findSome? fun (o, t) => match o with
      | .imm _ v => if v == k then some t else none
      | _ => none
    | _ => none).getD 0

/-- A slot of a block's entry stack. -/
inductive Slot where
  | value (id : Nat)
  | imm (value : Nat)
  /-- The address the function returns to. -/
  | funcReturn
  /-- The address an internal call returns to. -/
  | callReturn
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- Where a value the stack does not always hold is kept. -/
inductive SpillLocation where
  | memory (addr : Nat)
  | frame (slot : Nat)
  | rematerialized
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A point of a function's machine IR at which its code runs the stack allocator's moves: the
    function's entry, before or after the instruction at `index` of `block` (counting its phis
    first and its terminator last), or before the comparison of case `case` of the `br_table`
    at `index`. -/
inductive CodePoint where
  | entry
  | before (block index : Nat)
  | after (block index : Nat)
  | case (block index case : Nat)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A value the stack does not always hold: where it is kept, and the points at which the code
    stores it there and reloads it from there, each in emission order. -/
structure SpillHint where
  value : Nat
  location : SpillLocation
  stores : List CodePoint
  reloads : List CodePoint
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A block of the machine IR: the source blocks it comes from, where its code starts if it is
    laid out, the block it is emitted as if it is only a jump, and its entry stack, top first. -/
structure BlockHint where
  block : Nat
  sources : List Nat
  offset : Option Nat
  aliasOf : Option Nat
  entryStack : List Slot
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Where the late merges moved code: to a block of a function or unit, a function, a unit, or
    an instruction no IR names. -/
inductive CodeLabel where
  | block (func : String) (block : Nat)
  | func (name : String)
  | unit (name : String)
  | inst
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- What a function's code does with memory beyond its machine IR: a dynamic frame (stable
    objects in it, or a frame entered and left), the dynamic stack pointer initialized at entry
    or before calls, and scratch objects saved around calls (their number). -/
structure FrameHint where
  dynamicFrame : Bool
  lazyFrame : Bool
  dynSpInit : Bool
  callPreserves : Nat
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure FuncHint where
  name : String
  offset : Option Nat
  blocks : List BlockHint
  spills : List SpillHint
  frame : FrameHint
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The operands an instruction reads. -/
def Inst.args : Inst → List Operand
  | .bin _ a b | .cmp _ a b | .ovf _ a b | .sat _ a b _ | .mstore a b _ | .memzero a b
  | .extractValue a b => [a, b]
  | .isZero a | .not a | .neg a | .clz a | .ctz a | .cast _ a _ | .mload a _ | .malloc a
  | .blackBox a => [a]
  | .select a b c | .insertValue a b c => [a, b, c]
  | .evm _ args | .keccakWords args | .call _ args => args
  | .alloca _ | .symAddr _ | .symSize _ | .funcPtr _ => []

/-- The operands a terminator reads. -/
def Term.args : Term → List Operand
  | .br c _ _ => [c]
  | .brTable s _ cases => s :: cases.map (·.1)
  | .ret vs => vs
  | .evmReturn a l | .evmRevert a l => [a, l]
  | .evmSelfDestruct a => [a]
  | .jump _ | .evmStop | .evmInvalid | .unreachable => []

/-- An instruction the machine IR may have: neither `evm_malloc` nor `alloca`, which read the
    size of memory, nor an aggregate's.  Its values are integers. -/
def Inst.machine : Inst → Bool
  | .malloc _ | .alloca _ | .insertValue .. | .extractValue .. => false
  | _ => true

/-- Every statement of every block of the function is of the machine IR. -/
def Func.machine (f : Func) : Bool := f.blocks.all fun b => b.body.all (·.inst.machine)

def Module.machine (m : Module) : Bool := m.funcs.all Func.machine

theorem Module.machine_func {m : Module} (h : m.machine = true) {name : String} {f : Func}
    (hf : m.func? name = some f) : f.machine = true :=
  List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)

theorem Func.machine_of_mem {f : Func} (h : f.machine = true) {b : Block}
    (hb : b ∈ f.blocks) : ∀ s ∈ b.body, s.inst.machine = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h b hb)

theorem Func.machine_block {f : Func} (h : f.machine = true) {id : Nat} {b : Block}
    (hb : f.block? id = some b) : ∀ s ∈ b.body, s.inst.machine = true :=
  Func.machine_of_mem h (List.mem_of_find?_eq_some hb)

def Inst.mapOps (g : Operand → Operand) : Inst → Inst
  | .bin op a b => .bin op (g a) (g b)
  | .cmp op a b => .cmp op (g a) (g b)
  | .isZero a => .isZero (g a)
  | .not a => .not (g a)
  | .neg a => .neg (g a)
  | .clz a => .clz (g a)
  | .ctz a => .ctz (g a)
  | .ovf op a b => .ovf op (g a) (g b)
  | .sat op a b ty => .sat op (g a) (g b) ty
  | .cast op a ty => .cast op (g a) ty
  | .select c a b => .select (g c) (g a) (g b)
  | .evm op args => .evm op (args.map g)
  | .mload a ty => .mload (g a) ty
  | .mstore a v ty => .mstore (g a) (g v) ty
  | .memzero d l => .memzero (g d) (g l)
  | .malloc s => .malloc (g s)
  | .alloca ty => .alloca ty
  | .symAddr s => .symAddr s
  | .symSize s => .symSize s
  | .funcPtr f => .funcPtr f
  | .blackBox a => .blackBox (g a)
  | .insertValue a i v => .insertValue (g a) (g i) (g v)
  | .extractValue a i => .extractValue (g a) (g i)
  | .keccakWords ws => .keccakWords (ws.map g)
  | .call f args => .call f (args.map g)

def Stmt.mapOps (g : Operand → Operand) (s : Stmt) : Stmt :=
  ⟨s.dsts, s.inst.mapOps g⟩

def Term.mapOps (g : Operand → Operand) : Term → Term
  | .br c nz z => .br (g c) nz z
  | .brTable s d cs => .brTable (g s) d (cs.map fun c => (g c.1, c.2))
  | .ret vs => .ret (vs.map g)
  | .evmReturn a l => .evmReturn (g a) (g l)
  | .evmRevert a l => .evmRevert (g a) (g l)
  | .evmSelfDestruct a => .evmSelfDestruct (g a)
  | t => t

/-- `n` modulo `2 ^ bits`. -/
def wrap (bits : Nat) (n : Int) : Nat := (n % (2 ^ bits : Int)).toNat

/-- The two's complement integer of a value of `bits` bits. -/
def signed (bits value : Nat) : Int :=
  if value < 2 ^ (bits - 1) then value else (value : Int) - 2 ^ bits

/-- `n` is a signed integer of `bits` bits. -/
def fitsSigned (bits : Nat) (n : Int) : Bool := -(2 ^ (bits - 1) : Int) ≤ n && n < 2 ^ (bits - 1)

/-- What a run under a spill plan must leave as it is (`Spill.lean`): for each function and
    block, the words of memory each statement of the block may not change (`Guard.at`).  It is
    a table, built once per run.  The machine IR's run protects nothing (`Guard.none`). -/
abbrev Guard := List (String × List (Nat × List (List Nat)))

/-- The guard of the machine IR's run: nothing is protected. -/
def Guard.none : Guard := []

/-- The words each statement of block `b` of function `name` may not change. -/
def Guard.at (g : Guard) (name : String) (b : Nat) : List (List Nat) :=
  ((g.lookup name).bind (·.lookup b)).getD []

end Fe.Sonatina
