import Fe.Sonatina.Cfg.AdceH

/-!
# Memory facts inside a block: the checker's analysis (`s3/loops`, `load_store`, tier A)

`load_store` forwards the value of an `mstore` (or of an earlier `mload`) to a later `mload` of the same place, and
removes the load.  The checker reads the places off the program: an address operand is read back through the `gep`s with
immediate indices and the casts that keep a pointer, to a **root**, an `alloca` or `evm_malloc` of the function, and a
byte offset from it (`norm`).  Along the statements of one block it keeps a list of **facts** (`Fact`): "a load of
type `ty` at `(root, off)` gives the value of `val`".  An `mstore` kills the facts it overlaps (the others of its root,
and of any other root, survive: two roots are two different blocks) and makes one; an `mload` with no fact makes one; an
instruction that may write memory through an address the checker cannot read, or a call, kills every fact; the
instructions in `writeFree` keep them.  A load that a fact matches (same root, offset and type) is **forwardable**: it
gives the fact's value.

This file is the analysis, as functions; `scanBody` is the list of forwardable loads of a block.
-/

namespace Fe.Sonatina.Cfg.MemAvail

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## Addresses -/

/-- The statement of `f` that defines the value `x`. -/
def defStmt (f : HFunc) (x : Nat) : Option HStmt :=
  f.blocks.findSome? fun b => b.body.find? fun s => s.dsts.any (·.1 == x)

/-- The word of an immediate-index value, as `State.word` gives it. -/
def immWord : H.Val → Nat
  | .int _ n => n
  | _ => 0

/-- The integer an immediate index is. -/
def immVal : Operand → Option H.Val
  | .imm b k => some (.int b k)
  | .var _ => none

/-- The byte offset a `gep` of type `ty` with immediate indices adds (`H.gepOffset`, whose word function is the
    integer's own number). -/
def gepImm (structs : List (String × List Ty)) (ty : Ty) (idxs : List Operand) : Option Nat :=
  match idxs.mapM immVal with
  | some vs => H.gepOffset structs immWord ty vs
  | none => none

/-- How an address statement computes its result from its one base operand, a variable: a `gep` with immediate indices
    adds `d` bytes, a cast keeps the pointer. -/
inductive AddrStep where
  | gep (b : Nat) (ty : Ty) (d : Nat)
  | cast (op : CastOp) (a : Nat) (ty : Ty)
  deriving Repr, DecidableEq

/-- The statements the address analysis reads through: a `gep` of a pointer with immediate indices, `bitcast` to a pointer
    type, `ptr_to_int` to `i256` and `int_to_ptr` to a pointer type, each of one variable. -/
def addrStep (structs : List (String × List Ty)) (s : HStmt) : Option AddrStep :=
  match s.dsts, s.inst with
  | [_], .gep (.ptr τ) (.var b) idxs => (gepImm structs (.ptr τ) idxs).map fun d => .gep b (.ptr τ) d
  | [_], .base (.cast .bitcast (.var a) (.ptr t)) => some (.cast .bitcast a (.ptr t))
  | [_], .base (.cast .ptrToInt (.var a) (.int 256)) => some (.cast .ptrToInt a (.int 256))
  | [_], .base (.cast .intToPtr (.var a) (.ptr t)) => some (.cast .intToPtr a (.ptr t))
  | _, _ => none

/-- A root: an `alloca` or `evm_malloc` with one result, a pointer to a new block at offset 0. -/
def isRoot (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .base (.alloca _) => true
  | [_], .base (.malloc _) => true
  | _, _ => false

/-- The nesting of address statements `norm` follows. -/
def normFuel : Nat := 32

/-- The address an operand names: a root of `f` and the byte offset from it, read back through the address statements. -/
def norm (structs : List (String × List Ty)) (f : HFunc) : Nat → Operand → Option (Nat × Nat)
  | 0, _ => none
  | _ + 1, .imm _ _ => none
  | n + 1, .var x =>
    match defStmt f x with
    | none => none
    | some s =>
      if isRoot s then some (x, 0)
      else match addrStep structs s with
        | some (.gep b _ d) => (norm structs f n (.var b)).map fun (r, k) => (r, k + d)
        | some (.cast _ a _) => norm structs f n (.var a)
        | none => none

/-- A memory access of `ty` at the address `a`: the root, the offset and the byte count, when the address is read, the type
    has a size, and the access does not reach the end of the address space. -/
def access (structs : List (String × List Ty)) (f : HFunc) (a : Operand) (ty : Ty) : Option (Nat × Nat × Nat) :=
  match norm structs f normFuel a, H.sizeOf structs H.sizeFuel ty with
  | some (r, o), some n => if 0 < n ∧ o + n < 2 ^ 256 then some (r, o, n) else none
  | _, _ => none

/-! ## Facts -/

/-- A load of type `ty` from the `len` bytes at `off` of `root`'s block gives the value of `val`. -/
structure Fact where
  root : Nat
  off : Nat
  ty : Ty
  len : Nat
  val : Operand
  deriving Repr, DecidableEq

/-- The fact is about the access `(r, o)` of type `ty`. -/
def Fact.at (φ : Fact) (r o : Nat) (ty : Ty) : Bool := φ.root == r && φ.off == o && φ.ty == ty

/-- The fact's bytes are disjoint from `[o, o + n)`. -/
def Fact.disjoint (φ : Fact) (o n : Nat) : Bool := decide (φ.off + φ.len ≤ o) || decide (o + n ≤ φ.off)

/-- The facts that survive a write of `[o, o + n)` in the block of `r`: those of other roots, and the disjoint ones. -/
def kill (r o n : Nat) (F : List Fact) : List Fact := F.filter fun φ => φ.root != r || φ.disjoint o n

/-- Instructions that write no block and allocate none: they compute, or read the world or write it (the EVM operations that
    touch no memory). -/
def writeFree : HInst → Bool
  | .base i =>
    match i with
    | .bin .. | .cmp .. | .isZero _ | .not _ | .neg _ | .clz _ | .ctz _ | .ovf .. | .sat .. | .cast .. | .select .. => true
    | .symAddr _ | .symSize _ | .blackBox _ | .keccakWords _ => true
    | .evm op _ => op.memFree
    | _ => false
  | .gep .. | .mloadBytes .. | .truncNuw .. | .aggMake .. | .extractConst .. | .divOvf .. | .bswap .. => true
  | _ => false

/-- The facts after a statement. -/
def tr (structs : List (String × List Ty)) (f : HFunc) (F : List Fact) (s : HStmt) : List Fact :=
  match s.inst with
  | .base (.mstore a v ty) =>
    match access structs f a ty with
    | some (r, o, n) => ⟨r, o, ty, n, v⟩ :: kill r o n F
    | none => []
  | .base (.mload a ty) =>
    match s.dsts, access structs f a ty with
    | [(y, τ)], some (r, o, n) =>
      if τ == ty && Ty.value ty && !(F.any (·.at r o ty)) then ⟨r, o, ty, n, .var y⟩ :: F else F
    | _, _ => F
  | .base (.alloca _) | .base (.malloc _) => F
  | i => if writeFree i then F else []

/-- The value a load of the statement is forwardable to: the load's result and the matching fact's value. -/
def fwdAt (structs : List (String × List Ty)) (f : HFunc) (F : List Fact) (s : HStmt) : Option (Nat × Operand) :=
  match s.inst, s.dsts with
  | .base (.mload a ty), [(y, τ)] =>
    match access structs f a ty with
    | some (r, o, _) => if τ == ty then (F.find? (·.at r o ty)).map fun φ => (y, φ.val) else none
    | none => none
  | _, _ => none

/-- The forwardable loads of a block's statements from the facts `F`, keeping those `rm` names (the loads the output lacks). -/
def scanBody (structs : List (String × List Ty)) (f : HFunc) (rm : Nat → Bool) :
    List Fact → List HStmt → List (Nat × Operand)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt structs f F s with
      | some (y, v) => if rm y then [(y, v)] else []
      | none => []) ++ scanBody structs f rm (tr structs f F s) ss

/-- The forwardable loads of a function that `rm` names: each block from no facts. -/
def fwdOf (structs : List (String × List Ty)) (f : HFunc) (rm : Nat → Bool) : List (Nat × Operand) :=
  f.blocks.flatMap fun b => scanBody structs f rm [] b.body

end Fe.Sonatina.Cfg.MemAvail
