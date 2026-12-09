import Fe.Sonatina.Cfg.AdceH

/-!
# Memory facts inside a block: the checker's analysis (`s3/loops`, `load_store`, tier A; `object_load_store`, T-OLS-2)

`load_store` forwards the value of an `mstore` (or of an earlier `mload`) to a later `mload` of the same place, and
removes the load; `object_load_store` does the same with `obj.store` and `obj.load`.  The checker reads the places off the
program: an address operand is read back through the `gep`s and `obj.proj`s with immediate indices, the `obj.index`s with an
immediate index below the array's length, and the casts that keep a pointer, to a **root**, an `alloca`, `evm_malloc` or
`obj.alloc` of the function, and a byte offset from it (`norm`).  Along the statements of one block it keeps a list of
**facts** (`Fact`): "a load of type `ty` at `(root, off)` gives the value of `val`".  A store kills the facts it overlaps (the
others of its root, and of any other root, survive: two roots are two different blocks) and makes one; a load of a value type
with no fact makes one; an instruction that may write memory through an address the checker cannot read, an object store of
an enum, an `obj.materialize.stack`, or a call, kills every fact; the instructions in `writeFree` keep them (`writeFree` is
an exhaustive match: each instruction is listed on one side).  A load that a fact matches (same root, offset and type) is
**forwardable**: it gives the fact's value.  A load inside a fact's bytes (`fieldPath`: the field of the fact's type at the
load's offset, along a path of field and element indices, `fieldAt` at each level) is forwardable to a value `x` the planner proposes (`X`), when `x`
is the `extract_value` chain along that path from the fact's value (`chainTo`).

This file is the analysis, as functions; `scanBody` is the list of forwardable loads of a block, from the facts it starts with
(`MemAvailHint`: the facts claimed at its entry).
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
    adds `d` bytes, a cast keeps the pointer, an `add` of an immediate adds `k` bytes. -/
inductive AddrStep where
  | gep (b : Nat) (ty : Ty) (d : Nat)
  | cast (op : CastOp) (a : Nat) (ty : Ty)
  | add (b : Nat) (k : Nat)
  deriving Repr, DecidableEq

/-- The base of an address statement. -/
def AddrStep.base : AddrStep → Nat
  | .gep b _ _ => b
  | .cast _ a _ => a
  | .add b _ => b

/-- The statements the address analysis reads through: a `gep` of a pointer with immediate indices, an `obj.proj` with
    immediate indices (the `gep` with a leading `0`), an `obj.index` of an array by an immediate below its length (out of
    bounds it gives a word with no origin), `bitcast` to a pointer type, `ptr_to_int` to `i256`, `int_to_ptr` to a pointer
    type, and `add` of an `i256` immediate (either operand; on a pointer it keeps the origin), each of one variable. -/
def addrStep (structs : List (String × List Ty)) (s : HStmt) : Option AddrStep :=
  match s.dsts, s.inst with
  | [_], .gep (.ptr τ) (.var b) idxs => (gepImm structs (.ptr τ) idxs).map fun d => .gep b (.ptr τ) d
  | [_], .objProj τ (.var b) idxs => (gepImm structs (.ptr τ) (.imm 256 0 :: idxs)).map fun d => .gep b (.ptr τ) d
  | [_], .objIndex (.array e len) (.var b) (.imm w i) =>
    if i < len then
      (gepImm structs (.ptr (.array e len)) [.imm 256 0, .imm w i]).map fun d => .gep b (.ptr (.array e len)) d
    else none
  | [_], .base (.cast .bitcast (.var a) (.ptr t)) => some (.cast .bitcast a (.ptr t))
  | [_], .base (.cast .ptrToInt (.var a) (.int 256)) => some (.cast .ptrToInt a (.int 256))
  | [_], .base (.cast .intToPtr (.var a) (.ptr t)) => some (.cast .intToPtr a (.ptr t))
  | [_], .base (.bin .add (.var b) (.imm 256 k)) => some (.add b k)
  | [_], .base (.bin .add (.imm 256 k) (.var b)) => some (.add b k)
  | _, _ => none

/-- A root: an `alloca`, `evm_malloc` or `obj.alloc` with one result, a pointer to a new block at offset 0. -/
def isRoot (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .base (.alloca _) => true
  | [_], .base (.malloc _) => true
  | [_], .objAlloc _ => true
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
        | some (.add b k) => (norm structs f n (.var b)).map fun (r, o) => (r, o + k)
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

/-- Instructions that write no block and allocate none (`true`): they compute, read memory, or read the world or write it (the
    EVM operations that touch no memory).  The others (`false`) are the barriers: they may write a block, allocate one, hand a
    reference out, or call.  Exhaustive: no instruction is left to a default. -/
def writeFree : HInst → Bool
  | .base i =>
    match i with
    | .bin .. | .cmp .. | .isZero _ | .not _ | .neg _ | .clz _ | .ctz _ | .ovf .. | .sat .. | .cast .. | .select .. => true
    | .symAddr _ | .symSize _ | .blackBox _ | .keccakWords _ => true
    | .evm op _ => op.memFree
    | .mload .. | .mstore .. | .memzero .. | .malloc _ | .alloca _ | .funcPtr _ | .insertValue .. | .extractValue ..
    | .call .. => false
  | .gep .. | .mloadBytes .. | .truncNuw .. | .aggMake .. | .extractConst .. | .divOvf .. | .bswap .. => true
  | .enumMake .. | .enumTag _ | .enumIsVariant .. | .enumAssertVariant .. | .enumExtract .. => true
  | .enumGetTag .. | .enumAssertVariantRef .. | .enumProj .. => true
  | .objProj .. | .objIndex .. | .objLoad .. => true
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => true
  | .objAlloc _ | .objStore .. | .objStoreV .. | .objMaterializeStack .. => false

/-- The facts after a statement, with the accesses `acc` reads (`tr`: `access structs f`; the planner's is faster). -/
def trWith (acc : Operand → Ty → Option (Nat × Nat × Nat)) (F : List Fact) (s : HStmt) : List Fact :=
  match s.inst with
  | .base (.mstore a v ty) | .objStore ty a v =>
    match acc a ty with
    | some (r, o, n) => ⟨r, o, ty, n, v⟩ :: kill r o n F
    | none => []
  | .base (.mload a ty) | .objLoad ty a =>
    match s.dsts, acc a ty with
    | [(y, τ)], some (r, o, n) =>
      if τ == ty && Ty.value ty && !(F.any (·.at r o ty)) then ⟨r, o, ty, n, .var y⟩ :: F else F
    | _, _ => F
  | .base (.alloca _) | .base (.malloc _) | .objAlloc _ => F
  | i => if writeFree i then F else []

/-- The facts after a statement. -/
def tr (structs : List (String × List Ty)) (f : HFunc) : List Fact → HStmt → List Fact := trWith (access structs f)

/-! ## Fields -/

/-- The field among `ts`, the fields of an aggregate one after the other, that holds byte `δ` of it: its index, the byte of it
    `δ` is, and its type. -/
def fieldAt (structs : List (String × List Ty)) : List Ty → Nat → Option (Nat × Nat × Ty)
  | [], _ => none
  | t :: ts, δ =>
    match H.sizeOf structs H.sizeFuel t with
    | some sz => if δ < sz then some (0, δ, t) else (fieldAt structs ts (δ - sz)).map fun (k, d, u) => (k + 1, d, u)
    | none => none

/-- The nesting of fields `fieldPath` follows. -/
def fieldFuel : Nat := 16

/-- The field of type `τ` at byte `δ` of a value of type `T`: the field and element indices that reach it (`[]`: the value
    itself). -/
def fieldPath (structs : List (String × List Ty)) : Nat → Ty → Nat → Ty → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, T, δ, τ =>
    if δ == 0 && T == τ then some [] else
    match T.fieldTys structs with
    | some ts =>
      match fieldAt structs ts δ with
      | some (k, d, t) => (fieldPath structs fuel t d τ).map (k :: ·)
      | none => none
    | none => none

/-- `x` is `extract_value (… (extract_value v pₙ) …) p₁`: the chain of `extract_value`s of `f` from `v` along the path, given
    last index first. -/
def chainTo (f : HFunc) (v : Operand) : Nat → List Nat → Bool
  | x, [] => v == .var x
  | x, k :: rp =>
    match defStmt f x with
    | some s => match s.dsts, s.inst with
      | [_], .extractConst (.var w) k' => k == k' && chainTo f v w rp
      | _, _ => false
    | none => false

/-- The fact `φ` holds the place `(r, o)` of type `ty` and `n` bytes as a field, and `x` is the field's chain from the fact's
    value. -/
def Fact.field (structs : List (String × List Ty)) (f : HFunc) (φ : Fact) (r o n : Nat) (ty : Ty) (x : Nat) : Bool :=
  φ.root == r && φ.off ≤ o && o + n ≤ φ.off + φ.len && Ty.hType structs H.sizeFuel φ.ty &&
    (fieldPath structs fieldFuel φ.ty (o - φ.off) ty).any fun p => chainTo f φ.val x p.reverse

/-- The address and type of a typed load, `mload` or `obj.load`. -/
def loadOf : HInst → Option (Operand × Ty)
  | .base (.mload a ty) | .objLoad ty a => some (a, ty)
  | _ => none

/-- The value a load of the statement is forwardable to: the load's result and, if the planner proposes a value `x` for it
    (`X`) that a fact holds the load's place as a field of (`Fact.field`), `x`; else the value of the fact at its place.  Only a
    load at a type of H (`Ty.hType`): at another type an `obj.load` reads the cells as a value with enums (`loadV`), which no fact
    describes, and an `mload` is stuck. -/
def fwdAt (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (F : List Fact) (s : HStmt) :
    Option (Nat × Operand) :=
  match loadOf s.inst, s.dsts with
  | some (a, ty), [(y, τ)] =>
    match access structs f a ty with
    | some (r, o, n) =>
      if τ == ty && Ty.hType structs H.sizeFuel ty then
        ((X.lookup y).bind fun x => if F.any (·.field structs f r o n ty x) then some (y, .var x) else none) <|>
          (F.find? (·.at r o ty)).map fun φ => (y, φ.val)
      else none
    | none => none
  | _, _ => none

/-- The forwardable loads of a block's statements from the facts `F`, keeping those `rm` names (the loads the output lacks). -/
def scanBody (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (rm : Nat → Bool) :
    List Fact → List HStmt → List (Nat × Operand)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt structs f X F s with
      | some (y, v) => if rm y then [(y, v)] else []
      | none => []) ++ scanBody structs f X rm (tr structs f F s) ss

end Fe.Sonatina.Cfg.MemAvail
