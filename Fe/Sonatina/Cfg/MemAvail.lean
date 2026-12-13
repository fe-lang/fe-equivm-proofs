import Fe.Sonatina.Cfg.AdceHCheck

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

open Fe.Sonatina Fe.Sonatina.H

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

/-- The parameter of `f` an operand is derived from, read back through the address statements: its block is one the caller
    made, below the entry watermark (`LsFacts.ParInv`). -/
def normPar (structs : List (String × List Ty)) (f : HFunc) : Nat → Operand → Option Nat
  | 0, _ => none
  | _ + 1, .imm _ _ => none
  | n + 1, .var x =>
    if f.params.any (·.1 == x) then some x
    else match defStmt f x with
      | none => none
      | some s =>
        match addrStep structs s with
        | some a => normPar structs f n (.var a.base)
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

/-! ## Private roots -/

/-- The root an operand is derived from: the one `norm` reads it back to.  `none` for a parameter, a load's or a call's result, a
    phi, an immediate, and any address statement over one of them. -/
def rootOf (structs : List (String × List Ty)) (f : HFunc) (a : Operand) : Option Nat :=
  (norm structs f normFuel a).map (·.1)

/-- A byte writer: an instruction that writes plain bytes, or (`mcopy`) cells it reads from memory, through its first operand
    and gives no value: the operands it reaches memory through (the destination, and `mcopy`'s source), and the others. -/
def byteWriter : HInst → Option (List Operand × List Operand)
  | .base (.memzero d l) => some ([d], [l])
  | .base (.evm .mstore8 [p, v]) => some ([p], [v])
  | .base (.evm .codeCopy [d, o, l]) => some ([d], [o, l])
  | .base (.evm .calldataCopy [d, o, l]) => some ([d], [o, l])
  | .base (.evm .returnDataCopy [d, o, l]) => some ([d], [o, l])
  | .base (.evm .mcopy [d, src, l]) => some ([d, src], [l])
  | _ => none

/-- The roots a statement lets out, with the accesses `acc` and the roots `rt` read: those its operands are derived from,
    except the address of a load (`mload`, `obj.load`), the address of a store `acc` reads, the operands a byte writer reaches
    memory through, and the base of an address statement whose result `rt` reads.  A stored value always lets its root out;
    so does every operand of a call, of an EVM operation that is no byte writer, and of any other instruction (the default). -/
def escWith (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) (s : HStmt) : List Nat :=
  match s.inst with
  | .base (.mload _ _) | .objLoad _ _ => []
  | .base (.mstore a v ty) | .objStore ty a v =>
    (if (acc a ty).isSome then [] else [a].filterMap rt) ++ [v].filterMap rt
  | i => match byteWriter i with
    | some (_, os) => os.filterMap rt
    | none => match addrStep structs s, s.dsts with
      | some _, [(y, _)] => if (rt (.var y)).isSome then [] else i.ops.filterMap rt
      | _, _ => i.ops.filterMap rt

/-- Insert the roots let out by up to `rem` leading statements into a map, returning the map
    and the remaining suffix. -/
def escStmtsChunk (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) : Nat → List HStmt → Steps.NatMap Unit × List HStmt
  | _, [] => (.empty, [])
  | 0, ss => (.empty, ss)
  | rem + 1, s :: rest =>
    let (m, tl) := escStmtsChunk structs acc rt rem rest
    ((escWith structs acc rt s).foldl (fun m r => m.insert r ()) m, tl)

/-- Split a statement list into escaped-root maps of at most 256 statements each. -/
def escStmtsChunks (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) : Nat → List HStmt → List (Steps.NatMap Unit)
  | _, [] => []
  | 0, ss => [ss.foldl (fun m s => (escWith structs acc rt s).foldl (fun m r => m.insert r ()) m) .empty]
  | fuel + 1, ss =>
    let (m, tl) := escStmtsChunk structs acc rt 256 ss
    m :: escStmtsChunks structs acc rt fuel tl

/-- The roots a phi's incoming operands let out as a map. -/
def escPhiMap (rt : Operand → Option Nat) (φ : Phi) : Steps.NatMap Unit :=
  Steps.NatMap.ofList (φ.incoming.filterMap fun p => (rt p.1).map (·, ()))

/-- The roots a block's terminator lets out as a map. -/
def escTermMap (rt : Operand → Option Nat) (b : HBlock) : Steps.NatMap Unit :=
  b.term.ops.foldl (fun m o => match rt o with | some r => m.insert r () | none => m) .empty

/-- The roots a block's statements, phis and terminator let out as a map. -/
def escBlockMap (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) (b : HBlock) : Steps.NatMap Unit :=
  Steps.NatMap.mergeAll
    (escTermMap rt b :: (b.phis.map (escPhiMap rt) ++ escStmtsChunks structs acc rt 64 b.body))

/-- Insert the roots a block's statements, phis and terminator let out into `m` (a returned root is let out too: its block
    outlives the function). -/
def escBlock (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) (m : Steps.NatMap Unit) (b : HBlock) : Steps.NatMap Unit :=
  m.merge (escBlockMap structs acc rt b)

/-- Collect the private roots defined by up to `rem` leading statements into a map, returning
    the map and the remaining suffix. -/
def privStmtsChunk (esc : Steps.NatMap Unit) : Nat → List HStmt → Steps.NatMap Unit × List HStmt
  | _, [] => (.empty, [])
  | 0, ss => (.empty, ss)
  | rem + 1, s :: rest =>
    let (P, tl) := privStmtsChunk esc rem rest
    let P := match s.dsts with
      | [(x, _)] => if isRoot s && (esc.find? x).isNone then P.insert x () else P
      | _ => P
    (P, tl)

/-- Split a statement list into private-root maps of at most 256 statements each. -/
def privStmtsChunks (esc : Steps.NatMap Unit) : Nat → List HStmt → List (Steps.NatMap Unit)
  | _, [] => []
  | 0, ss => [ss.foldl (fun P s =>
      match s.dsts with
      | [(x, _)] => if isRoot s && (esc.find? x).isNone then P.insert x () else P
      | _ => P) .empty]
  | fuel + 1, ss =>
    let (P, tl) := privStmtsChunk esc 256 ss
    P :: privStmtsChunks esc fuel tl

/-- The private roots of `f`, with `acc` and `rt`: the roots none lets out.  Folds directly into `Steps.NatMap Unit` with
    `List.foldl` so kernel reduction stays shallow on large functions. -/
def privWith (structs : List (String × List Ty)) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) (f : HFunc) : Steps.NatMap Unit :=
  let esc : Steps.NatMap Unit := Steps.NatMap.mergeAll (f.blocks.map (escBlockMap structs acc rt))
  Steps.NatMap.mergeAll (f.blocks.map fun b => Steps.NatMap.mergeAll (privStmtsChunks esc 64 b.body))

/-- The roots a statement lets out. -/
def escStmt (structs : List (String × List Ty)) (f : HFunc) (s : HStmt) : List Nat :=
  escWith structs (access structs f) (rootOf structs f) s

/-- `r` is a root of `P`. -/
def inPriv (P : Steps.NatMap Unit) (r : Nat) : Bool := (P.find? r).isSome

/-- The facts a barrier keeps: those of a private root no operand of the instruction is derived from (`rt`: the root of an
    operand). -/
def keepPriv (rt : Operand → Option Nat) (priv : Nat → Bool) (i : HInst) (F : List Fact) : List Fact :=
  let named := i.ops.filterMap rt
  F.filter fun φ => priv φ.root && !named.contains φ.root

/-- The facts after a statement, with the accesses `acc` reads, the roots `rt` reads and the private roots `priv` (`tr`:
    `access structs f`, `rootOf structs f`; the planner's are faster).  A store `acc` cannot read, and any other instruction
    that may write memory, call or hand a reference out, keeps the facts of the private roots none of its operands is derived
    from (`keepPriv`): nothing but an address read back to its root reaches a private block. -/
def trWith (acc : Operand → Ty → Option (Nat × Nat × Nat)) (rt : Operand → Option Nat) (priv : Nat → Bool)
    (F : List Fact) (s : HStmt) : List Fact :=
  match s.inst with
  | .base (.mstore a v ty) | .objStore ty a v =>
    match acc a ty with
    | some (r, o, n) => ⟨r, o, ty, n, v⟩ :: kill r o n F
    | none => keepPriv rt priv s.inst F
  | .base (.mload a ty) | .objLoad ty a =>
    match s.dsts, acc a ty with
    | [(y, τ)], some (r, o, n) =>
      if τ == ty && Ty.value ty && !(F.any (·.at r o ty)) then ⟨r, o, ty, n, .var y⟩ :: F else F
    | _, _ => F
  | .base (.alloca _) | .base (.malloc _) | .objAlloc _ => F
  | i => if writeFree i then F else keepPriv rt priv i F

/-- The facts after a statement, with the private roots `P` (`privRoots structs f`, computed once per function). -/
def tr (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) : List Fact → HStmt → List Fact :=
  trWith (access structs f) (rootOf structs f) (inPriv P)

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

/-- Every field argument of an `agg.make` matches a fact of `F` at the corresponding field offset and type. -/
def aggFieldsMatch (structs : List (String × List Ty)) (F : List Fact) (r : Nat) :
    Nat → List AggArg → List Ty → Bool
  | _, [], [] => true
  | o, .op v :: args, ft :: fts =>
    match H.sizeOf structs H.sizeFuel ft with
    | some sz => F.any (fun φ => φ.at r o ft && φ.val == v) && aggFieldsMatch structs F r (o + sz) args fts
    | none => false
  | _, _, _ => false

/-- `x` is defined by a single-result `agg.make ty args` whose field operands all match facts of `F` at `(r, o)`. -/
def aggMatch (structs : List (String × List Ty)) (f : HFunc) (F : List Fact) (r o : Nat) (ty : Ty) (x : Nat) : Bool :=
  !Ty.value ty && match defStmt f x with
  | some s => match s.dsts, s.inst with
    | [(d, _)], .aggMake T args =>
      d == x && T == ty && match ty.fieldTys structs with
      | some fts => aggFieldsMatch structs F r o args fts
      | none => false
    | _, _ => false
  | none => false

/-- The value a load of the statement is forwardable to: the load's result and, if the planner proposes a value `x` for it
    (`X`) that a fact holds the load's place as a field of (`Fact.field`), or an `agg.make` reconstructing the aggregate from
    field facts (`aggMatch`), `x`; else the value of the fact at its place.  Only a load at a type of H (`Ty.hType`): at
    another type an `obj.load` reads the cells as a value with enums (`loadV`), which no fact describes, and an `mload` is
    stuck. -/
def fwdAt (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (F : List Fact) (s : HStmt) :
    Option (Nat × Operand) :=
  match loadOf s.inst, s.dsts with
  | some (a, ty), [(y, τ)] =>
    match access structs f a ty with
    | some (r, o, n) =>
      if τ == ty && Ty.hType structs H.sizeFuel ty then
        ((X.lookup y).bind fun x =>
          if F.any (·.field structs f r o n ty x) || aggMatch structs f F r o ty x then some (y, .var x) else none) <|>
          (F.find? (·.at r o ty)).map fun φ => (y, φ.val)
      else none
    | none => none
  | _, _ => none

/-- The forwardable loads of a block's statements from the facts `F`, keeping those `rm` names (the loads the output lacks), with
    the private roots `P`. -/
def scanBody (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (X : List (Nat × Nat))
    (rm : Nat → Bool) : List Fact → List HStmt → List (Nat × Operand)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt structs f X F s with
      | some (y, v) => if rm y then [(y, v)] else []
      | none => []) ++ scanBody structs f P X rm (tr structs f P F s) ss

/-! ## Precomputed-map versions (`defMap`) -/

private theorem find?_zipIdx_map_fst {α : Type} (p : α → Bool) (l : List α) (n : Nat) :
    ((l.zipIdx n).find? fun q => p q.1).map (·.1) = l.find? p := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.zipIdx_cons, List.find?_cons]
    cases p a <;> simp [ih]

private theorem findSome?_map_opt {α β γ : Type} (l : List α) (g : α → Option β) (h : β → γ) :
    (l.findSome? g).map h = l.findSome? (fun a => (g a).map h) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons]
    cases g a <;> simp [ih]

theorem defMap_defStmt_eq (f : HFunc) (x : Nat) : (f.defMap.find? x).map (·.2.2) = defStmt f x := by
  rw [HFunc.defMap_find?, findSome?_map_opt, defStmt]
  congr 1; funext b
  rw [Option.map_map]
  exact find?_zipIdx_map_fst (fun s => s.dsts.any (·.1 == x)) b.body 0

def normM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) : Nat → Operand → Option (Nat × Nat)
  | 0, _ => none
  | _ + 1, .imm _ _ => none
  | n + 1, .var x =>
    match (dm.find? x).map (·.2.2) with
    | none => none
    | some s =>
      if isRoot s then some (x, 0)
      else match addrStep structs s with
        | some (.gep b _ d) => (normM structs dm n (.var b)).map fun (r, k) => (r, k + d)
        | some (.cast _ a _) => normM structs dm n (.var a)
        | some (.add b k) => (normM structs dm n (.var b)).map fun (r, o) => (r, o + k)
        | none => none

theorem normM_eq (structs : List (String × List Ty)) (f : HFunc) :
    ∀ n o, normM structs f.defMap n o = norm structs f n o
  | 0, _ => rfl
  | _ + 1, .imm _ _ => rfl
  | n + 1, .var x => by
    simp only [normM, norm, defMap_defStmt_eq]
    cases defStmt f x with
    | none => rfl
    | some s =>
      dsimp only
      cases isRoot s with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases addrStep structs s with
        | none => rfl
        | some stp =>
          cases stp <;> simp [normM_eq]

def accessM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (a : Operand) (ty : Ty) :
    Option (Nat × Nat × Nat) :=
  match normM structs dm normFuel a, H.sizeOf structs H.sizeFuel ty with
  | some (r, o), some n => if 0 < n ∧ o + n < 2 ^ 256 then some (r, o, n) else none
  | _, _ => none

theorem accessM_eq (structs : List (String × List Ty)) (f : HFunc) :
    accessM structs f.defMap = access structs f := by
  funext a ty
  simp only [accessM, access, normM_eq]

def rootOfM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (a : Operand) : Option Nat :=
  (normM structs dm normFuel a).map (·.1)

theorem rootOfM_eq (structs : List (String × List Ty)) (f : HFunc) :
    rootOfM structs f.defMap = rootOf structs f := by
  funext a
  simp only [rootOfM, rootOf, normM_eq]

def privRootsM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (f : HFunc) :
    Steps.NatMap Unit :=
  privWith structs (accessM structs dm) (rootOfM structs dm) f

theorem privRootsM_eq (structs : List (String × List Ty)) (f : HFunc) :
    privRootsM structs f.defMap f = privWith structs (access structs f) (rootOf structs f) f := by
  unfold privRootsM
  rw [accessM_eq, rootOfM_eq]

/-- The private roots of `f`: the roots no statement, phi or terminator lets out.  A pointer into a private root's block is
    only ever an address `norm` reads back to it, so only the loads, stores and byte writers through such an address reach the
    block: no call, no other store, no other copy.  The checker computes it once per function. -/
def privRoots (structs : List (String × List Ty)) (f : HFunc) : Steps.NatMap Unit :=
  privRootsM structs f.defMap f

theorem privRoots_eq (structs : List (String × List Ty)) (f : HFunc) :
    privRoots structs f = privWith structs (access structs f) (rootOf structs f) f :=
  privRootsM_eq structs f

theorem trWith_accessM_eq (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) :
    trWith (accessM structs f.defMap) (rootOfM structs f.defMap) (inPriv P) = tr structs f P := by
  rw [tr, accessM_eq, rootOfM_eq]

def chainToM (dm : Steps.NatMap (Nat × Nat × HStmt)) (v : Operand) : Nat → List Nat → Bool
  | x, [] => v == .var x
  | x, k :: rp =>
    match (dm.find? x).map (·.2.2) with
    | some s => match s.dsts, s.inst with
      | [_], .extractConst (.var w) k' => k == k' && chainToM dm v w rp
      | _, _ => false
    | none => false

theorem chainToM_eq (f : HFunc) (v : Operand) : ∀ x rp, chainToM f.defMap v x rp = chainTo f v x rp
  | _, [] => rfl
  | x, k :: rp => by
    simp only [chainToM, chainTo, defMap_defStmt_eq]
    cases defStmt f x with
    | none => rfl
    | some s =>
      dsimp only
      rcases s with ⟨ds, i⟩
      cases ds with
      | nil => rfl
      | cons d rest =>
        cases rest with
        | cons _ _ => rfl
        | nil =>
          cases i with
          | extractConst o k' =>
            cases o <;> simp [chainToM_eq]
          | _ => rfl

def Fact.fieldM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (φ : Fact)
    (r o n : Nat) (ty : Ty) (x : Nat) : Bool :=
  φ.root == r && φ.off ≤ o && o + n ≤ φ.off + φ.len && Ty.hType structs H.sizeFuel φ.ty &&
    (fieldPath structs fieldFuel φ.ty (o - φ.off) ty).any fun p => chainToM dm φ.val x p.reverse

theorem Fact.fieldM_eq (structs : List (String × List Ty)) (f : HFunc) (φ : Fact) (r o n : Nat) (ty : Ty) (x : Nat) :
    φ.fieldM structs f.defMap r o n ty x = φ.field structs f r o n ty x := by
  simp only [Fact.fieldM, Fact.field, chainToM_eq]

def aggMatchM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (F : List Fact)
    (r o : Nat) (ty : Ty) (x : Nat) : Bool :=
  !Ty.value ty && match (dm.find? x).map (·.2.2) with
  | some s => match s.dsts, s.inst with
    | [(d, _)], .aggMake T args =>
      d == x && T == ty && match ty.fieldTys structs with
      | some fts => aggFieldsMatch structs F r o args fts
      | none => false
    | _, _ => false
  | none => false

theorem aggMatchM_eq (structs : List (String × List Ty)) (f : HFunc) (F : List Fact) (r o : Nat) (ty : Ty) (x : Nat) :
    aggMatchM structs f.defMap F r o ty x = aggMatch structs f F r o ty x := by
  simp only [aggMatchM, aggMatch, defMap_defStmt_eq]

def fwdAtM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (X : List (Nat × Nat))
    (F : List Fact) (s : HStmt) : Option (Nat × Operand) :=
  match loadOf s.inst, s.dsts with
  | some (a, ty), [(y, τ)] =>
    match accessM structs dm a ty with
    | some (r, o, n) =>
      if τ == ty && Ty.hType structs H.sizeFuel ty then
        ((X.lookup y).bind fun x =>
          if F.any (·.fieldM structs dm r o n ty x) || aggMatchM structs dm F r o ty x then some (y, .var x) else none) <|>
          (F.find? (·.at r o ty)).map fun φ => (y, φ.val)
      else none
    | none => none
  | _, _ => none

theorem fwdAtM_eq (structs : List (String × List Ty)) (f : HFunc) (X : List (Nat × Nat)) (F : List Fact) (s : HStmt) :
    fwdAtM structs f.defMap X F s = fwdAt structs f X F s := by
  simp only [fwdAtM, fwdAt, accessM_eq, Fact.fieldM_eq, aggMatchM_eq]

def scanBodyM (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt)) (P : Steps.NatMap Unit)
    (X : List (Nat × Nat)) (rm : Nat → Bool) : List Fact → List HStmt → List (Nat × Operand)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAtM structs dm X F s with
      | some (y, v) => if rm y then [(y, v)] else []
      | none => []) ++ scanBodyM structs dm P X rm (trWith (accessM structs dm) (rootOfM structs dm) (inPriv P) F s) ss

theorem scanBodyM_eq (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (X : List (Nat × Nat))
    (rm : Nat → Bool) : ∀ F ss, scanBodyM structs f.defMap P X rm F ss = scanBody structs f P X rm F ss
  | _, [] => rfl
  | F, s :: ss => by
    simp only [scanBodyM, scanBody, fwdAtM_eq, trWith_accessM_eq, scanBodyM_eq]

end Fe.Sonatina.Cfg.MemAvail
