import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# The object lowering (`s3/s4d`, pass `obj_lower`), objects tier

The check of Sonatina's `ObjectLowerToMemory` (`transform/aggregate/object.rs`) on a section, one
pass over all its functions: an `obj.alloc T` becomes `alloca T`, `obj.proj` and `obj.index` a `gep`
(`obj.index` a `zext` of a narrow index first), `obj.load` and `obj.store` an `mload` and `mstore`,
`obj.materialize.stack` is deleted and its result named by its operand, and the type `objref<T>`
becomes `*T` in signatures, results, phis and the struct table.  The struct table, the declared
types and the annotations change by `lowerTy`; nothing else does.

* **The output** of a function is the input's statement by statement: a window per `obj.*`
  instruction (`Cx.win`), every other statement with its operands renamed by the aliases of the deleted
  `obj.materialize.stack`s (`ren`, read off the input by `inferRen`: untrusted, and checked by the walk,
  which consumes exactly its entries) and its types lowered.
* **The values.**  An `objref<T>` that H's lazy `obj.index` has made out of bounds is an integer in the
  input and the pointer `gep` gives in the output, so the pass is a refinement only if no instruction
  tells the two apart: a value whose declared type has an `objref` in it (`hasRef`) is used only by
  `obj.*`, a call, a `return`, a phi, an `agg.make`, an `extract_value` and a `select`, each at the
  type the declarations say (`Cx.win`), and no `obj.load`, `obj.store` or `obj.materialize.stack` is at such a type.
* **Not accepted**: the 14 sites where the pass chooses the heap (`evm_malloc`), anything touching an
  enum (a function H cannot read, a struct table with other structs than the input's lowered),
  a struct table the pass changes (a struct with an `objref` field: the two-context tier, which comes
  back with the enums), an aggregate that holds a reference, `constref`, a call of a function that is not
  in the section with a reference in its signature, and an `obj.index` of an index that is neither
  `i256` nor narrower.  The accepted tier has one context: the struct table is the same on both sides
  and holds no reference, so a value of a type that holds a reference is an `objref<T>` or a plain pointer.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps

/-! ## Types -/

/-- The type the pass gives a type: `objref<T>` is `*T`. -/
def lowerTy : Ty → Ty
  | .objRef T => .ptr (lowerTy T)
  | .ptr T => .ptr (lowerTy T)
  | .array e n => .array (lowerTy e) n
  | .constRef T => .constRef (lowerTy T)
  | .int n => .int n
  | .struct n => .struct n
  | .unit => .unit
  | .enum n => .enum n

/-- The type names an `objref` or a `constref` (an enum is out of the tier: it may hold one). -/
def mentionsRef : Ty → Bool
  | .objRef _ | .constRef _ => true
  | .ptr T => mentionsRef T
  | .array e _ => mentionsRef e
  | .int _ | .struct _ | .unit => false
  | .enum _ => true

/-- A value of the type is or holds an object reference, through the struct table (by value, not
    through pointers); `fuel` bounds the nesting, and a type out of fuel has one. -/
def hasRef (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int _ => false
  | _, .unit => false
  | _, .objRef _ => true
  | _, .constRef _ => true
  | _, .enum _ => true
  | _, .ptr T => mentionsRef T
  | 0, _ => true
  | fuel + 1, .array e _ => hasRef structs fuel e
  | fuel + 1, .struct n => match structs.lookup n with
    | some fs => fs.any (hasRef structs fuel)
    | none => false

/-- The declared types the one-context tier takes: one that holds a reference is an `objref<_>` or a
    plain pointer (an aggregate by value that holds one is out). -/
def tierTy (structs : List (String × List Ty)) (T : Ty) : Bool :=
  match T with
  | .objRef _ | .ptr _ => true
  | _ => !hasRef structs sizeFuel T

def lowerDst (d : Nat × Ty) : Nat × Ty := (d.1, lowerTy d.2)

/-- The struct table the pass leaves a table: the same structs with their fields lowered. -/
def lowerTable (structs : List (String × List Ty)) : List (String × List Ty) :=
  structs.map fun (n, fs) => (n, fs.map lowerTy)

/-- The types an instruction names besides its operands. -/
def _root_.Fe.Sonatina.Inst.tys : Inst → List Ty
  | .sat _ _ _ ty | .cast _ _ ty | .mload _ ty | .mstore _ _ ty | .alloca ty => [ty]
  | _ => []

def _root_.Fe.Sonatina.H.HInst.tys : HInst → List Ty
  | .base i => i.tys
  | .gep ty .. | .truncNuw _ ty | .objAlloc ty | .objProj ty .. | .objIndex ty .. | .objLoad ty _
  | .objStore ty .. | .objMaterializeStack ty _ => [ty]
  | .aggMake ty args => ty :: args.filterMap fun a => match a with | .zero t => some t | .op _ => none
  | _ => []

def _root_.Fe.Sonatina.Inst.mapTy (g : Ty → Ty) : Inst → Inst
  | .sat op l r ty => .sat op l r (g ty)
  | .cast op a ty => .cast op a (g ty)
  | .mload a ty => .mload a (g ty)
  | .mstore a v ty => .mstore a v (g ty)
  | .alloca ty => .alloca (g ty)
  | i => i

def _root_.Fe.Sonatina.H.AggArg.mapTy (g : Ty → Ty) : AggArg → AggArg
  | .op o => .op o
  | .zero t => .zero (g t)

def _root_.Fe.Sonatina.H.HInst.mapTy (g : Ty → Ty) : HInst → HInst
  | .base i => .base (i.mapTy g)
  | .gep ty b idxs => .gep (g ty) b idxs
  | .truncNuw a ty => .truncNuw a (g ty)
  | .aggMake ty args => .aggMake (g ty) (args.map (AggArg.mapTy g))
  | i => i

/-- The statement the pass leaves one that is not an object instruction: the operands renamed by the
    aliases, the types lowered. -/
def lowerStmt (ren : List (Nat × Nat)) (s : HStmt) : HStmt :=
  ⟨s.dsts.map lowerDst, (s.inst.mapOps (renOp (S11a.renId ren))).mapTy lowerTy⟩

def lowerPhi (ren : List (Nat × Nat)) (φ : Phi) : Phi :=
  { mapPhi (renOp (S11a.renId ren)) φ with ty := lowerTy φ.ty }

/-! ## The windows -/

/-- What the matching reads of the input function: the struct table before, the signatures of the
    section's functions, the declared types, the aliases and the function's own results. -/
structure Cx where
  structs : List (String × List Ty)
  sigs : List (String × (List Ty × List Ty))
  decls : List (Nat × Ty)
  ren : List (Nat × Nat)
  rets : List Ty

/-- The type an operand is declared at (an immediate is an integer of its width). -/
def opTy (decls : List (Nat × Ty)) : Operand → Option Ty
  | .var x => decls.lookup x
  | .imm w _ => some (.int w)

namespace Cx

def refTy (cx : Cx) (T : Ty) : Bool := hasRef cx.structs sizeFuel T

def opTy' (cx : Cx) (o : Operand) : Option Ty := opTy cx.decls o

/-- The operand is declared at a type that holds a reference. -/
def refOp (cx : Cx) (o : Operand) : Bool :=
  match opTy cx.decls o with
  | some T => cx.refTy T
  | none => false

/-- A type that an object access spans some cells of: a zero-size access resolves to no range, whatever
    the pointer is. -/
def sizePos (cx : Cx) (ty : Ty) : Bool :=
  match H.sizeOf cx.structs sizeFuel ty with
  | some n => decide (0 < n)
  | none => false

/-- An immediate index fits its width. -/
def idxOk (_ : Cx) : Operand → Nat → Bool
  | .imm _ n, w => decide (n < 2 ^ w)
  | .var _, _ => true

/-- The operand renamed by the aliases. -/
def rn (cx : Cx) (o : Operand) : Operand := renOp (S11a.renId cx.ren) o

/-- The statement has a reference in a result, an operand or a type it names. -/
def involved (cx : Cx) (s : HStmt) : Bool :=
  s.dsts.any (cx.refTy ·.2) || s.inst.ops.any cx.refOp || s.inst.tys.any cx.refTy

/-- The statement is a call. -/
def isCall : HStmt → Bool
  | ⟨_, .base (.call ..)⟩ => true
  | _ => false

/-- The statement is checked by `refStmtOk`: one that names a reference, and every call (its arity and
    the callee's signature). -/
def needsCheck (cx : Cx) (s : HStmt) : Bool := cx.involved s || isCall s

/-- A call of a function of the section has as many arguments as the callee has parameters; one with a
    reference in its arguments, results or the callee's signature has exactly the callee's types. -/
def callOk (cx : Cx) (s : HStmt) (g : String) (args : List Operand) : Except String Unit :=
  match lookupN g cx.sigs with
  | none =>
    if args.any cx.refOp || s.dsts.any (cx.refTy ·.2) then
      .error "a reference passed to or returned by a function that is not in the section"
    else .ok ()
  | some (ps, rs) =>
    if args.any cx.refOp || s.dsts.any (cx.refTy ·.2) || ps.any cx.refTy || rs.any cx.refTy then
      if args.length == ps.length && (args.zip ps).all (fun (a, p) => cx.opTy' a == some p) &&
          s.dsts.map (·.2) == rs then .ok ()
      else .error "a call's arguments or results differ in type from the callee's"
    else if args.length == ps.length then .ok ()
    else .error "a call's argument count is not the callee's parameter count"

/-- A statement of the input that is not an object instruction, with a reference in it: a call or a
    `select`, with the types its declarations give. -/
def refStmtOk (cx : Cx) (s : HStmt) : Except String Unit :=
  match s.inst with
  | .base (.call g args) => cx.callOk s g args
  | .base (.select c a b) =>
    match cx.opTy' a with
    | some D =>
      if !cx.refOp c && cx.opTy' b == some D && s.dsts.map (·.2) == [D] then .ok ()
      else .error "a select of references of different types"
    | none => .error "a select of an undeclared value"
  | _ => .error "a reference in an instruction the pass does not lower"

/-- The window of one statement of the input at the head of the output: the rest of the output, the
    number of aliases (deleted `obj.materialize.stack`s) and the fresh `zext` results. -/
def win (cx : Cx) (s : HStmt) (out : List HStmt) : Except String (List HStmt × Nat × List Nat) :=
  match s.inst, s.dsts with
  | .objAlloc T, [(v, .objRef T₀)] =>
    match out with
    | s' :: rest =>
      if T₀ == T && decide (s' = ⟨[(v, .ptr (lowerTy T))], .base (.alloca (lowerTy T))⟩) then
        .ok (rest, 0, [])
      else match s'.inst with
        | .base (.malloc _) => .error "an object allocated in the heap"
        | _ => .error "an object allocation is not an alloca of the lowered type"
    | [] => .error "the output lacks a statement"
  | .objProj baseTy base idxs, [(v, .objRef R)] =>
    match out with
    | s' :: rest =>
      if cx.opTy' base == some (.objRef baseTy) && !idxs.any cx.refOp && !mentionsRef baseTy &&
          decide (s' = ⟨[(v, .ptr (lowerTy R))], .gep (.ptr (lowerTy baseTy)) (cx.rn base)
            (.imm 64 0 :: idxs.map cx.rn)⟩) then .ok (rest, 0, [])
      else .error "an object projection is not the gep of the lowered type"
    | [] => .error "the output lacks a statement"
  | .objIndex baseTy base idx, [(v, .objRef E)] =>
    match baseTy, cx.opTy' idx, out with
    | .array _ _, some (.int w), s₁ :: rest =>
      if cx.opTy' base == some (.objRef baseTy) then
        if w == 256 then
          if decide (s₁ = ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy baseTy)) (cx.rn base)
              [.imm 64 0, cx.rn idx]⟩) then .ok (rest, 0, [])
          else .error "an object index is not the gep of the lowered type"
        else if w < 256 && cx.idxOk idx w then match s₁.dsts, rest with
          | [(z, .int 256)], s₂ :: rest₂ =>
            if decide (s₁ = ⟨[(z, .int 256)], .base (.cast .zext (cx.rn idx) (.int 256))⟩) &&
                decide (s₂ = ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy baseTy)) (cx.rn base)
                  [.imm 64 0, .var z]⟩) then .ok (rest₂, 0, [z])
            else .error "a narrow object index is not a zext and a gep"
          | _, _ => .error "a narrow object index is not a zext and a gep"
        else .error "an object index of an index wider than i256, or an immediate out of its width"
      else .error "an object index of a value not declared as a reference to its array"
    | .array _ _, some _, _ => .error "an object index of an index that is not an integer, or the output lacks a statement"
    | _, _, _ => .error "an object index of a type that is not an array, or of an undeclared index"
  | .objLoad ty obj, [(v, ty₀)] =>
    match out with
    | s' :: rest =>
      if ty₀ == ty && cx.opTy' obj == some (.objRef ty) && !cx.refTy ty && cx.sizePos ty &&
          decide (s' = ⟨[(v, ty)], .base (.mload (cx.rn obj) ty)⟩) then .ok (rest, 0, [])
      else .error "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
    | [] => .error "the output lacks a statement"
  | .objStore ty obj val, [] =>
    match out with
    | s' :: rest =>
      if cx.opTy' obj == some (.objRef ty) && cx.opTy' val == some ty && !cx.refTy ty && cx.sizePos ty &&
          decide (s' = ⟨[], .base (.mstore (cx.rn obj) (cx.rn val) ty)⟩) then .ok (rest, 0, [])
      else .error "an object store is not an mstore of the same type, or of a type that holds a reference or spans no cell"
    | [] => .error "the output lacks a statement"
  | .objMaterializeStack ty (.var vO), [(vR, .ptr ty₀)] =>
    if ty₀ == ty && cx.decls.lookup vO == some (.objRef ty) && !cx.refTy ty &&
        cx.ren.lookup vR == some vO then .ok (out, 1, [])
    else .error "an obj.materialize.stack that is not an alias of a reference to a type with no reference"
  | .objAlloc _, _ | .objProj .., _ | .objIndex .., _ | .objLoad .., _ | .objStore .., _
  | .objMaterializeStack .., _ => .error "an object instruction of a shape the pass does not give"
  | .enumGetTag .., _ | .enumAssertVariantRef .., _ | .objStoreV .., _ =>
    .error "an enum instruction the tier has no window for"
  | _, _ =>
    match out with
    | s' :: rest =>
      if decide (s' = lowerStmt cx.ren s) then
        if cx.needsCheck s then
          match cx.refStmtOk s with
          | .ok () => .ok (rest, 0, [])
          | .error e => .error e
        else .ok (rest, 0, [])
      else .error "a statement differs"
    | [] => .error "the output lacks a statement"

/-- The statements of a block against the output's: the aliases consumed and the fresh results. -/
def body (cx : Cx) : List HStmt → List HStmt → Except String (Nat × List Nat)
  | [], [] => .ok (0, [])
  | [], _ :: _ => .error "the output has statements the input lacks"
  | s :: ss, out =>
    match cx.win s out with
    | .error e => .error e
    | .ok (rest, a, z) =>
      match body cx ss rest with
      | .error e => .error e
      | .ok (a', z') => .ok (a + a', z ++ z')

/-- A terminator names no reference, but a `ret`, which returns as many values as the function has results
    and, if a value or a result is or holds a reference, has the declared types. -/
def termOk (cx : Cx) : HTerm → Bool
  | .base (.ret ops) =>
    ops.length == cx.rets.length &&
      (if ops.any cx.refOp || cx.rets.any cx.refTy then
        (ops.zip cx.rets).all fun (o, r) => cx.opTy' o == some r
      else true)
  | t => !(t.ops.any cx.refOp)

/-- A block against the output's: its phis, statements and terminator. -/
def block (cx : Cx) (b b' : HBlock) : Except String (Nat × List Nat) :=
  if b.id != b'.id then .error "block ids differ"
  else if b'.phis != b.phis.map (lowerPhi cx.ren) then .error "phis differ"
  else if !(b.phis.all fun φ =>
      if cx.refTy φ.ty then φ.incoming.all fun q => cx.opTy' q.1 == some φ.ty
      else φ.incoming.all fun q => !cx.refOp q.1) then
    .error "a phi takes a value of another reference type than its own"
  else if !decide (b'.term = b.term.mapOps (renOp (S11a.renId cx.ren))) then .error "a terminator differs"
  else
    if !cx.termOk b.term then .error "a reference in a terminator, or a return of the wrong type"
    else body cx b.body b'.body

def blocks (cx : Cx) : List HBlock → List HBlock → Except String (Nat × List Nat)
  | [], [] => .ok (0, [])
  | b :: bs, b' :: bs' =>
    match cx.block b b' with
    | .error e => .error e
    | .ok (a, z) =>
      match blocks cx bs bs' with
      | .error e => .error e
      | .ok (a', z') => .ok (a + a', z ++ z')
  | _, _ => .error "blocks differ"

end Cx

/-- The aliases of a function: each `obj.materialize.stack`'s result and its operand, in the blocks the
    entry reaches (one in a block it does not reach has no alias, so that the function is refused). -/
def inferRen (f : HFunc) : List (Nat × Nat) :=
  let reach := f.dom.reach
  (f.blocks.filter fun b => (reach.find? b.id).isSome).flatMap fun b => b.body.filterMap fun s =>
    match s.dsts, s.inst with
    | [(vR, _)], .objMaterializeStack _ (.var vO) => some (vR, vO)
    | _, _ => none

/-- Why the pair `(f, f')` is not the pass's rewrite of `f`: `structs` is the section's table before,
    `sigs` the signatures of its functions. -/
def whyFn (structs : List (String × List Ty)) (sigs : List (String × (List Ty × List Ty)))
    (f f' : HFunc) : Except String Unit :=
  if f'.name != f.name then .error "function name"
  else if f'.params != f.params.map lowerDst then .error "the parameters are not the input's lowered"
  else if f'.rets != f.rets.map lowerTy then .error "the results are not the input's lowered"
  else if !((f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2)).all (tierTy structs)) then
    .error "an aggregate holds a reference"
  else
    let ren := inferRen f
    let cx : Cx := ⟨structs, sigs, f.decls, ren, f.rets⟩
    match cx.blocks f.blocks f'.blocks with
    | .error e => .error e
    | .ok (a, zs) =>
      if ren.length != a || !(ren.map (·.1)).Nodup || !(ren.all fun p => (ren.lookup p.2).isNone) then
        .error "the aliases are not those of the deleted statements"
      else if !zs.Nodup || !(zs.all fun z => f.decls.lookup z == none && (ren.lookup z).isNone && ren.all (·.2 != z)) then
        .error "a zext result is not fresh"
      else if !hPre f then .error "the input is not in strict SSA form"
      else .ok ()

/-- The signatures of a section's functions. -/
def sigsOf (S : HSection) : List (String × (List Ty × List Ty)) :=
  S.module.funcs.map fun f => (f.name, (f.params.map (·.2), f.rets))

/-- Why `S'` is not the pass's rewrite of `S` before looking at the functions: the same entry,
    symbols, fixed limit, globals, function names and struct table, which holds no reference. -/
def whyHead (S S' : HSection) : Option String :=
  if S'.entry != S.entry then some "the entry differs"
  else if S'.symbols != S.symbols then some "the symbols differ"
  else if S'.module.fixedLimit != S.module.fixedLimit then some "the fixed memory limit differs"
  else if S'.module.globals != S.module.globals then some "the globals differ"
  else if S'.module.structs.map (·.1) != S.module.structs.map (·.1) then
    some "the struct table gains or loses a struct (enum lowering)"
  else if S'.module.structs != S.module.structs then
    some "the struct table changes (a struct holds an objref: the two-context tier)"
  else if lowerTable S.module.structs != S.module.structs then
    some "the struct table holds an objref the pass leaves"
  else if S'.module.funcs.map (·.name) != S.module.funcs.map (·.name) then some "the functions differ"
  else if S.module.funcs.any (fun f => f.name == S.entry && !f.params.isEmpty) then
    some "the entry takes parameters"
  else if !nodupN (S.module.funcs.map (·.name)) then some "two functions have one name"
  else none

/-- Why `S'` is not the pass's rewrite of `S`: the head, and every pair of functions accepted. -/
def whySec (S S' : HSection) : Option String :=
  match whyHead S S' with
  | some e => some e
  | none =>
    let sigs := sigsOf S
    (S.module.funcs.zip S'.module.funcs).findSome? fun (f, f') =>
      match whyFn S.module.structs sigs f f' with
      | .error e => some s!"{f.name}: {e}"
      | .ok () => none

def checkSec (S S' : HSection) : Bool := (whySec S S').isNone

/-- The step on both sections of an object: the object before and after. -/
def check (h h' : H.Object) : Bool := checkSec h.init h'.init && checkSec h.runtime h'.runtime

/-! ## The step in the frame's form

The accepted tier changes no declaration (the table is the same, the globals and the limit are the
input's), and no function is added or dropped: the object before the pass is the object after it with
the functions the step lists put back (`HSection.update`, by name), as for the ABI expansion. -/

def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := (whySec (S'.updateF pre) S').isNone

/-- The step on both sections of the object after the pass. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.ObjLower
