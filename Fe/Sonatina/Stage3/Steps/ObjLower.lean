import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Stage3.Steps.ObjLowerGen
import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# The object lowering (`s3/s4d`, `s3/enumtier`, pass `obj_lower`)

The check of Sonatina's `ObjectLowerToMemory` (`transform/aggregate/object.rs`) on a section, one
pass over all its functions: an `obj.alloc T` becomes `alloca T`, `obj.proj` and `obj.index` a `gep`
(`obj.index` a `zext` of a narrow index first), `obj.load` and `obj.store` an `mload` and `mstore`,
`obj.materialize.stack` is deleted and its result named by its operand, and the type `objref<T>`
becomes `*T` in signatures, results, phis and the struct table.  Each enum becomes a struct of its tag and the
payload parts its variants share (`enum_lowering.rs`, `ObjLowerLayout`): the struct table gains one struct per
enum the functions use, the enum instructions become short runs of statements (`ObjLowerGen`), and the type `@E`
is that struct.

* **The output** of a function is the input's statement by statement: a window per `obj.*` and `enum.*`
  instruction (`Cx.win`), every other statement with its operands renamed (`ren`, read off the input and the output by
  `inferRen`: untrusted, and checked by the walk, which consumes exactly its entries) and its types lowered.  The
  windows that end in a value of the output's (`enum.make`, `enum.tag`, `enum.is_variant`, `enum.extract`,
  `enum.get_tag`, `enum.proj`) give the input's result the id of that value; the deleted `obj.materialize.stack`
  and `enum.assert_variant_ref` name theirs by their operand's.
* **The values.**  An `objref<T>` that H's lazy `obj.index` has made out of bounds is an integer in the
  input and the pointer `gep` gives in the output, so the pass is a refinement only if no instruction
  tells the two apart: a value whose declared type has an `objref` in it (`hasRef`) or names an enum (`mentionsEnum`)
  is used only by `obj.*` and `enum.*`, a call, a `return`, a phi, an `agg.make`, an `extract_value` and a `select`,
  each at the type the declarations say (`Cx.win`).
* **Not accepted**: the 14 sites where the pass chooses the heap (`evm_malloc`), an aggregate that holds a
  reference, `constref`, a call of a function that is not in the section with a reference or an enum in its
  signature, a function that names a struct the pass leaves unlowered (dead), a live `obj.store`, `obj.load` or
  `enum.make` at an enum that holds a reference, and an `obj.index` of an index that is neither `i256` nor narrower.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps

/-! ## Types -/

/-- The type names an `objref` or a `constref` (an enum does not name one, though its payload may hold one:
    `hasRef`). -/
def mentionsRef : Ty → Bool
  | .objRef _ | .constRef _ => true
  | .ptr T => mentionsRef T
  | .array e _ => mentionsRef e
  | .int _ | .struct _ | .unit | .enum _ => false

/-- A value of the type is or holds an object reference, through the struct table and the payloads of enums (by value,
    not through pointers); `fuel` bounds the nesting, and a type out of fuel has one. -/
def hasRef (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int _ => false
  | _, .unit => false
  | _, .objRef _ => true
  | _, .constRef _ => true
  | _, .ptr T => mentionsRef T
  | 0, _ => true
  | fuel + 1, .array e _ => hasRef structs fuel e
  | fuel + 1, .struct n => match structs.lookup n with
    | some fs => fs.any (hasRef structs fuel)
    | none => false
  | fuel + 1, .enum e => match enumVariants structs e with
    | some vs => vs.any (·.any (hasRef structs fuel))
    | none => true

/-- A value of the type is or holds an enum, by value. -/
def hasEnum (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .enum _ => true
  | _, .int _ => false
  | _, .unit => false
  | _, .objRef _ => false
  | _, .constRef _ => false
  | _, .ptr _ => false
  | 0, _ => true
  | fuel + 1, .array e _ => hasEnum structs fuel e
  | fuel + 1, .struct n => match structs.lookup n with
    | some fs => fs.any (hasEnum structs fuel)
    | none => false

/-- An enum is named anywhere in the type: by value or through a pointer, in a struct or an array. -/
def mentionsEnum (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .enum _ => true
  | _, .int _ => false
  | _, .unit => false
  | 0, _ => true
  | fuel + 1, .ptr T | fuel + 1, .objRef T | fuel + 1, .constRef T => mentionsEnum structs fuel T
  | fuel + 1, .array e _ => mentionsEnum structs fuel e
  | fuel + 1, .struct n => match structs.lookup n with
    | some fs => fs.any (mentionsEnum structs fuel)
    | none => false

/-- Every enum the type names is lowered by the pass (`em`). -/
def enumMapped (structs : List (String × List Ty)) (em : EnumMap) : Nat → Ty → Bool
  | _, .enum e => (em.lookup e).isSome
  | _, .int _ => true
  | _, .unit => true
  | 0, _ => false
  | fuel + 1, .ptr T | fuel + 1, .objRef T | fuel + 1, .constRef T => enumMapped structs em fuel T
  | fuel + 1, .array e _ => enumMapped structs em fuel e
  | fuel + 1, .struct n => match structs.lookup n with
    | some fs => fs.all (enumMapped structs em fuel)
    | none => true

/-- The type reaches a struct the pass leaves unlowered (`dead`), through pointers, arrays and the struct table. -/
def reachesDead (structs : List (String × List Ty)) (dead : List String) : Nat → Ty → Bool
  | _, .int _ => false
  | _, .unit => false
  | _, .enum _ => false
  | 0, _ => true
  | fuel + 1, .ptr T | fuel + 1, .objRef T | fuel + 1, .constRef T => reachesDead structs dead fuel T
  | fuel + 1, .array e _ => reachesDead structs dead fuel e
  | fuel + 1, .struct n =>
    dead.contains n || match structs.lookup n with
      | some fs => fs.any (reachesDead structs dead fuel)
      | none => false

/-- The type is lowered consistently by `tableOk`'s result: no dead struct or enum entry by value, every enum of the
    map, and `constref`'s pointee unchanged (`Ty.live` of `ObjLowerFits` is this, `live_eq`). -/
def liveTy (structs : List (String × List Ty)) (em : EnumMap) (dead : List String) : Nat → Ty → Bool
  | _, .int _ | _, .ptr _ | _, .objRef _ | _, .unit => true
  | _, .constRef U => lowerTyE em U == U
  | 0, _ => false
  | fuel + 1, .array e _ => liveTy structs em dead fuel e
  | fuel + 1, .struct n =>
    !dead.contains n && !isEnumTableEntry structs n &&
      match structs.lookup n with
      | some fs => fs.all (liveTy structs em dead fuel)
      | none => false
  | fuel + 1, .enum E =>
    (em.lookup E).isSome &&
      match enumVariants structs E with
      | some vss => vss.all (·.all (liveTy structs em dead fuel))
      | none => false

/-- The declared types the tier takes: an `objref<_>` or a plain pointer to a type whose enums the pass lowers, and
    any other type that holds no reference (an aggregate by value that holds one is out) and whose enums it lowers;
    each is live. -/
def tierTy (structs : List (String × List Ty)) (em : EnumMap) (dead : List String) (T : Ty) : Bool :=
  liveTy structs em dead sizeFuel T &&
    match T with
    | .objRef U | .ptr U => enumMapped structs em sizeFuel U
    | _ => !hasRef structs sizeFuel T && enumMapped structs em sizeFuel T

def lowerDst (em : EnumMap) (d : Nat × Ty) : Nat × Ty := (d.1, lowerTyE em d.2)

/-- The types an instruction names besides its operands. -/
def _root_.Fe.Sonatina.Inst.tys : Inst → List Ty
  | .sat _ _ _ ty | .cast _ _ ty | .mload _ ty | .mstore _ _ ty | .alloca ty => [ty]
  | _ => []

def _root_.Fe.Sonatina.H.HInst.tys : HInst → List Ty
  | .base i => i.tys
  | .gep ty .. | .truncNuw _ ty | .objAlloc ty | .objProj ty .. | .objIndex ty .. | .objLoad ty _
  | .objStore ty .. | .objStoreV ty .. | .objMaterializeStack ty _ => [ty]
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

/-- The statement the pass leaves one that is not an object or an enum instruction: the operands renamed by the
    aliases, the types lowered. -/
def lowerStmt (em : EnumMap) (ren : List (Nat × Nat)) (s : HStmt) : HStmt :=
  ⟨s.dsts.map (lowerDst em), (s.inst.mapOps (renOp (S11a.renId ren))).mapTy (lowerTyE em)⟩

def lowerPhi (em : EnumMap) (ren : List (Nat × Nat)) (φ : Phi) : Phi :=
  { mapPhi (renOp (S11a.renId ren)) φ with ty := lowerTyE em φ.ty }

/-- The two statements are an `enum.make` and the `obj.store` of its result: the pass folds them into the stores of the
    variant's fields and tag, and the output never binds the result. -/
def isFoldPair (s s₂ : HStmt) : Bool :=
  match s.inst, s.dsts, s₂.inst, s₂.dsts with
  | .enumMake .., [(v, _)], .objStoreV _ _ (.var v₂), [] => v == v₂
  | _, _, _, _ => false

/-- The results of the folded `enum.make`s of the statements. -/
def foldIdsOf : List HStmt → List Nat
  | s :: s₂ :: ss => (if isFoldPair s s₂ then s.dsts.map (·.1) else []) ++ foldIdsOf (s₂ :: ss)
  | _ => []

/-- The results of the folded `enum.make`s of the function. -/
def foldIds (f : HFunc) : List Nat := f.blocks.flatMap fun b => foldIdsOf b.body

/-- Every immediate of the function fits its width (the reader enforces it; a function built by hand might not). -/
def immOk (f : HFunc) : Bool :=
  let ok : Operand → Bool
    | .imm w n => widths.contains w && decide (n < 2 ^ w)
    | .var _ => true
  f.blocks.all fun b => b.phis.all (fun φ => φ.incoming.all (ok ·.1)) && b.body.all (fun s => s.inst.ops.all ok) &&
    b.term.ops.all ok

/-! ## The windows -/

/-- The instruction is one whose window ends in a value of the output's, named for its result by `ren`. -/
def _root_.Fe.Sonatina.H.HInst.isFresh : HInst → Bool
  | .enumMake .. | .enumTag .. | .enumIsVariant .. | .enumExtract .. | .enumGetTag .. | .enumProj .. => true
  | _ => false

/-- What the matching reads of the input function: the struct tables before and after, the enums the pass lowers
    with their layouts, the signatures of the section's functions, the declared types, the aliases and fresh results
    (`ren`), the function's own results and the number of reads of each value. -/
structure Cx where
  structs : List (String × List Ty)
  structs' : List (String × List Ty)
  em : EnumMap
  les : List LoweredEnum
  /-- The structs the pass leaves unlowered. -/
  dead : List String
  sigs : List (String × (List Ty × List Ty))
  decls : List (Nat × Ty)
  ren : List (Nat × Nat)
  rets : List Ty
  /-- The results of the function's folded `enum.make`s: the output binds none of them, and only their stores read them. -/
  foldIds : List Nat
  /-- The results of the function's statements whose window ends in a value of the output's. -/
  fdefs : List Nat

/-- The type an operand is declared at (an immediate is an integer of its width). -/
def opTy (decls : List (Nat × Ty)) : Operand → Option Ty
  | .var x => decls.lookup x
  | .imm w _ => some (.int w)

namespace Cx

/-- The type the pass gives a type. -/
def lt (cx : Cx) : Ty → Ty := lowerTyE cx.em

/-- A type that holds a reference or names an enum: values of it are not scalars the pass leaves alone. -/
def refTy (cx : Cx) (T : Ty) : Bool := hasRef cx.structs sizeFuel T || mentionsEnum cx.structs sizeFuel T

def opTy' (cx : Cx) (o : Operand) : Option Ty := opTy cx.decls o

/-- The operand is declared at a type that holds a reference or names an enum. -/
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

/-- The field of `agg.make` or `enum.make` renamed. -/
def rnArg (cx : Cx) (a : AggArg) : AggArg := a.mapOp cx.rn

/-- An id the output may define in a window: no declaration of the input, no key and no target of `ren`. -/
def fresh (cx : Cx) (y : Nat) : Bool :=
  cx.decls.lookup y == none && (cx.ren.lookup y).isNone && cx.ren.all (·.2 != y)

/-- The layout of the enum `E`. -/
def leOf (cx : Cx) (E : String) : Option LoweredEnum := cx.les.find? (·.enumName == E)

/-- The layout of the enum `E` and the field types of its variant `V` (before the pass), where the enum holds no
    reference, its lowered struct is `E`'s in the map, its tag is the table's, and the layout's fields of `V` are
    the variant's fields lowered, and the variant's index fits the tag. -/
def variant (cx : Cx) (E : String) (V : Nat) : Option (LoweredEnum × List Ty) :=
  match cx.leOf E, enumVariants cx.structs E with
  | some le, some vss =>
    match vss[V]?, le.fields[V]? with
    | some tys, some wfs =>
      if !hasRef cx.structs sizeFuel (.enum E) && cx.em.lookup E == some le.loweredName &&
          enumTagBits cx.structs E == some le.tagBits && wfs.map (·.2) == tys.map cx.lt &&
          decide (V < 2 ^ le.tagBits) then some (le, tys)
      else none
    | _, _ => none
  | _, _ => none

/-- The layout of the enum `E` and its tag's width, for the instructions that read no payload. -/
def tagged (cx : Cx) (E : String) (W : Nat) : Option LoweredEnum :=
  match cx.leOf E with
  | some le =>
    if cx.em.lookup E == some le.loweredName && enumTagBits cx.structs E == some le.tagBits && le.tagBits == W &&
        (enumVariants cx.structs E).isSome then some le
    else none
  | none => none

/-- An argument of `enum.make` or `agg.make` is a value of the field's type, or a `zero.T` of it that holds no
    enum and no reference. -/
def argOk (cx : Cx) (F : Ty) : AggArg → Bool
  | .op x => cx.opTy' x == some F
  | .zero t => t == F && !hasEnum cx.structs sizeFuel t && !hasRef cx.structs sizeFuel t

def argsOk (cx : Cx) (args : List AggArg) (tys : List Ty) : Bool :=
  args.length == tys.length && (args.zip tys).all fun (a, F) => cx.argOk F a

/-- A constant-data instruction: it reads the context's globals, which `obj_lower` leaves to a pass that comes after it
    (`const_data` has run: none is left, and the checker refuses one). -/
def _root_.Fe.Sonatina.H.HInst.isConst : HInst → Bool
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => true
  | _ => false

/-- The statement has a reference or an enum in a result, an operand or a type it names, or reads constant data
    (whose types the declarations alone give). -/
def involved (cx : Cx) (s : HStmt) : Bool :=
  s.dsts.any (cx.refTy ·.2) || s.inst.ops.any cx.refOp || s.inst.tys.any cx.refTy || s.inst.isConst

/-- The statement is a call. -/
def isCall : HStmt → Bool
  | ⟨_, .base (.call ..)⟩ => true
  | _ => false

/-- The statement is checked by `refStmtOk`: one that names a reference or an enum, and every call (its arity and
    the callee's signature). -/
def needsCheck (cx : Cx) (s : HStmt) : Bool := cx.involved s || isCall s

/-- A call of a function of the section has as many arguments as the callee has parameters; one with a
    reference or an enum in its arguments, results or the callee's signature has exactly the callee's types. -/
def callOk (cx : Cx) (s : HStmt) (g : String) (args : List Operand) : Except String Unit :=
  match lookupN g cx.sigs with
  | none =>
    if args.any cx.refOp || s.dsts.any (cx.refTy ·.2) then
      .error "a reference or an enum passed to or returned by a function that is not in the section"
    else .ok ()
  | some (ps, rs) =>
    if args.any cx.refOp || s.dsts.any (cx.refTy ·.2) || ps.any cx.refTy || rs.any cx.refTy then
      if args.length == ps.length && (args.zip ps).all (fun (a, p) => cx.opTy' a == some p) &&
          s.dsts.map (·.2) == rs then .ok ()
      else .error "a call's arguments or results differ in type from the callee's"
    else if args.length == ps.length then .ok ()
    else .error "a call's argument count is not the callee's parameter count"

/-- A statement of the input that is not an object or enum instruction, with a reference or an enum in it: a call, a
    `select`, an `agg.make` or an `extract_value` of an aggregate that holds no reference, with the types its
    declarations give. -/
def refStmtOk (cx : Cx) (s : HStmt) : Except String Unit :=
  match s.inst, s.dsts with
  | .base (.call g args), _ => cx.callOk s g args
  | .base (.select c a b), _ =>
    match cx.opTy' a with
    | some D =>
      if !cx.refOp c && cx.opTy' b == some D && s.dsts.map (·.2) == [D] then .ok ()
      else .error "a select of references of different types"
    | none => .error "a select of an undeclared value"
  | .aggMake T args, [(_, T₀)] =>
    match T, T.fieldTys cx.structs with
    | .struct _, some ftys | .array _ _, some ftys =>
      if T₀ == T && !hasRef cx.structs sizeFuel T && Ty.vType cx.structs sizeFuel T && cx.argsOk args ftys then
        if liveTy cx.structs cx.em cx.dead sizeFuel T then .ok ()
        else .error "an agg.make of a type that names an enum or a struct the pass leaves unlowered"
      else .error "an agg.make of an aggregate that holds a reference, or of arguments that are not its fields"
    | _, _ => .error "an agg.make of a type that is no struct or array"
  | .extractConst a k, [(_, F)] =>
    match cx.opTy' a with
    | some T =>
      match T, T.fieldTys cx.structs with
      | .struct _, some ftys | .array _ _, some ftys =>
        if !hasRef cx.structs sizeFuel T && ftys[k]? == some F then .ok ()
        else .error "an extract_value of an aggregate that holds a reference, or of a field of another type"
      | _, _ => .error "an extract_value of a type that is no struct or array"
    | none => .error "an extract_value of an undeclared value"
  | _, _ => .error "a reference or an enum in an instruction the pass does not lower"

/-- The statements a generator emits against the head of the output: the generator's result, the statements, the rest
    of the output and the ids it took (the results of those statements).  The generator is run twice, the second time
    on exactly the ids it took, so that nothing is left over. -/
def gen {α : Type} (g : GM α) (out : List HStmt) : Except String (α × List HStmt × List HStmt × List Nat) :=
  let ids := out.flatMap fun s => s.dsts.map (·.1)
  match g.run ids with
  | .error e => .error e
  | .ok (_, _, left) =>
    let used := ids.take (ids.length - left.length)
    match g.run used with
    | .error e => .error e
    | .ok (a, stmts, left') =>
      if left'.isEmpty && decide (out.take stmts.length = stmts) && decide used.Nodup then
        .ok (a, stmts, out.drop stmts.length, used)
      else .error "the output is not the statements the pass emits"

/-- The window of a statement that ends in a fresh value: the statements the generator emits are the head of the
    output, and the input's result `v` stands for the value they end in.  `ops` are the operands the generator reads:
    none is the value the window ends in (they are read before it is written, and by no other statement of the window,
    whose ids are fresh). -/
def freshWin (cx : Cx) (v : Nat) (ops : List Operand) (g : GM Operand) (out : List HStmt) :
    Except String (List HStmt × List Nat) :=
  match gen g out with
  | .error e => .error e
  | .ok (.var z, _, rest, zs) =>
    if cx.ren.lookup v == some z && zs.contains z && cx.decls.lookup z == none && (zs.filter (· != z)).all cx.fresh &&
        ops.all (fun o => decide (o ≠ .var z)) then
      .ok (rest, [v])
    else .error "the result of an enum window is not the alias of the input's result"
  | .ok (.imm .., _, _, _) => .error "an enum window that ends in an immediate"

/-- `enum.make` unfolded. -/
def winMake (cx : Cx) (v : Nat) (E : String) (V : Nat) (args : List AggArg) (out : List HStmt) :
    Except String (List HStmt × List Nat) :=
  match cx.variant E V with
  | none => .error "an enum.make of a variant the layout lacks, or of an enum that holds a reference"
  | some (le, tys) =>
    if cx.argsOk args tys then cx.freshWin v ((args.map cx.rnArg).filterMap AggArg.operand?) (enumMakeG cx.structs' le V (args.map cx.rnArg)) out
    else .error "the arguments of an enum.make are not the variant's fields"

/-- The operands are no value of a folded `enum.make`. -/
def noFold (cx : Cx) (os : List Operand) : Bool :=
  os.all fun o => match o with
    | .var x => !cx.foldIds.contains x
    | .imm .. => true

/-- The pair `enum.make; obj.storeV` the pass folds into the stores of the variant's fields and tag. -/
def isFold (_ : Cx) (s s₂ : HStmt) : Bool := isFoldPair s s₂

/-- The folded store `enum.make @E #V a₀ …; obj.store o v` (`v` read only there). -/
def winFold (cx : Cx) (s s₂ : HStmt) (out : List HStmt) : Except String (List HStmt) :=
  match s.inst, s.dsts, s₂.inst, s₂.dsts with
  | .enumMake E V args, [(v, .enum E₀)], .objStoreV T o (.var v₂), [] =>
    if E₀ == E && v₂ == v && T == .enum E && (cx.ren.lookup v).isNone && cx.noFold [o] &&
        cx.opTy' o == some (.objRef T) then
      match cx.variant E V with
      | none => .error "a folded store of a variant the layout lacks, or of an enum that holds a reference"
      | some (le, tys) =>
        if cx.argsOk args tys then
          if liveTy cx.structs cx.em cx.dead sizeFuel (.enum E) && Ty.vType cx.structs sizeFuel (.enum E) then
            match gen (enumWriteG cx.structs' le (cx.rn o) V (args.map cx.rnArg)) out with
            | .error e => .error e
            | .ok (_, _, rest, zs) =>
              if zs.all cx.fresh then .ok rest else .error "a folded store defines an id that is not fresh"
          else .error "a folded store of an enum the pass leaves unlowered, or that is no value type"
        else .error "the arguments of an enum.make are not the variant's fields"
    else .error "an enum.make and the store of it are not a fold"
  | _, _, _, _ => .error "an enum.make and the store of it are not a fold"

/-- The path of projection indices stays in structs at immediate indices and arrays at any, never entering an enum
    or a scalar. -/
def pathOk (cx : Cx) : Nat → Ty → List Operand → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, T, i :: is =>
    match T, T.fieldTys cx.structs with
    | .array e _, some _ => pathOk cx fuel e is
    | .struct _, some fs =>
      match i with
      | .imm _ k => match fs[k]? with
        | some F => pathOk cx fuel F is
        | none => false
      | .var _ => false
    | _, _ => false

/-- The type has a size and is lowered consistently by `tableOk`'s result: what an instruction that works behind a
    reference to the type needs of it (the declared `objref<P>` says nothing of `P`, and at the fuel boundary the
    lowered type can have a size the input's has not). -/
def pteeOk (cx : Cx) (P : Ty) : Bool :=
  (H.sizeOf cx.structs sizeFuel P).isSome && liveTy cx.structs cx.em cx.dead sizeFuel P

/-- The type an instruction names behind the reference it takes (`obj.proj`, `obj.index`, `enum.proj`, `enum.get_tag`,
    `enum.assert_variant_ref`; `obj.alloc` checks its own). -/
def _root_.Fe.Sonatina.H.HInst.pointee : HInst → Option Ty
  | .objProj baseTy .. | .objIndex baseTy .. => some baseTy
  | .enumGetTag E .. | .enumAssertVariantRef E .. | .enumProj E .. => some (.enum E)
  | _ => none

def pteeInst (cx : Cx) (i : HInst) : Bool :=
  match i.pointee with
  | some P => cx.pteeOk P
  | none => true

/-- What a statement the pass keeps (it is no object or enum instruction) needs of the types it names besides
    `refStmtOk`: those of a statement the checker does not look into are lowered consistently (the declarations
    give the result and operand types, not the type of an `mload`, an `alloca`, a `cast`, a `gep`), and a `gep`
    through a pointer goes through structs and arrays only (`pathOk`), in a type lowered consistently. -/
def keptOk (cx : Cx) (s : HStmt) : Bool :=
  (cx.needsCheck s || s.inst.tys.all (liveTy cx.structs cx.em cx.dead sizeFuel)) &&
    match s.inst with
    | .gep (.ptr P) _ (_ :: rest) => liveTy cx.structs cx.em cx.dead sizeFuel P && cx.pathOk sizeFuel P rest
    | _ => true

/-- The window of one statement of the input at the head of the output: the rest of the output, the
    ids of the input's results that `ren` renames (those of deleted `obj.materialize.stack`s and
    `enum.assert_variant_ref`s, and the result of a window that ends in a value of the output's).  The ids a window
    defines are fresh (`Cx.fresh`), but the last result of one that the input's result stands for, which is no
    declaration and no key. -/
def winCore (cx : Cx) (s : HStmt) (out : List HStmt) : Except String (List HStmt × List Nat) :=
  match s.inst, s.dsts with
  | .objAlloc T, [(v, .objRef T₀)] =>
    match out with
    | s' :: rest =>
      if T₀ == T && decide (s' = ⟨[(v, .ptr (cx.lt T))], .base (.alloca (cx.lt T))⟩) then
        if (H.sizeOf cx.structs sizeFuel T).isSome && liveTy cx.structs cx.em cx.dead sizeFuel T then .ok (rest, [])
        else .error "an object allocated at a type with no size, or one the pass leaves unlowered"
      else match s'.inst with
        | .base (.malloc _) => .error "an object allocated in the heap"
        | _ => .error "an object allocation is not an alloca of the lowered type"
    | [] => .error "the output lacks a statement"
  | .objProj baseTy base idxs, [(v, .objRef R)] =>
    match out with
    | s' :: rest =>
      if cx.opTy' base == some (.objRef baseTy) && !idxs.any cx.refOp && !mentionsRef baseTy &&
          cx.pathOk sizeFuel baseTy idxs &&
          decide (s' = ⟨[(v, .ptr (cx.lt R))], .gep (.ptr (cx.lt baseTy)) (cx.rn base)
            (.imm 64 0 :: idxs.map cx.rn)⟩) then .ok (rest, [])
      else .error "an object projection is not the gep of the lowered type"
    | [] => .error "the output lacks a statement"
  | .objIndex baseTy base idx, [(v, .objRef E)] =>
    match baseTy, cx.opTy' idx, out with
    | .array _ _, some (.int w), s₁ :: rest =>
      if cx.opTy' base == some (.objRef baseTy) then
        if w == 256 then
          if decide (s₁ = ⟨[(v, .ptr (cx.lt E))], .gep (.ptr (cx.lt baseTy)) (cx.rn base)
              [.imm 64 0, cx.rn idx]⟩) then .ok (rest, [])
          else .error "an object index is not the gep of the lowered type"
        else if w < 256 && cx.idxOk idx w then match s₁.dsts, rest with
          | [(z, .int 256)], s₂ :: rest₂ =>
            if decide (s₁ = ⟨[(z, .int 256)], .base (.cast .zext (cx.rn idx) (.int 256))⟩) &&
                decide (s₂ = ⟨[(v, .ptr (cx.lt E))], .gep (.ptr (cx.lt baseTy)) (cx.rn base)
                  [.imm 64 0, .var z]⟩) then
              if cx.fresh z then .ok (rest₂, []) else .error "a zext result is not fresh"
            else .error "a narrow object index is not a zext and a gep"
          | _, _ => .error "a narrow object index is not a zext and a gep"
        else .error "an object index of an index wider than i256, or an immediate out of its width"
      else .error "an object index of a value not declared as a reference to its array"
    | .array _ _, some _, _ => .error "an object index of an index that is not an integer, or the output lacks a statement"
    | _, _, _ => .error "an object index of a type that is not an array, or of an undeclared index"
  | .objLoad ty obj, [(v, ty₀)] =>
    match out with
    | s' :: rest =>
      if ty₀ == ty && cx.opTy' obj == some (.objRef ty) && !hasRef cx.structs sizeFuel ty &&
          Ty.vType cx.structs sizeFuel ty && cx.sizePos ty &&
          decide (s' = ⟨[(v, cx.lt ty)], .base (.mload (cx.rn obj) (cx.lt ty))⟩) then .ok (rest, [])
      else .error "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
    | [] => .error "the output lacks a statement"
  | .objStore ty obj val, [] =>
    match out with
    | s' :: rest =>
      if cx.opTy' obj == some (.objRef ty) && cx.opTy' val == some ty && !hasRef cx.structs sizeFuel ty &&
          cx.sizePos ty && decide (s' = ⟨[], .base (.mstore (cx.rn obj) (cx.rn val) (cx.lt ty))⟩) then
        if Ty.hType cx.structs sizeFuel ty then .ok (rest, [])
        else .error "an object store at a type that is not a raw type (an enum is stored by objStoreV)"
      else .error "an object store is not an mstore of the same type, or of a type that holds a reference or spans no cell"
    | [] => .error "the output lacks a statement"
  | .objMaterializeStack ty (.var vO), [(vR, .ptr ty₀)] =>
    if ty₀ == ty && cx.decls.lookup vO == some (.objRef ty) && !cx.refTy ty &&
        cx.ren.lookup vR == some (S11a.renId cx.ren vO) &&
        ((cx.ren.lookup vO).isNone || cx.fdefs.contains vO) then .ok (out, [vR])
    else .error "an obj.materialize.stack that is not an alias of a reference to a type with no reference or enum"
  | .objAlloc _, _ | .objProj .., _ | .objIndex .., _ | .objLoad .., _ | .objStore .., _
  | .objMaterializeStack .., _ => .error "an object instruction of a shape the pass does not give"
  | .objStoreV ty obj val, [] =>
    match out with
    | s' :: rest =>
      if cx.opTy' obj == some (.objRef ty) && cx.opTy' val == some ty && !hasRef cx.structs sizeFuel ty &&
          Ty.vType cx.structs sizeFuel ty && cx.sizePos ty &&
          decide (s' = ⟨[], .base (.mstore (cx.rn obj) (cx.rn val) (cx.lt ty))⟩) then
        if Ty.hType cx.structs sizeFuel ty then .error "an object store of a type that is a raw type (obj.store, not objStoreV)" else .ok (rest, [])
      else .error "an object store of an enum is not an mstore of the lowered type, or of a type that holds a reference or spans no cell"
    | [] => .error "the output lacks a statement"
  | .objStoreV .., _ => .error "an object store of an enum with results"
  | .enumMake E V args, [(v, .enum E₀)] =>
    if E₀ == E then cx.winMake v E V args out else .error "an enum.make that does not define its enum"
  | .enumTag a, [(v, .int W)] =>
    match cx.opTy' a with
    | some (.enum E) =>
      match cx.tagged E W with
      | some le => cx.freshWin v [cx.rn a] (enumTagG le (cx.rn a)) out
      | none => .error "an enum.tag of an enum the layout lacks, or of another width"
    | _ => .error "an enum.tag of a value that is not declared as an enum"
  | .enumIsVariant a V, [(v, .int 1)] =>
    match cx.opTy' a with
    | some (.enum E) =>
      match enumVariants cx.structs E, cx.tagged E ((enumTagBits cx.structs E).getD 0) with
      | some vss, some le =>
        if V < vss.length then cx.freshWin v [cx.rn a] (enumIsVariantG le (cx.rn a) V) out
        else .error "an enum.is_variant of a variant out of the enum"
      | _, _ => .error "an enum.is_variant of an enum the layout lacks"
    | _ => .error "an enum.is_variant of a value that is not declared as an enum"
  | .enumAssertVariant a V, [] =>
    match cx.opTy' a with
    | some (.enum E) =>
      match enumVariants cx.structs E, cx.leOf E with
      | some vss, some _ =>
        if V < vss.length then .ok (out, []) else .error "an enum.assert_variant of a variant out of the enum"
      | _, _ => .error "an enum.assert_variant of an enum the layout lacks"
    | _ => .error "an enum.assert_variant of a value that is not declared as an enum"
  | .enumExtract a V k, [(v, F)] =>
    match cx.opTy' a with
    | some (.enum E) =>
      match cx.variant E V with
      | some (le, tys) =>
        if tys[k]? == some F && wordsOf cx.structs' (cx.lt F) != some 0 then
          cx.freshWin v [cx.rn a] (enumExtractG cx.structs' le (cx.rn a) V k) out
        else .error "an enum.extract of a field out of the variant, of another type, or with no word"
      | none => .error "an enum.extract of a variant the layout lacks, or of an enum that holds a reference"
    | _ => .error "an enum.extract of a value that is not declared as an enum"
  | .enumGetTag E o, [(v, .int W)] =>
    match cx.tagged E W with
    | some le =>
      if cx.opTy' o == some (.objRef (.enum E)) then cx.freshWin v [cx.rn o] (enumGetTagG le (cx.rn o)) out
      else .error "an enum.get_tag of a value that is not declared as a reference to its enum"
    | none => .error "an enum.get_tag of an enum the layout lacks, or of another width"
  | .enumAssertVariantRef E (.var vO) V, [(vR, .objRef (.enum E₀))] =>
    match enumVariants cx.structs E with
    | some vss =>
      if E₀ == E && V < vss.length && (cx.leOf E).isSome && cx.decls.lookup vO == some (.objRef (.enum E)) &&
          cx.ren.lookup vR == some (S11a.renId cx.ren vO) &&
          ((cx.ren.lookup vO).isNone || cx.fdefs.contains vO) then .ok (out, [vR])
      else .error "an enum.assert_variant_ref that is not an alias of a reference to its enum"
    | none => .error "an enum.assert_variant_ref of an enum the layout lacks"
  | .enumProj E o V k, [(v, .objRef F)] =>
    match cx.opTy' o, cx.variant E V with
    | some (.objRef (.enum E₀)), some (le, tys) =>
      if E₀ == E && tys[k]? == some F && wordsOf cx.structs' (cx.lt F) != some 0 then
        cx.freshWin v [cx.rn o] (enumProjG cx.structs' le (cx.rn o) V k) out
      else .error "an enum.proj of a field out of the variant, of another type, or with no word"
    | _, _ => .error "an enum.proj of a value that is not declared as a reference to its enum, or of a variant the layout lacks"
  | .enumMake .., _ | .enumTag .., _ | .enumIsVariant .., _ | .enumAssertVariant .., _ | .enumExtract .., _
  | .enumGetTag .., _ | .enumAssertVariantRef .., _ | .enumProj .., _ =>
    .error "an enum instruction of a shape the pass does not give"
  | _, _ =>
    match out with
    | s' :: rest =>
      if decide (s' = lowerStmt cx.em cx.ren s) then
        if cx.keptOk s then
          if cx.needsCheck s then
            match cx.refStmtOk s with
            | .ok () => .ok (rest, [])
            | .error e => .error e
          else .ok (rest, [])
        else .error "a kept statement names a type the pass leaves unlowered, or a gep whose path leaves the aggregates"
      else .error "a statement differs"
    | [] => .error "the output lacks a statement"

/-- `winCore`, for a statement whose reference points at a type with a size that the pass lowers consistently. -/
def win (cx : Cx) (s : HStmt) (out : List HStmt) : Except String (List HStmt × List Nat) :=
  if cx.pteeInst s.inst then cx.winCore s out
  else .error "an object instruction on a type with no size, or one the pass leaves unlowered"

/-- The statements of a block against the output's: the ids `ren` renames that the windows consume, and the fresh
    results.  The pair `enum.make; obj.storeV` that is a fold is one window. -/
def body (cx : Cx) : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "the output has statements the input lacks"
  | [s], out =>
    if !cx.noFold s.inst.ops then .error "a statement reads the value of a folded enum.make"
    else
      match cx.win s out with
      | .error e => .error e
      | .ok (rest, k) =>
        match body cx [] rest with
        | .error e => .error e
        | .ok k' => .ok (k ++ k')
  | s :: s₂ :: ss, out =>
    if !cx.noFold s.inst.ops then .error "a statement reads the value of a folded enum.make"
    else if cx.isFold s s₂ then
      match cx.winFold s s₂ out with
      | .error e => .error e
      | .ok rest => body cx ss rest
    else
      match cx.win s out with
      | .error e => .error e
      | .ok (rest, k) =>
        match body cx (s₂ :: ss) rest with
        | .error e => .error e
        | .ok k' => .ok (k ++ k')

/-- A terminator names no reference or enum, but a `ret`, which returns as many values as the function has results
    and, if a value or a result is or holds a reference or names an enum, has the declared types. -/
def termOk (cx : Cx) : HTerm → Bool
  | .base (.ret ops) =>
    ops.length == cx.rets.length &&
      (if ops.any cx.refOp || cx.rets.any cx.refTy then
        (ops.zip cx.rets).all fun (o, r) => cx.opTy' o == some r
      else true)
  | t => !(t.ops.any cx.refOp)

/-- The operand is an integer of the width `W`, a width of the IR. -/
def intOp (cx : Cx) (W : Nat) (o : Operand) : Bool := cx.opTy' o == some (.int W) && widths.contains W

/-- The terminator the pass leaves a terminator: the operands renamed; a default-less `br_table` over an enum's tag
    of one arm becomes a `jump`, of more the last arm its default (the scrutinee and the keys integers of one width of
    the IR, so that the input does not get stuck where the output goes on). -/
def termMatch (cx : Cx) (t t' : HTerm) : Bool :=
  decide (t' = t.mapOps (renOp (S11a.renId cx.ren))) ||
    match t, t' with
    | .base (.brTable s none [(k, b)]), .base (.jump b') =>
      b' == b && match cx.opTy' s with
        | some (.int W) => cx.intOp W s && cx.intOp W k
        | _ => false
    | .base (.brTable s none cases), .base (.brTable s' (some bl) cases') =>
      match cases.getLast?, cases.dropLast with
      | some (kl, bl'), init =>
        !init.isEmpty && bl == bl' && decide (s' = cx.rn s) &&
          decide (cases' = init.map fun (k, b) => (cx.rn k, b)) &&
          match cx.opTy' s with
          | some (.int W) => cx.intOp W s && cx.intOp W kl && init.all fun (k, _) => cx.intOp W k
          | _ => false
      | none, _ => false
    | _, _ => false

/-- A block against the output's: its phis, statements and terminator. -/
def block (cx : Cx) (b b' : HBlock) : Except String (List Nat) :=
  if b.id != b'.id then .error "block ids differ"
  else if b'.phis != b.phis.map (lowerPhi cx.em cx.ren) then .error "phis differ"
  else if !(b.phis.all fun φ =>
      if cx.refTy φ.ty then φ.incoming.all fun q => cx.opTy' q.1 == some φ.ty
      else φ.incoming.all fun q => !cx.refOp q.1) then
    .error "a phi takes a value of another reference type than its own"
  else if !(b.phis.all fun φ => cx.noFold (φ.incoming.map (·.1))) || !cx.noFold b.term.ops then
    .error "a phi or a terminator reads the value of a folded enum.make"
  else if !cx.termMatch b.term b'.term then .error "a terminator differs"
  else
    if !cx.termOk b.term then .error "a reference in a terminator, or a return of the wrong type"
    else body cx b.body b'.body

def blocks (cx : Cx) : List HBlock → List HBlock → Except String (List Nat)
  | [], [] => .ok []
  | b :: bs, b' :: bs' =>
    match cx.block b b' with
    | .error e => .error e
    | .ok k =>
      match blocks cx bs bs' with
      | .error e => .error e
      | .ok k' => .ok (k ++ k')
  | _, _ => .error "blocks differ"

/-! ### What each window takes of the output (`inferRen`) -/

/-- The id the last of the first `n` statements of the output defines, if it defines one. -/
def lastDst (out : List HStmt) (n : Nat) : Option Nat :=
  ((out.take n).getLast?).bind fun s => s.dsts.head?.map (·.1)

/-- How the window of a statement sits in the input and the output, read of the layout alone: the further input
    statements it takes and the output statements it takes.  (The statements a generator emits do not depend on the
    output.) -/
def shape (cx : Cx) (s : HStmt) (ss : List HStmt) : Option (Nat × Nat) :=
  let len {α : Type} (g : GM α) : Option Nat := (g.run (List.range 256)).toOption.map fun r => r.2.1.length
  match s.inst with
  | .objIndex _ _ idx =>
    match cx.opTy' idx with
    | some (.int w) => some (0, if w < 256 then 2 else 1)
    | _ => none
  | .objMaterializeStack .. | .enumAssertVariantRef .. | .enumAssertVariant .. => some (0, 0)
  | .enumMake E V args =>
    match cx.leOf E with
    | some le =>
      match ss with
      | s₂ :: _ =>
        if cx.isFold s s₂ then (len (enumWriteG cx.structs' le (.var 0) V args)).map fun n => (1, n)
        else (len (enumMakeG cx.structs' le V args)).map fun n => (0, n)
      | [] => (len (enumMakeG cx.structs' le V args)).map fun n => (0, n)
    | none => none
  | .enumTag a =>
    match cx.opTy' a with
    | some (.enum E) => (cx.leOf E).bind fun le => (len (enumTagG le (.var 0))).map fun n => (0, n)
    | _ => none
  | .enumIsVariant a V =>
    match cx.opTy' a with
    | some (.enum E) => (cx.leOf E).bind fun le => (len (enumIsVariantG le (.var 0) V)).map fun n => (0, n)
    | _ => none
  | .enumExtract a V k =>
    match cx.opTy' a with
    | some (.enum E) =>
      (cx.leOf E).bind fun le => (len (enumExtractG cx.structs' le (.var 0) V k)).map fun n => (0, n)
    | _ => none
  | .enumGetTag E _ => (cx.leOf E).bind fun le => (len (enumGetTagG le (.var 0))).map fun n => (0, n)
  | .enumProj E _ V k =>
    (cx.leOf E).bind fun le => (len (enumProjG cx.structs' le (.var 0) V k)).map fun n => (0, n)
  | _ => some (0, 1)

/-- The entry of `ren` a statement gives, from the `n` statements of the output its window takes (`extra` further
    input statements: a fold, whose `enum.make` has none): an alias's is the operand's own, resolved later, and the
    result of a statement of a kind whose window ends in a value of the output's stands for that value. -/
def entry (s : HStmt) (out : List HStmt) (n extra : Nat) : Option (Nat × Nat) :=
  match s.inst, s.dsts with
  | .objMaterializeStack _ (.var vO), [(vR, _)] => some (vR, vO)
  | .enumAssertVariantRef _ (.var vO) _, [(vR, _)] => some (vR, vO)
  | inst, [(v, _)] => if inst.isFresh && extra == 0 then (lastDst out n).map (v, ·) else none
  | _, _ => none

/-- The entries of a block's statements against the output's. -/
def scan (cx : Cx) : Nat → List HStmt → List HStmt → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, s :: ss, out, acc =>
    match cx.shape s ss with
    | none => acc
    | some (extra, n) =>
      scan cx fuel (ss.drop extra) (out.drop n) (acc ++ (entry s out n extra).toList)

/-- The pairs of the blocks of a function against the output's. -/
def scanBlocks (cx : Cx) : List (HBlock × HBlock) → List (Nat × Nat)
  | [] => []
  | (b, b') :: bs => cx.scan (b.body.length + 1) b.body b'.body [] ++ scanBlocks cx bs

end Cx

/-- Follow the pairs: the id an input id stands for, a pair's target being itself a key if the value it names is an
    alias or a fresh result. -/
def resolveRen (pairs : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => match pairs.lookup x with
    | some y => resolveRen pairs fuel y
    | none => x

/-- The aliases and fresh results of a function against the output's, in the blocks the entry reaches (one in a
    block it does not reach is not read, so that the function is refused): untrusted, `whyFn` checks that the walk
    consumes exactly these.  Each pair's target is resolved through the others'. -/
def inferRen (cx : Cx) (f f' : HFunc) : List (Nat × Nat) :=
  let reach := f.dom.reach
  let pairs := cx.scanBlocks ((f.blocks.zip f'.blocks).filter fun (b, _) => (reach.find? b.id).isSome)
  pairs.map fun (k, t) => (k, resolveRen pairs (pairs.length + 1) t)

/-- The struct tables, the enums and the signatures a section is checked against. -/
structure Tab where
  structs : List (String × List Ty)
  structs' : List (String × List Ty)
  em : EnumMap
  dead : List String
  les : List LoweredEnum
  sigs : List (String × (List Ty × List Ty))

/-- The tables are the ones `tableOk` accepts. -/
def Tab.Ok (tb : Tab) : Prop := tableOk tb.structs tb.structs' = .ok (tb.em, tb.dead, tb.les)

/-- The context of the checker for the function `f` and its output `f'`, with the aliases and fresh results read
    off the two (`inferRen`). -/
def mkCx (tb : Tab) (f f' : HFunc) : Cx :=
  let cx0 : Cx := ⟨tb.structs, tb.structs', tb.em, tb.les, tb.dead, tb.sigs, f.decls, [], f.rets, foldIds f,
    f.blocks.flatMap fun b => b.body.flatMap fun s => if s.inst.isFresh then s.dsts.map (·.1) else []⟩
  { cx0 with ren := inferRen cx0 f f' }

/-- The function names a struct the pass leaves unlowered, in a declared type or a type an instruction names. -/
def usesDead (tb : Tab) (f : HFunc) : Bool :=
  (f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2) ++ f.blocks.flatMap fun b => b.body.flatMap fun s => s.inst.tys).any
    (reachesDead tb.structs tb.dead sizeFuel)

/-- Why the pair `(f, f')` is not the pass's rewrite of `f`. -/
def whyFn (tb : Tab) (f f' : HFunc) : Except String Unit :=
  if f'.name != f.name then .error "function name"
  else if f'.params != f.params.map (lowerDst tb.em) then .error "the parameters are not the input's lowered"
  else if f'.rets != f.rets.map (lowerTyE tb.em) then .error "the results are not the input's lowered"
  else if !((f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2)).all (tierTy tb.structs tb.em tb.dead)) then
    .error "an aggregate holds a reference, or a type names an enum the pass does not lower"
  else if usesDead tb f then .error "the function names a struct the pass leaves unlowered"
  else if !immOk f then .error "an immediate out of its width"
  else
    match (mkCx tb f f').blocks f.blocks f'.blocks with
    | .error e => .error e
    | .ok ks =>
      let cx := mkCx tb f f'
      let ren := cx.ren
      if ren.map (·.1) != ks || !(ren.map (·.1)).Nodup || !(ren.all fun p => (ren.lookup p.2).isNone) then
        .error "the aliases are not those of the deleted statements"
      else if !((ren.filter fun p => cx.fdefs.contains p.1).map (·.2)).Nodup then
        .error "two results of windows stand for one value of the output's"
      else if !hPre f then .error "the input is not in strict SSA form"
      else .ok ()

/-- The signatures of a section's functions. -/
def sigsOf (S : HSection) : List (String × (List Ty × List Ty)) :=
  S.module.funcs.map fun f => (f.name, (f.params.map (·.2), f.rets))

/-- Why `S'` is not the pass's rewrite of `S` before looking at the functions: the same entry,
    symbols, fixed limit, globals and function names, and the struct table of `S'` is `S`'s with its enums lowered
    (`tableOk`): the enums the pass lowers, the structs it leaves, and the layouts. -/
def whyHead (S S' : HSection) : Except String (EnumMap × List String × List LoweredEnum) :=
  if S'.entry != S.entry then .error "the entry differs"
  else if S'.symbols != S.symbols then .error "the symbols differ"
  else if S'.module.fixedLimit != S.module.fixedLimit then .error "the fixed memory limit differs"
  else if S'.module.globals != S.module.globals then .error "the globals differ"
  else if S'.module.funcs.map (·.name) != S.module.funcs.map (·.name) then .error "the functions differ"
  else if S.module.funcs.any (fun f => f.name == S.entry && !f.params.isEmpty) then .error "the entry takes parameters"
  else if !nodupN (S.module.funcs.map (·.name)) then .error "two functions have one name"
  else tableOk S.module.structs S'.module.structs

/-- The tables a section is checked against, from the head's result. -/
def Tab.ofHead (S S' : HSection) (r : EnumMap × List String × List LoweredEnum) : Tab :=
  ⟨S.module.structs, S'.module.structs, r.1, r.2.1, r.2.2, sigsOf S⟩

/-- Why `S'` is not the pass's rewrite of `S`: the head, and every pair of functions accepted. -/
def whySec (S S' : HSection) : Option String :=
  match whyHead S S' with
  | .error e => some e
  | .ok r =>
    let tb := Tab.ofHead S S' r
    (S.module.funcs.zip S'.module.funcs).findSome? fun (f, f') =>
      match whyFn tb f f' with
      | .error e => some s!"{f.name}: {e}"
      | .ok () => none

def checkSec (S S' : HSection) : Bool := (whySec S S').isNone

/-- The step on both sections of an object: the object before and after. -/
def check (h h' : H.Object) : Bool := checkSec h.init h'.init && checkSec h.runtime h'.runtime

/-! ## The step in the frame's form

The object before the pass is the object after it with the functions the step lists put back (`HSection.updateF`, by
name) and the declarations before the pass where it changed them (`Early.Head.DChanged.before`), as for the other
passes that change declarations.  The globals the step's declarations leave must encode as before (`globalsOk`). -/

def secCheckUpdate (S' : HSection) (pre : List HFunc) (d : Option Early.Head.Decls) : Bool :=
  (whySec (Early.Head.withDecls (S'.updateF pre) d) S').isNone

/-- The step on both sections of the object after the pass. -/
def checkUpdate (h' : H.Object) (c : Early.Head.DChanged) : Bool :=
  secCheckUpdate h'.init c.changed.init c.declsInit && secCheckUpdate h'.runtime c.changed.runtime c.declsRuntime &&
    c.globalsOk h'

end Fe.Sonatina.Stage3.Place.ObjLower
