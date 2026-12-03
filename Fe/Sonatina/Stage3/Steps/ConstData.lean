import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Stage3.Place.Globals

/-!
# The `const_data` pass as a step (`s3/constdata`, tier 1)

`const_data` (Sonatina `codegen/src/transform/evm/const_data.rs`) replaces the reads of a constant global by reads of the code that
embeds it: a `const.load` of a scalar becomes `alloca i256; evm_code_copy p a 32; mload p iN`, an aggregate stored by `obj.store`
becomes `obj.materialize.stack; evm_code_copy`, an aggregate used by value becomes the `agg.make`s of its leaves; the references
(`const.ref`, `const.proj`, `const.index`) are erased and a `constref<T>` parameter becomes an `i256` parameter that holds the
address of the data.  The data is a blob `$__sonatina_const_words_*: [i8; N]` the pass adds to the module, one 32-byte word per leaf.

`checkSec allowZeroFill S S'` accepts `S'` (after) as this pass's output on `S` (before): every function the pass left alone is the
same, every other function is matched statement by statement against the window the pass writes for the statement of `S`
(`checkFunc`); the reasons are in `whySec`.  The design and the statement of its soundness are `s3/constdata/DESIGN.md`.

Tier 1 (this file): carriers erased or materialized for a call, scalar loads copied from the code (`S3`), aggregate loads stored by an
`obj.store` (zero fill `A1a`, bulk copy `A1b`) or built by `agg.make` (`A2a`), `constref` parameters.  Not here (tier 2): the
affine lookup `S2`, `A1c` (inline `obj.store`s), `A2b` (a fresh `obj.alloc`).  A function with one of them is refused with the reason
`unmatched …`.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Words: the encoding of a constant and its size -/

/-- The number of 32-byte words a value of the type takes in a blob: one for each integer leaf. -/
def words (structs : List (String × List Ty)) : Nat → Ty → Option Nat
  | _, .int _ => some 1
  | 0, _ => none
  | f + 1, .array e n => (words structs f e).map (n * ·)
  | f + 1, .struct name => do
    let tys ← structs.lookup name
    let ws ← tys.mapM (words structs f)
    some ws.sum
  | _, _ => none

/-- The bytes `const.load` of the initializer reads: one big-endian word for each leaf (`i1` is `0` or `1`, a negative leaf its
    two's complement at its width), in row-major order.  The blob of the pass holds exactly these. -/
def encodeConstWords (structs : List (String × List Ty)) : Nat → Ty → GInit → Option (List UInt8)
  | _, .int bits, .int n =>
    if widths.contains bits && intFits bits n then some (intBytes 32 (wrap bits n : Nat)) else none
  | 0, _, _ => none
  | f + 1, .array e len, .array items =>
    if items.length == len then ((items.mapM (encodeConstWords structs f e)).map List.flatten) else none
  | f + 1, .struct name, .struct fields => do
    let tys ← structs.lookup name
    if tys.length == fields.length then
      ((tys.zip fields).mapM fun (t, g) => encodeConstWords structs f t g).map List.flatten
    else none
  | _, _, _ => none

/-- The words before field `k` of the struct type `name` (`k < fields`), and the field's type. -/
def fieldOff (structs : List (String × List Ty)) (name : String) (k : Nat) : Option (Ty × Nat) := do
  let tys ← structs.lookup name
  let fty ← tys[k]?
  let ws ← (tys.take k).mapM (words structs sizeFuel)
  some (fty, ws.sum)

/-! ## What the output computes: an address as a linear form -/

/-- `base + off + Σ coeff * x`, over the naturals (equal forms are equal modulo `2^256`): `base` is a blob's symbol, `none` for
    a number or an address the output was given (a parameter, a free term). -/
structure Lin where
  base : Option String
  off : Nat
  terms : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- `terms` with the coefficients of one variable added, sorted by variable. -/
def addTerm (x c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(x, c)]
  | (y, d) :: rest =>
    if x == y then (y, d + c) :: rest
    else if x < y then (x, c) :: (y, d) :: rest
    else (y, d) :: addTerm x c rest

def addTerms (a b : List (Nat × Nat)) : List (Nat × Nat) := b.foldl (fun acc (x, c) => addTerm x c acc) a

def Lin.add (a b : Lin) : Option Lin :=
  match a.base, b.base with
  | some _, some _ => none
  | ba, bb => some ⟨ba.orElse fun _ => bb, a.off + b.off, addTerms a.terms b.terms⟩

def Lin.scale (c : Nat) (a : Lin) : Option Lin :=
  match a.base with
  | some _ => none
  | none => some ⟨none, c * a.off, a.terms.map fun (x, k) => (x, c * k)⟩

/-- The value of an output operand as a linear form: an immediate is a number, a variable the output computed by a pure address
    statement is its form, any other variable is a free term. -/
def linOf (lin : List (Nat × Lin)) : Operand → Lin
  | .imm _ v => ⟨none, v, []⟩
  | .var x => (lin.lookup x).getD ⟨none, 0, [(x, 1)]⟩

/-- The form of what a pure address statement of the output defines, `none` if the statement is not one: `sym_addr` of a blob,
    `add`, `mul` by an immediate, `shl` by an immediate, `zext`. -/
def addrStmt (blobs : List String) (lin : List (Nat × Lin)) : HStmt → Option (Nat × Lin)
  | ⟨[(d, .int 256)], .base (.symAddr s)⟩ => if blobs.contains s then some (d, ⟨some s, 0, []⟩) else none
  | ⟨[(d, .int 256)], .base (.bin .add a b)⟩ => (Lin.add (linOf lin a) (linOf lin b)).map (d, ·)
  | ⟨[(d, .int 256)], .base (.bin .mul (.imm _ c) b)⟩ => ((linOf lin b).scale c).map (d, ·)
  | ⟨[(d, .int 256)], .base (.bin .mul a (.imm _ c))⟩ => ((linOf lin a).scale c).map (d, ·)
  | ⟨[(d, .int 256)], .base (.bin .shl a (.imm _ k))⟩ => ((linOf lin a).scale (2 ^ k)).map (d, ·)
  | ⟨[(d, .int 256)], .base (.cast .zext a (.int 256))⟩ => some (d, linOf lin a)
  | _ => none

/-! ## References of the input: where a `constref` value points -/

/-- The root of a reference: a global of the module, or a parameter of the function (the output holds its address). -/
inductive CRoot where
  | global (g : String)
  | param (p : Nat)
  deriving DecidableEq, Repr

/-- What an input value of type `constref<ty>` is, as the output computes it: the root, the type it points at, the path of
    its static indices (the whole path when `dyn = []`), its static offset in words and its dynamic indices (the input value
    and the words one step of it spans). -/
structure COrigin where
  root : CRoot
  ty : Ty
  path : List Nat
  off : Nat
  dyn : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The words of the section pair the function check reads. -/
structure Cx where
  structs : List (String × List Ty)
  globals : List HGlobal
  /-- The blob that holds the words of a global (the added global whose bytes are `encodeConstWords` of the initializer). -/
  blobMap : List (String × String)
  blobs : List String
  /-- The parameter types of a function of the input. -/
  calleeParams : String → Option (List Ty)
  allowZeroFill : Bool

/-- What the walk of a function knows. -/
structure St where
  org : List (Nat × COrigin) := []
  sub : List (Nat × Operand) := []
  lin : List (Nat × Lin) := []
  /-- Aggregate loads whose every use is an `obj.store`: erased where they stand, the store carries the window. -/
  agg : List (Nat × (Ty × COrigin)) := []
  /-- A value the pass introduced for a window and how many times the output must use it. -/
  scratch : List (Nat × Nat) := []

def St.subOp (st : St) : Operand → Operand
  | .var x => (st.sub.lookup x).getD (.var x)
  | .imm b v => .imm b v

/-- The form the output's address computation of the origin must have. -/
def expLin (cx : Cx) (st : St) (o : COrigin) : Except String Lin := do
  let mut l : Lin ←
    match o.root with
    | .global g =>
      match cx.blobMap.lookup g with
      | some b => pure ⟨some b, 32 * o.off, []⟩
      | none => throw s!"no blob holds the words of {g}"
    | .param p => pure ⟨none, 32 * o.off, [(p, 1)]⟩
  for (x, w) in o.dyn do
    match (linOf st.lin (st.subOp (.var x))).scale (32 * w) with
    | some t =>
      match l.add t with
      | some l' => l := l'
      | none => throw "an index that is an address"
    | none => throw "an index that is an address"
  return l

/-- The leading statements of the output that are pure address statements with fresh ids: added to the forms. -/
def skipFresh (blobs : List String) (fresh : Nat → Bool) (lin : List (Nat × Lin)) :
    List HStmt → List (Nat × Lin) × List HStmt
  | [] => (lin, [])
  | s :: rest =>
    match addrStmt blobs lin s with
    | some (d, l) => if fresh d then skipFresh blobs fresh ((d, l) :: lin) rest else (lin, s :: rest)
    | none => (lin, s :: rest)

mutual
/-- Every leaf of the initializer is zero. -/
def GInit.isZero : GInit → Bool
  | .int n => n == 0
  | .array es => GInit.allZero es
  | .struct fs => GInit.allZero fs

def GInit.allZero : List GInit → Bool
  | [] => true
  | g :: gs => GInit.isZero g && GInit.allZero gs
end

/-! ## The walk: each statement of the input against the output's -/

def originOf (st : St) : Operand → Option COrigin
  | .var x => st.org.lookup x
  | .imm _ _ => none

/-- A value of the input that is a reference or a deferred aggregate that a statement reads. -/
def readsRef (st : St) (s : HStmt) : Option Nat :=
  s.inst.ops.findSome? fun o => match o with
    | .var x => if (st.org.lookup x).isSome || (st.agg.lookup x).isSome then some x else none
    | .imm _ _ => none

/-- A reference statement of the input (`const.ref`, `const.proj`, `const.index`): erased, its origin recorded. -/
def stepRef (cx : Cx) (st : St) : HStmt → Except String (Option St)
  | ⟨[(d, T)], .constRef ty g⟩ =>
    match cx.globals.find? (·.name == g) with
    | some gl =>
      if gl.ty == ty && T == .constRef ty && Ty.constData cx.structs sizeFuel ty then
        pure (some { st with org := (d, ⟨.global g, ty, [], 0, []⟩) :: st.org })
      else throw s!"const.ref {g}: a type other than the global's"
    | none => throw s!"const.ref of {g}, which is no global of the module"
  | ⟨[(d, T)], .constProj baseTy base idxs⟩ =>
    match originOf st base with
    | some o =>
      if o.ty != baseTy then throw "const.proj: the reference is of another type"
      else do
        let mut ty := baseTy
        let mut off := o.off
        let mut path := o.path
        for i in idxs do
          match i, ty with
          | .imm _ k, .struct name =>
            match fieldOff cx.structs name k with
            | some (fty, w) => ty := fty; off := off + w; path := path ++ [k]
            | none => throw "const.proj: a field that is not there"
          | _, _ => throw "const.proj: a dynamic index, or a type that is not a struct"
        if T == .constRef ty then pure (some { st with org := (d, ⟨o.root, ty, path, off, o.dyn⟩) :: st.org })
        else throw "const.proj: the result is of another type"
    | none => throw "const.proj of a value that is no reference"
  | ⟨[(d, T)], .constIndex baseTy base idx⟩ =>
    match originOf st base with
    | some o =>
      match baseTy with
      | .array e _ =>
        if o.ty != baseTy then throw "const.index: the reference is of another type"
        else
          match words cx.structs sizeFuel e with
          | some w =>
            if T != .constRef e then throw "const.index: the result is of another type"
            else
              match idx with
              | .imm _ k => pure (some { st with org := (d, ⟨o.root, e, o.path ++ [k], o.off + k * w, o.dyn⟩) :: st.org })
              | .var x => pure (some { st with org := (d, ⟨o.root, e, o.path, o.off, o.dyn ++ [(x, w)]⟩) :: st.org })
          | none => throw "const.index: an element type with no words"
      | _ => throw "const.index of a type that is not an array"
    | none => throw "const.index of a value that is no reference"
  | _ => pure none

/-- The `agg.make` of the output that builds the aggregate `ty` from `args`. -/
def matchMake (fresh : Nat → Bool) (ty : Ty) (args : List AggArg) :
    List HStmt → Except String (Operand × List HStmt)
  | ⟨[(d, ty')], .aggMake ty'' args'⟩ :: rest =>
    if ty' == ty && ty'' == ty && decide (args' = args) && fresh d then pure (.var d, rest)
    else throw "an agg.make differs from the constant"
  | _ => throw "the output lacks an agg.make of the constant"

/-- The `agg.make` tree of the output that builds the constant `init` of type `ty`: leaves are immediates, an aggregate field is
    the result of the statement before. -/
def matchAgg (fresh : Nat → Bool) (structs : List (String × List Ty)) :
    Nat → Ty → GInit → List HStmt → Except String (Operand × List HStmt)
  | _, .int bits, .int n, bo =>
    if widths.contains bits && intFits bits n then pure (.imm bits (wrap bits n), bo)
    else throw "a leaf out of its type's range"
  | 0, _, _, _ => throw "a constant nested too deep"
  | f + 1, .array e len, .array items, bo =>
    if items.length != len then throw "an array initializer of another length"
    else do
      let mut args : List AggArg := []
      let mut bo := bo
      for it in items do
        let (o, bo') ← matchAgg fresh structs f e it bo
        args := args ++ [.op o]
        bo := bo'
      matchMake fresh (.array e len) args bo
  | f + 1, .struct name, .struct fields, bo =>
    match structs.lookup name with
    | some tys =>
      if tys.length != fields.length then throw "a struct initializer of another arity"
      else do
        let mut args : List AggArg := []
        let mut bo := bo
        for (t, g) in tys.zip fields do
          let (o, bo') ← matchAgg fresh structs f t g bo
          args := args ++ [.op o]
          bo := bo'
        matchMake fresh (.struct name) args bo
    | none => throw "an undeclared struct"
  | _, _, _, _ => throw "an initializer of another type"

/-- The uses of the value `d` in the function: only as the stored value of `obj.store`. -/
def storeOnly (f : HFunc) (d : Nat) : Bool :=
  f.blocks.all fun b =>
    b.phis.all (fun φ => φ.incoming.all fun q => q.1 != .var d) &&
    b.body.all (fun s => match s.inst with
      | .objStore _ o _ => o != .var d && (s.inst.ops.filter (· == .var d)).length ≤ 1
      | _ => !(s.inst.ops.contains (.var d))) &&
    !(b.term.ops.contains (.var d))

/-- How many times the function reads the value `x`. -/
def usesOf (f : HFunc) (x : Nat) : Nat :=
  f.blocks.foldl (fun n b =>
    n + (b.phis.map fun φ => (φ.incoming.filter fun q => q.1 == .var x).length).sum +
      (b.body.map fun s => (s.inst.ops.filter (· == .var x)).length).sum +
      (b.term.ops.filter (· == .var x)).length) 0

/-- The window of a scalar `const.load` (`S3`): `alloca i256; evm_code_copy p a 32; mload p iN`, `a` the address of the reference. -/
def stepLoadScalar (cx : Cx) (fresh : Nat → Bool) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  match ty with
  | .int bits =>
    if !(widths.contains bits) || o.ty != ty then throw "a scalar load of a type other than the reference's"
    else
      let exp ← expLin cx st o
      match bo with
      | ⟨[(p, .ptr (.int 256))], .base (.alloca (.int 256))⟩ ::
          ⟨[], .base (.evm .codeCopy [.var p', a, .imm 256 32])⟩ ::
          ⟨[(d', ty')], .base (.mload (.var p'') ty'')⟩ :: rest =>
        if p == p' && p == p'' && ty' == ty && ty'' == ty && fresh p && fresh d' && decide (linOf st.lin a = exp) then
          pure ({ st with sub := (d, .var d') :: st.sub, scratch := (p, 2) :: st.scratch }, rest)
        else throw s!"unmatched scalar const.load v{d}"
      | _ => throw s!"unmatched scalar const.load v{d}"
  | _ => throw "a scalar load of a type that is no integer"

/-- An aggregate `const.load`: erased where its every use is an `obj.store` (the store carries the window), else rebuilt by `agg.make`. -/
def stepLoadAgg (cx : Cx) (f : HFunc) (fresh : Nat → Bool) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  -- what the load reads, when it is static: the initializer at the path, which must be of the type and fit it
  let leaf : Option GInit :=
    match o.root with
    | .global g =>
      if o.dyn.isEmpty then
        match cx.globals.find? (·.name == g) with
        | some gl =>
          match evalConstPath cx.structs gl.ty gl.init o.path with
          | .ok lty linit => if lty == ty && (ginitToVal cx.structs sizeFuel lty linit).isSome then some linit else none
          | _ => none
        | none => none
      else none
    | .param _ => none
  if o.ty != ty then throw "an aggregate load of a type other than the reference's"
  else if storeOnly f d then
    if (match o.root with | .global _ => o.dyn.isEmpty | .param _ => true) && (leaf.isSome || (match o.root with | .param _ => true | _ => false)) then
      pure ({ st with agg := (d, (ty, o)) :: st.agg }, bo)
    else throw "a deferred aggregate load that reads nothing static"
  else
    match leaf with
    | some linit =>
      let (r, bo') ← matchAgg fresh cx.structs sizeFuel ty linit bo
      pure ({ st with sub := (d, r) :: st.sub }, bo')
    | none => throw s!"unmatched aggregate const.load v{d}"

/-- The `obj.store` of a deferred aggregate: `obj.materialize.stack dst; evm_code_size; evm_code_copy p z n` (zero fill, `A1a`), or
    `obj.materialize.stack dst; evm_code_copy p a n` (bulk copy, `A1b`). -/
def stepStore (cx : Cx) (fresh : Nat → Bool) (st : St) (ty : Ty) (dst : Operand) (aty : Ty) (o : COrigin)
    (bo : List HStmt) : Except String (St × List HStmt) := do
  if ty != aty then throw "an obj.store of another type than the loaded aggregate"
  else
    let some w := words cx.structs sizeFuel ty | throw "an aggregate with no words"
    let n := 32 * w
    if n == 0 then throw "a zero-sized aggregate"
    else
      let dst' := st.subOp dst
      match bo with
      | ⟨[(p, .ptr ty2)], .objMaterializeStack ty3 dst2⟩ :: rest =>
        if !(ty2 == ty && ty3 == ty && decide (dst2 = dst') && fresh p) then throw "an obj.materialize.stack differs"
        else
          let (lin, rest) := skipFresh cx.blobs fresh st.lin rest
          let st := { st with lin }
          match rest with
          | ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩ ::
              ⟨[], .base (.evm .codeCopy [.var p', .var z', .imm 256 n'])⟩ :: rest2 =>
            let zero : Bool :=
              match o.root with
              | .global g =>
                o.dyn.isEmpty &&
                  (match cx.globals.find? (·.name == g) with
                   | some gl => match evalConstPath cx.structs gl.ty gl.init o.path with
                     | .ok _ linit => GInit.isZero linit
                     | _ => false
                   | none => false)
              | .param _ => false
            if cx.allowZeroFill && zero && p == p' && z == z' && n == n' && fresh z then
              pure ({ st with scratch := (p, 1) :: (z, 1) :: st.scratch }, rest2)
            else throw "a zero fill that is not one"
          | ⟨[], .base (.evm .codeCopy [.var p', a, .imm 256 n'])⟩ :: rest2 =>
            let exp ← expLin cx st o
            if p == p' && n == n' && decide (linOf st.lin a = exp) then
              pure ({ st with scratch := (p, 1) :: st.scratch }, rest2)
            else throw "a bulk copy that is not one"
          | _ => throw "unmatched deferred obj.store"
      | _ => throw "unmatched deferred obj.store"

/-- A call of a function of the input: the arguments of `constref` parameters are the addresses of the references, the others are kept. -/
def stepCall (cx : Cx) (st : St) (s : HStmt) (g : String) (args : List Operand) (ps : List Ty) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  match bo with
  | ⟨dsts', .base (.call g' args')⟩ :: rest =>
    unless g' == g && decide (dsts' = s.dsts) && args'.length == args.length && ps.length == args.length do
      throw s!"unmatched call of {g}"
    for ((a, a'), pt) in (args.zip args').zip ps do
      match pt with
      | .constRef _ =>
        match originOf st a with
        | some o =>
          let exp ← expLin cx st o
          unless decide (linOf st.lin a' = exp) do throw s!"a call of {g}: an argument is not the address of its reference"
        | none => throw s!"a call of {g}: a constref parameter gets a value that is no reference"
      | _ =>
        match a with
        | .var x =>
          if (st.org.lookup x).isSome || (st.agg.lookup x).isSome then throw s!"a call of {g}: a reference for a parameter that is not one"
          else unless decide (a' = st.subOp a) do throw s!"a call of {g}: an argument differs"
        | .imm .. => unless decide (a' = a) do throw s!"a call of {g}: an argument differs"
    pure (st, rest)
  | _ => throw s!"unmatched call of {g}"

/-- A statement of the input that is not a reference: its window, or itself. -/
def stepStmt (cx : Cx) (f : HFunc) (fresh : Nat → Bool) (st : St) (s : HStmt) (bo : List HStmt) :
    Except String (St × List HStmt) :=
  match s with
  | ⟨[(d, T)], .constLoad ty r⟩ =>
    match originOf st r with
    | some o =>
      if T != ty then throw "const.load: the result is of another type"
      else if Ty.value ty then stepLoadScalar cx fresh st d ty o bo
      else stepLoadAgg cx f fresh st d ty o bo
    | none => throw "const.load of a value that is no reference"
  | ⟨[], .objStore ty dst (.var v)⟩ =>
    match st.agg.lookup v with
    | some (aty, o) =>
      match originOf st dst with
      | some _ => throw "an obj.store into a reference"
      | none => stepStore cx fresh st ty dst aty o bo
    | none => keep
  | ⟨_, .base (.call g args)⟩ =>
    match cx.calleeParams g with
    | some ps => stepCall cx st s g args ps bo
    | none => keep
  | _ => keep
where
  keep : Except String (St × List HStmt) :=
    match readsRef st s with
    | some x => throw s!"a statement keeps v{x}, a constref or an aggregate load the pass removed"
    | none =>
      match bo with
      | s' :: rest =>
        if decide (s' = s.mapOps st.subOp) then pure (st, rest) else throw "a statement differs"
      | [] => throw "the output lacks a statement"

/-- A block's statements against the output's, from the leaves up: the state, and what the output has left. -/
def walkBody (cx : Cx) (f : HFunc) (fresh : Nat → Bool) :
    St → List HStmt → List HStmt → Except String (St × List HStmt)
  | st, [], bo =>
    let (lin, bo) := skipFresh cx.blobs fresh st.lin bo
    pure ({ st with lin }, bo)
  | st, s :: rest, bo => do
    let (lin, bo) := skipFresh cx.blobs fresh st.lin bo
    let st := { st with lin }
    match ← stepRef cx st s with
    | some st' => walkBody cx f fresh st' rest bo
    | none =>
      let (st', bo') ← stepStmt cx f fresh st s bo
      walkBody cx f fresh st' rest bo'

def hasRef : Ty → Bool
  | .constRef _ => true
  | _ => false

def paramOut : Ty → Ty
  | .constRef _ => .int 256
  | t => t

/-- How many blocks lie between `b` and the entry in the dominator tree. -/
def domDepth (T : Steps.DomTree) (b : Nat) : Nat :=
  go T.size b 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, n => n
    | fuel + 1, b, n =>
      match T.idom.find? b with
      | some p => if p == b then n else go fuel p (n + 1)
      | none => n

/-- The pairs of blocks, a block after the blocks that dominate it (by depth in the dominator tree): where a value is defined
    comes before where it is read. -/
def byDepth (key : Nat → Nat) : List (HBlock × HBlock) → List (HBlock × HBlock) → List (HBlock × HBlock)
  | acc, [] => acc
  | acc, x :: rest => byDepth key (insertDepth key x acc) rest
where
  insertDepth (key : Nat → Nat) (x : HBlock × HBlock) : List (HBlock × HBlock) → List (HBlock × HBlock)
    | [] => [x]
    | y :: ys => if key x.1.id < key y.1.id then x :: y :: ys else y :: insertDepth key x ys

/-- A function of the input that the pass changed, against its output: the signature (`constref` parameters are `i256`), each
    block's statements against its windows, the phis and terminators with the loads renamed, and the values the windows introduce
    read only where the window reads them. -/
def checkFunc (cx : Cx) (f f' : HFunc) : Except String Unit := do
  unless hPre f do throw "the input is not in strict SSA form"
  unless hPre f' do throw "the output is not in strict SSA form"
  unless f'.name == f.name do throw "function name"
  unless decide (f'.rets = f.rets) && !(f.rets.any hasRef) do throw "the return types differ or hold a constref"
  unless decide (f'.params = f.params.map fun (p, T) => (p, paramOut T)) do throw "the parameters differ"
  unless f.blocks.length == f'.blocks.length do throw "the blocks differ"
  unless f.params.all (fun (_, T) => match T with | .constRef t => Ty.constData cx.structs sizeFuel t | _ => true) do
    throw "a parameter that is a reference to a type that is no constant data"
  let inIds := f.ids
  let fresh : Nat → Bool := fun x => !inIds.contains x
  let org0 := f.params.filterMap fun (p, T) =>
    match T with
    | .constRef t => some (p, (⟨.param p, t, [], 0, []⟩ : COrigin))
    | _ => none
  let mut st : St := { org := org0 }
  unless (f.blocks.zip f'.blocks).all (fun (b, b') => b.id == b'.id) do throw "block ids differ"
  let T := Steps.domTree f.skel
  for (b, b') in byDepth (domDepth T) [] (f.blocks.zip f'.blocks) do
    let (st1, bo) ← walkBody cx f fresh st b.body b'.body
    unless bo.isEmpty do throw s!"block{b.id}: the output has statements no window explains"
    st := st1
  for (b, b') in f.blocks.zip f'.blocks do
    unless b.phis.all (fun φ => !(hasRef φ.ty)) do throw "a constref phi"
    unless decide (b'.phis = b.phis.map (mapPhi st.subOp)) do throw s!"block{b.id}: phis differ"
    for o in b.term.ops do
      match o with
      | .var x => if (st.org.lookup x).isSome || (st.agg.lookup x).isSome then throw s!"block{b.id}: a terminator reads v{x}, a constref"
      | .imm .. => pure ()
    unless decide (b'.term = b.term.mapOps st.subOp) do throw s!"block{b.id}: the terminator differs"
  for (x, n) in st.scratch do
    unless usesOf f' x == n do throw s!"v{x}, a value of a window, is read other than the window reads it"

/-- The function has a constant-reference statement, type or parameter: the pass would have changed it. -/
def hasConst (f : HFunc) : Bool :=
  f.params.any (hasRef ·.2) || f.rets.any hasRef ||
    f.blocks.any fun b =>
      b.phis.any (hasRef ·.ty) ||
      b.body.any fun s => s.dsts.any (hasRef ·.2) || match s.inst with
        | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => true
        | _ => false

/-- The words of the globals of the input the output's blobs hold: for each global, the added global whose bytes are its words. -/
def blobMapOf (S S' : HSection) (added : List HGlobal) : List (String × String) :=
  S.module.globals.filterMap fun gl => do
    let w ← encodeConstWords S.module.structs sizeFuel gl.ty gl.init
    let b ← added.find? fun b => (encodeGlobal S'.module.structs b.ty b.init).map (·.data.toList) == some w
    some (gl.name, b.name)

/-- Why `S'` is not the output of the pass on `S`, with `allowZeroFill` as the code may be read past its end (`CodeFits`). -/
def secCheck (allowZeroFill : Bool) (S S' : HSection) : Except String Unit := do
  unless S'.entry == S.entry do throw "the entry differs"
  unless decide (S'.module.structs = S.module.structs) do throw "the struct types differ"
  unless S'.module.fixedLimit == S.module.fixedLimit do throw "the fixed memory limit differs"
  unless decide (S'.module.funcs.map (·.name) = S.module.funcs.map (·.name)) do throw "the functions differ"
  unless nodupN (S.module.funcs.map (·.name)) do throw "two functions have one name"
  unless decide (S'.module.globals.take S.module.globals.length = S.module.globals) do throw "a global of the input is not the output's"
  let added := S'.module.globals.drop S.module.globals.length
  unless nodupN (S.module.globals.map (·.name) ++ added.map (·.name)) do throw "two globals have one name"
  for b in added do
    unless b.name.startsWith "$" do throw s!"the added global {b.name} is not a $ symbol"
    match b.ty, S'.symbols.lookup b.name, encodeGlobal S'.module.structs b.ty b.init with
    | .array (.int 8) n, some (off, size), some bs =>
      unless size == n && bs.size == n && off + n < 2 ^ 256 do throw s!"the added global {b.name}: its symbol or its bytes do not fit"
    | _, _, _ => throw s!"the added global {b.name} is no byte array with a symbol"
  let addedNames := added.map (·.name)
  unless decide (S.symbols.filter (fun e => !addedNames.contains e.1) = S'.symbols.filter (fun e => !addedNames.contains e.1)) do
    throw "the symbols differ off the added globals"
  for f in S.module.funcs do
    for b in f.blocks do
      for s in b.body do
        match s.inst with
        | .base (.symAddr n) | .base (.symSize n) =>
          if n.startsWith "$" && !(S.module.globals.any (·.name == n)) then
            throw s!"{f.name} reads the symbol {n}, which is no global of the input"
        | _ => pure ()
  let cx : Cx :=
    { structs := S.module.structs
      globals := S.module.globals
      blobMap := blobMapOf S S' added
      blobs := addedNames
      calleeParams := fun g => (S.module.funcN g).map (·.params.map (·.2))
      allowZeroFill := allowZeroFill }
  for (f, f') in S.module.funcs.zip S'.module.funcs do
    if decide (f' = f) then
      if hasConst f then throw s!"{f.name}: a function the pass left alone has a constant reference"
    else
      match checkFunc cx f f' with
      | .ok () => pure ()
      | .error e => throw s!"{f.name}: {e}"

def whySec (allowZeroFill : Bool) (S S' : HSection) : Option String :=
  match secCheck allowZeroFill S S' with
  | .ok () => none
  | .error e => some e

/-- `S'` is the output of the pass on `S`. -/
def checkSec (allowZeroFill : Bool) (S S' : HSection) : Bool := (whySec allowZeroFill S S').isNone

/-- Both sections of `h'` (after) are the output of the pass on those of `h` (before): the code of a deployment may be as long as
    the arguments make it, so the constructor's section may not read the code past its end. -/
def check (h h' : H.Object) : Bool := checkSec false h.init h'.init && checkSec true h.runtime h'.runtime

/-- The first section `check` refuses, with its reason. -/
def why (h h' : H.Object) : Option (String × String) :=
  (whySec false h.init h'.init).map ("init", ·) <|> (whySec true h.runtime h'.runtime).map ("runtime", ·)

end Fe.Sonatina.Stage3.Place.ConstData
