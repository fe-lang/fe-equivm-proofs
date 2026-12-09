import Fe.Sonatina.Global
import Fe.Sonatina.H.Skel
import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.UpdateF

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

Windows: carriers erased or materialized for a call, scalar loads copied from the code (`S3`), the affine lookup (`S2`), the stride-one lookup
through a projection at an index known to be an integer (`Affine1`) and the table of indicator sums (`Table`, at the element's width `iN`, with no term for the elements equal to the base), aggregate loads stored by an `obj.store` (zero fill `A1a`, bulk copy `A1b`, leaf by leaf) or built by `agg.make`
(`A2a`) or copied into a new object (`A2b`), `constref` parameters.  A function with another window is refused with the reason `unmatched …`.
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

/-- The 32 big-endian bytes of a word, pure Lean (matches `(H.wordBytes w).toList`). -/
def wordBytesL (w : Nat) : List UInt8 :=
  List.ofFn fun i : Fin 32 => ((w % 2 ^ 256) >>> (8 * (31 - i.val))).toUInt8

/-- The bytes `const.load` of the initializer reads: one big-endian word for each leaf (`i1` is `0` or `1`, a negative leaf its
    two's complement at its width), in row-major order.  The blob of the pass holds exactly these. -/
def encodeConstWords (structs : List (String × List Ty)) : Nat → Ty → GInit → Option (List UInt8)
  | _, .int bits, .int n =>
    if widths.contains bits && intFits bits n then some (wordBytesL (wrap bits n)) else none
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

/-- An operand of an `add` of the address computation: a number, a form this computation made or a reference parameter, which
    all are integers (the sum of an integer and a pointer would be a pointer, whose word the state decides). -/
def addOperand (params : List Nat) (lin : List (Nat × Lin)) : Operand → Bool
  | .imm b _ => b == 256
  | .var x => (lin.lookup x).isSome || params.contains x

/-- The operand is a variable. -/
def _root_.Fe.Sonatina.Operand.isVarOp : Operand → Bool
  | .var _ => true
  | .imm .. => false

/-- The form of what a pure address statement of the output defines, `none` if the statement is not one: `sym_addr` of a blob,
    `add` of integers whose first operand is a variable (an `add` of an immediate and a form is the affine lookup's last
    statement: `stepLoadAffine`), `mul` by an immediate, `shl` by an immediate amount (the amount is the first operand), `zext`.
    Each result is an integer. -/
def addrStmt (blobs : List String) (params : List Nat) (lin : List (Nat × Lin)) : HStmt → Option (Nat × Lin)
  | ⟨[(d, .int 256)], .base (.symAddr s)⟩ => if blobs.contains s then some (d, ⟨some s, 0, []⟩) else none
  | ⟨[(d, .int 256)], .base (.bin .add a b)⟩ =>
    if a.isVarOp && addOperand params lin a && addOperand params lin b then
      (Lin.add (linOf lin a) (linOf lin b)).map (d, ·)
    else none
  | ⟨[(d, .int 256)], .base (.bin .mul (.imm 256 c) b)⟩ => ((linOf lin b).scale c).map (d, ·)
  | ⟨[(d, .int 256)], .base (.bin .mul a (.imm 256 c))⟩ => ((linOf lin a).scale c).map (d, ·)
  | ⟨[(d, .int 256)], .base (.bin .shl (.imm 256 k) a)⟩ => if k < 256 then ((linOf lin a).scale (2 ^ k)).map (d, ·) else none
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
  /-- The form the output's address computation of the reference must have, as the walk knew the forms when it made the
      reference (or why there is none). -/
  exp : Except String Lin
  /-- For the element at a variable index of a reference to a global that has no dynamic index: the static path `p` of that reference, and
      the struct fields `tl` that `const.proj`s followed from the element.  The reference's value is the global at `p`, then the word of the
      index, then `tl`. -/
  pin : Option (List Nat × List Nat)

/-- The pin an element reference made from this one at a variable index gets: this one points at a global and has no dynamic index. -/
def COrigin.pinOf (o : COrigin) : Option (List Nat × List Nat) :=
  match o.root with
  | .global _ => if o.dyn.isEmpty then some (o.path, []) else none
  | .param _ => none

/-- The pin of the field of a pinned element that a `const.proj` reaches (the path `path` extends this one's): the fields follow. -/
def COrigin.projPin (o : COrigin) (path : List Nat) : Option (List Nat × List Nat) :=
  o.pin.map fun (p, tl) => (p, tl ++ path.drop o.path.length)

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

/-- What the function check reads of the function pair: the section's words, the input function, the ids of the input
    (an id the output defines that is no id of the input is fresh) and the types it declares. -/
structure Fx where
  cx : Cx
  f : HFunc
  fresh : Nat → Bool
  decls : List (Nat × Ty)
  /-- The parameters that are references: the output's value of one is the address, and no statement defines it again. -/
  refParams : List Nat

/-- What the walk of a function knows. -/
structure St where
  org : List (Nat × COrigin) := []
  sub : List (Nat × Operand) := []
  /-- The forms of the pure address statements so far, which read only the reference parameters: the same wherever the statement
      runs. -/
  lin : List (Nat × Lin) := []
  /-- Aggregate loads whose every use is an `obj.store`: erased where they stand, the store carries the window. -/
  agg : List (Nat × (Ty × COrigin)) := []
  /-- The references and deferred aggregates with a dynamic index made in this block (usable in it only: the value of the
      index is the one it has now). -/
  loc : List Nat := []
  /-- Every id the output defines that the input does not (an address statement, a window): defined once, in the whole function, each
      with the id of the input value its statement serves (an address statement serves itself). -/
  owned : List (Nat × Nat) := []
  /-- A value the pass introduced for a window and how many times the output must use it. -/
  scratch : List (Nat × Nat) := []
  /-- The ids whose value nothing in the rest of the current block rebinds: the reference parameters, the ids of the input that the block does not
      define, the results of its phis and the results of the statements it kept that were walked already (the input is in strict SSA form: an id has
      one definition, and the block binds the ids it defines once).  The forms may read these. -/
  fz : List Nat := []
  /-- The ids the block's kept statements defined before this point whose value is an integer whatever the operands are (a `mul`, a shift or a
      division: no pointer's origin is kept).  Frozen like the ids of `fz`; a block starts with none. -/
  ints : List Nat := []

def St.subOp (st : St) : Operand → Operand
  | .var x => (st.sub.lookup x).getD (.var x)
  | .imm b v => .imm b v

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- The output defines the id for a statement of the walk already. -/
def St.isOwned (st : St) (x : Nat) : Bool := (st.owned.map (·.1)).contains x

/-- Take the ids as the output's own, for the value `key` of the input: they are distinct from each other and from every id taken
    before. -/
def St.claim (st : St) (key : Nat) (xs : List Nat) : Option St :=
  if distinct xs && xs.all (fun x => !st.isOwned x) then some { st with owned := xs.map (·, key) ++ st.owned } else none

/-- The form the output's address computation must have: the dynamic indices of the origin, one at a time. -/
def expDyn (_st : St) : Lin → List (Nat × Nat) → Except String Lin
  | l, [] => pure l
  | l, (x, w) :: rest =>
    match l.add ⟨none, 0, [(x, 32 * w)]⟩ with
    | some l' => expDyn _st l' rest
    | none => throw "an index that is an address"

/-- The form the output's address computation of a reference must have, from its root, its static offset in words and its
    dynamic indices. -/
def expLin (cx : Cx) (st : St) (root : CRoot) (off : Nat) (dyn : List (Nat × Nat)) : Except String Lin :=
  match root with
  | .global g =>
    match cx.blobMap.lookup g with
    | some b => expDyn st ⟨some b, 32 * off, []⟩ dyn
    | none => throw s!"no blob holds the words of {g}"
  | .param p => expDyn st ⟨none, 32 * off, [(p, 1)]⟩ dyn

/-- The origin of a reference: where it points and the form of its address. -/
def mkOrigin (cx : Cx) (st : St) (root : CRoot) (ty : Ty) (path : List Nat) (off : Nat) (dyn : List (Nat × Nat))
    (pin : Option (List Nat × List Nat) := none) : COrigin :=
  ⟨root, ty, path, off, dyn, expLin cx st root off dyn, pin⟩

/-- No later statement of the block defines the id of an address statement or an id its form reads. -/
def noClobber (d : Nat) (l : Lin) (rest : List HStmt) : Bool :=
  !(l.terms.any (·.1 == d)) &&
    rest.all fun s => s.dsts.all fun x => x.1 != d && !(l.terms.any (·.1 == x.1))

/-- The form reads only the reference parameters (and a blob and numbers): it is the same wherever its statement runs. -/
def Lin.stable (params : List Nat) (l : Lin) : Bool := l.terms.all fun (x, _) => params.contains x

/-- The leading statements of the output that are pure address statements with fresh ids that nothing else defines: added to the
    forms.  Only forms that read nothing but the reference parameters (no index). -/
def skipFresh (fx : Fx) : St → List HStmt → St × List HStmt
  | st, [] => (st, [])
  | st, s :: rest =>
    match addrStmt fx.cx.blobs fx.refParams st.lin s with
    | some (d, l) =>
      if l.stable st.fz && fx.fresh d && !(st.isOwned d) && noClobber d l rest then
        skipFresh fx { st with lin := (d, l) :: st.lin, owned := (d, d) :: st.owned } rest
      else (st, s :: rest)
    | none => (st, s :: rest)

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

/-- A constant-reference instruction. -/
def _root_.Fe.Sonatina.H.HInst.isConst : H.HInst → Bool
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => true
  | _ => false

/-! ## The walk: each statement of the input against the output's -/

/-- The origin of a reference the block may use: one with a dynamic index only in the block that made it. -/
def originOf (st : St) : Operand → Option COrigin
  | .var x =>
    match st.org.lookup x with
    | some o => if o.dyn.isEmpty || st.loc.contains x then some o else none
    | none => none
  | .imm _ _ => none

/-- The operand is a reference with a dynamic index that another block made: its address form is not known here, the index may have
    changed. -/
def staleRef (st : St) : Operand → Bool
  | .var x => (st.org.lookup x).isSome && (originOf st (.var x)).isNone
  | .imm .. => false

/-- A value of the input that is a reference or a deferred aggregate that a statement reads. -/
def readsRef (st : St) (s : HStmt) : Option Nat :=
  s.inst.ops.findSome? fun o => match o with
    | .var x => if (st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone) then some x else none
    | .imm _ _ => none

/-- The field indices of a `const.proj`, one at a time: the type, the words and the path they reach.  Each index is a
    non-negative immediate (`Val.nonnegIdx`) of a struct's field. -/
def projWalk (structs : List (String × List Ty)) : Ty → Nat → List Nat → List Operand → Except String (Ty × Nat × List Nat)
  | ty, off, path, [] => pure (ty, off, path)
  | .struct name, off, path, .imm b k :: rest =>
    if k < 2 ^ (b - 1) then
      match fieldOff structs name k with
      | some (fty, w) => projWalk structs fty (off + w) (path ++ [k]) rest
      | none => throw "const.proj: a field that is not there"
    else throw "const.proj: an index that is not non-negative"
  | _, _, _, _ :: _ => throw "const.proj: a dynamic index, or a type that is not a struct"

/-- The id of an input value the walk has not taken yet: a reference, a deferred aggregate or a renamed load. -/
def St.newKey (st : St) (d : Nat) : Bool :=
  (st.org.lookup d).isNone && (st.sub.lookup d).isNone && (st.agg.lookup d).isNone

def St.addOrg (st : St) (d : Nat) (o : COrigin) : St :=
  { st with org := (d, o) :: st.org, loc := if o.dyn.isEmpty then st.loc else d :: st.loc }

/-- A reference statement of the input (`const.ref`, `const.proj`, `const.index`): erased, its origin recorded.  `rest` is what
    follows it in its block. -/
def stepRef (fx : Fx) (st : St) (rest : List HStmt) : HStmt → Except String (Option St)
  | ⟨[(d, T)], .constRef ty g⟩ =>
    match fx.cx.globals.find? (·.name == g) with
    | some gl =>
      if gl.ty == ty && T == .constRef ty && Ty.constData fx.cx.structs sizeFuel ty && st.newKey d then
        pure (some (st.addOrg d (mkOrigin fx.cx st (.global g) ty [] 0 [])))
      else throw s!"const.ref {g}: a type other than the global's"
    | none => throw s!"const.ref of {g}, which is no global of the module"
  | ⟨[(d, T)], .constProj baseTy base idxs⟩ =>
    match originOf st base with
    | some o =>
      if o.ty != baseTy then throw "const.proj: the reference is of another type"
      else if idxs.isEmpty then throw "const.proj: no index"
      else
        match projWalk fx.cx.structs baseTy o.off o.path idxs with
        | .ok (ty, off, path) =>
          if T == .constRef ty && st.newKey d then pure (some (st.addOrg d (mkOrigin fx.cx st o.root ty path off o.dyn (o.projPin path))))
          else throw "const.proj: the result is of another type"
        | .error e => throw e
    | none =>
      if staleRef st base then throw "const.proj: a reference with a dynamic index made in another block (no reaching-definition condition)"
      else throw "const.proj of a value that is no reference"
  | ⟨[(d, T)], .constIndex baseTy base idx⟩ =>
    match originOf st base with
    | some o =>
      match baseTy with
      | .array e _ =>
        if o.ty != baseTy then throw "const.index: the reference is of another type"
        else
          match words fx.cx.structs sizeFuel e with
          | some w =>
            if T != .constRef e || !st.newKey d then throw "const.index: the result is of another type"
            else
              match idx with
              | .imm _ k => pure (some (st.addOrg d (mkOrigin fx.cx st o.root e (o.path ++ [k]) (o.off + k * w) o.dyn)))
              | .var x =>
                if fx.decls.lookup x != some (.int 256) then throw "const.index: an index that is no i256"
                else if (st.org.lookup x).isSome || (st.agg.lookup x).isSome || (st.sub.lookup x).isSome then
                  throw "const.index: an index that is a reference or a value the pass removed"
                else if !st.fz.contains x then
                  throw "const.index: an index the block defines (no reaching-definition condition)"
                else pure (some (st.addOrg d (mkOrigin fx.cx st o.root e o.path o.off (o.dyn ++ [(x, w)]) o.pinOf)))
          | none => throw "const.index: an element type with no words"
      | _ => throw "const.index of a type that is not an array"
    | none =>
      if staleRef st base then throw "const.index: a reference with a dynamic index made in another block (no reaching-definition condition)"
      else throw "const.index of a value that is no reference"
  | _ => pure none

/-- The `agg.make` of the output that builds the aggregate `ty` from `args`. -/
def matchMake (fx : Fx) (key : Nat) (ty : Ty) (args : List AggArg) (st : St) :
    List HStmt → Except String (Operand × St × List HStmt)
  | ⟨[(d, ty')], .aggMake ty'' args'⟩ :: rest =>
    if ty' == ty && ty'' == ty && decide (args' = args) && fx.fresh d then
      match st.claim key [d] with
      | some st' => pure (.var d, st', rest)
      | none => throw "an agg.make differs from the constant"
    else throw "an agg.make differs from the constant"
  | _ => throw "the output lacks an agg.make of the constant"

/-- The `agg.make`s of the parts of an aggregate, in order: the arguments of the one that builds it. -/
def matchKids (m : Ty → GInit → St → List HStmt → Except String (Operand × St × List HStmt)) :
    List (Ty × GInit) → List AggArg → St → List HStmt → Except String (List AggArg × St × List HStmt)
  | [], args, st, bo => pure (args, st, bo)
  | (t, g) :: kids, args, st, bo => do
    let (o, st', bo') ← m t g st bo
    matchKids m kids (args ++ [.op o]) st' bo'

/-- The `agg.make` tree of the output that builds the constant `init` of type `ty`: leaves are immediates, an aggregate field is
    the result of the statement before. -/
def matchAgg (fx : Fx) (key : Nat) : Nat → Ty → GInit → St → List HStmt → Except String (Operand × St × List HStmt)
  | _, .int bits, .int n, st, bo =>
    if widths.contains bits && intFits bits n then pure (.imm bits (wrap bits n), st, bo)
    else throw "a leaf out of its type's range"
  | 0, _, _, _, _ => throw "a constant nested too deep"
  | f + 1, .array e len, .array items, st, bo =>
    if items.length != len then throw "an array initializer of another length"
    else do
      let (args, st', bo') ← matchKids (fun t g st bo => matchAgg fx key f t g st bo) (items.map (e, ·)) [] st bo
      matchMake fx key (.array e len) args st' bo'
  | f + 1, .struct name, .struct fields, st, bo =>
    match fx.cx.structs.lookup name with
    | some tys =>
      if tys.length != fields.length then throw "a struct initializer of another arity"
      else do
        let (args, st', bo') ← matchKids (fun t g st bo => matchAgg fx key f t g st bo) (tys.zip fields) [] st bo
        matchMake fx key (.struct name) args st' bo'
    | none => throw "an undeclared struct"
  | _, _, _, _, _ => throw "an initializer of another type"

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

/-- Single-pass use-count map for all variables in `f`. -/
def addUseOp (m : Steps.NatMap Nat) : Operand → Steps.NatMap Nat
  | .var x => m.insert x ((m.find? x).getD 0 + 1)
  | .imm .. => m

def usesMap (f : HFunc) : Steps.NatMap Nat :=
  f.blocks.foldl (fun m b =>
    let m := b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => addUseOp m q.1) m) m
    let m := b.body.foldl (fun m s => s.inst.ops.foldl addUseOp m) m
    b.term.ops.foldl addUseOp m) .empty

private theorem foldl_addUseOp (l : List Operand) (m : Steps.NatMap Nat) (x : Nat) :
    ((l.foldl addUseOp m).find? x).getD 0 = (m.find? x).getD 0 + (l.filter (· == .var x)).length := by
  induction l generalizing m with
  | nil => simp
  | cons o rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases o with
    | imm w n =>
      have hne : (Operand.imm w n == Operand.var x) = false := rfl
      simp [addUseOp, ih, hne]
    | var y =>
      rw [ih]
      have hbeq : (Operand.var y == Operand.var x) = (y == x) := rfl
      simp only [addUseOp, Steps.NatMap.find?_insert, hbeq]
      by_cases h : x = y
      · subst h; simp; omega
      · have hny : (y == x) = false := by simp [Ne.symm h]
        simp [h, hny]

private theorem foldl_addUseOp_inc (l : List (Operand × Nat)) (m : Steps.NatMap Nat) (x : Nat) :
    ((l.foldl (fun m q => addUseOp m q.1) m).find? x).getD 0 =
      (m.find? x).getD 0 + (l.filter fun q => q.1 == .var x).length := by
  induction l generalizing m with
  | nil => simp
  | cons q rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hq : q.1 with
    | imm w n =>
      have hne : (Operand.imm w n == Operand.var x) = false := rfl
      simp only [addUseOp, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih m
    | var y =>
      rw [ih]
      have hbeq : (Operand.var y == Operand.var x) = (y == x) := rfl
      simp only [addUseOp, Steps.NatMap.find?_insert, hbeq]
      by_cases h : x = y
      · subst h; simp; omega
      · have hny : (y == x) = false := by simp [Ne.symm h]
        simp [h, hny]

private theorem foldl_phis_uses (ps : List Phi) (m : Steps.NatMap Nat) (x : Nat) :
    ((ps.foldl (fun m φ => φ.incoming.foldl (fun m q => addUseOp m q.1) m) m).find? x).getD 0 =
      (m.find? x).getD 0 + (ps.map fun φ => (φ.incoming.filter fun q => q.1 == .var x).length).sum := by
  induction ps generalizing m with
  | nil => simp
  | cons φ rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, foldl_addUseOp_inc]; omega

private theorem foldl_body_uses (bs : List HStmt) (m : Steps.NatMap Nat) (x : Nat) :
    ((bs.foldl (fun m s => s.inst.ops.foldl addUseOp m) m).find? x).getD 0 =
      (m.find? x).getD 0 + (bs.map fun s => (s.inst.ops.filter (· == .var x)).length).sum := by
  induction bs generalizing m with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, foldl_addUseOp]; omega

theorem usesMap_getD (f : HFunc) (x : Nat) : ((usesMap f).find? x).getD 0 = usesOf f x := by
  unfold usesMap usesOf
  suffices h : ∀ (bs : List HBlock) (m : Steps.NatMap Nat),
      ((bs.foldl (fun m b =>
        let m := b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => addUseOp m q.1) m) m
        let m := b.body.foldl (fun m s => s.inst.ops.foldl addUseOp m) m
        b.term.ops.foldl addUseOp m) m).find? x).getD 0 =
      bs.foldl (fun n b =>
        n + (b.phis.map fun φ => (φ.incoming.filter fun q => q.1 == .var x).length).sum +
          (b.body.map fun s => (s.inst.ops.filter (· == .var x)).length).sum +
          (b.term.ops.filter (· == .var x)).length) ((m.find? x).getD 0) by
    simpa [Steps.NatMap.find?_empty] using h f.blocks .empty
  intro bs
  induction bs with
  | nil => intro m; rfl
  | cons b rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih, foldl_addUseOp, foldl_body_uses, foldl_phis_uses]

/-- The window of a scalar `const.load` (`S3`): `alloca i256; evm_code_copy p a 32; mload p iN`, `a` the address of the reference. -/
def stepLoadScalar (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  match ty with
  | .int bits =>
    if !(widths.contains bits) || o.ty != ty then throw "a scalar load of a type other than the reference's"
    else
      let exp ← o.exp
      match bo with
      | ⟨[(p, .ptr (.int 256))], .base (.alloca (.int 256))⟩ ::
          ⟨[], .base (.evm .codeCopy [.var p', a, .imm 256 32])⟩ ::
          ⟨[(d', ty')], .base (.mload (.var p'') ty'')⟩ :: rest =>
        match st.claim d [p, d'] with
        | some st1 =>
          if p == p' && p == p'' && ty' == ty && ty'' == ty && fx.fresh p && fx.fresh d' && decide (linOf st.lin a = exp) &&
              addOperand fx.refParams st.lin a && st.newKey d then
            pure ({ st1 with sub := (d, .var d') :: st1.sub, scratch := (p, 2) :: st1.scratch }, rest)
          else throw s!"unmatched scalar const.load v{d}"
        | none => throw s!"unmatched scalar const.load v{d}"
      | _ => throw s!"unmatched scalar const.load v{d}"
  | _ => throw "a scalar load of a type that is no integer"

/-- The words `c, c + k, c + 2k, …` of an array, as numbers. -/
def isProg (c k : Nat) : List GInit → Bool
  | [] => true
  | .int n :: rest => n == (c : Int) && isProg (c + k) k rest
  | _ => false

/-- The affine lookup window (`S2`): the reference is an element at a variable index `x` of an array of `i256` whose words are
    `c, c + k, …` (all below `2^255`: the leaves that fit `i256` without wrapping).  The pass computes `c + k * x` instead of reading
    the code: `d1 = mul x k` (an address statement: the walk took it as the form `k * x`), then the window's one statement `d2 = add c d1`. -/
def stepLoadAffine (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) :=
  match bo with
  | ⟨[(d2, .int 256)], .base (.bin .add (.imm 256 c) (.var d1))⟩ :: rest =>
    match o.root, o.pin, o.dyn, st.lin.lookup d1 with
    | .global g, some (p, []), [(x, 1)], some ⟨none, 0, [(x', k)]⟩ =>
      match fx.cx.globals.find? (·.name == g) with
      | some gl =>
        match evalConstPath fx.cx.structs gl.ty gl.init p with
        | .ok (.array (.int 256) len) (.array items) =>
          if ty == .int 256 && o.ty == ty && x' == x && items.length == len && isProg c k items &&
              (items.isEmpty || c + k * (items.length - 1) < 2 ^ 255) && fx.fresh d2 && st.newKey d then
            match st.claim d [d2] with
            | some st1 => pure ({ st1 with sub := (d, .var d2) :: st1.sub }, rest)
            | none => throw s!"unmatched affine const.load v{d}"
          else throw s!"unmatched affine const.load v{d}"
        | _ => throw s!"unmatched affine const.load v{d}"
      | none => throw s!"unmatched affine const.load v{d}"
    | _, _, _, _ => throw s!"unmatched affine const.load v{d}"
  | _ => throw s!"unmatched affine const.load v{d}"

/-- A path ends in the leaf `c` of `i256`. -/
def isLeaf (r : CPathRes) (c : Nat) : Bool :=
  match r with
  | .ok (.int 256) (.int n) => n == (c : Int)
  | _ => false

/-- The words `c, c + 1, …` at the path `tl` of each element of an array of the type `e`. -/
def isProgAt (structs : List (String × List Ty)) (e : Ty) (tl : List Nat) : Nat → List GInit → Bool
  | _, [] => true
  | c, item :: rest => isLeaf (evalConstPath structs e item tl) c && isProgAt structs e tl (c + 1) rest

/-- The stride-one lookup (`Affine1`): the reference is the field `tl` of the element at the variable index `x` of an array whose such
    fields are `c, c + 1, …` (all below `2^255`).  The pass computes `c + x` with no `mul` and no read of the code: the one statement
    `d2 = add c x`.  The sum of an integer and a pointer is a pointer, so `x` must be an integer whatever the run: the result of a
    statement the walk kept (`St.ints`). -/
def stepLoadAffine1 (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) :=
  match bo with
  | ⟨[(d2, .int 256)], .base (.bin .add (.imm 256 c) (.var x'))⟩ :: rest =>
    match o.root, o.pin, o.dyn with
    | .global g, some (p, tl), [(x, 1)] =>
      match fx.cx.globals.find? (·.name == g) with
      | some gl =>
        match evalConstPath fx.cx.structs gl.ty gl.init p with
        | .ok (.array e len) (.array items) =>
          if ty == .int 256 && o.ty == ty && x' == x && st.ints.contains x && items.length == len &&
              isProgAt fx.cx.structs e tl c items && (items.isEmpty || c + (items.length - 1) < 2 ^ 255) && fx.fresh d2 &&
              st.newKey d then
            match st.claim d [d2] with
            | some st1 => pure ({ st1 with sub := (d, .var d2) :: st1.sub }, rest)
            | none => throw s!"unmatched stride-one const.load v{d}"
          else throw s!"unmatched stride-one const.load v{d}"
        | _ => throw s!"unmatched stride-one const.load v{d}"
      | none => throw s!"unmatched stride-one const.load v{d}"
    | _, _, _ => throw s!"unmatched stride-one const.load v{d}"
  | _ => throw s!"unmatched stride-one const.load v{d}"

/-- One term of the indicator sum at `iN` for the element `n` at the index `k` (`Table`): `e = eq x k; z = zext e iN; m = mul z δ; a = add acc m`,
    `δ` the element's word less the base `b` (mod `2^N`) and `acc` the sum so far.  The sum becomes `a`.  `none` if the output does not start so. -/
def matchTerm (fx : Fx) (key x N b k : Nat) (n : Int) (acc : Operand) (st : St) (bo : List HStmt) :
    Option (Operand × St × List HStmt) :=
  match bo with
  | ⟨[(e, .int 1)], .base (.cmp .eq (.var x') (.imm 256 k'))⟩ :: ⟨[(z, .int N₁)], .base (.cast .zext (.var e') (.int N₂))⟩ ::
      ⟨[(m, .int N₃)], .base (.bin .mul (.var z') (.imm N₄ δ))⟩ :: ⟨[(a, .int N₅)], .base (.bin .add acc' (.var m'))⟩ :: bo' =>
    match st.claim key [e, z, m, a] with
    | some st1 =>
      if x' == x && k' == k && e' == e && z' == z && m' == m && decide (acc' = acc) && N₁ == N && N₂ == N && N₃ == N && N₄ == N &&
          N₅ == N && δ == (wrap N n + 2 ^ N - b) % 2 ^ N && fx.fresh e && fx.fresh z && fx.fresh m && fx.fresh a then
        some (.var a, st1, bo')
      else none
    | none => none
  | _ => none

/-- The table `w_0, w_1, …` of `iN` as the output reads it without the code (`Table`): the element at the index `k` has the term of
    `matchTerm`, or its word is the base `b` (the term's delta is zero, the pass leaves it out).  The sum is `acc` at the end. -/
def matchTable (fx : Fx) (key x N b : Nat) : Nat → List GInit → Operand → St → List HStmt →
    Except String (Operand × St × List HStmt)
  | _, [], acc, st, bo => pure (acc, st, bo)
  | k, .int n :: rest, acc, st, bo =>
    if !intFits N n then throw "a leaf out of its type's range"
    else
      match matchTerm fx key x N b k n acc st bo with
      | some (acc', st', bo') => matchTable fx key x N b (k + 1) rest acc' st' bo'
      | none =>
        if wrap N n == b then matchTable fx key x N b (k + 1) rest acc st bo
        else throw s!"element {k} of the table is not the base and has no term of the indicator sum"
  | _, _, _, _, _ => throw "a table of something other than integers"

/-- A scalar `const.load` at a variable index of a small table whose words are no progression (`Table`): the pass reads no code and
    computes the sum `b + Σ_{k ∈ K} (x == k) * (w_k - b)` at the element's width, over the elements `K` that differ from the base `b`
    (the first term's accumulator, an immediate).  Like the affine lookup it needs the pin: the reference is the global at `p ++ [word of x]`. -/
def stepLoadTable (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) : Except String (St × List HStmt) :=
  match o.root, o.pin, o.dyn, bo with
  | .global g, some (p, []), [(x, 1)], _ :: _ :: _ :: ⟨_, .base (.bin .add (.imm N b) _)⟩ :: _ =>
    match fx.cx.globals.find? (·.name == g) with
    | some gl =>
      match evalConstPath fx.cx.structs gl.ty gl.init p with
      | .ok (.array (.int N') len) (.array items) =>
        if ty == .int N && N' == N && o.ty == ty && widths.contains N && items.length == len && b < 2 ^ N && st.newKey d then
          match matchTable fx d x N b 0 items (.imm N b) st bo with
          | .ok (.var r, st1, bo1) => pure ({ st1 with sub := (d, .var r) :: st1.sub }, bo1)
          | .ok (.imm .., _, _) => throw s!"unmatched table const.load v{d}"
          | .error e => throw e
        else throw s!"unmatched table const.load v{d}"
      | _ => throw s!"unmatched table const.load v{d}"
    | none => throw s!"unmatched table const.load v{d}"
  | _, _, _, _ => throw s!"unmatched table const.load v{d}"

/-- What an aggregate load reads, when it is static: the initializer at the path of a reference to a global, which must be of
    the type and fit it. -/
def staticLeaf (fx : Fx) (ty : Ty) (o : COrigin) : Option GInit :=
  match o.root with
  | .global g =>
    if o.dyn.isEmpty then
      match fx.cx.globals.find? (·.name == g) with
      | some gl =>
        match evalConstPath fx.cx.structs gl.ty gl.init o.path with
        | .ok lty linit => if lty == ty && (ginitToVal fx.cx.structs sizeFuel lty linit).isSome then some linit else none
        | _ => none
      | none => none
    else none
  | .param _ => none

/-- The deferred aggregate reads only zeros: a global of the input, at a static path, whose initializer there is all zero. -/
def zeroLeaf (fx : Fx) (o : COrigin) : Bool :=
  match o.root with
  | .global g =>
    o.dyn.isEmpty &&
      (match fx.cx.globals.find? (·.name == g) with
       | some gl => match evalConstPath fx.cx.structs gl.ty gl.init o.path with
         | .ok _ linit => GInit.isZero linit
         | _ => false
       | none => false)
  | .param _ => false

/-- The by-value load of an aggregate that is no `obj.store`'s (`A2b`): `a = obj.alloc T; p = obj.materialize.stack a`, then the constant
    is copied from the code into the object, zeros by `evm_code_size; evm_code_copy p z n` (`z` the code's size) or the bytes at the
    reference's address by `evm_code_copy p addr n`, and `obj.load T a` is the value.  `a` and `p` are read by the window only. -/
def stepLoadAlloc (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) :=
  match words fx.cx.structs sizeFuel ty with
  | none => throw "an aggregate with no words"
  | some w =>
    match bo with
    | ⟨[(a, .objRef ty1)], .objAlloc ty2⟩ :: ⟨[(p, .ptr ty3)], .objMaterializeStack ty4 (.var a1)⟩ :: rest =>
      let head := w != 0 && ty1 == ty && ty2 == ty && ty3 == ty && ty4 == ty && a1 == a && fx.fresh a && fx.fresh p
      match rest with
      | ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩ :: ⟨[], .base (.evm .codeCopy [.var p', .var z', .imm 256 n'])⟩ ::
          ⟨[(d', ty5)], .objLoad ty6 (.var a2)⟩ :: rest2 =>
        match st.claim d [a, p, z, d'] with
        | some st1 =>
          if head && p' == p && z' == z && n' == 32 * w && ty5 == ty && ty6 == ty && a2 == a && fx.fresh z && fx.fresh d' &&
              fx.cx.allowZeroFill && (staticLeaf fx ty o).any GInit.isZero then
            pure ({ st1 with sub := (d, .var d') :: st1.sub, scratch := (a, 2) :: (p, 1) :: (z, 1) :: st1.scratch }, rest2)
          else throw s!"unmatched by-value aggregate const.load v{d}"
        | none => throw s!"unmatched by-value aggregate const.load v{d}"
      | ⟨[], .base (.evm .codeCopy [.var p', addr, .imm 256 n'])⟩ :: ⟨[(d', ty5)], .objLoad ty6 (.var a2)⟩ :: rest2 =>
        match o.exp, st.claim d [a, p, d'] with
        | .ok exp, some st1 =>
          if head && p' == p && n' == 32 * w && ty5 == ty && ty6 == ty && a2 == a && fx.fresh d' && decide (linOf st.lin addr = exp) &&
              addOperand fx.refParams st.lin addr then
            pure ({ st1 with sub := (d, .var d') :: st1.sub, scratch := (a, 2) :: (p, 1) :: st1.scratch }, rest2)
          else throw s!"unmatched by-value aggregate const.load v{d}"
        | .error e, _ => throw e
        | _, none => throw s!"unmatched by-value aggregate const.load v{d}"
      | _ => throw s!"unmatched by-value aggregate const.load v{d}"
    | _ => throw s!"unmatched by-value aggregate const.load v{d}"

/-- An aggregate `const.load`: erased where its every use is an `obj.store` (the store carries the window), else rebuilt by `agg.make`
    or by copying the constant into an object (`stepLoadAlloc`). -/
def stepLoadAgg (fx : Fx) (st : St) (d : Nat) (ty : Ty) (o : COrigin) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  let leaf := staticLeaf fx ty o
  if o.ty != ty || !st.newKey d then throw "an aggregate load of a type other than the reference's"
  else if storeOnly fx.f d then
    if (match o.root with | .global _ => o.dyn.isEmpty | .param _ => true) &&
        (leaf.isSome || (match o.root with | .param _ => true | _ => false)) then
      pure ({ st with agg := (d, (ty, o)) :: st.agg, loc := if o.dyn.isEmpty then st.loc else d :: st.loc }, bo)
    else throw "a deferred aggregate load that reads nothing static"
  else
    match bo with
    | ⟨_, .objAlloc _⟩ :: _ => stepLoadAlloc fx st d ty o bo
    | _ =>
      match leaf with
      | some linit =>
        let (r, st', bo') ← matchAgg fx d sizeFuel ty linit st bo
        pure ({ st' with sub := (d, r) :: st'.sub, agg := (d, (ty, o)) :: st'.agg }, bo')
      | none => throw s!"unmatched aggregate const.load v{d}"

/-- The writes of the elements of an array one after the other, from the index `i`: for each one `v = obj.index [e; len] base i` (a fresh
    id the walk takes) and then what `m` matches of the element's own write at `v`. -/
def matchElems (fx : Fx) (m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)) (aty e : Ty) (base : Operand) :
    Nat → List GInit → St → List HStmt → Except String (St × List HStmt)
  | _, [], st, bo => pure (st, bo)
  | i, g :: gs, st, bo =>
    match bo with
    | ⟨[(v, .objRef e')], .objIndex aty' base' (.imm 64 i')⟩ :: bo =>
      if e' == e && aty' == aty && base' == base && i' == i && fx.fresh v then
        match st.claim v [v] with
        | some st1 =>
          match m e g (.var v) st1 bo with
          | .ok (st2, bo2) => matchElems fx m aty e base (i + 1) gs st2 bo2
          | .error err => throw err
        | none => throw "an obj.index of the leaf write differs"
      else throw "an obj.index of the leaf write differs"
    | _ => throw "the leaf write lacks an obj.index"

/-- The writes of the fields of a struct one after the other, from the field `k`: for each one `v = obj.proj S base k` and then what
    `m` matches of the field's own write at `v`. -/
def matchFields (fx : Fx) (m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)) (sty : Ty) (base : Operand) :
    Nat → List (Ty × GInit) → St → List HStmt → Except String (St × List HStmt)
  | _, [], st, bo => pure (st, bo)
  | k, (t, g) :: rest, st, bo =>
    match bo with
    | ⟨[(v, .objRef t')], .objProj sty' base' [.imm 64 k']⟩ :: bo =>
      if t' == t && sty' == sty && base' == base && k' == k && fx.fresh v then
        match st.claim v [v] with
        | some st1 =>
          match m t g (.var v) st1 bo with
          | .ok (st2, bo2) => matchFields fx m sty base (k + 1) rest st2 bo2
          | .error err => throw err
        | none => throw "an obj.proj of the leaf write differs"
      else throw "an obj.proj of the leaf write differs"
    | _ => throw "the leaf write lacks an obj.proj"

/-- The write of the constant `init` of type `ty` at `base`, leaf by leaf (the pass's write of a small constant aggregate): the
    elements and fields in order, depth first, each reached by an `obj.index` or `obj.proj` of an immediate, each leaf stored by
    `obj.store iN leaf imm`, the immediate its value in the initializer. -/
def matchLeaves (fx : Fx) : Nat → Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)
  | _, .int bits, .int n, base, st, ⟨[], .objStore (.int bits') obj (.imm b v)⟩ :: bo =>
    if bits' == bits && obj == base && b == bits && v == wrap bits n && widths.contains bits && intFits bits n then pure (st, bo)
    else throw "a leaf store that is not the constant's"
  | 0, _, _, _, _, _ => throw "a constant nested too deep"
  | f + 1, .array e len, .array items, base, st, bo =>
    if items.length != len then throw "an array initializer of another length"
    else
      match words fx.cx.structs f e with
      | some w =>
        if w == 0 then throw "an array of zero-size elements"
        else matchElems fx (matchLeaves fx f) (.array e len) e base 0 items st bo
      | none => throw "an element type with no words"
  | f + 1, .struct name, .struct fields, base, st, bo =>
    match fx.cx.structs.lookup name with
    | some tys =>
      if tys.length != fields.length then throw "a struct initializer of another arity"
      else
        match tys.mapM (words fx.cx.structs f) with
        | some ws =>
          if ws.any (· == 0) then throw "a struct with a zero-size field"
          else matchFields fx (matchLeaves fx f) (.struct name) base 0 (tys.zip fields) st bo
        | none => throw "a field type with no words"
    | none => throw "an undeclared struct"
  | _, _, _, _, _, _ => throw "an initializer of another type"

/-- The operand is no id that the walk has yet to take: an immediate, an id it took, or an id of the input. -/
def _root_.Fe.Sonatina.Operand.settled (fx : Fx) (st : St) : Operand → Bool
  | .var x => (st.owned.map (·.1)).contains x || !fx.fresh x
  | .imm .. => true

/-- The output starts the leaf-by-leaf write of an aggregate at `base`: with an `obj.index` or `obj.proj` of it. -/
def startsLeaves (base : Operand) : List HStmt → Bool
  | ⟨_, .objIndex _ b _⟩ :: _ => b == base
  | ⟨_, .objProj _ b _⟩ :: _ => b == base
  | _ => false

/-- The `obj.store` of a deferred aggregate: `obj.materialize.stack dst; evm_code_size; evm_code_copy p z n` (zero fill, `A1a`), or
    `obj.materialize.stack dst; evm_code_copy p a n` (bulk copy, `A1b`), or the writes of its leaves one by one (`matchLeaves`). -/
def stepStore (fx : Fx) (st : St) (ty : Ty) (dst : Operand) (aty : Ty) (o : COrigin)
    (bo : List HStmt) : Except String (St × List HStmt) := do
  if ty != aty then throw "an obj.store of another type than the loaded aggregate"
  else
    let some w := words fx.cx.structs sizeFuel ty | throw "an aggregate with no words"
    let n := 32 * w
    if n == 0 then throw "a zero-sized aggregate"
    else
      let dst' := st.subOp dst
      if startsLeaves dst' bo then
        if !dst'.settled fx st then
          throw "a leaf-by-leaf write at an id the walk has not taken"
        else
          match staticLeaf fx ty o with
          | some linit => matchLeaves fx sizeFuel ty linit dst' st bo
          | none => throw "a leaf-by-leaf write of an aggregate that reads nothing static"
      else
      match bo with
      | ⟨[(p, .ptr ty2)], .objMaterializeStack ty3 dst2⟩ :: rest =>
        if !(ty2 == ty && ty3 == ty && decide (dst2 = dst') && fx.fresh p) then throw "an obj.materialize.stack differs"
        else
          match st.claim p [p] with
          | none => throw "an obj.materialize.stack differs"
          | some st0 =>
          let (st, rest) := skipFresh fx st0 rest
          match rest with
          | ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩ ::
              ⟨[], .base (.evm .codeCopy [.var p', .var z', .imm 256 n'])⟩ :: rest2 =>
            match st.claim p [z] with
            | some st1 =>
              if fx.cx.allowZeroFill && zeroLeaf fx o && p == p' && z == z' && n == n' && fx.fresh z then
                pure ({ st1 with scratch := (p, 1) :: (z, 1) :: st1.scratch }, rest2)
              else throw "a zero fill that is not one"
            | none => throw "a zero fill that is not one"
          | ⟨[], .base (.evm .codeCopy [.var p', a, .imm 256 n'])⟩ :: rest2 =>
            let exp ← o.exp
            if p == p' && n == n' && decide (linOf st.lin a = exp) && addOperand fx.refParams st.lin a then
              pure ({ st with scratch := (p, 1) :: st.scratch }, rest2)
            else throw "a bulk copy that is not one"
          | _ => throw "unmatched deferred obj.store"
      | _ => throw "unmatched deferred obj.store"

/-- The argument `a'` of the output for the argument `a` of the input at the parameter type `pt`: the address the form of the
    reference's origin says, for a `constref`; the argument renamed, for another. -/
def argOk (rp : List Nat) (st : St) (pt : Ty) (a a' : Operand) : Bool :=
  match pt with
  | .constRef t =>
    match originOf st a with
    | some o => o.ty == t && addOperand rp st.lin a' && (match o.exp with | .ok exp => decide (linOf st.lin a' = exp) | .error _ => false)
    | none => false
  | _ =>
    match a with
    | .var x => !((st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone)) && decide (a' = st.subOp a)
    | .imm .. => decide (a' = a)

/-- Why `argOk` does not hold. -/
def argWhy (st : St) (g : String) (pt : Ty) (a a' : Operand) : String :=
  match pt with
  | .constRef t =>
    match originOf st a with
    | some o =>
      if o.ty != t then s!"a call of {g}: a reference to another type"
      else match o.exp with
        | .ok _ => s!"a call of {g}: an argument is not the address of its reference (a key of the forms or a reference parameter)"
        | .error e => e
    | none => s!"a call of {g}: a constref parameter gets a value that is no reference"
  | _ =>
    match a with
    | .var x =>
      if (st.org.lookup x).isSome || (st.agg.lookup x).isSome then s!"a call of {g}: a reference for a parameter that is not one"
      else s!"a call of {g}: an argument differs"
    | .imm .. => s!"a call of {g}: an argument differs"

/-- The arguments of a call of a function of the input: the address of each reference for a `constref` parameter, the others kept. -/
def checkArgs (fx : Fx) (st : St) (g : String) : List Operand → List Operand → List Ty → Except String Unit
  | a :: as, a' :: as', pt :: ps => do
    unless argOk fx.refParams st pt a a' do throw (argWhy st g pt a a')
    checkArgs fx st g as as' ps
  | [], [], [] => pure ()
  | _, _, _ => throw s!"unmatched call of {g}"

/-- A call of a function of the input: the arguments of `constref` parameters are the addresses of the references, the others are kept. -/
def stepCall (fx : Fx) (st : St) (s : HStmt) (g : String) (args : List Operand) (ps : List Ty) (bo : List HStmt) :
    Except String (St × List HStmt) := do
  match bo with
  | ⟨dsts', .base (.call g' args')⟩ :: rest =>
    unless g' == g && decide (dsts' = s.dsts) && args'.length == args.length && ps.length == args.length do
      throw s!"unmatched call of {g}"
    checkArgs fx st g args args' ps
    pure (st, rest)
  | _ => throw s!"unmatched call of {g}"

/-- A statement of the input that is not a reference: its window, or itself. -/
def stepStmt (fx : Fx) (st : St) (s : HStmt) (bo : List HStmt) : Except String (St × List HStmt) :=
  match s with
  | ⟨[(d, T)], .constLoad ty r⟩ =>
    match originOf st r with
    | some o =>
      if T != ty then throw "const.load: the result is of another type"
      else if Ty.value ty then
        match stepLoadAffine fx st d ty o bo with
        | .ok r => pure r
        | .error _ =>
          match stepLoadAffine1 fx st d ty o bo with
          | .ok r => pure r
          | .error _ =>
            match stepLoadTable fx st d ty o bo with
            | .ok r => pure r
            | .error _ => stepLoadScalar fx st d ty o bo
      else stepLoadAgg fx st d ty o bo
    | none =>
      if staleRef st r then throw "const.load: a reference with a dynamic index made in another block (no reaching-definition condition)"
      else throw "const.load of a value that is no reference"
  | ⟨[], .objStore ty dst (.var v)⟩ =>
    match st.agg.lookup v with
    | some (aty, o) =>
      if !(o.dyn.isEmpty || st.loc.contains v) then throw "a deferred aggregate with a dynamic index, used where its index may have changed"
      else
        match originOf st dst with
        | some _ => throw "an obj.store into a reference"
        | none =>
          match stepStore fx st ty dst aty o bo with
          | .ok r => pure r
          | .error e =>
            if (st.sub.lookup v).isSome then
              match keep with
              | .ok r => pure r
              | .error _ => throw e
            else throw e
    | none => keep
  | ⟨_, .base (.call g args)⟩ =>
    match fx.cx.calleeParams g with
    | some ps => stepCall fx st s g args ps bo
    | none => keep
  | _ => keep
where
  keep : Except String (St × List HStmt) :=
    match readsRef st s with
    | some x => throw s!"a statement keeps v{x}, a constref or an aggregate load the pass removed"
    | none =>
      if s.inst.isConst then throw "a constant-reference statement the pass cannot have written"
      else
        match bo with
        | s' :: rest =>
          if decide (s' = s.mapOps st.subOp) then pure (st, rest) else throw "a statement differs"
        | [] => throw "the output lacks a statement"

/-- The results of a statement the pass keeps, which the output binds to the same ids (a constant statement is removed: its result is erased or
    renamed). -/
def keptIds (s : HStmt) : List Nat := if s.inst.isConst then [] else s.dsts.map (·.1)

/-- The `bin` operations that keep the origin of a pointer operand (`ptrBin`): every other gives an integer, whatever its operands are. -/
def _root_.Fe.Sonatina.BinOp.keepsPtr : BinOp → Bool
  | .add | .sub | .and | .or | .xor => true
  | _ => false

/-- The id a statement binds to an integer whatever its operands are: the one result of a `bin` that keeps no pointer's origin. -/
def intIds : HStmt → List Nat
  | ⟨[(d, .int 256)], .base (.bin op _ _)⟩ => if op.keepsPtr then [] else [d]
  | _ => []

/-- The walk state after the statement `s`: the ids it keeps are frozen for the rest of the block (the input is in strict SSA form, so nothing
    binds them again there), and a reference may take one as its index.  Those that are integers are recorded. -/
def St.freeze (st : St) (s : HStmt) : St := { st with fz := keptIds s ++ st.fz, ints := intIds s ++ st.ints }

/-- A block's statements against the output's, from the leaves up: the state, and what the output has left. -/
def walkBody (fx : Fx) : St → List HStmt → List HStmt → Except String (St × List HStmt)
  | st, [], bo => pure (skipFresh fx st bo)
  | st, s :: rest, bo => do
    let (st, bo) := skipFresh fx st bo
    match ← stepRef fx st rest s with
    | some st' => walkBody fx st' rest bo
    | none =>
      let (st', bo') ← stepStmt fx st s bo
      walkBody fx (st'.freeze s) rest bo'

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

/-- The ids a block defines. -/
def blockDefs (b : HBlock) : List Nat := b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1)

/-- What nothing in the block `b` rebinds, as it starts: the reference parameters and the ids of the input it does not define. -/
def fzOf (fx : Fx) (b : HBlock) : List Nat := fx.refParams ++ fx.f.ids.filter fun y => !(blockDefs b).contains y

/-- What the walk of the body of `b` starts with frozen: `fzOf` and the results of its phis (bound before its first statement, never again). -/
def fzStart (fx : Fx) (b : HBlock) : List Nat := b.phis.map (·.dst) ++ fzOf fx b

/-- The forms that read only the ids `fz` (frozen in a block): the ones that still hold there. -/
def stableLin (fz : List Nat) (lin : List (Nat × Lin)) : List (Nat × Lin) := lin.filter fun (_, l) => l.stable fz

/-- What the walk of a block started and ended with: the forms of its address statements and the keys of the references and deferred
    aggregates with a dynamic index that it may use. -/
structure End where
  linIn : List (Nat × Lin)
  locIn : List Nat
  lin : List (Nat × Lin)
  loc : List Nat

/-- What each block started and ended with, by block id. -/
abbrev Ends := List (Nat × End)

/-- The key `x` of a reference or a deferred aggregate the walk has taken may be carried into a block that freezes `fz`: the ids of its
    dynamic indices are frozen there. -/
def locKeyOk (fz : List Nat) (st : St) (x : Nat) : Bool :=
  match st.org.lookup x, st.agg.lookup x with
  | some o, _ => o.dyn.all fun y => fz.contains y.1
  | none, some a => a.2.dyn.all fun y => fz.contains y.1
  | none, none => false

/-- What a block starts with: the forms and the references its immediate dominator ended with, those that read only ids the block does
    not rebind (none for a block without a dominator: the entry).  Every path to the block went through the dominator; `checkEdges`
    asks that every predecessor has them at its end. -/
def startOf (fx : Fx) (st : St) (idom : Nat → Option Nat) (E : Ends) (b : HBlock) :
    Except String (List (Nat × Lin) × List Nat) :=
  match idom b.id with
  | none => pure ([], [])
  | some p =>
    match E.lookup p with
    | some e => pure (stableLin (fzOf fx b) e.lin, e.loc.filter (locKeyOk (fzOf fx b) st))
    | none => throw s!"block{b.id}: walked before its dominator"

/-- The blocks, one after the other: each one's windows from the tables the blocks before it left and the forms and references its
    dominator left. -/
def walkBlocks (fx : Fx) (idom : Nat → Option Nat) : St → Ends → List (HBlock × HBlock) → Except String (St × Ends)
  | st, E, [] => pure (st, E)
  | st, E, (b, b') :: rest =>
    match startOf fx st idom E b with
    | .error e => .error e
    | .ok (l₀, loc₀) =>
      match walkBody fx { st with lin := l₀, loc := loc₀, fz := fzStart fx b, ints := [] } b.body b'.body with
      | .error e => .error e
      | .ok (st1, bo) =>
        if bo.isEmpty then walkBlocks fx idom st1 ((b.id, ⟨l₀, loc₀, st1.lin, st1.loc⟩) :: E) rest
        else throw s!"block{b.id}: the output has statements no window explains"

/-- `fzOf` using precomputed `f.ids` and a `NatMap` set for `blockDefs`. -/
def fzOfWith (refParams fids : List Nat) (b : HBlock) : List Nat :=
  let defs := natSet (blockDefs b)
  refParams ++ fids.filter fun y => (defs.find? y).isNone

theorem fzOfWith_eq (fx : Fx) (b : HBlock) : fzOfWith fx.refParams fx.f.ids b = fzOf fx b := by
  simp only [fzOfWith, fzOf, natSet_find?_isNone]

/-- `startOf` given precomputed `fz` for `b`. -/
def startOfWith (st : St) (idom : Nat → Option Nat) (E : Ends) (b : HBlock) (fz : List Nat) :
    Except String (List (Nat × Lin) × List Nat) :=
  match idom b.id with
  | none => pure ([], [])
  | some p =>
    match E.lookup p with
    | some e => pure (stableLin fz e.lin, e.loc.filter (locKeyOk fz st))
    | none => throw s!"block{b.id}: walked before its dominator"

/-- `walkBlocks` computing `fzOf` once per block from precomputed `fids`. -/
def walkBlocksM (fx : Fx) (fids : List Nat) (idom : Nat → Option Nat) : St → Ends → List (HBlock × HBlock) → Except String (St × Ends)
  | st, E, [] => pure (st, E)
  | st, E, (b, b') :: rest =>
    let fz := fzOfWith fx.refParams fids b
    match startOfWith st idom E b fz with
    | .error e => .error e
    | .ok (l₀, loc₀) =>
      match walkBody fx { st with lin := l₀, loc := loc₀, fz := b.phis.map (·.dst) ++ fz, ints := [] } b.body b'.body with
      | .error e => .error e
      | .ok (st1, bo) =>
        if bo.isEmpty then walkBlocksM fx fids idom st1 ((b.id, ⟨l₀, loc₀, st1.lin, st1.loc⟩) :: E) rest
        else throw s!"block{b.id}: the output has statements no window explains"

theorem walkBlocksM_eq (fx : Fx) (idom : Nat → Option Nat) :
    ∀ st E bs, walkBlocksM fx fx.f.ids idom st E bs = walkBlocks fx idom st E bs
  | _, _, [] => rfl
  | st, E, (b, b') :: rest => by
    simp only [walkBlocksM, walkBlocks, fzOfWith_eq, fzStart]
    have hst : startOfWith st idom E b (fzOf fx b) = startOf fx st idom E b := rfl
    rw [hst]
    cases startOf fx st idom E b with
    | error _ => rfl
    | ok p =>
      dsimp only
      cases walkBody fx { st with lin := p.1, loc := p.2, fz := b.phis.map (·.dst) ++ fzOf fx b, ints := [] } b.body b'.body with
      | error _ => rfl
      | ok q =>
        dsimp only
        by_cases h : q.2.isEmpty
        · simp [h, walkBlocksM_eq]
        · simp [h]

/-- The block that ended with `eb` hands the block that started with `ed` every form and reference it starts with. -/
def edgeOk (eb ed : End) : Bool :=
  ed.linIn.all (fun (k, l) => decide (eb.lin.lookup k = some l)) && ed.locIn.all eb.loc.contains

/-- Every edge from a reachable block finds, at the end of the block, the forms and references its target starts with. -/
def checkEdges (reach : Nat → Bool) (E : Ends) : List (HBlock × HBlock) → Except String Unit
  | [] => pure ()
  | (b, _) :: rest =>
    if !reach b.id then checkEdges reach E rest
    else
      match E.lookup b.id with
      | none => throw s!"block{b.id}: not walked"
      | some eb =>
        match b.term.succs.find? fun d => !((E.lookup d).any (edgeOk eb)) with
        | some d => throw s!"block{d}: starts with forms or references that its predecessor block{b.id} lacks (no reaching-definition condition)"
        | none => checkEdges reach E rest

/-- The operand is a variable the pass removed: a reference or a deferred aggregate load. -/
def erasedOp (st : St) : Operand → Bool
  | .var x => (st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone)
  | .imm .. => false

/-- The phis and terminators of each block pair equal the input's with the loads renamed. -/
def checkEnds (st : St) : List (HBlock × HBlock) → Except String Unit
  | [] => pure ()
  | (b, b') :: rest =>
    if !(b.phis.all fun φ => !(hasRef φ.ty)) then throw "a constref phi"
    else
      match b.phis.findSome? (fun φ => φ.incoming.findSome? fun q => match q.1 with
          | .var x => if erasedOp st q.1 then some x else none
          | .imm .. => none) with
      | some x => throw s!"block{b.id}: a phi reads v{x}, a constref or an aggregate load the pass removed"
      | none =>
        if !decide (b'.phis = b.phis.map (mapPhi st.subOp)) then throw s!"block{b.id}: phis differ"
        else
          match b.term.ops.find? (erasedOp st) with
          | some (.var x) => throw s!"block{b.id}: a terminator reads v{x}, a constref"
          | _ =>
            if !decide (b'.term = b.term.mapOps st.subOp) then throw s!"block{b.id}: the terminator differs"
            else checkEnds st rest

/-- The output defines the id with a phi or a statement. -/
def outputBinds (f' : HFunc) (x : Nat) : Bool :=
  f'.blocks.any fun b => b.phis.any (·.dst == x) || b.body.any fun s => s.dsts.any (·.1 == x)

/-- The output defines the id with a phi or a statement, as a `NatMap` set. -/
def outputBindsSet (f' : HFunc) : Steps.NatMap Unit :=
  natSet (f'.blocks.flatMap fun b => b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1))

theorem in_outputBindsSet (f' : HFunc) (x : Nat) :
    inSet (outputBindsSet f') x = outputBinds f' x := by
  rw [outputBindsSet, natSet_find?_isSome]
  apply Bool.eq_iff_iff.mpr
  simp only [outputBinds, List.contains_iff_mem, List.mem_flatMap, List.mem_append, List.mem_map,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- The reference parameters of a function, with their origins. -/
def org0Of (f : HFunc) : List (Nat × COrigin) :=
  f.params.filterMap fun (p, T) =>
    match T with
    | .constRef t => some (p, (⟨.param p, t, [], 0, [], .ok ⟨none, 0, [(p, 1)]⟩, none⟩ : COrigin))
    | _ => none

/-- What the walk of a function reads: an id is the output's own when the input does not have it. -/
def fxOf (cx : Cx) (f : HFunc) : Fx :=
  let ids := f.idSet
  { cx, f, fresh := fun x => (ids.find? x).isNone, decls := f.decls, refParams := (org0Of f).map (·.1) }

/-- A reference parameter points at constant data. -/
def refParamOk (cx : Cx) (p : Nat × Ty) : Bool :=
  match p.2 with
  | .constRef t => Ty.constData cx.structs sizeFuel t
  | _ => true

/-- An index of a dynamic reference is a value the output keeps: no reference, deferred aggregate or renamed load, no reference
    parameter.  Checked on the final tables, once every statement has been walked. -/
def dynIndexOk (fx : Fx) (st : St) (y : Nat) : Bool :=
  (st.org.lookup y).isNone && (st.agg.lookup y).isNone && (st.sub.lookup y).isNone && !fx.refParams.contains y

/-- A function of the input that the pass changed, against its output: the signature (`constref` parameters are `i256`), each
    block's statements against its windows, the phis and terminators with the loads renamed, and the values the windows introduce
    read only where the window reads them. -/
def checkFunc (cx : Cx) (f f' : HFunc) : Except String Unit :=
  if !hPre f then throw "the input is not in strict SSA form"
  else if !hPre f' then throw "the output is not in strict SSA form"
  else if f'.name != f.name then throw "function name"
  else if !(decide (f'.rets = f.rets) && !(f.rets.any hasRef)) then throw "the return types differ or hold a constref"
  else if !decide (f'.params = f.params.map fun (p, T) => (p, paramOut T)) then throw "the parameters differ"
  else if f.blocks.length != f'.blocks.length then throw "the blocks differ"
  else if !f.params.all (refParamOk cx) then throw "a parameter that is a reference to a type that is no constant data"
  else if !((f.blocks.zip f'.blocks).all fun (b, b') => b.id == b'.id) then throw "block ids differ"
  else
    let fids := f.ids
    let fx := { cx, f, fresh := fun x => (natSet fids |>.find? x).isNone, decls := f.decls, refParams := (org0Of f).map (·.1) : Fx }
    let T := Steps.domTree f.skel
    let pairs := f.blocks.zip f'.blocks
    match walkBlocksM fx fids (fun b => T.idom.find? b) { org := org0Of f } []
        (byDepth (domDepth T) [] pairs) with
    | .error e => .error e
    | .ok (st, E) =>
      match checkEdges (fun b => (T.reach.find? b).isSome) E pairs with
      | .error e => .error e
      | .ok () =>
      match checkEnds st pairs with
      | .error e => .error e
      | .ok () =>
        let outBinds := outputBindsSet f'
        match ((st.org.map (·.1)) ++ (st.sub.map (·.1)) ++ (st.agg.map (·.1))).find? (inSet outBinds) with
        | some x => throw s!"v{x}, a value the pass removes, is defined by the output"
        | none =>
          match (st.org.flatMap (·.2.dyn) ++ st.agg.flatMap (·.2.2.dyn)).find? (fun y => !dynIndexOk fx st y.1) with
          | some y => throw s!"v{y.1}, an index of a reference, is a value the pass removes"
          | none =>
            let um := usesMap f'
            match st.scratch.find? (fun (x, n) => (um.find? x).getD 0 != n) with
            | some (x, _) => throw s!"v{x}, a value of a window, is read other than the window reads it"
            | none => pure ()

/-- The function has a constant-reference statement, type or parameter: the pass would have changed it. -/
def hasConst (f : HFunc) : Bool :=
  f.params.any (hasRef ·.2) || f.rets.any hasRef ||
    f.blocks.any fun b =>
      b.phis.any (hasRef ·.ty) || b.body.any fun s => s.dsts.any (hasRef ·.2) || s.inst.isConst

/-- The words of the globals of the input the output's blobs hold: for each global, the added global whose bytes are its words. -/
def blobMapOf (S S' : HSection) (added : List HGlobal) : List (String × String) :=
  S.module.globals.filterMap fun gl => do
    let w ← encodeConstWords S.module.structs sizeFuel gl.ty gl.init
    let b ← added.find? fun b => (encodeGlobal S'.module.structs b.ty b.init).map (·.data.toList) == some w
    some (gl.name, b.name)

/-- Each added global is a `$` byte array with a symbol of its size that fits the address space. -/
def checkAdded (S' : HSection) : List HGlobal → Except String Unit
  | [] => pure ()
  | b :: rest =>
    if !b.name.startsWith "$" then throw s!"the added global {b.name} is not a $ symbol"
    else
      match b.ty, S'.symbols.lookup b.name, encodeGlobal S'.module.structs b.ty b.init with
      | .array (.int 8) n, some (off, size), some bs =>
        if size == n && bs.size == n && off + n < 2 ^ 256 then checkAdded S' rest
        else throw s!"the added global {b.name}: its symbol or its bytes do not fit"
      | _, _, _ => throw s!"the added global {b.name} is no byte array with a symbol"

/-- The function calls one with a reference parameter. -/
def callsRefFn (cx : Cx) (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s =>
    match s.inst with
    | .base (.call g _) => match cx.calleeParams g with
      | some ps => ps.any hasRef
      | none => false
    | _ => false

/-- The function pairs, each one left alone or a window rewrite. -/
def checkFuncs (cx : Cx) : List (HFunc × HFunc) → Except String Unit
  | [] => pure ()
  | (f, f') :: rest =>
    if decide (f' = f) then
      if hasConst f then throw s!"{f.name}: a function the pass left alone has a constant reference"
      else if callsRefFn cx f then throw s!"{f.name}: a function the pass left alone calls one with a reference parameter"
      else checkFuncs cx rest
    else
      match checkFunc cx f f' with
      | .ok () => checkFuncs cx rest
      | .error e => throw s!"{f.name}: {e}"

/-- The use of a `$` symbol that is no global of the input, by a function of the input. -/
def undeclaredSym (S : HSection) : Option (String × String) :=
  S.module.funcs.findSome? fun f => f.blocks.findSome? fun b => b.body.findSome? fun s =>
    match s.inst with
    | .base (.symAddr n) | .base (.symSize n) =>
      if n.startsWith "$" && !(S.module.globals.any (·.name == n)) then some (f.name, n) else none
    | _ => none

/-- The globals the output adds to the input's. -/
def addedOf (S S' : HSection) : List HGlobal := S'.module.globals.drop S.module.globals.length

/-- What the check of the functions reads of the two sections. -/
def secCx (allowZeroFill : Bool) (S S' : HSection) : Cx :=
  { structs := S.module.structs
    globals := S.module.globals
    blobMap := blobMapOf S S' (addedOf S S')
    blobs := (addedOf S S').map (·.name)
    calleeParams := fun g => (S.module.funcN g).map (·.params.map (·.2))
    allowZeroFill := allowZeroFill }

/-- Why `S'` is not the output of the pass on `S`, with `allowZeroFill` as the code may be read past its end (the code below `2^256`). -/
def secCheck (allowZeroFill : Bool) (S S' : HSection) : Except String Unit :=
  if S'.entry != S.entry then throw "the entry differs"
  else if !((S.module.funcN S.entry).all (·.params.isEmpty)) then throw "the entry takes parameters"
  else if !decide (S'.module.structs = S.module.structs) then throw "the struct types differ"
  else if S'.module.fixedLimit != S.module.fixedLimit then throw "the fixed memory limit differs"
  else if !decide (S'.module.funcs.map (·.name) = S.module.funcs.map (·.name)) then throw "the functions differ"
  else if !nodupN (S.module.funcs.map (·.name)) then throw "two functions have one name"
  else if !decide (S'.module.globals.take S.module.globals.length = S.module.globals) then
    throw "a global of the input is not the output's"
  else if !nodupN (S.module.globals.map (·.name) ++ (addedOf S S').map (·.name)) then throw "two globals have one name"
  else
    match checkAdded S' (addedOf S S') with
    | .error e => .error e
    | .ok () =>
      if !decide (S.symbols.filter (fun e => !((addedOf S S').map (·.name)).contains e.1) =
          S'.symbols.filter (fun e => !((addedOf S S').map (·.name)).contains e.1)) then
        throw "the symbols differ off the added globals"
      else
        match undeclaredSym S with
        | some (fname, n) => throw s!"{fname} reads the symbol {n}, which is no global of the input"
        | none => checkFuncs (secCx allowZeroFill S S') (S.module.funcs.zip S'.module.funcs)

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
