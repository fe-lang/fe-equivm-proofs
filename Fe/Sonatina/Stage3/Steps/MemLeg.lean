import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Cfg.DefinedH

/-!
# The memory legalization, tier 2b (`s3/memleg2a`, `s3/memleg2b`)

The check of the rewrite of aggregate values to memory slots (tier 1b: `agg.make` of scalar fields,
scalar `extract_value` from a slot, an aggregate `mstore` of an `agg.make`; tier 2a: the aggregates
below, which may have aggregate fields; tier 2b: aggregates loaded from memory and what derives
from them):

* `agg.make T a₀ … a_{m-1}` whose field `aᵢ` is a scalar operand, another aggregate (an `agg.make`,
  which is then flattened into its outer one, or an aggregate-result `extract_value` from a slot,
  which is copied leaf by leaf out of its slot), or `zero.T` of a type with no runtime leaf (an
  empty struct: nothing is stored);
* `extract_value a j` of an aggregate `a` that has a slot: a scalar result is loaded from the leaf
  of the slot, an aggregate result gets a slot of its own and is copied leaf by leaf from `a`'s;
* an aggregate `mstore dst a T` of any of these: its leaves are stored, or copied, into `dst`;
* `r.T = mload addr T` of an aggregate type (tier 2b): the output loads, at that point, the demanded
  leaves, in increasing leaf order, each by `g.*τ = gep addr 0 path; l.τ = mload g τ` (its
  *snapshot*), and the aggregate has no slot.  An `extract_value` of a loaded aggregate or of a view
  of one emits nothing: a scalar result is renamed to the load of its leaf (two results of one leaf
  share a load, which is why the renaming of views is not injective), an aggregate result is a view
  again.  A field of an `agg.make` or the value of an aggregate `mstore` that is a view is stored
  from the snapshot loads.

Not in the tier (rejected): `zero.T` with runtime leaves, aggregate `phi`s (and so a loaded
aggregate that has a slot), parameters and returns, `insert_value`.

A value of an aggregate type is stored as its *runtime leaves*, the scalar values at its leaves in
left-to-right order, one word each (`aggLeaves`); an empty struct has none, so a field after one is
at the offset the leaves before it give, not `32 j`.  A leaf of `T` is named by its `path`, the
`gep` indices after the leading `0`.  The output's windows (`copyAll`):

* an operand source: `g.*τ = gep dst 0 path; mstore g o τ`;
* a slot source (`copy_slot`): `g₁.*τ = gep src 0 path'; l.τ = mload g₁ τ; g₂.*τ = gep dst 0 path;
  mstore g₂ l τ`.

`aggSrcs` computes, leaf by leaf, where the leaves of an aggregate come from: its operands, an
`agg.make`'s expanded recursively whether or not it has a slot of its own, or its slot, if it is
an `extract_value`.  The map `LegMap` has three parts: the slots, the slot of each aggregate (an
`agg.make` or an `extract_value` of aggregate type) and the loads that replace scalar `extract_value`s.  `infer` reads it off the pair and is not trusted;
`whyWith` checks it.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The map -/

/-- The map `infer` reads off a pair: the slots `(id, type)` at the top of the output's entry block,
    the slot of each aggregate (an `agg.make` or an aggregate-result `extract_value`) that has one,
    and each scalar `extract_value` result with the load that replaces it.  Not trusted. -/
structure LegMap where
  slots : List (Nat × Ty)
  slotOf : List (Nat × Nat)
  ren : List (Nat × Nat)
  snaps : List (Nat × List (Nat × Nat))
  views : List (Nat × Nat)
  deriving Repr

/-- The output's name of an input id: the load that replaces a scalar `extract_value`, from a slot
    (`ren`) or from the snapshot of a loaded aggregate (`views`, where several ids may share a
    load). -/
def LegMap.rn (m : LegMap) : Nat → Nat := S11a.renId (m.ren ++ m.views)

/-- What the check of the statements finds besides success: the new pointers the windows define
    (the `gep` results), the temporaries the copies load into, the loads of the snapshots of loaded
    aggregates, the `(aggregate, slot)` pairs, the `(extract_value result, load)` pairs, the
    `(loaded aggregate, its demanded leaves with their loads)` pairs and the `(extract_value
    result, snapshot load)` pairs, in the order of the blocks. -/
structure Found where
  geps : List Nat
  lds : List Nat
  mloads : List Nat
  slotOf : List (Nat × Nat)
  ren : List (Nat × Nat)
  snaps : List (Nat × List (Nat × Nat))
  views : List (Nat × Nat)
  deriving Repr

def Found.empty : Found := ⟨[], [], [], [], [], [], []⟩

/-- The findings of a statement's window, then those of what follows. -/
def Found.cons (gs lds : List Nat) (sl : List (Nat × Nat)) (rn : List (Nat × Nat)) (r : Found) :
    Found :=
  { r with geps := gs ++ r.geps, lds := lds ++ r.lds, slotOf := sl ++ r.slotOf, ren := rn ++ r.ren }

/-- The findings of the loads of an aggregate `mload`, then those of what follows. -/
def Found.consLoad (a : Nat) (pairs : List (Nat × Nat)) (gs ids : List Nat) (r : Found) : Found :=
  { r with geps := gs ++ r.geps, mloads := ids ++ r.mloads, snaps := (a, pairs) :: r.snaps }

/-- The finding of a scalar `extract_value` of a loaded aggregate, then those of what follows. -/
def Found.consView (v l : Nat) (r : Found) : Found := { r with views := (v, l) :: r.views }

/-! ## What a statement is -/

/-- How the check treats an input statement. -/
inductive Kind where
  /-- `a.T = agg.make T args`. -/
  | make (a : Nat) (T : Ty) (args : List AggArg)
  /-- `v.τ = extract_value a j`. -/
  | extract (v : Nat) (τ : Ty) (a j : Nat)
  /-- `mstore dst a T` of an aggregate type `T`. -/
  | store (dst : Operand) (a : Nat) (T : Ty)
  /-- `r.T = mload addr T` of an aggregate type `T`. -/
  | load (r : Nat) (T : Ty) (addr : Operand)
  /-- Any other statement. -/
  | plain

def classify (s : HStmt) : Kind :=
  match s.dsts, s.inst with
  | [(a, T)], .aggMake T' args => if T = T' then .make a T args else .plain
  | [(v, τ)], .extractConst (.var a) j => .extract v τ a j
  | [], .base (.mstore dst (.var a) T) => if Ty.value T then .plain else .store dst a T
  | [(r, T)], .base (.mload addr T') => if T = T' && !Ty.value T then .load r T addr else .plain
  | _, _ => .plain

/-- An instruction that makes, reads or writes an aggregate value (or is stuck on one): none of
    them is an unchanged statement of the tier. -/
def isAggStmt (s : HStmt) : Bool :=
  match s.inst with
  | .aggMake .. | .extractConst .. => true
  | .base (.mload _ t) | .base (.mstore _ _ t) => !Ty.value t
  | .base (.insertValue ..) | .base (.extractValue ..) => true
  | _ => false

/-- An unchanged statement: the input's with its operands renamed, no aggregate instruction, every
    value it defines a scalar. -/
def plainOk (ren : Nat → Nat) (s s' : HStmt) : Bool :=
  decide (s' = s.mapOps (renOp ren)) && !isAggStmt s && s.dsts.all fun d => Ty.value d.2

/-! ## Leaves -/

/-- A runtime scalar leaf of an aggregate type: the `gep` indices after the leading `0`, and the
    leaf's type. -/
structure Leaf where
  path : List Nat
  ty : Ty
  deriving DecidableEq, Repr

/-- The `gep` indices of a leaf, as operands, and as values. -/
def Leaf.idxs (l : Leaf) : List Operand := .imm 64 0 :: l.path.map (.imm 64 ·)

def Leaf.vals (l : Leaf) : List H.Val := .int 64 0 :: l.path.map (.int 64 ·)

/-- The runtime scalar leaves of `T` in left-to-right order, each with its path: a value type is its
    own leaf, an aggregate has those of its fields, each field's under its index; an empty struct
    has none.  `fuel` bounds the nesting. -/
def aggLeaves (structs : List (String × List Ty)) : Nat → Ty → Option (List Leaf)
  | fuel, T =>
    if Ty.value T then some [⟨[], T⟩]
    else match fuel with
      | 0 => none
      | fuel + 1 =>
        match T.fieldTys structs with
        | none => none
        | some fs =>
          ((fs.zipIdx).mapM fun (F, i) =>
            (aggLeaves structs fuel F).map fun (ls : List Leaf) => ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)).map
            List.flatten

/-- An aggregate type of the tier: not a value type, of H's types, with at least one runtime leaf,
    whose size is 32 bytes a leaf, and whose leaf `k` is at the offset `32 k` for a `gep T 0 path`
    (what the windows' `gep`s add: evaluated here, once and for all, with any word function, as the
    indices are integers). -/
def aggLayout (structs : List (String × List Ty)) (T : Ty) : Option (List Leaf) :=
  match aggLeaves structs sizeFuel T with
  | some ls =>
    if !Ty.value T && Ty.hType structs sizeFuel T && !ls.isEmpty &&
        sizeOf structs sizeFuel T == some (32 * ls.length) &&
        (ls.zipIdx).all (fun (l, k) => Ty.value l.ty &&
          gepOffset structs (H.Val.word fun _ => 0) (.ptr T) l.vals == some (32 * k)) then some ls
    else none
  | none => none

/-- The index among `T`'s leaves of the first leaf of field `j`: the leaves of the fields before. -/
def fieldOffset (structs : List (String × List Ty)) (T : Ty) (j : Nat) : Option Nat :=
  match T.fieldTys structs with
  | none => none
  | some fs =>
    ((fs.take j).mapM fun F => (aggLeaves structs (sizeFuel - 1) F).map List.length).map List.sum

/-! ## Aggregates of the tier -/

/-- An aggregate the input defines: an `agg.make` or the result of an `extract_value` of an
    aggregate type. -/
inductive AggDef where
  | make (T : Ty) (args : List AggArg)
  | ext (T : Ty) (src j : Nat)
  | load (T : Ty) (addr : Operand)
  deriving DecidableEq, Repr

def AggDef.ty : AggDef → Ty
  | .make T _ => T
  | .ext T _ _ => T
  | .load T _ => T

/-- The aggregates `f` defines, with their definitions, in the order of the blocks. -/
def aggDefs (f : HFunc) : List (Nat × AggDef) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.dsts, s.inst with
    | [(a, T)], .aggMake T' args => if T = T' then some (a, .make T args) else none
    | [(v, τ)], .extractConst (.var a) j => if Ty.value τ then none else some (v, .ext τ a j)
    | [(r, T)], .base (.mload addr T') => if T = T' && !Ty.value T then some (r, .load T addr) else none
    | _, _ => none

/-- A field operand fits the field's type: a variable is declared at it, an immediate fits it. -/
def argOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) :
    Operand → Bool
  | .var x => decide (decls.lookup x = some τ)
  | .imm b v => (H.Val.int b v).fitsIn structs τ

/-- An operand that evaluates to a scalar: an immediate, or a variable declared at a value type. -/
def valueOp (decls : List (Nat × Ty)) : Operand → Bool
  | .var x => (decls.lookup x).any Ty.value
  | .imm _ _ => true

/-! ## The windows -/

/-- Where a leaf of an aggregate's value is stored from: an operand (read where the window is), or
    the leaf `k` of another aggregate's slot (`srcT` is its type, `leaf` its `k`-th leaf). -/
inductive LeafSrc where
  | op (o : Operand)
  | slot (sl : Nat) (srcT : Ty) (k : Nat) (leaf : Leaf)
  /-- The output's load of the leaf, at the `mload` of the aggregate it comes from. -/
  | snap (l : Nat)
  deriving DecidableEq, Repr

/-- The leaf store: `g.*τ = gep base 0 path; mstore g o τ`; `T` is the aggregate type `base` points
    to. -/
def storeStmts (T : Ty) (base : Operand) (l : Leaf) (g : Nat) (o : Operand) : List HStmt :=
  [⟨[(g, .ptr l.ty)], .gep (.ptr T) base l.idxs⟩, ⟨[], .base (.mstore (.var g) o l.ty)⟩]

/-- The leaf load at `base`: `g.*τ = gep base 0 path; ld.τ = mload g τ`. -/
def loadAt (T : Ty) (base : Operand) (l : Leaf) (g ld : Nat) : List HStmt :=
  [⟨[(g, .ptr l.ty)], .gep (.ptr T) base l.idxs⟩, ⟨[(ld, l.ty)], .base (.mload (.var g) l.ty)⟩]

/-- The leaf load out of a slot: `g.*τ = gep slot 0 path; ld.τ = mload g τ`. -/
def loadStmts (T : Ty) (slot : Nat) (l : Leaf) (g ld : Nat) : List HStmt :=
  loadAt T (.var slot) l g ld

/-- The statements that fill the leaves `ls` of the aggregate of type `T` at `dst` from `srcs`, with
    the new pointers `gs` and the temporaries `lds`, taken in order. -/
def copyAll (T : Ty) (dst : Operand) (ren : Nat → Nat) :
    List Leaf → List LeafSrc → List Nat → List Nat → List HStmt
  | l :: ls, .op o :: srcs, g :: gs, lds =>
    storeStmts T dst l g (renOp ren o) ++ copyAll T dst ren ls srcs gs lds
  | l :: ls, .snap sn :: srcs, g :: gs, lds =>
    storeStmts T dst l g (.var sn) ++ copyAll T dst ren ls srcs gs lds
  | l :: ls, .slot sl sT _ sl' :: srcs, g₁ :: g₂ :: gs, ld :: lds =>
    loadStmts sT sl sl' g₁ ld ++ storeStmts T dst l g₂ (.var ld) ++ copyAll T dst ren ls srcs gs lds
  | _, _, _, _ => []

/-- The output starts with the window `copyAll` of the leaves `ls` from `srcs`: the new pointers and
    temporaries it defines, and the rest.  Read off, not guessed. -/
def copyWin (T : Ty) (dst : Operand) (ren : Nat → Nat) :
    List Leaf → List LeafSrc → List HStmt → Option (List Nat × List Nat × List HStmt)
  | [], [], rest => some ([], [], rest)
  | l :: ls, .op o :: srcs, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = storeStmts T dst l g (renOp ren o) then
        (copyWin T dst ren ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
      else none
    | _ => none
  | l :: ls, .snap sn :: srcs, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = storeStmts T dst l g (.var sn) then
        (copyWin T dst ren ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
      else none
    | _ => none
  | l :: ls, .slot sl sT _ sl' :: srcs, s₁ :: s₂ :: s₃ :: s₄ :: rest =>
    match s₁.dsts, s₂.dsts, s₃.dsts with
    | [(g₁, _)], [(ld, _)], [(g₂, _)] =>
      if [s₁, s₂, s₃, s₄] = loadStmts sT sl sl' g₁ ld ++ storeStmts T dst l g₂ (.var ld) then
        (copyWin T dst ren ls srcs rest).map fun r => (g₁ :: g₂ :: r.1, ld :: r.2.1, r.2.2)
      else none
    | _, _, _ => none
  | _, _, _ => none

/-- The output starts with the loads of the demanded leaves `pairs` (leaf index, load id) of an
    aggregate `mload` of type `T` at `base`, in order: the new pointers, the loads' ids, the rest. -/
def loadWin (T : Ty) (base : Operand) (ls : List Leaf) :
    List (Nat × Nat) → List HStmt → Option (List Nat × List Nat × List HStmt)
  | [], rest => some ([], [], rest)
  | (i, l) :: ps, s₁ :: s₂ :: rest =>
    match ls[i]?, s₁.dsts with
    | some leaf, [(g, _)] =>
      if [s₁, s₂] = loadAt T base leaf g l then
        (loadWin T base ls ps rest).map fun r => (g :: r.1, l :: r.2.1, r.2.2)
      else none
    | _, _ => none
  | _, _ => none

/-- The demanded leaves of a loaded aggregate are in increasing order of leaf index, all of the
    aggregate's. -/
def snapsOk (n : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | lo, (i, _) :: ps => decide (lo ≤ i) && decide (i < n) && snapsOk n (i + 1) ps

/-- The slots as the `alloca`s the output's entry block starts with. -/
def slotStmts (slots : List (Nat × Ty)) : List HStmt :=
  slots.map fun p => ⟨[(p.1, .ptr p.2)], .base (.alloca p.2)⟩

/-! ## Where the leaves of an aggregate come from -/

/-- The sources of the leaves of one field of an `agg.make`, of type `G`: a scalar operand that fits
    it is its own leaf; for an aggregate operand `y`, `rec y G` (the sources of `y`'s leaves); a
    `zero.T` has none, if `T` has no runtime leaf. -/
def fieldSrcs (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (rec : Nat → Ty → Except String (List LeafSrc)) (arg : AggArg) (G : Ty) :
    Except String (List LeafSrc) :=
  match arg with
  | .zero zT =>
    if zT = G && !Ty.value zT && Ty.hType structs sizeFuel zT &&
        aggLeaves structs sizeFuel zT == some [] then .ok []
    else .error "a zero.T field has runtime leaves"
  | .op o =>
    if Ty.value G then
      if argOk structs decls G o then .ok [LeafSrc.op o]
      else .error "agg.make is not of the tier"
    else match o with
      | .var y =>
        if decls.lookup y = some G then rec y G
        else .error "agg.make is not of the tier"
      | .imm .. => .error "agg.make is not of the tier"

/-- An aggregate that is read out of a loaded aggregate, `mload` or `extract_value` of one: the load,
    the index among the load's runtime leaves of the first leaf of the aggregate, and its number of
    leaves.  Nothing is emitted for it: its leaves are the load's. -/
def projView (structs : List (String × List Ty)) (D : List (Nat × AggDef)) :
    Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _ => none
  | fuel + 1, a =>
    match D.lookup a with
    | some (.load T _) => (aggLayout structs T).map fun ls => (a, 0, ls.length)
    | some (.ext τ src j) =>
      match projView structs D fuel src, D.lookup src with
      | some (r, fl, _), some d =>
        match fieldOffset structs d.ty j, aggLayout structs τ with
        | some off, some ls => some (r, fl + off, ls.length)
        | _, _ => none
      | _, _ => none
    | _ => none

/-- The sources of the `cnt` leaves of a view from leaf `fl` of a loaded aggregate: their loads. -/
def snapSrcs (pairs : Option (List (Nat × Nat))) (fl cnt : Nat) : Except String (List LeafSrc) :=
  match pairs with
  | none => .error "an aggregate that is not loaded"
  | some pairs =>
    (List.range cnt).mapM fun i =>
      match pairs.lookup (fl + i) with
      | some l => .ok (.snap l)
      | none => .error "a leaf of a loaded aggregate is not loaded"

/-- The sources of the leaves of the aggregate `x`, of type `F`, in order: for an `agg.make`, those of
    its fields' (a scalar operand; the leaves of an aggregate operand, which is an `agg.make`
    expanded, whether or not it has a slot, or an `extract_value` in its slot; nothing for the
    `zero.T` of a type with no runtime leaf); for an `extract_value`, its own slot.  Also checks
    that every operand fits its field's type. -/
def aggSrcs (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) : Nat → Nat → Ty → Except String (List LeafSrc)
  | 0, _, _ => .error "aggregates nested too deeply"
  | fuel + 1, x, F =>
    match D.lookup x with
    | none => .error "an aggregate that is not an agg.make or an extract_value"
    | some (.make T args) =>
      if T ≠ F then .error "an aggregate field has another type"
      else if !Ty.hType structs sizeFuel T then .error "agg.make is not of the tier"
      else match T.fieldTys structs with
        | none => .error "agg.make is not of the tier"
        | some fs =>
          if args.length ≠ fs.length then .error "agg.make is not of the tier"
          else
            ((args.zip fs).mapM fun (p : AggArg × Ty) =>
              fieldSrcs structs decls (fun y G => aggSrcs structs decls D m fuel y G) p.1 p.2).map
              List.flatten
    | some (.ext T _ _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match projView structs D sizeFuel x with
        | some (r, fl, cnt) => snapSrcs (m.snaps.lookup r) fl cnt
        | none =>
          match m.slotOf.lookup x with
          | none => .error "extract_value of an aggregate that is not in a slot"
          | some sl =>
            if m.slots.lookup sl ≠ some T then .error "the slot has another type"
            else match aggLayout structs T with
              | none => .error "agg.make is not of the tier"
              | some ls => .ok ((ls.zipIdx).map fun (l, k) => .slot sl T k l)
    | some (.load T _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match projView structs D sizeFuel x with
        | some (r, fl, cnt) => snapSrcs (m.snaps.lookup r) fl cnt
        | none => .error "agg.make is not of the tier"

/-- Leaf `i` of the field `j`, of path `l.path`, is a leaf of the aggregate with the path `j :: l.path`
    and the same type, at index `off + i`: read from the slot `sl` of the aggregate, of type `T`. -/
def extLeafSrc (sl : Nat) (T : Ty) (lsA : List Leaf) (off j : Nat) (p : Leaf × Nat) :
    Option LeafSrc :=
  match lsA[off + p.2]? with
  | some la =>
    if la = ⟨j :: p.1.path, p.1.ty⟩ then some (LeafSrc.slot sl T (off + p.2) la) else none
  | none => none

/-- The leaves of `extract_value a j` of an aggregate type `τ` from the slot `sl` of `a`, whose type
    is `T`: leaf `off + i` of `T` for leaf `i` of `τ`, where `off` is the first leaf of field `j`,
    if their paths and types agree. -/
def extSrcs (structs : List (String × List Ty)) (sl : Nat) (T τ : Ty) (j : Nat) :
    Except String (List Leaf × List LeafSrc) :=
  match T.fieldTys structs with
  | none => .error "an extract_value window differs"
  | some fs =>
    if fs[j]? ≠ some τ then .error "an extract_value window differs"
    else match aggLayout structs T, aggLayout structs τ, fieldOffset structs T j with
      | some lsA, some lsτ, some off =>
        match (lsτ.zipIdx).mapM (extLeafSrc sl T lsA off j) with
        | some srcs => .ok (lsτ, srcs)
        | none => .error "an extract_value window differs"
      | _, _, _ => .error "agg.make is not of the tier"

/-! ## The check -/

/-- A block's statements against the output's, with the map `m`: each input statement is, in the
    output, its image (`plainOk`), or an `agg.make` is nothing (no slot) or the window into its slot,
    an `extract_value` is the load, or the copy into its slot, an aggregate `mstore` is the window
    at its destination.  What the windows define. -/
def bodyOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) :
    List HStmt → List HStmt → Except String Found
  | [], [] => .ok .empty
  | [], _ :: _ => .error "statements differ"
  | s :: rest, body' =>
    match classify s with
    | .make a T args =>
      match D.lookup a with
      | some (.make T₀ args₀) =>
        if T₀ ≠ T ∨ args₀ ≠ args then .error "agg.make is not in the table"
        else match aggSrcs structs decls D m sizeFuel a T with
          | .error e => .error e
          | .ok srcs =>
            match m.slotOf.lookup a with
            | none => bodyOk structs decls D m rest body'
            | some sl =>
              if m.slots.lookup sl ≠ some T then .error "the slot has another type"
              else match aggLayout structs T with
                | none => .error "agg.make is not of the tier"
                | some ls =>
                  match copyWin T (.var sl) (m.rn) ls srcs body' with
                  | none => .error "the stores of an agg.make differ"
                  | some (gs, lds, body'') =>
                    (bodyOk structs decls D m rest body'').map fun r =>
                      Found.cons gs lds [(a, sl)] [] r
      | _ => .error "agg.make is not in the table"
    | .load r T addr =>
      match D.lookup r with
      | some (.load T₀ addr₀) =>
        if T₀ ≠ T ∨ addr₀ ≠ addr then .error "mload is not in the table"
        else if !valueOp decls addr then .error "the mload's address is not a value"
        else if m.slotOf.lookup r ≠ none then .error "a loaded aggregate has a slot"
        else match aggLayout structs T, m.snaps.lookup r with
          | some ls, some pairs =>
            if !snapsOk ls.length 0 pairs then .error "the loads of an mload are not in leaf order"
            else match loadWin T (renOp m.rn addr) ls pairs body' with
              | none => .error "the loads of an mload differ"
              | some (gs, ids, body'') =>
                (bodyOk structs decls D m rest body'').map fun r' => Found.consLoad r pairs gs ids r'
          | _, _ => .error "mload is not of the tier"
      | _ => .error "mload is not in the table"
    | .extract v τ a j =>
      match D.lookup a with
      | none => .error "extract_value of an aggregate that is not in the table"
      | some d =>
        match projView structs D sizeFuel a with
        | some (r, fl, _) =>
          -- an aggregate read out of a loaded aggregate: nothing is emitted
          if (d.ty.fieldTys structs).bind (·[j]?) ≠ some τ then .error "an extract_value window differs"
          else if Ty.value τ then
            match aggLayout structs d.ty, fieldOffset structs d.ty j, m.snaps.lookup r, D.lookup r with
            | some ls, some off, some pairs, some (.load rT _) =>
              match pairs.lookup (fl + off) with
              | some l =>
                if ls[off]? = some ⟨[j], τ⟩ ∧
                    ((aggLayout structs rT).bind (·[fl + off]?)).map (·.ty) = some τ ∧
                    m.views.lookup v = some l then
                  (bodyOk structs decls D m rest body').map (Found.consView v l)
                else .error "an extract_value window differs"
              | none => .error "a leaf of a loaded aggregate is not loaded"
            | _, _, _, _ => .error "an extract_value window differs"
          else
            match D.lookup v with
            | some (.ext τ₀ a₀ j₀) =>
              if τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j then .error "extract_value is not in the table"
              else if m.slotOf.lookup v ≠ none then .error "a view of a loaded aggregate has a slot"
              else if (projView structs D sizeFuel v).isNone then .error "agg.make is not of the tier"
              else bodyOk structs decls D m rest body'
            | _ => .error "extract_value is not in the table"
        | none =>
          match m.slotOf.lookup a with
          | some sl =>
            if Ty.value τ then
              match body' with
              | s₁ :: s₂ :: rest' =>
                match s₁.dsts, s₂.dsts, aggLayout structs d.ty, fieldOffset structs d.ty j with
                | [(g, _)], [(l, _)], some ls, some off =>
                  if (d.ty.fieldTys structs).bind (·[j]?) = some τ ∧ ls[off]? = some ⟨[j], τ⟩ ∧
                      m.slots.lookup sl = some d.ty ∧ m.ren.lookup v = some l ∧
                      [s₁, s₂] = loadStmts d.ty sl ⟨[j], τ⟩ g l then
                    (bodyOk structs decls D m rest rest').map fun r =>
                      Found.cons [g] [] [] [(v, l)] r
                  else .error "an extract_value window differs"
                | _, _, _, _ => .error "an extract_value window differs"
              | _ => .error "an extract_value window differs"
            else
              match D.lookup v, m.slotOf.lookup v with
              | some (.ext τ₀ a₀ j₀), some dsl =>
                if τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j then .error "extract_value is not in the table"
                else if m.slots.lookup sl ≠ some d.ty ∨ m.slots.lookup dsl ≠ some τ then
                  .error "the slot has another type"
                else match extSrcs structs sl d.ty τ j with
                  | .error e => .error e
                  | .ok (ls, srcs) =>
                    match copyWin τ (.var dsl) m.rn ls srcs body' with
                    | none => .error "an extract_value window differs"
                    | some (gs, lds, body'') =>
                      (bodyOk structs decls D m rest body'').map fun r =>
                        Found.cons gs lds [(v, dsl)] [] r
              | _, _ => .error "extract_value of an aggregate that is not in a slot"
          | none => .error "extract_value of an aggregate that is not in a slot"
    | .store dst a T =>
      match D.lookup a with
      | none => .error "an aggregate mstore of a value that is not an agg.make"
      | some d =>
        if d.ty ≠ T then .error "the mstore's type is not the agg.make's"
        else if !valueOp decls dst then .error "the mstore's destination is not a value"
        else match aggLayout structs T with
          | none => .error "agg.make is not of the tier"
          | some ls =>
            match aggSrcs structs decls D m sizeFuel a T with
            | .error e => .error e
            | .ok srcs =>
              match copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' with
              | none => .error "the stores of an mstore differ"
              | some (gs, lds, body'') =>
                (bodyOk structs decls D m rest body'').map fun r => Found.cons gs lds [] [] r
    | .plain =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        if plainOk (m.rn) s s' then bodyOk structs decls D m rest rest'
        else .error "a statement differs"

/-- The blocks, one by one: the same id; the phis and terminator the input's renamed; the entry
    block starts with the slots; the statements (`bodyOk`).  What the windows define. -/
def blocksOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) :
    Bool → List HBlock → List HBlock → Except String Found
  | _, [], [] => .ok .empty
  | first, b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis.map (mapPhi (renOp (m.rn))) then .error "phis differ"
    else if !b.phis.all (fun φ => Ty.value φ.ty) then .error "an aggregate phi"
    else if b'.term ≠ b.term.mapOps (renOp (m.rn)) then .error "terminator differs"
    else if first && b'.body.take m.slots.length ≠ slotStmts m.slots then
      .error "the entry block does not start with the slots"
    else
      match bodyOk structs decls D m b.body (if first then b'.body.drop m.slots.length else b'.body) with
      | .error e => .error e
      | .ok r =>
        match blocksOk structs decls D m false bs bs' with
        | .error e => .error e
        | .ok r' =>
          .ok ⟨r.geps ++ r'.geps, r.lds ++ r'.lds, r.mloads ++ r'.mloads, r.slotOf ++ r'.slotOf,
            r.ren ++ r'.ren, r.snaps ++ r'.snaps, r.views ++ r'.views⟩
  | _, _, _ => .error "blocks differ"

/-- The ids a function names, as a set. -/
def idSet (f : HFunc) : Steps.NatMap Unit := Steps.NatMap.ofList (f.ids.map fun x => (x, ()))

/-- `hPre` with the skeleton and the dominator tree named once: the kernel evaluates a shared term
    once, and `hPre`'s four occurrences of the skeleton and two of the tree cost about ten times as
    much on the functions of FeERC20. -/
def hPreShared (f : HFunc) : Bool :=
  let sk := f.skel
  let T := Steps.domTree sk
  sk.cfgOk && T.valid sk && Steps.ssa sk T

theorem hPreShared_eq (f : HFunc) : hPreShared f = hPre f := rfl

/-- Why the pair `(f, f')` is rejected with the map `m`, if it is: `none` is acceptance. -/
def whyWith (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap) : Option String :=
  if !hPreShared f then some "the input is not in strict SSA form"
  else if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else if !f.params.all (fun p => Ty.value p.2) then some "an aggregate parameter"
  else if !f.rets.all (fun t => (t.fieldTys structs).isNone) then some "an aggregate return"
  else
    let D := aggDefs f
    let decls := f.decls
    match blocksOk structs decls D m true f.blocks f'.blocks with
    | .error e => some e
    | .ok r =>
      let K := idSet f
      let K' := idSet f'
      if r.ren ≠ m.ren then some "the renaming is not that of the extract_value windows"
      else if r.views ≠ m.views then some "the renaming is not that of the extract_value windows"
      else if r.slotOf ≠ m.slotOf then some "the slots are not those of the aggregate windows"
      else if r.snaps ≠ m.snaps then some "the snapshots are not those of the aggregate loads"
      else if !(m.slots.all fun p => (aggLayout structs p.2).isSome) then
        some "a slot is not of an aggregate type of the tier"
      else if !Steps.distinct (D.map (·.1) ++ m.ren.map (·.1) ++ m.views.map (·.1)) then
        some "an aggregate or an extract_value result is defined twice"
      else if !Steps.distinct (m.slots.map (·.1) ++ r.geps ++ r.lds ++ m.ren.map (·.2) ++ r.mloads) then
        some "a new id is defined twice"
      else if !Steps.distinct (m.slotOf.map (·.2)) then some "two aggregates share a slot"
      else if !(m.views.all fun p => r.mloads.contains p.2) then
        some "an extract_value is renamed to something that is not a snapshot load"
      else if !(m.slots.map (·.1) ++ r.geps ++ r.lds ++ m.ren.map (·.2) ++ r.mloads).all
          (fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !(D.map (·.1) ++ m.ren.map (·.1) ++ m.views.map (·.1)).all
          (fun x => (K'.find? x).isNone) then
        some "a replaced id is named in the output"
      else none

/-! ## The map: reading it off a pair -/

/-- The slots: the statements `v.*T = alloca T` the output's entry block starts with, whose `v` is
    not an id of the input (the input's own `alloca`s follow them). -/
def slotPrefix (fids : List Nat) : List HStmt → List (Nat × Ty)
  | ⟨[(s, .ptr T)], .base (.alloca T')⟩ :: rest =>
    if T = T' && !fids.contains s then (s, T) :: slotPrefix fids rest else []
  | _ => []

/-- The number of statements of the window of the aggregate `x` of type `F`, from the shapes of the
    definitions only: two a scalar operand or a leaf of a loaded aggregate, nothing a `zero.T`,
    four a leaf copied from a slot. -/
def aggWin (structs : List (String × List Ty)) (D : List (Nat × AggDef)) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, x =>
    match D.lookup x with
    | some (.make T args) =>
      match T.fieldTys structs with
      | some fs =>
        if args.length = fs.length then
          ((args.zip fs).mapM fun ((arg, G) : AggArg × Ty) =>
            match arg with
            | .zero _ => some 0
            | .op (.var y) => if Ty.value G then some 2 else aggWin structs D fuel y
            | .op (.imm ..) => some 2).map List.sum
        else none
      | none => none
    | some (.ext T _ _) =>
      match projView structs D sizeFuel x with
      | some (_, _, cnt) => some (2 * cnt)
      | none => (aggLayout structs T).map fun ls => 4 * ls.length
    | some (.load ..) => (projView structs D sizeFuel x).map fun (_, _, cnt) => 2 * cnt
    | none => none

/-- The slot a window at the head of `body'` writes, when it fills an aggregate of type `T`: the base
    of the first `gep` of a leaf store, or of the second of a first leaf copy. -/
def peekSlot (slots : List (Nat × Ty)) (T : Ty) : List HStmt → Option Nat
  | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.mstore ..)⟩ :: _ =>
    if slots.lookup sl = some T then some sl else none
  | ⟨_, .gep _ (.var _) _⟩ :: ⟨_, .base (.mload ..)⟩ :: ⟨_, .gep _ (.var sl) _⟩ ::
      ⟨[], .base (.mstore ..)⟩ :: _ =>
    if slots.lookup sl = some T then some sl else none
  | _ => none

/-- The demanded leaves of a loaded aggregate, as the loads at the head of `body'` give them: each
    `gep base 0 path; l = mload g τ` for a leaf of `ls` after the previous one (with `base` if
    known).  A guess: `loadWin` checks it. -/
def peekLoads (T : Ty) (ls : List Leaf) (base : Option Operand) :
    Nat → List HStmt → List (Nat × Nat)
  | lo, ⟨[(g, _)], .gep (.ptr T') b idxs⟩ :: ⟨[(l, τ)], .base (.mload (.var g') τ')⟩ :: rest =>
    if T' = T && g' = g && τ' = τ && (base.map (· == b)).getD true then
      match ls.zipIdx.find? (fun (lf, i) => decide (lo ≤ i) && lf.idxs == idxs && lf.ty == τ) with
      | some (_, i) => (i, l) :: peekLoads T ls base (i + 1) rest
      | none => []
    else []
  | _, _ => []

/-- What the walk of a pair finds. -/
structure Guess where
  slotOf : List (Nat × Nat)
  ren : List (Nat × Nat)
  snaps : List (Nat × List (Nat × Nat))
  views : List (Nat × Nat)

def Guess.empty : Guess := ⟨[], [], [], []⟩

def Guess.append (r r' : Guess) : Guess :=
  ⟨r.slotOf ++ r'.slotOf, r.ren ++ r'.ren, r.snaps ++ r'.snaps, r.views ++ r'.views⟩

/-- Read off a block's `(aggregate, slot)`, `(extract_value result, load)`, `(loaded aggregate,
    demanded leaves)` and `(extract_value result, snapshot load)` pairs, walking the input's
    statements against the output's as `bodyOk` does but taking each window's ids from the output.
    With `strict` an `agg.make` has the slot of the stores that follow only if they are exactly its
    window (the map `m` known); without, any window into a slot of its type is.  A guess: `bodyOk`
    checks it. -/
def walkBody (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × AggDef)) (strict : Bool) (m : LegMap) :
    List HStmt → List HStmt → Guess
  | [], _ => Guess.empty
  | s :: rest, body' =>
    match classify s with
    | .make a T _ =>
      let slotted : Option Nat :=
        match peekSlot slots T body' with
        | some sl =>
          if strict then
            match aggLayout structs T, aggSrcs structs decls D m sizeFuel a T with
            | some ls, .ok srcs =>
              if (copyWin T (.var sl) m.rn ls srcs body').isSome then some sl else none
            | _, _ => none
          else some sl
        | none => none
      match slotted with
      | some sl =>
        let r := walkBody structs decls slots D strict m rest
          (body'.drop ((aggWin structs D sizeFuel a).getD 0))
        { r with slotOf := (a, sl) :: r.slotOf }
      | none => walkBody structs decls slots D strict m rest body'
    | .load r T addr =>
      match aggLayout structs T with
      | some ls =>
        let pairs := peekLoads T ls (if strict then some (renOp m.rn addr) else none) 0 body'
        let rr := walkBody structs decls slots D strict m rest (body'.drop (2 * pairs.length))
        { rr with snaps := (r, pairs) :: rr.snaps }
      | none => walkBody structs decls slots D strict m rest body'
    | .extract v τ a j =>
      match projView structs D sizeFuel a with
      | some (r, fl, _) =>
        let rr := walkBody structs decls slots D strict m rest body'
        match D.lookup a with
        | some d =>
          match Ty.value τ, fieldOffset structs d.ty j, m.snaps.lookup r with
          | true, some off, some pairs =>
            match pairs.lookup (fl + off) with
            | some l => { rr with views := (v, l) :: rr.views }
            | none => rr
          | _, _, _ => rr
        | none => rr
      | none =>
        if Ty.value τ then
          match body' with
          | _ :: l :: rest' =>
            match l.dsts with
            | [(vl, _)] =>
              let r := walkBody structs decls slots D strict m rest rest'
              { r with ren := (v, vl) :: r.ren }
            | _ => walkBody structs decls slots D strict m rest body'
          | _ => walkBody structs decls slots D strict m rest body'
        else
          let n := (aggLayout structs τ).map (4 * ·.length)
          match peekSlot slots τ body', n with
          | some dsl, some n =>
            let r := walkBody structs decls slots D strict m rest (body'.drop n)
            { r with slotOf := (v, dsl) :: r.slotOf }
          | _, _ => walkBody structs decls slots D strict m rest body'
    | .store _ a _ =>
      walkBody structs decls slots D strict m rest
        (body'.drop ((aggWin structs D sizeFuel a).getD 0))
    | .plain => walkBody structs decls slots D strict m rest (body'.drop 1)

def walkBlocks (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × AggDef)) (strict : Bool) (m : LegMap) :
    Bool → List HBlock → List HBlock → Guess
  | first, b :: bs, b' :: bs' =>
    (walkBody structs decls slots D strict m b.body
      (if first then b'.body.drop slots.length else b'.body)).append
      (walkBlocks structs decls slots D strict m false bs bs')
  | _, _, _ => Guess.empty

/-- The map of a pair: the slots at the top of the output's entry block; the renaming of the scalar
    `extract_value` windows, the slots of the aggregates and the demanded leaves of the loaded
    aggregates, read in a first pass without looking at the windows' operands, and again with what
    the previous pass found (an operand may be defined in a block that comes later in the layout; a
    view needs the loads of the aggregate it is read from), the slots of an `agg.make` only if the
    stores that follow are exactly its window if `strict`.  A guess. -/
def infer (structs : List (String × List Ty)) (f f' : HFunc) (strict : Bool) : Option LegMap :=
  match f'.blocks.head? with
  | none => none
  | some b0 =>
    let slots := slotPrefix f.ids b0.body
    let D := aggDefs f
    let decls := f.decls
    let step (strict : Bool) (g : Guess) :=
      walkBlocks structs decls slots D strict ⟨slots, g.slotOf, g.ren, g.snaps, g.views⟩ true
        f.blocks f'.blocks
    let r₁ := step false Guess.empty
    let r₂ := step false r₁
    let r₃ := step strict r₂
    some ⟨slots, r₃.slotOf, r₃.ren, r₃.snaps, r₃.views⟩

/-- Why `checkFunc` rejects the pair, if it does: the first condition the pair fails with the map
    that takes an `agg.make` to the slot of the stores that follow exactly, and, if it fails that,
    with the map that takes it to any slot of its type that the stores that follow write (its
    reason is then the more specific one for a pair whose stores are not an `agg.make`'s). -/
def whyFunc (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  match infer structs f f' true with
  | none => some "the output has no blocks"
  | some m =>
    match whyWith structs f f' m with
    | none => none
    | some r =>
      match infer structs f f' false with
      | some m' => match whyWith structs f f' m' with
        | none => none
        | some r' => some r'
      | none => some r

/-- `f'` is `f` legalized (tier 2b), in the module whose struct types are `structs`. -/
def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  (whyFunc structs f f').isNone

/-! ## Sections and objects -/

/-- Each function of `pre`, as it stood before the legalization, is the function of its name in
    `S'`, or `S'`'s is its legalization.  The functions of `S'` are looked up through the buckets of
    `S13.nameMap` (by the byte size of the name): the kernel compares the long mangled names only
    within a bucket. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  let M := S13.nameMap S'.module.funcs
  pre.all fun f => match S13.lookupName M f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.MemLeg
