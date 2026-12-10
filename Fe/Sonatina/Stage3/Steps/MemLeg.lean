import Fe.Sonatina.Cfg.RenOp
import Fe.Sonatina.H.Layout
import Fe.Sonatina.H.Skel
import Fe.Sonatina.Stage3.Steps.S11aCheck
import Fe.Sonatina.Stage3.Steps.S13Check

/-!
# The memory legalization, tier 3 (`s3/memleg2a`, `s3/memleg2b`, `s3/memleg3`)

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

* an aggregate `phi` (tier 3): it has a slot of its own, and each predecessor, which `jump`s to the
  phi's block, ends with a window that fills the slot from the operand it takes there (its leaves
  stored from an `agg.make`'s operands or the snapshots of a loaded aggregate, copied from the slot
  of another phi or of an `extract_value`, or zeroed by one `memzero`); the block's phis are
  copied one after the other, so a copy must not read a slot an earlier copy of the block filled;
* `zero.T` with runtime leaves in an `agg.make`: one `g.*τ = gep dst 0 path; memzero g 32n` for its
  `n` leaves (an `agg.make` with one keeps its slot, even if only a phi takes it);
* a loaded aggregate, or a view of one, that a phi takes on a back edge has a slot after all: its
  loads are stored into it right after them.

Not in the tier (rejected): aggregate parameters and returns, `insert_value`, a critical edge into
an aggregate phi's block.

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

open Fe Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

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
  | phi (T : Ty)
  deriving DecidableEq, Repr

def AggDef.ty : AggDef → Ty
  | .make T _ => T
  | .ext T _ _ => T
  | .load T _ => T
  | .phi T => T

/-- The aggregates `f` defines, with their definitions, in the order of the blocks: the aggregate
    phis of a block, then its statements'. -/
def aggDefs (f : HFunc) : List (Nat × AggDef) :=
  f.blocks.flatMap fun b =>
    (b.phis.filterMap fun φ => if Ty.value φ.ty then none else some (φ.dst, .phi φ.ty)) ++
    b.body.filterMap fun s =>
      match s.dsts, s.inst with
      | [(a, T)], .aggMake T' args => if T = T' then some (a, .make T args) else none
      | [(v, τ)], .extractConst (.var a) j => if Ty.value τ then none else some (v, .ext τ a j)
      | [(r, T)], .base (.mload addr T') =>
        if T = T' && !Ty.value T then some (r, .load T addr) else none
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
  /-- The first of the `n` leaves a `zero.T` fills, `n ≥ 1`, of type `ty`: one `memzero` window for
      all of them. -/
  | zeroHead (n : Nat) (ty : Ty)
  /-- Another leaf, of type `ty`, of the same `zero.T`: nothing is emitted for it. -/
  | zeroTail (ty : Ty)
  deriving DecidableEq, Repr

/-- The leaf store: `g.*τ = gep base 0 path; mstore g o τ`; `T` is the aggregate type `base` points
    to. -/
def storeStmts (T : Ty) (base : Operand) (l : Leaf) (g : Nat) (o : Operand) : List HStmt :=
  [⟨[(g, .ptr l.ty)], .gep (.ptr T) base l.idxs⟩, ⟨[], .base (.mstore (.var g) o l.ty)⟩]

/-- The `n` leaves from the leaf `l` on, zeroed: `g.*τ = gep base 0 path; memzero g 32n`. -/
def zeroStmts (T : Ty) (base : Operand) (l : Leaf) (g n : Nat) : List HStmt :=
  [⟨[(g, .ptr l.ty)], .gep (.ptr T) base l.idxs⟩, ⟨[], .base (.memzero (.var g) (.imm 256 (32 * n)))⟩]

/-- The leaf load at `base`: `g.*τ = gep base 0 path; ld.τ = mload g τ`. -/
def loadAt (T : Ty) (base : Operand) (l : Leaf) (g ld : Nat) : List HStmt :=
  [⟨[(g, .ptr l.ty)], .gep (.ptr T) base l.idxs⟩, ⟨[(ld, l.ty)], .base (.mload (.var g) l.ty)⟩]

/-- The leaf load out of a slot: `g.*τ = gep slot 0 path; ld.τ = mload g τ`. -/
def loadStmts (T : Ty) (slot : Nat) (l : Leaf) (g ld : Nat) : List HStmt :=
  loadAt T (.var slot) l g ld

/-- The output starts with the window that fills the leaves `ls` of the aggregate of type `T` at `dst`
    from `srcs`: for each leaf a store of an operand or of a snapshot, a copy out of a slot, or, for
    a `zero.T` of `n` leaves, one `memzero` of the first (`z` is the number of leaves of the
    `zero.T` still to come, which have no statements).  The new pointers and temporaries it defines,
    and the rest.  Read off, not guessed. -/
def copyWinZ (T : Ty) (dst : Operand) (ren : Nat → Nat) :
    Nat → List Leaf → List LeafSrc → List HStmt → Option (List Nat × List Nat × List HStmt)
  | 0, [], [], rest => some ([], [], rest)
  | 0, l :: ls, .op o :: srcs, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = storeStmts T dst l g (renOp ren o) then
        (copyWinZ T dst ren 0 ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
      else none
    | _ => none
  | 0, l :: ls, .snap sn :: srcs, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = storeStmts T dst l g (.var sn) then
        (copyWinZ T dst ren 0 ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
      else none
    | _ => none
  | 0, l :: ls, .slot sl sT _ sl' :: srcs, s₁ :: s₂ :: s₃ :: s₄ :: rest =>
    match s₁.dsts, s₂.dsts, s₃.dsts with
    | [(g₁, _)], [(ld, _)], [(g₂, _)] =>
      if [s₁, s₂, s₃, s₄] = loadStmts sT sl sl' g₁ ld ++ storeStmts T dst l g₂ (.var ld) then
        (copyWinZ T dst ren 0 ls srcs rest).map fun r => (g₁ :: g₂ :: r.1, ld :: r.2.1, r.2.2)
      else none
    | _, _, _ => none
  | 0, l :: ls, .zeroHead n ty :: srcs, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = zeroStmts T dst l g n && decide (0 < n) && decide (ty = l.ty) then
        (copyWinZ T dst ren (n - 1) ls srcs rest).map fun r => (g :: r.1, r.2.1, r.2.2)
      else none
    | _ => none
  | z + 1, l :: ls, .zeroTail ty :: srcs, rest =>
    if ty = l.ty then copyWinZ T dst ren z ls srcs rest else none
  | _, _, _, _ => none

def copyWin (T : Ty) (dst : Operand) (ren : Nat → Nat) :
    List Leaf → List LeafSrc → List HStmt → Option (List Nat × List Nat × List HStmt) :=
  copyWinZ T dst ren 0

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
    if zT = G && !Ty.value zT && Ty.hType structs sizeFuel zT then
      match aggLeaves structs sizeFuel zT with
      | some [] => .ok []
      | some (l :: ls) =>
        if sizeOf structs sizeFuel zT == some (32 * (ls.length + 1)) &&
            decide (32 * (ls.length + 1) < 2 ^ 256) then
          .ok (.zeroHead (ls.length + 1) l.ty :: ls.map fun l' => .zeroTail l'.ty)
        else .error "a zero.T field is not of the tier"
      | none => .error "a zero.T field is not of the tier"
    else .error "a zero.T field is not of the tier"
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

/-- The slot a use of the aggregate `x` reads its leaves from: its own, unless the use is to read
    the loads of the snapshot (`snap`) and `x` is a view of a loaded aggregate. -/
def readSlot (structs : List (String × List Ty)) (D : List (Nat × AggDef)) (m : LegMap)
    (snap : Bool) (x : Nat) : Option Nat :=
  if snap && (projView structs D sizeFuel x).isSome then none else m.slotOf.lookup x

/-- The sources of the leaves of an aggregate that has a slot: the leaves of the slot. -/
def slotSrcs (structs : List (String × List Ty)) (m : LegMap) (x : Nat) (T : Ty) :
    Except String (List LeafSrc) :=
  match m.slotOf.lookup x with
  | none => .error "an aggregate that is not in a slot"
  | some sl =>
    if m.slots.lookup sl ≠ some T then .error "the slot has another type"
    else match aggLayout structs T with
      | none => .error "agg.make is not of the tier"
      | some ls => .ok ((ls.zipIdx).map fun (l, k) => .slot sl T k l)

/-- The sources of the leaves of the aggregate `x`, of type `F`, in order: for an `agg.make`, those of
    its fields' (a scalar operand; the leaves of an aggregate operand, which is an `agg.make`
    expanded, whether or not it has a slot, or an `extract_value` in its slot; nothing for the
    `zero.T` of a type with no runtime leaf); for an `extract_value`, its own slot.  Also checks
    that every operand fits its field's type.  A loaded aggregate, or a view of one, with a slot is
    read from its slot, or, with `snap`, from the loads of its snapshot: the copy of a phi's incoming
    value reads the slot (the phi's block precedes the `mload` in the pass's walk, which gave the
    aggregate the slot to be copied from), any other use the snapshot (the walk has been past the
    `mload`). -/
def aggSrcs (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (snap : Bool) :
    Nat → Nat → Ty → Except String (List LeafSrc)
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
              fieldSrcs structs decls (fun y G => aggSrcs structs decls D m snap fuel y G) p.1 p.2).map
              List.flatten
    | some (.ext T _ _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match readSlot structs D m snap x with
        | some _ => slotSrcs structs m x T
        | none =>
          match projView structs D sizeFuel x with
          | some (r, fl, cnt) => snapSrcs (m.snaps.lookup r) fl cnt
          | none => .error "extract_value of an aggregate that is not in a slot"
    | some (.load T _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match readSlot structs D m snap x with
        | some _ => slotSrcs structs m x T
        | none =>
          match projView structs D sizeFuel x with
          | some (r, fl, cnt) => snapSrcs (m.snaps.lookup r) fl cnt
          | none => .error "agg.make is not of the tier"
    | some (.phi T) =>
      if T ≠ F then .error "an aggregate field has another type" else slotSrcs structs m x T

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

/-- The copies the end of a block `b` makes: for the aggregate phis of the block `b` jumps to, in
    their order, the phi, its type and the operand it takes from `b`.  None if `b` does not end in
    a `jump` to a block with aggregate phis. -/
def copiesOf (all : List HBlock) (b : HBlock) : Except String (List (Nat × Ty × Operand)) :=
  match b.term with
  | .base (.jump t) =>
    match all.find? (·.id == t) with
    | none => .ok []
    | some tb =>
      (tb.phis.filter fun φ => !Ty.value φ.ty).mapM fun φ =>
        match φ.incoming.find? (·.2 == b.id) with
        | some (o, _) => .ok (φ.dst, φ.ty, o)
        | none => .error "an aggregate phi takes nothing from a predecessor"
  | _ => .ok []

/-- Every edge into a block with an aggregate phi is a `jump`: the copies are made at the end of the
    predecessor, which then has no other successor. -/
def edgeOk (all : List HBlock) (b : HBlock) : Bool :=
  b.term.succs.all fun t => match all.find? (·.id == t) with
    | some tb => (tb.phis.all fun φ => Ty.value φ.ty) || decide (b.term = .base (.jump t))
    | none => true

/-- An aggregate phi, with its slot, is of the tier: it is in the table, the slot is of its type,
    and it takes only variables of it. -/
def phiOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (D : List (Nat × AggDef))
    (m : LegMap) (φ : Phi) (sl : Nat) : Bool :=
  decide (D.lookup φ.dst = some (.phi φ.ty)) && decide (m.slots.lookup sl = some φ.ty) &&
    φ.incoming.all fun q => match q.1 with
      | .var _ => argOk structs decls φ.ty q.1
      | .imm .. => false

/-- The sources of a copy into the slot `sl`, the first for the leaf `q`, read none of the slots
    `written` by the earlier copies of the block, and the slot `sl` itself only leaf for leaf (a phi
    that takes itself). -/
def copySrcsOkAt (written : List Nat) (sl : Nat) : Nat → List LeafSrc → Bool
  | _, [] => true
  | q, s :: ss =>
    (match s with
      | .slot sl' _ k _ => !written.contains sl' && (sl' != sl || k == q)
      | _ => true) && copySrcsOkAt written sl (q + 1) ss

def copySrcsOk (written : List Nat) (sl : Nat) (srcs : List LeafSrc) : Bool :=
  copySrcsOkAt written sl 0 srcs

/-- The aggregate phis of a block each are in the table, have a slot of their type, and take only
    variables of it: the `(phi, slot)` pairs. -/
def phiSlots (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) : List Phi → Except String (List (Nat × Nat))
  | [] => .ok []
  | φ :: φs =>
    match m.slotOf.lookup φ.dst, aggLayout structs φ.ty with
    | some sl, some _ =>
      if phiOk structs decls D m φ sl then (phiSlots structs decls D m φs).map fun r => (φ.dst, sl) :: r
      else .error "an aggregate phi is not of the tier"
    | _, _ => .error "an aggregate phi has no slot"

/-- The copy windows at the end of a block: the output has, in order, the window of each copy `(phi,
    type, operand)` that fills the phi's slot from the operand's leaves, and nothing else.  `written`
    are the slots the earlier copies of the block filled: the input binds all the phis at once, so a
    later copy must not read one of them.  A copy may read its own slot, leaf for leaf (a phi that
    takes itself). -/
def copiesOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) :
    List Nat → List (Nat × Ty × Operand) → List HStmt → Except String Found
  | _, [], [] => .ok .empty
  | _, [], _ :: _ => .error "statements differ"
  | written, (φ, T, o) :: cs, body' =>
    match o, m.slotOf.lookup φ, aggLayout structs T with
    | .var x, some sl, some ls =>
      if m.slots.lookup sl ≠ some T then .error "the slot has another type"
      else match aggSrcs structs decls D m false sizeFuel x T with
        | .error e => .error e
        | .ok srcs =>
          if !copySrcsOk written sl srcs then
            .error "a copy of an aggregate phi reads the slot of an earlier one"
          else match copyWin T (.var sl) m.rn ls srcs body' with
            | none => .error "the copies of an aggregate phi differ"
            | some (gs, lds, body'') =>
              (copiesOk structs decls D m (sl :: written) cs body'').map fun r =>
                Found.cons gs lds [] [] r
    | _, _, _ => .error "an aggregate phi has no slot"

/-- A block's statements against the output's, with the map `m`: each input statement is, in the
    output, its image (`plainOk`), or an `agg.make` is nothing (no slot) or the window into its slot,
    an `extract_value` is the load, or the copy into its slot, an aggregate `mstore` is the window
    at its destination.  What the windows define. -/
def bodyOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (cp : List (Nat × Ty × Operand)) :
    List HStmt → List HStmt → Except String Found
  | [], body' => copiesOk structs decls D m [] cp body'
  | s :: rest, body' =>
    match classify s with
    | .make a T args =>
      match D.lookup a with
      | some (.make T₀ args₀) =>
        if T₀ ≠ T ∨ args₀ ≠ args then .error "agg.make is not in the table"
        else match aggSrcs structs decls D m true sizeFuel a T with
          | .error e => .error e
          | .ok srcs =>
            match m.slotOf.lookup a with
            | none => bodyOk structs decls D m cp rest body'
            | some sl =>
              if m.slots.lookup sl ≠ some T then .error "the slot has another type"
              else match aggLayout structs T with
                | none => .error "agg.make is not of the tier"
                | some ls =>
                  match copyWin T (.var sl) (m.rn) ls srcs body' with
                  | none => .error "the stores of an agg.make differ"
                  | some (gs, lds, body'') =>
                    (bodyOk structs decls D m cp rest body'').map fun r =>
                      Found.cons gs lds [(a, sl)] [] r
      | _ => .error "agg.make is not in the table"
    | .load r T addr =>
      match D.lookup r with
      | some (.load T₀ addr₀) =>
        if T₀ ≠ T ∨ addr₀ ≠ addr then .error "mload is not in the table"
        else if !valueOp decls addr then .error "the mload's address is not a value"
        else match aggLayout structs T, m.snaps.lookup r with
          | some ls, some pairs =>
            if !snapsOk ls.length 0 pairs then .error "the loads of an mload are not in leaf order"
            else match loadWin T (renOp m.rn addr) ls pairs body' with
              | none => .error "the loads of an mload differ"
              | some (gs, ids, body'') =>
                match m.slotOf.lookup r with
                | none =>
                  (bodyOk structs decls D m cp rest body'').map fun r' =>
                    Found.consLoad r pairs gs ids r'
                | some sl =>
                  if m.slots.lookup sl ≠ some T || pairs.map (·.1) ≠ List.range ls.length then
                    .error "the slot of a loaded aggregate is not filled from all its loads"
                  else match snapSrcs (some pairs) 0 ls.length with
                    | .error e => .error e
                    | .ok srcs =>
                      match copyWin T (.var sl) m.rn ls srcs body'' with
                      | none => .error "the slot of a loaded aggregate is not filled"
                      | some (gs₂, lds₂, body₃) =>
                        (bodyOk structs decls D m cp rest body₃).map fun r' =>
                          Found.consLoad r pairs gs ids (Found.cons gs₂ lds₂ [(r, sl)] [] r')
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
                  (bodyOk structs decls D m cp rest body').map (Found.consView v l)
                else .error "an extract_value window differs"
              | none => .error "a leaf of a loaded aggregate is not loaded"
            | _, _, _, _ => .error "an extract_value window differs"
          else
            match D.lookup v with
            | some (.ext τ₀ a₀ j₀) =>
              if τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j then .error "extract_value is not in the table"
              else match projView structs D sizeFuel v, aggLayout structs τ with
                | some (rt, fl, _), some ls =>
                  match m.slotOf.lookup v with
                  | none => bodyOk structs decls D m cp rest body'
                  | some sl =>
                    if m.slots.lookup sl ≠ some τ then .error "the slot has another type"
                    else match snapSrcs (m.snaps.lookup rt) fl ls.length with
                      | .error e => .error e
                      | .ok srcs =>
                        match copyWin τ (.var sl) m.rn ls srcs body' with
                        | none => .error "the slot of a view is not filled"
                        | some (gs, lds, body'') =>
                          (bodyOk structs decls D m cp rest body'').map fun r =>
                            Found.cons gs lds [(v, sl)] [] r
                | _, _ => .error "agg.make is not of the tier"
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
                    (bodyOk structs decls D m cp rest rest').map fun r =>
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
                      (bodyOk structs decls D m cp rest body'').map fun r =>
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
            match aggSrcs structs decls D m true sizeFuel a T with
            | .error e => .error e
            | .ok srcs =>
              match copyWin T (renOp (m.rn) dst) (m.rn) ls srcs body' with
              | none => .error "the stores of an mstore differ"
              | some (gs, lds, body'') =>
                (bodyOk structs decls D m cp rest body'').map fun r => Found.cons gs lds [] [] r
    | .plain =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        if plainOk (m.rn) s s' then bodyOk structs decls D m cp rest rest'
        else .error "a statement differs"

/-- The blocks, one by one: the same id; the value phis and terminator the input's renamed (the
    aggregate phis are gone: each has a slot, and the copies fill it at the end of its predecessors,
    which `jump` to its block); the entry block starts with the slots; the statements and the copies
    (`bodyOk`).  What the windows define.  `all` are the input's blocks. -/
def blocksOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (all : List HBlock) :
    Bool → List HBlock → List HBlock → Except String Found
  | _, [], [] => .ok .empty
  | first, b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ (b.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp (m.rn))) then
      .error "phis differ"
    else if b'.term ≠ b.term.mapOps (renOp (m.rn)) then .error "terminator differs"
    else if !edgeOk all b then .error "an edge into an aggregate phi is not a jump"
    else if first && b'.body.take m.slots.length ≠ slotStmts m.slots then
      .error "the entry block does not start with the slots"
    else
      match phiSlots structs decls D m (b.phis.filter fun φ => !Ty.value φ.ty), copiesOf all b with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok sp, .ok cp =>
        match bodyOk structs decls D m cp b.body
            (if first then b'.body.drop m.slots.length else b'.body) with
        | .error e => .error e
        | .ok r =>
          match blocksOk structs decls D m all false bs bs' with
          | .error e => .error e
          | .ok r' =>
            .ok ⟨r.geps ++ r'.geps, r.lds ++ r'.lds, r.mloads ++ r'.mloads,
              sp ++ r.slotOf ++ r'.slotOf, r.ren ++ r'.ren, r.snaps ++ r'.snaps,
              r.views ++ r'.views⟩
  | _, _, _ => .error "blocks differ"

/-- The ids a function names, as a set. -/
def idSet (f : HFunc) : Steps.NatMap Unit := Steps.NatMap.ofList (f.ids.map fun x => (x, ()))

/-- Why the pair `(f, f')` is rejected with the map `m`, if it is: `none` is acceptance. -/
def whyWith (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else if !f.params.all (fun p => Ty.value p.2) then some "an aggregate parameter"
  else if !f.rets.all (fun t => (t.fieldTys structs).isNone) then some "an aggregate return"
  else
    let D := aggDefs f
    let decls := f.decls
    match blocksOk structs decls D m f.blocks true f.blocks f'.blocks with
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

/-! ## Fast indexed checker (`whyWithF`) -/

/-- Read-only `NatMap`-backed lookup tables for `whyWithF`. -/
structure LegEnv where
  structs : List (String × List Ty)
  rn : Nat → Nat
  findD : Nat → Option AggDef
  findDecl : Nat → Option Ty
  findSlot : Nat → Option Ty
  findSlotOf : Nat → Option Nat
  findRen : Nat → Option Nat
  findView : Nat → Option Nat
  findSnap : Nat → Option (List (Nat × Nat))
  findBlock : Nat → Option HBlock

/-- Build `LegEnv` with `NatMap` lookups for `(structs, decls, D, m, all)`. -/
def LegEnv.ofData (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (all : List HBlock) : LegEnv :=
  let renMap := Steps.NatMap.ofList (m.ren ++ m.views)
  let dMap := Steps.NatMap.ofList D
  let declMap := Steps.NatMap.ofList decls
  let slotMap := Steps.NatMap.ofList m.slots
  let slotOfMap := Steps.NatMap.ofList m.slotOf
  let renOnlyMap := Steps.NatMap.ofList m.ren
  let viewMap := Steps.NatMap.ofList m.views
  let snapMap := Steps.NatMap.ofList m.snaps
  let blkMap := Steps.NatMap.ofListBy (·.id) all
  { structs
    rn := fun x => (renMap.find? x).getD x
    findD := fun x => dMap.find? x
    findDecl := fun x => declMap.find? x
    findSlot := fun x => slotMap.find? x
    findSlotOf := fun x => slotOfMap.find? x
    findRen := fun x => renOnlyMap.find? x
    findView := fun x => viewMap.find? x
    findSnap := fun x => snapMap.find? x
    findBlock := fun x => blkMap.find? x }

/-- Agreement of a `LegEnv` with the list-based tables of `whyWith`. -/
structure LegEnv.Matches (e : LegEnv) (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (all : List HBlock) : Prop where
  structs_eq : e.structs = structs
  rn_eq : ∀ x, e.rn x = m.rn x
  findD_eq : ∀ x, e.findD x = D.lookup x
  findDecl_eq : ∀ x, e.findDecl x = decls.lookup x
  findSlot_eq : ∀ x, e.findSlot x = m.slots.lookup x
  findSlotOf_eq : ∀ x, e.findSlotOf x = m.slotOf.lookup x
  findRen_eq : ∀ x, e.findRen x = m.ren.lookup x
  findView_eq : ∀ x, e.findView x = m.views.lookup x
  findSnap_eq : ∀ x, e.findSnap x = m.snaps.lookup x
  findBlock_eq : ∀ x, e.findBlock x = all.find? (·.id == x)

theorem LegEnv.ofData_matches (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × AggDef)) (m : LegMap) (all : List HBlock) :
    (LegEnv.ofData structs decls D m all).Matches structs decls D m all :=
  { structs_eq := rfl
    rn_eq := fun x => by
      simp only [ofData, LegMap.rn, S11a.renId, Steps.NatMap.find?_ofList]
    findD_eq := fun x => Steps.NatMap.find?_ofList D x
    findDecl_eq := fun x => Steps.NatMap.find?_ofList decls x
    findSlot_eq := fun x => Steps.NatMap.find?_ofList m.slots x
    findSlotOf_eq := fun x => Steps.NatMap.find?_ofList m.slotOf x
    findRen_eq := fun x => Steps.NatMap.find?_ofList m.ren x
    findView_eq := fun x => Steps.NatMap.find?_ofList m.views x
    findSnap_eq := fun x => Steps.NatMap.find?_ofList m.snaps x
    findBlock_eq := fun x => Steps.NatMap.find?_ofListBy (fun b : HBlock => b.id) all x }

/-- Fast `argOk` using `LegEnv.findDecl`. -/
def argOkF (e : LegEnv) (τ : Ty) : Operand → Bool
  | .var x => decide (e.findDecl x = some τ)
  | .imm b v => (H.Val.int b v).fitsIn e.structs τ

/-- Fast `valueOp` using `LegEnv.findDecl`. -/
def valueOpF (e : LegEnv) : Operand → Bool
  | .var x => (e.findDecl x).any Ty.value
  | .imm _ _ => true

/-- Fast `fieldSrcs` using `LegEnv`. -/
def fieldSrcsF (e : LegEnv) (rec : Nat → Ty → Except String (List LeafSrc))
    (arg : AggArg) (G : Ty) : Except String (List LeafSrc) :=
  match arg with
  | .zero zT =>
    if zT = G && !Ty.value zT && Ty.hType e.structs sizeFuel zT then
      match aggLeaves e.structs sizeFuel zT with
      | some [] => .ok []
      | some (l :: ls) =>
        if sizeOf e.structs sizeFuel zT == some (32 * (ls.length + 1)) &&
            decide (32 * (ls.length + 1) < 2 ^ 256) then
          .ok (.zeroHead (ls.length + 1) l.ty :: ls.map fun l' => .zeroTail l'.ty)
        else .error "a zero.T field is not of the tier"
      | none => .error "a zero.T field is not of the tier"
    else .error "a zero.T field is not of the tier"
  | .op o =>
    if Ty.value G then
      if argOkF e G o then .ok [LeafSrc.op o]
      else .error "agg.make is not of the tier"
    else match o with
      | .var y =>
        if e.findDecl y = some G then rec y G
        else .error "agg.make is not of the tier"
      | .imm .. => .error "agg.make is not of the tier"

/-- Fast `projView` using `LegEnv.findD`. -/
def projViewF (e : LegEnv) : Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _ => none
  | fuel + 1, a =>
    match e.findD a with
    | some (.load T _) => (aggLayout e.structs T).map fun ls => (a, 0, ls.length)
    | some (.ext τ src j) =>
      match projViewF e fuel src, e.findD src with
      | some (r, fl, _), some d =>
        match fieldOffset e.structs d.ty j, aggLayout e.structs τ with
        | some off, some ls => some (r, fl + off, ls.length)
        | _, _ => none
      | _, _ => none
    | _ => none

/-- Fast `readSlot` using `LegEnv`. -/
def readSlotF (e : LegEnv) (snap : Bool) (x : Nat) : Option Nat :=
  if snap && (projViewF e sizeFuel x).isSome then none else e.findSlotOf x

/-- Fast `slotSrcs` using `LegEnv`. -/
def slotSrcsF (e : LegEnv) (x : Nat) (T : Ty) : Except String (List LeafSrc) :=
  match e.findSlotOf x with
  | none => .error "an aggregate that is not in a slot"
  | some sl =>
    if e.findSlot sl ≠ some T then .error "the slot has another type"
    else match aggLayout e.structs T with
      | none => .error "agg.make is not of the tier"
      | some ls => .ok ((ls.zipIdx).map fun (l, k) => .slot sl T k l)

/-- Fast `aggSrcs` using `LegEnv`. -/
def aggSrcsF (e : LegEnv) (snap : Bool) : Nat → Nat → Ty → Except String (List LeafSrc)
  | 0, _, _ => .error "aggregates nested too deeply"
  | fuel + 1, x, F =>
    match e.findD x with
    | none => .error "an aggregate that is not an agg.make or an extract_value"
    | some (.make T args) =>
      if T ≠ F then .error "an aggregate field has another type"
      else if !Ty.hType e.structs sizeFuel T then .error "agg.make is not of the tier"
      else match T.fieldTys e.structs with
        | none => .error "agg.make is not of the tier"
        | some fs =>
          if args.length ≠ fs.length then .error "agg.make is not of the tier"
          else
            ((args.zip fs).mapM fun (p : AggArg × Ty) =>
              fieldSrcsF e (fun y G => aggSrcsF e snap fuel y G) p.1 p.2).map
              List.flatten
    | some (.ext T _ _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match readSlotF e snap x with
        | some _ => slotSrcsF e x T
        | none =>
          match projViewF e sizeFuel x with
          | some (r, fl, cnt) => snapSrcs (e.findSnap r) fl cnt
          | none => .error "extract_value of an aggregate that is not in a slot"
    | some (.load T _) =>
      if T ≠ F then .error "an aggregate field has another type"
      else match readSlotF e snap x with
        | some _ => slotSrcsF e x T
        | none =>
          match projViewF e sizeFuel x with
          | some (r, fl, cnt) => snapSrcs (e.findSnap r) fl cnt
          | none => .error "agg.make is not of the tier"
    | some (.phi T) =>
      if T ≠ F then .error "an aggregate field has another type" else slotSrcsF e x T

/-- Fast `copiesOf` using `LegEnv.findBlock`. -/
def copiesOfF (e : LegEnv) (b : HBlock) : Except String (List (Nat × Ty × Operand)) :=
  match b.term with
  | .base (.jump t) =>
    match e.findBlock t with
    | none => .ok []
    | some tb =>
      (tb.phis.filter fun φ => !Ty.value φ.ty).mapM fun φ =>
        match φ.incoming.find? (·.2 == b.id) with
        | some (o, _) => .ok (φ.dst, φ.ty, o)
        | none => .error "an aggregate phi takes nothing from a predecessor"
  | _ => .ok []

/-- Fast `edgeOk` using `LegEnv.findBlock`. -/
def edgeOkF (e : LegEnv) (b : HBlock) : Bool :=
  b.term.succs.all fun t => match e.findBlock t with
    | some tb => (tb.phis.all fun φ => Ty.value φ.ty) || decide (b.term = .base (.jump t))
    | none => true

/-- Fast `phiOk` using `LegEnv`. -/
def phiOkF (e : LegEnv) (φ : Phi) (sl : Nat) : Bool :=
  decide (e.findD φ.dst = some (.phi φ.ty)) && decide (e.findSlot sl = some φ.ty) &&
    φ.incoming.all fun q => match q.1 with
      | .var _ => argOkF e φ.ty q.1
      | .imm .. => false

/-- Fast `phiSlots` using `LegEnv`. -/
def phiSlotsF (e : LegEnv) : List Phi → Except String (List (Nat × Nat))
  | [] => .ok []
  | φ :: φs =>
    match e.findSlotOf φ.dst, aggLayout e.structs φ.ty with
    | some sl, some _ =>
      if phiOkF e φ sl then (phiSlotsF e φs).map fun r => (φ.dst, sl) :: r
      else .error "an aggregate phi is not of the tier"
    | _, _ => .error "an aggregate phi has no slot"

/-- Fast `copiesOk` using `LegEnv`. -/
def copiesOkF (e : LegEnv) :
    List Nat → List (Nat × Ty × Operand) → List HStmt → Except String Found
  | _, [], [] => .ok .empty
  | _, [], _ :: _ => .error "statements differ"
  | written, (φ, T, o) :: cs, body' =>
    match o, e.findSlotOf φ, aggLayout e.structs T with
    | .var x, some sl, some ls =>
      if e.findSlot sl ≠ some T then .error "the slot has another type"
      else match aggSrcsF e false sizeFuel x T with
        | .error err => .error err
        | .ok srcs =>
          if !copySrcsOk written sl srcs then
            .error "a copy of an aggregate phi reads the slot of an earlier one"
          else match copyWin T (.var sl) e.rn ls srcs body' with
            | none => .error "the copies of an aggregate phi differ"
            | some (gs, lds, body'') =>
              (copiesOkF e (sl :: written) cs body'').map fun r =>
                Found.cons gs lds [] [] r
    | _, _, _ => .error "an aggregate phi has no slot"

/-- Fast `bodyOk` using `LegEnv`. -/
def bodyOkF (e : LegEnv) (cp : List (Nat × Ty × Operand)) :
    List HStmt → List HStmt → Except String Found
  | [], body' => copiesOkF e [] cp body'
  | s :: rest, body' =>
    match classify s with
    | .make a T args =>
      match e.findD a with
      | some (.make T₀ args₀) =>
        if T₀ ≠ T ∨ args₀ ≠ args then .error "agg.make is not in the table"
        else match aggSrcsF e true sizeFuel a T with
          | .error err => .error err
          | .ok srcs =>
            match e.findSlotOf a with
            | none => bodyOkF e cp rest body'
            | some sl =>
              if e.findSlot sl ≠ some T then .error "the slot has another type"
              else match aggLayout e.structs T with
                | none => .error "agg.make is not of the tier"
                | some ls =>
                  match copyWin T (.var sl) e.rn ls srcs body' with
                  | none => .error "the stores of an agg.make differ"
                  | some (gs, lds, body'') =>
                    (bodyOkF e cp rest body'').map fun r =>
                      Found.cons gs lds [(a, sl)] [] r
      | _ => .error "agg.make is not in the table"
    | .load r T addr =>
      match e.findD r with
      | some (.load T₀ addr₀) =>
        if T₀ ≠ T ∨ addr₀ ≠ addr then .error "mload is not in the table"
        else if !valueOpF e addr then .error "the mload's address is not a value"
        else match aggLayout e.structs T, e.findSnap r with
          | some ls, some pairs =>
            if !snapsOk ls.length 0 pairs then .error "the loads of an mload are not in leaf order"
            else match loadWin T (renOp e.rn addr) ls pairs body' with
              | none => .error "the loads of an mload differ"
              | some (gs, ids, body'') =>
                match e.findSlotOf r with
                | none =>
                  (bodyOkF e cp rest body'').map fun r' =>
                    Found.consLoad r pairs gs ids r'
                | some sl =>
                  if e.findSlot sl ≠ some T || pairs.map (·.1) ≠ List.range ls.length then
                    .error "the slot of a loaded aggregate is not filled from all its loads"
                  else match snapSrcs (some pairs) 0 ls.length with
                    | .error err => .error err
                    | .ok srcs =>
                      match copyWin T (.var sl) e.rn ls srcs body'' with
                      | none => .error "the slot of a loaded aggregate is not filled"
                      | some (gs₂, lds₂, body₃) =>
                        (bodyOkF e cp rest body₃).map fun r' =>
                          Found.consLoad r pairs gs ids (Found.cons gs₂ lds₂ [(r, sl)] [] r')
          | _, _ => .error "mload is not of the tier"
      | _ => .error "mload is not in the table"
    | .extract v τ a j =>
      match e.findD a with
      | none => .error "extract_value of an aggregate that is not in the table"
      | some d =>
        match projViewF e sizeFuel a with
        | some (r, fl, _) =>
          if (d.ty.fieldTys e.structs).bind (·[j]?) ≠ some τ then .error "an extract_value window differs"
          else if Ty.value τ then
            match aggLayout e.structs d.ty, fieldOffset e.structs d.ty j, e.findSnap r, e.findD r with
            | some ls, some off, some pairs, some (.load rT _) =>
              match pairs.lookup (fl + off) with
              | some l =>
                if ls[off]? = some ⟨[j], τ⟩ ∧
                    ((aggLayout e.structs rT).bind (·[fl + off]?)).map (·.ty) = some τ ∧
                    e.findView v = some l then
                  (bodyOkF e cp rest body').map (Found.consView v l)
                else .error "an extract_value window differs"
              | none => .error "a leaf of a loaded aggregate is not loaded"
            | _, _, _, _ => .error "an extract_value window differs"
          else
            match e.findD v with
            | some (.ext τ₀ a₀ j₀) =>
              if τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j then .error "extract_value is not in the table"
              else match projViewF e sizeFuel v, aggLayout e.structs τ with
                | some (rt, fl, _), some ls =>
                  match e.findSlotOf v with
                  | none => bodyOkF e cp rest body'
                  | some sl =>
                    if e.findSlot sl ≠ some τ then .error "the slot has another type"
                    else match snapSrcs (e.findSnap rt) fl ls.length with
                      | .error err => .error err
                      | .ok srcs =>
                        match copyWin τ (.var sl) e.rn ls srcs body' with
                        | none => .error "the slot of a view is not filled"
                        | some (gs, lds, body'') =>
                          (bodyOkF e cp rest body'').map fun r =>
                            Found.cons gs lds [(v, sl)] [] r
                | _, _ => .error "agg.make is not of the tier"
            | _ => .error "extract_value is not in the table"
        | none =>
          match e.findSlotOf a with
          | some sl =>
            if Ty.value τ then
              match body' with
              | s₁ :: s₂ :: rest' =>
                match s₁.dsts, s₂.dsts, aggLayout e.structs d.ty, fieldOffset e.structs d.ty j with
                | [(g, _)], [(l, _)], some ls, some off =>
                  if (d.ty.fieldTys e.structs).bind (·[j]?) = some τ ∧ ls[off]? = some ⟨[j], τ⟩ ∧
                      e.findSlot sl = some d.ty ∧ e.findRen v = some l ∧
                      [s₁, s₂] = loadStmts d.ty sl ⟨[j], τ⟩ g l then
                    (bodyOkF e cp rest rest').map fun r =>
                      Found.cons [g] [] [] [(v, l)] r
                  else .error "an extract_value window differs"
                | _, _, _, _ => .error "an extract_value window differs"
              | _ => .error "an extract_value window differs"
            else
              match e.findD v, e.findSlotOf v with
              | some (.ext τ₀ a₀ j₀), some dsl =>
                if τ₀ ≠ τ ∨ a₀ ≠ a ∨ j₀ ≠ j then .error "extract_value is not in the table"
                else if e.findSlot sl ≠ some d.ty ∨ e.findSlot dsl ≠ some τ then
                  .error "the slot has another type"
                else match extSrcs e.structs sl d.ty τ j with
                  | .error err => .error err
                  | .ok (ls, srcs) =>
                    match copyWin τ (.var dsl) e.rn ls srcs body' with
                    | none => .error "an extract_value window differs"
                    | some (gs, lds, body'') =>
                      (bodyOkF e cp rest body'').map fun r =>
                        Found.cons gs lds [(v, dsl)] [] r
              | _, _ => .error "extract_value of an aggregate that is not in a slot"
          | none => .error "extract_value of an aggregate that is not in a slot"
    | .store dst a T =>
      match e.findD a with
      | none => .error "an aggregate mstore of a value that is not an agg.make"
      | some d =>
        if d.ty ≠ T then .error "the mstore's type is not the agg.make's"
        else if !valueOpF e dst then .error "the mstore's destination is not a value"
        else match aggLayout e.structs T with
          | none => .error "agg.make is not of the tier"
          | some ls =>
            match aggSrcsF e true sizeFuel a T with
            | .error err => .error err
            | .ok srcs =>
              match copyWin T (renOp e.rn dst) e.rn ls srcs body' with
              | none => .error "the stores of an mstore differ"
              | some (gs, lds, body'') =>
                (bodyOkF e cp rest body'').map fun r => Found.cons gs lds [] [] r
    | .plain =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        if plainOk e.rn s s' then bodyOkF e cp rest rest'
        else .error "a statement differs"

/-- Fast `blocksOk` using `LegEnv`. -/
def blocksOkF (e : LegEnv) (slots : List (Nat × Ty)) :
    Bool → List HBlock → List HBlock → Except String Found
  | _, [], [] => .ok .empty
  | first, b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ (b.phis.filter fun φ => Ty.value φ.ty).map (mapPhi (renOp e.rn)) then
      .error "phis differ"
    else if b'.term ≠ b.term.mapOps (renOp e.rn) then .error "terminator differs"
    else if !edgeOkF e b then .error "an edge into an aggregate phi is not a jump"
    else if first && b'.body.take slots.length ≠ slotStmts slots then
      .error "the entry block does not start with the slots"
    else
      match phiSlotsF e (b.phis.filter fun φ => !Ty.value φ.ty), copiesOfF e b with
      | .error err, _ => .error err
      | _, .error err => .error err
      | .ok sp, .ok cp =>
        match bodyOkF e cp b.body
            (if first then b'.body.drop slots.length else b'.body) with
        | .error err => .error err
        | .ok r =>
          match blocksOkF e slots false bs bs' with
          | .error err => .error err
          | .ok r' =>
            .ok ⟨r.geps ++ r'.geps, r.lds ++ r'.lds, r.mloads ++ r'.mloads,
              sp ++ r.slotOf ++ r'.slotOf, r.ren ++ r'.ren, r.snaps ++ r'.snaps,
              r.views ++ r'.views⟩
  | _, _, _ => .error "blocks differ"

/-- Fast `whyWith` backed by `NatMap` tables in `LegEnv`. -/
def whyWithF (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else if !f.params.all (fun p => Ty.value p.2) then some "an aggregate parameter"
  else if !f.rets.all (fun t => (t.fieldTys structs).isNone) then some "an aggregate return"
  else
    let D := aggDefs f
    let decls := f.decls
    let e := LegEnv.ofData structs decls D m f.blocks
    match blocksOkF e m.slots true f.blocks f'.blocks with
    | .error err => some err
    | .ok r =>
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
      else
        let mlSet := Steps.NatMap.ofList (r.mloads.map fun x => (x, ()))
        if !(m.views.all fun p => (mlSet.find? p.2).isSome) then
          some "an extract_value is renamed to something that is not a snapshot load"
        else
          let K := idSet f
          if !(m.slots.map (·.1) ++ r.geps ++ r.lds ++ m.ren.map (·.2) ++ r.mloads).all
              (fun x => (K.find? x).isNone) then
            some "a new id is in the input"
          else
            let K' := idSet f'
            if !(D.map (·.1) ++ m.ren.map (·.1) ++ m.views.map (·.1)).all
                (fun x => (K'.find? x).isNone) then
              some "a replaced id is named in the output"
            else none

private theorem all_eq_of {α : Type} (l : List α) (f g : α → Bool) (h : ∀ a, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.all_cons, h a, ih]

private theorem mapM_eq_of {α β ε : Type} (l : List α) (f g : α → Except ε β)
    (h : ∀ a, f a = g a) : l.mapM f = l.mapM g := by
  have : f = g := funext h
  rw [this]

private theorem argOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (τ : Ty) (o : Operand) : argOkF e τ o = argOk structs decls τ o := by
  cases o <;> simp [argOkF, argOk, hm.findDecl_eq, hm.structs_eq]

private theorem valueOpF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (o : Operand) : valueOpF e o = valueOp decls o := by
  cases o <;> simp [valueOpF, valueOp, hm.findDecl_eq]

private theorem fieldSrcsF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    {rec1 rec2 : Nat → Ty → Except String (List LeafSrc)} (hr : ∀ y G, rec1 y G = rec2 y G)
    (arg : AggArg) (G : Ty) : fieldSrcsF e rec1 arg G = fieldSrcs structs decls rec2 arg G := by
  cases arg with
  | zero zT => simp only [fieldSrcsF, fieldSrcs, hm.structs_eq]
  | op o =>
    simp only [fieldSrcsF, fieldSrcs, argOkF_eq hm]
    cases o <;> simp [hm.findDecl_eq, hr]

private theorem projViewF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all) :
    ∀ fuel a, projViewF e fuel a = projView structs D fuel a
  | 0, _ => rfl
  | fuel + 1, a => by
    simp only [projViewF, projView, hm.findD_eq, hm.structs_eq, projViewF_eq hm fuel]

private theorem readSlotF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (snap : Bool) (x : Nat) : readSlotF e snap x = readSlot structs D m snap x := by
  simp only [readSlotF, readSlot, projViewF_eq hm, hm.findSlotOf_eq]

private theorem slotSrcsF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (x : Nat) (T : Ty) : slotSrcsF e x T = slotSrcs structs m x T := by
  simp only [slotSrcsF, slotSrcs, hm.findSlotOf_eq, hm.findSlot_eq, hm.structs_eq]

private theorem aggSrcsF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (snap : Bool) : ∀ fuel x F, aggSrcsF e snap fuel x F = aggSrcs structs decls D m snap fuel x F
  | 0, _, _ => rfl
  | fuel + 1, x, F => by
    simp only [aggSrcsF, aggSrcs, hm.findD_eq, hm.structs_eq, readSlotF_eq hm, slotSrcsF_eq hm,
      projViewF_eq hm, hm.findSnap_eq]
    cases D.lookup x with
    | none => rfl
    | some d =>
      cases d with
      | make T args =>
        dsimp only
        split; · rfl
        split; · rfl
        cases T.fieldTys structs with
        | none => rfl
        | some fs =>
          dsimp only
          split; · rfl
          congr 1
          exact mapM_eq_of _ _ _ fun p => fieldSrcsF_eq hm (aggSrcsF_eq hm snap fuel) p.1 p.2
      | ext _ _ _ => rfl
      | load _ _ => rfl
      | phi _ => rfl

private theorem copiesOfF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (b : HBlock) : copiesOfF e b = copiesOf all b := by
  simp only [copiesOfF, copiesOf, hm.findBlock_eq]

private theorem edgeOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (b : HBlock) : edgeOkF e b = edgeOk all b := by
  simp only [edgeOkF, edgeOk]
  exact all_eq_of _ _ _ fun t => by simp only [hm.findBlock_eq]

private theorem phiOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (φ : Phi) (sl : Nat) : phiOkF e φ sl = phiOk structs decls D m φ sl := by
  simp only [phiOkF, phiOk, hm.findD_eq, hm.findSlot_eq]
  congr 1
  exact all_eq_of _ _ _ fun q => by cases q.1 <;> simp [argOkF_eq hm]

private theorem phiSlotsF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all) :
    ∀ ps, phiSlotsF e ps = phiSlots structs decls D m ps
  | [] => rfl
  | φ :: ps => by
    simp only [phiSlotsF, phiSlots, hm.findSlotOf_eq, hm.structs_eq, phiOkF_eq hm, phiSlotsF_eq hm ps]

private theorem copiesOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all) :
    ∀ written cs body', copiesOkF e written cs body' = copiesOk structs decls D m written cs body'
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | written, (φ, T, o) :: cs, body' => by
    have hrn : e.rn = m.rn := funext hm.rn_eq
    simp only [copiesOkF, copiesOk, hm.findSlotOf_eq, hm.findSlot_eq, hm.structs_eq, hrn,
      aggSrcsF_eq hm]
    cases o with
    | imm _ _ => rfl
    | var x =>
      cases m.slotOf.lookup φ with
      | none => rfl
      | some sl =>
        cases aggLayout structs T with
        | none => rfl
        | some ls =>
          dsimp only
          split; · rfl
          cases aggSrcs structs decls D m false sizeFuel x T with
          | error _ => rfl
          | ok srcs =>
            dsimp only
            split; · rfl
            cases copyWin T (.var sl) m.rn ls srcs body' with
            | none => rfl
            | some p =>
              dsimp only
              rw [copiesOkF_eq hm]

private theorem bodyOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all)
    (cp : List (Nat × Ty × Operand)) :
    ∀ body body', bodyOkF e cp body body' = bodyOk structs decls D m cp body body'
  | [], body' => copiesOkF_eq hm [] cp body'
  | s :: rest, body' => by
    have hrn : e.rn = m.rn := funext hm.rn_eq
    unfold bodyOkF bodyOk
    cases classify s with
    | make a T args =>
      simp only [hm.findD_eq, hm.findSlotOf_eq, hm.findSlot_eq, hm.structs_eq, hrn, aggSrcsF_eq hm]
      cases D.lookup a with
      | none => rfl
      | some d =>
        cases d with
        | make T₀ args₀ =>
          dsimp only
          split; · rfl
          cases aggSrcs structs decls D m true sizeFuel a T with
          | error _ => rfl
          | ok srcs =>
            dsimp only
            cases m.slotOf.lookup a with
            | none => exact bodyOkF_eq hm cp rest body'
            | some sl =>
              dsimp only
              split; · rfl
              cases aggLayout structs T with
              | none => rfl
              | some ls =>
                dsimp only
                cases copyWin T (.var sl) m.rn ls srcs body' with
                | none => rfl
                | some p => dsimp only; rw [bodyOkF_eq hm cp rest p.2.2]
        | _ => rfl
    | load r T addr =>
      simp only [hm.findD_eq, hm.findSnap_eq, hm.findSlotOf_eq, hm.findSlot_eq, hm.structs_eq, hrn,
        valueOpF_eq hm]
      cases D.lookup r with
      | none => rfl
      | some d =>
        cases d with
        | load T₀ addr₀ =>
          dsimp only
          split; · rfl
          split; · rfl
          cases aggLayout structs T with
          | none => rfl
          | some ls =>
            cases m.snaps.lookup r with
            | none => rfl
            | some pairs =>
              dsimp only
              split; · rfl
              cases loadWin T (renOp m.rn addr) ls pairs body' with
              | none => rfl
              | some p =>
                dsimp only
                cases m.slotOf.lookup r with
                | none => dsimp only; rw [bodyOkF_eq hm cp rest p.2.2]
                | some sl =>
                  dsimp only
                  split; · rfl
                  cases snapSrcs (some pairs) 0 ls.length with
                  | error _ => rfl
                  | ok srcs =>
                    dsimp only
                    cases copyWin T (.var sl) m.rn ls srcs p.2.2 with
                    | none => rfl
                    | some q => dsimp only; rw [bodyOkF_eq hm cp rest q.2.2]
        | _ => rfl
    | extract v τ a j =>
      simp only [hm.findD_eq, hm.findSnap_eq, hm.findSlotOf_eq, hm.findSlot_eq, hm.findRen_eq,
        hm.findView_eq, hm.structs_eq, hrn, projViewF_eq hm]
      cases D.lookup a with
      | none => rfl
      | some d =>
        dsimp only
        cases projView structs D sizeFuel a with
        | some pv =>
          dsimp only
          split; · rfl
          split
          · cases aggLayout structs d.ty with
            | none => rfl
            | some ls =>
              cases fieldOffset structs d.ty j with
              | none => rfl
              | some off =>
                cases m.snaps.lookup pv.1 with
                | none => rfl
                | some pairs =>
                  cases D.lookup pv.1 with
                  | none => rfl
                  | some rd =>
                    cases rd with
                    | load rT _ =>
                      dsimp only
                      cases pairs.lookup (pv.2.1 + off) with
                      | none => rfl
                      | some l =>
                        dsimp only
                        split
                        · rw [bodyOkF_eq hm cp rest body']
                        · rfl
                    | _ => rfl
          · cases D.lookup v with
            | none => rfl
            | some dv =>
              cases dv with
              | ext τ₀ a₀ j₀ =>
                dsimp only
                split; · rfl
                cases projView structs D sizeFuel v with
                | none => rfl
                | some pv2 =>
                  cases aggLayout structs τ with
                  | none => rfl
                  | some ls =>
                    dsimp only
                    cases m.slotOf.lookup v with
                    | none => exact bodyOkF_eq hm cp rest body'
                    | some sl =>
                      dsimp only
                      split; · rfl
                      cases snapSrcs (m.snaps.lookup pv2.1) pv2.2.1 ls.length with
                      | error _ => rfl
                      | ok srcs =>
                        dsimp only
                        cases copyWin τ (.var sl) m.rn ls srcs body' with
                        | none => rfl
                        | some p => dsimp only; rw [bodyOkF_eq hm cp rest p.2.2]
              | _ => rfl
        | none =>
          dsimp only
          cases m.slotOf.lookup a with
          | none => rfl
          | some sl =>
            dsimp only
            split
            · cases body' with
              | nil => rfl
              | cons s₁ r1 =>
                cases r1 with
                | nil => rfl
                | cons s₂ rest' =>
                  dsimp only
                  cases s₁.dsts with
                  | nil => rfl
                  | cons d1 ds1 =>
                    cases ds1 with
                    | cons _ _ => rfl
                    | nil =>
                      cases s₂.dsts with
                      | nil => rfl
                      | cons d2 ds2 =>
                        cases ds2 with
                        | cons _ _ => rfl
                        | nil =>
                          cases aggLayout structs d.ty with
                          | none => rfl
                          | some ls =>
                            cases fieldOffset structs d.ty j with
                            | none => rfl
                            | some off =>
                              dsimp only
                              split
                              · rw [bodyOkF_eq hm cp rest rest']
                              · rfl
            · cases D.lookup v with
              | none => rfl
              | some dv =>
                cases dv with
                | ext τ₀ a₀ j₀ =>
                  cases m.slotOf.lookup v with
                  | none => rfl
                  | some dsl =>
                    dsimp only
                    split; · rfl
                    split; · rfl
                    cases extSrcs structs sl d.ty τ j with
                    | error _ => rfl
                    | ok es =>
                      dsimp only
                      cases copyWin τ (.var dsl) m.rn es.1 es.2 body' with
                      | none => rfl
                      | some p => dsimp only; rw [bodyOkF_eq hm cp rest p.2.2]
                | _ => rfl
    | store dst a T =>
      simp only [hm.findD_eq, hm.structs_eq, hrn, valueOpF_eq hm, aggSrcsF_eq hm]
      cases D.lookup a with
      | none => rfl
      | some d =>
        dsimp only
        split; · rfl
        split; · rfl
        cases aggLayout structs T with
        | none => rfl
        | some ls =>
          dsimp only
          cases aggSrcs structs decls D m true sizeFuel a T with
          | error _ => rfl
          | ok srcs =>
            dsimp only
            cases copyWin T (renOp m.rn dst) m.rn ls srcs body' with
            | none => rfl
            | some p => dsimp only; rw [bodyOkF_eq hm cp rest p.2.2]
    | plain =>
      simp only [hrn]
      cases body' with
      | nil => rfl
      | cons s' rest' =>
        dsimp only
        split
        · exact bodyOkF_eq hm cp rest rest'
        · rfl

private theorem blocksOkF_eq {e structs decls D m all} (hm : e.Matches structs decls D m all) :
    ∀ first bs bs', blocksOkF e m.slots first bs bs' = blocksOk structs decls D m all first bs bs'
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | first, b :: bs, b' :: bs' => by
    have hrn : e.rn = m.rn := funext hm.rn_eq
    unfold blocksOkF blocksOk
    simp only [hrn, edgeOkF_eq hm, phiSlotsF_eq hm, copiesOfF_eq hm]
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    cases phiSlots structs decls D m (b.phis.filter fun φ => !Ty.value φ.ty) with
    | error _ => rfl
    | ok sp =>
      cases copiesOf all b with
      | error _ => rfl
      | ok cp =>
        dsimp only
        rw [bodyOkF_eq hm cp]
        cases bodyOk structs decls D m cp b.body (if first then b'.body.drop m.slots.length else b'.body) with
        | error _ => rfl
        | ok r =>
          dsimp only
          rw [blocksOkF_eq hm false bs bs']

private theorem natMap_mem_isSome (l : List Nat) (x : Nat) :
    ((Steps.NatMap.ofList (l.map fun y => (y, ()))).find? x).isSome = l.contains x := by
  rw [Steps.NatMap.find?_ofList]
  induction l with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    cases h : (x == y) with
    | true => simp
    | false =>
      simp only [Bool.false_or]
      exact ih

theorem whyWithF_eq (structs : List (String × List Ty)) (f f' : HFunc) (m : LegMap) :
    whyWithF structs f f' m = whyWith structs f f' m := by
  have hm := LegEnv.ofData_matches structs f.decls (aggDefs f) m f.blocks
  unfold whyWithF whyWith
  dsimp only
  rw [blocksOkF_eq hm]
  cases blocksOk structs f.decls (aggDefs f) m f.blocks true f.blocks f'.blocks with
  | error _ => rfl
  | ok r =>
    dsimp only
    have hml : (m.views.all fun p => ((Steps.NatMap.ofList (r.mloads.map fun x => (x, ()))).find? p.2).isSome) =
        (m.views.all fun p => r.mloads.contains p.2) :=
      all_eq_of _ _ _ fun p => natMap_mem_isSome r.mloads p.2
    simp only [hml]

/-! ## The map: reading it off a pair -/

/-- The slots: the statements `v.*T = alloca T` the output's entry block starts with, whose `v` is
    not an id of the input (the input's own `alloca`s follow them). -/
def slotPrefix (fids : List Nat) : List HStmt → List (Nat × Ty)
  | ⟨[(s, .ptr T)], .base (.alloca T')⟩ :: rest =>
    if T = T' && !fids.contains s then (s, T) :: slotPrefix fids rest else []
  | _ => []

/-- The number of statements of the window of the aggregate `x`, from the shapes of the definitions
    only: two a scalar operand or a leaf of a loaded aggregate, two a `zero.T` with leaves (none
    without), four a leaf copied from a slot (the slot of an `extract_value`, of a phi, of an
    aggregate the map `m` gives a slot, unless `snap` asks for the loads of the snapshot of a loaded
    aggregate or a view of one: as `aggSrcs`). -/
def aggWin (structs : List (String × List Ty)) (m : LegMap) (D : List (Nat × AggDef)) (snap : Bool) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, x =>
    match D.lookup x with
    | some (.make T args) =>
      match T.fieldTys structs with
      | some fs =>
        if args.length = fs.length then
          ((args.zip fs).mapM fun ((arg, G) : AggArg × Ty) =>
            match arg with
            | .zero zT =>
              match aggLeaves structs sizeFuel zT with
              | some [] => some 0
              | some _ => some 2
              | none => none
            | .op (.var y) => if Ty.value G then some 2 else aggWin structs m D snap fuel y
            | .op (.imm ..) => some 2).map List.sum
        else none
      | none => none
    | some (.ext T _ _) =>
      match readSlot structs D m snap x with
      | some _ => (aggLayout structs T).map fun ls => 4 * ls.length
      | none =>
        match projView structs D sizeFuel x with
        | some (_, _, cnt) => some (2 * cnt)
        | none => (aggLayout structs T).map fun ls => 4 * ls.length
    | some (.load T _) =>
      match readSlot structs D m snap x with
      | some _ => (aggLayout structs T).map fun ls => 4 * ls.length
      | none => (projView structs D sizeFuel x).map fun (_, _, cnt) => 2 * cnt
    | some (.phi T) => (aggLayout structs T).map fun ls => 4 * ls.length
    | none => none

/-- The slot a window at the head of `body'` writes, when it fills an aggregate of type `T`: the base
    of the first `gep` of a leaf store or of a `memzero`, or of the second of a first leaf copy. -/
def peekSlot (slots : List (Nat × Ty)) (T : Ty) : List HStmt → Option Nat
  | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.mstore ..)⟩ :: _ =>
    if slots.lookup sl = some T then some sl else none
  | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.memzero ..)⟩ :: _ =>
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

/-- The number of statements of the copy windows at the end of a block, from the shapes of the
    definitions of what they copy. -/
def tailSize (structs : List (String × List Ty)) (m : LegMap) (D : List (Nat × AggDef))
    (cp : List (Nat × Ty × Operand)) : Option Nat :=
  (cp.mapM fun (c : Nat × Ty × Operand) => match c.2.2 with
    | .var x => aggWin structs m D false sizeFuel x
    | .imm .. => none).map List.sum

/-- The slots of the aggregate phis a block's copies fill, read off the output's statements that
    remain after its own: the destination of each window, which `aggWin` of what it copies spans.
    A guess: `copiesOk` checks it. -/
def walkTail (structs : List (String × List Ty)) (slots : List (Nat × Ty)) (m : LegMap)
    (D : List (Nat × AggDef)) : List (Nat × Ty × Operand) → List HStmt → List (Nat × Nat)
  | (φ, T, o) :: cs, tail =>
    match o, peekSlot slots T tail with
    | .var x, some sl =>
      (φ, sl) :: walkTail structs slots m D cs (tail.drop ((aggWin structs m D false sizeFuel x).getD 0))
    | _, _ => []
  | [], _ => []

/-- The slots of the aggregate phis of the blocks `bs`, read off the tails of their predecessors'
    outputs. -/
def tailPhis (structs : List (String × List Ty)) (slots : List (Nat × Ty)) (m : LegMap)
    (D : List (Nat × AggDef)) (all : List HBlock) :
    Bool → List HBlock → List HBlock → List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    let body' := if first then b'.body.drop slots.length else b'.body
    (match copiesOf all b with
      | .ok cp =>
        match tailSize structs m D cp with
        | some tl => walkTail structs slots m D cp (body'.drop (body'.length - tl))
        | none => []
      | .error _ => []) ++ tailPhis structs slots m D all false bs bs'
  | _, _, _ => []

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
    window (the map `m` known); without, any window into a slot of its type is.  No aggregate has a
    slot of a phi (`phiSet`); a loaded aggregate or a view of one has a slot only if a phi takes it
    (`phiIncs`): the loads are then stored into it.  A guess: `bodyOk` checks it. -/
def walkBody (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × AggDef)) (strict : Bool) (m : LegMap)
    (phiSet phiIncs : List Nat) :
    List HStmt → List HStmt → Guess
  | [], _ => Guess.empty
  | s :: rest, body' =>
    match classify s with
    | .make a T _ =>
      let slotted : Option Nat :=
        match peekSlot slots T body' with
        | some sl =>
          if phiSet.contains sl then none
          else if strict then
            match aggLayout structs T, aggSrcs structs decls D m true sizeFuel a T with
            | some ls, .ok srcs =>
              if (copyWin T (.var sl) m.rn ls srcs body').isSome then some sl else none
            | _, _ => none
          else some sl
        | none => none
      match slotted with
      | some sl =>
        let r := walkBody structs decls slots D strict m phiSet phiIncs rest
          (body'.drop ((aggWin structs m D true sizeFuel a).getD 0))
        { r with slotOf := (a, sl) :: r.slotOf }
      | none => walkBody structs decls slots D strict m phiSet phiIncs rest body'
    | .load r T addr =>
      match aggLayout structs T with
      | some ls =>
        let pairs := peekLoads T ls (if strict then some (renOp m.rn addr) else none) 0 body'
        let after := body'.drop (2 * pairs.length)
        let slot : Option Nat :=
          if phiIncs.contains r && pairs.length = ls.length then
            match peekSlot slots T after with
            | some sl => if phiSet.contains sl then none else some sl
            | none => none
          else none
        match slot with
        | some sl =>
          let rr := walkBody structs decls slots D strict m phiSet phiIncs rest
            (after.drop (2 * ls.length))
          { rr with snaps := (r, pairs) :: rr.snaps, slotOf := (r, sl) :: rr.slotOf }
        | none =>
          let rr := walkBody structs decls slots D strict m phiSet phiIncs rest after
          { rr with snaps := (r, pairs) :: rr.snaps }
      | none => walkBody structs decls slots D strict m phiSet phiIncs rest body'
    | .extract v τ a j =>
      match projView structs D sizeFuel a with
      | some (r, fl, _) =>
        let slot : Option Nat :=
          if phiIncs.contains v && !Ty.value τ then
            match peekSlot slots τ body' with
            | some sl => if phiSet.contains sl then none else some sl
            | none => none
          else none
        let n := match slot, aggLayout structs τ with
          | some _, some ls => 2 * ls.length
          | _, _ => 0
        let rr := walkBody structs decls slots D strict m phiSet phiIncs rest (body'.drop n)
        let rr := match slot with
          | some sl => { rr with slotOf := (v, sl) :: rr.slotOf }
          | none => rr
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
              let r := walkBody structs decls slots D strict m phiSet phiIncs rest rest'
              { r with ren := (v, vl) :: r.ren }
            | _ => walkBody structs decls slots D strict m phiSet phiIncs rest body'
          | _ => walkBody structs decls slots D strict m phiSet phiIncs rest body'
        else
          let n := (aggLayout structs τ).map (4 * ·.length)
          match peekSlot slots τ body', n with
          | some dsl, some n =>
            if phiSet.contains dsl then
              walkBody structs decls slots D strict m phiSet phiIncs rest body'
            else
              let r := walkBody structs decls slots D strict m phiSet phiIncs rest (body'.drop n)
              { r with slotOf := (v, dsl) :: r.slotOf }
          | _, _ => walkBody structs decls slots D strict m phiSet phiIncs rest body'
    | .store _ a _ =>
      walkBody structs decls slots D strict m phiSet phiIncs rest
        (body'.drop ((aggWin structs m D true sizeFuel a).getD 0))
    | .plain => walkBody structs decls slots D strict m phiSet phiIncs rest (body'.drop 1)

/-- The blocks' pairs: each block's phi slots (from `phiTab`), then what its statements give; the
    copies at the end of a block are not walked with them. -/
def walkBlocks (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × AggDef)) (strict : Bool) (m : LegMap)
    (phiTab : List (Nat × Nat)) (phiIncs : List Nat) (all : List HBlock) :
    Bool → List HBlock → List HBlock → Guess
  | first, b :: bs, b' :: bs' =>
    let body' := if first then b'.body.drop slots.length else b'.body
    let tl := match copiesOf all b with
      | .ok cp => (tailSize structs m D cp).getD 0
      | .error _ => 0
    let pre := body'.take (body'.length - tl)
    Guess.append
      ⟨((b.phis.filter fun φ => !Ty.value φ.ty).filterMap fun φ =>
        (phiTab.lookup φ.dst).map fun sl => (φ.dst, sl)), [], [], []⟩
      (Guess.append (walkBody structs decls slots D strict m (phiTab.map (·.2)) phiIncs b.body pre)
        (walkBlocks structs decls slots D strict m phiTab phiIncs all false bs bs'))
  | _, _, _ => Guess.empty

/-- Fast `slotPrefix` using a `NatMap` set for `f.ids`. -/
def slotPrefixF (fidsSet : Steps.NatMap Unit) : List HStmt → List (Nat × Ty)
  | ⟨[(s, .ptr T)], .base (.alloca T')⟩ :: rest =>
    if T = T' && (fidsSet.find? s).isNone then (s, T) :: slotPrefixF fidsSet rest else []
  | _ => []

/-- Fast `aggWin` using `LegEnv`. -/
def aggWinF (e : LegEnv) (snap : Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, x =>
    match e.findD x with
    | some (.make T args) =>
      match T.fieldTys e.structs with
      | some fs =>
        if args.length = fs.length then
          ((args.zip fs).mapM fun ((arg, G) : AggArg × Ty) =>
            match arg with
            | .zero zT =>
              match aggLeaves e.structs sizeFuel zT with
              | some [] => some 0
              | some _ => some 2
              | none => none
            | .op (.var y) => if Ty.value G then some 2 else aggWinF e snap fuel y
            | .op (.imm ..) => some 2).map List.sum
        else none
      | none => none
    | some (.ext T _ _) =>
      match readSlotF e snap x with
      | some _ => (aggLayout e.structs T).map fun ls => 4 * ls.length
      | none =>
        match projViewF e sizeFuel x with
        | some (_, _, cnt) => some (2 * cnt)
        | none => (aggLayout e.structs T).map fun ls => 4 * ls.length
    | some (.load T _) =>
      match readSlotF e snap x with
      | some _ => (aggLayout e.structs T).map fun ls => 4 * ls.length
      | none => (projViewF e sizeFuel x).map fun (_, _, cnt) => 2 * cnt
    | some (.phi T) => (aggLayout e.structs T).map fun ls => 4 * ls.length
    | none => none

/-- Fast `peekSlot` using `LegEnv.findSlot`. -/
def peekSlotF (e : LegEnv) (T : Ty) : List HStmt → Option Nat
  | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.mstore ..)⟩ :: _ =>
    if e.findSlot sl = some T then some sl else none
  | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.memzero ..)⟩ :: _ =>
    if e.findSlot sl = some T then some sl else none
  | ⟨_, .gep _ (.var _) _⟩ :: ⟨_, .base (.mload ..)⟩ :: ⟨_, .gep _ (.var sl) _⟩ ::
      ⟨[], .base (.mstore ..)⟩ :: _ =>
    if e.findSlot sl = some T then some sl else none
  | _ => none

/-- Fast `tailSize` using `LegEnv`. -/
def tailSizeF (e : LegEnv) (cp : List (Nat × Ty × Operand)) : Option Nat :=
  (cp.mapM fun (c : Nat × Ty × Operand) => match c.2.2 with
    | .var x => aggWinF e false sizeFuel x
    | .imm .. => none).map List.sum

/-- Fast `walkTail` using `LegEnv`. -/
def walkTailF (e : LegEnv) : List (Nat × Ty × Operand) → List HStmt → List (Nat × Nat)
  | (φ, T, o) :: cs, tail =>
    match o, peekSlotF e T tail with
    | .var x, some sl =>
      (φ, sl) :: walkTailF e cs (tail.drop ((aggWinF e false sizeFuel x).getD 0))
    | _, _ => []
  | [], _ => []

/-- Fast `tailPhis` using `LegEnv`. -/
def tailPhisF (e : LegEnv) (slotsLen : Nat) : Bool → List HBlock → List HBlock → List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    let body' := if first then b'.body.drop slotsLen else b'.body
    (match copiesOfF e b with
      | .ok cp =>
        match tailSizeF e cp with
        | some tl => walkTailF e cp (body'.drop (body'.length - tl))
        | none => []
      | .error _ => []) ++ tailPhisF e slotsLen false bs bs'
  | _, _, _ => []

/-- Fast `walkBody` using `LegEnv` and `NatMap` sets for `phiSet` and `phiIncs`. -/
def walkBodyF (e : LegEnv) (strict : Bool)
    (phiSet phiIncs : Steps.NatMap Unit) : List HStmt → List HStmt → Guess
  | [], _ => Guess.empty
  | s :: rest, body' =>
    match classify s with
    | .make a T _ =>
      let slotted : Option Nat :=
        match peekSlotF e T body' with
        | some sl =>
          if (phiSet.find? sl).isSome then none
          else if strict then
            match aggLayout e.structs T, aggSrcsF e true sizeFuel a T with
            | some ls, .ok srcs =>
              if (copyWin T (.var sl) e.rn ls srcs body').isSome then some sl else none
            | _, _ => none
          else some sl
        | none => none
      match slotted with
      | some sl =>
        let r := walkBodyF e strict phiSet phiIncs rest
          (body'.drop ((aggWinF e true sizeFuel a).getD 0))
        { r with slotOf := (a, sl) :: r.slotOf }
      | none => walkBodyF e strict phiSet phiIncs rest body'
    | .load r T addr =>
      match aggLayout e.structs T with
      | some ls =>
        let pairs := peekLoads T ls (if strict then some (renOp e.rn addr) else none) 0 body'
        let after := body'.drop (2 * pairs.length)
        let slot : Option Nat :=
          if (phiIncs.find? r).isSome && pairs.length = ls.length then
            match peekSlotF e T after with
            | some sl => if (phiSet.find? sl).isSome then none else some sl
            | none => none
          else none
        match slot with
        | some sl =>
          let rr := walkBodyF e strict phiSet phiIncs rest (after.drop (2 * ls.length))
          { rr with snaps := (r, pairs) :: rr.snaps, slotOf := (r, sl) :: rr.slotOf }
        | none =>
          let rr := walkBodyF e strict phiSet phiIncs rest after
          { rr with snaps := (r, pairs) :: rr.snaps }
      | none => walkBodyF e strict phiSet phiIncs rest body'
    | .extract v τ a j =>
      match projViewF e sizeFuel a with
      | some (r, fl, _) =>
        let slot : Option Nat :=
          if (phiIncs.find? v).isSome && !Ty.value τ then
            match peekSlotF e τ body' with
            | some sl => if (phiSet.find? sl).isSome then none else some sl
            | none => none
          else none
        let n := match slot, aggLayout e.structs τ with
          | some _, some ls => 2 * ls.length
          | _, _ => 0
        let rr := walkBodyF e strict phiSet phiIncs rest (body'.drop n)
        let rr := match slot with
          | some sl => { rr with slotOf := (v, sl) :: rr.slotOf }
          | none => rr
        match e.findD a with
        | some d =>
          match Ty.value τ, fieldOffset e.structs d.ty j, e.findSnap r with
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
              let r := walkBodyF e strict phiSet phiIncs rest rest'
              { r with ren := (v, vl) :: r.ren }
            | _ => walkBodyF e strict phiSet phiIncs rest body'
          | _ => walkBodyF e strict phiSet phiIncs rest body'
        else
          let n := (aggLayout e.structs τ).map (4 * ·.length)
          match peekSlotF e τ body', n with
          | some dsl, some n =>
            if (phiSet.find? dsl).isSome then
              walkBodyF e strict phiSet phiIncs rest body'
            else
              let r := walkBodyF e strict phiSet phiIncs rest (body'.drop n)
              { r with slotOf := (v, dsl) :: r.slotOf }
          | _, _ => walkBodyF e strict phiSet phiIncs rest body'
    | .store _ a _ =>
      walkBodyF e strict phiSet phiIncs rest
        (body'.drop ((aggWinF e true sizeFuel a).getD 0))
    | .plain => walkBodyF e strict phiSet phiIncs rest (body'.drop 1)

/-- Fast `walkBlocks` using `LegEnv` and `NatMap` tables. -/
def walkBlocksF (e : LegEnv) (slotsLen : Nat) (strict : Bool)
    (phiTabMap : Steps.NatMap Nat) (phiSet phiIncs : Steps.NatMap Unit) :
    Bool → List HBlock → List HBlock → Guess
  | first, b :: bs, b' :: bs' =>
    let body' := if first then b'.body.drop slotsLen else b'.body
    let tl := match copiesOfF e b with
      | .ok cp => (tailSizeF e cp).getD 0
      | .error _ => 0
    let pre := body'.take (body'.length - tl)
    Guess.append
      ⟨((b.phis.filter fun φ => !Ty.value φ.ty).filterMap fun φ =>
        (phiTabMap.find? φ.dst).map fun sl => (φ.dst, sl)), [], [], []⟩
      (Guess.append (walkBodyF e strict phiSet phiIncs b.body pre)
        (walkBlocksF e slotsLen strict phiTabMap phiSet phiIncs false bs bs'))
  | _, _, _ => Guess.empty

/-- Collect leading matching `alloca` candidates from a block body before checking freshness. -/
def rawSlotPrefix : List HStmt → List (Nat × Ty)
  | ⟨[(s, .ptr T)], .base (.alloca T')⟩ :: rest =>
    if T = T' then (s, T) :: rawSlotPrefix rest else []
  | _ => []

/-- The map of a pair: the slots at the top of the output's entry block; the renaming of the scalar
    `extract_value` windows, the slots of the aggregates (the phis' from the copies at the end of
    their predecessors) and the demanded leaves of the loaded aggregates, read in a first pass
    without looking at the windows' operands, and again with what the previous pass found (an
    operand may be defined in a block that comes later in the layout; a view needs the loads of the
    aggregate it is read from; the sizes of the copies need the slots), the slots of an `agg.make`
    only if the stores that follow are exactly its window if `strict`.  A guess. -/
def infer (structs : List (String × List Ty)) (f f' : HFunc) (strict : Bool) : Option LegMap :=
  match f'.blocks.head? with
  | none => none
  | some b0 =>
    let raw := rawSlotPrefix b0.body
    let slots :=
      if raw.isEmpty then []
      else if raw.length ≤ 16 then slotPrefix f.ids b0.body
      else slotPrefixF (idSet f) b0.body
    let slotsLen := slots.length
    let dMap := Steps.NatMap.ofList (aggDefs f)
    let declMap := if strict && !slots.isEmpty then Steps.NatMap.ofList f.decls else .empty
    let slotMap := Steps.NatMap.ofList slots
    let blkMap := Steps.NatMap.ofListBy (·.id) f.blocks
    let phiIncs : List Nat := f.blocks.flatMap fun b => b.phis.flatMap fun φ =>
      if Ty.value φ.ty then [] else φ.incoming.filterMap fun q => match q.1 with
        | .var x => some x
        | .imm .. => none
    let phiIncsSet := Steps.NatMap.ofList (phiIncs.map fun x => (x, ()))
    let step (strict : Bool) (g : Guess) :=
      let renMap := Steps.NatMap.ofList (g.ren ++ g.views)
      let slotOfMap := Steps.NatMap.ofList g.slotOf
      let renOnlyMap := Steps.NatMap.ofList g.ren
      let viewMap := Steps.NatMap.ofList g.views
      let snapMap := Steps.NatMap.ofList g.snaps
      let e : LegEnv :=
        { structs
          rn := fun x => (renMap.find? x).getD x
          findD := fun x => dMap.find? x
          findDecl := fun x => declMap.find? x
          findSlot := fun x => slotMap.find? x
          findSlotOf := fun x => slotOfMap.find? x
          findRen := fun x => renOnlyMap.find? x
          findView := fun x => viewMap.find? x
          findSnap := fun x => snapMap.find? x
          findBlock := fun x => blkMap.find? x }
      let phiTab := tailPhisF e slotsLen true f.blocks f'.blocks
      let phiTabMap := Steps.NatMap.ofList phiTab
      let phiSet := Steps.NatMap.ofList (phiTab.map fun p => (p.2, ()))
      walkBlocksF e slotsLen strict phiTabMap phiSet phiIncsSet true f.blocks f'.blocks
    let r₁ := step false Guess.empty
    let r₂ := step false r₁
    let r₃ := step strict r₂
    some ⟨slots, r₃.slotOf, r₃.ren, r₃.snaps, r₃.views⟩

/-- Why `checkFunc` rejects the pair, if it does: the first condition the pair fails with the map
    that takes an `agg.make` to the slot of the stores that follow exactly, and, if it fails that,
    with the map that takes it to any slot of its type that the stores that follow write (its
    reason is then the more specific one for a pair whose stores are not an `agg.make`'s). -/
def whyFunc (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  if f'.blocks.isEmpty then some "the output has no blocks"
  else if f.blocks.length != f'.blocks.length then some "blocks differ"
  else
    match infer structs f f' true with
    | none => some "the output has no blocks"
    | some m =>
      match whyWithF structs f f' m with
      | none => none
      | some r =>
        match infer structs f f' false with
        | some m' => match whyWithF structs f f' m' with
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
