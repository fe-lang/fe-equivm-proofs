import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Cfg.DefinedH

/-!
# The memory legalization, tier 1b (`s3/memleg`)

Sonatina's memory legalization (`crates/codegen/src/transform/aggregate/legalize.rs`, then its
cleanup loop) turns aggregate values into entry-block `alloca` slots and leaf loads and stores.
It is checked as one composite step per function: the input is the function after
`legalize_edge_split`, the output the function after `mem_cleanup`.  This file is the checker for
the first tier of features: in the input,

* `agg.make T a₀ … a_{m-1}` of a struct or array type whose fields are all scalar (`m ≥ 1`, every
  `aᵢ` an operand of its field's type, no `zero.T` field, no aggregate field),
* `extract_value a j` with a constant index and a scalar result, and
* an aggregate `mstore dst a T` whose value `a` is such an `agg.make`.

Every other aggregate (an aggregate-result `extract_value`, an aggregate `mload`, `phi`, parameter
or return, a `zero.T` field, an aggregate that is not an `agg.make` of the tier, `insert_value`) is
rejected.  The transformation, as the corpus shows it:

1. the output's first block starts with new `alloca T` statements, the slots;
2. `v.T = agg.make T a₀ …`: if `v` has an `extract_value` use it gets a slot and becomes, in place,
   the pairs `g_j.*τ_j = gep slot 0.i64 j.i64; mstore g_j a_j τ_j`; otherwise it becomes nothing;
3. `v.τ = extract_value a j` becomes `g.*τ = gep slot 0.i64 j.i64; l.τ = mload g τ`, and every
   use of `v` is renamed to `l`;
4. `mstore dst a T` with `a` an `agg.make` becomes the pairs `g_j = gep dst 0.i64 j.i64;
   mstore g_j a_j τ_j`, through the `agg.make`'s operands, whether or not `a` has a slot;
5. every other statement, phi and terminator is the input's up to the renaming.

**The check.**  Two passes, as `S11a`: `infer` reads off the two functions a map `LegMap` (the
slots, which `agg.make` has which slot, the renaming of `extract_value` results to loads); it is a
guess, never trusted.  `whyWith` then checks the pair against the map; `checkFunc` is the check
with the inferred map.  The conditions, each with the reason the proof needs it, are in
`s3/memleg/HANDOFF.md` and in the comments below.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The map -/

/-- The map `infer` reads off a pair: the slots `(id, type)` at the top of the output's entry block,
    the slot of each `agg.make` result that has one, and each `extract_value` result with the load
    that replaces it.  Not trusted. -/
structure LegMap where
  slots : List (Nat × Ty)
  slotOf : List (Nat × Nat)
  ren : List (Nat × Nat)
  deriving Repr

/-- What the check of the statements finds besides success: the new pointers the windows define
    (the `gep` results), the `(agg.make result, slot)` pairs and the `(extract_value result, load)`
    pairs, in the order of the blocks. -/
structure Found where
  geps : List Nat
  slotOf : List (Nat × Nat)
  ren : List (Nat × Nat)
  deriving Repr

def Found.empty : Found := ⟨[], [], []⟩

/-! ## What a statement is -/

/-- How the check treats an input statement. -/
inductive Kind where
  /-- `a.T = agg.make T args`. -/
  | make (a : Nat) (T : Ty) (args : List AggArg)
  /-- `v.τ = extract_value a j`. -/
  | extract (v : Nat) (τ : Ty) (a j : Nat)
  /-- `mstore dst a T` of an aggregate type `T`. -/
  | store (dst : Operand) (a : Nat) (T : Ty)
  /-- Any other statement. -/
  | plain

def classify (s : HStmt) : Kind :=
  match s.dsts, s.inst with
  | [(a, T)], .aggMake T' args => if T = T' then .make a T args else .plain
  | [(v, τ)], .extractConst (.var a) j => .extract v τ a j
  | [], .base (.mstore dst (.var a) T) => if Ty.value T then .plain else .store dst a T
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

/-! ## Aggregates of the tier -/

/-- The `agg.make` statements of `f`: result, type, field operands (an `agg.make` with a `zero.T`
    field is not in the table, so the check rejects it). -/
def aggTable (f : HFunc) : List (Nat × Ty × List Operand) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.dsts, s.inst with
    | [(a, T)], .aggMake T' args =>
      if T = T' then (args.mapM AggArg.operand?).map fun os => (a, T, os) else none
    | _, _ => none

/-- The field types of an aggregate type of the tier: a struct or array of at least one field, all
    of them scalar value types, of H's types, whose size is 32 bytes a field, and whose field `j`
    is at the offset `32 j` for a `gep T 0 j` (what the windows' `gep`s add: evaluated here, once
    and for all, with any word function, as the indices are integers). -/
def aggFields (structs : List (String × List Ty)) (T : Ty) : Option (List Ty) :=
  match T.fieldTys structs with
  | some fs =>
    if !Ty.value T && !fs.isEmpty && fs.all Ty.value && Ty.hType structs sizeFuel T &&
        sizeOf structs sizeFuel T == some (32 * fs.length) &&
        (List.range fs.length).all (fun j =>
          gepOffset structs (H.Val.word fun _ => 0) (.ptr T) [.int 64 0, .int 64 j] ==
            some (32 * j)) then some fs else none
  | none => none

/-- A field operand fits the field's type: a variable is declared at it, an immediate fits it. -/
def argOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) :
    Operand → Bool
  | .var x => decide (decls.lookup x = some τ)
  | .imm b v => (H.Val.int b v).fitsIn structs τ

/-- An `agg.make` of the tier: the type's fields, with one operand of each field's type. -/
def makeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (T : Ty)
    (os : List Operand) : Option (List Ty) :=
  match aggFields structs T with
  | some fs =>
    if os.length == fs.length && (os.zip fs).all fun p => argOk structs decls p.2 p.1 then some fs
    else none
  | none => none

/-- An operand that evaluates to a scalar: an immediate, or a variable declared at a value type. -/
def valueOp (decls : List (Nat × Ty)) : Operand → Bool
  | .var x => (decls.lookup x).any Ty.value
  | .imm _ _ => true

/-! ## The windows -/

/-- The leaf store of field `j` (of type `τ`, operand `o`) at `base`, through the new pointer `g`:
    `g.*τ = gep base 0.i64 j.i64; mstore g o τ`; `T` is the aggregate type `base` points to. -/
def storeStmts (T : Ty) (base : Operand) (j g : Nat) (τ : Ty) (o : Operand) : List HStmt :=
  [⟨[(g, .ptr τ)], .gep (.ptr T) base [.imm 64 0, .imm 64 j]⟩, ⟨[], .base (.mstore (.var g) o τ)⟩]

/-- The leaf load of field `j` of the slot: `g.*τ = gep slot 0.i64 j.i64; l.τ = mload g τ`. -/
def loadStmts (T : Ty) (slot j g l : Nat) (τ : Ty) : List HStmt :=
  [⟨[(g, .ptr τ)], .gep (.ptr T) (.var slot) [.imm 64 0, .imm 64 j]⟩, ⟨[(l, τ)], .base (.mload (.var g) τ)⟩]

/-- The statements the leaf stores of the fields `τs` with operands `os` from field `j` on, at the
    new pointers `gs`. -/
def storeAll (T : Ty) (base : Operand) : Nat → List Nat → List Ty → List Operand → List HStmt
  | j, g :: gs, τ :: τs, o :: os => storeStmts T base j g τ o ++ storeAll T base (j + 1) gs τs os
  | _, _, _, _ => []

/-- The output starts with the leaf stores of the fields `τs` (operands `os`) from field `j` on, at
    `base`: the new pointers they define, and the rest.  Read off, not guessed. -/
def storeWin (T : Ty) (base : Operand) :
    Nat → List Ty → List Operand → List HStmt → Option (List Nat × List HStmt)
  | _, [], [], rest => some ([], rest)
  | j, τ :: τs, o :: os, s₁ :: s₂ :: rest =>
    match s₁.dsts with
    | [(g, _)] =>
      if [s₁, s₂] = storeStmts T base j g τ o then
        (storeWin T base (j + 1) τs os rest).map fun r => (g :: r.1, r.2)
      else none
    | _ => none
  | _, _, _, _ => none

/-- The slots as the `alloca`s the output's entry block starts with. -/
def slotStmts (slots : List (Nat × Ty)) : List HStmt :=
  slots.map fun p => ⟨[(p.1, .ptr p.2)], .base (.alloca p.2)⟩

/-! ## The check -/

/-- A block's statements against the output's, with the map `m`: each input statement is, in the
    output, its image (`plainOk`), or an `agg.make` is nothing (no slot) or the leaf stores into
    its slot, an `extract_value` is the leaf load, an aggregate `mstore` is the leaf stores at its
    destination.  What the windows define. -/
def bodyOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × Ty × List Operand)) (m : LegMap) :
    List HStmt → List HStmt → Except String Found
  | [], [] => .ok .empty
  | [], _ :: _ => .error "statements differ"
  | s :: rest, body' =>
    match classify s with
    | .make a T args =>
      match D.lookup a with
      | none => .error "agg.make is not in the table"
      | some (T₀, os) =>
        if T₀ ≠ T ∨ args ≠ os.map AggArg.op then .error "agg.make is not in the table"
        else match makeOk structs decls T os with
          | none => .error "agg.make is not of the tier"
          | some fs =>
            match m.slotOf.lookup a with
            | none => bodyOk structs decls D m rest body'
            | some sl =>
              if m.slots.lookup sl ≠ some T then .error "the slot has another type"
              else match storeWin T (.var sl) 0 fs (os.map (renOp (S11a.renId m.ren))) body' with
                | none => .error "the stores of an agg.make differ"
                | some (gs, body'') =>
                  (bodyOk structs decls D m rest body'').map fun r =>
                    ⟨gs ++ r.geps, (a, sl) :: r.slotOf, r.ren⟩
    | .extract v τ a j =>
      match D.lookup a, m.slotOf.lookup a, body' with
      | some (T, os), some sl, s₁ :: s₂ :: rest' =>
        match s₁.dsts, s₂.dsts, makeOk structs decls T os with
        | [(g, _)], [(l, _)], some fs =>
          if fs[j]? = some τ ∧ m.slots.lookup sl = some T ∧ m.ren.lookup v = some l ∧
              [s₁, s₂] = loadStmts T sl j g l τ then
            (bodyOk structs decls D m rest rest').map fun r =>
              ⟨g :: r.geps, r.slotOf, (v, l) :: r.ren⟩
          else .error "an extract_value window differs"
        | _, _, _ => .error "an extract_value window differs"
      | _, _, _ => .error "extract_value of an aggregate that is not in a slot"
    | .store dst a T =>
      match D.lookup a with
      | none => .error "an aggregate mstore of a value that is not an agg.make"
      | some (T₀, os) =>
        if T₀ ≠ T then .error "the mstore's type is not the agg.make's"
        else if !valueOp decls dst then .error "the mstore's destination is not a value"
        else match makeOk structs decls T os with
          | none => .error "agg.make is not of the tier"
          | some fs =>
            match storeWin T (renOp (S11a.renId m.ren) dst) 0 fs
                (os.map (renOp (S11a.renId m.ren))) body' with
            | none => .error "the stores of an mstore differ"
            | some (gs, body'') =>
              (bodyOk structs decls D m rest body'').map fun r =>
                ⟨gs ++ r.geps, r.slotOf, r.ren⟩
    | .plain =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        if plainOk (S11a.renId m.ren) s s' then bodyOk structs decls D m rest rest'
        else .error "a statement differs"

/-- The blocks, one by one: the same id; the phis and terminator the input's renamed; the entry
    block starts with the slots; the statements (`bodyOk`).  What the windows define. -/
def blocksOk (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (D : List (Nat × Ty × List Operand)) (m : LegMap) :
    Bool → List HBlock → List HBlock → Except String Found
  | _, [], [] => .ok .empty
  | first, b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis.map (mapPhi (renOp (S11a.renId m.ren))) then .error "phis differ"
    else if !b.phis.all (fun φ => Ty.value φ.ty) then .error "an aggregate phi"
    else if b'.term ≠ b.term.mapOps (renOp (S11a.renId m.ren)) then .error "terminator differs"
    else if first && b'.body.take m.slots.length ≠ slotStmts m.slots then
      .error "the entry block does not start with the slots"
    else
      match bodyOk structs decls D m b.body (if first then b'.body.drop m.slots.length else b'.body) with
      | .error e => .error e
      | .ok r =>
        match blocksOk structs decls D m false bs bs' with
        | .error e => .error e
        | .ok r' => .ok ⟨r.geps ++ r'.geps, r.slotOf ++ r'.slotOf, r.ren ++ r'.ren⟩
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
    let D := aggTable f
    let decls := f.decls
    match blocksOk structs decls D m true f.blocks f'.blocks with
    | .error e => some e
    | .ok r =>
      let K := idSet f
      let K' := idSet f'
      if r.ren ≠ m.ren then some "the renaming is not that of the extract_value windows"
      else if r.slotOf ≠ m.slotOf then some "the slots are not those of the agg.make windows"
      else if !(m.slots.all fun p => (aggFields structs p.2).isSome) then
        some "a slot is not of an aggregate type of the tier"
      else if !Steps.distinct (D.map (·.1) ++ m.ren.map (·.1)) then
        some "an aggregate or an extract_value result is defined twice"
      else if !Steps.distinct (m.slots.map (·.1) ++ r.geps ++ m.ren.map (·.2)) then
        some "a new id is defined twice"
      else if !Steps.distinct (m.slotOf.map (·.2)) then some "two agg.make results share a slot"
      else if !(m.slots.map (·.1) ++ r.geps ++ m.ren.map (·.2)).all
          (fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !(D.map (·.1) ++ m.ren.map (·.1)).all (fun x => (K'.find? x).isNone) then
        some "a replaced id is named in the output"
      else none

/-! ## The map: reading it off a pair -/

/-- The slots: the statements `v.*T = alloca T` the output's entry block starts with, whose `v` is
    not an id of the input (the input's own `alloca`s follow them). -/
def slotPrefix (fids : List Nat) : List HStmt → List (Nat × Ty)
  | ⟨[(s, .ptr T)], .base (.alloca T')⟩ :: rest =>
    if T = T' && !fids.contains s then (s, T) :: slotPrefix fids rest else []
  | _ => []

/-- Read off a block's `(agg.make result, slot)` and `(extract_value result, load)` pairs, walking
    the input's statements against the output's as `bodyOk` does but taking each window's ids from
    the output.  With `strict` an `agg.make` has the slot of the stores that follow only if they
    are exactly its stores (the renaming `ren` known); without, any stores into a slot of its type
    do.  A guess: `bodyOk` checks it. -/
def walkBody (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × Ty × List Operand)) (strict : Bool)
    (ren : List (Nat × Nat)) : List HStmt → List HStmt → List (Nat × Nat) × List (Nat × Nat)
  | [], _ => ([], [])
  | s :: rest, body' =>
    match classify s with
    | .make a T args =>
      let slotted : Option Nat :=
        match body' with
        | ⟨_, .gep _ (.var sl) _⟩ :: ⟨[], .base (.mstore ..)⟩ :: _ =>
          if slots.lookup sl = some T then
            if strict then
              match D.lookup a with
              | some (_, os) =>
                match makeOk structs decls T os with
                | some fs =>
                  if (storeWin T (.var sl) 0 fs (os.map (renOp (S11a.renId ren))) body').isSome then
                    some sl else none
                | none => none
              | none => none
            else some sl
          else none
        | _ => none
      match slotted with
      | some sl =>
        let r := walkBody structs decls slots D strict ren rest (body'.drop (2 * args.length))
        ((a, sl) :: r.1, r.2)
      | none => walkBody structs decls slots D strict ren rest body'
    | .extract v _ _ _ =>
      match body' with
      | _ :: l :: rest' =>
        match l.dsts with
        | [(vl, _)] =>
          let r := walkBody structs decls slots D strict ren rest rest'
          (r.1, (v, vl) :: r.2)
        | _ => walkBody structs decls slots D strict ren rest rest'
      | _ => walkBody structs decls slots D strict ren rest body'
    | .store _ a _ =>
      walkBody structs decls slots D strict ren rest
        (body'.drop (2 * ((D.lookup a).map (·.2.length)).getD 0))
    | .plain => walkBody structs decls slots D strict ren rest (body'.drop 1)

def walkBlocks (structs : List (String × List Ty)) (decls : List (Nat × Ty))
    (slots : List (Nat × Ty)) (D : List (Nat × Ty × List Operand)) (strict : Bool)
    (ren : List (Nat × Nat)) : Bool → List HBlock → List HBlock → List (Nat × Nat) × List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    let r := walkBody structs decls slots D strict ren b.body
      (if first then b'.body.drop slots.length else b'.body)
    let r' := walkBlocks structs decls slots D strict ren false bs bs'
    (r.1 ++ r'.1, r.2 ++ r'.2)
  | _, _, _ => ([], [])

/-- The map of a pair: the slots at the top of the output's entry block; the renaming of the
    `extract_value` windows (the stores of an `agg.make` may be mistaken for a slot's before it is
    known); the slots of the `agg.make`s whose stores follow (exactly, if `strict`).  A guess. -/
def infer (structs : List (String × List Ty)) (f f' : HFunc) (strict : Bool) : Option LegMap :=
  match f'.blocks.head? with
  | none => none
  | some b0 =>
    let slots := slotPrefix f.ids b0.body
    let D := aggTable f
    let decls := f.decls
    let r₁ := walkBlocks structs decls slots D false [] true f.blocks f'.blocks
    let r₂ := walkBlocks structs decls slots D strict r₁.2 true f.blocks f'.blocks
    some ⟨slots, r₂.1, r₂.2⟩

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

/-- `f'` is `f` legalized (tier 1b), in the module whose struct types are `structs`. -/
def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  (whyFunc structs f f').isNone

/-! ## Sections and objects -/

/-- Each function of `pre`, as it stood before the legalization, is the function of its name in
    `S'`, or `S'`'s is its legalization. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.MemLeg
