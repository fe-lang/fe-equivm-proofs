import Fe.Sonatina.Stage3.Steps.ObjLowerLayout
import Fe.Sonatina.H.StepSyntax

/-!
# The statements `obj_lower` emits for an enum instruction (`s3/enumtier`, the generators)

`enum_lowering.rs` lowers each enum instruction to a short run of statements: the fields' words extracted or cast
(`write_word_value`, `read_word_value`), the lowered value built from its parts (`Part.build`), a pointer to a field
(`field_ptr`, `part_ptr`), and a store of the tag.  Here each is a generator in `GM`: it takes the ids the output gives
the statements' results from a supply, in the order the statements are emitted, and returns the statements.  The checker
(`ObjLower`, enum tier) runs a generator on the ids of the output's results and checks that the statements it emits are
the output's.

The windows read only the layout (`LoweredEnum`) and the table after the pass; the only type a generator needs of an
operand is the lowered type of the field, which the layout holds.  A field with no word is skipped or, where a value is
due, refused; a `zero.T` payload that would need a cast or an extraction is refused.  Every recursion through a type is
bounded by a fuel (`sizeFuel`), so each generator is a total function.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The generator's state: the supply of ids, and the statements emitted so far. -/
abbrev GM := StateT (List Nat × List HStmt) (Except String)

/-- The next id of the supply, for the result of the statement about to be emitted. -/
def GM.fresh : GM Nat := fun (zs, out) =>
  match zs with
  | [] => .error "the output has too few results"
  | z :: zs => .ok (z, (zs, out))

/-- Emit a statement. -/
def GM.emit (s : HStmt) : GM Unit := fun (zs, out) => .ok ((), (zs, out ++ [s]))

/-- Continue with the result of a computation that can fail. -/
def GM.lift {α : Type} (e : Except String α) : GM α := fun s => (e.map fun a => (a, s))

/-- Run a generator on a supply: its result, the statements and the supply left. -/
def GM.run {α : Type} (g : GM α) (zs : List Nat) : Except String (α × List HStmt × List Nat) :=
  match g (zs, []) with
  | .ok (a, (zs', out)) => .ok (a, out, zs')
  | .error e => .error e

/-- A statement with one result of type `ty`, its id from the supply. -/
def GM.emit1 (ty : Ty) (inst : HInst) : GM Operand := do
  let z ← GM.fresh
  GM.emit ⟨[(z, ty)], inst⟩
  return .var z

/-- `extract_value src index`, of type `ty`. -/
def extractG (src : Operand) (index : Nat) (ty : Ty) : GM Operand := GM.emit1 ty (.extractConst src index)

/-- Convert a single-word value of type `fromTy` to the word type `toTy` (`cast_word`). -/
def castWordG (value : Operand) (fromTy toTy : Ty) : GM Operand :=
  if fromTy == toTy then pure value
  else match fromTy, toTy with
    | .ptr _, .ptr _ => GM.emit1 toTy (.base (.cast .bitcast value toTy))
    | .ptr _, .int _ => GM.emit1 toTy (.base (.cast .ptrToInt value toTy))
    | .int _, .ptr _ => GM.emit1 toTy (.base (.cast .intToPtr value toTy))
    | .int a, .int b =>
      if a < b then GM.emit1 toTy (.base (.cast .zext value toTy)) else GM.emit1 toTy (.truncNuw value toTy)
    | _, _ => throw "a word that is neither an integer nor a pointer"

/-- An enum value under construction (`Part`): a node is unset, a value, or the fields of an aggregate. -/
inductive Part where
  | unset
  | value (o : Operand)
  | fields (l : List Part)
  deriving Inhabited

/-- Set the node at `path` below this one, of type `ty`, to `value` (`Part::set`): an aggregate node is made of unset
    children first; a node written twice is an error. -/
def Part.set (structs' : List (String × List Ty)) : Part → Ty → List (Nat × Ty) → Operand → Except String Part
  | _, _, [], v => .ok (.value v)
  | p, ty, (index, cty) :: rest, v => do
    let fs ← match p with
      | .fields fs => pure fs
      | .unset =>
        match ty.fieldTys structs' with
        | some cs => pure (cs.map fun _ => Part.unset)
        | none => throw "a payload word under a type with no fields"
      | .value _ => throw "an enum payload word is written twice"
    let some child := fs[index]? | throw "a path past the fields"
    let child' ← child.set structs' cty rest v
    return .fields (fs.set index child')

/-- The zero an unset node of type `ty` stands for: `0.iN`, or `zero.T` of a struct or an array (`make_zero_const`). -/
def Part.zeroArg : Ty → Except String AggArg
  | .int w => .ok (.op (.imm w 0))
  | .struct n => .ok (.zero (.struct n))
  | .array e n => .ok (.zero (.array e n))
  | _ => .error "an unset payload part of a type with no zero operand"

mutual
/-- The value of type `ty` a node holds, built by `agg.make` statements, children first (`Part::build`). -/
def Part.build (structs' : List (String × List Ty)) : Part → Ty → GM AggArg
  | .unset, ty => GM.lift (Part.zeroArg ty)
  | .value o, _ => pure (.op o)
  | .fields fs, ty => do
    let some tys := ty.fieldTys structs' | throw "a part with fields under a type with none"
    let args ← Part.buildList structs' fs tys
    let o ← GM.emit1 ty (.aggMake ty args)
    return .op o

/-- The values of the children of an aggregate node, in order. -/
def Part.buildList (structs' : List (String × List Ty)) : List Part → List Ty → GM (List AggArg)
  | [], [] => pure []
  | f :: fs, t :: ts => do
    let a ← Part.build structs' f t
    let as ← Part.buildList structs' fs ts
    return a :: as
  | _, _ => throw "a part with other fields than its type"
end

section gen

variable (structs' : List (String × List Ty)) (le : LoweredEnum)

/-- Write `value` of type `ty` at payload word `word` into `dest` (`write_word_value`), with `fuel` for the nesting of
    `ty`. -/
def writeWordF : Nat → Part → Nat → Ty → AggArg → GM Part
  | 0, _, _, _, _ => throw "a payload type nested deeper than the fuel"
  | fuel + 1, dest, word, ty, value => do
    let some w := wordsOf structs' ty | throw "a field with no layout"
    if w == 0 then return dest
    let some v := value.operand? | throw "a zero payload"
    let some path := le.path structs' word ty | throw "a payload word with no part"
    let some (_, nodeTy) := path.getLast? | throw "an empty path"
    let L := Ty.struct le.loweredName
    if nodeTy == ty then GM.lift (dest.set structs' L path v)
    else match ty.fieldTys structs' with
      | none =>
        let v' ← castWordG v ty nodeTy
        GM.lift (dest.set structs' L path v')
      | some children =>
        let (dest, _) ← children.zipIdx.foldlM (init := (dest, word)) fun (dest, at_) (child, index) => do
          let cv ← extractG v index child
          let dest ← writeWordF fuel dest at_ child (.op cv)
          let some cw := wordsOf structs' child | throw "a child with no layout"
          return (dest, at_ + cw)
        return dest

def writeWordG (dest : Part) (word : Nat) (ty : Ty) (value : AggArg) : GM Part :=
  writeWordF structs' le sizeFuel dest word ty value

/-- The value of type `ty` at payload `word` of the enum value `src` (`read_word_value`), with `fuel` for the nesting of
    `ty`. -/
def readWordF (src : Operand) : Nat → Nat → Ty → GM AggArg
  | 0, _, _ => throw "a payload type nested deeper than the fuel"
  | fuel + 1, word, ty => do
    let some w := wordsOf structs' ty | throw "a field with no layout"
    if w == 0 then return .zero ty
    let some path := le.path structs' word ty | throw "a payload word with no part"
    let some (_, nodeTy) := path.getLast? | throw "an empty path"
    if nodeTy == ty then return .op (← path.foldlM (fun v (i, t) => extractG v i t) src)
    else match ty.fieldTys structs' with
      | none =>
        let leaf ← path.foldlM (fun v (i, t) => extractG v i t) src
        return .op (← castWordG leaf nodeTy ty)
      | some children =>
        let (vals, _) ← children.foldlM (init := (([] : List AggArg), word)) fun (vals, at_) child => do
          let a ← readWordF src fuel at_ child
          let some cw := wordsOf structs' child | throw "a child with no layout"
          return (vals ++ [a], at_ + cw)
        return .op (← GM.emit1 ty (.aggMake ty vals))

def readWordG (src : Operand) (word : Nat) (ty : Ty) : GM AggArg :=
  readWordF structs' le src sizeFuel word ty

/-- A pointer to the field of type `ty` at payload `word` of the enum at `base` (`field_ptr`). -/
def fieldPtrG (base : Operand) (word : Nat) (ty : Ty) : GM Operand := do
  let some w := wordsOf structs' ty | throw "a field with no layout"
  if w == 0 then GM.emit1 (.ptr ty) (.base (.cast .bitcast base (.ptr ty)))
  else
    let some path := le.path structs' word ty | throw "a payload word with no part"
    let some (_, nodeTy) := path.getLast? | throw "an empty path"
    let ptr ← GM.emit1 (.ptr nodeTy)
      (.gep (.ptr (.struct le.loweredName)) base (.imm 64 0 :: path.map fun (i, _) => .imm 64 i))
    if nodeTy == ty then return ptr else GM.emit1 (.ptr ty) (.base (.cast .bitcast ptr (.ptr ty)))

/-- A pointer to part `0` (the tag) of the enum at `base` (`part_ptr`). -/
def tagPtrG (base : Operand) : GM Operand :=
  GM.emit1 (.ptr (.int le.tagBits)) (.gep (.ptr (.struct le.loweredName)) base [.imm 64 0, .imm 64 0])

/-- The store of the tag of variant `variant` (`store_tag`). -/
def storeTagG (base : Operand) (variant : Nat) : GM Unit := do
  let p ← tagPtrG le base
  GM.emit ⟨[], .base (.mstore p (.imm le.tagBits variant) (.int le.tagBits))⟩

/-- `enum.make` unfolded: the lowered value (`enum.make` in `lower_enum_inst`). -/
def enumMakeG (variant : Nat) (args : List AggArg) : GM Operand := do
  let some fs := le.fields[variant]? | throw "a variant with no fields"
  unless fs.length == args.length do throw "the arguments are not the variant's fields"
  let L := Ty.struct le.loweredName
  let root ← GM.lift (Part.unset.set structs' L [(0, .int le.tagBits)] (.imm le.tagBits variant))
  let dest ← (fs.zip args).foldlM (init := root) fun dest ((word, ty), a) =>
    writeWordG structs' le dest word ty a
  match ← dest.build structs' L with
  | .op o => return o
  | .zero _ => throw "an enum value that is no value"

/-- `enum.extract v #V k`. -/
def enumExtractG (src : Operand) (variant idx : Nat) : GM Operand := do
  let some (word, ty) := (le.fields[variant]?).bind (·[idx]?) | throw "a field out of the variant"
  match ← readWordG structs' le src word ty with
  | .op o => return o
  | .zero _ => throw "a field with no word"

/-- `enum.proj o #V k`. -/
def enumProjG (obj : Operand) (variant idx : Nat) : GM Operand := do
  let some (word, ty) := (le.fields[variant]?).bind (·[idx]?) | throw "a field out of the variant"
  fieldPtrG structs' le obj word ty

/-- `enum.tag v`. -/
def enumTagG (src : Operand) : GM Operand := extractG src 0 (.int le.tagBits)

/-- `enum.is_variant v #V`. -/
def enumIsVariantG (src : Operand) (variant : Nat) : GM Operand := do
  let t ← extractG src 0 (.int le.tagBits)
  GM.emit1 (.int 1) (.base (.cmp .eq t (.imm le.tagBits variant)))

/-- `enum.get_tag o`. -/
def enumGetTagG (obj : Operand) : GM Operand := do
  let p ← tagPtrG le obj
  GM.emit1 (.int le.tagBits) (.base (.mload p (.int le.tagBits)))

/-- The folded store `enum.make @E #V a₀ …; obj.store o v`: the fields' stores, then the tag's (`enum.write_variant`).
    A field with no word is not stored. -/
def enumWriteG (obj : Operand) (variant : Nat) (args : List AggArg) : GM Unit := do
  let some fs := le.fields[variant]? | throw "a variant with no fields"
  unless fs.length == args.length do throw "the arguments are not the variant's fields"
  let _ ← (fs.zip args).foldlM (init := ()) fun _ ((word, ty), a) => do
    let some w := wordsOf structs' ty | throw "a field with no layout"
    if w != 0 then
      let some v := a.operand? | throw "a zero payload"
      let p ← fieldPtrG structs' le obj word ty
      GM.emit ⟨[], .base (.mstore p v ty)⟩
  storeTagG le obj variant

end gen

end Fe.Sonatina.Stage3.Place.ObjLower
