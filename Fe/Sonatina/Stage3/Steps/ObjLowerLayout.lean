import Fe.Sonatina.H.Layout
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# The layout of a lowered enum (`s3/enumtier`, pass `obj_lower`, enum tier, step 1)

Sonatina's `obj_lower` (`transform/aggregate/enum_lowering.rs`) turns each enum into a struct of its tag
and the payload parts the variants share: every payload word has the type of every variant's leaf there
joined (`joinWords`: the first pointer, else `i256`), a part is the largest field, or child of a field,
whose leaves are the joined words it covers, and each variant's fields start at the payload's first word.
`payloadParts` is that algorithm as one pure fuel-bounded definition, `LoweredEnum` what the pass records of
it, and `tableOk` the relation between the struct table before the pass and after it: the enum entries
verbatim, one `__enum_lowered_E_n` struct per lowered enum whose fields are the tag and `payloadParts`, and
every other struct either lowered by `lowerTy` or left as it was (a dead struct).

The checker recomputes the layout and compares it with the table after the pass, so nothing here is trusted;
`scripts/EnumLayoutCount.lean` runs it on the enum declarations of a corpus.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-! ## Types -/

/-- The lowered struct each lowered enum becomes, by the enum's name. -/
abbrev EnumMap := List (String × String)

/-- The type the pass gives a type: `objref<T>` is `*T`, and an enum of `em` is its lowered struct. -/
def lowerTyE (em : EnumMap) : Ty → Ty
  | .objRef T => .ptr (lowerTyE em T)
  | .ptr T => .ptr (lowerTyE em T)
  | .array e n => .array (lowerTyE em e) n
  | .constRef T => .constRef (lowerTyE em T)
  | .enum e => match em.lookup e with
    | some L => .struct L
    | none => .enum e
  | .int n => .int n
  | .struct s => .struct s
  | .unit => .unit

/-- The words a type takes in EVM memory (`words`, `enum_lowering.rs`). -/
def wordsOf (structs : List (String × List Ty)) (ty : Ty) : Option Nat :=
  (H.sizeOf structs sizeFuel ty).map (· / 32)

/-- The single-word leaves of a type in EVM memory order (`word_leaves`): those of the fields or elements of an
    aggregate, a type of one word or more as itself, one of none as nothing. -/
def wordLeaves (structs : List (String × List Ty)) : Nat → Ty → Option (List Ty)
  | 0, _ => none
  | fuel + 1, ty =>
    match ty.fieldTys structs with
    | some cs => (cs.mapM (wordLeaves structs fuel)).map List.flatten
    | none => (wordsOf structs ty).map fun w => if w == 0 then [] else [ty]

/-- One word type that holds every single-word type in `tys`: the first pointer, else `i256` (`join_words`). -/
def joinWords (tys : List Ty) : Option Ty :=
  match tys.find? fun t => match t with | .ptr _ => true | _ => false with
  | some p => some p
  | none =>
    if !tys.isEmpty && tys.all fun t => match t with | .int _ => true | _ => false then some (.int 256)
    else none

/-- The leading fields that take no word, dropped. -/
def dropZeroHeads (structs : List (String × List Ty)) : List Ty → Option (List Ty)
  | [] => some []
  | ty :: rest =>
    match wordsOf structs ty with
    | none => none
    | some 0 => dropZeroHeads structs rest
    | some _ => some (ty :: rest)

/-- The first of the largest types whose leaves are the joined words from `word` on (`min_by_key(Reverse(words))`
    keeps the first minimum). -/
def bestPart (structs : List (String × List Ty)) (joined : List Ty) (word : Nat) (heads : List Ty) :
    Option Ty :=
  heads.foldl (init := none) fun best ty =>
    match wordLeaves structs sizeFuel ty with
    | some wl =>
      if !wl.isEmpty && wl.isPrefixOf (joined.drop word) then
        match best with
        | none => some ty
        | some b => if (wordsOf structs ty).getD 0 > (wordsOf structs b).getD 0 then some ty else best
      else best
    | none => best

/-- A variant's pending fields once a part covering the words up to `stop` is placed: the fields that lie within it
    are consumed, an aggregate that straddles its end is split into its children. -/
def consume (structs : List (String × List Ty)) (stop : Nat) : Nat → Nat → List Ty → Option (List Ty)
  | 0, _, _ => none
  | fuel + 1, pos, fields =>
    if pos < stop then
      match fields with
      | [] => some []
      | ty :: rest =>
        match wordsOf structs ty with
        | none => none
        | some size =>
          if pos + size ≤ stop then consume structs stop fuel (pos + size) rest
          else match ty.fieldTys structs with
            | some cs => consume structs stop fuel pos (cs ++ rest)
            | none => none
    else some fields

/-- Each variant's head split into its children, if it has any (`children`): the fields and whether any was split. -/
def splitHeads (structs : List (String × List Ty)) (pending : List (List Ty)) : List (List Ty) × Bool :=
  pending.foldr (init := ([], false)) fun fields (acc, any) =>
    match fields with
    | ty :: rest =>
      match ty.fieldTys structs with
      | some cs => ((cs ++ rest) :: acc, true)
      | none => (fields :: acc, any)
    | [] => (fields :: acc, any)

/-- The parts, from payload word `word` on, of the variants' pending fields. -/
def payloadLoop (structs : List (String × List Ty)) (joined : List Ty) (width : Nat) :
    Nat → Nat → List (List Ty) → List (Nat × Ty) → Option (List (Nat × Ty))
  | 0, _, _, _ => none
  | fuel + 1, word, pending, acc =>
    if word < width then
      match pending.mapM (dropZeroHeads structs) with
      | none => none
      | some pending =>
        match bestPart structs joined word (pending.filterMap List.head?) with
        | none =>
          let (split, any) := splitHeads structs pending
          if any then payloadLoop structs joined width fuel word split acc
          else match joined[word]? with
            | some j => payloadLoop structs joined width fuel (word + 1) (pending.map List.tail) (acc ++ [(word, j)])
            | none => none
        | some part =>
          match wordsOf structs part with
          | none => none
          | some w =>
            match pending.mapM (consume structs (word + w) sizeFuel word) with
            | none => none
            | some pending' => payloadLoop structs joined width fuel (word + w) pending' (acc ++ [(word, part)])
    else some acc

/-- The parts the variants' fields (lowered) share (`payload_parts`): each part's first word and type. -/
def payloadParts (structs : List (String × List Ty)) (variants : List (List Ty)) : Option (List (Nat × Ty)) := do
  let leaves ← variants.mapM fun fs => (fs.mapM (wordLeaves structs sizeFuel)).map List.flatten
  let width := (leaves.map List.length).foldl max 0
  let joined ← (List.range width).mapM fun w => joinWords (leaves.filterMap (·[w]?))
  payloadLoop structs joined width (width * (sizeFuel + 2) + 1) 0 variants []

/-- What the pass records of a lowered enum. -/
structure LoweredEnum where
  enumName : String
  loweredName : String
  tagBits : Nat
  /-- The payload parts after the tag: each one's first word and type (field `i + 1` of the lowered struct). -/
  parts : List (Nat × Ty)
  /-- Each variant's fields: their first words and lowered types. -/
  fields : List (List (Nat × Ty))
  deriving Repr, BEq

/-- The first words of a variant's fields, from word 0. -/
def fieldWords (structs : List (String × List Ty)) (fields : List Ty) : Option (List (Nat × Ty)) := do
  let r ← fields.foldlM (init := ((0 : Nat), ([] : List (Nat × Ty)))) fun (word, acc) ty => do
    let w ← wordsOf structs ty
    return (word + w, acc ++ [(word, ty)])
  return r.2

/-- The path from the lowered struct to the node of type `ty` at payload `word`, or else to the word's leaf, with each
    step's index and type (`LoweredEnum::path`). -/
def LoweredEnum.path (structs : List (String × List Ty)) (le : LoweredEnum) (word : Nat) (ty : Ty) :
    Option (List (Nat × Ty)) :=
  let part := (le.parts.filter fun p => p.1 ≤ word).length
  match part, le.parts[part - 1]? with
  | 0, _ => none
  | _, none => none
  | part, some (start, node) =>
    let rec go : Nat → Nat → Ty → List (Nat × Ty) → Option (List (Nat × Ty))
      | 0, _, _, _ => none
      | fuel + 1, pos, node, path =>
        if pos == word && node == ty then some path
        else match node.fieldTys structs with
          | none => some path
          | some cs =>
            let rec pick : Nat → Nat → List Ty → Option (Nat × Nat × Ty)
              | _, _, [] => none
              | i, pos, c :: cs =>
                match wordsOf structs c with
                | none => none
                | some w => if word < pos + w then some (i, pos, c) else pick (i + 1) (pos + w) cs
            match pick 0 pos cs with
            | none => none
            | some (i, pos', c) => go fuel pos' c (path ++ [(i, c)])
    go (sizeFuel + 2) start node [(part, node)]

/-! ## The struct table before and after the pass -/

/-- The names of the enums a table declares. -/
def enumNames (structs : List (String × List Ty)) : List String :=
  structs.filterMap fun (n, _) => (enumEntry structs n).map fun _ => n

/-- The table entries that declare the enum `E`: the enum, its names and its variants. -/
def enumEntryNames (structs : List (String × List Ty)) (E : String) : List String :=
  match enumEntry structs E with
  | some (_, vs) => E :: namesEntry E :: (List.range vs.length).map (variantName E)
  | none => []

def isEnumTableEntry (structs : List (String × List Ty)) (n : String) : Bool :=
  (enumNames structs).any fun E => (enumEntryNames structs E).contains n

/-- The digits of a name's end after a lowered enum's prefix: the lowered struct of `E` is
    `__enum_lowered_E_<n>`. -/
def isLoweredName (E L : String) : Bool :=
  let pre := ("__enum_lowered_" ++ E ++ "_").toUTF8.toList
  let bs := L.toUTF8.toList
  pre.isPrefixOf bs &&
    let rest := bs.drop pre.length
    !rest.isEmpty && rest.all fun b => 48 ≤ b && b ≤ 57

/-- The enums of `S` the struct table `S'` lowers, each with its lowered struct: the structs `S'` adds. -/
def enumMapOf (structs structs' : List (String × List Ty)) : Except String EnumMap := do
  let added := structs'.filter fun (n, _) => (structs.lookup n).isNone
  added.mapM fun (L, _) =>
    match (enumNames structs).filter (isLoweredName · L) with
    | [E] => .ok (E, L)
    | _ => .error s!"the struct {L} is no lowered enum"

/-- A type all of whose single-word leaves, through the struct table, are `i256` or pointers: the type of a part of a
    lowered enum.  A typed load of one cannot hit a narrow word (`State.load` at `i256` and at a pointer is `none` only on
    poison and on fragments of a pointer that does not fit). -/
def wordType (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int 256 | _, .ptr _ => true
  | 0, _ => false
  | fuel + 1, ty =>
    match ty.fieldTys structs with
    | some cs => cs.all (wordType structs fuel)
    | none => false

/-- The struct `n` with fields `fs` before the pass: nothing if it is an enum's entry or lowered by `lowerTyE`, itself if
    the pass leaves it as it was (a dead struct).  An error for a struct the pass drops or changes in another way. -/
def deadHead (structs structs' : List (String × List Ty)) (em : EnumMap) (n : String) (fs : List Ty) :
    Except String (List String) :=
  if isEnumTableEntry structs n then pure []
  else match structs'.lookup n with
    | none => throw s!"the struct {n} is dropped"
    | some fs' =>
      if fs' == fs.map (lowerTyE em) then pure []
      else if fs' == fs then pure [n]
      else throw s!"the struct {n} is neither lowered nor left"

/-- The dead structs of a table. -/
def deadOf (structs structs' : List (String × List Ty)) (em : EnumMap) : List (String × List Ty) →
    Except String (List String)
  | [] => .ok []
  | (n, fs) :: rest => do
    let here ← deadHead structs structs' em n fs
    let rest ← deadOf structs structs' em rest
    return here ++ rest

/-- Every part of a payload type, down to its leaves, takes a word: no zero-size aggregate among its fields or their
    children.  (`readWordF` of a field with no word is a `zero.T`, which a load of the lowered struct does not give.) -/
def allWords (structs : List (String × List Ty)) : Nat → Ty → Bool
  | 0, ty =>
    match wordsOf structs ty with
    | some w => decide (0 < w) && (ty.fieldTys structs).isNone
    | none => false
  | fuel + 1, ty =>
    match wordsOf structs ty with
    | some w =>
      decide (0 < w) &&
        match ty.fieldTys structs with
        | none => true
        | some cs => cs.all (allWords structs fuel)
    | none => false

/-- The parts start where the previous ones end (part `i` starts at the total words of the parts before it), and each has a
    word. -/
def partsCumulative (structs : List (String × List Ty)) : Nat → List (Nat × Ty) → Bool
  | _, [] => true
  | pos, (w, ty) :: rest =>
    w == pos && match wordsOf structs ty with
      | some n => 0 < n && partsCumulative structs (pos + n) rest
      | none => false

/-- The lowered struct has a size wherever the enum has one, at every fuel, and the same: the lowered type nests no
    deeper than the enum. -/
def sizeAtEveryFuel (structs structs' : List (String × List Ty)) (E L : String) : Bool :=
  (List.range (sizeFuel + 1)).all fun f =>
    match H.sizeOf structs f (.enum E) with
    | none => true
    | some a => H.sizeOf structs' f (.struct L) == some a

/-- Helper for `writePathsList` that is structurally recursive on the child list, keeping
    `writePaths` structurally recursive on `fuel` so `decide +kernel` can reduce it. -/
def writePathsGo (structs : List (String × List Ty)) (go : Nat → Ty → Option (List (List Nat))) :
    Nat → List Ty → Option (List (List Nat))
  | _, [] => some []
  | word, child :: cs => do
    let ps ← go word child
    let cw ← wordsOf structs child
    let rest ← writePathsGo structs go (word + cw) cs
    return ps ++ rest

/-- The index paths of the nodes `writeWordF` (`ObjLowerGen`) sets for a value of type `ty` at payload `word`, with `fuel` for
    the nesting of `ty`: the path of the node of type `ty` or of the leaf, and the children's if `ty` is cast to a node
    of its words. -/
def writePaths (structs : List (String × List Ty)) (le : LoweredEnum) : Nat → Nat → Ty → Option (List (List Nat))
  | 0, _, _ => none
  | fuel + 1, word, ty => do
    let w ← wordsOf structs ty
    if w == 0 then return []
    let path ← le.path structs word ty
    let (_, nodeTy) ← path.getLast?
    if nodeTy == ty then return [path.map (·.1)]
    else match ty.fieldTys structs with
      | none => return [path.map (·.1)]
      | some children => writePathsGo structs (writePaths structs le fuel) word children

/-- The paths written for the children of a type, from the word `word`, one child after the other. -/
def writePathsList (structs : List (String × List Ty)) (le : LoweredEnum) (fuel : Nat) :
    Nat → List Ty → Option (List (List Nat))
  | _, [] => some []
  | word, child :: cs => do
    let ps ← writePaths structs le fuel word child
    let cw ← wordsOf structs child
    let rest ← writePathsList structs le fuel (word + cw) cs
    return ps ++ rest

/-- `writePathsGo` instantiated with `writePaths` equals `writePathsList`. -/
@[simp] theorem writePathsGo_eq_list (structs : List (String × List Ty)) (le : LoweredEnum) (fuel : Nat) :
    ∀ word cs, writePathsGo structs (writePaths structs le fuel) word cs = writePathsList structs le fuel word cs
  | _, [] => rfl
  | word, child :: cs => by
    simp only [writePathsGo, writePathsList]
    cases writePaths structs le fuel word child <;> simp
    cases wordsOf structs child <;> simp [writePathsGo_eq_list]

/-- The nodes written for the fields of each variant are none an ancestor of another (distinct fields have distinct
    words, so a node holds the words of one): the index paths `writePaths` lists are pairwise not prefixes of one
    another.  A write to a node leaves the others as they were. -/
def fieldPathsOk (structs : List (String × List Ty)) (le : LoweredEnum) : Bool :=
  le.fields.all fun fs =>
    match fs.mapM fun (w, t) => writePaths structs le sizeFuel w t with
    | none => false
    | some pss => decide (pss.flatten.Pairwise fun p q => ¬ p <+: q ∧ ¬ q <+: p)

/-- The layout of the lowered enum `E`, whose lowered struct is `L`, in the table `structs'` after the pass. -/
def leOf (structs structs' : List (String × List Ty)) (em : EnumMap) (p : String × String) :
    Except String LoweredEnum :=
  match enumVariants structs p.1 with
  | none => .error s!"the enum {p.1} has no variants"
  | some vs =>
    if vs.isEmpty then .error s!"the enum {p.1} has no variants"
    else if !vs.all (·.all (Ty.vType structs sizeFuel)) then .error s!"the enum {p.1} has a field that is no value"
    else match payloadParts structs' (vs.map (·.map (lowerTyE em))) with
      | none => .error s!"the enum {p.1} has no layout"
      | some parts =>
        if !(structs'.lookup p.2 == some (.int (tagBits vs.length) :: parts.map (·.2))) then
          .error s!"the struct {p.2} is not the layout of {p.1}"
        else if !parts.all (fun q => wordType structs' sizeFuel q.2) then
          .error s!"the struct {p.2} has a part with a narrow word"
        else if !(vs.map (·.map (lowerTyE em))).all (·.all fun F =>
            wordsOf structs' F == some 0 || allWords structs' (sizeFuel - 1) F) then
          .error s!"the enum {p.1} has a field with a part that has no word"
        else if !partsCumulative structs' 0 parts then .error s!"the parts of the struct {p.2} do not follow each other"
        else if !sizeAtEveryFuel structs structs' p.1 p.2 then
          .error s!"the struct {p.2} nests deeper than the enum {p.1}"
        else match H.sizeOf structs sizeFuel (.enum p.1), H.sizeOf structs' sizeFuel (.struct p.2) with
          | some a, some b =>
            if a != b then .error s!"the struct {p.2} is not the size of {p.1}"
            else match (vs.map (·.map (lowerTyE em))).mapM (fieldWords structs') with
              | none => .error s!"the enum {p.1} has no field words"
              | some fields =>
                if !fieldPathsOk structs' ⟨p.1, p.2, tagBits vs.length, parts, fields⟩ then
                  .error s!"the enum {p.1} has two fields whose payload paths overlap"
                else .ok ⟨p.1, p.2, tagBits vs.length, parts, fields⟩
          | _, _ => .error s!"the struct {p.2} is not the size of {p.1}"

/-- Why the table after the pass is not the table before it with its enums lowered: the map from enums to their
    lowered structs, the structs the pass leaves as they were while they name a lowered type (dead structs), and the
    layouts. -/
def tableOk (structs structs' : List (String × List Ty)) :
    Except String (EnumMap × List String × List LoweredEnum) :=
  if !(nodupN (structs.map (·.1)) && nodupN (structs'.map (·.1))) then .error "a struct table declares a name twice"
  else match enumMapOf structs structs' with
  | .error e => .error e
  | .ok em =>
    if !nodupN (em.map (·.1)) then .error "an enum is lowered twice"
    -- the enum entries are verbatim, and no struct the pass adds is or names an enum
    else match structs.find? (fun (n, fs) => isEnumTableEntry structs n && !(structs'.lookup n == some fs)) with
    | some (n, _) => .error s!"the enum entry {n} changes"
    | none =>
      match structs'.find? (fun (n, _) => (structs.lookup n).isNone && !(em.any (·.2 == n))) with
      | some (n, _) => .error s!"the pass adds the struct {n}"
      | none =>
        -- the other structs are lowered, or left; the lowered enums
        match deadOf structs structs' em structs with
        | .error e => .error e
        | .ok dead =>
          match em.mapM (leOf structs structs' em) with
          | .error e => .error e
          | .ok les => .ok (em, dead, les)

end Fe.Sonatina.Stage3.Place.ObjLower
