import Fe.Sonatina.H.Skel

/-!
# Lightweight H values, type layout, constant data paths, RPO, and static ref inference

Pure executable definitions extracted from `H/Value.lean`, `H/Memory.lean`, `H/Inst.lean`,
`Cfg/RangeHint.lean`, and `Cfg/StaticRef.lean` with no dependency on `Interp`, `EVMLean`, or
`Mathlib`.
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

deriving instance DecidableEq for HInst
deriving instance DecidableEq for HTerm
deriving instance DecidableEq for HStmt
deriving instance DecidableEq for HBlock
deriving instance DecidableEq for HFunc
deriving instance DecidableEq for HModule
deriving instance DecidableEq for HSection
deriving instance DecidableEq for Object

deriving instance ReflBEq, LawfulBEq for DivOvfOp
deriving instance ReflBEq, LawfulBEq for HInst
deriving instance ReflBEq, LawfulBEq for HTerm
deriving instance ReflBEq, LawfulBEq for HStmt
deriving instance ReflBEq, LawfulBEq for HBlock
deriving instance ReflBEq, LawfulBEq for HFunc

/-- A request rounded up to whole words, in the naturals. -/
def align32 (n : Nat) : Nat := (n + 31) / 32 * 32

/-- A value of H (§3.2). -/
inductive Val where
  | int (bits value : Nat)
  | ptr (b off : Nat)
  | agg (fields : List Val)
  | cref (ty : Ty) (global : String) (path : List Nat)
  deriving Repr, Inhabited

mutual
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .int b₁ v₁, .int b₂ v₂ =>
    if h : b₁ = b₂ ∧ v₁ = v₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))
  | .ptr b₁ o₁, .ptr b₂ o₂ =>
    if h : b₁ = b₂ ∧ o₁ = o₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))
  | .agg as, .agg bs =>
    match Val.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (Val.agg.inj e))
  | .cref t₁ g₁ p₁, .cref t₂ g₂ p₂ =>
    if h : t₁ = t₂ ∧ g₁ = g₂ ∧ p₁ = p₂ then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl⟩))
  | .int .., .ptr .. | .int .., .agg _ | .ptr .., .int .. | .ptr .., .agg _
  | .agg _, .int .. | .agg _, .ptr .. | .int .., .cref .. | .ptr .., .cref ..
  | .agg _, .cref .. | .cref .., .int .. | .cref .., .ptr .. | .cref .., .agg _ =>
    isFalse (fun e => Val.noConfusion e)

def Val.decEqList : (as bs : List Val) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    match Val.decEq a b with
    | isTrue h =>
      match Val.decEqList as bs with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
end

instance : DecidableEq Val := Val.decEq

/-- The value is an integer or a pointer, not an aggregate or a constant reference.  Every
    instruction that computes on words (the scalar instructions and the terminators that read an
    operand's word) is stuck on an aggregate or a constant reference operand: this is its guard, not
    `Val.bits`, which neither has any use for. -/
def Val.isScalar : Val → Bool
  | .agg _ | .cref .. => false
  | _ => true

/-- The value is a pointer: an address word with an allocation origin (`trunc_nuw` of one to a
    narrow type is `ub`). -/
def Val.isPtr : Val → Bool
  | .ptr _ _ => true
  | _ => false

/-- The word a value denotes, given each block's address word: an integer's value, and a
    pointer's `(addr b + o) mod 2 ^ 256` (§3.2).  An aggregate has none (no instruction asks). -/
def Val.word (addr : Nat → Nat) : Val → Nat
  | .int _ v => v
  | .ptr b o => (addr b + o) % 2 ^ 256
  | .agg _ | .cref .. => 0

/-- The bits a value has as an operand: an integer's width; a pointer is a word (§3.2).  An
    aggregate has none. -/
def Val.bits : Val → Nat
  | .int bits _ => bits
  | .ptr _ _ => 256
  | .agg _ | .cref .. => 0

/-- The integer widths of Sonatina's types. -/
def widths : List Nat := [1, 8, 16, 32, 64, 128, 256]

/-- An integer of a Sonatina width, or a pointer: the value types of the machine IR (the scalar
    types `wfH` admits).  Whether a value is of such a type depends on its width only
    (`Ty.bits`): an `iN` has width `N`, a pointer 256 (`Val.fits`).  An `objref<T>` is not one
    (`Ty.hType` has it). -/
def Ty.value : Ty → Bool
  | .int n => widths.contains n
  | .ptr _ => true
  | _ => false

/-- An object reference type (`objref<T>`). -/
def Ty.isObjRef : Ty → Bool
  | .objRef _ => true
  | _ => false

/-- The value is one of type `ty`: an `iN` of width `N`, in range; at a pointer or object reference
    type a pointer or a 256-bit integer; at `i256` a pointer too (§3.2: a pointer stands at pointer,
    `objref` and `i256` types).  No value of this dialect has another type. -/
def Val.fits : Val → Ty → Bool
  | .int bits v, .int n => bits == n && decide (v < 2 ^ n)
  | .int bits v, .ptr _ | .int bits v, .objRef _ => bits == 256 && decide (v < 2 ^ 256)
  | .ptr _ o, .int n => n == 256 && decide (o < 2 ^ 256)
  | .ptr _ o, .ptr _ | .ptr _ o, .objRef _ => decide (o < 2 ^ 256)
  | _, _ => false

/-- The name of the struct that declares the fields of variant `i` of the enum `name`. -/
def variantName (name : String) (i : Nat) : String := s!"{name}#{i}"

/-- The bits of the tags of an enum of `n` variants: Sonatina's `EnumData::tag_ty`, the narrowest
    integer that holds the largest index (`i1` for at most two variants). -/
def tagBits (n : Nat) : Nat :=
  if n ≤ 2 then 1 else if n ≤ 2 ^ 8 then 8 else if n ≤ 2 ^ 16 then 16 else if n ≤ 2 ^ 32 then 32
  else if n ≤ 2 ^ 64 then 64 else 256

/-- The entry that lists the names of the variants of the enum `name`, as `.struct` types of those
    names: the text names a variant (`#some`), which the instructions of H index. -/
def namesEntry (name : String) : String := s!"{name}#names"

/-- The struct table entries that declare the enum `name` whose variants are named and have the
    fields `vs`: the enum, the names of its variants, and one entry for each variant.  **This and
    `enumEntry` are the only places that know how an enum sits in the table** (the struct table's
    type is what 415 statements of the proofs mention, so an enum is carried in it): the enum is the
    entry `(name, [.int tagBits, .struct "name#0", .struct "name#1", …])`, its names the entry
    `("name#names", [.struct "first", …])` and its variant `i` the entry `("name#i", fields)`.  `#` is no character of a name of the text, so no struct of the text is
    named like a variant.  `Ty.enum name` is the type of its values, and an enum tag is the integer
    `enumtag(@name)` reads as (`H/Parse.lean`, `normTags`), as it is after Sonatina's
    `EnumTagLower`. -/
def enumDecl (name : String) (vs : List (String × List Ty)) : List (String × List Ty) :=
  (name, .int (tagBits vs.length) :: (List.range vs.length).map fun i => .struct (variantName name i)) ::
    (namesEntry name, vs.map fun (v, _) => .struct v) ::
    vs.zipIdx.map fun ((_, tys), i) => (variantName name i, tys)

/-- The bits of the tags of the enum `name` and its variants (each as the struct type of its
    fields), if the table declares it as `enumDecl` does: at least one variant, the tag as wide as
    `tagBits` says, the variants `name#0`, `name#1`, … in order, each an entry of the table, and one
    name for each in `name#names`.  Any
    other entry is no enum, whatever its name (a hand-built table: `Ty.enum name` is then a type
    with no value, no size and no fields, so every use of it is stuck). -/
def enumEntry (structs : List (String × List Ty)) (name : String) : Option (Nat × List Ty) :=
  match structs.lookup name with
  | some (.int tb :: vs) =>
    if !vs.isEmpty && tb == tagBits vs.length &&
        vs == (List.range vs.length).map (fun i => Ty.struct (variantName name i)) &&
        (List.range vs.length).all (fun i => (structs.lookup (variantName name i)).isSome) &&
        ((structs.lookup (namesEntry name)).map (·.length)) == some vs.length
    then some (tb, vs) else none
  | _ => none

/-- The field types of each variant of the enum `name`. -/
def enumVariants (structs : List (String × List Ty)) (name : String) : Option (List (List Ty)) :=
  (enumEntry structs name).bind fun (_, vs) => vs.mapM fun
    | .struct v => structs.lookup v
    | _ => none

/-- The bits of the tags of the enum `name`. -/
def enumTagBits (structs : List (String × List Ty)) (name : String) : Option Nat :=
  (enumEntry structs name).map (·.1)

/-- The names of the variants of the enum `name`, in order. -/
def enumVariantNames (structs : List (String × List Ty)) (name : String) : Option (List String) :=
  (enumEntry structs name).bind fun _ => (structs.lookup (namesEntry name)).bind (·.mapM fun
    | .struct v => some v
    | _ => none)

/-- The index of the variant `v` of the enum `name`. -/
def enumVariantIndex (structs : List (String × List Ty)) (name v : String) : Option Nat :=
  (enumVariantNames structs name).bind (·.idxOf? v)

/-- The names of the variants of all the enums of the table, each once, in order of first
    appearance: a text that names a variant without its enum (`enum.extract v #some k`) is read to
    an index here, and `Parse.annotate` makes it the variant's index in the enum of `v`. -/
def allVariantNames (structs : List (String × List Ty)) : List String :=
  (structs.filterMap fun (n, _) => enumVariantNames structs n).flatten.eraseDups

/-- The offset of field `idx` of variant `variant` of the enum `name` in an object of it: after the
    tag's word and the fields before it (the layout of `enum_lowering.rs`: the payload words are
    shared by the variants, each variant's fields start at the payload's first). -/
def enumFieldOffset (structs : List (String × List Ty)) (sz : Ty → Option Nat) (name : String)
    (variant idx : Nat) : Option Nat := do
  let (_, vs) ← enumEntry structs name
  if variant < vs.length then
    let tys ← structs.lookup (variantName name variant)
    let _ ← tys[idx]?
    let sizes ← (tys.take idx).mapM sz
    return 32 + sizes.foldl (· + ·) 0
  else none

/-- The tag's width, the tag and the fields of the active variant of an enum value (V3: `agg [tag, agg
    fields]`); `none` for a value of another shape. -/
def Val.enumParts : Val → Option (Nat × Nat × List Val)
  | .agg [.int bits t, .agg fs] => some (bits, t, fs)
  | _ => none

/-- The field types a value `agg fs` of the enum type `ty` should have: its tag, then the struct of
    the variant the tag names.  `none` if `ty` is no enum, `fs` has no tag or the tag names no
    variant. -/
def enumShape (structs : List (String × List Ty)) (ty : Ty) (fs : List Val) : Option (List Ty) :=
  match ty, fs with
  | .enum name, .int _ t :: _ => match enumEntry structs name with
    | some (tb, vs) => if t < vs.length then some [.int tb, vs[t]!] else none
    | none => none
  | _, _ => none

/-- The types of the fields of an aggregate type: a struct's, from the module's struct table, or
    an array's `len` copies of its element type.  `none` for a scalar, and for a struct the table
    does not declare. -/
def _root_.Fe.Sonatina.Ty.fieldTys (structs : List (String × List Ty)) : Ty → Option (List Ty)
  | .struct name => structs.lookup name
  | .array elem len => some (List.replicate len elem)
  | _ => none

mutual
/-- The value is of type `ty`, in the module whose struct types are `structs`: `Val.fits` for an
    integer or a pointer, and an aggregate has as many fields as its type, each of the type at
    its place.  An aggregate fits no scalar type, and a scalar fits no aggregate type.  The empty
    aggregate fits every `[E; 0]`, whatever `E`: it holds no element whose type could be checked,
    and `fitsIn` is structural on the value, with no fuel for `Ty.hType`.  So a variable declared
    `[E; 0]`, for an `E` that is no H type, can be bound to `agg []` by any `bindVals`: a
    parameter or a call's argument, a phi, a statement's result.  That is harmless: no instruction
    computes at such a type (`agg.make`, `mload`, `mstore` and a `zero.` field need `Ty.hType` of
    their own type, which fails; a scalar instruction is stuck on an aggregate), and the
    legalization checker checks `Ty.hType` of the types it handles. -/
def Val.fitsIn (structs : List (String × List Ty)) : Val → Ty → Bool
  | .int bits v, .int n => bits == n && decide (v < 2 ^ n)
  | .int bits v, .ptr _ | .int bits v, .objRef _ => bits == 256 && decide (v < 2 ^ 256)
  | .ptr _ o, .int n => n == 256 && decide (o < 2 ^ 256)
  | .ptr _ o, .ptr _ | .ptr _ o, .objRef _ => decide (o < 2 ^ 256)
  | .agg fs, .enum name => match enumShape structs (.enum name) fs with
    | some tys => Val.fitsEach structs fs tys
    | none => false
  | .agg fs, ty => match ty.fieldTys structs with
    | some tys => Val.fitsEach structs fs tys
    | none => false
  | .cref ty _ _, .constRef ty' => ty == ty'
  | _, _ => false

/-- Each value is of the type at its place; as many values as types. -/
def Val.fitsEach (structs : List (String × List Ty)) : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.fitsIn structs t && Val.fitsEach structs vs ts
  | _, _ => false
end

/-- An aggregate fits a type that is no enum as its fields fit the fields of the type. -/
theorem Val.fitsIn_agg_of_ne_enum {structs : List (String × List Ty)} {fs : List Val} {ty : Ty}
    (h : ∀ n, ty ≠ .enum n) : (Val.agg fs).fitsIn structs ty =
      match ty.fieldTys structs with
      | some tys => Val.fitsEach structs fs tys
      | none => false := by
  cases ty <;> first | exact absurd rfl (h _) | simp [Val.fitsIn]

/-- An aggregate fits a type with fields as its fields fit them. -/
theorem Val.fitsIn_agg_of_fieldTys {structs : List (String × List Ty)} {fs : List Val} {ty : Ty}
    {tys : List Ty} (hf : ty.fieldTys structs = some tys) :
    (Val.agg fs).fitsIn structs ty = Val.fitsEach structs fs tys := by
  rw [Val.fitsIn_agg_of_ne_enum fun n he => by subst he; simp [Ty.fieldTys] at hf, hf]

/-- A type with fields is no enum. -/
theorem Ty.ne_enum_of_fieldTys {structs : List (String × List Ty)} {ty : Ty} {tys : List Ty}
    (h : ty.fieldTys structs = some tys) : ∀ n, ty ≠ .enum n := by
  intro n he; subst he; simp [Ty.fieldTys] at h

/-- A value that fits a scalar type in the sense of `Val.fits` fits it in the module's. -/
theorem Val.fitsIn_of_fits {structs : List (String × List Ty)} {v : Val} {ty : Ty}
    (h : v.fits ty = true) : v.fitsIn structs ty = true := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn]

/-- On a scalar value, `fitsIn` is `fits`. -/
theorem Val.fitsIn_eq_fits_of_scalar {structs : List (String × List Ty)} {v : Val}
    (h : v.isScalar = true) (ty : Ty) : v.fitsIn structs ty = v.fits ty := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn, Val.isScalar]

/-- At a scalar type, `fitsIn` is `fits`. -/
theorem Val.fitsIn_eq_fits_of_value {structs : List (String × List Ty)} {ty : Ty}
    (h : Ty.value ty = true) (v : Val) : v.fitsIn structs ty = v.fits ty := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn, Ty.value, Ty.fieldTys]

/-- A value that fits a scalar type is a scalar. -/
theorem Val.isScalar_of_fits {v : Val} {ty : Ty} (h : v.fits ty = true) : v.isScalar = true := by
  cases v <;> simp_all [Val.fits, Val.isScalar]

/-- The types a value of H may have (§3.2): a scalar (an integer, a pointer or an object reference),
    or a struct or array all of whose leaves are scalars (no `unit`, `constref` or undeclared
    struct), within `fuel` levels of nesting.  An
    array's element type is one of them whatever the length, as `sizeOf` has it: `[E; 0]` is one
    only if `E` is (`Ty.hType_sizeOf`, `Ty.hType_zeroOf`, `Cfg/AggFacts.lean`). -/
def Ty.hType (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | _, .ptr _ | _, .objRef _ => true
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.hType structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.hType structs fuel elem
  | _ + 1, _ => false

/-- The types of constant data, which `const.ref` and `const.load` take (Sonatina's
    `validate_const_data_ty`, `crates/verifier/src/verify/function/type_rules/dispatch.rs`): an
    integer of a width of the IR (`i1` too), an array of constant data (of any length: `[E; 0]` is
    one only if `E` is), or a struct of `structs` whose fields are constant data; no pointer,
    reference, `unit`, enum or undeclared struct.  It is not `Ty.encodable` (`Global.lean`), which
    has no `i1`: the data section has no encoding of an `i1` leaf, `const.load` has one (a word). -/
def Ty.constData (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.constData structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.constData structs fuel elem
  | _ + 1, _ => false

/-- The types of the values of H before `obj_lower`: `Ty.hType`, and an enum: its variants' fields
    are values, and it is no type of raw memory (`mload`, `mstore` and `alloca` are stuck at one: an
    enum's bytes are its object's and no raw access to them is defined, design §3.5). -/
def Ty.vType (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | _, .ptr _ | _, .objRef _ => true
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.vType structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.vType structs fuel elem
  | fuel + 1, .enum name => match enumEntry structs name with
    | some (_, vs) => vs.all fun t => Ty.vType structs fuel t
    | none => false
  | _ + 1, _ => false

/-- A type of raw memory is a type of H's values. -/
theorem Ty.vType_of_hType (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty), Ty.hType structs fuel ty = true → Ty.vType structs fuel ty = true
  | 0, ty, h => by cases ty <;> simp_all [Ty.hType, Ty.vType]
  | fuel + 1, ty, h => by
    cases ty with
    | int _ => simpa [Ty.hType, Ty.vType] using h
    | ptr _ | objRef _ => simp [Ty.vType]
    | struct name =>
      simp only [Ty.hType, Ty.vType] at h ⊢
      cases hl : structs.lookup name with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, List.all_eq_true] at h ⊢
        exact fun t ht => Ty.vType_of_hType structs fuel t (h t ht)
    | array e n =>
      simp only [Ty.hType, Ty.vType] at h ⊢
      exact Ty.vType_of_hType structs fuel e h
    | _ => simp [Ty.hType] at h

/-- The zero of a type of H's values (`zero.T`): an integer's `0`, the zero word at a pointer or
    object reference type (`zero.*T` and `zero.objref<T>` are `int 256 0`, so an access through it
    is `ub`, `memzero`'s bytes), and an
    aggregate of the zeros of its fields.  `none` for a type that is not one of H's values; an
    array has the zero of its element type whatever the length, as `Ty.hType` has it. -/
def Val.zeroOf (structs : List (String × List Ty)) : Nat → Ty → Option Val
  | _, .int n => if widths.contains n then some (.int n 0) else none
  | _, .ptr _ | _, .objRef _ => some (.int 256 0)
  | 0, _ => none
  | fuel + 1, .struct name => do
    let tys ← structs.lookup name
    return .agg (← tys.mapM fun t => Val.zeroOf structs fuel t)
  | fuel + 1, .array elem len => do
    let z ← Val.zeroOf structs fuel elem
    return .agg (List.replicate len z)
  | _ + 1, _ => none

/-! ## EVM memory layout (`sizeOf`, `gepOffset`) and constant-data paths -/

/-- The bytes of a size, in Sonatina's EVM layout (`crates/ir/src/isa/evm.rs`): every scalar and
    pointer a word, a struct the sum of its fields, an array its length times its element's.
    `none` past `fuel` levels of nesting, for a struct the module does not declare, and for a
    `constref<_>`, which has no storage in H (Sonatina's layout gives it a word; no H value of a
    type that holds one is stored: `alloca`, `obj.alloc` and `evm_malloc` of one are stuck, as
    `mload`, `mstore` and `agg.make` are, `Ty.hType`). -/
def sizeOf (structs : List (String × List Ty)) : Nat → Ty → Option Nat
  | _, .int _ | _, .ptr _ | _, .objRef _ => some 32
  | _, .unit => some 0
  | _, .constRef _ => none
  | 0, _ => none
  | fuel + 1, .array elem len => (sizeOf structs fuel elem).map (len * ·)
  | fuel + 1, .enum name => do
    let (_, vs) ← enumEntry structs name
    let sizes ← vs.mapM fun t => sizeOf structs fuel t
    return 32 + sizes.foldl max 0
  | fuel + 1, .struct name => do
    let fields ← structs.lookup name
    fields.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) 0

/-- The nesting `sizeOf` allows: far more than any type of the corpus. -/
def sizeFuel : Nat := 64

/-- The offset a `gep` adds, from the type `ty` it steps through and its indices (§3.2):
    through a pointer or an array, the index times the element's size; through a struct, the
    sizes of the fields before the index.  `none` through a scalar, out of a struct's fields,
    or for a size `sizeOf` does not give.  Indices are read as unsigned words, as machine
    lowering reads a dynamic one (`lower_gep`). -/
def gepOffset (structs : List (String × List Ty)) (word : Val → Nat) : Ty → List Val → Option Nat
  | _, [] => some 0
  | .ptr elem, i :: rest | .array elem _, i :: rest => do
    let size ← sizeOf structs sizeFuel elem
    let off ← gepOffset structs word elem rest
    return word i * size + off
  | .struct name, i :: rest => do
    let fields ← structs.lookup name
    let k := word i
    let field ← fields[k]?
    let before ← (fields.take k).foldlM (fun acc t => (acc + ·) <$> sizeOf structs sizeFuel t) 0
    let off ← gepOffset structs word field rest
    return before + off
  | _, _ :: _ => none

/-- The index a value is, if it is an integer that is not negative as a signed one of its width:
    `const.proj` takes no other (Sonatina's verifier: `const.proj index must be a non-negative
    immediate value`, where `1.i1` is negative, `true` being all ones).  The verifier asks for an
    immediate; H asks for the value only, so that the meaning of an instruction stays that of its
    operands' values, which every renaming of operands (`stepInst_mapOps`, SCCP, GVN) keeps: an
    instruction stuck on a variable and defined on the immediate it is folded to would not refine. -/
def Val.nonnegIdx : Val → Option Nat
  | .int bits n => if n < 2 ^ (bits - 1) then some n else none
  | _ => none

/-- Where a constant reference's path ends in its global's initializer. -/
inductive CPathRes where
  | ok (ty : Ty) (init : GInit)
  | oob
  | invalid
  deriving Repr, DecidableEq

/-- The type and initializer a path of struct-field and array-element indices leads to in an
    initializer `init` of type `ty` (Sonatina's `const.proj` and `const.index`).  An array index
    past the length is `oob`, whatever follows it. -/
def evalConstPath (structs : List (String × List Ty)) : Ty → GInit → List Nat → CPathRes
  | ty, init, [] => .ok ty init
  | .struct name, .struct fields, k :: rest =>
    match structs.lookup name with
    | some ftys =>
      match ftys[k]?, fields[k]? with
      | some fty, some finit => evalConstPath structs fty finit rest
      | _, _ => .invalid
    | none => .invalid
  | .array elem len, .array items, k :: rest =>
    if items.length != len then .invalid
    else if h : k < items.length then evalConstPath structs elem items[k] rest
    else .oob
  | _, _, _ :: _ => .invalid

/-- The value of an initializer of type `ty` (`const.load`): an integer leaf in the range of its
    type (`i1`: 0 or 1) as the integer of that width (a negative leaf wrapped to its two's
    complement), an array of exactly its length and a struct with one initializer per field, as the
    aggregates of their values; `none` for an initializer that is not of its type, within `fuel`
    levels of nesting. -/
def ginitToVal (structs : List (String × List Ty)) : Nat → Ty → GInit → Option Val
  | _, .int bits, .int n =>
    if widths.contains bits && intFits bits n then some (.int bits (wrap bits n)) else none
  | 0, _, _ => none
  | fuel + 1, .array elem len, .array items =>
    if items.length == len then .agg <$> items.mapM (ginitToVal structs fuel elem) else none
  | fuel + 1, .struct name, .struct fields => do
    let ftys ← structs.lookup name
    if ftys.length == fields.length then
      .agg <$> (ftys.zip fields).mapM fun (t, g) => ginitToVal structs fuel t g
    else none
  | _ + 1, _, _ => none

/-- The type `const.proj` reaches through the struct-field indices `ks` from `ty`: structs only
    (an array is indexed by `const.index`). -/
def constProjTy (structs : List (String × List Ty)) : Ty → List Nat → Option Ty
  | ty, [] => some ty
  | .struct name, k :: rest => do
    let ftys ← structs.lookup name
    let fty ← ftys[k]?
    constProjTy structs fty rest
  | _, _ :: _ => none

/-- The generic divisions, outside the certified subset on EVM (§3.6). -/
def _root_.Fe.Sonatina.BinOp.generic : BinOp → Bool
  | .udiv | .sdiv | .umod | .smod => true
  | _ => false

/-- The numbers of operands and of results of an EVM operation, as the machine IR's interpreter
    (`EvmOp.run`) takes them: `evm_log` with at most four topics, after its two memory
    operands.  `none` for `evm_msize`, which is not in H. -/
def _root_.Fe.Sonatina.EvmOp.arity : EvmOp → Option (Nat × Nat)
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize | .gasPrice
  | .returnDataSize | .coinbase | .timestamp | .number | .prevRandao | .gasLimit | .chainId
  | .selfBalance | .baseFee | .blobBaseFee | .gas => some (0, 1)
  | .balance | .calldataLoad | .extCodeSize | .extCodeHash | .blockHash | .blobHash | .codeLoad
  | .mload | .sload | .tload => some (1, 1)
  | .keccak256 => some (2, 1)
  | .mstore | .sstore | .tstore | .mstore8 => some (2, 0)
  | .calldataCopy | .codeCopy | .returnDataCopy | .mcopy => some (3, 0)
  | .extCodeCopy => some (4, 0)
  | .create | .addMod | .mulMod => some (3, 1)
  | .create2 => some (4, 1)
  | .call | .callCode => some (7, 1)
  | .staticCall | .delegateCall => some (6, 1)
  | .log k => if k ≤ 4 then some (k + 2, 0) else none
  | .msize => none

/-- The module with the functions `fs` in place of those of the same name. -/
def HModule.update (M : HModule) (fs : List HFunc) : HModule :=
  { M with funcs := M.funcs.map fun g => (fs.find? (·.name == g.name)).getD g }

theorem HModule.update_func? (M : HModule) (fs : List HFunc) (name : String) :
    (M.update fs).func? name =
      (M.func? name).map fun g => (fs.find? (·.name == g.name)).getD g := by
  unfold HModule.update HModule.func?
  rw [List.find?_map]
  congr 2
  funext g
  simp only [Function.comp]
  cases h : fs.find? (·.name == g.name) with
  | none => rfl
  | some r =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    simp [this]

@[simp] theorem HModule.update_structs (M : HModule) (fs : List HFunc) :
    (M.update fs).structs = M.structs := rfl

@[simp] theorem HModule.update_fixedLimit (M : HModule) (fs : List HFunc) :
    (M.update fs).fixedLimit = M.fixedLimit := rfl

@[simp] theorem HModule.update_globals (M : HModule) (fs : List HFunc) :
    (M.update fs).globals = M.globals := rfl

/-- The section with the functions `fs` in place of those of the same name. -/
def HSection.update (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := S.module.update fs }

@[simp] theorem HSection.update_entry (S : HSection) (fs : List HFunc) :
    (S.update fs).entry = S.entry := rfl

@[simp] theorem HSection.update_symbols (S : HSection) (fs : List HFunc) :
    (S.update fs).symbols = S.symbols := rfl

/-- The EVM operations that touch no memory: the machine IR's interpreter runs them
    (`EvmOp.run`), and so does H. -/
def _root_.Fe.Sonatina.EvmOp.memFree : EvmOp → Bool
  | .mload | .mstore | .mstore8 | .keccak256 | .mcopy | .log _ | .calldataCopy | .codeCopy
  | .extCodeCopy | .returnDataCopy | .create | .create2 | .call | .staticCall | .delegateCall
  | .callCode | .msize => false
  | _ => true

/-- The terminator with each target `d` replaced by `g d`. -/
def HTerm.relabel (g : Nat → Nat) : HTerm → HTerm
  | .base (.jump d) => .base (.jump (g d))
  | .base (.br c nz z) => .base (.br c (g nz) (g z))
  | .base (.brTable s d cs) => .base (.brTable s (d.map g) (cs.map fun c => (c.1, g c.2)))
  | t => t

/-- A `gep`'s path is one H defines, statically: through pointers and arrays, and through
    structs by immediate indices in range. -/
def gepPathOk (structs : List (String × List Ty)) : Ty → List Operand → Bool
  | _, [] => true
  | .ptr elem, _ :: rest | .array elem _, _ :: rest =>
    (sizeOf structs sizeFuel elem).isSome && gepPathOk structs elem rest
  | .struct name, .imm _ k :: rest => match structs.lookup name with
    | some fields => match fields[k]? with
      | some field => (fields.take k).all (sizeOf structs sizeFuel · |>.isSome) &&
          gepPathOk structs field rest
      | none => false
    | none => false
  | _, _ :: _ => false

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.Steps

/-- Why `hPre` rejects `f`, if it does: a reason and where.  `cfg`, `dom`, `duplicateDef` are the
    three checks `hPre` runs first; then, in a block the tree reaches, the first use that `ssa`
    rejects: `undeclared` (an operand no one defines), `useBeforeDef` (a result of the use's own
    block that comes at or after it), `notDominated` (a definition that does not dominate it), or
    `phiOperand` (a phi's operand from a reachable predecessor `p` that is not defined at the end
    of `p`).  `hPre f = (hWhy f).isNone` is tested (`DefinedHTests`) and counted on the corpus
    (`scripts/DefinedCount.lean`), not proved. -/
def hWhy (f : H.HFunc) : Option (String × String) :=
  let F := f.skel
  if !F.cfgOk then some ("cfg", f.name)
  else
    let T := domTree F
    if !T.valid F then some ("dom", f.name)
    else if !distinct ((defList F).map (·.1)) then some ("duplicateDef", f.name)
    else
      let D := defsOf F
      let useWhy (b k : Nat) : Operand → Option String
        | .var v => if useOk D T b k (.var v) then none else match D.find? v with
          | none => some "undeclared"
          | some (.stmt d _) => some (if d == b then "useBeforeDef" else "notDominated")
          | _ => some "notDominated"
        | _ => none
      F.blocks.findSome? fun blk =>
        if (T.reach.find? blk.id).isNone then none else
          (blk.phis.findSome? fun φ => φ.incoming.findSome? fun op =>
            if (T.reach.find? op.2).isNone || phiUseOk D T op.2 op.1 then none
            else some ("phiOperand", s!"{f.name} block{blk.id} phi v{φ.dst} from block{op.2}"))
          <|> (blk.body.zipIdx.findSome? fun (s, k) => s.inst.args.findSome? fun o =>
            (useWhy blk.id k o).map fun r => (r, s!"{f.name} block{blk.id} statement {k}"))
          <|> (blk.term.args.findSome? fun o =>
            (useWhy blk.id blk.body.length o).map fun r =>
              (r, s!"{f.name} block{blk.id} terminator"))

end Fe.Sonatina.Cfg

namespace Fe.Sonatina.Cfg.RangeH

open Fe.Sonatina Fe.Sonatina.H

/-- The blocks that end in an edge to `b`. -/
def predsOf (f : HFunc) (b : Nat) : List HBlock := f.blocks.filter fun p => b ∈ p.term.succs

/-- Depth first search: the finish order consed, so that it is the reverse postorder; `vis` the blocks visited. -/
def dfs (succ : Nat → List Nat) : Nat → List (Nat × Bool) → Steps.NatMap Unit → List Nat → List Nat
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, true) :: st, vis, post => dfs succ fuel st vis (b :: post)
  | fuel + 1, (b, false) :: st, vis, post =>
    if (vis.find? b).isSome then dfs succ fuel st vis post
    else dfs succ fuel ((succ b).map (·, false) ++ (b, true) :: st) (vis.insert b ()) post

/-- The blocks of `f` by id: for an id, its first block, the one `HFunc.block?` finds. -/
def blockMap (f : HFunc) : Steps.NatMap HBlock := .ofListBy (·.id) f.blocks

/-- The blocks reachable from the entry, in reverse postorder, with the blocks by id `B`. -/
def rpoOf (f : HFunc) (B : Steps.NatMap HBlock) : List Nat :=
  match f.blocks.head? with
  | none => []
  | some e =>
    let n := f.blocks.length + 1
    dfs (fun b => ((B.find? b).map (·.term.succs)).getD []) (4 * n * n) [(e.id, false)] .empty []

/-- The blocks reachable from the entry, in reverse postorder. -/
def rpo (f : HFunc) : List Nat := rpoOf f (blockMap f)

end Fe.Sonatina.Cfg.RangeH

namespace Fe.Sonatina.Stage3.Place.FoldRules

open Fe.Sonatina Fe.Sonatina.H

/-- What a static reference holds: the type it points to, the global and the path into its initializer. -/
structure SRef where
  ty : Ty
  g : String
  path : List Nat
  deriving Repr, DecidableEq

/-- A static variable, its reference and the statement that defines it. -/
structure SEntry where
  x : Nat
  r : SRef
  s : HStmt
  deriving Repr, DecidableEq

/-- An immediate index, as `const.proj` reads it. -/
def immIdx : Operand → Option Nat
  | .imm b n => H.Val.nonnegIdx (.int b n)
  | _ => none

/-- The reference the statement `s` defines, from the static references `S` of its operands. -/
def staticOf (structs : List (String × List Ty)) (S : List SEntry) (s : HStmt) : Option SRef :=
  match s.dsts, s.inst with
  | [_], .constRef ty g => some ⟨ty, g, []⟩
  | [_], .constProj bty (.var b) idxs =>
    match S.find? (·.x == b), idxs.mapM immIdx with
    | some q, some ks =>
      if q.r.ty = bty ∧ ks ≠ [] then (constProjTy structs bty ks).map fun fty => ⟨fty, q.r.g, q.r.path ++ ks⟩ else none
    | _, _ => none
  | [_], .constIndex bty (.var b) (.imm _ n) =>
    match S.find? (·.x == b) with
    | some q =>
      if q.r.ty = bty then
        match bty with
        | .array elem _ => some ⟨elem, q.r.g, q.r.path ++ [n]⟩
        | _ => none
      else none
    | none => none
  | _, _ => none

/-- Nothing but the statement `s` defines `x` in `f`: not a parameter, not a phi, and each statement that defines it is `s`. -/
def OnlyDefS (f : HFunc) (x : Nat) (s : HStmt) : Prop :=
  (∀ d ∈ f.params, d.1 ≠ x) ∧ ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ x) ∧ ∀ s' ∈ b.body, (∀ d ∈ s'.dsts, d.1 ≠ x) ∨ s' = s

instance (f : HFunc) (x : Nat) (s : HStmt) : Decidable (OnlyDefS f x s) := by
  unfold OnlyDefS; infer_instance

/-- What the proofs use of a table `S`: each entry is defined by one statement of `f`, of one destination, which nothing else defines, and the
    reference is what the statement gives from the table. -/
def StaticWf (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Prop :=
  ∀ q ∈ S, OnlyDefS f q.x q.s ∧ (∃ b ∈ f.blocks, q.s ∈ b.body) ∧ (∃ w, q.s.dsts = [(q.x, w)]) ∧
    staticOf structs S q.s = some q.r

/-- `StaticWf` as a boolean. -/
def staticWfB (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Bool :=
  S.all fun q => decide (OnlyDefS f q.x q.s) && f.blocks.any (fun b => b.body.any fun s' => decide (s' = q.s)) &&
    (match q.s.dsts with | [(y, _)] => y == q.x | _ => false) && decide (staticOf structs S q.s = some q.r)

theorem staticWf_of {f : HFunc} {structs : List (String × List Ty)} {S : List SEntry} (h : staticWfB f structs S = true) :
    StaticWf f structs S := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨⟨⟨hod, b, hb, s', hs', hse⟩, hd⟩, hst⟩ := h1
  refine ⟨hod, ⟨b, hb, by rw [← hse]; exact hs'⟩, ?_, hst⟩
  rcases hds : q.s.dsts with _ | ⟨⟨y, w⟩, _ | ⟨_, _⟩⟩ <;> simp only [hds] at hd
  · cases hd
  · simp only [beq_iff_eq] at hd
    exact ⟨w, by rw [hd]⟩
  · cases hd

/-- The table the compiler's order of definitions gives: each static statement, in the order of the blocks, from the entries before it
    (an untrusted inference: `staticWfB` checks it). -/
def inferRefs (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  f.blocks.foldl (fun acc b => b.body.foldl (fun acc s =>
    match s.dsts with
    | [(x, _)] =>
      match staticOf structs acc s with
      | some r => if decide (OnlyDefS f x s) then acc ++ [⟨x, r, s⟩] else acc
      | none => acc
    | _ => acc) acc) []

end Fe.Sonatina.Stage3.Place.FoldRules

namespace Fe.Sonatina.Stage3.Place.SccpLoad

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.FoldRules (SEntry StaticWf inferRefs staticWfB)

/-- The static references of `f`: the table `FoldRules.inferRefs` reads, if `staticWfB` accepts it, and none otherwise. -/
def refsOf (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  let S := inferRefs structs f
  if staticWfB f structs S then S else []

/-- `refsOf` is a table the proofs can use. -/
theorem refsOf_wf (structs : List (String × List Ty)) (f : HFunc) : StaticWf f structs (refsOf structs f) := by
  unfold refsOf
  simp only
  split
  · next h => exact FoldRules.staticWf_of h
  · intro q hq
    cases hq

end Fe.Sonatina.Stage3.Place.SccpLoad

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.H

/-- The declarations of a function: its parameters, then block by block the results of its phis and of its
    statements. -/
def declsOf (f : H.HFunc) : List (Nat × Ty) :=
  f.params ++ f.blocks.flatMap fun b => b.phis.map (fun φ => (φ.dst, φ.ty)) ++ b.body.flatMap (·.dsts)

/-- Each variable of the function is declared once. -/
def DeclsNodup (f : H.HFunc) : Prop := ((declsOf f).map (·.1)).Nodup

instance (f : H.HFunc) : Decidable (DeclsNodup f) := inferInstanceAs (Decidable (List.Nodup _))

end Fe.Sonatina.Cfg
