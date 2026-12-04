import Fe.Sonatina.H.Syntax
import Fe.Sonatina.Interp

/-!
# Values and bytes of H (design §3.2, §3.3, §3.4)

- `Val` (§3.2, the design's `HVal`): an integer `int bits value` with `value < 2 ^ bits` (V2) and
  no origin, a pointer `ptr b off` with origin block `b` and offset `off < 2 ^ 256`, or an
  aggregate `agg fields` (a struct or array, V3).  A pointer stands at pointer, `objref` and
  `i256` types.  An `objref<T>` is a pointer into an object block (`obj.alloc`, `H/Inst.lean`) or the
  word `0` (`zero.objref<T>`, through which every access is `ub`): `Ty.objRef` is a type of H, a word
  as a pointer is (`Ty.bits`), that `Val.fits`, `Val.fitsIn`, `Ty.hType`, `Val.zeroOf` and
  `State.loadTy` treat as `*T` is treated.  It is not one of `Ty.value`'s types, so `wfH` rejects it,
  and `bitcast` or `int_to_ptr` to it is stuck, as Sonatina's verifier rejects them.
  The design's `enum`, `tag` and `cref` values belong to the dialects before S4d and S3 (§4.2);
  this dialect has none.  The aggregates are those of the IR before the memory
  legalization (`s3/agg`): `agg.make`, constant-index `extract_value`, aggregate `phi`, `mload`
  and `mstore`.  The well-formedness predicate (`H/Wf.lean`), which Slice 1 requires, still
  rejects every aggregate type and instruction.
- `Val.fitsIn` types a value against the module's struct table, `Val.zeroOf` is `zero.T`,
  `Val.cells` the cells a typed store writes, `Val.isScalar` the guard of every scalar
  instruction.
- `MByte` (§3.4): a memory cell, a byte, byte `i` of a stored pointer, a byte of an object that
  was never written (`unw`), or the poison of the inactive payload of an enum an object holds, which
  no read may see (`poison`).
- `MemBlock` (§3.3, the design's `HBlock`): an allocation, with its size, its cells (always
  concrete, R1), its address word and its kind.  The `init` ghost of §3.3 (O1: each cell of an
  object is written or not) is in the cells of an `.obj` block: a fresh `obj.alloc` holds `unw`
  cells, any write replaces the cells it covers by written ones, and `obj.load` is `ub` (U2a)
  on an `unw` cell (`MByte.written`).  A raw read takes an `unw` cell's byte as it is, and a raw read
  of a `poison` cell is `ub` (`MByte.val?`).

**The word of a pointer** (§3.2): `ptr b o` denotes `(addr b + o) mod 2 ^ 256`, where `addr b`
is block `b`'s address word; `Val.word` takes the address words as a function.
-/

namespace Fe.Sonatina.H

open Ethereum Fe.Sonatina

/-- A value of H (§3.2). -/
inductive Val where
  /-- An `iN` (or a pointer-typed integer, `N = 256`) with no origin: `value < 2 ^ bits`. -/
  | int (bits value : Nat)
  /-- A pointer with origin block `b`, at offset `off < 2 ^ 256` from the block's address
      word. -/
  | ptr (b off : Nat)
  /-- A struct or array: all its fields or elements, in order (V3). -/
  | agg (fields : List Val)
  /-- A constant reference `constref<ty>`: the global `global` and the path `path` of
      struct-field and array-element indices into it (`const.ref`, `const.proj`, `const.index`),
      to data of type `ty`.  It has no address word and no cells: it is not a scalar, and no
      instruction that computes on words or memory takes it; only `const.proj`, `const.index` and
      `const.load` do, each at the type the reference carries.  It fits `constref<ty>` and no other
      type (Sonatina's verifier types every `constref`), and no aggregate holds one: no
      instruction builds an aggregate with a field of type `constref<_>` (`Ty.hType` is false for
      it), so `Val.fitsIn` of an aggregate is vacuous there. -/
  | cref (ty : Ty) (global : String) (path : List Nat)
  deriving Repr, Inhabited

-- `deriving DecidableEq` does not handle a nested inductive type, and a derived `BEq` on one is
-- `partial`, so opaque to the kernel (as for `GInit`, `Global.lean`): the decision procedure is
-- written out, and structural, so the kernel evaluates it.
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

/-- A memory cell (§3.4): a byte, or byte `i` (big-endian) of the pointer `ptr b o` a typed
    store wrote.  Its value is byte `i` of the pointer's word. -/
inductive MByte where
  | byte (x : UInt8)
  | frag (b o : Nat) (i : Fin 32)
  /-- A byte of an object that no write has reached (O1).  Its byte `x` is arbitrary and stable
      (R2): a raw read gives it, `obj.load` of it is `ub`. -/
  | unw (x : UInt8)
  /-- A byte no read may see: the cells of the payload an enum does not use, after a store of a value of
      it (V3: the value says nothing of them).  Every read of the byte (a raw or a typed load of the cell,
      the bytes a world operation takes, `MByte.val?`) is `ub`, so is `obj.load` of it (it is unwritten,
      U2a); a copy of the cell (`evm_mcopy`) is a poison cell; a write over it replaces it. -/
  | poison
  deriving Repr, DecidableEq, Inhabited

/-- The 32 big-endian bytes of a word, as the machine IR's `mstore` writes them. -/
def wordBytes (w : Nat) : ByteArray := (UInt256.ofNat w).toByteArray

/-- The byte value of a cell, given each block's address word: `none` for poison, which no read may see,
    so that every read that takes the bytes of cells (`State.readBytes`, `State.load`) is `ub` on it. -/
def MByte.val? (addr : Nat → Nat) : MByte → Option UInt8
  | .byte x => some x
  | .frag b o i => some ((wordBytes ((addr b + o) % 2 ^ 256)).get! i)
  | .unw x => some x
  | .poison => none

/-- The cell has been written (O1): `obj.load` of an unwritten one is `ub` (U2a).  Poison is not written. -/
def MByte.written : MByte → Bool
  | .unw _ => false
  | .poison => false
  | _ => true

/-- The cell as a copy of it leaves it: an unwritten object byte is written, with the same value.
    A write of a cell sets its init bit (§3.5), and a block that is not an object has no unwritten
    cell (R1), so `evm_mcopy` writes `MByte.init` of the cells it copies.  Poison is copied as poison. -/
def MByte.init : MByte → MByte
  | .unw x => .byte x
  | c => c

theorem MByte.val?_init (addr : Nat → Nat) (c : MByte) : c.init.val? addr = c.val? addr := by
  cases c <;> rfl

theorem MByte.written_init {c : MByte} (h : c ≠ .poison) : c.init.written = true := by
  cases c <;> simp_all [MByte.init, MByte.written]

theorem MByte.init_poison_iff (c : MByte) : c.init = .poison ↔ c = .poison := by
  cases c <;> simp [MByte.init]

mutual
/-- The cells a typed store of `v` writes (§3.4): the 32 fragments of a pointer, in order, or
    the 32 big-endian bytes of an integer, zero-extended (an `i1` as 0 or 1); for an aggregate,
    the cells of its leaves in order, a struct's fields and an array's elements one after the
    other (the layout has no padding, `H/Memory.lean`). -/
def Val.cells : Val → List MByte
  | .int _ x => (wordBytes x).toList.map .byte
  | .ptr b o => (List.finRange 32).map (.frag b o)
  | .agg fs => Val.cellsAll fs
  | .cref .. => []

/-- The cells of values, one after the other. -/
def Val.cellsAll : List Val → List MByte
  | [] => []
  | v :: vs => v.cells ++ Val.cellsAll vs
end

/-- The pointer whose 32 fragments the cells are, in order (§3.4), if they are. -/
def fragsOf (cs : List MByte) : Option (Nat × Nat) :=
  match cs with
  | .frag b o _ :: _ => if cs = (List.finRange 32).map (.frag b o) then some (b, o) else none
  | _ => none

/-- How a block came to be. -/
inductive BlockKind where
  | alloca
  | malloc
  /-- An object, from `obj.alloc`: its cells start `unw` (O1). -/
  | obj
  deriving Repr, DecidableEq, Inhabited

/-- An allocation (§3.3): `size` bytes, its cells (`bytes.size = size`), its address word,
    chosen when it was allocated, and its kind.  Blocks never die (decision 1). -/
structure MemBlock where
  size : Nat
  bytes : Array MByte
  addr : Nat
  kind : BlockKind
  deriving Repr, Inhabited

end Fe.Sonatina.H
