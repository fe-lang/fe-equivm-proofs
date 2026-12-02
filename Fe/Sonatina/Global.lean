import Fe.Sonatina.Syntax

/-!
# Constant globals

A section's IR may declare `global private const T $g = init;`: a constant of type `T` that
`sym_addr $g` and `sym_size $g` locate in the section's code.  Sonatina's data section holds the
bytes of the initializer, which `encode_gv_initializer_to_bytes`
(`crates/codegen/src/object/data.rs`) computes:

- an integer is big-endian two's complement at the type's byte width (`i8` 1 byte, `i16` 2, `i32` 4,
  `i64` 8, `i128` 16, `i256` 32);
- an array is its elements and a struct its fields, one after the other, with no padding;
- a pointer, an enum, a reference, a function, `unit` and a packed struct have no encoding, and
  neither has an array of one: `encode_gv_initializer_to_bytes` computes the encoded size of the
  global's type (`encoded_size`), which recurses into an array's element type whatever the length,
  so `[*i8; 0]` and `[unit; 0]` are refused as `[*i8; 2]` is (`Ty.encodable`).

`GInit` is the initializer as `ModuleWriter` prints it (`global_variable.rs`): an integer leaf in
signed decimal, `[a, b]` for an array and `{a, b}` for a struct.  `GInit.fits` is the reader's
check that an initializer is of its type, and `encodeGlobal` is the encoder.  An `i1` leaf is
read but has no encoding here: Sonatina writes `true` as `0xFF` there (`Immediate::as_i256` of an
`I1` is all ones; no test of Sonatina pins it, and no global of the corpus that the code locates
holds one), so a module that locates one is not accepted rather than guessed at.
-/

namespace Fe.Sonatina

/-- The initializer of a constant global: an integer, an array or a struct of initializers. -/
inductive GInit where
  | int (n : Int)
  | array (elems : List GInit)
  | struct (fields : List GInit)
  deriving Repr, Inhabited

-- `deriving DecidableEq` does not handle a nested inductive type, and a derived `BEq` on one is
-- `partial`, so opaque: the kernel cannot evaluate it and nothing can be proved about it.  `==` on
-- `GInit` is `instBEqOfDecidableEq` of this decision procedure, which is structural.
mutual
def GInit.decEq : (a b : GInit) → Decidable (a = b)
  | .int m, .int n =>
    if h : m = n then isTrue (h ▸ rfl) else isFalse (fun e => h (GInit.int.inj e))
  | .array as, .array bs =>
    match GInit.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (GInit.array.inj e))
  | .struct as, .struct bs =>
    match GInit.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (GInit.struct.inj e))
  | .int _, .array _ | .int _, .struct _ | .array _, .int _ | .array _, .struct _
  | .struct _, .int _ | .struct _, .array _ => isFalse (fun e => GInit.noConfusion e)

def GInit.decEqList : (as bs : List GInit) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    match GInit.decEq a b with
    | isTrue h =>
      match GInit.decEqList as bs with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
end

instance : DecidableEq GInit := GInit.decEq

/-- `n` is in the signed range of `iN` (`i1`: `0` or `1`), the values the writer prints for a
    leaf of that type. -/
def intFits (bits : Nat) (n : Int) : Bool :=
  if bits == 1 then decide (0 ≤ n ∧ n ≤ 1)
  else decide (-(2 ^ (bits - 1) : Int) ≤ n ∧ n < 2 ^ (bits - 1))

mutual
/-- The initializer is of the type: an integer leaf of an integer type in its range, an array of
    exactly its length, a struct with one initializer for each field its declaration in `structs`
    has. -/
def GInit.fits (structs : List (String × List Ty)) : Ty → GInit → Bool
  | .int bits, .int n => intFits bits n
  | .array t len, .array es => es.length == len && GInit.fitsEach structs (es.map fun _ => t) es
  | .struct name, .struct fs => match structs.lookup name with
    | some tys => GInit.fitsEach structs tys fs
    | none => false
  | _, _ => false

/-- Each initializer is of the type at its place. -/
def GInit.fitsEach (structs : List (String × List Ty)) : List Ty → List GInit → Bool
  | t :: ts, g :: gs => GInit.fits structs t g && GInit.fitsEach structs ts gs
  | [], [] => true
  | _, _ => false
end

/-- The `w` bytes of `n` as a big-endian two's complement number. -/
def intBytes (w : Nat) (n : Int) : List UInt8 :=
  let v := (n % (2 ^ (8 * w) : Int)).toNat
  (List.range w).reverse.map fun i => UInt8.ofNat (v / 256 ^ i)

/-- The integer widths with an encoding: whole bytes up to 32 (not `i1`, see the header). -/
def encodableBits (bits : Nat) : Bool := [8, 16, 32, 64, 128, 256].contains bits

/-- The innermost element type of nested arrays: `T` for `[[T; n]; m]`. -/
def Ty.base : Ty → Ty
  | .array t _ => t.base
  | t => t

/-- The type has an encoding in the data section, whatever the initializer: an integer of a
    width with one (`encodableBits`), an array of such a type (of any length), or a struct of
    `structs` whose fields are such types.  Nesting of structs is bounded by `fuel`: a
    struct that holds itself has no encoding (`structs.length` is enough for every other). -/
def Ty.encodable (structs : List (String × List Ty)) : Nat → Ty → Bool
  | fuel, t => match t.base, fuel with
    | .int bits, _ => encodableBits bits
    | .struct name, fuel + 1 => match structs.lookup name with
      | some tys => tys.all (Ty.encodable structs fuel)
      | none => false
    | _, _ => false

mutual
/-- The bytes Sonatina's data section holds for the initializer of a global of the type, `none`
    where it has none: an `i1` leaf (see the header), a type that is not an integer, an array or
    a struct of `structs`, an array of elements of a type with no encoding (also of length 0), a
    leaf outside the range of its type, or an initializer that is not of the type. -/
def GInit.encode (structs : List (String × List Ty)) : Ty → GInit → Option (List UInt8)
  | .int bits, .int n =>
    if encodableBits bits && intFits bits n then some (intBytes (bits / 8) n) else none
  | .array t len, .array es =>
    if es.length == len && Ty.encodable structs structs.length t then
      GInit.encodeEach structs (es.map fun _ => t) es
    else none
  | .struct name, .struct fs => (structs.lookup name).bind (GInit.encodeEach structs · fs)
  | _, _ => none

/-- The bytes of each initializer at the type of its place, one after the other. -/
def GInit.encodeEach (structs : List (String × List Ty)) :
    List Ty → List GInit → Option (List UInt8)
  | t :: ts, g :: gs => do
    let a ← GInit.encode structs t g
    let b ← GInit.encodeEach structs ts gs
    return a ++ b
  | [], [] => some []
  | _, _ => none
end

/-- The bytes of the global of type `ty` and initializer `init`, in a module whose struct types
    are `structs`. -/
def encodeGlobal (structs : List (String × List Ty)) (ty : Ty) (init : GInit) :
    Option ByteArray :=
  (init.encode structs ty).map fun bytes => ⟨bytes.toArray⟩

end Fe.Sonatina
