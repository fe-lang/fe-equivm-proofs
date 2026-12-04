import Fe.Sonatina.Stage3.Steps.ObjLowerGen

/-!
# Tests of the generators of the enum windows (`s3/enumtier`)

Each generator on the layouts of `ObjLowerLayoutTests`'s shapes: the statements it emits, the ids it takes from the
supply, and the ways it refuses.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower.Tests

open Fe.Sonatina Fe.Sonatina.H

/-- The statements and the supply left of a generator run, if it succeeds. -/
def runG {α : Type} (g : GM α) (zs : List Nat) : Option (α × List HStmt × List Nat) := (GM.run g zs).toOption

/-- The layout of the enum `E` of the table `tb`, lowered to `tb'`. -/
def leOf (tb tb' : List (String × List Ty)) : Option LoweredEnum :=
  (tableOk tb tb').toOption.bind fun r => r.2.2.head?

def z (n : Nat) : Operand := .var n
def i256 : Ty := .int 256

/-! ### `enum E { #A(i256), #B }` lowered to `{i1, i256}` -/

def tE : List (String × List Ty) := enumDecl "E" [("A", [i256]), ("B", [])]
def tE' : List (String × List Ty) := tE ++ [("__enum_lowered_E_5", [.int 1, i256])]
def L : Ty := .struct "__enum_lowered_E_5"
def leE : LoweredEnum := (leOf tE tE').getD ⟨"", "", 0, [], []⟩

#guard (leOf tE tE').isSome

-- `enum.make #A v5`: the field is the part, the tag is `0.i1`
#guard runG (enumMakeG tE' leE 0 [.op (z 5)]) [10, 11] ==
  some (z 10, [⟨[(10, L)], .aggMake L [.op (.imm 1 0), .op (z 5)]⟩], [11])
-- `enum.make #B`: the unset part is `0.i256`
#guard runG (enumMakeG tE' leE 1 []) [10] ==
  some (z 10, [⟨[(10, L)], .aggMake L [.op (.imm 1 1), .op (.imm 256 0)]⟩], [])
-- a zero payload that has a word, a wrong number of fields, a missing id, an unknown variant
#guard (runG (enumMakeG tE' leE 0 [.zero (.array i256 2)]) [10]).isNone
#guard (runG (enumMakeG tE' leE 0 []) [10]).isNone
#guard (runG (enumMakeG tE' leE 0 [.op (z 5)]) []).isNone
#guard (runG (enumMakeG tE' leE 2 []) [10]).isNone
-- `enum.tag`, `enum.is_variant`, `enum.get_tag`
#guard runG (enumTagG leE (z 7)) [10] == some (z 10, [⟨[(10, .int 1)], .extractConst (z 7) 0⟩], [])
#guard runG (enumIsVariantG leE (z 7) 1) [10, 11] ==
  some (z 11, [⟨[(10, .int 1)], .extractConst (z 7) 0⟩,
    ⟨[(11, .int 1)], .base (.cmp .eq (z 10) (.imm 1 1))⟩], [])
#guard runG (enumGetTagG leE (z 7)) [10, 11] ==
  some (z 11, [⟨[(10, .ptr (.int 1))], .gep (.ptr (.struct "__enum_lowered_E_5")) (z 7) [.imm 64 0, .imm 64 0]⟩,
    ⟨[(11, .int 1)], .base (.mload (z 10) (.int 1))⟩], [])
-- `enum.extract v #A 0`: the part is `i256` as the field is, no cast
#guard runG (enumExtractG tE' leE (z 7) 0 0) [10] ==
  some (z 10, [⟨[(10, i256)], .extractConst (z 7) 1⟩], [])
-- `enum.proj o #A 0`: a `gep` to the part
#guard runG (enumProjG tE' leE (z 7) 0 0) [10] ==
  some (z 10, [⟨[(10, .ptr i256)], .gep (.ptr (.struct "__enum_lowered_E_5")) (z 7) [.imm 64 0, .imm 64 1]⟩], [])
-- a field out of the variant
#guard (runG (enumExtractG tE' leE (z 7) 1 0) [10]).isNone
#guard (runG (enumExtractG tE' leE (z 7) 0 1) [10]).isNone
-- the folded store of `#A v5` at `o = v7`: the field's `gep` and `mstore`, then the tag's
#guard runG (enumWriteG tE' leE (z 7) 0 [.op (z 5)]) [10, 11] ==
  some ((), [⟨[(10, .ptr i256)], .gep (.ptr (.struct "__enum_lowered_E_5")) (z 7) [.imm 64 0, .imm 64 1]⟩,
    ⟨[], .base (.mstore (z 10) (z 5) i256)⟩,
    ⟨[(11, .ptr (.int 1))], .gep (.ptr (.struct "__enum_lowered_E_5")) (z 7) [.imm 64 0, .imm 64 0]⟩,
    ⟨[], .base (.mstore (z 11) (.imm 1 0) (.int 1))⟩], [])
-- `#B` has no field: only the tag
#guard runG (enumWriteG tE' leE (z 7) 1 []) [10] ==
  some ((), [⟨[(10, .ptr (.int 1))], .gep (.ptr (.struct "__enum_lowered_E_5")) (z 7) [.imm 64 0, .imm 64 0]⟩,
    ⟨[], .base (.mstore (z 10) (.imm 1 1) (.int 1))⟩], [])

/-! ### `enum F { #A(i8), #B(i256) }` lowered to `{i1, i256}`: a narrow field is cast -/

def tF : List (String × List Ty) := enumDecl "F" [("A", [.int 8]), ("B", [i256])]
def tF' : List (String × List Ty) := tF ++ [("__enum_lowered_F_3", [.int 1, i256])]
def LF : Ty := .struct "__enum_lowered_F_3"
def leF : LoweredEnum := (leOf tF tF').getD ⟨"", "", 0, [], []⟩

#guard (leOf tF tF').isSome
-- `enum.make #A v5` widens with `zext`; `enum.extract` narrows with `trunc_nuw`
#guard runG (enumMakeG tF' leF 0 [.op (z 5)]) [10, 11] ==
  some (z 11, [⟨[(10, i256)], .base (.cast .zext (z 5) i256)⟩,
    ⟨[(11, LF)], .aggMake LF [.op (.imm 1 0), .op (z 10)]⟩], [])
#guard runG (enumExtractG tF' leF (z 7) 0 0) [10, 11] ==
  some (z 11, [⟨[(10, i256)], .extractConst (z 7) 1⟩, ⟨[(11, .int 8)], .truncNuw (z 10) (.int 8)⟩], [])
-- a narrow field is stored through a pointer to its part
#guard runG (enumProjG tF' leF (z 7) 0 0) [10, 11] ==
  some (z 11, [⟨[(10, .ptr i256)], .gep (.ptr (.struct "__enum_lowered_F_3")) (z 7) [.imm 64 0, .imm 64 1]⟩,
    ⟨[(11, .ptr (.int 8))], .base (.cast .bitcast (z 10) (.ptr (.int 8)))⟩], [])

/-! ### `enum G { #A(*i8), #B(i256) }`: the part is the pointer, an integer field is cast to it -/

def tG : List (String × List Ty) := enumDecl "G" [("A", [.ptr (.int 8)]), ("B", [i256])]
def tG' : List (String × List Ty) := tG ++ [("__enum_lowered_G_2", [.int 1, .ptr (.int 8)])]
def LG : Ty := .struct "__enum_lowered_G_2"
def leG : LoweredEnum := (leOf tG tG').getD ⟨"", "", 0, [], []⟩

#guard (leOf tG tG').isSome
#guard runG (enumMakeG tG' leG 1 [.op (z 5)]) [10, 11] ==
  some (z 11, [⟨[(10, .ptr (.int 8))], .base (.cast .intToPtr (z 5) (.ptr (.int 8)))⟩,
    ⟨[(11, LG)], .aggMake LG [.op (.imm 1 1), .op (z 10)]⟩], [])
#guard runG (enumExtractG tG' leG (z 7) 1 0) [10, 11] ==
  some (z 11, [⟨[(10, .ptr (.int 8))], .extractConst (z 7) 1⟩,
    ⟨[(11, i256)], .base (.cast .ptrToInt (z 10) i256)⟩], [])
-- a pointer field takes no cast, and a missing id is refused
#guard runG (enumMakeG tG' leG 0 [.op (z 5)]) [10] ==
  some (z 10, [⟨[(10, LG)], .aggMake LG [.op (.imm 1 0), .op (z 5)]⟩], [])
#guard (runG (enumMakeG tG' leG 1 [.op (z 5)]) [10]).isNone

/-! ### `enum I { #A(i256), #B(i256, *i8) }`: the unset pointer part has no zero operand -/

def tI : List (String × List Ty) := enumDecl "I" [("A", [i256]), ("B", [i256, .ptr (.int 8)])]
def tI' : List (String × List Ty) := tI ++ [("__enum_lowered_I_1", [.int 1, i256, .ptr (.int 8)])]
def leI : LoweredEnum := (leOf tI tI').getD ⟨"", "", 0, [], []⟩

#guard (leOf tI tI').isSome
#guard (runG (enumMakeG tI' leI 0 [.op (z 5)]) [10]).isNone
#guard (runG (enumMakeG tI' leI 1 [.op (z 5), .op (z 6)]) [10]).isSome

/-! ### `enum H { #A(P), #B(i256, i256) }` with `P = {i256, i256}`: the part is the struct -/

def sP : List (String × List Ty) := [("P", [i256, i256])]
def tH : List (String × List Ty) := sP ++ enumDecl "H" [("A", [.struct "P"]), ("B", [i256, i256])]
def tH' : List (String × List Ty) := tH ++ [("__enum_lowered_H_4", [.int 1, .struct "P"])]
def LH : Ty := .struct "__enum_lowered_H_4"
def leH : LoweredEnum := (leOf tH tH').getD ⟨"", "", 0, [], []⟩

#guard (leOf tH tH').isSome
-- `#A p`: the part is `P`; `#B a b`: the two words are the fields of `P`, built by `agg.make P`
#guard runG (enumMakeG tH' leH 0 [.op (z 5)]) [10] ==
  some (z 10, [⟨[(10, LH)], .aggMake LH [.op (.imm 1 0), .op (z 5)]⟩], [])
#guard runG (enumMakeG tH' leH 1 [.op (z 5), .op (z 6)]) [10, 11] ==
  some (z 11, [⟨[(10, .struct "P")], .aggMake (.struct "P") [.op (z 5), .op (z 6)]⟩,
    ⟨[(11, LH)], .aggMake LH [.op (.imm 1 1), .op (z 10)]⟩], [])
-- `enum.extract #B 1`: the second word, through the part's second field
#guard runG (enumExtractG tH' leH (z 7) 1 1) [10, 11] ==
  some (z 11, [⟨[(10, .struct "P")], .extractConst (z 7) 1⟩, ⟨[(11, i256)], .extractConst (z 10) 1⟩], [])
-- `enum.extract #A 0`: the whole part
#guard runG (enumExtractG tH' leH (z 7) 0 0) [10] ==
  some (z 10, [⟨[(10, .struct "P")], .extractConst (z 7) 1⟩], [])

end Fe.Sonatina.Stage3.Place.ObjLower.Tests
