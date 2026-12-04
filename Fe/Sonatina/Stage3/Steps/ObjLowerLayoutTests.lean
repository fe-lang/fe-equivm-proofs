import Fe.Sonatina.Stage3.Steps.ObjLowerLayout

/-!
# Tests of the enum layout (`s3/enumtier`, step 1)

`joinWords` and `payloadParts` on the shapes of `enum_lowering.rs`, and `tableOk` on a table before and after the
pass, and on tables a wrong pass would give.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower.Tests

open Fe.Sonatina Fe.Sonatina.H

-- `join_words`: the first pointer, else `i256` for integral words, nothing for the rest
#guard joinWords [.int 8, .ptr (.int 256), .ptr (.int 8)] == some (.ptr (.int 256))
#guard joinWords [.int 1, .int 8] == some (.int 256)
#guard joinWords [] == none
#guard joinWords [.struct "P"] == none

def sP : List (String × List Ty) := [("P", [.int 256, .int 256]), ("Q", [.int 8, .int 256])]

-- narrow integers share an `i256` word
#guard payloadParts [] [[.int 8], [.int 256]] == some [(0, .int 256)]
-- a pointer in one variant makes the word a pointer; the other variant's integer is not the part's type
#guard payloadParts [] [[.ptr (.int 8)], [.int 256]] == some [(0, .ptr (.int 8))]
-- the largest field whose leaves are the joined words is the part, in either order of the variants
#guard payloadParts sP [[.struct "P"], [.int 256, .int 256]] == some [(0, .struct "P")]
#guard payloadParts sP [[.int 256, .int 256], [.struct "P"]] == some [(0, .struct "P")]
-- a struct with a narrow field is split: its leaves are `i8` where the word is `i256`
#guard payloadParts sP [[.struct "Q"], [.int 256, .int 256]] == some [(0, .int 256), (1, .int 256)]
-- a variant with no field has no word
#guard payloadParts [] [[], []] == some []
#guard payloadParts [] [[], [.int 256]] == some [(0, .int 256)]

/-- `enum E { #A(i256), #B }` as H holds it. -/
def tE : List (String × List Ty) := enumDecl "E" [("A", [.int 256]), ("B", [])]

def tE' (fs : List Ty) : List (String × List Ty) := tE ++ [("__enum_lowered_E_5", fs)]

#guard (tableOk tE (tE' [.int 1, .int 256])).toOption.map (fun r => (r.1, r.2.1)) == some ([("E", "__enum_lowered_E_5")], [])
#guard (tableOk tE (tE' [.int 1, .int 256])).toOption.map (fun r => r.2.2.map (·.fields)) ==
  some [[[(0, .int 256)], []]]
-- a wrong tag, a wrong payload, a missing payload, a struct that is no lowered enum, an enum entry that changes, no struct added
#guard (tableOk tE (tE' [.int 8, .int 256])).toOption.isNone
#guard (tableOk tE (tE' [.int 1, .int 128])).toOption.isNone
#guard (tableOk tE (tE' [.int 1])).toOption.isNone
#guard (tableOk tE (tE ++ [("__enum_lowered_F_5", [.int 1, .int 256])])).toOption.isNone
#guard (tableOk tE (tE' [.int 1, .int 256] |>.map fun (n, fs) => if n == "E#0" then (n, [.int 128]) else (n, fs))).toOption.isNone
-- an enum left unlowered is a dead enum
#guard (tableOk tE tE).toOption.map (fun r => r.1) == some []

-- a struct that names the enum is lowered with it, or dead
def tS : List (String × List Ty) := ("S", [.enum "E", .int 8]) :: tE
#guard (tableOk tS (("S", [.struct "__enum_lowered_E_5", .int 8]) :: tE' [.int 1, .int 256])).toOption.map (·.2.1) == some []
#guard (tableOk tS (("S", [.enum "E", .int 8]) :: tE' [.int 1, .int 256])).toOption.map (·.2.1) == some ["S"]
#guard (tableOk tS (("S", [.int 8]) :: tE' [.int 1, .int 256])).toOption.isNone

end Fe.Sonatina.Stage3.Place.ObjLower.Tests
