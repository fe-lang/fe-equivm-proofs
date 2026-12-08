import Fe.Sonatina.Stage3.Place.DeployAppend
import Fe.Sonatina.H.Parse

/-!
# Tests of `HBlock.appends` and `knownOk`

Constructors written by hand in the shape of corpus v21's `FeCodeScalar` at `-O1`, read by H's parser: the block that
returns the runtime bytes followed by 32 bytes is recognized, with its variables known; a copy at another offset, a length
that is no immediate, a return of another length, a second definition of the runtime size, and an appended length other
than the one added to the size are refused.  Each `#guard` evaluates when the module builds.
-/

namespace Fe.Sonatina.Stage3.Place.DeployAppendTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-- The module of the text, read by H's parser. -/
def modOf (text : String) : HModule := (H.Parse.parseModule text).toOption.getD default

/-- A constructor in the shape of corpus v21's `FeCodeScalar` at `-O1`: the runtime symbol's place and size, and the
    returning block `b3` that appends `K` bytes; `extra` goes into the defining block, `ret` and `mcopy` replace the
    return and the copy. -/
def ctor (extra mcopy ret : String) : String :=
  "func private %main() {\n    block0:\n" ++
  "        v36.*i256 = evm_malloc 32.i256;\n" ++
  "        v1.i256 = sym_addr &X_runtime;\n" ++
  "        v2.i256 = sym_size &X_runtime;\n" ++
  "        v80.i256 = add v2 32.i256;\n" ++ extra ++
  "        v81.i1 = lt v80 v2;\n" ++
  "        br v81 block2 block3;\n\n    block2:\n        evm_revert_word 1313373041.i256 17.i256;\n\n    block3:\n" ++
  "        v8.*i256 = evm_malloc v80;\n" ++
  "        v9.i256 = ptr_to_int v8 i256;\n" ++
  "        evm_code_copy v9 v1 v2;\n" ++
  "        v13.i256 = add v9 v2;\n" ++
  s!"        {mcopy};\n" ++
  s!"        {ret};\n}\n"

def good : String := ctor "" "evm_mcopy v13 v36 32.i256" "evm_return v9 v80"

/-- The returning block of the module and the known values it needs: `a`, `l`, `n` at the symbol's place `40`, size `60`
    and `60 + K`. -/
def appendsOk (text : String) : Bool :=
  let m := modOf text
  match m.funcs with
  | [f] => match f.blocks.find? (·.id == 3) with
    | some b => match b.appends with
      | some (a, l, n, k) => knownOk [("&X_runtime", 40, 60)] f [(a, 40), (l, 60), (n, 60 + k)]
      | none => false
    | none => false
  | _ => false

#guard (modOf good).funcs.length == 1
#guard ((modOf good).funcs.head!.blocks.find? (·.id == 3)).bind (·.appends) == some (1, 2, 80, 32)
#guard appendsOk good
-- The copy at another offset than the runtime's end: not the pattern.
#guard !appendsOk (ctor "" "evm_mcopy v9 v36 32.i256" "evm_return v9 v80")
-- A length that is no immediate: not the pattern.
#guard !appendsOk (ctor "" "evm_mcopy v13 v36 v2" "evm_return v9 v80")
-- A return of another length: not the pattern.
#guard !appendsOk (ctor "" "evm_mcopy v13 v36 32.i256" "evm_return v9 v2")
-- A second definition of the runtime size `v2`: refused by `knownOk`.
#guard !appendsOk (ctor "        v2.i256 = add v80 0.i256;\n" "evm_mcopy v13 v36 32.i256" "evm_return v9 v80")
-- The appended length differs from the one added to the size: `knownOk` refuses `n`'s value.
#guard !appendsOk (ctor "" "evm_mcopy v13 v36 64.i256" "evm_return v9 v80")

end Fe.Sonatina.Stage3.Place.DeployAppendTests
