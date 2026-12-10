import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.S13Check
import Fe.Sonatina.Stage3.Steps.PreCheck
import Fe.Sonatina.Stage3.Steps.MemCheck

/-!
# S13 fixture and kernel checks on FeConstant (`-O0`)

Split out of `S13Examples.lean` so `FeConstant`'s fixture and kernel checks run without importing
`Slice3b.lean`, `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

s13_fixture FeConstant "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json"

theorem FeConstant.s13_runtime :
    secCheck FeConstant.before.runtime FeConstant.after.runtime = true := by
  decide +kernel

/-- No pass before the split changed a function of FeConstant: the kernel reads the four pairs of
empty lists. -/
theorem FeConstant.pre_check : Pre.check FeConstant.pre FeConstant.before = true := by
  decide +kernel

theorem FeConstant.pre_isEmpty : FeConstant.pre.isEmpty = true := by decide +kernel

theorem FeConstant.s13_check : check FeConstant.before FeConstant.after = true := by
  decide +kernel

theorem FeConstant.mem_core : Mem.checkCore FeConstant.mem FeConstant.before = true := by
  decide +kernel

theorem FeConstant.mem_raw_len : FeConstant.mem.rawMemoryCleanup.length = 22 := by
  decide +kernel

theorem FeConstant.mem_raw_empty : Group.allEmpty FeConstant.mem.rawMemoryCleanup = true := by
  decide +kernel

/-! ## Constant globals -/

/-- `GInit` is nested, so `==` goes through lists of `GInit`. -/
example : (GInit.array [.int 1, .struct [.int 2, .array [.int (-3)]]] ==
    GInit.array [.int 1, .struct [.int 2, .array [.int (-3)]]]) = true := by
  decide +kernel

example : (GInit.array [.int 1, .struct [.int 2, .array [.int (-3)]]] ==
    GInit.array [.int 1, .struct [.int 2, .array [.int 3]]]) = false := by
  decide +kernel

example : (GInit.array [.int 1] == GInit.struct [.int 1]) = false := by decide +kernel
example : (GInit.array [.int 1] == GInit.array [.int 1, .int 1]) = false := by decide +kernel
example : (GInit.int 1 == GInit.int 2) = false := by decide +kernel

/-- `S` with the constant globals `gs`, in place of its module's. -/
def withGlobals (S : HSection) (gs : List HGlobal) : HSection :=
  { S with module := { S.module with globals := gs } }

def gArr : HGlobal := ⟨"$words", .array (.int 8) 3, .array [.int 1, .int (-2), .int 3]⟩
def gStr : HGlobal := ⟨"$pair", .struct "pair", .struct [.int 1, .array [.int 2, .int 3]]⟩
/-- `gStr` with one leaf, inside the array in the struct, changed. -/
def gStrLeaf : HGlobal := ⟨"$pair", .struct "pair", .struct [.int 1, .array [.int 2, .int 4]]⟩

example : (gArr == gArr && gStr == gStr) = true := by decide +kernel
example : (gStr == gStrLeaf) = false := by decide +kernel
example : (gArr == { gArr with ty := .array (.int 16) 3 }) = false := by decide +kernel
example : (gArr == { gArr with name := "$other" }) = false := by decide +kernel

/-- `==` on a module is kernel-evaluable with globals in it (`HModule` derives `BEq` from its
fields', `HGlobal`'s among them). -/
example : ((withGlobals FeConstant.before.runtime [gArr, gStr]).module ==
    (withGlobals FeConstant.before.runtime [gArr, gStr]).module) = true := by
  decide +kernel

example : ((withGlobals FeConstant.before.runtime [gArr, gStr]).module ==
    (withGlobals FeConstant.before.runtime [gArr, gStrLeaf]).module) = false := by
  decide +kernel

/-- The check accepts a section pair whose module declares globals, the same on both sides. -/
theorem FeConstant.s13_runtime_globals :
    secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
      (withGlobals FeConstant.after.runtime [gArr, gStr]) = true := by
  decide +kernel

/-- And the object pair, both sections (the constructor has no function to split). -/
theorem FeConstant.s13_object_globals :
    check { FeConstant.before with
        init := withGlobals FeConstant.before.init [gStr],
        runtime := withGlobals FeConstant.before.runtime [gArr, gStr] }
      { FeConstant.after with
        init := withGlobals FeConstant.after.init [gStr],
        runtime := withGlobals FeConstant.after.runtime [gArr, gStr] } = true := by
  decide +kernel

/-- Mutants: the two sides' globals differ, in a leaf nested in a struct and an array, in a type,
in a name, in their order, in their number, and in the constructor section only. -/
example : secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
    (withGlobals FeConstant.after.runtime [gArr, gStrLeaf]) = false := by decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
    (withGlobals FeConstant.after.runtime [gArr, { gStr with ty := .struct "other" }]) = false := by
  decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
    (withGlobals FeConstant.after.runtime [gArr, { gStr with name := "$other" }]) = false := by
  decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
    (withGlobals FeConstant.after.runtime [gStr, gArr]) = false := by decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr, gStr])
    (withGlobals FeConstant.after.runtime [gArr]) = false := by decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr])
    (withGlobals FeConstant.after.runtime [gArr, gStr]) = false := by decide +kernel

example : secCheck (withGlobals FeConstant.before.runtime [gArr])
    FeConstant.after.runtime = false := by decide +kernel

example : check { FeConstant.before with init := withGlobals FeConstant.before.init [gStr] }
    { FeConstant.after with init := withGlobals FeConstant.after.init [gStrLeaf] } = false := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
