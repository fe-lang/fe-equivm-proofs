import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Slice3b

/-!
# S13 in the kernel

`s13_fixture name "sidecar"` defines `name.before` and `name.after : H.Object`, the object before
the last edge split (`S13.objectsOf`) and the handover object `source_ir` gives, `name.pre :
Pre.Rec`, the record of the four earlier passes, `name.mem : Mem.Rec`, the record of the four
steps of the memory legalization, and `name.early : Early.Rec`, the record of the five early passes
after `evm_legalize`, `name.head : Early.Head.Rec`, the record of `expand_abi`, `prune_funcs` and `evm_legalize`, and `name.front :
Early.Front.Rec`, the record of the thirteen passes `constref_specialize` (six passes) to `obj_lower`, from a sidecar file of version 12 (path from the project root).  `FeConstant.s13_runtime`: the kernel decides `S13.secCheck` of FeConstant's runtime
section (corpus v20, `-O0`; 52 functions, 5 of them split), and `FeERC20.s13_runtime` of FeERC20's
(125 functions, 11 of them split): the kernel's type checking takes about 0.6 s and 2.4 s
(`s3/slice2/HANDOFF.md`, "Review 38 follow-ups", has the measurements).

`FeConstant.refines_h0` ends at the object before `fold_fresh`: FeConstant's four early passes
changed nothing, so `FeConstant.pre` is four empty pairs of lists, `Pre.check` decides it by reading
them (it is given the object `FeConstant.before`, which an empty pass never forces), and
`Pre.check_sound` and `S13.check_sound` give `ObjRefinesQ rc ic (FeConstant.pre.before FeConstant.before)
FeConstant.after`.  The object before `fold_fresh` is not built by the kernel: it is `Rec.before` of
the record and the one object `FeConstant.before`, and equal to it by `Pre.Rec.before_of_isEmpty`
(`HSection.update_nil`), not by comparing two objects.

FeConstant's memory legalization is not empty (17 functions in the runtime): `FeConstant.mem_check`
is the kernel deciding `Mem.check` of its record, whose composite step `MemLeg.checkUpdate` checks
function by function (tier 2b), and `FeConstant.refines_h00` ends at the object before the memory
legalization, `FeConstant.mem.before (FeConstant.pre.before FeConstant.before)`: the 17 functions
`legalize_edge_split` left with aggregates, put back into the object before `fold_fresh`.
`StorageOther` is the one `-O0` sidecar of corpus v18 with no memory-legalization work
(`top265-O0/storage_layout_agreement/Other`: three functions, no step in any of the nine passes from `legalize_edge_split` on):
`StorageOther.refines_h00` ends at the same object, `Mem.Rec.before` of the empty record and
`Pre.Rec.before` of the empty one, neither of which the kernel builds (`StorageOther.h00_eq` is the
equality by `Rec.before_of_isEmpty`).  `S13ExamplesBin.lean` takes FeConstant's bytes to that object.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Lean Elab Command Fe.Sonatina Fe.Sonatina.H

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

deriving instance Lean.ToExpr for Pre.Changed
deriving instance Lean.ToExpr for Pre.Rec
deriving instance Lean.ToExpr for Prune.Dropped
deriving instance Lean.ToExpr for Clone.Fn
deriving instance Lean.ToExpr for Clone.Added
deriving instance Lean.ToExpr for Group.Sub
deriving instance Lean.ToExpr for Group.Changed
deriving instance Lean.ToExpr for Early.Head.Slot
deriving instance Lean.ToExpr for Mem.Rec
deriving instance Lean.ToExpr for Early.Rec
deriving instance Lean.ToExpr for Early.Head.Decls
deriving instance Lean.ToExpr for Early.Head.DChanged
deriving instance Lean.ToExpr for Early.Head.Rec
deriving instance Lean.ToExpr for Early.Front.Rec

/-- `s13_fixture name "sidecar"`. -/
elab "s13_fixture " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match objectsOf text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok (f, d, e, m, r, h, h') =>
    let n := (← getCurrNamespace) ++ name.getId
    defConst (n ++ `front) (mkConst ``Early.Front.Rec) (toExpr f)
    defConst (n ++ `head) (mkConst ``Early.Head.Rec) (toExpr d)
    defConst (n ++ `early) (mkConst ``Early.Rec) (toExpr e)
    defConst (n ++ `mem) (mkConst ``Mem.Rec) (toExpr m)
    defConst (n ++ `pre) (mkConst ``Pre.Rec) (toExpr r)
    defConst (n ++ `before) (mkConst ``H.Object) (toExpr h)
    defConst (n ++ `after) (mkConst ``H.Object) (toExpr h')

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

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

/-- FeConstant's object before `fold_fresh` is the one before the split. -/
theorem FeConstant.h0_eq : FeConstant.pre.before FeConstant.before = FeConstant.before :=
  Pre.Rec.before_of_isEmpty FeConstant.pre_isEmpty _

/-- The object before `fold_fresh` refines to the handover object `source_ir` gives. -/
theorem FeConstant.refines_h0 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeConstant.pre.before FeConstant.before) FeConstant.after :=
  (Pre.check_sound rc ic FeConstant.pre_check).trans (S13.check_sound rc ic FeConstant.s13_check)

/-- FeConstant's memory legalization changed 17 functions of the runtime: `Mem.check` accepts the
record, the composite step by `MemLeg.checkUpdate`, run by the kernel on the object after the step
(the pre-`fold_fresh` object, FeConstant's four early passes being empty, `Pre.check` the same). -/
theorem FeConstant.mem_check :
    Mem.check FeConstant.mem (FeConstant.pre.before FeConstant.before) = true := by
  rw [FeConstant.h0_eq]
  decide +kernel

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem FeConstant.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) FeConstant.after :=
  (Mem.check_sound rc ic FeConstant.mem_check).trans (FeConstant.refines_h0 rc ic)

s13_fixture FeERC20 "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"

theorem FeERC20.s13_runtime :
    secCheck FeERC20.before.runtime FeERC20.after.runtime = true := by
  decide +kernel

/-- FeERC20's four early passes changed nothing: the kernel reads the four pairs of empty lists. -/
theorem FeERC20.pre_check : Pre.check FeERC20.pre FeERC20.before = true := by
  decide +kernel

theorem FeERC20.pre_isEmpty : FeERC20.pre.isEmpty = true := by decide +kernel

theorem FeERC20.s13_check : check FeERC20.before FeERC20.after = true := by
  decide +kernel

/-- FeERC20's object before `fold_fresh` is the one before the split. -/
theorem FeERC20.h0_eq : FeERC20.pre.before FeERC20.before = FeERC20.before :=
  Pre.Rec.before_of_isEmpty FeERC20.pre_isEmpty _

/-- The object before `fold_fresh` refines to the handover object `source_ir` gives. -/
theorem FeERC20.refines_h0 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeERC20.pre.before FeERC20.before) FeERC20.after :=
  (Pre.check_sound rc ic FeERC20.pre_check).trans (S13.check_sound rc ic FeERC20.s13_check)

/-- FeERC20's memory legalization changed 75 functions: `Mem.check` accepts the record, the
composite step by `MemLeg.checkUpdate` (tier 2b: nested aggregates, aggregate `extract_value`s, aggregate `mload`s), run
by the kernel on the object after the step. -/
theorem FeERC20.mem_check :
    Mem.check FeERC20.mem (FeERC20.pre.before FeERC20.before) = true := by
  rw [FeERC20.h0_eq]
  decide +kernel

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem FeERC20.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) FeERC20.after :=
  (Mem.check_sound rc ic FeERC20.mem_check).trans (FeERC20.refines_h0 rc ic)

s13_fixture StorageOther "Fe/Sonatina/Stage3/Steps/S13Tests/StorageOther.O0.sidecar.json"

/-- No step of the memory legalization changed a function of this contract: the kernel reads three
pairs of empty lists, and `StorageOther.pre.before StorageOther.before` is never built. -/
theorem StorageOther.mem_check :
    Mem.check StorageOther.mem (StorageOther.pre.before StorageOther.before) = true := by
  decide +kernel

theorem StorageOther.mem_isEmpty : StorageOther.mem.isEmpty = true := by decide +kernel

theorem StorageOther.pre_check : Pre.check StorageOther.pre StorageOther.before = true := by
  decide +kernel

theorem StorageOther.pre_isEmpty : StorageOther.pre.isEmpty = true := by decide +kernel

theorem StorageOther.s13_check : check StorageOther.before StorageOther.after = true := by
  decide +kernel

/-- The object before the memory legalization is the one before the split. -/
theorem StorageOther.h00_eq :
    StorageOther.mem.before (StorageOther.pre.before StorageOther.before) = StorageOther.before := by
  rw [Mem.Rec.before_of_isEmpty StorageOther.mem_isEmpty,
    Pre.Rec.before_of_isEmpty StorageOther.pre_isEmpty]

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem StorageOther.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (StorageOther.mem.before (StorageOther.pre.before StorageOther.before))
      StorageOther.after :=
  (Mem.check_sound rc ic StorageOther.mem_check).trans
    ((Pre.check_sound rc ic StorageOther.pre_check).trans (S13.check_sound rc ic StorageOther.s13_check))

/-! ## Constant globals

`secCheck` compares the two sections' globals with `==`.  A `BEq` derived for the nested inductive
`GInit` is `partial`, hence opaque, and stops the kernel on any section that declares a global;
`==` on `GInit` and `HGlobal` is `instBEqOfDecidableEq` of their `DecidableEq`, which the kernel
evaluates.  The fixtures declare no global, so these add some to both sides: an array, and a struct
that holds an array. -/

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
