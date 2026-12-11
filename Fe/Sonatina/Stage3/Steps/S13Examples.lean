import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.S13FixtureElab
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Slice3b
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeConstant
import Fe.Sonatina.Stage3.Steps.S13ExamplesFeERC20
import Fe.Sonatina.Stage3.Steps.S13ExamplesSOCheck

/-!
# S13 in the kernel

`s13_fixture name "sidecar"` defines `name.before` and `name.after : H.Object`, the object before
the last edge split (`S13.objectsOf`) and the handover object `source_ir` gives, `name.pre :
Pre.Rec`, the record of the four earlier passes, `name.mem : Mem.Rec`, the record of the four
steps of the memory legalization, and `name.early : Early.Rec`, the record of the five early passes
after `evm_legalize`, `name.head : Early.Head.Rec`, the record of `expand_abi`, `prune_funcs` and `evm_legalize`, and `name.front :
Early.Front.Rec`, the record of the thirteen passes `constref_specialize` (six passes) to `obj_lower`, from a sidecar file of version 13 (path from the project root).

Each contract's fixture and kernel checks live in lightweight sibling modules (`S13ExamplesFeConstant`,
`S13ExamplesFeERC20`, `S13ExamplesSOCheck`) so they run without importing `Slice3b.lean`, `H.Sem`,
`EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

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
  exact Mem.check_of_checkCore FeConstant.mem_core FeConstant.mem_raw_len FeConstant.mem_raw_empty

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem FeConstant.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeConstant.mem.before (FeConstant.pre.before FeConstant.before)) FeConstant.after :=
  (Mem.check_sound rc ic FeConstant.mem_check).trans (FeConstant.refines_h0 rc ic)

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
  exact Mem.check_of_checkCore FeERC20.mem_core FeERC20.mem_raw_len FeERC20.mem_raw_empty

/-- The object before the memory legalization refines to the handover object `source_ir` gives. -/
theorem FeERC20.refines_h00 (rc ic : ByteArray) :
    ObjRefinesQ rc ic (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)) FeERC20.after :=
  (Mem.check_sound rc ic FeERC20.mem_check).trans (FeERC20.refines_h0 rc ic)

/-- No step of the memory legalization changed a function of this contract: the kernel reads three
pairs of empty lists, and `StorageOther.pre.before StorageOther.before` is never built. -/
theorem StorageOther.mem_check :
    Mem.check StorageOther.mem (StorageOther.pre.before StorageOther.before) = true :=
  Mem.check_of_checkCore StorageOther.mem_core StorageOther.mem_raw_len StorageOther.mem_raw_empty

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

end Fe.Sonatina.Stage3.Place.S13.Examples
