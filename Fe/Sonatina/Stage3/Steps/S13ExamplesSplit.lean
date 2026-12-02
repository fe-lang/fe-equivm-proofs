import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# `legalize_edge_split` in the kernel

`Response` is `top265-O0/typed_call_returns/Response` at corpus v16 (`S13Tests/Response.O0.sidecar.json`),
the smallest `-O0` sidecar whose record has a `legalize_edge_split` step: `downcast` of the runtime
section, a function with an aggregate `phi`, four of whose critical edges the compiler splits.  The
kernel decides `Mem.checkLegalizeEdgeSplit` of that step on the object after it, and
`Mem.checkLegalizeEdgeSplit_sound` says the object before the step, the listed function put back, is
refined by the object after it.  (`Mem.check` refuses the whole record at `mem_legalize`, which has no
checker for an aggregate `phi` yet.)
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixture's terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture Response "Fe/Sonatina/Stage3/Steps/S13Tests/Response.O0.sidecar.json"

/-- The object after `legalize_edge_split`: the one before `fold_fresh`, with the functions the two
later steps list put back as they were after it. -/
def Response.afterSplit : H.Object :=
  Response.mem.memLegalize.before (Response.mem.rawMemoryCleanup.before (Response.pre.before Response.before))

/-- `legalize_edge_split` of Response: `downcast`, with its aggregate `phi`, is an edge split of the
function `lowered` has. -/
theorem Response.les_check :
    Mem.checkLegalizeEdgeSplit Response.afterSplit Response.mem.legalizeEdgeSplit = true := by
  decide +kernel

/-- The object before the step refines the one after it. -/
theorem Response.les_refines :
    ObjRefines (Response.mem.legalizeEdgeSplit.before Response.afterSplit) Response.afterSplit :=
  Mem.checkLegalizeEdgeSplit_sound Response.les_check

end Fe.Sonatina.Stage3.Place.S13.Examples
