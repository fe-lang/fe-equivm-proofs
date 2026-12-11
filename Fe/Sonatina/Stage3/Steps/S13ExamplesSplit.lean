import Fe.Sonatina.Stage3.Steps.S13Examples

/-!
# `legalize_edge_split` and `mem_cfg_cleanup` in the kernel

`Response` is `top265-O0/typed_call_returns/Response` at corpus v18 (`S13Tests/Response.O0.sidecar.json`),
the smallest `-O0` sidecar whose record has a `legalize_edge_split` step: `downcast` of the runtime
section, a function with an aggregate `phi`, four of whose critical edges the compiler splits.  The
kernel decides `Mem.checkLegalizeEdgeSplit` of that step on the object after it, and
`Mem.checkLegalizeEdgeSplit_sound` says the object before the step, the listed function put back, is
refined by the object after it.  (`Mem.check` refuses the whole record at `mem_legalize`, which has no
checker for an aggregate `phi` yet.)

`ZeroOptionC` is `top265-O0/zero_option_result/C` (`S13Tests/ZeroOptionC.O0.sidecar.json`): two functions
of its runtime go through the split, the rewrite and its statement cleanup, and a `mem_cfg_cleanup` step
that removes the empty blocks left (`__C_recv_0_1`: two blocks, with a `phi` and a `br_table`
retargeted).  The kernel decides `Mem.checkMemCfgCleanup` of that step on the object after it (the one
before `raw_memory_cleanup`), and `Mem.checkMemCfgCleanup_sound` gives the refinement; so for its
`legalize_edge_split` step.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

-- The kernel checks the fixture's terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture Response "Fe/Sonatina/Stage3/Steps/S13Tests/Response.O0.sidecar.json"

/-- The object after `legalize_edge_split`: the one before `fold_fresh`, with the functions the two
later steps list put back as they were after it. -/
noncomputable def Response.afterSplit : H.Object :=
  Response.mem.memLegalize.before (Response.mem.memCfgCleanup.before
    (Group.before Response.mem.rawMemoryCleanup (Response.pre.before Response.before)))

/-- `legalize_edge_split` of Response: `downcast`, with its aggregate `phi`, is an edge split of the
function `lowered` has. -/
theorem Response.les_check :
    Mem.checkLegalizeEdgeSplit Response.afterSplit Response.mem.legalizeEdgeSplit = true := by
  decide +kernel

/-- The object before the step refines the one after it. -/
theorem Response.les_refines :
    ObjRefines (Response.mem.legalizeEdgeSplit.before Response.afterSplit) Response.afterSplit :=
  Mem.checkLegalizeEdgeSplit_sound Response.les_check

s13_fixture ZeroOptionC "Fe/Sonatina/Stage3/Steps/S13Tests/ZeroOptionC.O0.sidecar.json"

/-- The object after `mem_cfg_cleanup`: the one before `raw_memory_cleanup`. -/
noncomputable def ZeroOptionC.afterCfg : H.Object :=
  Group.before ZeroOptionC.mem.rawMemoryCleanup (ZeroOptionC.pre.before ZeroOptionC.before)

/-- The object after `legalize_edge_split`. -/
noncomputable def ZeroOptionC.afterSplit : H.Object :=
  ZeroOptionC.mem.memLegalize.before (ZeroOptionC.mem.memCfgCleanup.before ZeroOptionC.afterCfg)

/-- The two functions `mem_cfg_cleanup` lists are the functions of the object after it with their empty
blocks removed. -/
theorem ZeroOptionC.cfg_check :
    Mem.checkMemCfgCleanup ZeroOptionC.afterCfg ZeroOptionC.mem.memCfgCleanup = true := by
  decide +kernel

/-- The object before the step refines the one after it. -/
theorem ZeroOptionC.cfg_refines :
    ObjRefines (ZeroOptionC.mem.memCfgCleanup.before ZeroOptionC.afterCfg) ZeroOptionC.afterCfg :=
  Mem.checkMemCfgCleanup_sound ZeroOptionC.cfg_check

theorem ZeroOptionC.les_check :
    Mem.checkLegalizeEdgeSplit ZeroOptionC.afterSplit ZeroOptionC.mem.legalizeEdgeSplit = true := by
  decide +kernel

theorem ZeroOptionC.les_refines :
    ObjRefines (ZeroOptionC.mem.legalizeEdgeSplit.before ZeroOptionC.afterSplit) ZeroOptionC.afterSplit :=
  Mem.checkLegalizeEdgeSplit_sound ZeroOptionC.les_check

end Fe.Sonatina.Stage3.Place.S13.Examples
