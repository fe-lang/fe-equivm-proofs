import Fe.Sonatina.Stage3.Steps.InlineInstance

/-!
# The inliner's checker in the kernel: FeConstant at `inline1` (`s4/inline`)

`FeConstant.modopt_check : ModOpt.check FeConstant.U FeConstant.M FeConstant.mo [] [] = true`, by `inline_instance`, for
FeConstant compiled with the one-round module schedule `Inline, DeadFuncElim` (`inline1`, fixture
`ModTests/FeConstant.inline1.sidecar.json` from `s4/cutover/first15/inline1/FeConstant`): the module optimizer's slice
alone, its record taking the module `ir_unoptimized` to `ir`, not `slice3g_sound` (the checks of the passes below the
optimizer refuse at that schedule).  The record: `fold_fresh` changed nothing; the `inline` pass inlines 78 call sites (all
`full`) into 6 callers that remain, each site rebuilt from its witness and the callee as the earlier sites left it, and
drops the 48 functions `dead_func_elim` removes after it (moved into it); `dead_func_elim` then records nothing.  About
150 s and 6.7 GB on mb16, one kernel check per site.

FeERC20 at the same schedule (291 sites) is in the library `SlowInstances` (`lake build SlowInstances`), not built by
default: about 775 s and 9.4 GB.
-/

namespace Fe.Sonatina.Stage3.Place.Inline.Examples

-- The fixture's terms are deep lists: the elaborator's recursion limit, not the kernel's check.
set_option maxRecDepth 1000000

inline_instance FeConstant "Fe/Sonatina/Stage3/Steps/ModTests/FeConstant.inline1.sidecar.json"

end Fe.Sonatina.Stage3.Place.Inline.Examples
