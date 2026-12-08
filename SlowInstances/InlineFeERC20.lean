import Fe.Sonatina.Stage3.Steps.InlineInstance

/-!
# The inliner's checker in the kernel: FeERC20 at `inline1` (`s4/inline`)

`FeERC20.modopt_check : ModOpt.check FeERC20.U FeERC20.M FeERC20.mo [] [] = true`, by `inline_instance`, for FeERC20
compiled with the one-round module schedule `Inline, DeadFuncElim` (`inline1`, fixture
`Fe/Sonatina/Stage3/Steps/ModTests/FeERC20.inline1.sidecar.json` from `s4/cutover/first15/inline1/FeERC20`): the module
optimizer's slice alone, not `slice3g_sound`.  The `inline` pass inlines 291 call sites into 22 callers and drops 123
functions.  About 775 s and 9.4 GB on mb16: this library is not among the default targets; build it with
`lake build SlowInstances`.
-/

namespace SlowInstances.InlineFeERC20

-- The fixture's terms are deep lists: the elaborator's recursion limit, not the kernel's check.
set_option maxRecDepth 1000000

inline_instance FeERC20 "Fe/Sonatina/Stage3/Steps/ModTests/FeERC20.inline1.sidecar.json"

end SlowInstances.InlineFeERC20
