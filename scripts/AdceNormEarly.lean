import Fe.Sonatina.Stage3.Steps.S13Examples
import Fe.Sonatina.Stage3.Steps.AdceNorm

/-!
# The kernel's cost of pass 12 in the frame (`s3/adce3`)

`lake lean scripts/AdceNormEarly.lean`: the check of `evm_legalize_adce` on FeERC20's record (corpus v18, `-O0`),
as `Early.check` runs it: `Early.checkAdce` (the pair check the frame used: `AdceH`, or `AdceVia` where the block list
changed) and `AdceNorm.checkUpdate`, each given the object after the pass (`h₁`) and the functions the pass lists, with
the section lookups by name.  `set_option profiler true` prints the time of each.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Fe.Sonatina Fe.Sonatina.H

set_option maxRecDepth 1000000

/-- The object after `evm_legalize_adce`: the one before the memory legalization with the later passes' functions
    put back. -/
def FeERC20.h₁ : H.Object :=
  let e := FeERC20.early
  e.evmLegalizeCfgCleanup.before (e.postEvmLegalizeCfgCleanup.before (e.aggregateCleanup.before
    (e.postValidatePrune.before (FeERC20.mem.before (FeERC20.pre.before FeERC20.before)))))

set_option Elab.async false
set_option profiler true
set_option profiler.threshold 50

#eval IO.println "--- the frame's check of pass 12"

theorem FeERC20.old_adce : Early.checkAdce FeERC20.h₁ FeERC20.early.evmLegalizeAdce = true := by
  decide +kernel

#eval IO.println "--- AdceNorm.checkUpdate"

theorem FeERC20.new_adce : AdceNorm.checkUpdate FeERC20.h₁ FeERC20.early.evmLegalizeAdce.init
    FeERC20.early.evmLegalizeAdce.runtime = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
