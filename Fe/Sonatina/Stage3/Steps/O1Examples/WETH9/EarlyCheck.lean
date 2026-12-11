import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.EarlyCheckPure

/-!
# WETH9 at `-O1`: the early passes after `evm_legalize` (`Early.check`), in the kernel

Places 16 to 40: core passes and pure group passes run in `EarlyCheckPure`; only `known_bits_simplify`
(indices 5, 17) runs here.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

private theorem WETH9.early_agg_heavy :
    Group.checkPassIndices Group.aggregatePasses [5, 17] WETH9.early.aggregateCleanup
      (WETH9.early.postValidatePrune.before (WETH9.mem.before (WETH9.pre.before WETH9.before))) = true := by
  decide +kernel

theorem WETH9.early_check :
    Early.check WETH9.early (WETH9.mem.before (WETH9.pre.before WETH9.before)) = true :=
  Early.check_of_parts WETH9.early_core
    (Group.check_aggregate_of_split WETH9.early_agg_len WETH9.early_agg_non WETH9.early_agg_pure WETH9.early_agg_heavy)

end Fe.Sonatina.Stage3.Place.O1Examples
