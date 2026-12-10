import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.MemCheckPure

/-!
# WETH9 at `-O1`: the memory legalization and the raw memory cleanup (`Mem.check`), in the kernel

Places 41 to 65: core passes and pure group passes run in `MemCheckPure`; only `gvn` (index 3) and
`range_branch_simplify` (index 10) run here.
-/

namespace Fe.Sonatina.Stage3.Place.O1Examples

private theorem WETH9.mem_raw_heavy :
    Group.checkPassIndices Group.rawPasses [3, 10] WETH9.mem.rawMemoryCleanup
      (WETH9.pre.before WETH9.before) = true := by
  decide +kernel

theorem WETH9.mem_check : Mem.check WETH9.mem (WETH9.pre.before WETH9.before) = true :=
  Mem.check_of_parts WETH9.mem_core
    (Group.check_raw_of_split WETH9.mem_raw_len WETH9.mem_raw_non WETH9.mem_raw_pure WETH9.mem_raw_heavy)

end Fe.Sonatina.Stage3.Place.O1Examples
