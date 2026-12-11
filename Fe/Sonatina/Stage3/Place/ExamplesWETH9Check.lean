import Fe.Sonatina.CheckSpills
import Fe.Sonatina.Stage3.Place.ExamplesWETH9Fixture

/-! # Slice 1 on WETH9 (`-O0`): byte checker (`Check.checkSpills`)

Checks the runtime section's 231 functions in six chunks so the kernel's reduction cache is
reclaimed between chunks instead of accumulating across all functions at once.
-/

namespace Fe.Sonatina.Stage3.Place.Examples

open Fe.Sonatina

private theorem WETH9.noSpills : WETH9.s.noSpills = true := by decide +kernel

private theorem WETH9.entries_eq :
    Check.entries WETH9.s =
      [("init", "contract_init_root_WETH9"), ("runtime", "contract_runtime_root_WETH9")] := by
  decide +kernel

private theorem WETH9.check_init :
    (Check.checkEntry WETH9.s (fun _ => []) "init" "contract_init_root_WETH9").isOk = true := by
  decide +kernel

private theorem WETH9.check_rt_hdr :
    Check.checkEntryHeader WETH9.s "runtime" "contract_runtime_root_WETH9" = true := by
  decide +kernel

private theorem WETH9.check_rt_cov :
    Check.checkEntryCovers WETH9.s "runtime"
      [(0, 40), (40, 80), (80, 120), (120, 160), (160, 200), (200, 231)] = true := by
  decide +kernel

private theorem WETH9.check_rt_0 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 0 40 =
      true := by decide +kernel

private theorem WETH9.check_rt_1 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 40 80 =
      true := by decide +kernel

private theorem WETH9.check_rt_2 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 80 120 =
      true := by decide +kernel

private theorem WETH9.check_rt_3 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 120 160 =
      true := by decide +kernel

private theorem WETH9.check_rt_4 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 160 200 =
      true := by decide +kernel

private theorem WETH9.check_rt_5 :
    Check.checkEntryRange WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9" 200 231 =
      true := by decide +kernel

private theorem WETH9.check_rt :
    (Check.checkEntry WETH9.s (fun _ => []) "runtime" "contract_runtime_root_WETH9").isOk = true :=
  Check.checkEntry_of_ranges WETH9.check_rt_hdr WETH9.check_rt_cov fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact WETH9.check_rt_0
    · exact WETH9.check_rt_1
    · exact WETH9.check_rt_2
    · exact WETH9.check_rt_3
    · exact WETH9.check_rt_4
    · exact WETH9.check_rt_5

theorem WETH9.check : Check.checkSpills WETH9.s = true := by
  unfold Check.checkSpills
  simp only [WETH9.noSpills, ↓reduceIte]
  refine Check.checkWith_of_entries (by decide +kernel) fun p hp => ?_
  rw [WETH9.entries_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact WETH9.check_init
  · exact WETH9.check_rt

end Fe.Sonatina.Stage3.Place.Examples
