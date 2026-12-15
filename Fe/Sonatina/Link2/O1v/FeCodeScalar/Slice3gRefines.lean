import Fe.Sonatina.Stage3.Steps.Slice3g
import Fe.Sonatina.Link2.O1v.FeCodeScalar.Refines
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModOptChain

namespace Fe.Link2.O1v.FeCodeScalar

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

theorem refines_bin_unopt :
    RefinesOnH .P1 runtimeBin (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 initBin (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← code_runtime, ← code_init]
  exact slice3g_sound_of_refines_full validate check_spills place_check s13_check pre_check mem_refines
    early_refines head_check front_check select_check (by rw [code_runtime, code_init]; exact modopt_refines)

theorem deploy_code_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = runtimeBin ++ tail ∧ tail.size = 32) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← code_init] at hI
  rw [← code_runtime]
  exact slice3g_deploy_code_of_refines_full validate check_spills place_check deploy_tail s13_check
    pre_check mem_refines early_refines head_check front_check select_check
    (by rw [code_runtime, code_init]; exact modopt_refines) hI ho hperm hcf hcs hx

theorem deployed_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,
      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = runtimeBin ++ tail ∧ tail.size = 32) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1 (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols) σ₁ σ₁₀ g₁ A₁ I₁) := by
  rw [← code_init] at hI
  rw [← code_runtime]
  exact slice3g_deployed_of_refines_full validate check_spills place_check s13_check
    pre_check mem_refines early_refines head_check front_check select_check
    (by rw [code_runtime, code_init]; exact modopt_refines) deploy_tail hI ho hperm hcf hcs hx

theorem globalsRead_unopt :
    (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).runtime.GlobalsRead runtimeBin ∧
      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).init.GlobalsRead initBin :=
  globalsRead_of_module_eq end_structs_eq.symm end_globals_eq.symm globalsRead_ir

end Fe.Link2.O1v.FeCodeScalar
