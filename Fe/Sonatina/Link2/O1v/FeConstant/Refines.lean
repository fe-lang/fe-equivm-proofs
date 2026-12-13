import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.GroupWitness
import Fe.Sonatina.Link2.O1v.FeConstant.Code
import Fe.Sonatina.Link2.O1v.FeConstant.ValidateInit
import Fe.Sonatina.Link2.O1v.FeConstant.ValidateRuntime
import Fe.Sonatina.Link2.O1v.FeConstant.CheckSpills
import Fe.Sonatina.Link2.O1v.FeConstant.PlaceCheck
import Fe.Sonatina.Link2.O1v.FeConstant.DeployCheck
import Fe.Sonatina.Link2.O1v.FeConstant.S13Check
import Fe.Sonatina.Link2.O1v.FeConstant.PreCheck
import Fe.Sonatina.Link2.O1v.FeConstant.MemCheck
import Fe.Sonatina.Link2.O1v.FeConstant.EarlyCheck
import Fe.Sonatina.Link2.O1v.FeConstant.HeadCheck
import Fe.Sonatina.Link2.O1v.FeConstant.FrontCheck
import Fe.Sonatina.Link2.O1v.FeConstant.SelectCheck
import Fe.Sonatina.Link2.O1v.FeConstant.EarlyWit_5

namespace Fe.Link2.O1v.FeConstant

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

theorem mem_refines : ObjRefinesQ (s.code "runtime") (s.code "init") (mem.before (pre.before before)) (pre.before before) :=
  Mem.check_sound _ _ (Mem.check_of_checkCore mem_check_core mem_raw_len mem_raw_empty)

theorem early_refines : ObjRefinesQ (s.code "runtime") (s.code "init") (early.before (mem.before (pre.before before))) (mem.before (pre.before before)) :=
  Early.refines_of_core_and_group _ _ early_check_core (Group.refines_of_nonActiveEmpty early_agg_nonactive (Group.AllStepRefines.cons (Group.checkStepWitness_sound _ _ early_agg_wit_5) (Group.AllStepRefines.nil _ _ _ _)))

theorem front_check : Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) = true :=
  Early.Front.check_of_checkCore front_check_core front_cr_len front_cr_empty

theorem validate : s.validate = true := by
  rw [Sidecar.validate, validate_runtime, validate_init, Bool.and_self]

theorem refines_bin_ir :
    RefinesOnH .P1 runtimeBin (Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 initBin (Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  rw [← code_runtime, ← code_init]
  exact slice3f_sound_with_refines validate check_spills place_check s13_check pre_check mem_refines
    early_refines head_check front_check select_check

theorem deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)
    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)
    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (code = runtimeBin) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).Deploy args I (World.init σ A feed) .ub ∨
        (Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).Deploy args I (World.init σ A feed) .exhausted) := by
  rw [← code_init] at hI
  rw [← code_runtime]
  refine Or.imp_left tail_zero ?_
  exact slice3f_deploy_code_with_refines validate check_spills place_check deploy_tail s13_check
    pre_check mem_refines early_refines head_check front_check select_check hI ho hperm hcf hcs hx

theorem globalsRead_ir :
    (Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).runtime.GlobalsRead runtimeBin ∧
      (Object.ofModule ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols).init.GlobalsRead initBin := by
  rw [← code_runtime, ← code_init]
  exact slice3f_globalsRead_with (r := pre) (m := mem) (e := early) (d := head) (f := front)
    place_check s13_check head_check front_check select_check

end Fe.Link2.O1v.FeConstant
