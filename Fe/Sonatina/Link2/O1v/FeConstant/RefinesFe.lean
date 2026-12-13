import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.O1v.FeConstant.Slice3gRefines
import Fe.Sonatina.Link2.O1v.FeConstant.Link2Check

namespace Fe.Link2.O1v.FeConstant

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

theorem code_read (args : ByteArray) : (initBin ++ args).readWithPadding 19 45 = runtimeBin := by
  obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read (Sidecar.deployTail_embeds deploy_tail)
  rw [link2_runtime_at] at hat
  cases hat
  rw [code_init, code_runtime] at hread
  exact hread args

private theorem si_runtime :
    (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols.lookup "&FeConstant_runtime" = some (19, 45) := by
  rw [(pipe_before_symbols front head early mem pre before).1]
  exact link2_si_runtime

theorem deploy_hrefines_fe :
    Fe.Link2.HRefinesDeployFe
      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
        (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
        (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols)
      (Fe.Link2.feModel P 64 45) initBin runtimeBin
      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  Fe.Link2.check_deploy_sound link2_check_ok link2_embed si_runtime code_read 64 45 [] _ _

theorem runtime_hrefines_fe :
    Fe.Link2.HRefinesFe
      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry
        (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols
        (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols)
      (Fe.Link2.feModel P 64 45) CalldataFits :=
  Fe.Link2.check_runtime_sound_all (fns := records) link2_check_ok _ _ 64 45 []

theorem deploy_refines_fe :
    RefinesDeployFutOn .P1 initBin runtimeBin (Fe.Link2.feModel P 64 45)
      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  refines_bin_unopt.2.toFe deploy_hrefines_fe

theorem runtime_refines_fe :
    RefinesOnFut .P1 runtimeBin (Fe.Link2.feModel P 64 45) CalldataFits :=
  refines_bin_unopt.1.toFe runtime_hrefines_fe link2_immutables link2_runtime_size

end Fe.Link2.O1v.FeConstant
