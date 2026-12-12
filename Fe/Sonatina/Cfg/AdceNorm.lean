import Fe.Sonatina.Cfg.AdceNormCheck
import Fe.Sonatina.Cfg.AdceAllocVia
import Fe.Sonatina.Cfg.CollapseSim

/-!
# The dead code elimination pass `evm_legalize_adce` in one check (`s3/adce3`)

`AdceSolver::run_dce` and the `CfgCleanup` that ends it do four things at once: they remove dead statements
and phis, remove dead `alloca`s, retarget the edges into the dead blocks, and make a `br` or `br_table`
whose targets became one block a `jump` (`modify_branch`, `replace_succ_allow_existing_pred`).  The hops
that check each of them are proved:

* `AdceH.checkFunc` (`Rel.eqSub`): dead statements and phis removed, the blocks, terminators and
  `alloca`s kept;
* `Collapse.checkFunc` (`Rel.eq`): a branch whose targets reach one block through empty blocks is a `jump`
  to it;
* `checkTunnelH` (`Rel.eq`): the empty blocks the output lacks are removed, the edges into them
  retargeted;
* `AdceAlloc.checkFunc` (`Rel.injLeSub`): dead `alloca`s and `evm_malloc`s removed.

`checkFunc structs globals f f'` runs them in rounds, each one hop, from the input `f` to an intermediate function `g`
that the output is the removal of the empty blocks and the dead `alloca`s and `evm_malloc`s of.  A round collapses the
branches that the output has as jumps, or that lie in a block it lacks, whose targets reach one block now
(`collapseStep?`); if there is none, it removes the statements and phis that the output does not define and
nothing left names (`deadStep?`); if there is none, it ends (`finish`).  The functions between the hops are
inferred from the pair, untrusted; every hop is checked by its own proved checker, and the soundness of the
whole is their composition (`FuncSim.trans_eqWith`, `FuncSim.trans_inj_eq`).  A region the pass removes, a
dead diamond or a chain of `br_table`s, takes a round per level: the branch of the innermost block collapses
and its statements go, then the block that branched to it collapses, and so on; a pair with no collapse is
the one round of `AdceVia`.

`finish`: the output is `g` without its empty blocks (`checkTunnelH g f'`) and, if `g` has dead `alloca`s, also
without them (`AdceAlloc.checkFunc`, at the injection).  `alloca`s and `evm_malloc`s stay in the intermediate functions until
then, because removing one needs the injection (`Rel.injLeSub`), which does not compose with another injection
hop; so a removed block that has an allocation is refused.  The cost the kernel pays on a pair with no collapse
is `AdceH.checkFunc`'s (`hPre` and the merge of the statements) and `checkTunnelH`'s, as `AdceVia`'s, plus
the inference, which compares the statements by their results and no further.
-/

namespace Fe.Sonatina.Cfg.AdceNorm

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps
open Fe.Sonatina.Cfg.AdceAlloc

/-! ## Soundness -/

theorem finish_sound {structs : List (String × List Ty)} {f' g : HFunc}
    (h : finish structs f' g = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' g := by
  unfold finish at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact FuncSim.trans_inj_eq (AdceAlloc.checkFunc_sound h.1 c I hc) (tunnelH_funcSim h.2 c I)
  · exact FuncSim.trans_inj_eq (FuncSim.refl (fundInjLeSub c I) f') (tunnelH_funcSim h c I)

theorem go_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f' : HFunc}
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    ∀ (n : Nat) (g : HFunc), go structs globals f' n g = true → FuncSim (HLang c I) (Rel.injLeSub c I) f' g
  | 0, _, h => by simp [go] at h
  | n + 1, g, h => by
    unfold go at h
    rcases hcol : collapseStep? g f' with _ | c'
    · rw [hcol] at h
      simp only at h
      rcases hd : deadStep? g f' with _ | d
      · rw [hd] at h
        exact finish_sound h c I hc
      · rw [hd] at h
        simp only [Bool.and_eq_true] at h
        exact FuncSim.trans_inj_eq (go_sound c I hc hg n d h.2) (AdceH.checkFunc_sound h.1 c I hc hg)
    · rw [hcol] at h
      simp only [Bool.and_eq_true] at h
      exact FuncSim.trans_inj_eq (go_sound c I hc hg n c' h.2) (Collapse.collapse_funcSim h.1 c I)

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' f :=
  go_sound c I hc hg _ _ h

/-- Soundness of `goWithDom`. -/
theorem goWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f' : HFunc}
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    ∀ (doms : List Steps.DomTree) (n : Nat) (g : HFunc),
      goWithDom structs globals f' doms n g = true → FuncSim (HLang c I) (Rel.injLeSub c I) f' g
  | _, 0, _, h => by simp [goWithDom] at h
  | doms, n + 1, g, h => by
    unfold goWithDom at h
    rcases hcol : collapseStep? g f' with _ | c'
    · rw [hcol] at h
      simp only at h
      rcases hd : deadStep? g f' with _ | d
      · rw [hd] at h
        exact finish_sound h c I hc
      · rw [hd] at h
        cases doms with
        | nil =>
          simp only [Bool.and_eq_true] at h
          exact FuncSim.trans_inj_eq (goWithDom_sound c I hc hg [] n d h.2) (AdceH.checkFunc_sound h.1 c I hc hg)
        | cons T rest =>
          simp only [Bool.and_eq_true] at h
          exact FuncSim.trans_inj_eq (goWithDom_sound c I hc hg rest n d h.2) (AdceH.checkFuncWithDom_sound h.1 c I hc hg)
    · rw [hcol] at h
      simp only [Bool.and_eq_true] at h
      exact FuncSim.trans_inj_eq (goWithDom_sound c I hc hg doms n c' h.2) (Collapse.collapse_funcSim h.1 c I)

/-- Soundness of `checkFuncWithDom`. -/
theorem checkFuncWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {doms : List Steps.DomTree} {f f' : HFunc} (h : checkFuncWithDom structs globals doms f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' f :=
  goWithDom_sound c I hc hg doms _ _ h

end Fe.Sonatina.Cfg.AdceNorm
