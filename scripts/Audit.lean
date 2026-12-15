import FeProofs
import FeModel
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.ExamplesSpill
import Fe.Sonatina.Stage3.Place.ExamplesGlobals
import Fe.Sonatina.SpillCex
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.Slice3a
import Fe.Sonatina.Stage3.Steps.Slice3b
import Fe.Sonatina.Stage3.Steps.Slice3c
import Fe.Sonatina.Stage3.Steps.Slice3d
import Fe.Sonatina.Stage3.Steps.Slice3e
import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.S13ExamplesStorageOther
import Fe.Sonatina.Stage3.Steps.S13ExamplesIr
import Fe.Sonatina.Stage3.Steps.S13ExamplesIrWETH9
import Fe.Sonatina.Stage3.Steps.S13ExamplesConstData
import Fe.Sonatina.Stage3.Steps.S13ExamplesMultiToken
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.Refines
import Fe.Sonatina.Stage3.Steps.O1Examples.FeERC20.DeployCode
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.Refines
import Fe.Sonatina.Stage3.Steps.O1Examples.WETH9.DeployCode
import Fe.Sonatina.Stage3.Steps.O1Examples.FeCodeScalar.Deployed
import Fe.Sonatina.Stage3.Steps.S13ExamplesEarly
import Fe.Sonatina.Stage3.Steps.S13ExamplesEarlyWETH9
import Fe.Sonatina.Stage3.Steps.S13ExamplesEarlyIdentity
import Fe.Sonatina.Stage3.Steps.S13ExamplesHead
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.S11b
import Fe.Sonatina.Stage3.Steps.S11bKernel
import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.Stage3.Steps.BrCanonKernel
import Fe.Sonatina.Stage3.Steps.SigOptSound
import Fe.Sonatina.Stage3.Steps.SigOptKernel
import Fe.Sonatina.Stage3.Steps.ConstRefKernel
import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.BranchPruneKernel
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Stage3.Steps.SccpLoad
import Fe.Sonatina.Stage3.Steps.SccpAliasKernel
import Fe.Sonatina.Cfg.RenameDef
import Fe.Sonatina.Stage3.Steps.LicmHoist
import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.Stage3.Steps.LicmKernel
import Fe.Sonatina.Cfg.PreheaderSplit
import Fe.Sonatina.Stage3.Steps.LicmP
import Fe.Sonatina.Stage3.Steps.LicmPKernel
import Fe.Sonatina.Stage3.Steps.LicmIsZeroKernel
import Fe.Sonatina.Stage3.Steps.Gvn
import Fe.Sonatina.Stage3.Steps.GvnKernel
import Fe.Sonatina.Stage3.Steps.GvnPrune
import Fe.Sonatina.Stage3.Steps.GvnPruneKernel
import Fe.Sonatina.Stage3.Steps.GvnPureKernel
import Fe.Sonatina.Stage3.Steps.GvnRuleKernel
import Fe.Sonatina.Stage3.Steps.GvnPhiKernel
import Fe.Sonatina.Cfg.AddArith
import Fe.Sonatina.Stage3.Steps.Lsr
import Fe.Sonatina.Stage3.Steps.LsrKernel
import Fe.Sonatina.Stage3.Steps.LsrP
import Fe.Sonatina.Stage3.Steps.LsrPKernel
import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Stage3.Steps.LsKernel
import Fe.Sonatina.Stage3.Steps.LsKernelB
import Fe.Sonatina.Stage3.Steps.ObjLs
import Fe.Sonatina.Stage3.Steps.TrivPhiKernel
import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.Stage3.Steps.CleanupCut
import Fe.Sonatina.Stage3.Steps.BrCanonX
import Fe.Sonatina.Stage3.Steps.BranchPruneX
import Fe.Sonatina.Stage3.Steps.ScalarCanonKernel
import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.BranchPruneRangeKernel
import Fe.Sonatina.Stage3.Steps.RangeWordKernel
import Fe.Sonatina.Stage3.Steps.RangeRelKernel
import Fe.Sonatina.Stage3.Steps.KbGuardKernel
import Fe.Sonatina.Stage3.Steps.KbCodeKernel
import Fe.Sonatina.Stage3.Steps.KbDemandKernel
import Fe.EVM.CreateFits
import Fe.Sonatina.Cfg.BrConst
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Cfg.RelValidTests
import Fe.Sonatina.Stage3.Steps.ReuseWordTests
import Fe.Sonatina.Stage3.Steps.AliasGenVTests
import Fe.Sonatina.Stage3.Steps.AliasGenTests
import Fe.Sonatina.Cfg.InjH
import Fe.Sonatina.Cfg.InjW
import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.ConvInjW
import Fe.Sonatina.Cfg.ConvTests
import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.MiniAdceD
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.Cfg.DomFacts
import Fe.Sonatina.Stage3.Steps.MemLegSound
import Fe.Sonatina.Stage3.Steps.ExpandAbiTests
import Fe.Sonatina.Stage3.Steps.AdceHUpdate
import Fe.Sonatina.Stage3.Steps.S13ExamplesBin
import Fe.Sonatina.Stage3.Steps.S13ExamplesBinWETH9
import Fe.Sonatina.Stage3.Steps.S13ExamplesBinIdentity
import Fe.Sonatina.Stage3.Steps.S13ExamplesSplit
import Fe.Sonatina.Stage3.Steps.Tunnel
import Fe.Sonatina.Stage3.Steps.ReuseWord
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.AdceAlloc
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.EvmLegSec
import Fe.Sonatina.Stage3.Steps.ObjLowerTests
import Fe.Sonatina.Stage3.Steps.ObjByvalKernel
import Fe.Sonatina.Stage3.Steps.Unoptimized
import Fe.Sonatina.Stage3.Steps.Slice3g
import Fe.Sonatina.Stage3.Steps.InlineExamples
import Fe.Sonatina.Stage3.Steps.Cae
import Fe.Sonatina.Link2.Statement
import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.FeConstant
import Fe.Sonatina.Link2.O1v.FeConstant.DeployedFe
import Fe.Sonatina.Link2.O1v.FeCodeScalar.DeployedFe
import Fe.Sonatina.Link2.S1FeCodeScalar
import Fe.Sonatina.Link2.HeapHalt
import Fe.Sonatina.Link2.O1v.FeConstant.RefinesFe
import Fe.Sonatina.Link2.O1v.FeConstant.ProgramOk
import Fe.Sonatina.Link2.O1v.FeConstant.ProgramSpecCheck
import Fe.Sonatina.Link2.ProgramOk.EvmHost
import Fe.Sonatina.Term.FeConstant
import Fe.Sonatina.Term.FeERC20
import Fe.Sonatina.Link2.S1FeScalarStore
import Fe.Sonatina.Link2.S1FeConstant
import Fe.Sonatina.Link2.CallTests
import Fe.Sonatina.Link2.OpsTests
import Fe.Sonatina.Link2.BlocksTests
/-! Prints the axioms each capstone theorem depends on, in order of name, counting the
`native_decide` evaluations instead of listing them.  The capstones are each contract's Stele certificate
(`fe…ContractCorrect`), the refinement certificates (`fe…Refines…`), the conservation theorems
(`…conserves…`) and the invariants through every call and from deployment (`fe…Keeps…`,
`fe…Solvent…`), and the machine pipeline's theorems under `Fe.Sonatina` (`check_sound`,
`checkSpills_sound`, `machine_sound_proved` and its variants, `machine_sound_sidecar`,
`machine_sound_spills_sidecar`, their forms under the real feed (`…_fut`, `…_at`),
`StepKind.proved_sound`, each step kind's `…_stepSound`, the known-bits invariant `kb_reaches`
and `kb_point`, and the handover semantics' `runH_sound`, `runRuntime_sound`,
`runDeploy_sound`, `message_eq_core`, `createWith_eq_core`, and its composition with the real feed's
refinement, `Fe.EVM.RefinesDeployFut.toH`; Stage 3 Slice 1's
`place_lower_sound`, `place_sidecar_sound` and `slice1_sound`, with the deployed code
`slice1_deploy_runtime` and `slice1_deploy_code` (which take `Check.checkSpills`, so cover sidecars with memory
spills), the spill route's links, S-1 `spilled_run_execSp` (the instrumented run is an `ExecSp` run), S-2 `validate_execSp`
with the machine steps' simulations against `ExecSp` (`coalesceCopies_stepSp`, `edgeSplit_stepSp`, `cfgCleanup_stepSp`,
`branchCanon_stepSp`, `branchConditions_stepSp`, `sccpFold_stepSp`, `knownBitsSimplify_stepSp`,
`scalarCanonicalize_stepSp`, `gvnRewrite_stepSp`, `adce_stepSp`, `gvnPrune_stepSp`, `sccpPrune_stepSp`,
`lowerSwitches_stepSp`: every machine step kind; `noRetSp_execSp`: the summary table holds of `ExecSp`), from which
`stepSound_of_stepSp` (through `funcRef_of_funcSimSp`) gives their `…_stepSound` (with the counterexample `escape_breaks_funcRef`:
a simulation against `ExecSp` is not plain soundness under an oracle whose calls end in the
reserved panic, so the oracle's codes are renamed), S-3
`place_lower_sound_spills` (with its core `callPSp_execSp` and `fnOkSp_of`), the join `matches_spill`,
`spilled_section_implements`, `implementsH_runtime`, `implementsDeployH_init`, `implementsH_spilled`,
`refinesOnH_spilled` and `refinesDeployH_spilled`, H's `Object.runtime_noPanic` and `Object.deploy_noPanic`, the
counterexample `not_frameSafeAt` (the route replaces `FrameSafeAt`), and the instances `refines`, `refines_bin` and
`deploy_code` of `ExamplesSpill.Probe` and `ExamplesSpill.MultiToken` (a memory spill in the runtime), and its instances' `refines_bin` and
`deploy_code` for FeConstant and FeERC20, and `S13.Examples.FeConstant.refines_bin_h00`,
`S13.Examples.FeERC20.refines_bin_h00`, `S13.Examples.WETH9.refines_bin_h00` and `S13.Examples.Identity.refines_bin_h00` (the bytes to the IR
before the memory legalization), with
the deployment and globals links of Slice 3b instantiated at the same objects (`deploy_code_bin`,
`globalsRead_mem`); the transfer of a step under the conditions of the frame to the bytes (`RefinesOnH.of_frame`,
`RefinesDeployH.of_frame`, `ObjRefinesQ.deploy_excuse`); Slice 2a's `S13.check_sound`, `slice2_sound` and
`slice2_deploy_code`, and Slice 3a's `Pre.check_sound`, `slice3a_sound`, `slice3a_deploy_code`,
`Pre.globalsRead_before` and `slice3a_globalsRead`, and Slice 3b's `Mem.check_sound`, `slice3b_sound`,
`slice3b_deploy_code`, `Mem.globalsRead_before` and `slice3b_globalsRead`, and Slice 3c's `Early.check_sound`
(with the soundness of each of its five steps), `slice3c_sound`, `slice3c_deploy_code`, `Early.globalsRead_before` and
`slice3c_globalsRead`, and Slice 3d's `Early.Head.check_sound` (with the soundness of each of its three steps and
of any three checkers, `Early.Head.checkWith_sound`), `slice3d_sound`, `slice3d_deploy_code`, `Early.Head.globalsRead_before` and
`slice3d_globalsRead` (instantiated for FeConstant and FeERC20: `refines_bin_head`, `deploy_code_bin_head`, `globalsRead_head`, the bytes
to the IR just before `expand_abi`), and Slice 3e's `Early.Front.check_sound` (with the soundness of each of its eight
steps, the plug-in shape of `obj_lower`'s checker `checkObjLowerOf_sound`, and of any eight checkers,
`Early.Front.checkWith_sound`), `slice3e_sound`, `slice3e_deploy_code`, `Early.Front.globalsRead_before` and `slice3e_globalsRead`
(the bytes to the functions right after the section selection), and Slice 3f's `Select.secRefines_of_funcs`
(a section whose functions are, by name, the module's refines the module's), `Select.check_sound` and `Select.globalsRead_of_check`
(each section of the object is a selection from the module `ir`, so the object `Object.ofModule` the module denotes is refined by
it), `slice3f_sound`, `slice3f_deploy_code` and `slice3f_globalsRead` (instantiated for StorageOther, the one `-O0` sidecar whose
every pass is empty, and, with `obj_lower` checked by `ObjLower.checkUpdate` in the frame, FeConstant, FeERC20 and WETH9, and, with `obj_byval_abi` checked by `ObjByval.checkUpdate`, MultiToken, and, with `const_data` checked by `ConstData.check`, FieldProj:
`refines_bin_ir`, `deploy_code_bin_ir`, `globalsRead_ir`, the bytes the compiler wrote to the object the module of its `ir`
denotes (and `refines_bin_ir_unoptimized`: against the module of `ir_unoptimized`, by `slice3g_sound` with the module optimizer's record in which nothing changed, since it is `ir` at `-O0`: `Select.moduleOfUnoptimized_eq`, `ModOpt.check_of_eq`), and the same three at `-O1` for FeERC20 and WETH9 as corpus v21 builds them (`O1Examples`), where `ir` is the module optimizer's output, and the deployed contract `slice3f_deployed` (the code a successful deployment installs is the runtime bytes followed by the immutables' `K` bytes, and every call of it is refined by the object's runtime section) with FeCodeScalar at `-O1` through it (`O1Examples.FeCodeScalar.deployed_bin_ir`, `K = 32`); `Early.Front.checkObjLower_sound` is `checkObjLowerOf_sound` at `ObjLower.checkUpdate_sound`), and Slice 3g's `ModOpt.passOk_sound`, `ModOpt.checkFrom_sound`, `ModOpt.check_sound`, `ModOpt.check_globalsRead`, `ModOpt.check_of_eq` and `ModOpt.check_of_unoptimized` (the module optimizer's record takes the module `ir_unoptimized` to `ir`), the inliner's `Inline.raw_funcSimAt`, `Inline.delete_funcSim`, `Inline.full_funcSimAt` (a full site's caller refines the caller), `Inline.site_sound`, `Inline.replay_sound`, `Inline.secOk_sound` and `Inline.stepOk_sound` (the inline pass of `ModOpt.table`), `Inline.Examples.FeConstant.modopt_check` (FeConstant's record at the module schedule `inline1`, `Inline, DeadFuncElim`: `ModOpt.check` alone, the optimizer's slice and not `slice3g_sound`, proved in parts by `inline_instance`), the checker of `checked_arith_elim` (`Cae`: the twins added, `AddFresh`, the values renamed to them, `Cae.twinSim`, the flags made `0.i1` where `Cae.flagFalse_sound` decides them false from `Cae.bnd_sound` (the definitions), `Cae.sbnd_sound` and `Cae.saddoSafe_sound` (the signed readings of `sext` and `add` for `saddo`), the integer claims and the claims about the words with the `zext` rule and the bound of `clz` and `ctz` (`Cae.zextT_sound`, `Cae.wzStep_wholds`, `Cae.holds_enter_tw`, `Cae.clz_val`), the claims about the words, the guards of the dominating blocks (`Cae.guardPoint_stmt`, `Cae.guardPoint_zero`, `Cae.guardDom_sound`), `Cae.flagSim`, the checked statements removed, `AdceH` with `AdceH.dead_divOvf`; `Cae.checkFunc_sound`, `Cae.secCheckUpdate_soundIf`, `Cae.checkUpdate_soundIf`: its entry of `ModOpt.table`), the block duplication of `jump_thread` and `loop_rotate` (`Cfg/HopCheck.lean`): `Cfg.Hop.checkPair_sound`, `Cfg.Hop.checkFunc_sound` (an accepted pair is a `FuncSim`, for a sound knowledge of branch facts), `Cfg.Hop.immKb_ok` (immediates are such knowledge), `HopDecide.hopKb_ok` (so are the copies' constants, the output block's own branch, the variants of the enum values the block makes and the branches of the edges into it), and the step `Hop.secCheckUpdate_sound`, `Hop.checkUpdate_sound`, `Hop.checkUpdate_globalsRead` (the `jump_thread` and `loop_rotate` passes of `ModOpt.table`), `slice3g_sound`, `slice3g_runtime_exact` (on exactly the runtime bytes, through `Fe.Sonatina.H.RefinesOnH.exact`), `slice3g_deployed` (the deployed contract at the top),
`slice3g_deploy_code` and `slice3g_globalsRead`, and the pruning step's `Prune.checkUpdate_sound` (with `Prune.addFuncs_refines`), and the
instances `refines_bin_early`, `deploy_code_bin_early` and `globalsRead_early` for FeConstant, FeERC20, WETH9
and Identity (the bytes to the IR just after `evm_legalize`); Stage 3's `embedsGlobals_read` and its parts `globalsRead_of_embeds`,
`embedsGlobalsAt_read` and `globalsRead_window` (and, from `placeCheck`, which has `embedsGlobals`,
`embedsGlobals_of_placeCheck` and `globalsRead_of_placeCheck`, with their instances `refines`, `refines_bin`,
`deploy_code` and `globalsRead` for `ExamplesGlobals.Lottery`, a contract with a global, and `ExamplesGlobals.Blake2F.embeds`), and `S13.globalsRead_of_check` with its section form
`S13.secCheck_globalsRead`, which carry the sections' read globals across the edge split;
the entry-level step lemma `secRefinesH_of_funcSim`, the fundamental law `fundInjSub` of the memory
injection `Rel.injSub` and its identity instance `secRefinesH_refl_inj`, and the same for the injection
with private blocks, `fundInjW`, the lemma `injW_call` a pass proof calls at a `call`, the step lemma `hstep_relW_frame`, and the
identity instance `secRefinesH_refl_injW`; the conventions between two contexts (`Cfg/Conv.lean`,
`Cfg/ConvInjW.lean`): the call-depth induction `ExecFunc.of_funcs_conv`, the fundamental lemma for two
languages `fund2` (and `ExecBlocksO.fund` from it, `fund_of_fund2`) and `funcSimConv_refl`, the entry-level theorem `secRefinesH_of_conv` and the old one
derived from it (`secRefinesH_of_funcSim_conv`, `callLe_iff`, `funcSimAt_iff`), the call lemma
`injW_call_conv` and `injW_call` derived from it (`injW_call_of_conv`), `fundEqH`, `fundInjW2`, the
statements that run the same in two contexts (`stepInst_ctxFree`, `hstep_ctxFree`), and their tests
`exA_secRefines`, `exA_variants`, `exB_secRefines`, `extract_across_contexts`, `outParam_call`; S11a's (`keccak_words`)
`S11a.checkFunc_sound`, `S11a.secCheck_sound`, `S11a.check_sound`, `S11a.globalsRead_of_check`,
`S11a.secCheck_globalsRead`, and the check of only the functions a step changed,
`S11a.secCheckUpdate_sound` and `S11a.checkUpdate_sound`, S11b's (`promote_mallocs`, at `Rel.injPadSub`: the output's blocks may be larger than the input's,
so a site of any size)
`S11b.checkFunc_sound`, `S11b.secCheckUpdate_sound` and `S11b.checkUpdate_sound`, with `S11b.Kernel.deposit_refines`,
`S11b.Kernel.deposit_objRefines`, `S11b.Kernel.direct_static_funcSim` and, for a site of 36 bytes, `S11b.Kernel.holder_funcSim` and
`S11b.Kernel.holder_refines`, with the relation `Rel.injPadSub` (`Cfg/PadRel.lean`: `Cfg.fundInjPadSub`, `Cfg.hstep_rel_pad`,
`Cfg.hterm_rel_pad`, `Cfg.StRelP.site`, `Cfg.Rel.injPadSub_halt`) and the truncation lemmas it rests on (`H.stepInst_trunc`,
`H.stepTerm_trunc`: a statement or terminator run on a state cut to smaller blocks is `ub` or the cut of the run on the state; `Cfg/PadStep.lean`), BrCanon's (`branch_canonicalize`) `BrCanon.checkFunc_sound`,
`BrCanon.secCheckUpdate_sound`, `BrCanon.checkUpdate_sound` and GepFold's (`sccp_fold`) `GepFold.checkFunc_sound`,
`GepFold.secCheckUpdate_sound`, `GepFold.checkUpdate_sound`, with their kernel examples `BrCanon.Kernel.{neEq,neZero,eqOne}_funcSim`,
`BrCanon.Kernel.neZero_objRefines` and `GepFold.Kernel.echo_funcSim`, the folds of `sccp_fold` (`SccpLoad.loadSim`: a static `const.load` rewritten to a `bitcast` of the immediate it reads; `SccpAlias`: the constants, the identities of `FoldRules.identityBin`, `trunc (zext y)` and `trunc (sext y)`, `not` of an immediate, a mask over a known width, both results of an overflow operation on immediates, the field of a make and a phi of one operand as aliases of `AliasGen`, `SccpAlias.foldSimX`, then `AdceH` of every statement and phi the output does not name, and `GepFold`) `SccpAlias.checkFunc_sound`, `SccpAlias.secCheckUpdate_sound`, `SccpAlias.checkUpdate_sound`, with the kernel's check of a real `-O1` function of corpus v20 before and after its step, `SccpAlias.Kernel.tested_funcSim`, `licm`'s (`Licm`: the statements it hoists to the end of an existing preheader, as `AddFresh` of the copy, an `AliasGen` hop and `AdceH` of the original, under a rename of the moved ids, `RenameDef.renameFunc_sim`, `LicmHoist.hoistSim`, `AdceH.checkFuncS_sound` with its removable `sym_addr`; `Licm.checkFunc_sound`, `Licm.checkUpdate_sound`, with the kernel's check of a real `-O1` function of corpus v21, `Licm.Kernel.add_funcSim`), `loop_strength_reduce`'s (`Lsr`: the output's fresh arithmetic added, `AddFresh.addOkWithB_sound`, then each old address replaced by the loop's new phi or an offset add of it, an `AliasGen` client with the invariant `p = base + c + coeff * iv`: `LsrAlias.loopInv_*`, `LsrAlias.completes_lsr`, `LsrAlias.lsr_sim`, `LsrSpec.affP_sound`, `IntVars.intVars_*`; `Lsr.checkFunc_sound`, `Lsr.checkUpdate_sound`, with the kernel's check of a real `-O1` function of corpus v21, `Lsr.Kernel.tested_funcSim`; with the preheaders the pass creates, `LsrP.checkFunc_sound`, `LsrP.checkUpdate_sound`: the preheader split first (`PreheaderSplit`), the init chain read from the preheader's phi as the induction variable, `LsrAlias.init_val`, with the kernel's check of the `-O1` `contract_runtime_root_Ripemd160` of corpus v21, `LsrP.Kernel.tested_funcSim`), `load_store`'s (`LoadStore`: a storage load replaced by the value an earlier store, of a value of the integer class (`StoFwd.intOk`), or an earlier load of the same kind and slot gave it, in its block or, from the facts claimed at the block's entry and checked inductive over the edges (`StoFwd.hintOk`), in the blocks before it, as `AliasGen` aliases at the relation that keeps the code owner's account (`Rel.eqSubVO`: without the account a store writes nothing), `StoFwd.fwdSim`; a load replaced by the value an `mstore` or an `mload` gave it, in its block or, from the facts claimed at the block's entry and checked inductive over the edges (`MemAvail.hintOk`), in the blocks before it, as `AliasGen` aliases, `LsFwd.fwdSim`; those loads removed, `AdceH`; the `memzero`s the statements after them in their block rewrite before memory can be read, and those of no bytes, removed, `LsCover.covSim`; the `evm_sstore`s and `evm_tstore`s a later store of the same kind and slot overwrites in their block before anything may read the slot, removed, `StoDead.deadSim`; the stores into an `alloca` or `evm_malloc` nothing reads removed, at the injection with private blocks, `LsDeadSim.deadOk_sound`; the dead code and allocations left, `AdceNorm`; `LoadStore.hopV`, `LoadStore.hopInj`, `LoadStore.secCheckUpdate_sound`, `LoadStore.checkUpdate_sound` (under the conditions of the frame, which give the account), with the kernel's check of a real `-O1` function of corpus v21 before and after its step, `LoadStore.Kernel.Decoder.objRefines`, of a real `-O1` function whose loads are forwarded across blocks, `LoadStore.Kernel.Wallet.objRefines`, and of small pairs, `LoadStore.Kernel.Forward.dead_objRefines` and a storage load forwarded from a store, `LoadStore.Kernel.Forward.sto_objRefines`), `object_load_store`'s, after the dead code alone (`ObjLs`: the `extract_value` chains the output adds and the planner's, `AddFresh.addOkB_sound`; an `obj.load` or `mload` replaced by the value an `obj.store` or `mstore` into an `obj.alloc`, `alloca` or `evm_malloc` root gave its place, or by the chain of `extract_value`s along the place's field path in the value stored, in its block or from the facts claimed at the block's entry, `LsFwd.fwdSim`; those loads removed, `AdceH`; the planner's extracts of an `agg.make` read off the make, `AggAlias.checkFunc_sound`; the stores into a root nothing reads removed, `LsDeadSim.deadOk_sound`; the dead code left, `AdceNorm`; `ObjLs.hopV`, `ObjLs.hopInj`, `ObjLs.secCheckUpdate_sound`, `ObjLs.checkUpdate_sound`), SigOpt's (`dead_arg_elim`, `dead_ret_elim`, `uniform_const_arg`, `forwarded_ret_elim`)
`SigOpt.secCheck_sound`, `SigOpt.secCheckUpdate_sound`, `SigOpt.checkUpdate_sound`, with their kernel examples `SigOpt.Kernel.e{1,2,3,4,5}_refines`
and `SigOpt.Kernel.e2_objRefines` (the kernel's check of real `-O1` functions of
corpus v20 before and after the pass), ConstRef's (`constref_specialize`: the clones are never run and the callers call them) `ConstRef.clone_exec`,
`ConstRef.execFunc_rw`, `ConstRef.sec_remove`, `ConstRef.sec_rewrite`, `ConstRef.secCheck_sound` and `ConstRef.checkUpdate_sound`, with the kernel's check of
the first pass of `feproofs/O1/Precompiles/Bn254Mul`, `ConstRef.Kernel.ex_refines`, the obligations of the folds of `sccp_fold` (`FoldRules`: the
static references `srinv_{params,enter,ok,call}`, `staticOf_step`, `staticWf_of`, the load `hstep_constLoad`, the identities `hid_identity` and
`hid_truncZext`, `hid_truncSext`, with the value of each identity `identityBin_val`: `sub x 0`, `or x 0`, `xor x 0`, `and x -1` at
every width, `shr 0 x`, `sar 0 x`, `evm_udiv x 1` below 256 bits), `sccp_prune`'s (`BranchPrune`: the constants client `constSim`, the phis folded to their operand `entrySim` and `foldPhis_sound`, the check `checkFunc_sound` and the step
`checkUpdate_sound`, with `BrConst.brConst_funcSim`: a branch on an immediate made the jump it takes, and the kernel's check of a real `-Os` function of corpus v20 before and after
its step, `BranchPrune.Kernel.update_funcSim`), `range_branch_simplify`'s (`BranchPrune`: a comparison the integer range claims decide, `decideCond_sound` and `decidedBy_sound`, or the claims about the words, which hold at the state of the run (`RangeH`: `binVal_word`, `Facts.WHolds.ext`, `wstep_wholds`, `wstep_wholds_call`, `edgeFacts_wholds`, `enterFacts_wholds`, `decidedBy_wsound`; the client at `Rel.eqSubV` `RangeClientV.holds_enter_w`), `decidedIW_sound`, the aliases `rangeSim` (`FuncSimV`), the check `checkFuncR_sound` and the step `checkUpdateR_soundIf`, under the bound on the calldata, with the kernel's check of a real `-O1` function of corpus v20 before and after its step, `BranchPrune.RangeKernel.probe_funcSim`, and of a real `-O1` function of corpus v21 that only the claims about the words decide, `BranchPrune.WordKernel.ret_funcSim`; or the definition of an
operand as the other plus an immediate where the claims exclude the wrap, through the definitions of the pure statements, `RangeRel.decidedRel_sound` and
`decidedR_sound`, with the claims of `shl` by an immediate `RangeH.binVal_shl_imm` and of an `eq` false at an end `RangeH.Iv.refNe_sound`, and the
kernel's check of a real function of corpus v21 that only the definition decides, `BranchPrune.RelKernel.tail_funcSim`; or an `is_zero` of a mask
below the low zero bits its operand's definitions give, `RangeRel.decidedAlign_sound`, with the kernel's check of a real function of corpus v21,
`BranchPrune.RelKernel.vec_funcSim`, and without the compiler's record, the loop bound found by the claims around loops,
`BranchPrune.RelKernel.vec_funcSim_nil`; or, where those claims decide nothing, the claims of `checked_arith_elim` (`Cae.claimsClient`):
the intervals of the operands' words for an unsigned comparison, `eq` or `ne`, `BranchPrune.ivDecided_sound`, a value against itself,
`BranchPrune.selfDecided_sound`, or the definitions at those claims, `BranchPrune.decidedZ_sound`, and a flag `Cae.flagFalse` excludes,
the aliases `BranchPrune.zSim`), and the same for the edge split of the
memory legalization, `S13.secCheckUpdate_sound` and `S13.checkUpdate_sound`, with `S13.Examples.Response.les_refines`
(the kernel's check of a real split of an aggregate `phi`'s critical edges) and
`S13.Examples.ZeroOptionC.{les,cfg}_refines` (the kernel's check of a real split, and of the removal of the empty
blocks the cleanup leaves, of one contract); the removal of empty
blocks, `Cfg.tunnel_funcSim` and `Cfg.tunnelH_funcSim` (a `FuncSim` at equality, generic over the shared
language and at H) and its step form `Tunnel.secCheckUpdate_sound`, `Tunnel.checkUpdate_sound` and
`Tunnel.checkUpdate_globalsRead`; a run never resizes a block (`H.stepInst_ext`, `Cfg.ExecBodyO.ext`, `Cfg.ExecFunc.ext_calls`: `H/RunFacts.lean`, `Cfg/RunFacts.lean`), every pointer a run holds is into an allocated block (`H.stepInst_valid`,
`Cfg.ExecBodyO.valid`, `Cfg.ExecFunc.valid_calls`, `Cfg.execFunc_valid`, `Cfg.entry_valid`: `Cfg/PtrValid*.lean`), so that a pure instruction gives the same
result at two states of a run (`H.stepInst_pure_agree`: `Cfg/PtrAgree.lean`), and a simulation relation that carries it, `Rel.eqSubV` (`Cfg/RelValid.lean`: its fundamental law
`Rel.eqSubV_fund`, `FuncSim.ofEqSub` from a simulation at `Rel.eqSub` to `FuncSimV`, `FuncSimV.trans`, the section lemma `secRefinesIfH_of_funcSimV`, with
`CallLe.eqSubV_of_valid` and the test `RelValidTests.sec_refines`), the alias simulation over a relation (`AliasGen.aliasSim_genV`: the one proof, at `Rel.eqSub` for the state-free clients, at `Rel.eqSubV` as `AliasGen.aliasSimV_gen`, with `AliasGenVTests.kbAlias_simV`: the checker of `known_bits_simplify` at `FuncSimV`, whose client carries the guarded difference: `RangeH.relAt_sound`, `guard_edge`, `guard_enter`, `gstep_holds`, `gstep_call`, `GFacts.Holds.ext`, with the kernel's check of a real decoder step of corpus v21, `KbAlias.GuardKernel.view_funcSim`; in a constructor, with the bound on the code (`CodeFits`, a condition of the frame's deployments: `RefinesDeployH.mono`), `RangeH.codeStep_holds`, `Transfer.int_sound`, `Transfer.code_sound`, `KbAlias.checkFuncT_sound`, `KbAlias.holds_enterT` and the kernel's check of a real constructor step of corpus v21, `KbAlias.CodeKernel.init_funcSim`; a demand round of the pass, `KbDemand.checkFunc_sound` by `KbDemand.demandSim` over environments that agree on the demanded bits (`DemandRel.AgreeOn`, equality at a full demand: `AgreeOn.eq_of_full`), with the kernel's check of a real step of corpus v21, `KbDemand.Kernel.narrow_funcSim`, and the bound's discharge at a creation by `CREATE`/`CREATE2`: `LambdaCall.frame_calldataFits`, `LambdaCall.frame_codeFits`, `xiOk_initFits`), and
the values it binds fit their declared types (`Cfg.EnvFits.execBodyO`, `Cfg.EnvFits.oneBlock`), which `reuse_terminal_word_buffers`' check uses
(`Place.ReuseWord`: `reuse_funcSimAt`, `secCheckUpdate_sound`, `checkUpdate_sound`, `checkUpdate_globalsRead`, with the 32-byte block allocated in a block that dominates the store's: every window variable the run binds holds the address of a 32-byte block, `winInv_stmt`, `winInv_body`, `winInv_oneBlock`, and the test `ReuseWord.Tests.dom_funcSimAt`); block merging and the removal of forwarding blocks with phis
(`Cfg/MergeCheck.lean`, `CfgCleanup`'s merges and bridges): the simulation `Cfg.merge_sim` with its pieces `chain_run`,
`path_run` and `arrive` and its `FuncSim` `Cfg.merge_funcSim`, at H `Cfg.mergeH_funcSim` (with the laws `mergeLangH` and
`esLawsHSub`) and the step `Merge.secCheckUpdate_sound`, `Merge.checkUpdate_sound` and
`Merge.checkUpdate_globalsRead`; the block cleanup of the module optimizer (`CleanupX`: trivial phis aliased, dead phis and
statements removed, branches to one block collapsed, then `Merge`: `CleanupX.hopsAB_sound`, `checkFunc_sound`, `secCheckUpdate_sound`,
`checkUpdate_sound`; and after blocks are cut after calls that never return, `Trim` then `CleanupX` composed at the sections,
`CleanupCut.secCheckUpdate_sound`, `checkUpdate_sound`); `branch_canonicalize` in general (`BrCanonX`: the normal form of a
condition `normCond_spec`, the replaced terminators `TermEq.termSim`, `TermEq.termSimV`, `BrCanonX.termOk_sound`,
`checkFunc_sound`, `secCheckUpdate_sound`, `checkUpdate_sound`); `sccp_prune` in the module optimizer (`BranchPruneX`: a
`br_table` on an immediate whose keys are
immediates made the jump to the target it takes, compared by word as `H.stepTerm` does, `Cfg.BrConstX.step_brTable_imm`,
`Cfg.BrConstX.brConstX_funcSim`; a branch on the flag of an overflow operation whose operands are constants of one width,
`ImmFold.stepInst_ovf`, `BranchPruneX.constSimO`, `checkFunc_sound`, `secCheckUpdate_sound`, `checkUpdate_sound`); the cut
after a call that never returns (`Cfg/Trim.lean`): `Cfg.trim_sim`,
`Cfg.trim_funcSimAt` and `Cfg.neverRet_module`, and the step `Trim.secCheckUpdate_sound`,
`Trim.checkUpdate_sound` and `Trim.checkUpdate_globalsRead`; the composition of two checkers through an inferred
function (`Cfg/Compose.lean`), `FuncSim.trans_eqWith` and `checkVia_funcSim`, and dead code with block removal built on
it, `Cfg.AdceVia.checkFunc_sound` and the step `AdceVia.secCheckUpdate_sound`, `AdceVia.checkUpdate_sound` and
`AdceVia.checkUpdate_globalsRead`; the shared step lemmas `PairStep.secCheckUpdateWith_sound` and
`PairStep.checkUpdateWith_sound`; the definedness invariant of H,
`Cfg.DefinedH.defined` and the lemmas a deletion proof calls, `entry_inv`, `point_zero`, `point_succ`,
`execBody_inv`, `prefix_inv`, `blockInv_of_point`, `oneBlock_inv`, `reaches_inv`, `blockInv_run`, `stmt_uses`,
`term_uses`, `phi_operand` and `decl_unique`; and the second mini-ADCE built on them,
`Cfg.rmD_stepRefines`; and the facts about aggregates in memory a memory-legalization proof calls,
`Val.fitsIn_cells_length`, `Val.zeroOf_cells`, `cells_int_zero`, `State.loadTy_write`, `write_append`,
`zeroOf_write_eq_memzero`, `Ty.hType_sizeOf`, `Ty.hType_zeroOf`, `State.loadTy_of_cells`,
`Val.zeroOf_fitsIn`, `State.loadTy_fitsIn`, `State.load_fits` and `State.range_no_wrap`; the windows of the memory
legalization (`MemLeg`, tier 2b): `writeLeaves_eq`, `writeLeaves_private`, `writeLeaves_mapped`,
`cellsAt_writeLeaves`, `copyWin_run`, `loadStmts_run`, `stepInst_mstore_agg`, and for the aggregate
`mload`, `loadTy_leaf` (a typed load is the loads of its leaves), `loadWin_run` and
`stepInst_mload_agg`, and the sources of
an aggregate's leaves, `aggSrcs_sound`, and the dominance
facts its proof calls, `Cfg.DefinedH.no_clobber_stmt`, `no_clobber_phi`, `domAt_succ`, `domAt_edge`
and `no_domAt_entry`; the legalization check's soundness (`MemLeg.checkFunc_sound`,
`secCheckUpdate_sound`, `checkUpdate_sound` and `checkUpdate_globalsRead`); the dead code elimination
check (`Cfg.AdceH`, with the symbols it may remove a `sym_addr` of): its pieces `checkFuncS_spec`, `rmInstS_dead`, `drops_run`, `body_sim`, `enter_rm` and
`adce_sim`, and its soundness (`checkFunc_sound`, `secCheckUpdate_sound`, `checkUpdate_sound` and
`checkUpdate_globalsRead`; `s3/adce2`: the EVM reads it removes, `run_read`, `evmH_read`, `evmH_mload`, `evmH_keccak`,
`dead_evm` and `dead_keccakWords`; `s3/adcex`: the `gep` with variable indices, `gepPath_run`, `dead_gep`, and the dead
constant references `dead_constRef`, `dead_constProj`, `dead_constIndex`, and a dead `const.load` of a static reference,
`dead_constLoad`, with `srinv_body`; E1: the statements before `obj_lower`, `dead_objProj`,
`dead_objIndex`, `dead_objLoad`, `dead_enumMake`, `dead_enumTag`, `dead_enumIsVariant`, `dead_enumExtract`, `dead_enumProj`,
`dead_enumAssertRef`, `dead_enumGetTag`, `dead_bswap`, `dead_aggMake` (of a type of values too)), and the check that also removes
dead `alloca`s, `evm_malloc`s and `obj.alloc`s through the block injection with the input's heap
counter at least the output's (`Cfg.hstep_rel_le`, `Cfg.fundInjLeSub`, `s3/adcex`; `Cfg.AdceAlloc`): `checkFunc_spec`, `alloca_run`,
`malloc_run`, `objAlloc_run`, `alloc_run`, `drops_run`, `body_sim`, `alloc_sim`, `checkFunc_sound`, the two
compositions `FuncSim.trans_eq_inj` and `FuncSim.trans_inj_eq`, `Via.checkFunc_sound`, and the step
`AdceAlloc.secCheckUpdate_sound`, `AdceAlloc.checkUpdate_sound` and `AdceAlloc.checkUpdate_globalsRead`; `s3/adce3`: the
collapse of a branch whose targets reach one block (`Cfg.Collapse`: `checkFunc_spec`, `body_frame`, `body_get`, `local_scalar`,
`step_br`, `step_brTable`, `reaches_spec`, `collapse_goes`, `termOk_cases`, `chase_run`, `collapse_exec`, `collapse_funcSim`),
and the whole check of `evm_legalize_adce` (`Cfg.AdceNorm`: `finish_sound`, `go_sound`, `checkFunc_sound`; the step
`AdceNorm.secCheckUpdate_sound`, `AdceNorm.checkUpdate_sound` and `AdceNorm.checkUpdate_globalsRead`)); the
aggregate ABI expansion (`ExpandAbi`, `s3/s5`): a changed function is a `FuncSimConv` at the conventions of the
plans (`func_sim`), a section is refined (`secRefines_of_whySec`), the step on an object
(`check_sound`, `checkUpdate_sound`, `checkUpdate_globalsRead`) and the kernel's decision of a real FeConstant pair
(`kernel_secCheckUpdate`, `kernel_checkUpdate`, `kernel_refines`); the object lowering (`ObjLower`, `s3/s4d`): a changed
function is a `FuncSimConv` at the conventions `objK` (`func_sim`), a section is refined (`secRefines_of_whySec`), the step
on an object (`check_sound`, `checkUpdate_sound`, `checkUpdate_globalsRead`), the kernel's decision of a hand-written pair
(`kernel_secCheckUpdate`, `kernel_checkUpdate`, `kernel_refines`) and the kernel-checked refusals of the review-79 cases
(`f1_not_accepted`, `f1_not_accepted_update`, `f2_not_accepted`); the by-value object ABI (`ObjByval`, `s3/s4b`): a changed
function is a `FuncSimConv` at the conventions of the plans (`func_sim`), a section is refined (`secRefines_of_whySec`), the
step on an object (`check_sound`, `checkUpdate_sound`, `checkUpdate_globalsRead`), the kernel's decision of a real MultiToken
chain of three functions (`kernel_secCheckUpdate`, `kernel_checkUpdate`, `kernel_refines`) and of a real return fold and a
real entry fold (`kernel_rfold_*`, `kernel_ffold_*`) and of a pair whose types hold an enum (`kernel_venum_*`; the cells of such a
value and the load that reads them back, `Val.cellsOf_length`, `State.loadV_of_cellsOf`, `State.loadV_write`,
`State.loadV_hType`, are in `Cfg/AggFactsV.lean`), and the call lemma with the output's
blocks allocated before the call (`Cfg.injW_call_conv_before`, `Cfg.StRelW.freeze_before`); and the EVM legalization
(`s3/s7a`, `Place.EvmLeg`: `secCheck_sound`, `check_sound`, `secCheckUpdate_sound`, `checkUpdate_sound`, `secCheck_globalsRead`,
`check_globalsRead` and `checkUpdate_globalsRead`); and link 2 (`s4/link2`): its composition with the chain's top,
`Fe.Sonatina.H.RefinesOnH.toFe` and `Fe.Sonatina.H.RefinesDeployH.toFe`, and FeConstant's deployment against fe-spec's
meaning of its program, `Fe.Link2.FeConstant.deploy_hrefines_fe` (link 2 by the checker) and `deploy_refines_fe`
(composed with the chain instance); the per-function checker's soundness `Fe.Link2.checkFn_sound` (`funcSim`) and its
kernel instances on slice S1, `Fe.Link2.FeScalarStore.arm0_sim`, `arm1_sim`, `init_sim` and
`Fe.Link2.FeConstant.arm0_sim`; the checker of a whole compile's entry functions (templates B1, B2, B4, B5),
`Fe.Link2.check_deploy_sound` and `Fe.Link2.check_runtime_sound`, and `Fe.Link2.runtime_exec_armOf`, that the arm
selection the runtime claim is stated with is fe-spec's own; the evaluator of folds, `Fe.Link2.Fold.callP_sound` (a call
it evaluates returns the value) and `Fe.Link2.Fold.foldP_steps` (a `define` it evaluates steps to its value); C1's
calls of bodies, `Fe.Link2.call_sound` and `Fe.Link2.callHalt_sound`, and their kernel instance
`Fe.Link2.Reader.aps_sim`; C3's comparisons, `Fe.Link2.cmp_sound`, and the templates of one pure U instruction,
`Fe.Link2.op1_sound`; C7's aggregates, `Fe.Link2.agg_sound`, with their kernel instance
`Fe.Link2.Holder.newCallData_sim`, and the aggregate fold, `Fe.Link2.aggFold_sound`; C8's statements on local slots U
holds in SSA values and C6's loads through views passed by value, `Fe.Link2.slot0_sound` (no U instruction) and
`Fe.Link2.slot1_sound` (one), and the entry of a body with such slots, `Fe.Link2.enter_sound`; C11a's block graphs, an
edge's base (`Fe.Link2.Inv.weaken`), a function with no `ret` (`Fe.Link2.noRet_sound`) and the halting builtins
(`Fe.Link2.haltOk_sound`), with their kernel instances `Fe.Link2.Holder.dynamicPayloadSize_sim`,
`indexOutOfBounds_sim` and `decodeError_sim`; `ReturnWord`'s stop under quiet caller frames, `Fe.Link2.stopOk_sound`;
C10's casts and dead prologue objects, by their kernel instances `Fe.Link2.Holder.u64FromWord_sim` and
`u64FromWordDead_sim`; the whole compile's checker with constructor arguments, `Fe.Link2.checkFull_deploy_sound`,
`checkFull_runtime_sound` and `checkFull_runtime_sound_all`, and `check_runtime_sound_all` (no arm left out), with the
entry glue they rest on, `initOk_deploy`, `initOkFull_deploy` and `runtimeOk_sound`; the per-function checker under heap
budgets, `Fe.Link2.checkFn_soundB` (`funcSimB`), with its calls (`call_soundB`, `callHalt_soundB`), entry
(`enter_soundB`) and stop (`stopOk_soundB`); the heap's primitives, `Fe.Link2.StRel.allocHeap`, `writeUnrelated`,
`mstoreWord`, `readHeapBytes`, and those of calls, `evmCall0`, `returnDataSize`, `revertRange`; the checked bodies of the
library: `Fe.Link2.mappingSlot_sound`, `eventEmit_sound` and `assertMsgBlock_sound`, `SendValue.rawCall_sound` and
`SendValue.sendValue_sound`, `RevertError.revertError_sound`; the state places' loads and stores,
`Fe.Link2.stateLoad_sound` and `stateStore_sound`, with the path walk's steps (`HeadStateWalk`); and the generated instance
of FeConstant at `-O1 --verified`, against fe-spec on deployments and on every call (`Fe.Link2.O1v.FeConstant`), with the
theorems it composes (`slice3g_sound_of_refines_full` and its two companions), the kernel's comparison of its code with
the `.bin` files (`initBin_eq`, `runtimeBin_eq`), and the theorems by which `scripts/GenInstance.lean` splits a checker into
modules (`Mem.refines_of_core_and_group`, `Group.stepRefines_of_…`, the `checkWitness…_sound`, `Inline.replayOk_…`,
`ModStep.…_objRefinesQ`), on which no other audited theorem depends; what the check of a program's layout, entry plan and
selectors guarantees (`Fe.Link2.ProgramOk`), and that FeConstant's program passes it and fe-spec's own check (`program_ok`,
`selectors_ok`, `spec_check`); and the gas bounds of compiled code (`Fe.Sonatina.Term`: `check_sound`, and the two
refinements without the excuse for running out of gas or of stack, `EndsFrom.refines` and `refinesDeploy`), with their
instances for FeConstant and FeERC20; one statement for a deployment and the later calls of the code it returns
(`Fe.EVM.RefinesDeployed`), with the init section of a contract with one immutable word (`Fe.Link2.initOkImm_deploy`) and the
instances FeConstant and FeCodeScalar; the general checker of heap statements (`Fe.Link2.heapOk_sound` and its
companions); and the heap tier of the function checker that uses it: a function walked with each of its variants
(`Fe.Link2.heapFunc_sound`, from `specWalkOk_sound`, `specsWalkOk_sound` and `walk_sound`), with a slice lent to a call
(`window_sound`) and a buffer's drop (`dropBuf_sound`).  Run:
`lake lean scripts/Audit.lean`. -/
open Lean

#eval show CoreM Unit from do
  let machine := ["check_sound", "checkSpills_sound", "machine_sound_proved",
    "machine_sound_proved_of_sound", "machine_sound_spills_proved", "machine_sound_sidecar",
    "machine_sound_spills_sidecar", "check_sound_fut", "checkSpills_sound_fut",
    "checkSpills_sound_at", "checkSpills_deploy_at", "machine_sound_proved_fut",
    "machine_sound_proved_of_sound_fut", "machine_sound_spills_proved_fut",
    "machine_sound_spills_at", "machine_deploy_spills_at", "machine_sound_sidecar_fut",
    "machine_sound_spills_sidecar_fut", "proved_sound",
    "runH_sound", "runRuntime_sound", "runDeploy_sound", "message_eq_core", "createWith_eq_core",
    "kb_reaches", "kb_point", "place_lower_sound", "place_sidecar_sound", "slice1_sound",
    "slice1_deploy_runtime", "slice1_deploy_code", "slice2_sound", "slice2_deploy_code",
    "globalsRead_of_embeds", "embedsGlobalsAt_read", "embedsGlobals_read", "globalsRead_window",
    "embedsGlobals_of_placeCheck", "globalsRead_of_placeCheck",
    "globalsRead_of_check", "secCheck_globalsRead", "slice3a_sound", "slice3a_deploy_code",
    "globalsRead_before", "slice3a_globalsRead", "slice3b_sound", "slice3b_deploy_code",
    "slice3b_globalsRead", "slice3c_sound", "slice3c_deploy_code", "slice3c_globalsRead", "slice3d_sound", "slice3d_deploy_code",
    "slice3d_globalsRead", "slice3e_sound", "slice3e_deploy_code", "slice3e_globalsRead", "slice3f_sound", "slice3f_deploy_code", "slice3f_deployed", "slice3f_globalsRead",
    "slice3g_sound", "slice3g_runtime_exact", "slice3g_deploy_code", "slice3g_deployed", "slice3g_globalsRead",
    "slice3g_sound_of_refines_full", "slice3g_deploy_code_of_refines_full", "slice3g_deployed_of_refines_full",
    "secRefinesH_of_funcSim", "fundInjSub", "secRefinesH_refl_inj", "fundInjW", "injW_call", "hstep_relW_frame", "secRefinesH_refl_injW",
    "of_funcs_conv", "fund2", "fund_of_fund2", "funcSimConv_refl", "secRefinesH_of_conv", "secRefinesH_of_funcSim_conv",
    "callLe_iff", "funcSimAt_iff", "injW_call_conv", "injW_call_of_conv", "fundEqH", "fundInjW2",
    "stepInst_ctxFree", "hstep_ctxFree", "exA_secRefines", "exA_variants", "exB_secRefines",
    "extract_across_contexts", "outParam_call",
    "spilled_run_execSp", "validate_execSp", "coalesceCopies_stepSp", "edgeSplit_stepSp",
    "stepSound_of_stepSp", "escape_breaks_funcRef", "funcRef_of_funcSimSp", "noRetSp_execSp",
    "cfgCleanup_stepSp", "branchCanon_stepSp", "branchConditions_stepSp", "sccpFold_stepSp",
    "knownBitsSimplify_stepSp", "scalarCanonicalize_stepSp", "gvnRewrite_stepSp", "adce_stepSp",
    "gvnPrune_stepSp", "sccpPrune_stepSp", "lowerSwitches_stepSp",
    "callPSp_execSp", "fnOkSp_of", "place_lower_sound_spills", "matches_spill",
    "spilled_section_implements", "implementsH_runtime", "implementsDeployH_init",
    "implementsH_spilled", "refinesOnH_spilled", "refinesDeployH_spilled",
    "runtime_noPanic", "deploy_noPanic", "not_frameSafeAt"]
  let capstones := (← getEnv).constants.toList.filterMap fun (n, _) =>
    let last := n.lastComponentAsString
    let has (part : String) := (last.splitOn part).length > 1
    if (`FeProofs).isPrefixOf n && (last.endsWith "ContractCorrect"
        || last.startsWith "fe" && (has "Refines" || has "Keeps" || has "Solvent")
        || has "conserves")
      || (`Fe.Sonatina).isPrefixOf n && (machine.contains last || last.endsWith "_stepSound")
      || [``Fe.EVM.RefinesDeployFut.toH, ``Fe.Sonatina.H.RefinesOnH.exact,
          ``Fe.Sonatina.H.RefinesOnH.toFe, ``Fe.Sonatina.H.RefinesDeployH.toFe,
          ``Fe.Link2.FeConstant.deploy_hrefines_fe, ``Fe.Link2.FeConstant.deploy_refines_fe,
          ``Fe.Link2.checkFn_sound, ``Fe.Link2.FeScalarStore.arm0_sim, ``Fe.Link2.FeScalarStore.arm1_sim,
          ``Fe.Link2.FeScalarStore.init_sim, ``Fe.Link2.FeConstant.arm0_sim,
          ``Fe.Link2.check_deploy_sound, ``Fe.Link2.check_runtime_sound, ``Fe.Link2.runtime_exec_armOf,
          ``Fe.Link2.Fold.callP_sound, ``Fe.Link2.Fold.foldP_steps,
          ``Fe.Link2.call_sound, ``Fe.Link2.callHalt_sound, ``Fe.Link2.Reader.aps_sim,
          ``Fe.Link2.cmp_sound, ``Fe.Link2.op1_sound,
          ``Fe.Link2.agg_sound, ``Fe.Link2.aggFold_sound, ``Fe.Link2.Holder.newCallData_sim,
          ``Fe.Link2.slot0_sound, ``Fe.Link2.slot1_sound, ``Fe.Link2.enter_sound,
          ``Fe.Link2.Inv.weaken, ``Fe.Link2.noRet_sound, ``Fe.Link2.haltOk_sound,
          ``Fe.Link2.Holder.dynamicPayloadSize_sim, ``Fe.Link2.Holder.indexOutOfBounds_sim,
          ``Fe.Link2.Holder.decodeError_sim, ``Fe.Link2.stopOk_sound, ``Fe.Link2.Holder.u64FromWord_sim,
          ``Fe.Link2.Holder.u64FromWordDead_sim,
          ``Fe.Link2.checkFull_deploy_sound, ``Fe.Link2.checkFull_runtime_sound, ``Fe.Link2.checkFull_runtime_sound_all,
          ``Fe.Link2.check_runtime_sound_all,
          ``Fe.Link2.initOk_deploy, ``Fe.Link2.initOkFull_deploy, ``Fe.Link2.runtimeOk_sound,
          ``Fe.Link2.checkFn_soundB, ``Fe.Link2.call_soundB, ``Fe.Link2.callHalt_soundB,
          ``Fe.Link2.enter_soundB, ``Fe.Link2.stopOk_soundB,
          ``Fe.Link2.StRel.allocHeap, ``Fe.Link2.StRel.writeUnrelated, ``Fe.Link2.StRel.mstoreWord,
          ``Fe.Link2.StRel.readHeapBytes, ``Fe.Link2.StRel.evmCall0, ``Fe.Link2.StRel.returnDataSize,
          ``Fe.Link2.StRel.revertRange,
          ``Fe.Link2.mappingSlot_sound, ``Fe.Link2.eventEmit_sound, ``Fe.Link2.assertMsgBlock_sound,
          ``Fe.Link2.SendValue.rawCall_sound, ``Fe.Link2.SendValue.sendValue_sound,
          ``Fe.Link2.RevertError.revertError_sound,
          ``Fe.Link2.stateLoad_sound, ``Fe.Link2.stateStore_sound,
          ``Fe.Link2.HeadStateWalk.stepInst, ``Fe.Link2.HeadStateWalk.stepCall, ``Fe.Link2.HeadStateWalk.stepCallHalt,
          ``Fe.Link2.O1v.FeConstant.deploy_hrefines_fe, ``Fe.Link2.O1v.FeConstant.runtime_hrefines_fe,
          ``Fe.Link2.O1v.FeConstant.deploy_refines_fe, ``Fe.Link2.O1v.FeConstant.runtime_refines_fe,
          ``Fe.Link2.O1v.FeConstant.deploy_code_bin_unopt, ``Fe.Link2.O1v.FeConstant.deployed_bin_unopt,
          ``Fe.Link2.O1v.FeConstant.globalsRead_unopt,
          ``Fe.Link2.O1v.FeConstant.initBin_eq, ``Fe.Link2.O1v.FeConstant.runtimeBin_eq,
          ``Fe.Link2.funcSim_all,
          ``Fe.Link2.libFunc_sound, ``Fe.Link2.assertMsg_run,
          ``Fe.EVM.RefinesDeployed.of, ``Fe.EVM.RefinesDeployed.create, ``Fe.EVM.RefinesDeployed.keeps,
          ``Fe.Sonatina.H.deployed_refines_fe, ``Fe.Link2.initOkImm_deploy,
          ``Fe.Link2.FeCodeScalar.runtime_hrefines_fe, ``Fe.Link2.FeCodeScalar.deploy_hrefines_fe,
          ``Fe.Link2.O1v.FeConstant.deployed_refines_fe, ``Fe.Link2.O1v.FeConstant.created_refines_fe,
          ``Fe.Link2.O1v.FeCodeScalar.deployed_refines_fe, ``Fe.Link2.O1v.FeCodeScalar.created_refines_fe,
          ``Fe.Link2.factsStep_sound, ``Fe.Link2.heapOk_sound, ``Fe.Link2.aliasOk_sound, ``Fe.Link2.heapHaltOk_sound,
          ``Fe.Link2.heapFunc_sound, ``Fe.Link2.specWalkOk_sound, ``Fe.Link2.specsWalkOk_sound,
          ``Fe.Link2.walk_sound, ``Fe.Link2.window_sound, ``Fe.Link2.dropBuf_sound,
          ``Fe.Link2.ProgramOk.field_write_keeps_field, ``Fe.Link2.ProgramOk.part_write_keeps_part, ``Fe.Link2.ProgramOk.payload_write_keeps_tag,
          ``Fe.Link2.ProgramOk.field_reads_back, ``Fe.Link2.ProgramOk.entry_reads_back, ``Fe.Link2.ProgramOk.lane_holds,
          ``Fe.Link2.ProgramOk.collection_ne_fields, ``Fe.Link2.ProgramOk.collection_ne_parts, ``Fe.Link2.ProgramOk.root_write_keeps_root,
          ``Fe.Link2.ProgramOk.immutables_apart, ``Fe.Link2.ProgramOk.memory_round_trip, ``Fe.Link2.ProgramOk.memory_frame,
          ``Fe.Link2.ProgramOk.selectors_distinct, ``Fe.Link2.ProgramOk.fallback_unique, ``Fe.Link2.ProgramOk.dispatch,
          ``Fe.Link2.ProgramOk.init_ok, ``Fe.Link2.ProgramOk.arms_ok, ``Fe.Link2.ProgramOk.selector_is_hash,
          ``Fe.Link2.ProgramOk.specHost_storageLaws,
          ``Fe.Link2.O1v.FeConstant.program_ok, ``Fe.Link2.O1v.FeConstant.selectors_ok, ``Fe.Link2.O1v.FeConstant.spec_check,
          ``Fe.Sonatina.Term.check_sound, ``Fe.Sonatina.Term.Xi_fuel, ``Fe.Sonatina.Term.EndsFrom.refines,
          ``Fe.Sonatina.Term.EndsFrom.refinesDeploy, ``Fe.Sonatina.Term.FeConstant.runtime_ends_fe, ``Fe.Sonatina.Term.FeConstant.deploy_ends_fe,
          ``Fe.Sonatina.Term.FeERC20.runtime_ends, ``Fe.Sonatina.Term.FeERC20.init_ends,
          ``Fe.Sonatina.Check.checkEntry_of_ranges, ``Fe.Sonatina.Check.checkWith_of_entries, ``Fe.Sonatina.Steps.validate_of_ranges,
          ``Fe.Sonatina.Stage3.Place.Mem.refines_of_core_and_group, ``Fe.Sonatina.Stage3.Place.Early.check_of_checkCore, ``Fe.Sonatina.Stage3.Place.Early.Head.check_of_parts,
          ``Fe.Sonatina.Stage3.Place.Group.checkPassIndices_cons, ``Fe.Sonatina.Stage3.Place.Group.check_constref_of_split,
          ``Fe.Sonatina.Stage3.Place.Group.stepRefines_of_heavy, ``Fe.Sonatina.Stage3.Place.Group.stepRefines_of_pureAggregate, ``Fe.Sonatina.Stage3.Place.Group.stepRefines_of_pureRaw,
          ``Fe.Sonatina.Stage3.Place.AggAlias.checkWitness_sound, ``Fe.Sonatina.Stage3.Place.Cae.checkWitness_sound, ``Fe.Sonatina.Stage3.Place.CleanupX.checkWitness_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkWitnessRWithDoms_sound, ``Fe.Sonatina.Stage3.Place.BranchPrune.checkWitnessRWithTailDom_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkWitnessZWithDoms_sound, ``Fe.Sonatina.Stage3.Place.BranchPrune.checkWitnessZWithTailDom_sound,
          ``Fe.Sonatina.Stage3.Place.Gvn.checkFuncPure_sound, ``Fe.Sonatina.Stage3.Place.ObjLs.witnessHopV, ``Fe.Sonatina.Stage3.Place.ObjSplit.witnessHopV,
          ``Fe.Sonatina.Stage3.Place.Inline.replayOkWithDoms_of_B, ``Fe.Sonatina.Stage3.Place.Inline.replayOk_append, ``Fe.Sonatina.Stage3.Place.Inline.replayOk_frame_chunk,
          ``Fe.Sonatina.Stage3.Place.Inline.replayOk_of_replayOkB, ``Fe.Sonatina.Stage3.Place.Inline.replay_of_replayOk,
          ``Fe.Sonatina.Stage3.Place.ModStep.modInlineSteps_objRefinesQ, ``Fe.Sonatina.Stage3.Place.ModStep.modRel_injSub_objRefinesQ,
          ``Fe.Sonatina.Stage3.Place.ModStep.modRel_objRefinesQ_syms, ``Fe.Sonatina.Stage3.Place.ModStep.modRel_threeHop_objRefinesQ,
          ``Fe.Sonatina.Stage3.Place.ModStep.modSigOpt_objRefinesQ,
          ``Fe.Sonatina.Stage3.Place.S11a.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.S11a.secCheck_sound,
          ``Fe.Sonatina.Stage3.Place.S11a.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S11a.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S11b.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.S11b.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S11b.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S11b.Kernel.deposit_refines,
          ``Fe.Sonatina.Stage3.Place.S11b.Kernel.deposit_objRefines,
          ``Fe.Sonatina.Stage3.Place.S11b.Kernel.direct_static_funcSim,
          ``Fe.Sonatina.Stage3.Place.S11b.Kernel.holder_funcSim,
          ``Fe.Sonatina.Stage3.Place.S11b.Kernel.holder_refines,
          ``Fe.Sonatina.Cfg.fundInjPadSub, ``Fe.Sonatina.Cfg.hstep_rel_pad, ``Fe.Sonatina.Cfg.hterm_rel_pad,
          ``Fe.Sonatina.Cfg.StRelP.site, ``Fe.Sonatina.Cfg.Rel.injPadSub_halt,
          ``Fe.Sonatina.H.stepInst_trunc, ``Fe.Sonatina.H.stepTerm_trunc,
          ``Fe.Sonatina.Stage3.Place.BrCanon.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanon.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanon.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.GepFold.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.GepFold.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.GepFold.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanon.Kernel.neEq_funcSim,
          ``Fe.Sonatina.Stage3.Place.BrCanon.Kernel.neZero_funcSim,
          ``Fe.Sonatina.Stage3.Place.BrCanon.Kernel.eqOne_funcSim,
          ``Fe.Sonatina.Stage3.Place.BrCanon.Kernel.neZero_objRefines,
          ``Fe.Sonatina.Stage3.Place.GepFold.Kernel.echo_funcSim,
          ``Fe.Sonatina.Stage3.Place.SccpLoad.loadSim,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.foldSimX,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.Kernel.tested_funcSim,
          ``Fe.Sonatina.Stage3.Place.SccpAlias.Kernel.kec_funcSim,
          ``Fe.Sonatina.Cfg.AdceH.checkFuncS_sound,
          ``Fe.Sonatina.Cfg.AdceH.declared_symbols,
          ``Fe.Sonatina.Cfg.RenameDef.renameFunc_sim,
          ``Fe.Sonatina.Cfg.RenameDef.renameAll_sim,
          ``Fe.Sonatina.Stage3.Place.LicmHoist.hoistSim,
          ``Fe.Sonatina.Stage3.Place.Licm.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.Licm.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Licm.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Licm.Kernel.add_funcSim,
          ``Fe.Sonatina.Cfg.PreheaderSplit.preheaderSplit_sim,
          ``Fe.Sonatina.Stage3.Place.LicmP.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.LicmP.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LicmP.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LicmP.Kernel.lp_funcSim,
          ``Fe.Sonatina.Stage3.Place.LicmP.EvenPower.ep_funcSim,
          ``Fe.Sonatina.Stage3.Place.LicmHoist.aliasSim_of_aliasesOk,
          ``Fe.Sonatina.Stage3.Place.Gvn.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.Gvn.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Gvn.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Gvn.Kernel.gvn_funcSim,
          ``Fe.Sonatina.Stage3.Place.Gvn.aliasSimV,
          ``Fe.Sonatina.Stage3.Place.Gvn.PureKernel.pure_funcSim,
          ``Fe.Sonatina.Stage3.Place.Gvn.hid_rule,
          ``Fe.Sonatina.Stage3.Place.Gvn.RuleKernel.rule_funcSim,
          ``Fe.Sonatina.Stage3.Place.Gvn.target_val,
          ``Fe.Sonatina.Stage3.Place.Gvn.phiFacts_zero,
          ``Fe.Sonatina.Stage3.Place.Gvn.PhiKernel.phi_funcSim,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.aliasSimV,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.hid_dec,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.pinInv_edge,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.Kernel.Pin.pin_funcSim,
          ``Fe.Sonatina.Stage3.Place.GvnPrune.Kernel.Self.self_funcSim,
          ``Fe.Sonatina.Stage3.Place.LsFwd.fwdSim,
          ``Fe.Sonatina.Stage3.Place.LsCover.covSim,
          ``Fe.Sonatina.Stage3.Place.StoFwd.fwdSim,
          ``Fe.Sonatina.Stage3.Place.StoDead.deadSim,
          ``Fe.Sonatina.Stage3.Place.LsDeadSim.deadOk_sound,
          ``Fe.Sonatina.Stage3.Place.LoadStore.hopV,
          ``Fe.Sonatina.Stage3.Place.LoadStore.hopInj,
          ``Fe.Sonatina.Stage3.Place.LoadStore.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LoadStore.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Decoder.objRefines,
          ``Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Forward.dead_objRefines,
          ``Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Forward.sto_objRefines,
          ``Fe.Sonatina.Stage3.Place.LoadStore.Kernel.Wallet.objRefines,
          ``Fe.Sonatina.Stage3.Place.LoadStore.secSound,
          ``Fe.Sonatina.Stage3.Place.ObjLs.hopV,
          ``Fe.Sonatina.Stage3.Place.ObjLs.hopInj,
          ``Fe.Sonatina.Stage3.Place.ObjLs.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ObjLs.checkUpdate_sound,
          ``Fe.Sonatina.Cfg.AddFresh.addOkWithB_sound,
          ``Fe.Sonatina.Cfg.AddFresh.pure_of_arithInst,
          ``Fe.Sonatina.Cfg.IntVars.intVars_init,
          ``Fe.Sonatina.Cfg.IntVars.intVars_step,
          ``Fe.Sonatina.Cfg.IntVars.intVars_call,
          ``Fe.Sonatina.Cfg.IntVars.intVars_enter,
          ``Fe.Sonatina.Stage3.Place.LsrSpec.valInst_run,
          ``Fe.Sonatina.Stage3.Place.LsrSpec.affP_sound,
          ``Fe.Sonatina.Stage3.Place.LsrSpec.affP_val,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.init_val,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.loopInv_succ,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.loopInv_hdr,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.loopInv_other,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.loopInv_zero,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.completes_lsr,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.completes_call,
          ``Fe.Sonatina.Stage3.Place.LsrAlias.lsr_sim,
          ``Fe.Sonatina.Stage3.Place.Lsr.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.Lsr.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Lsr.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Lsr.Kernel.tested_funcSim,
          ``Fe.Sonatina.Stage3.Place.LsrP.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.LsrP.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LsrP.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.LsrP.Kernel.tested_funcSim,
          ``Fe.Sonatina.Stage3.Place.SigOpt.secCheck_sound,
          ``Fe.Sonatina.Stage3.Place.SigOpt.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.SigOpt.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e1_refines,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e2_refines,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e3_refines,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e4_refines,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e5_refines,
          ``Fe.Sonatina.Stage3.Place.SigOpt.Kernel.e2_objRefines,
          ``Fe.Sonatina.Stage3.Place.ConstRef.clone_exec,
          ``Fe.Sonatina.Stage3.Place.ConstRef.execFunc_rw,
          ``Fe.Sonatina.Stage3.Place.ConstRef.sec_remove,
          ``Fe.Sonatina.Stage3.Place.ConstRef.sec_rewrite,
          ``Fe.Sonatina.Stage3.Place.ConstRef.secCheck_sound,
          ``Fe.Sonatina.Stage3.Place.ConstRef.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ConstRef.Kernel.ex_refines,
          ``Fe.Sonatina.Stage3.Place.FoldRules.srinv_params,
          ``Fe.Sonatina.Stage3.Place.FoldRules.srinv_enter,
          ``Fe.Sonatina.Stage3.Place.FoldRules.srinv_ok,
          ``Fe.Sonatina.Stage3.Place.FoldRules.srinv_call,
          ``Fe.Sonatina.Stage3.Place.FoldRules.staticOf_step,
          ``Fe.Sonatina.Stage3.Place.FoldRules.staticWf_of,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hstep_constLoad,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_identity,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_truncZext,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_identity_obl,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_truncZext_obl,
          ``Fe.Sonatina.Stage3.Place.FoldRules.identityBin_val,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_truncSext,
          ``Fe.Sonatina.Stage3.Place.FoldRules.hid_truncSext_obl,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.constSim,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.entrySim,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.foldPhis_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkUpdate_sound,
          ``Fe.Sonatina.Cfg.BrConst.brConst_funcSim,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.Kernel.update_funcSim,
          ``Fe.Sonatina.Cfg.RangeH.decideCond_sound,
          ``Fe.Sonatina.Cfg.RangeH.decidedBy_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.rangeSim,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkFuncR_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.checkUpdateR_soundIf,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.RangeKernel.probe_funcSim,
          ``Fe.Sonatina.Cfg.RangeH.binVal_word,
          ``Fe.Sonatina.Cfg.RangeH.Facts.WHolds.ext,
          ``Fe.Sonatina.Cfg.RangeH.wstep_wholds,
          ``Fe.Sonatina.Cfg.RangeH.wstep_wholds_call,
          ``Fe.Sonatina.Cfg.RangeH.edgeFacts_wholds,
          ``Fe.Sonatina.Cfg.RangeH.enterFacts_wholds,
          ``Fe.Sonatina.Cfg.RangeH.decidedBy_wsound,
          ``Fe.Sonatina.Stage3.Place.RangeClientV.holds_enter_w,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.decidedIW_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.WordKernel.ret_funcSim,
          ``Fe.Sonatina.Stage3.Place.RangeRel.decidedRel_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.decidedR_sound,
          ``Fe.Sonatina.Cfg.RangeH.binVal_shl_imm,
          ``Fe.Sonatina.Cfg.RangeH.Iv.refNe_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel.tail_funcSim,
          ``Fe.Sonatina.Stage3.Place.RangeRel.decidedAlign_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel.vec_funcSim,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.RelKernel.vec_funcSim_nil,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.ivDecided_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.selfDecided_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.decidedZ_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPrune.zSim,
          ``Fe.Sonatina.Stage3.Place.S13.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S13.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Response.les_refines,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.ZeroOptionC.les_refines,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.ZeroOptionC.cfg_refines,
          ``Fe.Sonatina.Cfg.tunnel_funcSim, ``Fe.Sonatina.Cfg.tunnelH_funcSim,
          ``Fe.Sonatina.Stage3.Place.Tunnel.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Tunnel.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Tunnel.checkUpdate_globalsRead,
          ``Fe.Sonatina.H.stepInst_ext, ``Fe.Sonatina.Cfg.ExecBodyO.ext, ``Fe.Sonatina.Cfg.ExecFunc.ext_calls,
          ``Fe.Sonatina.H.State.load_valid, ``Fe.Sonatina.H.Val.cellsOf_valid, ``Fe.Sonatina.H.stepInst_valid,
          ``Fe.Sonatina.Cfg.HStep.valid, ``Fe.Sonatina.Cfg.ExecBodyO.valid, ``Fe.Sonatina.Cfg.OneBlock.valid,
          ``Fe.Sonatina.Cfg.ExecBlocksO.valid, ``Fe.Sonatina.Cfg.depth_valid, ``Fe.Sonatina.Cfg.ExecFunc.valid_calls,
          ``Fe.Sonatina.Cfg.execFunc_valid, ``Fe.Sonatina.Cfg.entry_valid,
          ``Fe.Sonatina.H.stepInst_pure_agree, ``Fe.Sonatina.Cfg.ExecBodyO.word_valid,
          ``Fe.Sonatina.Cfg.ExecBlocksO.word_valid,
          ``Fe.Sonatina.Cfg.Rel.eqSubV_fund, ``Fe.Sonatina.Cfg.CallLe.eqSubV_of_valid, ``Fe.Sonatina.Cfg.FuncSim.ofEqSub,
          ``Fe.Sonatina.Cfg.FuncSimV.trans, ``Fe.Sonatina.Cfg.secRefinesIfH_of_funcSimV,
          ``Fe.Sonatina.Cfg.RelValidTests.sec_refines,
          ``Fe.Sonatina.Stage3.Place.AliasGen.aliasSim_genV, ``Fe.Sonatina.Stage3.Place.AliasGen.aliasSimV_gen,
          ``Fe.Sonatina.Stage3.Place.AliasGenVTests.kbAlias_simV, ``Fe.Sonatina.Stage3.Place.AliasGenVTests.aliasSimV_gen_nil,
          ``Fe.Sonatina.Stage3.Place.AliasGen.enterSim, ``Fe.Sonatina.Stage3.Place.AliasGen.Tests.pair_sim,
          ``Fe.Sonatina.Cfg.EnvFits.execBodyO, ``Fe.Sonatina.Cfg.EnvFits.oneBlock,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.reuse_funcSimAt,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.winInv_stmt, ``Fe.Sonatina.Stage3.Place.ReuseWord.winInv_body,
          ``Fe.Sonatina.Stage3.Place.ReuseWord.winInv_oneBlock, ``Fe.Sonatina.Stage3.Place.ReuseWord.Tests.dom_funcSimAt,
          ``Fe.Sonatina.Cfg.merge_sim, ``Fe.Sonatina.Cfg.merge_funcSim, ``Fe.Sonatina.Cfg.mergeH_funcSim,
          ``Fe.Sonatina.Cfg.chain_run, ``Fe.Sonatina.Cfg.path_run, ``Fe.Sonatina.Cfg.arrive,
          ``Fe.Sonatina.Cfg.mergeLangH, ``Fe.Sonatina.Cfg.esLawsHSub,
          ``Fe.Sonatina.Stage3.Place.Merge.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Merge.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Merge.checkUpdate_globalsRead,
          ``Fe.Sonatina.Cfg.trim_sim, ``Fe.Sonatina.Cfg.trim_funcSimAt, ``Fe.Sonatina.Cfg.neverRet_module,
          ``Fe.Sonatina.Stage3.Place.Trim.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Trim.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Trim.checkUpdate_globalsRead,
          ``Fe.Sonatina.Cfg.FuncSim.trans_eqWith, ``Fe.Sonatina.Cfg.checkVia_funcSim,
          ``Fe.Sonatina.Cfg.AdceVia.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.AdceVia.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceVia.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceVia.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.PairStep.secCheckUpdateWith_sound,
          ``Fe.Sonatina.Stage3.Place.PairStep.checkUpdateWith_sound,
          ``Fe.Sonatina.Cfg.DefinedH.defined, ``Fe.Sonatina.Cfg.DefinedH.entry_inv,
          ``Fe.Sonatina.Cfg.DefinedH.point_zero, ``Fe.Sonatina.Cfg.DefinedH.point_succ,
          ``Fe.Sonatina.Cfg.DefinedH.execBody_inv, ``Fe.Sonatina.Cfg.DefinedH.prefix_inv,
          ``Fe.Sonatina.Cfg.DefinedH.blockInv_of_point,
          ``Fe.Sonatina.Cfg.DefinedH.oneBlock_inv, ``Fe.Sonatina.Cfg.DefinedH.reaches_inv,
          ``Fe.Sonatina.Cfg.DefinedH.blockInv_run, ``Fe.Sonatina.Cfg.DefinedH.stmt_uses,
          ``Fe.Sonatina.Cfg.DefinedH.term_uses, ``Fe.Sonatina.Cfg.DefinedH.phi_operand,
          ``Fe.Sonatina.Cfg.DefinedH.decl_unique, ``Fe.Sonatina.Cfg.rmD_stepRefines,
          ``Fe.Sonatina.H.Val.fitsIn_cells_length, ``Fe.Sonatina.H.Val.zeroOf_cells,
          ``Fe.Sonatina.H.cells_int_zero, ``Fe.Sonatina.H.State.loadTy_write,
          ``Fe.Sonatina.H.write_append, ``Fe.Sonatina.H.zeroOf_write_eq_memzero,
          ``Fe.Sonatina.H.Ty.hType_sizeOf, ``Fe.Sonatina.H.Ty.hType_zeroOf,
          ``Fe.Sonatina.H.State.loadTy_of_cells, ``Fe.Sonatina.H.Val.zeroOf_fitsIn,
          ``Fe.Sonatina.H.State.loadTy_fitsIn, ``Fe.Sonatina.H.State.range_no_wrap,
          ``Fe.Sonatina.H.State.load_fits,
          ``Fe.Sonatina.Stage3.Place.MemLeg.writeLeaves_eq,
          ``Fe.Sonatina.Stage3.Place.MemLeg.writeLeaves_private,
          ``Fe.Sonatina.Stage3.Place.MemLeg.writeLeaves_mapped,
          ``Fe.Sonatina.Stage3.Place.MemLeg.cellsAt_writeLeaves,
          ``Fe.Sonatina.Stage3.Place.MemLeg.copyWin_run,
          ``Fe.Sonatina.Stage3.Place.MemLeg.aggSrcs_sound,
          ``Fe.Sonatina.Stage3.Place.MemLeg.loadStmts_run,
          ``Fe.Sonatina.Stage3.Place.MemLeg.stepInst_mstore_agg,
          ``Fe.Sonatina.Stage3.Place.MemLeg.loadTy_leaf,
          ``Fe.Sonatina.Stage3.Place.MemLeg.loadWin_run,
          ``Fe.Sonatina.Stage3.Place.MemLeg.stepInst_mload_agg,
          ``Fe.Sonatina.Stage3.Place.MemLeg.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.MemLeg.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.MemLeg.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.MemLeg.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.func_sim,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.secRefines_of_whySec,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.check_sound,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.Tests.kernel_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.Tests.kernel_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ExpandAbi.Tests.kernel_refines,
          ``Fe.Sonatina.Stage3.Place.ObjLower.func_sim,
          ``Fe.Sonatina.Stage3.Place.ObjLower.secRefines_of_whySec,
          ``Fe.Sonatina.Stage3.Place.ObjLower.check_sound,
          ``Fe.Sonatina.Stage3.Place.ObjLower.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ObjLower.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.kernel_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.kernel_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.kernel_refines,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.f1_not_accepted,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.f1_not_accepted_update,
          ``Fe.Sonatina.Stage3.Place.ObjLower.Tests.f2_not_accepted,
          ``Fe.Sonatina.Stage3.Place.ObjByval.func_sim,
          ``Fe.Sonatina.Stage3.Place.ObjByval.secRefines_of_whySec,
          ``Fe.Sonatina.Stage3.Place.ObjByval.check_sound,
          ``Fe.Sonatina.Stage3.Place.ObjByval.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ObjByval.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ConstData.checkSec_sound,
          ``Fe.Sonatina.Stage3.Place.ConstData.check_sound,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_refines,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_rfold_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_rfold_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_rfold_refines,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_ffold_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_ffold_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_ffold_refines,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_venum_secCheckUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_venum_checkUpdate,
          ``Fe.Sonatina.Stage3.Place.ObjByval.Tests.kernel_venum_refines,
          ``Fe.Sonatina.H.Val.cellsOf_length,
          ``Fe.Sonatina.H.State.loadV_of_cellsOf,
          ``Fe.Sonatina.H.State.loadV_write,
          ``Fe.Sonatina.H.State.loadV_hType,
          ``Fe.Sonatina.Cfg.injW_call_conv_before,
          ``Fe.Sonatina.Cfg.StRelW.freeze_before,
          ``Fe.Sonatina.Cfg.StRelW.pair_unmapped,
          ``Fe.Sonatina.Cfg.DefinedH.no_clobber_stmt, ``Fe.Sonatina.Cfg.DefinedH.no_clobber_phi,
          ``Fe.Sonatina.Cfg.DefinedH.domAt_succ, ``Fe.Sonatina.Cfg.DefinedH.domAt_edge,
          ``Fe.Sonatina.Cfg.DefinedH.no_domAt_entry,
          ``Fe.Sonatina.Cfg.AdceH.checkFuncS_spec, ``Fe.Sonatina.Cfg.AdceH.rmInstS_dead,
          ``Fe.Sonatina.Cfg.AdceH.drops_run, ``Fe.Sonatina.Cfg.AdceH.body_sim,
          ``Fe.Sonatina.Cfg.AdceH.enter_rm, ``Fe.Sonatina.Cfg.AdceH.adce_sim,
          ``Fe.Sonatina.Cfg.AdceH.checkFunc_sound, ``Fe.Sonatina.Cfg.AdceH.secCheckUpdate_sound,
          ``Fe.Sonatina.Cfg.AdceH.checkUpdate_sound, ``Fe.Sonatina.Cfg.AdceH.checkUpdate_globalsRead,
          ``Fe.Sonatina.Cfg.AdceH.run_read, ``Fe.Sonatina.Cfg.AdceH.evmH_read,
          ``Fe.Sonatina.Cfg.AdceH.evmH_mload, ``Fe.Sonatina.Cfg.AdceH.evmH_keccak,
          ``Fe.Sonatina.Cfg.AdceH.dead_evm, ``Fe.Sonatina.Cfg.AdceH.dead_keccakWords,
          ``Fe.Sonatina.Cfg.AdceH.gepPath_run, ``Fe.Sonatina.Cfg.AdceH.dead_gep,
          ``Fe.Sonatina.Cfg.AdceH.dead_constRef, ``Fe.Sonatina.Cfg.AdceH.dead_constProj,
          ``Fe.Sonatina.Cfg.AdceH.dead_constIndex, ``Fe.Sonatina.Cfg.AdceH.dead_constLoad,
          ``Fe.Sonatina.Cfg.AdceH.srinv_body,
          ``Fe.Sonatina.Cfg.AdceH.dead_objProj, ``Fe.Sonatina.Cfg.AdceH.dead_objIndex,
          ``Fe.Sonatina.Cfg.AdceH.dead_objLoad, ``Fe.Sonatina.Cfg.AdceH.dead_enumMake,
          ``Fe.Sonatina.Cfg.AdceH.dead_enumTag, ``Fe.Sonatina.Cfg.AdceH.dead_enumIsVariant,
          ``Fe.Sonatina.Cfg.AdceH.dead_enumExtract, ``Fe.Sonatina.Cfg.AdceH.dead_enumProj,
          ``Fe.Sonatina.Cfg.AdceH.dead_enumAssertRef, ``Fe.Sonatina.Cfg.AdceH.dead_enumGetTag,
          ``Fe.Sonatina.Cfg.AdceH.dead_bswap, ``Fe.Sonatina.Cfg.AdceH.dead_aggMake,
          ``Fe.Sonatina.Cfg.hstep_rel_le, ``Fe.Sonatina.Cfg.fundInjLeSub,
          ``Fe.Sonatina.Cfg.AdceAlloc.checkFunc_spec, ``Fe.Sonatina.Cfg.AdceAlloc.alloca_run,
          ``Fe.Sonatina.Cfg.AdceAlloc.malloc_run, ``Fe.Sonatina.Cfg.AdceAlloc.alloc_run,
          ``Fe.Sonatina.Cfg.AdceAlloc.objAlloc_run,
          ``Fe.Sonatina.Cfg.AdceAlloc.drops_run, ``Fe.Sonatina.Cfg.AdceAlloc.body_sim,
          ``Fe.Sonatina.Cfg.AdceAlloc.alloc_sim, ``Fe.Sonatina.Cfg.AdceAlloc.checkFunc_sound,
          ``Fe.Sonatina.Cfg.AdceAlloc.FuncSim.trans_eq_inj,
          ``Fe.Sonatina.Cfg.AdceAlloc.FuncSim.trans_inj_eq,
          ``Fe.Sonatina.Cfg.AdceAlloc.Via.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.AdceAlloc.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceAlloc.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceAlloc.checkUpdate_globalsRead,
          ``Fe.Sonatina.Cfg.Collapse.checkFunc_spec, ``Fe.Sonatina.Cfg.Collapse.body_frame,
          ``Fe.Sonatina.Cfg.Collapse.body_get, ``Fe.Sonatina.Cfg.Collapse.local_scalar,
          ``Fe.Sonatina.Cfg.Collapse.step_br, ``Fe.Sonatina.Cfg.Collapse.step_brTable,
          ``Fe.Sonatina.Cfg.Collapse.reaches_spec, ``Fe.Sonatina.Cfg.Collapse.collapse_goes,
          ``Fe.Sonatina.Cfg.Collapse.termOk_cases, ``Fe.Sonatina.Cfg.Collapse.chase_run,
          ``Fe.Sonatina.Cfg.Collapse.collapse_exec, ``Fe.Sonatina.Cfg.Collapse.collapse_funcSim,
          ``Fe.Sonatina.Cfg.AdceNorm.finish_sound, ``Fe.Sonatina.Cfg.AdceNorm.go_sound,
          ``Fe.Sonatina.Cfg.AdceNorm.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.AdceNorm.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceNorm.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AdceNorm.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ExamplesGlobals.Lottery.refines,
          ``Fe.Sonatina.Stage3.Place.ExamplesGlobals.Lottery.refines_bin,
          ``Fe.Sonatina.Stage3.Place.ExamplesGlobals.Lottery.deploy_code,
          ``Fe.Sonatina.Stage3.Place.ExamplesGlobals.Lottery.globalsRead,
          ``Fe.Sonatina.Stage3.Place.ExamplesGlobals.Blake2F.embeds,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.Probe.refines,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.Probe.refines_bin,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.Probe.deploy_code,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.refines,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.refines_bin,
          ``Fe.Sonatina.Stage3.Place.ExamplesSpill.MultiToken.deploy_code,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.secCheck_sound,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.check_sound,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.secCheck_globalsRead,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.check_globalsRead,
          ``Fe.Sonatina.Stage3.Place.EvmLeg.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Examples.FeConstant.refines_bin,
          ``Fe.Sonatina.Stage3.Place.Examples.FeConstant.deploy_code,
          ``Fe.Sonatina.Stage3.Place.Examples.FeERC20.refines_bin,
          ``Fe.Sonatina.Stage3.Place.Examples.FeERC20.deploy_code,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.refines_bin_h00,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.deploy_code_bin,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.globalsRead_mem,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.refines_bin_h00,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.deploy_code_bin,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.globalsRead_mem,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.refines_bin_h00,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.deploy_code_bin,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.globalsRead_mem,
          ``Fe.Sonatina.Stage3.Place.Prune.addFuncs_refines,
          ``Fe.Sonatina.Stage3.Place.Prune.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.KbAlias.aliasSim,
          ``Fe.Sonatina.Stage3.Place.KbAlias.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.KbAlias.holds_enter,
          ``Fe.Sonatina.Stage3.Place.KbAlias.body_map,
          ``Fe.Sonatina.Stage3.Place.KbAlias.checkUpdate_soundIf,
          ``Fe.Sonatina.Cfg.RangeH.relAt_sound,
          ``Fe.Sonatina.Cfg.RangeH.guard_edge,
          ``Fe.Sonatina.Cfg.RangeH.guard_enter,
          ``Fe.Sonatina.Cfg.RangeH.gstep_holds,
          ``Fe.Sonatina.Cfg.RangeH.gstep_call,
          ``Fe.Sonatina.Cfg.RangeH.GFacts.Holds.ext,
          ``Fe.Sonatina.Stage3.Place.KbAlias.GuardKernel.view_funcSim,
          ``Fe.Sonatina.Stage3.Place.KbAlias.checkFuncT_sound,
          ``Fe.Sonatina.Stage3.Place.KbAlias.holds_enterT,
          ``Fe.Sonatina.Stage3.Place.KbDemand.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.KbDemand.demandSim,
          ``Fe.Sonatina.Stage3.Place.KbDemand.step_demand,
          ``Fe.Sonatina.Stage3.Place.KbDemand.subst_agree,
          ``Fe.Sonatina.Stage3.Place.KbDemand.Kernel.narrow_funcSim,
          ``Fe.Sonatina.Cfg.DemandRel.AgreeOn.eq_of_full,
          ``Fe.Sonatina.Cfg.DemandRel.bin_agree,
          ``Fe.Sonatina.Cfg.RangeH.codeStep_holds,
          ``Fe.Sonatina.Cfg.RangeH.Transfer.int_sound,
          ``Fe.Sonatina.Cfg.RangeH.Transfer.code_sound,
          ``Fe.Sonatina.Stage3.Place.KbAlias.CodeKernel.init_funcSim,
          ``Fe.Sonatina.H.RefinesDeployH.mono,
          ``Ethereum.EVM.Invariant.LambdaCall.frame_calldataFits,
          ``Ethereum.EVM.Invariant.LambdaCall.frame_codeFits,
          ``Ethereum.EVM.Invariant.xiOk_initFits,
          ``Fe.Sonatina.Cfg.RangeH.binIv_sound,
          ``Fe.Sonatina.Cfg.RangeH.stepFacts_holds,
          ``Fe.Sonatina.Cfg.RangeH.edgeFacts_holds,
          ``Fe.Sonatina.Cfg.RangeH.enterFacts_holds,
          ``Fe.Sonatina.Stage3.Place.DefFacts.defPoint_zero,
          ``Fe.Sonatina.Stage3.Place.DefFacts.defPoint_succ,
          ``Fe.Sonatina.Stage3.Place.DefFacts.defPoint_edge,
          ``Fe.Sonatina.Stage3.Place.DefFacts.defPoint_stab,
          ``Fe.Sonatina.Stage3.Place.AggAlias.aliasSim,
          ``Fe.Sonatina.Stage3.Place.AggAlias.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.AggAlias.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.ScalarCanon.rwSim,
          ``Fe.Sonatina.Stage3.Place.ScalarCanon.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.ScalarCanon.Kernel.tested_funcSim,
          ``Fe.Sonatina.Stage3.Place.ScalarCanon.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.CastAlias.aliasSim,
          ``Fe.Sonatina.Stage3.Place.CastAlias.checkFunc_sound,
          ``Fe.Sonatina.Cfg.AddFresh.addFresh_sim,
          ``Fe.Sonatina.Cfg.AddFresh.addOkB_sound,
          ``Fe.Sonatina.Stage3.Place.AggSplit.aliasSim,
          ``Fe.Sonatina.Stage3.Place.AggSplit.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.AggSplit.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.AggComb.rwSim,
          ``Fe.Sonatina.Stage3.Place.AggEnum.dropSim,
          ``Fe.Sonatina.Stage3.Place.AggComb.aliasSim,
          ``Fe.Sonatina.Stage3.Place.AggComb.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.TrivPhi.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.TrivPhi.Kernel.tested_funcSim,
          ``Fe.Sonatina.Stage3.Place.TrivPhi.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.TrivPhi.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.TrivPhi.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.CleanupX.hopsAB_sound,
          ``Fe.Sonatina.Stage3.Place.CleanupX.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.CleanupX.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.CleanupX.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.CleanupCut.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.CleanupCut.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.TermEq.termSim,
          ``Fe.Sonatina.Stage3.Place.TermEq.termSimV,
          ``Fe.Sonatina.Stage3.Place.BrCanonX.normCond_spec,
          ``Fe.Sonatina.Stage3.Place.BrCanonX.termOk_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanonX.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanonX.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.BrCanonX.checkUpdate_sound,
          ``Fe.Sonatina.Cfg.BrConstX.step_brTable_imm,
          ``Fe.Sonatina.Cfg.BrConstX.brConstX_funcSim,
          ``Fe.Sonatina.Stage3.Place.ImmFold.stepInst_ovf,
          ``Fe.Sonatina.Stage3.Place.BranchPruneX.constSimO,
          ``Fe.Sonatina.Stage3.Place.BranchPruneX.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPruneX.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.BranchPruneX.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Early.checkAdce_sound,
          ``Fe.Sonatina.Stage3.Place.Early.checkCfgCleanup_sound,
          ``Fe.Sonatina.Stage3.Place.Early.checkPostCfgCleanup_sound,
          ``Fe.Sonatina.Stage3.Place.Early.checkRounds_sound,
          ``Fe.Sonatina.H.RefinesOnH.of_frame,
          ``Fe.Sonatina.H.RefinesDeployH.of_frame,
          ``Fe.Sonatina.H.ObjRefinesQ.deploy_excuse,
          ``Fe.Sonatina.Stage3.Place.Group.checkSteps_sound,
          ``Fe.Sonatina.Stage3.Place.Group.dropOk_sound,
          ``Fe.Sonatina.Stage3.Place.Group.subsCheck_sound,
          ``Fe.Sonatina.Stage3.Place.Group.subsCheck_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Group.subsBefore_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Group.subsBefore_perFunction,
          ``Fe.Sonatina.Stage3.Place.Group.check_sound,
          ``Fe.Sonatina.Stage3.Place.Group.check_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Group.before_of_allEmpty,
          ``Fe.Sonatina.Stage3.Place.Group.globalsRead_before,
          ``Fe.Sonatina.Stage3.Place.ModOpt.passOk_sound,
          ``Fe.Sonatina.Stage3.Place.ModOpt.checkFrom_sound,
          ``Fe.Sonatina.Stage3.Place.ModOpt.check_sound,
          ``Fe.Sonatina.Stage3.Place.ModOpt.check_globalsRead,
          ``Fe.Sonatina.Stage3.Place.ModOpt.check_of_eq,
          ``Fe.Sonatina.Stage3.Place.ModOpt.check_of_unoptimized,
          ``Fe.Sonatina.Stage3.Place.Inline.raw_funcSimAt,
          ``Fe.Sonatina.Stage3.Place.Inline.delete_funcSim,
          ``Fe.Sonatina.Stage3.Place.Inline.full_funcSimAt,
          ``Fe.Sonatina.Stage3.Place.Inline.site_sound,
          ``Fe.Sonatina.Stage3.Place.Inline.replay_sound,
          ``Fe.Sonatina.Stage3.Place.Inline.secOk_sound,
          ``Fe.Sonatina.Stage3.Place.Inline.stepOk_sound,
          ``Fe.Sonatina.Stage3.Place.Inline.Examples.FeConstant.modopt_check,
          ``Fe.Sonatina.Stage3.Place.Cae.bnd_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.sbnd_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.saddoSafe_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.zextT_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.wzStep_wholds,
          ``Fe.Sonatina.Stage3.Place.Cae.holds_enter_tw,
          ``Fe.Sonatina.Stage3.Place.Cae.guardPoint_stmt,
          ``Fe.Sonatina.Stage3.Place.Cae.guardPoint_zero,
          ``Fe.Sonatina.Stage3.Place.Cae.guardDom_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.clz_val,
          ``Fe.Sonatina.Stage3.Place.Cae.flagFalse_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.twinSim,
          ``Fe.Sonatina.Stage3.Place.Cae.flagSim,
          ``Fe.Sonatina.Stage3.Place.Cae.checkFunc_sound,
          ``Fe.Sonatina.Stage3.Place.Cae.secCheckUpdate_soundIf,
          ``Fe.Sonatina.Stage3.Place.Cae.checkUpdate_soundIf,
          ``Fe.Sonatina.Cfg.AdceH.dead_divOvf,
          ``Fe.Sonatina.Cfg.Hop.checkPair_sound,
          ``Fe.Sonatina.Cfg.Hop.checkFunc_sound,
          ``Fe.Sonatina.Cfg.Hop.immKb_ok,
          ``Fe.Sonatina.Stage3.Place.HopDecide.hopKb_ok,
          ``Fe.Sonatina.Stage3.Place.Hop.secCheckUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Hop.checkUpdate_sound,
          ``Fe.Sonatina.Stage3.Place.Hop.checkUpdate_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.checkPrune_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkExpandAbi_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkPruneFuncs_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkEvmLegalize_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkExpandAbi_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkPruneFuncs_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkEvmLegalize_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkWith_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Head.checkWith_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Head.globalsRead_withDecls,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkConstData_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjectCombine_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjOutParam_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjByvalAbi_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjAbiElide_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLoadStore_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLowerOf_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLower_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLower_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkConstData_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjectCombine_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjOutParam_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjByvalAbi_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjAbiElide_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLoadStore_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkObjLowerOf_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkWith_sound,
          ``Fe.Sonatina.Stage3.Place.Early.Front.checkWith_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Select.secRefines_of_funcs,
          ``Fe.Sonatina.Stage3.Place.Select.secCheck_refines,
          ``Fe.Sonatina.Stage3.Place.Select.check_sound,
          ``Fe.Sonatina.Stage3.Place.Select.secCheck_globalsRead,
          ``Fe.Sonatina.Stage3.Place.Select.globalsRead_of_check,
          ``Fe.Sonatina.Stage3.Place.Select.moduleOfJson_eq,
          ``Fe.Sonatina.Stage3.Place.Select.moduleOfUnoptimized_eq,
          ``Fe.Sonatina.Stage3.Place.Select.handover_unoptimized_eq,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.StorageOther.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.StorageOther.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.StorageOther.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.StorageOther.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.MultiToken.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.MultiToken.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.MultiToken.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.MultiToken.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FieldProj.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FieldProj.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FieldProj.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FieldProj.refines_bin_ir_unoptimized,
          ``Fe.Sonatina.Stage3.Place.O1Examples.FeERC20.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.FeERC20.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.FeERC20.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.WETH9.refines_bin_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.WETH9.deploy_code_bin_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.FeCodeScalar.deployed_bin_ir,
          ``Fe.Sonatina.Stage3.Place.O1Examples.WETH9.globalsRead_ir,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.refines_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.deploy_code_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.globalsRead_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.refines_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.deploy_code_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.globalsRead_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.refines_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.deploy_code_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.WETH9.globalsRead_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.refines_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.deploy_code_bin_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.globalsRead_early,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.refines_bin_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.deploy_code_bin_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeConstant.globalsRead_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.refines_bin_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.deploy_code_bin_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.FeERC20.globalsRead_head,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.refines_bin_h00,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.deploy_code_bin,
          ``Fe.Sonatina.Stage3.Place.S13.Examples.Identity.globalsRead_mem].contains n then
      some n
    else none
  for n in capstones.toArray.qsort (fun a b => a.toString < b.toString) do
    let axs ← collectAxioms n
    let (nd, other) := axs.partition (fun a => (`_nativeDecide).isPrefixOf a || a.toString.endsWith "_native_decide" ||
      (a.toString.splitOn "native").length > 1)
    let other := other.qsort (fun a b => a.toString < b.toString)
    IO.println s!"{n}: {other.toList} + {nd.size} native_decide"
