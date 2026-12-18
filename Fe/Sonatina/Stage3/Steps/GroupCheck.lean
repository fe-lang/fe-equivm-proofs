import Fe.Sonatina.Stage3.Steps.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.AggAliasCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck
import Fe.Sonatina.Stage3.Steps.BrCanonCheck
import Fe.Sonatina.Stage3.Steps.KbAliasCheck
import Fe.Sonatina.Stage3.Steps.LoadStoreCheck
import Fe.Sonatina.Stage3.Steps.MergeCheck
import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.RangeRecord
import Fe.Sonatina.Stage3.Steps.ScalarCanonCheck
import Fe.Sonatina.Stage3.Steps.SccpAliasCheck
import Fe.Sonatina.Stage3.Steps.SigOpt
import Fe.Sonatina.Stage3.Steps.OrderedStorePairsCheck
import Fe.Sonatina.Stage3.Steps.TrivPhiCheck

/-!
# Lightweight pure checker subset for `Group`

Pure executable definitions for splitting `Group.check` into empty passes, pure lightweight passes
(`AdceNorm`, `Merge`, `LoadStore`, `AggAlias`, `SigOpt`, `Prune`), and any remaining passes that
still depend on heavier checker modules. This file has no dependency on `H.Sem`, `EVMLean`, or
`Mathlib`, keeping leaf proof files that import it around ~0.85 GB RSS.
-/

namespace Fe.Sonatina.Stage3.Place.Group

open Fe.Sonatina Fe.Sonatina.H

/-- The object immediately after step `i` of `cs`, given `h` after the last step. -/
def stepBefore (cs : List Step) (i : Nat) (h : H.Object) : H.Object :=
  before (cs.drop (i + 1)) h

/-- The `i`-th step of `cs`, or an empty step if `i` is out of bounds. -/
def stepAt (cs : List Step) (i : Nat) : Step :=
  cs.getD i (.step ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩)

/-- Every step of `cs` whose index is not listed in `active` is empty. -/
def nonActiveEmpty (active : List Nat) (cs : List Step) : Bool :=
  (cs.zipIdx).all fun (c, i) => active.contains i || emptyStep c

/-- Check a list of pass indices using a per-index checker `chk`. -/
def checkIndices (chk : Nat → H.Object → Step → Bool) (idxs : List Nat) (cs : List Step) (h : H.Object) : Bool :=
  idxs.all fun i => chk i (stepBefore cs i h) (stepAt cs i)

/-- Combine a single pure pass-index check with the remaining pure pass-index checks. -/
theorem checkIndices_cons {chk : Nat → H.Object → Step → Bool} {i : Nat} {rest : List Nat}
    {cs : List Step} {h : H.Object}
    (h1 : checkIndices chk [i] cs h = true)
    (h2 : checkIndices chk rest cs h = true) :
    checkIndices chk (i :: rest) cs h = true := by
  simp only [checkIndices, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

/-- Lightweight executable sub-step checker (no soundness proof field). -/
structure PureSub where
  /-- The step kind string this checker handles. -/
  kind : String
  /-- Pure executable check given the object after the step and the sub-step. -/
  check : H.Object → Sub → Bool

/-- Build a `PureSub` from a `checkUpdate`-style checker `h → init → runtime → Bool`. -/
def PureSub.ofUpdate (kind : String) (check : H.Object → List HFunc → List HFunc → Bool) : PureSub where
  kind := kind
  check h s := check h s.changed.init s.changed.runtime

/-- Pure copy of `Sub.perFunction`: split a sub-step into one sub-step per listed function. -/
def purePerFunction (s : Sub) : List Sub :=
  s.changed.init.map (fun f => { s with changed := ⟨[f], []⟩ }) ++
    s.changed.runtime.map fun f => { s with changed := ⟨[], [f]⟩ }

/-- Pure copy of `stepsAfter`: pair each sub-step with the object after it. -/
def pureStepsAfter : List Sub → H.Object → H.Object × List (Sub × H.Object)
  | [], h => (h, [])
  | s :: ss, h =>
    let r := pureStepsAfter ss h
    (s.changed.before r.1, (s, r.1) :: r.2)

/-- Disjunction of two `PureSub` checkers, evaluated per function as in `SubCheck.orElse`. -/
def PureSub.orElse (kind : String) (a b : PureSub) : PureSub where
  kind := kind
  check h s := (pureStepsAfter (purePerFunction s) h).2.all fun p => a.check p.2 p.1 || b.check p.2 p.1

/-- Pure version of `stepOk`: empty sub-steps pass; otherwise dispatch by kind in `scs`. -/
def pureStepOk (scs : List PureSub) (s : Sub) (h : H.Object) : Bool :=
  s.changed.isEmpty ||
    match scs.find? (·.kind == s.kind) with
    | some sc => sc.check h s
    | none => false

/-- Pure version of `checkSteps`: check each sub-step against the object after it. -/
def pureCheckSteps (scs : List PureSub) : List Sub → H.Object → Bool
  | [], _ => true
  | s :: ss, h => pureStepOk scs s (subsBefore ss h) && pureCheckSteps scs ss h

/-- Pure version of `dropOk`: check dropped functions with `Prune.checkUpdate` when `prune` is true. -/
def pureDropOk (prune : Bool) (h : H.Object) (d : Prune.Dropped) : Bool :=
  if prune then Prune.checkUpdate h d else d.isEmpty

/-- Pure version of `subsCheck`: check a pass step using only pure sub-step checkers. -/
def pureSubsCheck (scs : List PureSub) (prune : Bool) (h : H.Object) : Step → Bool
  | .step c => c.added.isEmpty && pureDropOk prune h c.dropped && pureCheckSteps scs c.steps (c.dropped.before h)
  | .unread _ => false

/-- Pure `AdceNorm` sub-step checker. -/
def pureAdce (kind : String) : PureSub := .ofUpdate kind AdceNorm.checkUpdate

/-- Pure `Merge` sub-step checker. -/
def pureMerge (kind : String) : PureSub := .ofUpdate kind Merge.checkUpdate

/-- Pure section-level update checker lifted from a pair checker `cf structs globals f f'`. -/
def purePairSec (cf : List (String × List Ty) → List HGlobal → HFunc → HFunc → Bool)
    (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || cf S'.module.structs S'.module.globals f f'

/-- Pure object-level update checker lifted from a pair checker `cf structs globals f f'`. -/
def purePairUpdate (cf : List (String × List Ty) → List HGlobal → HFunc → HFunc → Bool)
    (h' : H.Object) (init runtime : List HFunc) : Bool :=
  purePairSec cf h'.init init && purePairSec cf h'.runtime runtime

/-- Pure `AggAlias` sub-step checker (sufficient whenever `AggAlias` accepts without `AggSplit`/`AggComb`). -/
def pureAggAlias (kind : String) : PureSub := .ofUpdate kind (purePairUpdate AggAlias.checkFunc)

/-- Pure `SigOpt` sub-step checker. -/
def pureSigOpt (kind : String) : PureSub := .ofUpdate kind SigOpt.checkUpdate

/-- Pure `BrCanon` sub-step checker. -/
def pureBrCanon (kind : String) : PureSub := .ofUpdate kind BrCanon.checkUpdate

/-- Pure `Merge` or `TrivPhi` sub-step checker evaluated per function (matching `cleanupAs`). -/
def pureCleanup (kind : String) : PureSub where
  kind := kind
  check h s := (pureStepsAfter (purePerFunction s) h).2.all fun p =>
    Merge.checkUpdate p.2 p.1.changed.init p.1.changed.runtime ||
      TrivPhi.checkUpdate p.2 p.1.changed.init p.1.changed.runtime

/-- Pure `ScalarCanon` sub-step checker. -/
def pureScalarCanon (kind : String) : PureSub := .ofUpdate kind ScalarCanon.checkUpdate

/-- Pure `LoadStore` sub-step checker. -/
def pureLoadStore (kind : String) : PureSub := .ofUpdate kind (purePairUpdate LoadStore.checkFunc)

/-- Pure `BranchPrune` sub-step checker (pure mirror of `BranchPrune.checkFunc`). -/
def pureBranchPrune (kind : String) : PureSub := .ofUpdate kind (purePairUpdate BranchPrune.checkFuncPure)

/-- Pure `GepFold` sub-step checker evaluated per function (matching the first arm of `sccpFoldAs`). -/
def pureGepFold (kind : String) : PureSub where
  kind := kind
  check h s := (pureStepsAfter (purePerFunction s) h).2.all fun p =>
    purePairUpdate (fun structs _ => GepFold.checkFunc structs) p.2 p.1.changed.init p.1.changed.runtime

/-- Pure checker for `branch_canonicalize`. -/
def pureBrCanonPass (h : H.Object) (c : Step) : Bool :=
  pureSubsCheck [pureBrCanon "branch_canonicalize"] false h c

/-- Pure subset of `sccpPass`: handles `adce` and `cfg_cleanup` (`Merge`). -/
-- Also covers `sccp_fold` (`GepFold`) and `sccp_prune` (`BranchPrune.checkFuncPure`).
def pureSccp (h : H.Object) (c : Step) : Bool :=
  pureSubsCheck [pureAdce "adce", pureCleanup "cfg_cleanup", pureGepFold "sccp_fold", pureBranchPrune "sccp_prune"] false h c

/-- Pure subset of `cfgCleanupPass`: handles `Merge`. -/
def pureCfgCleanup (h : H.Object) (c : Step) : Bool :=
  pureSubsCheck [pureCleanup "cfg_cleanup"] false h c

/-- Pure checker for `prune_funcs`. -/
def purePrune (h : H.Object) (c : Step) : Bool :=
  pureSubsCheck [] true h c

/-- Pure checker for a signature optimization pass. -/
def pureSigOptPass (name : String) (h : H.Object) (c : Step) : Bool :=
  pureSubsCheck [pureSigOpt name] false h c

/-- Pure subset of `aggregatePasses[i]`, returning `false` for kinds needing heavy checkers. -/
def pureAggregateCheckAt : Nat → H.Object → Step → Bool
  | 0 => pureCfgCleanup
  | 1 => pureSubsCheck [pureAggAlias "aggregate_combine"] false
  | 2 => pureSubsCheck [.orElse "aggregate_scalarize" (pureAggAlias "aggregate_scalarize") (pureAdce "aggregate_scalarize")] false
  | 3 => pureCfgCleanup
  | 4 => pureSubsCheck [pureScalarCanon "scalar_canonicalize"] false
  | 6 => pureSccp
  | 7 => pureCfgCleanup
  | 8 => pureSubsCheck [pureSigOpt "uniform_const_arg", pureSigOpt "const_call_args"] false
  | 9 => pureSigOptPass "dead_arg_elim"
  | 10 => pureSigOptPass "forwarded_ret_elim"
  | 11 => pureSigOptPass "dead_ret_elim"
  | 12 => pureSigOptPass "dead_arg_elim"
  | 13 => pureCfgCleanup
  | 14 => pureBrCanonPass
  | 15 => pureSubsCheck [pureLoadStore "load_store"] false
  | 16 => pureSubsCheck [pureScalarCanon "scalar_canonicalize"] false
  | 18 => pureSccp
  | 19 => pureBrCanonPass
  | 20 => pureCfgCleanup
  | _ => fun _ _ => false

/-- Pure subset of `rawPasses[i]`, returning `false` for kinds needing heavy checkers. -/
def pureRawCheckAt : Nat → H.Object → Step → Bool
  | 0 => pureCfgCleanup
  | 1 => pureBrCanonPass
  | 2 => pureSubsCheck [pureScalarCanon "scalar_canonicalize"] false
  | 4 => pureSubsCheck [pureCleanup "cfg_cleanup"] false
  | 5 => pureCfgCleanup
  | 6 => pureBrCanonPass
  | 7 => pureSubsCheck [pureLoadStore "load_store"] false
  | 11 => pureSccp
  | 13 => pureSubsCheck [pureScalarCanon "scalar_canonicalize"] false
  | 14 => pureSubsCheck [pureLoadStore "load_store"] false
  | 15 => pureSccp
  | 16 => pureBrCanonPass
  | 17 => pureCfgCleanup
  | 18 => pureSubsCheck [pureAdce "mem_adce", pureMerge "mem_cfg_cleanup"] false
  | 20 => pureSccp
  | 21 => pureSubsCheck [pureAdce "load_store"] false
  | _ => fun _ _ => false

/-- Pure subset of `constrefPasses[i]`, returning `false` for kinds needing heavy checkers. -/
def pureConstrefCheckAt : Nat → H.Object → Step → Bool
  | 1 => pureSigOptPass "dead_arg_elim"
  | 2 => purePrune
  | 3 => pureSccp
  | 4 => pureCfgCleanup
  | 5 => purePrune
  | _ => fun _ _ => false

/-- Pass names of `constrefPasses` in execution order (places 0 to 5). -/
def constrefPassNames : List String :=
  ["constref_specialize", "dead_arg_elim", "prune_funcs", "sccp", "cfg_cleanup", "prune_funcs"]

/-- Pass names of `aggregatePasses` in execution order (places 19 to 39). -/
def aggregatePassNames : List String :=
  ["cfg_cleanup", "aggregate_combine", "aggregate_scalarize", "cfg_cleanup",
    "scalar_canonicalize", "known_bits_simplify", "sccp", "cfg_cleanup",
    "uniform_const_arg", "dead_arg_elim", "forwarded_ret_elim", "dead_ret_elim",
    "dead_arg_elim", "cfg_cleanup", "branch_canonicalize", "load_store",
    "scalar_canonicalize", "known_bits_simplify", "sccp", "branch_canonicalize", "cfg_cleanup"]

/-- Pass names of `rawPasses` in execution order (places 44 to 65, sidecar version 16). -/
def rawPassNames : List String :=
  ["cfg_cleanup", "branch_canonicalize", "scalar_canonicalize", "gvn", "licm",
    "cfg_cleanup", "branch_canonicalize", "load_store", "checked_arith_elim",
    "merge_index_checks", "range_branch_simplify", "sccp", "loop_strength_reduce",
    "scalar_canonicalize", "load_store", "sccp", "branch_canonicalize", "cfg_cleanup",
    "dead_alloca_trees", "reuse_terminal_word_buffers", "sccp", "load_store"]

/-- Pass names of `rawPassesV17` in execution order (places 44 to 66, sidecar version 17:
    inserts `ordered_store_pairs` at index 18 / place 62). -/
def rawPassNamesV17 : List String :=
  rawPassNames.take 18 ++ ["ordered_store_pairs"] ++ rawPassNames.drop 18

/-- Pure `OrderedStorePairs` sub-step checker. -/
def pureOrderedStorePairs (kind : String) : PureSub := .ofUpdate kind OrderedStorePairs.checkUpdate

/-- Pure subset of `rawPassesV17[i]`, returning `false` for kinds needing heavy checkers. -/
def pureRawCheckAtV17 : Nat → H.Object → Step → Bool
  | i =>
    if i < 18 then pureRawCheckAt i
    else if i == 18 then pureSubsCheck [pureOrderedStorePairs "ordered_store_pairs"] false
    else pureRawCheckAt (i - 1)

end Fe.Sonatina.Stage3.Place.Group
