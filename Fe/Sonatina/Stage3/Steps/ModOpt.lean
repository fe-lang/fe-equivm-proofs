import Fe.Sonatina.Stage3.Steps.Cae
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.Stage3.Steps.CleanupCut
import Fe.Sonatina.Stage3.Steps.BrCanonX
import Fe.Sonatina.Stage3.Steps.BranchPruneX
import Fe.Sonatina.Stage3.Steps.Hop
import Fe.Sonatina.Stage3.Steps.ObjLs
import Fe.Sonatina.Stage3.Steps.ObjSplit
import Fe.Sonatina.Stage3.Steps.AggEnumSplit
import Fe.Sonatina.Stage3.Steps.SccpIntParam
import Fe.Sonatina.Stage3.Steps.InlineSound
import Fe.Sonatina.Stage3.Steps.Select
import Fe.Sonatina.Stage3.Steps.Unoptimized

/-!
# The module optimizer as a sequence of passes (`s4/modsteps`)

At `-O1` the compiler runs its module optimizer (`Compile::optimize`) on the module Fe hands over, `U` (the sidecar's
`ir_unoptimized`), and the section pipeline starts from the optimizer's output, `M` (`ir`): `slice3f_sound` ends at
`Object.ofModule M …`.  The record `mo : Rec` of the optimizer lists its passes in the order the compiler ran them, each
by its name and what it changed (`Pass`: a `Group.Step`, the steps of the pass with the functions each lists as they stood
before it, and the functions it dropped), and `check U M mo si sr` decides that the record takes `U` to `M`:

- the object `M` denotes (`objOf M si sr`: both sections hold all of `M`'s functions) is rebuilt backward, pass by pass
  (`before`), the object after a pass being the object before the next, as in a group of the section pipeline;
- each pass is accepted (`passOk`), given the object after it: a pass that changed nothing is accepted, another by the
  checker of its name in `table` (a `Group.PassCheck`, looked up by name, since the schedule is not fixed), and a pass whose
  name has no checker is refused.  `checkFrom` does both in one fold from the last pass back, so each object is built once
  however long the schedule (`checkFrom_sound`: its object is `before`'s);
- the object before the first pass is a selection of `U` (`Select.check`: each of its functions is `U`'s of its name, with
  `U`'s declarations), or, when no pass changed anything, `U`'s module is `M`'s.

`check_sound` is `ObjRefinesQ` from the object `U` denotes to the one `M` denotes: the bytes that refine the second refine
the first (`slice3g_sound`).  The table is the one plug-in point: a pass gets a checker by an entry here, and nothing else
changes.  Each entry is a checker with its soundness theorem, under the name of the pass the record writes (Sonatina's
`Pass::as_str`, `Step::as_str`): the module passes `dead_func_elim` (`Prune`: a dropped function is never looked up by a run
of the output), `dead_arg_elim` (`SigOpt`) and `inline` (`Inline.passCheck`: the sites replayed on the module, each caller
after a site computed from the witness and proved to refine the caller), the function passes that have a checker in the
section pipeline (`Group`), taken as they are, no new proof (DESIGN §5.1, decision D5): `cfg_cleanup`, `aggregate_combine`,
`aggregate_scalarize`, `branch_canonicalize`, `load_store`, `range_branch_simplify`, `sccp`, `scalar_canonicalize`, `gvn`,
`licm` and `known_bits_simplify`, the elimination of checked arithmetic (`checked_arith_elim`, `Cae`: a checked operation whose
flag the checker decides false made its plain operation, under the conditions of the frame), the dead code `object_load_store`
leaves (`adceAs`: `AdceNorm`), else its forwarded object loads and dead stores (`ObjLs`), and `jump_thread` and `loop_rotate`
(`Hop.jumpThreadPass`, `Hop.loopRotatePass`: each changed function is a block simulation of the function before,
`Cfg.Hop.checkFunc`, its threaded branches decided by `HopDecide.hopKb`).  The steps of `cfg_cleanup` (the pass's and `sccp`'s),
of `branch_canonicalize` and of `sccp_prune` have the section pipeline's checker first and an extended one as the fallback,
entered here only (`cleanupXAs`: `CleanupX`, the trivial phis, the dead phis of forwarding blocks and the branches to one block
with the merging, in one step, and `CleanupCut`, the same after blocks are cut after calls that never return; `brCanonXAs`:
`BrCanonX`, a condition read off its definitions; `branchPruneXAs`: `BranchPruneX`, a `br_table` on an immediate and a branch
on the flag of an overflow operation on constants; `sccpModPass`).  The passes with no checker anywhere (`promote_object_args`,
`loop_unroll_small`, `code_sink`, `bit_scan`, and `merge_index_checks`, which the section pipeline accepts only when it changes
nothing) have no entry.

`check_of_unoptimized`: a sidecar whose `ir` and `ir_unoptimized` are the same text (every `-O0` compile) is accepted with a
record in which no pass changed anything, and no module is compared (`check_of_eq`).
-/

namespace Fe.Sonatina.Stage3.Place.ModOpt

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head Fe.Sonatina.Stage3.Place.Group

/-- One pass of the module optimizer as recorded: its name and what it changed, in the form of a pass of a group (its steps,
    each listing the functions it changed as they stood before it; the functions it dropped), or why the reader could
    not say. -/
structure Pass where
  name : String
  step : Group.Step
  deriving Repr, DecidableEq

/-- The record of the module optimizer: its passes, in the order the compiler ran them. -/
abbrev Rec := List Pass

/-- `cfg_cleanup` steps of the module optimizer: `Group.cleanupAs` (`Merge` or `TrivPhi`), else `CleanupX`, else `CleanupCut`
    (blocks cut after calls that never return, then `CleanupX`).  The section pipeline has `Group.cleanupAs` alone. -/
def cleanupXAs (kind : String) : SubCheck :=
  .orElse kind (cleanupAs kind)
    (.orElse kind (.ofUpdate kind CleanupX.checkUpdate CleanupX.checkUpdate_sound CleanupX.whyUpdate)
      (.ofUpdate kind CleanupCut.checkUpdate CleanupCut.checkUpdate_sound CleanupCut.whyUpdate))

/-- `branch_canonicalize` steps of the module optimizer: `Group.brCanonAs` (`BrCanon`'s three shapes), else `BrCanonX`.  The
    section pipeline has `Group.brCanonAs` alone. -/
def brCanonXAs (kind : String) : SubCheck :=
  .orElse kind (brCanonAs kind) (.ofUpdate kind BrCanonX.checkUpdate BrCanonX.checkUpdate_sound BrCanonX.whyUpdate)

/-- `sccp_prune` steps of the module optimizer: `Group.branchPruneAs` (`BranchPrune`), else `BranchPruneX` (a `br_table` on an
    immediate made the jump to the target it takes; a branch on the flag of an overflow operation whose operands are constants).
    The section pipeline has `Group.branchPruneAs` alone. -/
def branchPruneXAs (kind : String) : SubCheck :=
  .orElse kind (branchPruneAs kind)
    (.ofUpdate kind BranchPruneX.checkUpdate BranchPruneX.checkUpdate_sound (whyBoth BranchPruneX.whyFunc))

/-- `sccp_fold` steps of the module optimizer: `Group.sccpFoldAs` (`GepFold`/`SccpAlias`), else `SccpIntParam`
    (interprocedural integer-parameter & phi class for `i256` algebraic identities). -/
def sccpFoldXAs (kind : String) : SubCheck :=
  .orElse kind (sccpFoldAs kind)
    (.ofUpdate kind SccpIntParam.checkUpdate SccpIntParam.checkUpdate_sound SccpIntParam.whyUpdate)

/-- `sccp` in the module optimizer: `Group.sccpPass`'s checkers, its `cfg_cleanup` steps by `cleanupXAs`,
    its `sccp_fold` steps by `sccpFoldXAs`, and its `sccp_prune` steps by `branchPruneXAs`. -/
def sccpModPass : PassCheck :=
  .ofSubs "sccp" [adceAs "adce", cleanupXAs "cfg_cleanup", sccpFoldXAs "sccp_fold", branchPruneXAs "sccp_prune"]

/-- The checkers of the module passes the verified profile enables, by name: the one plug-in point. -/
def table : List PassCheck :=
  [.ofSubs "dead_func_elim" [] (prune := true),
    Group.sigOptPass "dead_arg_elim",
    .ofSubs "cfg_cleanup" [cleanupXAs "cfg_cleanup"],
    .ofSubs "aggregate_combine"
      [.orElse "aggregate_combine" (aggAliasAs "aggregate_combine")
        (.ofUpdate "aggregate_combine" AggEnumSplit.checkUpdate AggEnumSplit.checkUpdate_sound
          (whyBoth AggEnumSplit.whyFunc))],
    .ofSubs "aggregate_scalarize"
      [.orElse "aggregate_scalarize" (aggAliasAs "aggregate_scalarize")
        (.orElse "aggregate_scalarize"
          (.ofUpdate "aggregate_scalarize" AggEnumSplit.checkUpdate AggEnumSplit.checkUpdate_sound
            (whyBoth AggEnumSplit.whyFunc))
          (.orElse "aggregate_scalarize" (adceAs "aggregate_scalarize")
            (.ofUpdate "aggregate_scalarize" ObjLs.checkUpdate ObjLs.checkUpdate_sound (whyBoth ObjLs.whyFunc))))],
    .ofSubs "branch_canonicalize" [brCanonXAs "branch_canonicalize"],
    .ofSubs "load_store" [loadStoreAs "load_store"],
    .ofSubs "range_branch_simplify" [rangePruneAs "range_branch_simplify"],
    sccpModPass,
    .ofSubs "scalar_canonicalize" [scalarAs "scalar_canonicalize"],
    .ofSubs "gvn" [gvnPruneAs "gvn_prune", gvnAs "gvn_rewrite"],
    .ofSubs "licm" [licmAs "licm", cleanupAs "cfg_cleanup"],
    .ofSubs "known_bits_simplify" [kbAliasAs "known_bits_simplify"],
    .ofSubs "checked_arith_elim" [.ofUpdateIf "checked_arith_elim" Cae.checkUpdate
      (fun rc ic {_ _ _} hc => Cae.checkUpdate_soundIf rc ic hc) Cae.whyUpdate],
    Hop.jumpThreadPass,
    Hop.loopRotatePass,
    .ofSubs "object_load_store" [.orElse "object_load_store" (adceAs "object_load_store")
      (.orElse "object_load_store"
        (.ofUpdate "object_load_store" ObjLs.checkUpdate ObjLs.checkUpdate_sound (whyBoth ObjLs.whyFunc))
        (.ofUpdate "object_load_store" ObjSplit.checkUpdate ObjSplit.checkUpdate_sound (whyBoth ObjSplit.whyFunc)))],
    Inline.passCheck]

/-- The pass changed nothing. -/
def Pass.isEmpty (p : Pass) : Bool := Group.emptyStep p.step

/-- A pass that changed nothing is accepted; another is accepted by the enabled checker of its name, and refused if its
    name has none. -/
def passOk (h : H.Object) (p : Pass) : Bool :=
  p.isEmpty || match table.find? (·.name == p.name) with
    | some pc => pc.check h p.step
    | none => false

/-- The object before the first pass, from the object `h` after the last. -/
def before : Rec → H.Object → H.Object
  | [], h => h
  | p :: ps, h => p.step.apply Changed.before (before ps h)

/-- The object before the first pass, from the object `h` after the last, if every pass is accepted given the object
    after it (the object after a pass is the object before the next), else `none`: one fold from the last pass back, which
    builds each object once (`checkFrom_sound`: the object is `before ps h`). -/
def checkFrom : Rec → H.Object → Option H.Object
  | [], h => some h
  | p :: ps, h => (checkFrom ps h).bind fun hb => if passOk hb p then some (p.step.apply Changed.before hb) else none

/-- The object a handover module denotes, under the symbol tables `si` (constructor) and `sr` (runtime). -/
def objOf (X : Select.Handover) (si sr : List (String × Nat × Nat)) : H.Object :=
  Object.ofModule X.module X.initEntry X.runtimeEntry si sr

/-- The record `mo` takes Fe's module `U` (`ir_unoptimized`) to the optimizer's `M` (`ir`): the two name the same entries,
    and either nothing changed and the modules are equal, or every pass is accepted from the object `M` denotes back,
    and the object before the first pass is a selection of `U` (each of its functions is `U`'s of its name; the same
    declarations). -/
def check (U M : Select.Handover) (mo : Rec) (si sr : List (String × Nat × Nat)) : Bool :=
  decide (U.initEntry = M.initEntry) && decide (U.runtimeEntry = M.runtimeEntry) &&
    ((mo.all Pass.isEmpty && decide (U.module = M.module)) ||
      match checkFrom mo (objOf M si sr) with
      | some top => Select.check U.module U.initEntry U.runtimeEntry top
      | none => false)

/-! ## Soundness -/

/-- A pass that changed nothing leaves the object as it was. -/
theorem Pass.apply_of_isEmpty {p : Pass} (hp : p.isEmpty = true) (h : H.Object) :
    p.step.apply Changed.before h = h := by
  rcases p with ⟨_, _ | _⟩
  · exact Changed.before_of_isEmpty hp h
  · simp [Pass.isEmpty, emptyStep] at hp

/-- An accepted pass: the object before it refines the object after it. -/
theorem passOk_sound (rc ic : ByteArray) {h : H.Object} {p : Pass} (hp : passOk h p = true) :
    ObjRefinesQ rc ic (p.step.apply Changed.before h) h := by
  unfold passOk at hp
  cases he : p.isEmpty with
  | true =>
    rw [Pass.apply_of_isEmpty he]
    exact ObjRefinesQ.refl rc ic h
  | false =>
    cases hf : table.find? (·.name == p.name) with
    | none => simp [he, hf] at hp
    | some pc =>
      simp only [he, hf, Bool.false_or] at hp
      exact pc.soundIf rc ic hp

/-- Every pass is accepted: the fold's object is the object before the first pass, and it refines the object after the
    last. -/
theorem checkFrom_sound (rc ic : ByteArray) : ∀ {ps : Rec} {h t : H.Object},
    checkFrom ps h = some t → t = before ps h ∧ ObjRefinesQ rc ic t h
  | [], h, t, hc => by
    obtain rfl : h = t := Option.some.inj hc
    exact ⟨rfl, ObjRefinesQ.refl rc ic h⟩
  | p :: ps, h, t, hc => by
    cases hb : checkFrom ps h with
    | none => simp [checkFrom, hb] at hc
    | some hb' =>
      obtain ⟨rfl, hr⟩ := checkFrom_sound rc ic hb
      by_cases hp : passOk (before ps h) p = true
      · simp only [checkFrom, hb, Option.bind_some, hp, ite_true, Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, (passOk_sound rc ic hp).trans hr⟩
      · simp [checkFrom, hb, hp] at hc

/-- Putting functions back keeps each section's symbols. -/
theorem subsBefore_symbols : ∀ (ss : List Sub) (h : H.Object),
    (subsBefore ss h).init.symbols = h.init.symbols ∧ (subsBefore ss h).runtime.symbols = h.runtime.symbols
  | [], _ => ⟨rfl, rfl⟩
  | _ :: ss, h => subsBefore_symbols ss h

/-- `before` keeps each section's symbols: the passes put functions back, add the dropped ones and remove the added ones. -/
theorem before_symbols : ∀ (ps : Rec) (h : H.Object),
    (before ps h).init.symbols = h.init.symbols ∧ (before ps h).runtime.symbols = h.runtime.symbols
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, .unread _⟩ :: ps, h => before_symbols ps h
  | ⟨_, .step c⟩ :: ps, h =>
    have hs := subsBefore_symbols c.steps (c.dropped.before (before ps h))
    have ih := before_symbols ps h
    ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩

/-- The code reads each global of `h`'s sections at its symbol, so it does those of `before ps h`: putting functions back
    and adding dropped ones keeps the globals, struct types and symbols, whatever the passes are. -/
theorem before_globalsRead : ∀ (ps : Rec) {h : H.Object} {rc ic : ByteArray},
    GlobalsReadBoth h rc ic → GlobalsReadBoth (before ps h) rc ic
  | [], _, _, _, hr => hr
  | ⟨_, .unread _⟩ :: ps, _, _, _, hr => before_globalsRead ps hr
  | ⟨_, .step c⟩ :: ps, _, _, _, hr => subsBefore_globalsRead c.steps (before_globalsRead ps hr)

/-- Nothing changed and the modules are equal: the two objects are one. -/
theorem objOf_eq {U M : Select.Handover} (hi : U.initEntry = M.initEntry) (hr : U.runtimeEntry = M.runtimeEntry)
    (hm : U.module = M.module) (si sr : List (String × Nat × Nat)) : objOf U si sr = objOf M si sr := by
  simp [objOf, hi, hr, hm]

/-- The record takes `U` to `M`: the object `U` denotes is refined by the one `M` denotes, under the conditions of the frame. -/
theorem check_sound (rc ic : ByteArray) {U M : Select.Handover} {mo : Rec} {si sr : List (String × Nat × Nat)}
    (hc : check U M mo si sr = true) : ObjRefinesQ rc ic (objOf U si sr) (objOf M si sr) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, hr⟩, ⟨-, hm⟩ | hsel⟩ := hc
  · rw [objOf_eq hi hr hm]
    exact ObjRefinesQ.refl rc ic _
  · cases hf : checkFrom mo (objOf M si sr) with
    | none => simp [hf] at hsel
    | some top =>
      simp only [hf] at hsel
      obtain ⟨rfl, hq⟩ := checkFrom_sound rc ic hf
      have hU := Select.check_sound hsel
      obtain ⟨hsi, hsr⟩ := before_symbols mo (objOf M si sr)
      rw [hsi, hsr] at hU
      exact hU.toQ.trans hq

/-- The code reads each global of the object `M` denotes at its symbol, so it does those of the object `U` denotes: the
    selection's globals, struct types and symbols are those of `before`, which are `M`'s. -/
theorem check_globalsRead {U M : Select.Handover} {mo : Rec} {si sr : List (String × Nat × Nat)} {rc ic : ByteArray}
    (hc : check U M mo si sr = true) (hg : GlobalsReadBoth (objOf M si sr) rc ic) :
    GlobalsReadBoth (objOf U si sr) rc ic := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, hr⟩, ⟨-, hm⟩ | hsel⟩ := hc
  · rwa [objOf_eq hi hr hm]
  · cases hf : checkFrom mo (objOf M si sr) with
    | none => simp [hf] at hsel
    | some top =>
      simp only [hf] at hsel
      obtain ⟨rfl, -⟩ := checkFrom_sound rc ic hf
      have hU := Select.globalsRead_of_check hsel (before_globalsRead mo hg)
      obtain ⟨hsi, hsr⟩ := before_symbols mo (objOf M si sr)
      rw [hsi, hsr] at hU
      exact hU

/-- A record in which no pass changed anything takes a module to itself. -/
theorem check_of_eq {U M : Select.Handover} (hUM : U = M) {mo : Rec} (hmo : mo.all Pass.isEmpty = true)
    (si sr : List (String × Nat × Nat)) : check U M mo si sr = true := by
  subst hUM
  simp [check, hmo]

/-- The empty record of a compile whose two texts are equal (every `-O0` compile): no module is compared. -/
theorem check_of_unoptimized {text : String} {U M : Select.Handover} (hu : S13.irIsUnoptimized text = true)
    (hM : Select.moduleOf text = .ok M) (hU : Select.moduleOfUnoptimized text = .ok U) {mo : Rec}
    (hmo : mo.all Pass.isEmpty = true) (si sr : List (String × Nat × Nat)) : check U M mo si sr = true :=
  check_of_eq (Select.handover_unoptimized_eq hu hM hU) hmo si sr

/-! ## Why a record is refused (a diagnostic) -/

/-- Why a pass is refused, given the object `h` after it: `none` for an accepted one, else its name, the section and the
    reason. -/
def passWhy (h : H.Object) (p : Pass) : Option (String × String × String) :=
  if p.isEmpty then none else
    match table.find? (·.name == p.name) with
    | some pc => pc.why h p.step
    | none => some (p.name, "", s!"no checker for the pass {p.name}, which changed a function")

/-- `checkFrom` with the pass at which it stops in place of `none`: the last pass refused in the order the compiler ran them
    (the fold meets it first), with the number of passes after it, its name, the section and the reason. -/
def whyFrom : Rec → H.Object → Except (Nat × String × String × String) H.Object
  | [], h => .ok h
  | p :: ps, h => do
    let hb ← whyFrom ps h
    if passOk hb p then return p.step.apply Changed.before hb
    else throw (ps.length, (passWhy hb p).getD (p.name, "", "refused"))

/-- Why `check U M mo si sr` fails: the entries differ, a pass is refused (`whyFrom`, with its index from the first pass), or
    the object before the first pass is not a selection of `U` (the index is then the number of passes, the name
    `select`). -/
def why (U M : Select.Handover) (mo : Rec) (si sr : List (String × Nat × Nat)) :
    Option (Nat × String × String × String) :=
  if U.initEntry ≠ M.initEntry then some (0, "", "init", s!"the entries differ: {U.initEntry}, {M.initEntry}")
  else if U.runtimeEntry ≠ M.runtimeEntry then
    some (0, "", "runtime", s!"the entries differ: {U.runtimeEntry}, {M.runtimeEntry}")
  else if mo.all Pass.isEmpty && decide (U.module = M.module) then none
  else match whyFrom mo (objOf M si sr) with
    | .error (k, w) => some (mo.length - 1 - k, w)
    | .ok top => (Select.why U.module U.initEntry U.runtimeEntry top).map fun (sec, r) => (mo.length, "select", sec, r)

end Fe.Sonatina.Stage3.Place.ModOpt
