import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Early

/-!
# Tests of the last five early passes (`s3/slice3c`)

`Early.check` and `Early.why` (through `Early.verdicts`, one verdict per pass) on

- the real records of corpus v18 at `-O0` (FeConstant, FeScalarStore, FeERC20, Aborter, Response, ZeroOptionC
  and WETH9: every function of a section in `evm_legalize_cfg_cleanup`, about half in `evm_legalize_adce`,
  the pruned functions of Aborter and Response); the number of functions each pass lists is pinned;
  `StorageOther` and Identity, whose entry functions have `evm_calldata_size` removed and their branch on it
  collapsed, are accepted by `AdceNorm` (the older dead code checks refused them);
- a hand-written object in the IR text syntax with a record of the five passes (a dead statement removed, two
  blocks merged, a block cut after a call that never returns, nothing for `aggregate_cleanup`, a function
  dropped), and for each pass a mutant that only that pass refuses, with the reason the checker gives;
- the reader (`S13.objectsOf`) on the records: a pass among the five that changes the declarations, adds a
  function or drops one (but the prune), a dropped function or a function a pass lists whose text H cannot
  read, and `checkFuncsOf`, which compares the texts the early record composes to with the object.

The counts over the whole corpus are `scripts/EarlyCount.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.Stage3.Place.S13.Tests

/-- The record of the five passes and the object before the memory legalization, of a sidecar file. -/
def loadE (file : String) : IO (Early.Rec × H.Object) := do
  let text ← IO.FS.readFile file
  match objectsOf text with
  | .ok (_, _, e, m, r, h, _) => pure (e, m.before (r.before h))
  | .error err => fail s!"{file}: {err}"

/-- The names of the passes whose checker refuses. -/
def refusals (e : Early.Rec) (h₀ : H.Object) : List String :=
  (Early.verdicts e h₀).filterMap (·.map (·.1))

/-- The number of functions each pass lists, in both sections: `(adce, cfg_cleanup, post, aggregate, prune)`. -/
def listed (e : Early.Rec) : List Nat :=
  let lc (c : Pre.Changed) : Nat := c.init.length + c.runtime.length
  let lg (cs : List Group.Step) : Nat :=
    (cs.map fun | .step c => (c.steps.map (lc ·.changed)).foldl (· + ·) 0 | .unread _ => 0).foldl (· + ·) 0
  [(e.evmLegalizeAdce.map lc).foldl (· + ·) 0, lc e.evmLegalizeCfgCleanup, lc e.postEvmLegalizeCfgCleanup,
    lg e.aggregateCleanup, e.postValidatePrune.init.length + e.postValidatePrune.runtime.length]

/-- The functions of the runtime section that the rounds of `evm_legalize_adce` list. -/
def adceRuntime (e : Early.Rec) : List HFunc := e.evmLegalizeAdce.flatMap (·.runtime)

/-- The record is accepted by `check`, every verdict and `why` agree. -/
def acceptsRec (what : String) (e : Early.Rec) (h₀ : H.Object) : IO Unit := do
  unless Early.check e h₀ do fail s!"{what}: rejected: {repr (Early.why e h₀)}"
  unless (Early.why e h₀).isNone && refusals e h₀ == [] do
    fail s!"{what}: accepted, but the verdicts are {repr (Early.verdicts e h₀)}"

/-- The record is refused by exactly the passes `ps`, and the first of them has the reason `sub` in it. -/
def refusesRec (what : String) (ps : List String) (sub : String) (e : Early.Rec) (h₀ : H.Object) : IO Unit := do
  if Early.check e h₀ then fail s!"{what}: accepted"
  unless refusals e h₀ == ps do fail s!"{what}: refused by {refusals e h₀}, not {ps}"
  match Early.why e h₀ with
  | some (p, _, d) =>
    unless ps.head? == some p && (d.splitOn sub).length > 1 do fail s!"{what}: `{p}`: `{d}` lacks `{sub}`"
  | none => fail s!"{what}: refused, but `why` gives nothing"

/-! ## The real records -/

#eval show IO Unit from do
  for (n, file, counts) in [
      ("FeConstant", path "FeConstant", [22, 55, 0, 0, 0]),
      ("FeScalarStore", path "FeScalarStore", [36, 79, 0, 0, 0]),
      ("FeERC20", path "FeERC20", [102, 192, 0, 0, 0]),
      ("Aborter", path "Aborter", [38, 77, 2, 0, 53]),
      ("Response", path "Response", [38, 76, 1, 0, 27]),
      ("ZeroOptionC", path "ZeroOptionC", [30, 69, 0, 0, 0])] do
    let (e, h₀) ← loadE file
    acceptsRec n e h₀
    unless listed e == counts do fail s!"{n}: the functions the passes list: {listed e}"
    -- `before` puts the listed functions back and the dropped ones last
    let h := e.before h₀
    for f in adceRuntime e do
      unless h.runtime.module.func? f.name == some f do fail s!"{n}: {f.name} is not the function before the pass"
    unless h.runtime.module.funcs.length == h₀.runtime.module.funcs.length + e.postValidatePrune.runtime.length do
      fail s!"{n}: the dropped functions are not added"
    unless h.init.module.funcs.length == h₀.init.module.funcs.length + e.postValidatePrune.init.length do
      fail s!"{n}: the dropped functions of the constructor are not added"
  -- WETH9 is the other fixture, with 111 functions in the memory legalization
  let (e, h₀) ← loadE wethPath
  acceptsRec "WETH9" e h₀

/- `StorageOther`'s runtime has the entry function's `evm_calldata_size` and the comparison on it removed by
   `evm_legalize_adce`, and the `br` on the comparison collapsed to a `jump` (both targets the same block).
   `AdceNorm` takes the collapse as a hop of its own (a round: collapse the branch, drop the two statements), so
   the pass is accepted.  (Before `AdceNorm` the pair was refused: the output's `jump` does not name the comparison
   and the input's `br` does.) -/
#eval show IO Unit from do
  let (e, h₀) ← loadE (path "StorageOther")
  acceptsRec "StorageOther" e h₀

/- `Identity` (`Place/Tests/Identity.O0.sidecar.json`, the precompile `top265-O0/Precompiles/Identity`: tier 3's
   aggregate `phi` in `try_alloc_bytes`): the entry function removes `evm_calldata_size` and `evm_calldata_load` (a
   block of the dispatcher preamble; removable reads) and collapses the `br` on them to a `jump`; it takes two
   rounds of `AdceNorm`, and the pass is accepted with the other functions it lists, `try_alloc_bytes` and its
   aggregate `phi` among them. -/
#eval show IO Unit from do
  let (e, h₀) ← loadE "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json"
  acceptsRec "Identity" e h₀
  unless (adceRuntime e).any (·.name == "try_alloc_bytes") &&
      (adceRuntime e).any (·.name == "contract_runtime_root_Identity") do
    fail "Identity: pass 12 does not list try_alloc_bytes and the entry function"

/-! ## A hand-written object with a record -/

def readFn (text : String) : HFunc :=
  match H.Parse.parseModule text with
  | .ok m => m.funcs.head?.getD default
  | .error e => panic! e

def secOf (text : String) : HSection :=
  match H.Parse.parseModule text with
  | .ok m => { module := m, entry := "main", symbols := [] }
  | .error e => panic! e

/-- `%g` never returns; `%h` does. -/
def others : String := "
func private %g(v0.i256) {
    block0:
        evm_revert 0.i256 0.i256;
}

func private %h(v0.i256) {
    block0:
        return;
}
"

/-- `%dead`, which the prune drops. -/
def dead : String := "
func private %dead(v0.i256) -> i256 {
    block0:
        return v0;
}
"

/-- `main` after the five passes: cut after the call to `%g`. -/
def m3 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        unreachable;
}
"

/-- `main` before `post_evm_legalize_cfg_cleanup`. -/
def m2 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        v2.i256 = add v1 v1;
        return v2;
}
"

/-- `main` before `evm_legalize_cfg_cleanup`: two blocks, which it merges. -/
def m1 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        call %g v1;
        v2.i256 = add v1 v1;
        return v2;
}
"

/-- `main` before `evm_legalize_adce`: `t` with a dead statement `s`. -/
def withDead (t : String) (s : String := "v9.i256 = add v0 7.i256;") : String :=
  t.replace "jump block1;" (s ++ "\n        jump block1;")

/-- The object after the five passes, `main` as `t3` and the other functions `os`, in both sections. -/
def objOf (t3 : String) (os : String := others) : H.Object := ⟨secOf (t3 ++ os), secOf (t3 ++ os)⟩

/-- The aggregate cleanup's steps: `agg` listed by its second pass, `aggregate_combine`, as a step of a kind with no checker
    (the pass's own kind has one, `AggAlias`), no function by the others. -/
def aggOf (agg : List HFunc) : List Group.Step :=
  (Group.empty Group.aggregatePasses).set 1 (.step ⟨[⟨"unchecked", ⟨agg, agg⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩)

/-- The record: `adce` (one round) lists `main` as `t0`, `cfg` as `t1`, `post` as `t2`, `aggregate_combine` the functions
    `agg`; the prune drops `d` (the functions in both sections). -/
def recOf (t0 t1 t2 : String) (agg : List HFunc := []) (d : List HFunc := [readFn dead]) : Early.Rec :=
  let l (t : String) : Pre.Changed := ⟨[readFn t], [readFn t]⟩
  ⟨[l t0], l t1, l t2, aggOf agg, ⟨d, d⟩⟩

#eval show IO Unit from do
  let h₀ := objOf m3
  let e := recOf (withDead m1) m1 m2
  acceptsRec "the five passes" e h₀
  -- the object before them
  let h := e.before h₀
  unless h.runtime.module.func? "main" == some (readFn (withDead m1)) &&
      h.runtime.module.func? "dead" == some (readFn dead) &&
      h.init.module.func? "main" == some (readFn (withDead m1)) do
    fail "the object before the passes"
  -- no function listed or dropped: the object is as it was
  let none' : Early.Rec := ⟨[], ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.aggregatePasses, ⟨[], []⟩⟩
  unless none'.isEmpty && decide (none'.before h₀ = h₀) && Early.check none' h₀ do fail "the empty record"
  -- the record of one pass only, in either section only
  acceptsRec "a record of the prune alone" ⟨[], ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.aggregatePasses, ⟨[], [readFn dead]⟩⟩ h₀
  acceptsRec "only the runtime's passes"
    ⟨[⟨[], [readFn (withDead m1)]⟩], ⟨[], [readFn m1]⟩, ⟨[], [readFn m2]⟩, Group.empty Group.aggregatePasses, ⟨[], []⟩⟩ h₀
  -- a function a pass lists and leaves as it is
  acceptsRec "the passes leave main alone" (recOf m3 m3 m3 [] []) h₀
  -- each pass is refused alone, with the checker's reason
  -- `evm_legalize_adce`: a dead call (never removed), a dead `evm_gas` (it takes the feed's next entry); a dead `evm_sload` is accepted
  refusesRec "a dead call removed" ["evm_legalize_adce"] "statements differ"
    (recOf (withDead m1 "call %h v0;") m1 m2) h₀
  refusesRec "a dead gas read removed" ["evm_legalize_adce"] "an EVM operation that is not a read of the context or the world"
    (recOf (withDead m1 "v9.i256 = evm_gas;") m1 m2) h₀
  acceptsRec "a dead storage read removed" (recOf (withDead m1 "v9.i256 = evm_sload 0.i256;") m1 m2) h₀
  -- a branch whose targets are one block, on a comparison the block defines, becomes a `jump` and the comparison
  -- goes (`AdceNorm`'s collapse hop, then its dead code hop); one on a parameter is refused: the input might be
  -- stuck where the output goes on
  let collapsed (c : String) := m1.replace "jump block1;" c
  acceptsRec "a collapsed branch on a local comparison" (recOf (collapsed "v5.i1 = lt v1 7.i256;\n        br v5 block1 block1;") m1 m2) h₀
  refusesRec "a collapsed branch on a parameter" ["evm_legalize_adce"] "not immediates or values the block defines once"
    (recOf (collapsed "br v0 block1 block1;") m1 m2) h₀
  -- `evm_legalize_cfg_cleanup`: a statement of the merged block differs; a block that does not jump is not merged
  let m1a := m1.replace "add v1 v1" "add v1 v0"
  refusesRec "a merge that changes a statement" ["evm_legalize_cfg_cleanup"] "main: "
    (recOf (withDead m1a) m1a m2) h₀
  let m1b := m1.replace "jump block1;" "return v0;"
  refusesRec "a block that returns merged" ["evm_legalize_cfg_cleanup"] "main: "
    (recOf (withDead m1b) m1b m2) h₀
  -- `post_evm_legalize_cfg_cleanup`: the call is to a function that returns
  let toH (t : String) := t.replace "call %g v1" "call %h v1"
  refusesRec "a cut after a call that returns" ["post_evm_legalize_cfg_cleanup"] "main: "
    (recOf (withDead (toH m1)) (toH m1) (toH m2)) (objOf (toH m3))
  -- the aggregate cleanup (here a step of a kind with no checker in `aggregate_combine`): no function is accepted
  refusesRec "aggregate_combine changed main" ["aggregate_combine"] "main: no checker for the step kind unchecked"
    (recOf (withDead m1) m1 m2 [readFn m2]) h₀
  -- `post_validate_prune`: a dropped function the object still has
  refusesRec "a dropped function the object has" ["post_validate_prune"] "g: still in the object after the pass"
    (recOf (withDead m1) m1 m2 [] [readFn dead, readFn (others)]) h₀
  -- a function a pass lists that the object after it lacks
  let ghost := { readFn m1 with name := "ghost" }
  refusesRec "a function the object lacks" ["evm_legalize_cfg_cleanup"] "ghost: not in the object after the pass"
    ⟨[⟨[], [readFn (withDead m1)]⟩], ⟨[], [readFn m1, ghost]⟩, ⟨[], [readFn m2]⟩, Group.empty Group.aggregatePasses,
      ⟨[], [readFn dead]⟩⟩ h₀
  -- the records are checked in order: the object after a pass is the one before the next
  refusesRec "the records of two passes exchanged"
    ["evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup"] "main: "
    (recOf m2 m1 (withDead m1)) h₀

/-! ## The reader -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let record := recordOf json "runtime"
  let passKinds := [(plAdce, "evm_legalize_adce"), (plAdce + 1, "evm_legalize_cfg_cleanup"),
    (plAdce + 2, "post_evm_legalize_cfg_cleanup"), (plPostPrune, "post_validate_prune")]
  unless (read id).isOk do fail "FeConstant: not read"
  let snap := loweredSnap record "contract_runtime_root_FeConstant"
  -- the passes after `evm_legalize` leave the declarations as they are
  for (i, k) in passKinds do
    errorsWith s!"decls in {k}" s!"the pass {k} changes the declarations"
      (read (editEarly i (modObj "decls" fun _ => .str "x")))
  -- ... add no function
  let other := snap.setObjVal! "func" (.str "other") |> modObj "text"
    (modStr (·.replace "%contract_runtime_root_FeConstant(" "%other("))
  let addEffects (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str "other"))) | x => x)
  for (i, k) in passKinds do
    let withBehavior : Json → Json := if i == plAdce + 1 || i == plAdce + 2 then addEffects i else id
    errorsWith s!"added in {k}" s!"the pass {k} adds a function"
      (read (withBehavior ∘ editEarly i (modObj "added" fun _ => .arr #[other])))
  -- ... drop none (a function no step of the pass lists, so that the record reads up to there)
  let namesOf (p : Json) : List String :=
    ((p.getObjValD "steps").getArr?.toOption.getD #[]).toList.flatMap fun st =>
      ((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.filterMap fun e =>
        (e.getObjValD "out").getObjValAs? String "func" |>.toOption
  let lowNames := ((record.getObjValD "lowered").getArr?.toOption.getD #[]).toList.filterMap fun s =>
    s.getObjValAs? String "func" |>.toOption
  let passes := (record.getObjValD "passes").getArr?.toOption.getD #[]
  for (i, k) in [(plAdce, "evm_legalize_adce")] do
    let some n := lowNames.find? fun n => !(namesOf passes[i]!).contains n | fail s!"every function is listed by {k}"
    errorsWith s!"removed in {k}" s!"the pass {k} drops a function"
      (read (editEarly i (modObj "removed" fun _ => .arr #[.str n])))
  -- the text a function has before a pass whose step lists it is read (at `-O0`, `evm_legalize_cfg_cleanup`
  -- lists every function: its text is `evm_legalize_adce`'s output, or an earlier one)
  let entry := "block0:\n"
  let bad := entry ++ "        v9999.i256 = frobnicate 1.i256;\n"
  errorsWith "an unreadable text before evm_legalize_cfg_cleanup"
    "the text before evm_legalize_cfg_cleanup, from "
    (read (editEarly plAdce (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "out"
      (modObj "text" (modStr (·.replace entry bad))))))))))
  -- a function the prune drops is read as it was before it
  let abText ← IO.FS.readFile (path "Aborter")
  let .ok abJson := Json.parse abText | fail "Aborter: not JSON"
  let abRecord := recordOf abJson "runtime"
  let abPasses := (abRecord.getObjValD "passes").getArr?.toOption.getD #[]
  let removed := ((abPasses[plPostPrune]!.getObjValD "removed").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  let some dropped := removed.head? | fail "Aborter: the prune drops nothing"
  let abRead (f : Json → Json) := objectsOf (editRecord "runtime" f abJson).compress
  errorsWith "an unreadable text of a function the prune drops" "the text before post_validate_prune, from "
    (abRead (editLoweredOf dropped (·.replace entry bad)))
  -- the dropped functions of the record are the pass's, and the object before the memory legalization lacks them
  match abRead id with
  | .ok (_, _, e, m, r, h, _) =>
    let h₀ := m.before (r.before h)
    let names := e.postValidatePrune.runtime.map (·.name)
    unless names.length == removed.length && removed.all names.contains &&
        e.postValidatePrune.runtime.all (fun f => h₀.runtime.module.func? f.name == none) do
      fail "Aborter: the dropped functions"
  | .error err => fail s!"Aborter: {err}"

/-! ## The checkers of the passes of the groups

Each step of a pass is checked by the checker of its kind: `adce` and `aggregate_scalarize` by `AdceNorm`, `cfg_cleanup` by `Merge`,
`mem_adce` and `mem_cfg_cleanup` by `AdceNorm` and `Merge`, `load_store` at places 34, 51 and 58 by `LoadStore` and at place 65 by `AdceNorm` (dead `evm_malloc`s), the functions
`prune_funcs` dropped by `Prune`.  A pass with a step of
another kind refuses it, with the kind as the reason, even if covered steps come before; a step that lists no function is accepted. -/

#eval show IO Unit from do
  let l (t : String) : Pre.Changed := ⟨[readFn t], [readFn t]⟩
  let pcs := Group.aggregatePasses
  let at' (i : Nat) (ss : List Group.Sub) : List Group.Step := (Group.empty pcs).set i (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)
  let accepts (what : String) (cs : List Group.Step) (h : H.Object) : IO Unit :=
    unless Group.check pcs cs h && (Group.why pcs cs h).isNone do fail s!"{what}: refused: {repr (Group.why pcs cs h)}"
  let refuses (what : String) (cs : List Group.Step) (h : H.Object) (pass reason : String) : IO Unit := do
    if Group.check pcs cs h then fail s!"{what}: accepted"
    match Group.why pcs cs h with
    | some (p, _, r) => unless p == pass && (r.splitOn reason).length > 1 do fail s!"{what}: `{p}`, `{r}`"
    | none => fail s!"{what}: no reason"
  -- `aggregate_scalarize` (the third pass): a dead statement removed (`AdceNorm`)
  accepts "aggregate_scalarize: a dead statement" (at' 2 [⟨"aggregate_scalarize", l (withDead m1), {}⟩]) (objOf m1)
  refuses "aggregate_scalarize: another function" (at' 2 [⟨"aggregate_scalarize", l m3, {}⟩]) (objOf m1) "aggregate_scalarize"
    "aggregate_scalarize: main: "
  -- `cfg_cleanup` (the first pass): two blocks merged (`Merge`)
  accepts "cfg_cleanup: two blocks merged" (at' 0 [⟨"cfg_cleanup", l m1, {}⟩]) (objOf m2)
  refuses "cfg_cleanup: another function" (at' 0 [⟨"cfg_cleanup", l m3, {}⟩]) (objOf m2) "cfg_cleanup" "cfg_cleanup: main: "
  -- `sccp` (the seventh pass): `adce` and `cfg_cleanup` are covered, `sccp_fold` only for the `gep` fold (`GepFold`), `sccp_prune` by `BranchPrune`
  let sccp := fun ss => at' 6 ss
  accepts "sccp: a dead statement" (sccp [⟨"adce", l (withDead m1), {}⟩]) (objOf m1)
  accepts "sccp: a dead statement, then the blocks merged" (sccp [⟨"adce", l (withDead m1), {}⟩, ⟨"cfg_cleanup", l m1, {}⟩]) (objOf m2)
  accepts "sccp: a step that lists no function" (sccp [⟨"sccp_fold", ⟨[], []⟩, {}⟩, ⟨"adce", l (withDead m1), {}⟩]) (objOf m1)
  accepts "sccp: a fold that changes nothing" (sccp [⟨"sccp_fold", l m1, {}⟩]) (objOf m1)
  refuses "sccp: a fold of another shape" (sccp [⟨"sccp_fold", l m3, {}⟩]) (objOf m1) "sccp"
    "sccp_fold: main: a change other than a `gep` with zero indices"
  refuses "sccp: a fold before a covered step" (sccp [⟨"sccp_fold", l m3, {}⟩, ⟨"adce", l (withDead m1), {}⟩]) (objOf m1) "sccp"
    "sccp_fold: main: a change other than a `gep` with zero indices"
  accepts "sccp: a prune that changes nothing" (sccp [⟨"sccp_prune", l m1, {}⟩]) (objOf m1)
  refuses "sccp: a prune that adds a statement" (sccp [⟨"sccp_prune", l m1, {}⟩, ⟨"adce", l (withDead m1), {}⟩]) (objOf m1) "sccp"
    "sccp_prune: main: "
  refuses "sccp: a prune of another shape" (sccp [⟨"sccp_prune", l m3, {}⟩]) (objOf m1) "sccp" "sccp_prune: main: "
  refuses "sccp: a covered step the checker refuses" (sccp [⟨"adce", l m3, {}⟩]) (objOf m1) "sccp" "adce: main: "
  -- `cfg_cleanup` also substitutes trivial phis (`TrivPhi`, `s3/adcex`)
  let trivPre : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0);
        v2.i256 = add v1 v0;
        return v2;
}
"
  let trivPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = add 0.i256 v0;
        return v2;
}
"
  accepts "sccp: a trivial phi" (sccp [⟨"cfg_cleanup", l trivPre, {}⟩]) (objOf trivPost)
  accepts "cfg_cleanup: a trivial phi" (at' 0 [⟨"cfg_cleanup", l trivPre, {}⟩]) (objOf trivPost)
  refuses "sccp: a phi of another immediate" (sccp [⟨"cfg_cleanup", l (trivPre.replace "phi (0.i256 block0)" "phi (1.i256 block0)"), {}⟩])
    (objOf trivPost) "sccp" "cfg_cleanup: main: "
  -- the steps are checked one after the other, each given the object after it: a function the second lists, as the first leaves it
  accepts "sccp: two steps of one function" (sccp [⟨"adce", l (withDead (withDead m1 "v8.i256 = add v0 9.i256;")), {}⟩,
    ⟨"adce", l (withDead m1), {}⟩]) (objOf m1)
  -- a step of a kind with no checker refuses it, with the step's kind
  refuses "aggregate_combine" (at' 1 [⟨"unchecked", l m1, {}⟩]) (objOf m1) "aggregate_combine"
    "unchecked: main: no checker for the step kind unchecked"
  -- the raw cleanup's `dead_alloca_trees` (the nineteenth pass): `mem_adce` and `mem_cfg_cleanup` are covered, `dead_slots` is not
  let rawPcs := Group.rawPasses
  let atRaw (ss : List Group.Sub) : List Group.Step := (Group.empty rawPcs).set 18 (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)
  unless Group.check rawPcs (atRaw [⟨"mem_adce", l (withDead m1), {}⟩, ⟨"mem_cfg_cleanup", l m1, {}⟩]) (objOf m2) do
    fail "dead_alloca_trees: mem_adce and mem_cfg_cleanup"
  match Group.why rawPcs (atRaw [⟨"mem_adce", l (withDead m1), {}⟩, ⟨"dead_slots", l m1, {}⟩]) (objOf m1) with
  | some (p, _, r) =>
    unless p == "dead_alloca_trees" && (r.splitOn "dead_slots: main: no checker for the step kind dead_slots").length > 1 do
      fail s!"dead_alloca_trees: dead_slots: `{p}`, `{r}`"
  | none => fail "dead_alloca_trees: dead_slots accepted"
  -- the last `load_store` of the raw cleanup (the twenty-second pass, place 65) removes dead `evm_malloc`s: `AdceNorm`
  let atLast (ss : List Group.Sub) : List Group.Step := (Group.empty rawPcs).set 21 (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)
  unless Group.check rawPcs (atLast [⟨"load_store", l (withDead m1 "v8.*i256 = evm_malloc 32.i256;"), {}⟩]) (objOf m1) &&
      (Group.why rawPcs (atLast [⟨"load_store", l (withDead m1 "v8.*i256 = evm_malloc 32.i256;"), {}⟩]) (objOf m1)).isNone do
    fail "load_store: a dead evm_malloc"
  -- not an `evm_malloc` of a variable size, nor a store: the step is refused by `AdceNorm`, not for lack of a checker
  for dead in ["v8.*i256 = evm_malloc v0;", "v8.i256 = evm_sload 0.i256;\n        mstore v0 v8 i256;"] do
    match Group.why rawPcs (atLast [⟨"load_store", l (withDead m1 dead), {}⟩]) (objOf m1) with
    | some (p, _, r) =>
      unless p == "load_store" && (r.splitOn "load_store: main: ").length > 1 &&
          (r.splitOn "no checker for the step kind").length == 1 do
        fail s!"load_store: {dead}: `{p}`, `{r}`"
    | none => fail s!"load_store: {dead} accepted"
  -- the other `load_store` passes (places 34, 51 and 58) have `LoadStore`'s checker: a function as it is, a dead statement it removes,
  -- and a store it cannot remove (into a parameter's memory, not a private root) is refused with the checker's reason
  let atLs (k : Nat) (ss : List Group.Sub) : List Group.Step := (Group.empty rawPcs).set k (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)
  for k in [7, 14] do
    unless Group.check rawPcs (atLs k [⟨"load_store", l m1, {}⟩]) (objOf m1) &&
        Group.check rawPcs (atLs k [⟨"load_store", l (withDead m1), {}⟩]) (objOf m1) do
      fail s!"load_store at pass {k}: a function as it is, a dead statement"
    match Group.why rawPcs (atLs k [⟨"load_store", l (withDead m1 "v8.i256 = evm_sload 0.i256;\n        mstore v0 v8 i256;"), {}⟩])
        (objOf m1) with
    | some (p, _, r) =>
      unless p == "load_store" && (r.splitOn "load_store: main: ").length > 1 &&
          (r.splitOn "no checker for the step kind").length == 1 do
        fail s!"load_store at pass {k}: `{p}`, `{r}`"
    | none => fail s!"load_store at pass {k}: a store to a parameter's memory accepted"
  unless Group.check Group.aggregatePasses ((Group.empty Group.aggregatePasses).set 15
      (.step ⟨[⟨"load_store", l (withDead m1), {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩)) (objOf m1) do
    fail "load_store at place 34: a dead statement"
  -- the word terminals' pass (`reuse_terminal_word_buffers`, the twentieth) has `ReuseWord`'s checker: it accepts a function as it is,
  -- and refuses one that is not the pass's rewrite (`m3` is not `m1` with a pair replaced)
  let atReuse (ss : List Group.Sub) : List Group.Step := (Group.empty rawPcs).set 19 (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)
  unless Group.check rawPcs (atReuse [⟨"reuse_terminal_word_buffers", l m1, {}⟩]) (objOf m1) do
    fail "reuse_terminal_word_buffers: a function as it is"
  match Group.why rawPcs (atReuse [⟨"reuse_terminal_word_buffers", l m3, {}⟩]) (objOf m1) with
  | some (p, _, r) =>
    unless p == "reuse_terminal_word_buffers" && (r.splitOn "main: ").length > 1 do
      fail s!"reuse_terminal_word_buffers: a changed function: `{p}`, `{r}`"
  | none => fail "reuse_terminal_word_buffers: a changed function is accepted"

/- `checkFuncsOf` compares the texts the early record composes to with the object. -/
#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok (pre, _) := preOf text "runtime" | fail "FeConstant: no record"
  let .ok (_, _, _, m, r, h, _) := objectsOf text | fail "FeConstant: not read"
  let S := (m.before (r.before h)).runtime
  let texts := pre.mem.lowered
  let ck := checkFuncsOf "runtime" "the object before the memory legalization" "the early record"
  unless (ck S texts).isOk do fail "the end of the early record: refused"
  errorsWith "a function fewer" "the object before the memory legalization has" (ck S texts.tail)
  -- a text twice, the length the same: the first text in place of the last (the object has a function the texts lack)
  errorsWith "a text twice" "the early record: a function twice" (ck S (texts.dropLast ++ texts.take 1))
  let some k := texts.findIdx? (·.text.contains "0.i256") | fail "no text with a constant"
  let edit (t : RawSnap) : RawSnap := { t with text := t.text.replace "0.i256" "7.i256" }
  errorsWith "another text" "its text in the early record is not the function the object before the memory legalization has"
    (ck S (modAt k edit texts))

end Fe.Sonatina.Stage3.Place.Early.Tests
