import Fe.Sonatina.Stage3.Steps.EarlyTests
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Unoptimized

/-!
# Tests of the sidecar version 13 reader (`s3/v13-reader`)

What version 12 added to the frame (the seventy-one passes, the groups, the rounds, the word terminals, `ir_unoptimized`), on
FeConstant's record (`S13Tests/FeConstant.O0.sidecar.json`, corpus v24) and on hand-written objects:

- the three split groups (`Group.constrefPasses`, `Group.aggregatePasses`, `Group.rawPasses`): the passes are those of the
  record in order, an empty group is accepted without the object, a pass that lists a function or drops one is refused with
  its own name and the section, an unread step with its reason, a record with another number of steps is refused; a pass
  of a group that lists a function in the sidecar is read into its place of the record (and refused by its empty checker);
  one that adds a function, drops one (but a prune) or changes the declarations is an unread step, with the reason;
- the rounds of `evm_legalize_adce` (`Early.Rec.evmLegalizeAdce`: a `Pre.Changed` per round): two rounds, each removing
  one dead statement, are accepted, a round that removes a dead call is refused, and the rounds compose to the pass's
  pair;
- the word terminals `evm_return_word` and `evm_revert_bare_word`: a snapshot whose text contains one is read, and the `-O1`
  sidecars of `FeConstant` (a return) and `RevertingNft` (a revert) are read, with the terminal in the objects (`HTerm.returnWord`,
  `HTerm.revertBareWord`);
- `ir_unoptimized`: `S13.irIsUnoptimized` holds for the `-O0` fixtures, not when the field differs or is lacking, and the
  module read from it is the module read from `ir` (`Select.moduleOfUnoptimized_eq`).

What version 13 adds (`OptFacts.lean`): every function step's `facts` has the keys `hoists`, `strength` and `load_store`, and the
`range_branch_simplify` steps carry `ranges`.  Each is read into a typed record (`OptFacts.FuncFacts`), carried to the
`Group.Sub` of its step (`Group.Sub.facts`) and used by no checker:

- real facts of the corpus (v21), embedded as the text `Parse.parseFacts` keeps: `hoists` of `licm` (an existing preheader and a
  created one), `strength` of `loop_strength_reduce` (an immediate and a value as `init`, a user at an offset), `load_store` of
  `load_store` (every `source`, a `dead` store, `dead_mallocs`) and `ranges` of `range_branch_simplify` and of
  `known_bits_simplify`, each read and inspected with `#guard`; a `redundant` store, which the corpus has none of, from
  Sonatina's unit test;
- mutants of each (a key missing, unknown or of another shape, an unknown `why` or `source`, a word out of its range) refused,
  each with its reason; a facts object of version 12's shape refused, and the facts of a version-5 record still read;
- the facts on real steps of whole sidecars (`S13Tests/Ripemd160.O1`: `licm`, `loop_strength_reduce`, `known_bits_simplify`;
  `S13Tests/Caller.O1`: `load_store`) and injected into a step of FeConstant's record: they land in the `Group.Sub` of their
  step, in the section and for the function they belong to, a fact on a step of another kind is refused, and a malformed one
  is a reader error that names the step and the function;
- a sidecar of version 12 (the same, without the new keys) is refused by every reader.
-/

namespace Fe.Sonatina.Stage3.Place.V13.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13
  Fe.Sonatina.Stage3.Place.S13.Tests Fe.Sonatina.Stage3.Place.Early.Tests

/-! ## The groups of passes -/

#eval show IO Unit from do
  let (_, _, r, h, _) ← load "FeConstant"
  let h₀ := r.before h
  let some f := h₀.runtime.module.funcs.head? | fail "FeConstant: no function"
  -- the passes of the record, in the order of the compiler
  unless Group.constrefPasses.length == 6 && Group.aggregatePasses.length == 21 && Group.rawPasses.length == 22 &&
      passKinds.length == 71 do
    fail "the number of passes of the groups"
  unless passKinds.take 6 == Group.constrefPasses.map (·.name) &&
      (passKinds.drop plAggregate).take 21 == Group.aggregatePasses.map (·.name) &&
      (passKinds.drop plRaw).take 22 == Group.rawPasses.map (·.name) do
    fail "the kinds of the record are the names of the groups' checkers"
  for (what, pcs) in [("constref", Group.constrefPasses), ("aggregate", Group.aggregatePasses), ("raw", Group.rawPasses)] do
    let empty := Group.empty pcs
    -- an empty group is accepted, with every verdict `none`; the object before it is the object after
    unless Group.check pcs empty h₀ && (Group.why pcs empty h₀).isNone && Group.allEmpty empty &&
        (Group.verdicts pcs empty h₀).all (·.isNone) && (Group.verdicts pcs empty h₀).length == pcs.length do
      fail s!"{what}: an empty group is refused"
    unless decide (Group.before empty h₀ = h₀) do fail s!"{what}: the object before an empty group"
    -- the steps of another number of passes are refused, with a reason that says so
    unless !Group.check pcs empty.tail h₀ && !Group.check pcs (empty ++ empty.take 1) h₀ do
      fail s!"{what}: a record with another number of steps is accepted"
    unless ((Group.why pcs empty.tail h₀).map (·.2.2)).any (fun r => (r.splitOn "steps, the group").length > 1) do
      fail s!"{what}: the reason of a record with another number of steps"
    for (pc, i) in pcs.zipIdx do
      -- a function the pass lists, in the runtime section: refused, with the pass's name
      let listing := empty.set i (.step ⟨[⟨"bogus", ⟨[], [f]⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩)
      if Group.check pcs listing h₀ then fail s!"{what} {i} {pc.name}: a listed function is accepted"
      let some (p, sec, why) := Group.why pcs listing h₀ | fail s!"{what} {i}: no reason"
      unless p == pc.name && sec == "runtime" && (why.splitOn s!"bogus: {f.name}: no checker for the step kind bogus").length > 1 do
        fail s!"{what} {i}: the reason is `{p}`, `{sec}`, `{why}`"
      unless ((Group.verdicts pcs listing h₀).filterMap id).map (·.1) == [pc.name] do
        fail s!"{what} {i}: the passes refused"
      -- a function the pass dropped: `prune_funcs` accepts it if the object after the pass lacks it (`f` is not in the
      -- constructor section) and refuses it if the object has it; every other pass refuses it, as one that drops no function
      let dropping := empty.set i (.step ⟨[], ⟨[f], []⟩, ⟨[], []⟩⟩)
      let keeping := empty.set i (.step ⟨[], ⟨[], [f]⟩, ⟨[], []⟩⟩)
      if pc.name == "prune_funcs" then
        unless Group.check pcs dropping h₀ && (Group.before dropping h₀).init.module.func? f.name == some f do
          fail s!"{what} {i}: a function the pass dropped is refused"
        match Group.why pcs keeping h₀ with
        | some (p, sec, why) =>
          unless p == pc.name && sec == "runtime" && (why.splitOn f.name).length > 1 do
            fail s!"{what} {i}: kept: `{p}`, `{sec}`, `{why}`"
        | none => fail s!"{what} {i}: a function the object after the pass has is accepted as dropped"
      else
        match Group.why pcs dropping h₀ with
        | some (p, sec, why) =>
          unless p == pc.name && sec == "init" && (why.splitOn s!"{f.name}: the pass drops no function").length > 1 do
            fail s!"{what} {i}: dropped: `{p}`, `{sec}`, `{why}`"
        | none => fail s!"{what} {i}: a dropped function is accepted"
      -- an unread step: refused with its reason, and no object
      let unread := empty.set i (.unread "x")
      unless Group.why pcs unread h₀ == some (pc.name, "", "x") && !Group.check pcs unread h₀ &&
          decide (Group.before unread h₀ = h₀) do
        fail s!"{what} {i}: an unread step"
      -- the object before a pass that lists a function has it as it was
      unless (Group.before listing h₀).runtime.module.func? f.name == some f do
        fail s!"{what} {i}: the object before the pass"

/-! ## The reader: a pass of a group that lists a function -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let readPre (f : Json → Json) := preOfJson (editRecord "runtime" f json) "runtime"
  let fname := "contract_runtime_root_FeConstant"
  -- the text the function has after every early pass (`evm_legalize_cfg_cleanup`'s output): a step that lists it with
  -- that text changes nothing, so the record is read and the section is still the record's
  let after := loweredSnap record fname
  let some f₀ := (match (parseRawSnap "t" after >>= (·.read "t")) with | .ok f => some f | .error _ => none)
    | fail "the function's text"
  let rawProfile : Json → Json := modObj "profile" fun _ => .str "speed"
  -- (place, step kind, the text before, profile edit): one pass of each group that has no checker for the kind (the constref
  -- group has none left: its `sccp` pass checks `sccp_prune`; the `gvn` pass checks `gvn_rewrite` since `Gvn` and `gvn_prune` since
  -- `GvnPrune`; the `loop_strength_reduce` pass checks its own kind since `Lsr`, the `load_store` passes of places 34, 51 and 58
  -- since `LoadStore`, and `checked_arith_elim` and `merge_index_checks` have none)
  for (k, sk, before, edit) in [
      (plRaw + 9, "merge_index_checks", after, rawProfile), (plRaw + 8, "checked_arith_elim", after, rawProfile)] do
    let kind := passKinds.getD k "?"
    let step := stepOf sk [before]
    let edited := fun j => edit (editEarly k (modObj "steps" fun _ => .arr #[step]) j)
    match read edited, readPre edited with
    | .ok (f, d, e, m, r, h, _), .ok pre =>
      -- the record: the pass lists the function, as it stood before the pass
      let .ok l := pre.listedAt k | fail s!"{kind}: unread"
      unless l.dropped.isEmpty && l.changed.length == 1 do fail s!"{kind}: what the pass lists"
      -- the pass is refused by its own checker, alone, with its name
      let h₀ := m.before (r.before h)
      let h₁ := e.before h₀
      let h₂ := d.before h₁
      let refused := (Early.verdicts e h₀ ++ Early.Head.verdicts d h₁ ++ Early.Front.verdicts f h₂ ++
        (Group.verdicts Group.rawPasses m.rawMemoryCleanup (r.before h))).filterMap id
      unless refused.map (·.1) == [kind] && refused.all (·.2.1 == "runtime") do
        fail s!"{kind} (place {k}): refused by {refused.map (·.1)}"
    | .error e, _ => fail s!"{kind} (place {k}): not read: {e}"
    | _, .error e => fail s!"{kind} (place {k}): the record is not read: {e}"
  let _ := f₀
  -- a pass of a group that adds a function, drops one (but a prune) or changes the declarations is an unread step, with the
  -- reason: the record is read, and the checkers refuse the step
  let snap := loweredSnap record fname
  let other := snap.setObjVal! "func" (.str "other") |> modObj "text"
    (modStr (·.replace s!"%{fname}(" "%other("))
  -- `mem_cleanup` lists the effects of the section's functions: a function added or dropped before it is added or dropped there
  let rows (f : Array Json → Array Json) : Json → Json :=
    editEarly (plEdgeSplit + 2) (modObj "func_behavior" fun | .arr rs => .arr (f rs) | x => x)
  let withOther := rows fun rs => rs.push (rs[0]!.setObjVal! "func" (.str "other"))
  let withoutF := rows fun rs => rs.filter fun r => r.getObjValAs? String "func" != .ok fname
  for (k, edit, sub) in [
      (plAggregate + 3, withOther ∘ editEarly (plAggregate + 3) (modObj "added" fun _ => .arr #[other]), "adds a function"),
      (plAggregate + 3, editEarly (plAggregate + 3) (modObj "decls" fun _ => .str "x"), "changes the declarations"),
      (plAggregate + 3, withoutF ∘ editEarly (plAggregate + 3) (modObj "removed" fun _ => .arr #[.str fname]), "drops a function"),
      (plRaw + 1, editEarly (plRaw + 1) (modObj "decls" fun _ => .str "x"), "changes the declarations")] do
    match readPre edit with
    | .error err => fail s!"place {k}: {sub}: the record is not read: {err}"
    | .ok pre =>
      match pre.listedAt k with
      | .error err => unless (err.splitOn s!"the pass {passKinds.getD k "?"} {sub}").length > 1 do
          fail s!"place {k}: the reason `{err}`"
      | .ok _ => fail s!"place {k}: {sub}: read as a step"
  -- the passes `prune_funcs` of the constref group may drop a function (`Group.Changed.dropped`): the first one, with a
  -- clone added by `constref_specialize` (`Group.Changed.added`; the record then needs the effects of the section's functions
  -- to follow)
  let cloneName := s!"{fname}__constref_a0_g1"
  let clone := snap.setObjVal! "func" (.str cloneName) |> modObj "text" (modStr (·.replace s!"%{fname}(" s!"%{cloneName}("))
  let addEffects (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str cloneName))) | x => x)
  let withClone (j : Json) : Json :=
    -- `constref_specialize` adds the clone, `prune_funcs` (place 2) drops it, and the passes after it keep the section's functions
    editEarly 2 (modObj "removed" fun _ => .arr #[.str cloneName])
      (editEarly 0 (modObj "added" fun _ => .arr #[clone]) j)
  match readPre withClone with
  | .error err => fail s!"a clone added and pruned: not read: {err}"
  | .ok pre =>
    let .ok l := pre.listedAt 2 | fail "prune_funcs (place 2): unread"
    unless l.changed.isEmpty && l.dropped.map (·.name) == [cloneName] do fail "prune_funcs (place 2): what it dropped"
    let .ok l0 := pre.listedAt 0 | fail "constref_specialize (place 0): unread"
    unless l0.changed.isEmpty && l0.dropped.isEmpty && l0.added == [⟨cloneName, fname, 0⟩] do
      fail "constref_specialize (place 0): what it added"
  -- the object before the group has no clone, the one after the first pass has it, and the dropped clone is put back by place 2
  match read withClone with
  | .error err => fail s!"a clone added and pruned: the objects are not read: {err}"
  | .ok (f, d, e, m, r, h, _) =>
    let hF := d.before (e.before (m.before (r.before h)))
    unless (Group.before (f.constref.drop 1) hF).runtime.module.func? cloneName |>.isSome do
      fail "the object after constref_specialize lacks the clone"
    unless (Group.before f.constref hF).runtime.module.func? cloneName == none do
      fail "the object before constref_specialize has the clone"
    unless (hF.runtime.module.func? cloneName).isNone do fail "the clone is not pruned"
  -- an added function the pass `Clone.parseFn` cannot read the name of
  for n in ["other", s!"{fname}__constref_ax_g1", s!"{fname}__constref_a1", s!"{fname}__constref_a1_g1__constref_a2_g3"] do
    unless (Clone.parseFn n).toOption.isNone do fail s!"{n}: read as a clone name"
  unless (Clone.parseFn cloneName).toOption == some ⟨cloneName, fname, 0⟩ do fail "a clone name is not read"
  let _ := addEffects
  -- a group's pass that lists a text H cannot read is an unread step, not a reader error
  let bad := fun (t : String) => t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  let badAfter := modObj "text" (modStr bad) after
  match readPre (fun j => editEarly (plAggregate + 2) (modObj "steps" fun _ => .arr #[stepOf "aggregate_scalarize" [after]])
      (editLoweredOf fname bad j)) with
  | .error err => fail s!"an unreadable text before a group's pass: the record is not read: {err}"
  | .ok pre =>
    match pre.listedAt (plAggregate + 2) with
    | .error err => unless (err.splitOn "the text before aggregate_scalarize, from ").length > 1 do fail s!"the reason `{err}`"
    | .ok _ => fail "an unreadable text before a group's pass: read as a step"
  let _ := badAfter

/-! ## The rounds of the dead code elimination -/

def tA (s₁ s₂ : String) : String :=
  m1.replace "jump block1;" (s₁ ++ "\n        " ++ s₂ ++ "\n        jump block1;")

#eval show IO Unit from do
  let h₀ := objOf m3
  let d₁ := "v9.i256 = add v0 7.i256;"
  let d₂ := "v8.i256 = add v0 9.i256;"
  let l (t : String) : Pre.Changed := ⟨[readFn t], [readFn t]⟩
  let rec' (rounds : List Pre.Changed) : Early.Rec :=
    ⟨rounds, l m1, l m2, Group.empty Group.aggregatePasses, ⟨[readFn dead], [readFn dead]⟩⟩
  -- two rounds, each removing one dead statement, are accepted, as is the one round that removes both
  let two := rec' [l (tA d₁ d₂), l (withDead m1 d₂)]
  acceptsRec "two rounds" two h₀
  acceptsRec "one round" (rec' [l (tA d₁ d₂)]) h₀
  unless (Early.verdicts two h₀).length == 2 + 2 + 21 + 1 do fail "a verdict for each round, pass and group pass"
  -- the object before the first round has the first round's function, the one before the second the second's
  let hb := two.before h₀
  unless hb.runtime.module.func? "main" == some (readFn (tA d₁ d₂)) do fail "the object before the rounds"
  -- a round that removes a dead call is refused, and says so; the other round is accepted on its own
  let call := "call %h v0;"
  let badFirst := rec' [l (tA call d₂), l (withDead m1 d₂)]
  refusesRec "a round that removes a dead call" ["evm_legalize_adce"] "statements differ" badFirst h₀
  match Early.verdicts badFirst h₀ with
  | v₁ :: v₂ :: _ => unless v₁.isSome && v₂.isNone do fail "the first round is the one refused"
  | _ => fail "the verdicts"
  let badSecond := rec' [l (tA d₁ d₂), l (withDead m1 call)]
  -- (the first round's pair is then another that is no dead code elimination either)
  refusesRec "a second round that removes a dead call" ["evm_legalize_adce", "evm_legalize_adce"] "statements differ" badSecond h₀
  -- an empty round (listing nothing) is accepted: the record may have fewer rounds in one section than the other
  acceptsRec "a round with no function" (rec' [l (tA d₁ d₂), ⟨[], []⟩, l (withDead m1 d₂)]) h₀

/-! ## The reader: rounds -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  -- the dead code elimination of FeConstant's runtime has one round: a second round that lists the same functions with
  -- the same texts changes nothing (an equal pair is accepted), and the record has two rounds
  let .ok (_, _, e₀, m₀, r₀, h₀', _) := read id | fail "FeConstant: not read"
  unless e₀.evmLegalizeAdce.length == 1 do fail s!"FeConstant: {e₀.evmLegalizeAdce.length} rounds"
  match read (editEarly plAdce (modObj "steps" fun | .arr ss => .arr (ss ++ ss) | j => j)) with
  | .error err => fail s!"a second round: not read: {err}"
  | .ok (_, _, e, m, r, h, _) =>
    unless e.evmLegalizeAdce.length == 2 do fail "a second round: the record"
    unless Early.check e (m.before (r.before h)) do fail s!"a second round: refused: {repr (Early.why e (m.before (r.before h)))}"
    -- the first round lists what the pass listed; the second lists the same functions, as the first round left them
    let (a, b) := (e.evmLegalizeAdce.getD 0 ⟨[], []⟩, e.evmLegalizeAdce.getD 1 ⟨[], []⟩)
    unless a.runtime.length == b.runtime.length && a.runtime.length > 0 &&
        (a.runtime.map (·.name)) == (b.runtime.map (·.name)) do
      fail "a second round: the functions"
    unless e.evmLegalizeAdce.head?.map (·.runtime) == e₀.evmLegalizeAdce.head?.map (·.runtime) do
      fail "the first round is the pass's"
    let _ := (m₀, r₀, h₀')
  -- the facts of a round are read, counted and not used: `finite_loops` on a function step of `evm_legalize_adce`
  let loop : Json := .arr #[Json.mkObj [("header", .num 2), ("latch", .num 3), ("iv", .num 4), ("step", .num 5), ("exit", .num 6)]]
  let withFact := editEarly plAdce (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
    (modObj "finite_loops" fun _ => loop))))))
  match preOfJson (editRecord "runtime" withFact json) "runtime" with
  | .error err => fail s!"a finite_loops fact: not read: {err}"
  | .ok pre => unless pre.finiteLoopSteps ≥ 1 do fail s!"a finite_loops fact: {pre.finiteLoopSteps} counted"
  -- another fact is refused where the pass has none of that kind
  errorsWith "a known_bits fact in evm_legalize_adce"
    "a function step of evm_legalize_adce in the pass evm_legalize_adce has the fact known_bits"
    (read (editEarly plAdce (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
      (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]]))))))))
  let _ := record

/-! ## The word terminals -/

-- A text of the record may contain a word terminal; the reader reads it as a terminator of H.
#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let fname := "contract_runtime_root_FeConstant"
  for w in ["evm_return_word", "evm_revert_bare_word"] do
    unless (parseRawSnap "t" (modObj "text" (modStr (· ++ s!"\n{w} 0.i256;")) (loweredSnap record fname))).isOk do
      fail s!"{w} in a snapshot: refused"
  -- the sidecars of `-O1` the compiler writes them in: read, with the terminal in both objects
  let isWord (t : HTerm) : Bool := match t with | .returnWord _ | .revertBareWord _ => true | _ => false
  let has (o : H.Object) (p : HTerm → Bool) : Bool :=
    o.runtime.module.funcs.any fun f => f.blocks.any fun b => p b.term
  for (name, word) in [("FeConstant", "evm_return_word"), ("RevertingNft", "evm_revert_bare_word")] do
    let (text, _, _, h, h') ← loadFile s!"Fe/Sonatina/Stage3/Steps/S13Tests/{name}.O1.sidecar.json"
    unless (text.splitOn word).length > 1 do fail s!"{name}: no {word}"
    unless has h isWord && has h' isWord do fail s!"{name}: the object has no word terminal"
    unless has h' (fun t => match t, word with
        | .returnWord _, "evm_return_word" | .revertBareWord _, "evm_revert_bare_word" => true
        | _, _ => false) do
      fail s!"{name}: the object has no {word}"

/-! ## `ir_unoptimized` -/

#eval show IO Unit from do
  for (n, file) in [("FeConstant", path "FeConstant"), ("StorageOther", path "StorageOther"), ("Identity", "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json")] do
    let text ← IO.FS.readFile file
    let .ok json := Json.parse text | fail s!"{n}: not JSON"
    unless irIsUnoptimized text do fail s!"{n}: ir and ir_unoptimized differ"
    -- the module read from either is the same, and has the object's two entries
    let .ok a := Select.moduleOf text | fail s!"{n}: ir"
    let .ok b := Select.moduleOfUnoptimized text | fail s!"{n}: ir_unoptimized"
    unless a.initEntry == b.initEntry && a.runtimeEntry == b.runtimeEntry &&
        a.module.funcs.map (·.name) == b.module.funcs.map (·.name) && decide (a.module.funcs = b.module.funcs) do
      fail s!"{n}: the modules read from ir and ir_unoptimized"
    -- another text in `ir_unoptimized`: the check is false and the reading differs from `ir`'s
    let other := modObj "ir_unoptimized" (modStr (·.replace "target = " "target  = ")) json
    if irIsUnoptimized other.compress then fail s!"{n}: ir_unoptimized edited: the check holds"
    let fewer := modObj "ir_unoptimized" (modStr fun t => (t.splitOn "\nfunc ").head!) json
    if irIsUnoptimized fewer.compress then fail s!"{n}: ir_unoptimized without a function: the check holds"
    match Select.moduleOfUnoptimized fewer.compress with
    | .ok c => if c.module.funcs.length ≥ a.module.funcs.length then fail s!"{n}: the module of a shorter ir_unoptimized"
    | .error _ => pure ()
    -- no `ir_unoptimized`: not a version 13 sidecar, so the check is false, and the readers refuse
    let lacking := dropKey "ir_unoptimized" json
    if irIsUnoptimized lacking.compress then fail s!"{n}: no ir_unoptimized: the check holds"
    errors s!"{n}: no ir_unoptimized" (Select.moduleOfUnoptimized lacking.compress)
    errors s!"{n}: no ir_unoptimized (the handover reader)" (H.Parse.objectOfSidecar lacking.compress)
    errors s!"{n}: no ir_unoptimized (objectsOf)" (objectsOf lacking.compress)
    -- not a sidecar at all
    if irIsUnoptimized "not json" || irIsUnoptimized "{}" then fail "the check holds for text that is no sidecar"
    -- the field is a string
    errors s!"{n}: ir_unoptimized a number"
      (Select.moduleOfUnoptimized (modObj "ir_unoptimized" (fun _ => .num 1) json).compress)

/-! ## The facts of version 13 on real steps

Real facts of corpus v21, as `Parse.parseFacts` keeps them (the JSON text of a non-empty key), read by `OptFacts.read`. -/

open Fe.Sonatina.Steps.Schemas (GOp)

section Facts

open OptFacts

/-- `r` is an error whose message contains `sub`. -/
def failsWith {α : Type} (r : Except String α) (sub : String) : Bool :=
  match r with
  | .error e => (e.splitOn sub).length > 1
  | .ok _ => false

/-- The facts of the function step of `f` that has `text` at `key`. -/
def readAt (f key text : String) : Except String FuncFacts := OptFacts.read f [(key, text)]

/-- The least and greatest signed words. -/
def minS : Int := -(2 ^ 255)
def maxS : Int := 2 ^ 255 - 1

/-- `licm` (`top265/Precompiles/Bn254Add`, runtime, place 48, `add_if_negative__constref_a1_g3`): one statement into the
    preheader the loop has. -/
def hoistsBn254 : String := r#"[{"header": 3, "preheader": 0, "created": false, "hoisted": [{"inst": 54, "from": 3, "why": "speculable"}]}]"#

/-- `licm` (`top265/Precompiles/Modexp`, runtime, place 48, `even_power`): eight statements, from five blocks, into a preheader
    the step made. -/
def hoistsModexp : String := r#"[{"header": 57, "preheader": 1130, "created": true, "hoisted": [{"inst": 4205, "from": 355, "why": "speculable"}, {"inst": 4207, "from": 355, "why": "speculable"}, {"inst": 3867, "from": 1127, "why": "speculable"}, {"inst": 3868, "from": 1125, "why": "speculable"}, {"inst": 4209, "from": 178, "why": "speculable"}, {"inst": 4211, "from": 178, "why": "speculable"}, {"inst": 4218, "from": 399, "why": "speculable"}, {"inst": 4220, "from": 399, "why": "speculable"}]}]"#

/-- `loop_strength_reduce` (`top265/Precompiles/Bn254Mul`, runtime, place 56, `to_affine`): a family with an immediate `init`. -/
def strengthMul : String := r#"[{"header": 8, "latch": 9, "preheader": 7, "iv": 72, "init": {"imm": "0"}, "step": 1, "base": {"value": 47}, "coeff_bytes": 32, "const_bytes": 0, "step_bytes": 32, "phi": 1029, "init_addr": 1028, "step_value": 1030, "users": [{"inst": 72, "old_addr": 73, "offset_bytes": 0}]}]"#

/-- `loop_strength_reduce` (`top265/multicall/Box`, runtime, place 56): two families, `init` a value, a constant offset, a user at
    the offset 64. -/
def strengthBox : String := r#"[{"header": 444, "latch": 443, "preheader": 501, "iv": 491, "init": {"value": 617}, "step": 1, "base": {"value": 613}, "coeff_bytes": 96, "const_bytes": 64, "step_bytes": 96, "phi": 621, "init_addr": 620, "step_value": 622, "users": [{"inst": 956, "old_addr": 494, "offset_bytes": 0}]}, {"header": 448, "latch": 458, "preheader": 502, "iv": 513, "init": {"value": 625}, "step": 1, "base": {"value": 613}, "coeff_bytes": 96, "const_bytes": 0, "step_bytes": 96, "phi": 628, "init_addr": 627, "step_value": 629, "users": [{"inst": 985, "old_addr": 515, "offset_bytes": 0}, {"inst": 987, "old_addr": 517, "offset_bytes": 64}]}]"#

/-- `load_store` (`top265/msg_nested_array_arg/Caller`, runtime, place 51): a load replaced by an immediate stored before it, and
    the store, dead. -/
def lsCaller : String := r#"{"forwarded": [{"load": 428, "value": {"imm": "4"}, "source": {"store": 34}}], "removed_stores": [{"inst": 34, "why": "dead"}], "dead_mallocs": []}"#

/-- `load_store` (`top265/forward_delegatecall/Implementation`, runtime, place 34): a load replaced by a value that was
    available at the entry of its block. -/
def lsEntry : String := r#"{"forwarded": [{"load": 896, "value": {"value": 481}, "source": "entry"}], "removed_stores": [{"inst": 863, "why": "dead"}], "dead_mallocs": []}"#

/-- `load_store` (`top265/Precompiles/Bn254Mul`, runtime, place 51, `to_affine`): loads replaced by the value of an earlier load
    and of an earlier store. -/
def lsSources : String := r#"{"forwarded": [{"load": 935, "value": {"value": 865}, "source": {"load": 911}}, {"load": 937, "value": {"value": 853}, "source": {"load": 895}}, {"load": 947, "value": {"value": 237}, "source": {"store": 244}}, {"load": 967, "value": {"value": 241}, "source": {"store": 249}}, {"load": 1027, "value": {"value": 299}, "source": {"store": 317}}, {"load": 1037, "value": {"value": 303}, "source": {"store": 322}}], "removed_stores": [], "dead_mallocs": []}"#

/-- `load_store` (`top265/FeConstant`, runtime, place 65): a dead allocation. -/
def lsMalloc : String := r#"{"forwarded": [], "removed_stores": [], "dead_mallocs": [20]}"#

/-- `load_store`: a store of a value its location already held.  The corpus has none; this is the shape Sonatina's unit test
    (`redundant_store`) and Fe's make. -/
def lsRedundant : String :=
  r#"{"forwarded": [], "removed_stores": [{"inst": 11, "why": {"redundant": {"value": {"value": 4}, "source": {"load": 2}}}}], "dead_mallocs": []}"#

/-- `range_branch_simplify` (`top265/FeERC20`, init, place 54, `contract_init_root_FeERC20`): a block that never runs, ten block
    entries (two with intervals), one `guarded_subs`. -/
def rangesErc20 : String := r#"{"unreachable": [22], "entry": [[0, []], [5, []], [6, []], [7, []], [8, [{"value": 9, "unsigned": ["0", "4611686018427387903"], "signed": ["-57896044618658097711785492504343953926634992332820282019728792003956564819968", "57896044618658097711785492504343953926634992332820282019728792003956564819967"]}, {"value": 10, "unsigned": ["0", "4611686018427387903"], "signed": ["0", "4611686018427387903"]}]], [19, []], [20, [{"value": 26, "unsigned": ["32", "4611686018427387903"], "signed": ["0", "4611686018427387903"]}]], [21, [{"value": 26, "unsigned": ["32", "4611686018427387903"], "signed": ["1", "4611686018427387903"]}]], [23, []], [24, []]], "guarded_subs": [42]}"#

/-- `known_bits_simplify` (`top265/forward_delegatecall/Implementation`, runtime, place 24): the same shape, every entry empty. -/
def rangesKbs : String := r#"{"unreachable": [], "entry": [[0, []], [2, []], [3, []], [35, []], [46, []]], "guarded_subs": []}"#

-- `hoists`
def expectBn254 : FuncFacts where
  func := "add_if_negative__constref_a1_g3"
  hoists := [⟨3, 0, false, [⟨54, 3, .speculable⟩]⟩]
#guard (readAt "add_if_negative__constref_a1_g3" "hoists" hoistsBn254).toOption == some expectBn254
#guard (readAt "even_power" "hoists" hoistsModexp).toOption.map (fun F => F.hoists.map fun h =>
    (h.header, h.preheader, h.created, h.hoisted.map fun x => (x.inst, x.fromBlock, x.why == .speculable))) ==
  some [(57, 1130, true, [(4205, 355, true), (4207, 355, true), (3867, 1127, true), (3868, 1125, true), (4209, 178, true),
    (4211, 178, true), (4218, 399, true), (4220, 399, true)])]
-- `strength`
def expectMul : FuncFacts where
  func := "to_affine"
  strength := [{
    header := 8, latch := 9, preheader := 7, iv := 72, init := .imm 0, step := 1,
    base := some (.val 47), coeffBytes := 32, constBytes := 0, stepBytes := 32, phi := 1029, initAddr := 1028,
    stepValue := 1030, users := [⟨72, 73, 0⟩] }]
#guard (readAt "to_affine" "strength" strengthMul).toOption == some expectMul
#guard (readAt "contract_runtime_root_Box" "strength" strengthBox).toOption.map (fun F => F.strength.map fun s =>
    (s.header, s.latch, s.preheader, s.iv, s.init, s.base, s.coeffBytes, s.constBytes, s.stepBytes, s.phi, s.initAddr,
      s.stepValue, s.users.map fun u => (u.inst, u.oldAddr, u.offsetBytes))) ==
  some [(444, 443, 501, 491, GOp.val 617, some (GOp.val 613), 96, 64, 96, 621, 620, 622, [(956, 494, 0)]),
    (448, 458, 502, 513, GOp.val 625, some (GOp.val 613), 96, 0, 96, 628, 627, 629, [(985, 515, 0), (987, 517, 64)])]
-- `load_store`
def expectCaller : FuncFacts where
  func := "contract_runtime_root_Caller"
  loadStore := some {
    forwarded := [⟨428, .imm 4, .store 34⟩], removedStores := [⟨34, .dead⟩], deadMallocs := [] }
#guard (readAt "contract_runtime_root_Caller" "load_store" lsCaller).toOption == some expectCaller
def expectEntry : FuncFacts where
  func := "contract_runtime_root_Implementation"
  loadStore := some {
    forwarded := [⟨896, .val 481, .entry⟩], removedStores := [⟨863, .dead⟩], deadMallocs := [] }
#guard (readAt "contract_runtime_root_Implementation" "load_store" lsEntry).toOption == some expectEntry
def expectSources : FuncFacts where
  func := "to_affine"
  loadStore := some {
    forwarded := [⟨935, .val 865, .load 911⟩, ⟨937, .val 853, .load 895⟩, ⟨947, .val 237, .store 244⟩,
      ⟨967, .val 241, .store 249⟩, ⟨1027, .val 299, .store 317⟩, ⟨1037, .val 303, .store 322⟩],
    removedStores := [], deadMallocs := [] }
#guard (readAt "to_affine" "load_store" lsSources).toOption == some expectSources
def expectMalloc : FuncFacts where
  func := "contract_runtime_root_FeConstant"
  loadStore := some { forwarded := [], removedStores := [], deadMallocs := [20] }
#guard (readAt "contract_runtime_root_FeConstant" "load_store" lsMalloc).toOption == some expectMalloc
def expectRedundant : FuncFacts where
  func := "f"
  loadStore := some {
    forwarded := [], removedStores := [⟨11, .redundant (.val 4) (.load 2)⟩], deadMallocs := [] }
#guard (readAt "f" "load_store" lsRedundant).toOption == some expectRedundant
-- `ranges`
def expectErc20 : FuncFacts where
  func := "contract_init_root_FeERC20"
  ranges := some {
    unreachable := [22], guardedSubs := [42],
    entry := [(0, []), (5, []), (6, []), (7, []),
      (8, [⟨9, (0, 4611686018427387903), (minS, maxS)⟩, ⟨10, (0, 4611686018427387903), (0, 4611686018427387903)⟩]),
      (19, []), (20, [⟨26, (32, 4611686018427387903), (0, 4611686018427387903)⟩]),
      (21, [⟨26, (32, 4611686018427387903), (1, 4611686018427387903)⟩]), (23, []), (24, [])] }
#guard (readAt "contract_init_root_FeERC20" "ranges" rangesErc20).toOption == some expectErc20
def expectKbs : FuncFacts where
  func := "contract_recv_abi_Implementation_3098389009"
  ranges := some {
    unreachable := [], guardedSubs := [], entry := [(0, []), (2, []), (3, []), (35, []), (46, [])] }
#guard (readAt "contract_recv_abi_Implementation_3098389009" "ranges" rangesKbs).toOption == some expectKbs
-- a function step with no such facts has none; the other keys are not read
#guard (OptFacts.read "f" []).toOption == some { func := "f" }
#guard (OptFacts.read "f" [("known_bits", "[[1, \"0\", \"0\"]]"), ("gvn", "null"), ("sccp", "7")]).toOption == some { func := "f" }

-- mutants of `hoists`
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "speculable" "hoistable")) "hoists[0].hoisted[0].why: unknown why"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"created\": false" "\"created\": 0")) "hoists[0].created: not a boolean"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"inst\": 54" "\"inst\": \"54\"")) "hoists[0].hoisted[0].inst: not a number"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"inst\": 54" "\"inst\": -54")) "hoists[0].hoisted[0].inst: not a natural number"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"inst\": 54" "\"inst\": 5.5")) "hoists[0].hoisted[0].inst: not a natural number"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"from\": 3, " "\"from\": 3, \"x\": 1, ")) "hoists[0].hoisted[0]: unknown key x"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"from\": 3, " "")) "hoists[0].hoisted[0]: no key from"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"preheader\": 0, " "")) "hoists[0]: no key preheader"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"created\": false, " "\"created\": false, \"x\": 1, ")) "hoists[0]: unknown key x"
#guard failsWith (readAt "f" "hoists" (hoistsBn254.replace "\"hoisted\": [" "\"hoisted\": {}, \"y\": [")) "hoists[0]: unknown key y"
#guard failsWith (readAt "f" "hoists" "{}") "hoists: not a list"
#guard failsWith (readAt "f" "hoists" "[1]") "hoists[0]: not an object"
-- mutants of `strength`
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"coeff_bytes\": 32" "\"coeff_bytes\": \"32\"")) "strength[0].coeff_bytes: not a number"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"step\": 1," "\"step\": 1.5,")) "strength[0].step: not an integer"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "{\"imm\": \"0\"}" "{\"imm\": 0}")) "strength[0].init: not a string"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "{\"imm\": \"0\"}" "{\"imm\": \"00\"}")) "strength[0].init: not a decimal number"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "{\"imm\": \"0\"}" "{\"imm\": \"0\", \"value\": 1}")) "strength[0].init: not an operand"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "{\"imm\": \"0\"}"
    "{\"imm\": \"115792089237316195423570985008687907853269984665640564039457584007913129639936\"}")) "is not a 256-bit word"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"base\": {\"value\": 47}" "\"base\": 3")) "strength[0].base: not an operand"
#guard failsWith (readAt "f" "strength" (strengthMul.replace ", \"offset_bytes\": 0" "")) "strength[0].users[0]: no key offset_bytes"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"phi\": 1029, " "")) "strength[0]: no key phi"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"phi\": 1029, " "\"phi\": 1029, \"zzz\": 1, ")) "strength[0]: unknown key zzz"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"users\": [" "\"users\": 5, \"z\": [")) "strength[0]: unknown key z"
#guard failsWith (readAt "f" "strength" (strengthMul.replace "\"iv\": 72," "\"iv\": -72,")) "strength[0].iv: not a natural number"
-- `base` is absent for the address 0
#guard (readAt "f" "strength" (strengthMul.replace "\"base\": {\"value\": 47}, " "")).toOption.map (·.strength.map (·.base)) == some [none]
#guard (readAt "f" "strength" (strengthMul.replace "\"base\": {\"value\": 47}" "\"base\": null")).toOption.map (·.strength.map (·.base)) == some [none]
#guard (readAt "f" "strength" (strengthMul.replace "\"base\": {\"value\": 47}" "\"base\": {\"imm\": \"64\"}")).toOption.map (·.strength.map (·.base)) ==
  some [some (GOp.imm 64)]
-- mutants of `load_store`
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"store\": 34}" "{\"stor\": 34}")) "load_store.forwarded[0].source: unknown source"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"store\": 34}" "\"entrance\"")) "load_store.forwarded[0].source: unknown source"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"store\": 34}" "{\"store\": 34, \"load\": 3}")) "unknown source"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"store\": 34}" "{\"store\": \"34\"}")) "load_store.forwarded[0].source: not a number"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead\"" "\"alive\"")) "load_store.removed_stores[0].why: unknown why"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead\"" "{\"redundant\": {\"value\": {\"value\": 4}}}")) "removed_stores[0].why: no key source"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead\"" "{\"redundant\": 1}")) "removed_stores[0].why: not an object"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead\"" "{\"redundant\": {\"value\": {\"value\": 4}, \"source\": \"entry\"}, \"x\": 1}")) "unknown why"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"imm\": \"4\"}" "{\"imm\": 4}")) "load_store.forwarded[0].value: not a string"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "{\"imm\": \"4\"}" "{\"imm\": \"4\", \"value\": 4}")) "load_store.forwarded[0].value: not an operand"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead_mallocs\": []" "\"dead_mallocs\": [\"x\"]")) "load_store.dead_mallocs[0]: not a number"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace ", \"removed_stores\": [{\"inst\": 34, \"why\": \"dead\"}]" "")) "load_store: no key removed_stores"
#guard failsWith (readAt "f" "load_store" (lsCaller.replace "\"dead_mallocs\": []" "\"dead_mallocs\": [], \"x\": []")) "load_store: unknown key x"
#guard failsWith (readAt "f" "load_store" "[]") "load_store: not an object"
-- mutants of `ranges`
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "[\"0\", \"4611686018427387903\"], \"signed\": [\"0\", \"4611686018427387903\"]"
    "[\"0\", \"1\", \"2\"], \"signed\": [\"0\", \"4611686018427387903\"]")) "ranges.entry[4].values[1].unsigned: not a pair"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"4611686018427387903\"" "\"115792089237316195423570985008687907853269984665640564039457584007913129639936\""))
  "is not a 256-bit word"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"-57896044618658097711785492504343953926634992332820282019728792003956564819968\""
    "\"-57896044618658097711785492504343953926634992332820282019728792003956564819969\"")) "is not a signed 256-bit word"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"57896044618658097711785492504343953926634992332820282019728792003956564819967\""
    "\"57896044618658097711785492504343953926634992332820282019728792003956564819968\"")) "is not a signed 256-bit word"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"-57896044618658097711785492504343953926634992332820282019728792003956564819968\"" "\"-0\""))
  "is not a signed 256-bit word"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"32\"" "\"032\"")) "not a decimal number"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"32\"" "32")) "not a string"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "[8, [" "[8, 8, [")) "ranges.entry[4]: not a pair of a block and its values"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"guarded_subs\": [42]" "\"guarded_subs\": [\"42\"]")) "ranges.guarded_subs[0]: not a number"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"unreachable\": [22], " "")) "ranges: no key unreachable"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"unreachable\": [22]" "\"unreachable\": [22], \"x\": 1")) "ranges: unknown key x"
#guard failsWith (readAt "f" "ranges" (rangesErc20.replace "\"value\": 9" "\"val\": 9")) "ranges.entry[4].values[0]: unknown key val"
-- the error names the key
#guard failsWith (readAt "f" "hoists" "[1]") "the fact hoists: hoists[0]"
#guard failsWith (OptFacts.read "f" [("known_bits", "[]"), ("ranges", "7")]) "the fact ranges: ranges: not an object"

-- the facts object: version 13's keys, and version 5's for the machine IR's old inputs
def facts6 : String :=
  r#"{"known_bits": [], "demanded_bits": null, "sccp": null, "finite_loops": [], "gvn": null, "ranges": null}"#
def facts9 : String :=
  r#"{"known_bits": [], "demanded_bits": null, "sccp": null, "finite_loops": [], "gvn": null, "ranges": null, "hoists": [], "strength": [], "load_store": null}"#
#guard (Json.parse facts9 >>= Fe.Sonatina.Parse.parseFacts 13).toOption == some []
#guard failsWith (Json.parse facts6 >>= Fe.Sonatina.Parse.parseFacts 13) "facts: no key hoists"
#guard (Json.parse facts6 >>= Fe.Sonatina.Parse.parseFacts 5).toOption == some []
#guard failsWith (Json.parse facts9 >>= Fe.Sonatina.Parse.parseFacts 5) "facts: unknown key hoists"
#guard failsWith (Json.parse (facts9.replace "\"hoists\": []" "\"hoists\": 1, \"x\": 1") >>= Fe.Sonatina.Parse.parseFacts 13) "facts: unknown key x"
-- non-empty keys are kept for the readers
#guard (Json.parse (facts9.replace "\"hoists\": []" ("\"hoists\": " ++ hoistsBn254)) >>= Fe.Sonatina.Parse.parseFacts 13).toOption.map
    (·.map (·.1)) == some ["hoists"]

end Facts

/-! ## The facts on real sidecars, and on the steps of a record -/

/-- The steps of the pass at index `i` of a group's record, of the kind `kind`. -/
def subsOf (steps : List Group.Step) (i : Nat) (kind : String) : Except String (List Group.Sub) :=
  match steps[i]? with
  | some (.step c) => pure (c.steps.filter (·.kind == kind))
  | some (.unread r) => throw s!"pass {i} is unread: {r}"
  | none => throw s!"no pass {i}"

/-- The one step of kind `kind` in the pass at index `i`. -/
def oneSub (what : String) (steps : List Group.Step) (i : Nat) (kind : String) : IO Group.Sub := do
  match subsOf steps i kind with
  | .ok [s] => pure s
  | .ok l => fail s!"{what}: {l.length} steps of kind {kind} in pass {i}"
  | .error e => fail s!"{what}: {e}"

-- Ripemd160 at `-O1` (`feproofs/O1/Precompiles`): `licm`, `loop_strength_reduce` and `known_bits_simplify`, real, whole.
#eval show IO Unit from do
  let text ← IO.FS.readFile "Fe/Sonatina/Stage3/Steps/S13Tests/Ripemd160.O1.sidecar.json"
  let .ok (_, _, e, m, _, _, _) := objectsOf text | fail "Ripemd160 (-O1): not read"
  let fn := "contract_runtime_root_Ripemd160"
  -- `licm` (place 48): one loop, 64 statements from block 39 into the preheader 22 the loop has
  let s ← oneSub "licm" m.rawMemoryCleanup 4 "licm"
  unless s.changed.init.isEmpty && s.changed.runtime.map (·.name) == [fn] && s.facts.init.isEmpty &&
      s.facts.runtime.map (·.func) == [fn] do
    fail "licm: the functions and their facts"
  let some ff := s.facts.find? false fn | fail "licm: no facts of the function"
  unless (s.facts.find? true fn).isNone && ff.strength.isEmpty && ff.loadStore.isNone && ff.ranges.isNone do
    fail "licm: another fact"
  let [h] := ff.hoists | fail "licm: not one loop"
  unless h.header == 28 && h.preheader == 22 && !h.created && h.hoisted.length == 64 do fail "licm: the loop"
  unless h.hoisted.head? == some ⟨301, 39, .speculable⟩ && h.hoisted.getLast? == some ⟨427, 39, .speculable⟩ &&
      h.hoisted.all (fun x => x.fromBlock == 39 && x.why == .speculable) do
    fail "licm: the statements"
  -- `loop_strength_reduce` (place 56): three families
  let s ← oneSub "loop_strength_reduce" m.rawMemoryCleanup 12 "loop_strength_reduce"
  let some ff := s.facts.find? false fn | fail "loop_strength_reduce: no facts of the function"
  unless s.facts.init.isEmpty && s.facts.runtime.length == 1 && ff.hoists.isEmpty && ff.loadStore.isNone do
    fail "loop_strength_reduce: another fact"
  unless ff.strength.map (fun x => (x.header, x.latch, x.preheader, x.iv, x.init, x.step, x.base, x.coeffBytes, x.constBytes,
      x.stepBytes, x.phi, x.initAddr, x.stepValue, x.users.map fun u => (u.inst, u.oldAddr, u.offsetBytes))) ==
    [(32, 33, 29, 111, GOp.imm 0, 1, some (GOp.val 59), 32, 0, 32, 403, 402, 404, [(90, 69, 0), (95, 71, 0)]),
     (40, 41, 48, 76, GOp.val 405, 1, some (GOp.val 59), 32, 1792, 32, 411, 410, 412, [(113, 86, 0)]),
     (42, 42, 49, 91, GOp.val 413, 1, some (GOp.val 37), 32, 0, 32, 417, 416, 418, [(124, 92, 0)])] do
    fail "loop_strength_reduce: the families"
  -- `known_bits_simplify` (place 24 = the sixth pass of the aggregate cleanup): `ranges` of eighteen blocks, 78 values
  let s ← oneSub "known_bits_simplify" e.aggregateCleanup 5 "known_bits_simplify"
  let some ff := s.facts.find? false fn | fail "known_bits_simplify: no facts of the function"
  let some r := ff.ranges | fail "known_bits_simplify: no ranges"
  unless r.unreachable.isEmpty && r.guardedSubs.isEmpty && r.entry.length == 18 &&
      (r.entry.map (·.2.length)).foldl (· + ·) 0 == 78 do
    fail "known_bits_simplify: the ranges"

-- Caller at `-O1` (`top265/msg_nested_array_arg`): `load_store`, real, whole.
#eval show IO Unit from do
  let text ← IO.FS.readFile "Fe/Sonatina/Stage3/Steps/S13Tests/Caller.O1.sidecar.json"
  let .ok (_, _, _, m, _, _, _) := objectsOf text | fail "Caller (-O1): not read"
  let fn := "contract_runtime_root_Caller"
  let s ← oneSub "load_store" m.rawMemoryCleanup 7 "load_store"
  unless s.facts.init.isEmpty && s.facts.runtime.map (·.func) == [fn] do fail "load_store: the facts"
  let some ff := s.facts.find? false fn | fail "load_store: no facts of the function"
  unless ff.loadStore == some { forwarded := [⟨418, .imm 4, .store 34⟩], removedStores := [⟨34, .dead⟩], deadMallocs := [] } &&
      ff.hoists.isEmpty && ff.strength.isEmpty && ff.ranges.isNone do
    fail "load_store: the facts of the step"

-- FalseNft at `-O1` (`top265/erc721_erc1155_try_transfer`): the last `load_store`, real, whole: a dead allocation (the
-- buffer of the word `reuse_terminal_word_buffers` returned; FeConstant, the example before corpus v23, now returns its
-- word directly and allocates nothing).
#eval show IO Unit from do
  let text ← IO.FS.readFile "Fe/Sonatina/Stage3/Steps/S13Tests/FalseNft.O1.sidecar.json"
  let .ok (_, _, _, m, _, _, _) := objectsOf text | fail "FalseNft (-O1): not read"
  let s ← oneSub "load_store" m.rawMemoryCleanup 21 "load_store"
  let some ff := s.facts.find? false "contract_runtime_root_FalseNft" | fail "load_store: no facts of the function"
  unless ff.loadStore == some { forwarded := [], removedStores := [], deadMallocs := [33] } do fail "load_store: dead_mallocs"

-- the facts on the steps of a record: injected into FeConstant's record (`-O0`, with the raw cleanup's profile made `speed`)
def jsonOf (s : String) : Json := (Json.parse s).toOption.getD .null

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let fname := "contract_runtime_root_FeConstant"
  let after := loweredSnap record fname
  let rawProfile : Json → Json := modObj "profile" fun _ => .str "speed"
  -- the pass at place `k` has one step of kind `sk` that lists FeConstant's function, with `text` as its fact `key`
  let withFact (k : Nat) (sk key text : String) : Json → Json := fun j =>
    rawProfile (editEarly k (modObj "steps" fun _ => .arr #[modObj "funcs" (modIdx 0 (modObj "facts"
      (modObj key fun _ => jsonOf text))) (stepOf sk [after])]) j)
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let cases : List (Nat × String × String × String) :=
    [(plRaw + 4, "licm", "hoists", hoistsBn254), (plRaw + 12, "loop_strength_reduce", "strength", strengthMul),
     (plRaw + 7, "load_store", "load_store", lsCaller), (plRaw + 10, "range_branch_simplify", "ranges", rangesErc20),
     (plAggregate + 5, "known_bits_simplify", "ranges", rangesKbs)]
  for (k, sk, key, text) in cases do
    let kind := passKinds.getD k "?"
    -- a fact on the step of its kind is read, and lands in the `Group.Sub` of the step, for the function, in the runtime
    match read (withFact k sk key text) with
    | .error err => fail s!"{kind} ({key}): not read: {err}"
    | .ok (_, _, e, m, _, _, _) =>
      let (steps, i) := if k < plRaw then (e.aggregateCleanup, k - plAggregate) else (m.rawMemoryCleanup, k - plRaw)
      let s ← oneSub kind steps i sk
      let some F := (readAt fname key text).toOption | fail s!"{kind}: the facts do not read"
      unless s.facts.runtime == [F] && s.facts.init.isEmpty && s.changed.runtime.map (·.name) == [fname] &&
          s.changed.init.isEmpty do
        fail s!"{kind} ({key}): the facts of the step are not the facts read"
    -- each step kind has the one key of its fact: any other key on it is refused
    for (key', text') in [("hoists", hoistsBn254), ("strength", strengthMul), ("load_store", lsCaller), ("ranges", rangesKbs)] do
      unless key' == key do
        errorsWith s!"{key'} on a step of {sk}" s!"a function step of {sk} in the pass {kind} has the fact {key'}"
          (read (withFact k sk key' text'))
    -- a malformed fact is a reader error that names the step, the pass, the function and the key
    errorsWith s!"{key} malformed on a step of {sk}"
      s!"a function step of {sk} in the pass {kind}, {fname}: the fact {key}: " (read (withFact k sk key "{}"))
    errorsWith s!"{key} malformed on a step of {sk}" s!"the fact {key}: " (read (withFact k sk key "[[]]"))
  -- the other step kinds of `licm` and `sccp` have none of the four (`cfg_cleanup` in `licm`)
  for (key, text) in [("hoists", hoistsBn254), ("strength", strengthMul), ("load_store", lsCaller), ("ranges", rangesKbs)] do
    errorsWith s!"{key} on licm's cfg_cleanup step" s!"a function step of cfg_cleanup in the pass licm has the fact {key}"
      (read (withFact (plRaw + 4) "cfg_cleanup" key text))
    errorsWith s!"{key} on a fold_fresh step" s!"a function step of fold_fresh in the pass fold_fresh has the fact {key}"
      (read (editPass 4 (modObj "steps" fun _ => .arr #[modObj "funcs" (modIdx 0 (modObj "facts"
        (modObj key fun _ => jsonOf text))) (stepOf "fold_fresh" [foldSnap record fname])])))
  -- `ranges` on a step of `known_bits_simplify` and of `range_branch_simplify`, and nowhere else
  for (k, sk) in [(plAggregate + 4, "scalar_canonicalize"), (plAggregate + 6, "sccp_fold"), (plRaw + 3, "gvn_rewrite")] do
    errorsWith s!"ranges on a step of {sk}" s!"a function step of {sk} in the pass {passKinds.getD k "?"} has the fact ranges"
      (read (withFact k sk "ranges" rangesKbs))

-- the machine IR's record (`machine_steps`) in a version 13 sidecar has the three keys, empty; a non-empty one is refused
#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let allFacts (f : Json → Json) : Json → Json :=
    modObj "passes" fun
      | .arr ps => .arr (ps.map (modObj "steps" fun
          | .arr ss => .arr (ss.map (modObj "funcs" fun
            | .arr fs => .arr (fs.map (modObj "facts" f))
            | x => x))
          | x => x))
      | x => x
  let side (j : Json) : Except String Unit := (Fe.Sonatina.Parse.parseSidecar j.compress).map fun _ => ()
  unless (side json).isOk do fail "FeConstant: not read"
  let steps := (((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering").getObjValD "machine_steps"
  unless (((steps.getObjValD "passes").getArr?.toOption.getD #[]).any fun p =>
      ((p.getObjValD "steps").getArr?.toOption.getD #[]).any fun s => !((s.getObjValD "funcs").getArr?.toOption.getD #[]).isEmpty) do
    fail "FeConstant: the machine record has no function step"
  for (key, text) in [("hoists", hoistsBn254), ("strength", strengthMul), ("load_store", lsCaller)] do
    errorsWith s!"{key} in machine_steps" s!"unknown fact key {key}"
      (side (editLowering "runtime" "machine_steps" (allFacts (modObj key fun _ => jsonOf text)) json))
    -- a facts object without the key: version 12's
    errorsWith s!"no {key} in machine_steps" s!"facts: no key {key}"
      (side (editLowering "runtime" "machine_steps" (allFacts (dropKey key)) json))

/-! ## A sidecar of version 12 -/

/-- `j` without the keys version 13 added to the facts (`hoists`, `strength`, `load_store`), wherever they are. -/
partial def stripNew : Json → Json
  | .obj kvs => Json.mkObj ((kvs.toList.filter fun (k, _) => !(["hoists", "strength", "load_store"] : List String).contains k).map
      fun (k, v) => (k, stripNew v))
  | .arr xs => .arr (xs.map stripNew)
  | j => j

#eval show IO Unit from do
  for (n, file) in [("FeConstant", path "FeConstant"), ("FeConstant (-O1)", "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O1.sidecar.json")] do
    let text ← IO.FS.readFile file
    let .ok json := Json.parse text | fail s!"{n}: not JSON"
    -- the sidecar of corpus v20: version 12, facts without the three keys
    let v12 := (stripNew json).setObjVal! "version" (toJson 12) |>.compress
    errorsWith s!"{n}: version 12 (objectsOf)" "sidecar version 12: no record of the 71 passes" (objectsOf v12)
    errorsWith s!"{n}: version 12 (the machine IR's reader)" "sidecar version 12, not one of [4, 5, 16, 17]"
      (Fe.Sonatina.Parse.parseSidecar v12)
    errorsWith s!"{n}: version 12 (the handover reader)" "sidecar version 12, not one of [4, 5, 16, 17]"
      (H.Parse.objectOfSidecar v12)
    errorsWith s!"{n}: version 12 (the module)" "sidecar version 12, not one of [4, 5, 16, 17]" (Select.moduleOf v12)
    for sec in ["init", "runtime"] do
      errorsWith s!"{n}: version 12 (placementOf {sec})" "sidecar version 12 has no placement record" (placementOf v12 sec)
    -- the facts of version 12 in a sidecar that says 16: every reader of facts refuses them
    let shape12 := (stripNew json).compress
    errorsWith s!"{n}: version 16 with version 12's facts (objectsOf)" "facts: no key hoists" (objectsOf shape12)
    errorsWith s!"{n}: version 16 with version 12's facts (the machine IR's reader)" "facts: no key hoists"
      (Fe.Sonatina.Parse.parseSidecar shape12)
    -- and the sidecar itself reads
    unless (objectsOf text).isOk && (Fe.Sonatina.Parse.parseSidecar text).isOk do fail s!"{n}: not read"

/-! ## A checker that reads the facts of its step -/

/-- `AdceNorm`'s checker that also asks that the step have no facts for the runtime: `SubCheck.ofUpdateFacts` hands `check` the
    step's `OptFacts.SubFacts`. -/
def noRuntimeFacts : Group.SubCheck :=
  .ofUpdateFacts "aggregate_scalarize" (fun h i r F => AdceNorm.checkUpdate h i r && F.runtime.isEmpty)
    (fun {h i r F} hc => by
      simp only [Bool.and_eq_true] at hc
      exact AdceNorm.checkUpdate_sound hc.1)
    (fun _ _ _ _ => none)

#eval show IO Unit from do
  let h₀ := objOf m1
  let l (t : String) : Pre.Changed := ⟨[readFn t], [readFn t]⟩
  let facts : OptFacts.SubFacts := { runtime := [{ func := "main", hoists := [⟨1, 2, false, []⟩] }] }
  -- the facts of the step are what `check` is given: the same step is accepted with none and refused with some
  unless Group.stepOk [noRuntimeFacts] ⟨"aggregate_scalarize", l (withDead m1), {}⟩ h₀ do fail "no facts: refused"
  if Group.stepOk [noRuntimeFacts] ⟨"aggregate_scalarize", l (withDead m1), facts⟩ h₀ then fail "facts: accepted"
  -- `ofUpdate` ignores them
  unless Group.stepOk [Group.adceAs "aggregate_scalarize"] ⟨"aggregate_scalarize", l (withDead m1), facts⟩ h₀ do
    fail "ofUpdate: the facts are read"

end Fe.Sonatina.Stage3.Place.V13.Tests
