import Fe.Sonatina.Stage3.Steps.EarlyTests
import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Unoptimized

/-!
# Tests of the sidecar version 12 reader (`s3/v12-reader`)

What version 12 adds to the frame, on FeConstant's record (`S13Tests/FeConstant.O0.sidecar.json`, corpus v20) and on
hand-written objects:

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
-/

namespace Fe.Sonatina.Stage3.Place.V12.Tests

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
      let listing := empty.set i (.step ⟨[⟨"bogus", ⟨[], [f]⟩⟩], ⟨[], []⟩, ⟨[], []⟩⟩)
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
  let snapOfLowered := (((record.getObjValD "lowered").getArr?.toOption.getD #[]).find?
    (·.getObjValAs? String "func" == .ok fname)).getD .null
  let some f₀ := (match (parseRawSnap "t" after >>= (·.read "t")) with | .ok f => some f | .error _ => none)
    | fail "the function's text"
  let rawProfile : Json → Json := modObj "profile" fun _ => .str "speed"
  -- (place, step kind, the text before, profile edit): one pass of each group that has no checker for the kind; the constref
  -- group's passes run before every pass that lists the function, so the text before them is `lowered`'s, the others have `after`
  for (k, sk, before, edit) in [(3, "sccp_prune", snapOfLowered, id), (plAggregate + 15, "load_store", after, id),
      (plRaw + 3, "gvn_rewrite", after, rawProfile), (plRaw + 12, "loop_strength_reduce", after, rawProfile)] do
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
    -- no `ir_unoptimized`: not a version 12 sidecar, so the check is false, and the readers refuse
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

end Fe.Sonatina.Stage3.Place.V12.Tests
