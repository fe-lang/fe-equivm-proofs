import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# The last five early passes on a corpus

`lake lean scripts/EarlyCount.lean -- --run scripts/EarlyCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the records (`S13.objectsOf`, which also checks that the
object the early record ends at is the one the memory legalization starts from) and run each of the five passes
after `evm_legalize` (`evm_legalize_adce`, `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup`, `post_validate_prune`) on its own (`Early.verdicts`).  Prints one line per sidecar,
`path<TAB>verdict<TAB>pass<TAB>section<TAB>reason<TAB>functions per pass`, where the verdict is `accepted`
(`Early.check`), `rejected` (`pass`, `section` and `reason` are the first step refused, `Early.why`), `reader
error` (the sidecar or its record cannot be read, or the early record does not end at the object the memory
legalization starts from; the error follows in `pass`) or `DISAGREES` (`Early.why` and `Early.check` differ:
a bug of the diagnostic); the last column is the number of functions each of the five passes listed or dropped,
in both sections.  Then, per `ROOT`, the number of sidecars, readable ones and accepted, and, for each pass,
the number of sidecars where it is accepted, refused (alone or not) and changed some function, and the
reasons of the refusals by the checker's text with the function name taken out.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The functions each of the five passes listed or dropped, in both sections. -/
def counts (e : Early.Rec) : List Nat :=
  [e.evmLegalizeAdce, e.evmLegalizeCfgCleanup, e.postEvmLegalizeCfgCleanup, e.aggregateCleanup].map
    (fun c => c.init.length + c.runtime.length) ++
    [e.postValidatePrune.init.length + e.postValidatePrune.runtime.length]

/-- The functions `expand_abi` listed, `prune_funcs` dropped and `evm_legalize` listed, and the sections whose
    declarations `evm_legalize` changed, in both sections (nothing for a step the reader could not read). -/
def headCounts (d : Early.Head.Rec) : List Nat :=
  [match d.expandAbi with | .step c => c.init.length + c.runtime.length | .unread _ => 0,
   match d.pruneFuncs with | .step c => c.init.length + c.runtime.length | .unread _ => 0,
   match d.evmLegalize with | .step c => c.changed.init.length + c.changed.runtime.length | .unread _ => 0,
   match d.evmLegalize with
   | .step c => (if c.declsInit.isSome then 1 else 0) + (if c.declsRuntime.isSome then 1 else 0)
   | .unread _ => 0]

/-- The functions each of the eight front passes listed, and the sections whose declarations `const_data` and
    `obj_lower` changed (nothing for a step the reader could not read). -/
def frontCounts (f : Early.Front.Rec) : List Nat :=
  let lp (x : Early.Head.Slot Pre.Changed) : Nat := match x with | .step c => c.init.length + c.runtime.length | .unread _ => 0
  let ld (x : Early.Head.Slot Early.Head.DChanged) : Nat :=
    match x with | .step c => c.changed.init.length + c.changed.runtime.length | .unread _ => 0
  let dd (x : Early.Head.Slot Early.Head.DChanged) : Nat :=
    match x with
    | .step c => (if c.declsInit.isSome then 1 else 0) + (if c.declsRuntime.isSome then 1 else 0)
    | .unread _ => 0
  [lp f.constrefSpecialize, ld f.constData, lp f.objectCombine, lp f.objOutParam, lp f.objByvalAbi, lp f.objAbiElide,
    lp f.objLoadStore, ld f.objLower, dd f.constData, dd f.objLower]

def frontNames : List String :=
  ["constref_specialize", "const_data", "object_combine", "obj_out_param", "obj_byval_abi", "obj_abi_elide",
   "obj_load_store", "obj_lower"]

def passNames : List String :=
  ["evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup", "aggregate_cleanup",
   "post_validate_prune"]

def headNames : List String := ["expand_abi", "prune_funcs", "evm_legalize"]

/-- One sidecar: the verdict of `Early.check` (verdict, then pass, section and reason of the first step refused),
    each pass's verdict (`Early.verdicts`), the functions each listed; and the same for `Early.Head.check`. -/
structure Row where
  verdict : String
  info : List String
  early : List (Option (String × String × String))
  counts : List Nat
  headVerdict : String
  headInfo : List String
  head : List (Option (String × String × String))
  headCounts : List Nat
  frontVerdict : String
  frontInfo : List String
  front : List (Option (String × String × String))
  frontCounts : List Nat

def rowOf (text : String) : Row :=
  match objectsOf text with
  | .error e => { verdict := "reader error", info := [e, "", ""], early := [], counts := [],
                  headVerdict := "reader error", headInfo := [e, "", ""], head := [], headCounts := [],
                  frontVerdict := "reader error", frontInfo := [e, "", ""], front := [], frontCounts := [] }
  | .ok (f, d, e, m, r, h, _) =>
    let h₀ := m.before (r.before h)
    let vs := Early.verdicts e h₀
    let h₁ := e.before h₀
    let hv := Early.Head.verdicts d h₁
    let (v, i) := match Early.why e h₀, Early.check e h₀ with
      | none, true => ("accepted", ["", "", ""])
      | some (pass, sec, d), false => ("rejected", [pass, sec, d])
      | _, _ => ("DISAGREES", ["", "", ""])
    let (hvv, hi) := match Early.Head.why d h₁, Early.Head.check d h₁ with
      | none, true => ("accepted", ["", "", ""])
      | some (pass, sec, d), false => ("rejected", [pass, sec, d])
      | _, _ => ("DISAGREES", ["", "", ""])
    let h₂ := d.before h₁
    let (fv, fi) := match Early.Front.why f h₂, Early.Front.check f h₂ with
      | none, true => ("accepted", ["", "", ""])
      | some (pass, sec, d), false => ("rejected", [pass, sec, d])
      | _, _ => ("DISAGREES", ["", "", ""])
    { verdict := v, info := i, early := vs, counts := counts e,
      headVerdict := hvv, headInfo := hi, head := hv, headCounts := headCounts d,
      frontVerdict := fv, frontInfo := fi, front := Early.Front.verdicts f h₂, frontCounts := frontCounts f }

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

/-- A reason with the function name (before the first `: `) taken out. -/
def generic (d : String) : String :=
  match d.splitOn ": " with
  | _ :: rest@(_ :: _) => ": ".intercalate rest
  | _ => d

/-- The reason a step is unreadable, without the section, the pass and the function: what H could not read. -/
def unreadClass (reason : String) : String :=
  match reason.splitOn "unsupported instruction " with
  | [_, rest] => "unsupported instruction " ++ (rest.splitOn " ").headD ""
  | _ => (reason.splitOn ": ").getLast?.getD reason

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List Row := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{row.verdict}\t{"\t".intercalate row.info}\t{row.counts}\t{row.headVerdict}\t{"\t".intercalate row.headInfo}\t{row.headCounts}\t{row.frontVerdict}\t{"\t".intercalate row.frontInfo}\t{row.frontCounts}"
      rows := rows ++ [row]
    let readable := rows.filter (·.verdict != "reader error")
    IO.println s!"# {root}: {paths.size} sidecars, {readable.length} read, \
      {(rows.filter (·.verdict == "accepted")).length} accepted by Early.check (passes 12 to 16), \
      {(rows.filter (·.headVerdict == "accepted")).length} by Early.Head.check (passes 9 to 11), \
      {(rows.filter fun r => r.verdict == "accepted" && r.headVerdict == "accepted").length} by both"
    for (v, n) in countBy ((rows.filter (·.verdict ∉ ["accepted", "rejected"])).map (·.verdict)) do
      IO.println s!"#   {n} {v}"
    for (e, n) in countBy ((rows.filter (·.verdict == "reader error")).map (·.info.headD "")) do
      IO.println s!"#   reader error x{n}: {e}"
    for (name, i) in passNames.zip (List.range 5) do
      let refused := readable.filter fun r => (r.early.getD i none).isSome
      let changed := readable.filter fun r => r.counts.getD i 0 > 0
      IO.println s!"#   {name}: changed a function in {changed.length}, refused in {refused.length}"
      for (d, n) in countBy (refused.map fun r => generic ((r.early.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     x{n}: {d}"
    for (name, i) in headNames.zip (List.range 3) do
      let refused := readable.filter fun r => (r.head.getD i none).isSome
      let unread := refused.filter fun r => ((r.head.getD i none).map (·.2.1) |>.getD "x") == ""
      IO.println s!"#   {name}: accepted in {readable.length - refused.length}, refused in {refused.length - unread.length}, \
        unreadable step in {unread.length}"
      for (d, n) in countBy (unread.map fun r => unreadClass ((r.head.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     unreadable x{n}: {d}"
      for (d, n) in countBy ((refused.filter fun r => ((r.head.getD i none).map (·.2.1) |>.getD "") != "").map fun r =>
          generic ((r.head.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     refused x{n}: {d.take 100}"
    for (name, i) in frontNames.zip (List.range 8) do
      let refused := readable.filter fun r => (r.front.getD i none).isSome
      let unread := refused.filter fun r => ((r.front.getD i none).map (·.2.1) |>.getD "x") == ""
      let listed := readable.filter fun r => r.frontCounts.getD i 0 > 0
      let acceptedListing := listed.filter fun r => (r.front.getD i none).isNone
      IO.println s!"#   {name}: accepted in {readable.length - refused.length} (lists a function in {acceptedListing.length}), \
        refused in {refused.length - unread.length}, unreadable step in {unread.length}; lists a function in {listed.length}"
      for (d, n) in countBy (unread.map fun r => unreadClass ((r.front.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     unreadable x{n}: {d}"
      for (d, n) in countBy ((refused.filter fun r => ((r.front.getD i none).map (·.2.1) |>.getD "") != "").map fun r =>
          generic ((r.front.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     refused x{n}: {(d.take 100).toString}"
    -- `checkFrontEnd` ran (the reader asks it of a sidecar whose first eleven steps are all read)
    let unreadOf (v : Option (String × String × String)) : Bool := v.any (·.2.1 == "")
    let boundary := readable.filter fun r => !(r.front.any unreadOf || r.head.any unreadOf)
    IO.println s!"#   the front record's start checked (`checkFrontEnd`: every step of passes 1 to 11 read): {boundary.length} sidecars"
    let early7 := readable.filter fun r => (r.front.take 7).all (·.isNone)
    IO.println s!"#   passes 1 to 7 all empty: {early7.length} sidecars; passes 1 to 8 accepted (Early.Front.check): \
      {(rows.filter (·.frontVerdict == "accepted")).length}; all three records accepted: \
      {(rows.filter fun r => r.verdict == "accepted" && r.headVerdict == "accepted" && r.frontVerdict == "accepted").length}"
    let declChanged := readable.filter fun r => r.headCounts.getD 3 0 > 0
    IO.println s!"#   evm_legalize changed the declarations in {declChanged.length} sidecars \
      ({(readable.map fun r => r.headCounts.getD 3 0).foldl (· + ·) 0} sections)"
