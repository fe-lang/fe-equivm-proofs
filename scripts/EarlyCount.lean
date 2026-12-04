import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# The early passes 1 to 41 on a corpus

`lake lean scripts/EarlyCount.lean -- --run scripts/EarlyCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 12) under each `ROOT`, read the records (`S13.objectsOf`, which also checks that the
object the early record ends at is the one the memory legalization starts from) and run each of the five passes
after `evm_legalize` (the rounds of `evm_legalize_adce`, `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`,
the twenty-one passes of the aggregate cleanup, `post_validate_prune`) on its own (`Early.verdicts`), and the same for the passes
before (`Early.Head.verdicts`, `Early.Front.verdicts`).  Prints one line per sidecar,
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

/-- The functions each of the five groups of passes listed or dropped, in both sections: the rounds of `evm_legalize_adce`,
    `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`, the aggregate cleanup (the functions its passes list),
    `post_validate_prune`. -/
def counts (e : Early.Rec) : List Nat :=
  let lc (c : Pre.Changed) : Nat := c.init.length + c.runtime.length
  [(e.evmLegalizeAdce.map lc).foldl (· + ·) 0, lc e.evmLegalizeCfgCleanup, lc e.postEvmLegalizeCfgCleanup,
    (e.aggregateCleanup.map fun | .step c => (c.steps.map (lc ·.changed)).foldl (· + ·) 0 + c.dropped.init.length + c.dropped.runtime.length | .unread _ => 0).foldl (· + ·) 0,
    e.postValidatePrune.init.length + e.postValidatePrune.runtime.length]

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
  let lg (cs : List Group.Step) : Nat :=
    (cs.map fun | .step c => (c.steps.map fun s => s.changed.init.length + s.changed.runtime.length).foldl (· + ·) 0 + c.dropped.init.length + c.dropped.runtime.length | .unread _ => 0).foldl (· + ·) 0
  [lg f.constref, ld f.constData, lp f.objectCombine, lp f.objOutParam, lp f.objByvalAbi, lp f.objAbiElide,
    lp f.objLoadStore, ld f.objLower, dd f.constData, dd f.objLower]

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
      {(rows.filter (·.verdict == "accepted")).length} accepted by Early.check (places 16 to 40), \
      {(rows.filter (·.headVerdict == "accepted")).length} by Early.Head.check (places 13 to 15), \
      {(rows.filter fun r => r.verdict == "accepted" && r.headVerdict == "accepted").length} by both"
    for (v, n) in countBy ((rows.filter (·.verdict ∉ ["accepted", "rejected"])).map (·.verdict)) do
      IO.println s!"#   {n} {v}"
    for (e, n) in countBy ((rows.filter (·.verdict == "reader error")).map (·.info.headD "")) do
      IO.println s!"#   reader error x{n}: {e}"
    -- every refusal, by pass: the sidecars where the pass is refused (alone or not), its unreadable steps and the reasons
    let allRefusals (r : Row) : List (String × String × String) :=
      (r.early ++ r.head ++ r.front).filterMap id
    for name in countBy (readable.flatMap fun r => ((allRefusals r).map (·.1)).eraseDups) do
      let refused := readable.filter fun r => (allRefusals r).any (·.1 == name.1)
      let unread := refused.filter fun r => (allRefusals r).any fun x => x.1 == name.1 && x.2.1 == ""
      IO.println s!"#   {name.1}: refused in {refused.length} sidecars, of which an unreadable step in {unread.length}"
      for (d, n) in countBy ((readable.flatMap fun r => (allRefusals r).filter (·.1 == name.1)).map fun x =>
          if x.2.1 == "" then unreadClass x.2.2 else generic x.2.2) do
        IO.println s!"#     x{n}: {(d.take 100).toString}"
    -- `checkFrontEnd` ran (the reader asks it of a sidecar whose first eleven steps are all read)
    let unreadOf (v : Option (String × String × String)) : Bool := v.any (·.2.1 == "")
    let boundary := readable.filter fun r => !(r.front.any unreadOf || r.head.any unreadOf)
    IO.println s!"#   the front record's start checked (`checkFrontEnd`: every step of places 0 to 15 read): {boundary.length} sidecars"
    let early7 := readable.filter fun r => (r.front.take plObjLower).all (·.isNone)
    IO.println s!"#   passes 1 to 12 all empty (the first twelve of the front record: everything before `obj_lower`): {early7.length} sidecars; passes 1 to 13 accepted (Early.Front.check): \
      {(rows.filter (·.frontVerdict == "accepted")).length}; all three records accepted: \
      {(rows.filter fun r => r.verdict == "accepted" && r.headVerdict == "accepted" && r.frontVerdict == "accepted").length}"
    let declChanged := readable.filter fun r => r.headCounts.getD 3 0 > 0
    IO.println s!"#   evm_legalize changed the declarations in {declChanged.length} sidecars \
      ({(readable.map fun r => r.headCounts.getD 3 0).foldl (· + ·) 0} sections)"
