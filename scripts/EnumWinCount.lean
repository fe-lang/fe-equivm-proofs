import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ObjLowerRead

/-!
# The enum tier of `obj_lower` on a corpus (`s3/enumtier`)

`lake lean scripts/EnumWinCount.lean -- --run scripts/EnumWinCount.lean ROOT…`: for each sidecar (`*.sidecar.json`) under each
`ROOT`, each section's `obj_lower` step (`sectionsOf`), checked by `ObjLower.reportSec` (`tableOk` on the declarations, and
`whyFn` on every function).  Prints one line per section that lowers an enum,
`path<TAB>section<TAB>enums<TAB>changed<TAB>accepted<TAB>refused<TAB>not read<TAB>verdict<TAB>first reason`,
where `verdict` is `ok` if every function of the section is accepted; then, per `ROOT`, the sections that lower an enum, how many are
accepted, the changed functions of them accepted, refused and not read, and the reasons of the refusals with a count.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ObjLower

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

def main (args : List String) : IO Unit := do
  for root in args do
    let paths ← sidecarsUnder root
    let mut unreadable := 0
    let mut secs := 0
    let mut enumSecs := 0
    let mut enumOk := 0
    let mut acc := 0
    let mut rej := 0
    let mut notReadN := 0
    let mut uRej := 0
    let mut reasons : List (String × Nat × String) := []
    let mut secReasons : List (String × Nat × String) := []
    for p in paths do
      let text ← IO.FS.readFile p
      match sectionsOf text with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok sections =>
        for st in sections do
          secs := secs + 1
          let r := reportSec st
          if r.lowered == 0 then continue
          enumSecs := enumSecs + 1
          acc := acc + r.accepted
          rej := rej + r.refused.length
          notReadN := notReadN + r.notRead.length
          uRej := uRej + r.uRefused.length
          let first := (r.declsErr.map id).getD ((r.refused.head?.map fun (n, w) => s!"{n}: {w}").getD
            ((r.uRefused.head?.map fun (n, w) => s!"{n}: {w}").getD ((r.notRead.head?.map fun (n, _, w) => s!"{n}: {w}").getD "")))
          IO.println s!"{p}\t{st.name}\t{r.lowered}\t{r.changed}\t{r.accepted}\t{r.refused.length}\t{r.notRead.length}\t{if r.ok then "ok" else "refused"}\t{(first.take 200).toString}"
          if r.ok then enumOk := enumOk + 1
          else secReasons := bump secReasons ((first.dropWhile (· != ':')).drop 2 |>.take 90 |>.toString) s!"{p} {st.name}"
          for (n, w) in r.refused ++ r.uRefused do
            reasons := bump reasons (w.take 90).toString s!"{p} {st.name} {n}"
          for (n, _, w) in r.notRead do
            reasons := bump reasons s!"not read: {(w.take 80).toString}" s!"{p} {st.name} {n}"
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {secs} sections; sections that lower an enum {enumSecs}, accepted {enumOk}"
    IO.println s!"#   changed functions of those sections: accepted {acc}, refused {rej}, unchanged refused {uRej}, not read {notReadN}"
    for (k, n, x) in reasons do
      IO.println s!"#   function refused: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in secReasons do
      IO.println s!"#   section refused first for: {n}\t{k}\t(e.g. {x})"
