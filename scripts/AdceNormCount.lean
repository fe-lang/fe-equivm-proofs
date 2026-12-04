import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.AdceNorm

/-!
# `AdceNorm` on the dead code passes of a corpus, by reason (`s3/adce3`)

`lake lean scripts/AdceNormCount.lean -- --run scripts/AdceNormCount.lean MODE [dump=refused] ROOT…`, `MODE`
`evm` or `mem`: for each sidecar (version 11) under each `ROOT`, and each section, every function a step of the
pass lists is a pair: its text before the step (the last text any earlier step of any pass gave it, a
function a pass added included, else its `lowered` text) and the step's `out`.  `evm` is the pass
`evm_legalize_adce` (the struct types those of the declarations at that point: `start_decls`, or the last
`decls` of an earlier pass); `mem` is the `mem_adce` steps of `mem_cleanup` (the struct types those of the
section's `source_ir`).

Each pair is run through two checks: the one the frame used before `AdceNorm` (`AdceH.whyFunc` when the
block list is the same, `AdceVia.whyFunc` when it is not) and `AdceNorm.whyFunc` (`Stage3.Place.AdceNorm`),
and `AdceNorm.checkFunc` is compared with its `whyFunc` (`DISAGREES`).  Prints a line per pair `AdceNorm`
refuses (`path`, section, function, reason), a line per pair the old check accepts and `AdceNorm` refuses
(`REGRESSION`), and per `ROOT`: the pairs, the accepted and refused by each, the sidecars with a refused
pair, and each distinct reason of `AdceNorm`'s (digits as `#`) with a count and one example.  With
`dump=refused`, the text of each refused pair.
-/

open Lean Fe.Sonatina Fe.Sonatina.H

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

def bucket (s : String) : String :=
  String.map (fun c => if c.isDigit then '#' else c) (s.take 130).toString

/-- A section's pairs of the pass: function, text before, text after; and the declarations text in force
    at the pass. -/
def adcePairs (pre : Json) (evm : Bool) :
    Except String (String × List (String × String × String)) := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut cur : List (String × String) := []
  for f in lowered do
    cur := cur ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  let mut decls := (pre.getObjValAs? String "start_decls").toOption.getD ""
  let mut out : List (String × String × String) := []
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let kind ← p.getObjValAs? String "kind"
    for a in (p.getObjValAs? (Array Json) "added").toOption.getD #[] do
      cur := cur ++ [(← a.getObjValAs? String "func", ← a.getObjValAs? String "text")]
    for r in (p.getObjValAs? (Array String) "removed").toOption.getD #[] do
      cur := cur.filter (·.1 != r)
    if let some d := (p.getObjValAs? String "decls").toOption then decls := d
    for st in ← p.getObjValAs? (Array Json) "steps" do
      let skind ← st.getObjValAs? String "kind"
      for fn in ← st.getObjValAs? (Array Json) "funcs" do
        let o ← fn.getObjVal? "out"
        let name ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        if (evm && kind == "evm_legalize_adce") || (!evm && kind == "mem_cleanup" && skind == "mem_adce") then
          out := out ++ [(name, (cur.lookup name).getD "", text)]
        cur := cur.map fun (n, t) => if n == name then (n, text) else (n, t)
    if evm && kind == "evm_legalize_adce" then break
  return (decls, out)

def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- The check the frame used before `AdceNorm`. -/
def whyOld (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if f.blocks.length == f'.blocks.length then Cfg.AdceH.whyFunc structs globals f f'
  else Stage3.Place.AdceVia.whyFunc structs globals f f'

def main (args : List String) : IO Unit := do
  let evm := args.head? == some "evm"
  let dump := args.any (· == "dump=refused")
  let roots := args.tail.filter (!·.startsWith "dump=")
  for root in roots do
    let paths ← sidecarsUnder root
    let mut pairs := 0
    let mut accOld := 0
    let mut accNew := 0
    let mut bad := 0
    let mut badSidecars := 0
    let mut regress := 0
    let mut disagree := 0
    let mut reasons : List (String × Nat × String) := []
    for p in paths do
      let text ← IO.FS.readFile p
      match (do
          let json ← Json.parse text
          let sections ← json.getObjValAs? (Array Json) "sections"
          let mut out : List (String × List (String × List Ty) × List HGlobal × List (String × String × String)) := []
          for s in sections do
            let name ← s.getObjValAs? String "name"
            let low ← s.getObjVal? "lowering"
            let module ← H.Parse.parseModule (← low.getObjValAs? String "source_ir")
            let (decls, prs) ← adcePairs (← low.getObjVal? "pre_machine_steps") evm
            let m ← if evm then H.Parse.parseModule decls else pure module
            out := out ++ [(name, m.structs, m.globals, prs)]
          return out : Except String _) with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"
      | .ok secs =>
        let mut badSidecar := false
        for (sec, structs, globals, prs) in secs do
          for (name, before, after) in prs do
            pairs := pairs + 1
            match readFunc before, readFunc after with
            | .ok f, .ok f' =>
              let old := whyOld structs globals f f'
              let new := Stage3.Place.AdceNorm.whyFunc structs globals f f'
              if Cfg.AdceNorm.checkFunc structs globals f f' != new.isNone then
                disagree := disagree + 1
                IO.println s!"DISAGREES\t{p}\t{sec}\t{name}"
              if old.isNone then accOld := accOld + 1
              match new with
              | none => accNew := accNew + 1
              | some w =>
                badSidecar := true
                bad := bad + 1
                if old.isNone then
                  regress := regress + 1
                  IO.println s!"REGRESSION\t{p}\t{sec}\t{name}\t{w}"
                IO.println s!"{p}\t{sec}\t{name}\t{w}"
                if dump then IO.println s!"=== {p} {sec} {name}\n--- before\n{before}\n--- after\n{after}"
                reasons := bump reasons (bucket w) s!"{p} {sec} {name}"
            | _, _ =>
              bad := bad + 1
              IO.println s!"{p}\t{sec}\t{name}\tnot read"
              reasons := bump reasons "not read" s!"{p} {sec} {name}"
        if badSidecar then badSidecars := badSidecars + 1
    IO.println s!"# {root}: {paths.size} sidecars, {pairs} pairs"
    IO.println s!"#   before (AdceH, AdceVia): accepted {accOld}, refused {pairs - accOld}"
    IO.println s!"#   AdceNorm: accepted {accNew}, refused {bad}; sidecars with a refused pair {badSidecars}; REGRESSION {regress}; DISAGREES {disagree}"
    for (k, n, x) in reasons do
      IO.println s!"#     refused: {n}\t{k}\t(e.g. {x})"
