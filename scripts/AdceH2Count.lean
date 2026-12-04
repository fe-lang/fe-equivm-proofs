import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.AdceAlloc

/-!
# The dead code checks on `evm_legalize_adce`, by reason (`s3/adce2`)

`lake lean scripts/AdceH2Count.lean -- --run scripts/AdceH2Count.lean ROOT…`: for each sidecar
(version 11) under each `ROOT`, and each section, every function the pass `evm_legalize_adce` lists is a
pair: its text before the pass (the `out` of the last earlier pass that lists it, `added` and `removed`
followed, else its `lowered` text) and the pass's `out`; the struct types are those of the declarations
at the pass (`start_decls`, or the last `decls` before it).  Each pair is run through the check the
Slice 3c frame uses (`PairStep.checkUpdateWith adcePair`): `AdceH.whyFunc` when the block list is the
same, `AdceVia.whyFunc` when it is not.  Prints a line per refused pair (`path`, section, function, reason),
and per `ROOT`: the pairs, those accepted and refused, the sidecars with a refused pair, and each
distinct reason (digits as `#`) with a count and one example.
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
  String.map (fun c => if c.isDigit then '#' else c) (s.take 110).toString

/-- A section's pairs of the pass `evm_legalize_adce`: function, text before, text after; and the
    declarations in force at the pass. -/
def adcePairs (pre : Json) : Except String (String × List (String × String × String)) := do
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
      for fn in ← st.getObjValAs? (Array Json) "funcs" do
        let o ← fn.getObjVal? "out"
        let name ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        if kind == "evm_legalize_adce" then
          out := out ++ [(name, (cur.lookup name).getD "", text)]
        cur := cur.map fun (n, t) => if n == name then (n, text) else (n, t)
    if kind == "evm_legalize_adce" then break
  return (decls, out)

def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- The check of the frame: why the pair is refused, if it is. -/
def why (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if f.blocks.length == f'.blocks.length then Cfg.AdceH.whyFunc structs globals f f'
  else Stage3.Place.AdceVia.whyFunc structs globals f f'

/-- The check of `AdceAlloc`: the frame's, and dead `alloca`s. -/
def whyNew (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  Stage3.Place.AdceAlloc.whyFunc structs globals f f'

def isBranch : HTerm → Bool
  | .base (.br ..) | .base (.brTable ..) => true
  | _ => false

/-- The pass collapsed a branch: a block it removed ended in `br` or `br_table`, or one it kept does
    not any more. -/
def collapsed (f f' : HFunc) : Bool :=
  f.blocks.any fun b => match f'.blocks.find? (·.id == b.id) with
    | none => isBranch b.term
    | some b' => isBranch b.term && !isBranch b'.term

/-- A diagnostic, not a check: the statements and phis of every block are accepted (the removable
    ones, and dead `alloca`s, none named in the output), the terminators not looked at.  A refused
    pair for which this holds is refused for its terminators and block removals alone. -/
def bodiesOk (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let fresh := fun x => !f'.ids.contains x
  let rmS := fun s => (Cfg.AdceH.rmInst structs globals f.decls s || Cfg.AdceAlloc.allocOk structs s) &&
    s.dsts.all fun d => fresh d.1
  let rmP := fun φ => Cfg.AdceH.rmPhi structs f.decls φ && fresh φ.dst
  f.blocks.all fun b => match f'.blocks.find? (·.id == b.id) with
    | none => b.phis.all rmP && b.body.all rmS
    | some b' => Cfg.AdceH.mergeOk rmP b.phis b'.phis && Cfg.AdceH.mergeOk rmS b.body b'.body

def main (args : List String) : IO Unit := do
  let dump := (args.find? (·.startsWith "dump=")).map (·.drop 5 |>.toString)
  let roots := args.filter (!·.startsWith "dump=")
  for root in roots do
    let paths ← sidecarsUnder root
    let mut pairs := 0
    let mut acc := 0
    let mut rej := 0
    let mut badSidecars := 0
    let mut rej2 := 0
    let mut badSidecars2 := 0
    let mut coll := 0
    let mut coll2 := 0
    let mut bodies2 := 0
    let mut reasons : List (String × Nat × String) := []
    let mut reasons2 : List (String × Nat × String) := []
    for p in paths do
      let text ← IO.FS.readFile p
      match (do
          let json ← Json.parse text
          let sections ← json.getObjValAs? (Array Json) "sections"
          let mut out : List (String × List (String × List Ty) × List HGlobal × List (String × String × String)) := []
          for s in sections do
            let name ← s.getObjValAs? String "name"
            let low ← s.getObjVal? "lowering"
            let (decls, prs) ← adcePairs (← low.getObjVal? "pre_machine_steps")
            let m ← H.Parse.parseModule decls
            out := out ++ [(name, m.structs, m.globals, prs)]
          return out : Except String _) with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"
      | .ok secs =>
        let mut bad := false
        let mut bad2 := false
        for (sec, structs, globals, prs) in secs do
          for (name, before, after) in prs do
            pairs := pairs + 1
            if dump == some name then IO.println s!"=== {p} {sec} {name}\n--- before\n{before}\n--- after\n{after}"
            match readFunc before, readFunc after with
            | .ok f, .ok f' =>
              match why structs globals f f' with
              | none => acc := acc + 1
              | some w =>
                rej := rej + 1
                bad := true
                if collapsed f f' then coll := coll + 1
                reasons := bump reasons (bucket w) s!"{p} {sec} {name}"
              match whyNew structs globals f f' with
              | none => pure ()
              | some w =>
                rej2 := rej2 + 1
                bad2 := true
                if collapsed f f' then coll2 := coll2 + 1
                if bodiesOk structs globals f f' then bodies2 := bodies2 + 1
                IO.println s!"{p}\t{sec}\t{name}\t{w}"
                if dump == some "refused" then IO.println s!"=== {p} {sec} {name}\n--- before\n{before}\n--- after\n{after}"
                reasons2 := bump reasons2 (bucket w) s!"{p} {sec} {name}"
            | _, _ =>
              rej := rej + 1
              bad := true
              IO.println s!"{p}\t{sec}\t{name}\tnot read"
              reasons := bump reasons "not read" s!"{p} {sec} {name}"
        if bad then badSidecars := badSidecars + 1
        if bad2 then badSidecars2 := badSidecars2 + 1
    IO.println s!"# {root}: {paths.size} sidecars, {pairs} pairs"
    IO.println s!"#   the frame's check (AdceH, AdceVia): accepted {acc}, refused {rej} (of which a branch collapsed: {coll}); sidecars with a refused pair: {badSidecars}"
    for (k, n, x) in reasons do
      IO.println s!"#     refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   AdceAlloc (and the injection): accepted {pairs - rej2}, refused {rej2} (of which a branch collapsed: {coll2}; of which the statements and phis alone are accepted: {bodies2}); sidecars with a refused pair: {badSidecars2}"
    for (k, n, x) in reasons2 do
      IO.println s!"#     refused: {n}\t{k}\t(e.g. {x})"
