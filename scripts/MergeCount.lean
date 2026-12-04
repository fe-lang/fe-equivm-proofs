import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.AdceVia

/-!
# The checks of block merging, cutting and dead code with block removal on a corpus (`s3/merge`)

`lake lean scripts/MergeCount.lean -- --run scripts/MergeCount.lean MODE ROOT…`.

`MODE` `cfg`: for each sidecar (`*.sidecar.json`, version 11) under each `ROOT`, each section's
`pre_machine_steps` is read (`parsePreSteps`) and its early passes composed over `lowered`; for the passes
`evm_legalize_cfg_cleanup` and `post_evm_legalize_cfg_cleanup` each function a step lists is a pair, its
text before the pass (the one an earlier pass left it) against the step's.  The first is tested with
`Cfg.checkMergeH` (`Merge.whyFunc` gives the first reason for a refusal), the second with
`Cfg.checkTrimH`, the functions that never return being those of the section's module before the pass
that have no `return` terminator (`neverReturns`).  Per pass, and per `ROOT` and in total: the pairs, those
whose two texts are equal, those accepted that are not, those refused, those unreadable by
`H.Parse.parseSnapshot`, the blocks the accepted pairs remove, and each reason with its count.

`MODE` `adce-mem` or `adce-evm`: the `mem_adce` steps of `mem_cleanup`, or the pass `evm_legalize_adce`
(as `scripts/AdceHCount.lean` reads them, from the JSON); the pairs that remove blocks, which
`AdceH.checkFunc` does not take, are tested with `AdceVia.checkFunc` (dead code removed, then the empty
blocks removed: two hops through an inferred function), and counted by whether every removed block is a
lone `jump` (no phi, no statement) in the input.  Reasons come from `AdceVia.whyFunc`.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]

/-- The pairs of one pass. -/
structure Tally where
  pairs : Nat := 0
  same : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0
  unreadable : Nat := 0
  removed : Nat := 0
  reasons : List (String × Nat) := []

def Tally.sum (a b : Tally) : Tally where
  pairs := a.pairs + b.pairs
  same := a.same + b.same
  accepted := a.accepted + b.accepted
  rejected := a.rejected + b.rejected
  unreadable := a.unreadable + b.unreadable
  removed := a.removed + b.removed
  reasons := b.reasons.foldl (fun l (k, n) =>
    if l.any (·.1 == k) then l.map fun (a, m) => if a == k then (a, m + n) else (a, m) else l ++ [(k, n)]) a.reasons

def Tally.add (t : Tally) (ok : Bool) (why : Option String) (same : Bool) (removed : Nat) : Tally :=
  let t := { t with pairs := t.pairs + 1 }
  if same then { t with same := t.same + 1 }
  else if ok then { t with accepted := t.accepted + 1, removed := t.removed + removed }
  else { t with rejected := t.rejected + 1, reasons := bump t.reasons (why.getD "DISAGREES") }

def Tally.print (t : Tally) (what : String) : IO Unit := do
  IO.println s!"#   {what}: {t.pairs} pairs, {t.same} equal, {t.accepted} accepted (not equal), {t.rejected} rejected, \
    {t.unreadable} unreadable; blocks removed by the accepted: {t.removed}"
  for (r, n) in t.reasons do IO.println s!"#       {n} rejected: {r}"

/-! ## The two cleanup passes -/

def cfgKind : String := "evm_legalize_cfg_cleanup"
def postKind : String := "post_evm_legalize_cfg_cleanup"

abbrev Tallies := List (String × Tally)

def Tallies.empty : Tallies := [(cfgKind, {}), (postKind, {})]

def Tallies.sum (a b : Tallies) : Tallies := a.zip b |>.map fun ((k, x), (_, y)) => (k, x.sum y)

def Tallies.upd (ts : Tallies) (kind : String) (g : Tally → Tally) : Tallies :=
  List.map (fun (k, t) => if k == kind then (k, g t) else (k, t)) ts

/-- The tallies of one section. -/
def sectionTallies (preJ : Json) : Except String Tallies := do
  let pre ← parsePreSteps preJ
  let e := pre.early
  let mut cur : List (RawSnap × String) := e.lowered.map (·, "lowered")
  let mut decls := e.startDecls
  let mut ts := Tallies.empty
  for p in e.passes do
    if p.kind == cfgKind || p.kind == postKind then
      let nr : String → Bool :=
        if p.kind == postKind then
          match H.Parse.parseModule (decls ++ "\n" ++ "\n".intercalate (cur.map (·.1.text))) with
          | .ok m => Cfg.neverReturns m
          | .error _ => fun _ => false
        else fun _ => false
      for (_, outs) in p.steps do
        for o in outs do
          match cur.find? (·.1.name == o.name) with
          | none => ts := ts.upd p.kind fun t => { t with unreadable := t.unreadable + 1 }
          | some (b, _) =>
            match (b.read "before" : Except String HFunc), (o.read "after" : Except String HFunc) with
            | .ok f, .ok f' =>
              let removed := f.blocks.length - f'.blocks.length
              if p.kind == cfgKind then
                ts := ts.upd p.kind fun t => t.add (Cfg.checkMergeH f f') ((Merge.whyFunc f f').map (·.1))
                  (decide (f' = f)) removed
              else
                ts := ts.upd p.kind fun t => t.add (Cfg.checkTrimH nr f f') ((Trim.whyFunc nr f f').map (·.1))
                  (decide (f' = f)) removed
            | _, _ => ts := ts.upd p.kind fun t => { t with unreadable := t.unreadable + 1 }
    cur ← applyEarly p cur
    if let some d := p.decls then decls := d
  return ts

def sidecarTallies (text : String) : Except String Tallies := do
  let json ← Json.parse text
  (← json.getObjValAs? (Array Json) "sections").toList.foldlM (init := Tallies.empty) fun ts sec =>
    return ts.sum (← sectionTallies (← (← sec.getObjVal? "lowering").getObjVal? "pre_machine_steps"))

def Tallies.print (ts : Tallies) (what : String) : IO Unit := do
  IO.println s!"# {what}"
  for (k, t) in ts do t.print k

def cfgMain (roots : List String) : IO Unit := do
  let mut all := Tallies.empty
  for root in roots do
    let mut t := Tallies.empty
    for p in ← sidecarsUnder root do
      match sidecarTallies (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\treader error\t{e}"
      | .ok ts =>
        t := t.sum ts
        for (k, x) in ts do
          if x.rejected > 0 then IO.println s!"{p}\t{k}\t{x.rejected} rejected of {x.pairs}"
    t.print root
    all := all.sum t
  if roots.length > 1 then all.print "total"

/-! ## Dead code elimination that removes blocks -/

/-- A section's pairs of the pass `target` (`mem_adce` steps of `mem_cleanup`, or the pass
    `evm_legalize_adce`): function, text before, text after; and the declarations in force. -/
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

def adceMain (evm : Bool) (roots : List String) : IO Unit := do
  let mut all : List (String × Tally) := [("all lone jumps", {}), ("other", {})]
  for root in roots do
    let mut t : List (String × Tally) := [("all lone jumps", {}), ("other", {})]
    let mut sameIds := 0
    let mut pairs := 0
    for p in ← sidecarsUnder root do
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
        for (sec, structs, globals, prs) in secs do
          for (name, before, after) in prs do
            pairs := pairs + 1
            match readFunc before, readFunc after with
            | .ok f, .ok f' =>
              if f.blocks.map (·.id) == f'.blocks.map (·.id) then sameIds := sameIds + 1
              else
                let rm := f.blocks.filter fun b => !(f'.blocks.any (·.id == b.id))
                let lone := rm.all fun b => b.phis.isEmpty && b.body.isEmpty
                let cls := if lone then "all lone jumps" else "other"
                let ok := Cfg.AdceVia.checkFunc structs globals f f'
                let why := Stage3.Place.AdceVia.whyFunc structs globals f f'
                let w := why.map (fun s => (s.take 90).toString)
                if ok != why.isNone then IO.println s!"{p}\t{sec}\t{name}\tDISAGREES"
                unless ok do IO.println s!"{p}\t{sec}\t{name}\t{cls}\t{why.getD ""}"
                t := t.map fun (k, x) => if k == cls then (k, x.add ok w false rm.length) else (k, x)
            | _, _ =>
              t := t.map fun (k, x) => if k == "other" then (k, { x with unreadable := x.unreadable + 1 }) else (k, x)
    IO.println s!"# {root}: {pairs} function steps, {sameIds} with the same block ids (`AdceH.checkFunc`'s), the rest remove blocks:"
    for (k, x) in t do x.print s!"removed blocks: {k}"
    all := all.zip t |>.map fun ((k, x), (_, y)) => (k, x.sum y)
  if roots.length > 1 then
    IO.println "# total"
    for (k, x) in all do x.print s!"removed blocks: {k}"

def main (args : List String) : IO Unit :=
  match args with
  | "cfg" :: roots => cfgMain roots
  | "adce-mem" :: roots => adceMain false roots
  | "adce-evm" :: roots => adceMain true roots
  | _ => IO.println "usage: MergeCount (cfg | adce-mem | adce-evm) ROOT…"
