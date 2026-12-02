import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Tunnel

/-!
# `Cfg.checkTunnelH` on the pairs of a corpus (`s3/cfgsteps`)

`lake lean scripts/TunnelCount.lean -- --run scripts/TunnelCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 9 or 10) under each `ROOT`, each section's `pre_machine_steps` is walked
(`lowered`, then the passes `legalize_edge_split`, `mem_legalize` and `mem_cleanup` in order, the shapes
of their snapshots checked by `parseRawSnap`, their texts read by `RawSnap.read`), and the function
pairs are tested with `Cfg.checkTunnelH`:

- per step kind of `mem_cleanup` (`dead_slots`, `mem_adce`, `mem_cfg_cleanup`): each function a step
  lists, its text before the step (the nearest earlier snapshot of it) against its text in the step;
- the composite step: each function `mem_legalize` or a step of `mem_cleanup` lists, its text after
  `legalize_edge_split` against its text after the last step of `mem_cleanup`.

For each kind of pair: the pairs, those whose two texts are equal, those the check accepts that are not
equal, those it rejects, among the pairs whose output has fewer blocks than the input how many it
accepts, and the first reason `Tunnel.whyFunc` gives for each rejection (categories).  Then, per
`ROOT` and in total, the same sums.  A sidecar with an accepted pair that is not equal is listed, with the
counts of its sections' pairs.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The pairs of one kind. -/
structure Tally where
  pairs : Nat := 0
  same : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0
  shrunk : Nat := 0
  shrunkAccepted : Nat := 0
  unreadable : Nat := 0
  reasons : List (String × Nat) := []

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]

def Tally.add (t : Tally) (f f' : HFunc) : Tally :=
  let shrunk := f'.blocks.length < f.blocks.length
  let t := { t with pairs := t.pairs + 1, shrunk := t.shrunk + if shrunk then 1 else 0 }
  if decide (f' = f) then { t with same := t.same + 1 }
  else if Cfg.checkTunnelH f f' then
    { t with accepted := t.accepted + 1, shrunkAccepted := t.shrunkAccepted + if shrunk then 1 else 0 }
  else
    { t with rejected := t.rejected + 1,
             reasons := bump t.reasons ((Tunnel.whyFunc f f').map (·.1) |>.getD "DISAGREES") }

def Tally.sum (a b : Tally) : Tally where
  pairs := a.pairs + b.pairs
  same := a.same + b.same
  accepted := a.accepted + b.accepted
  rejected := a.rejected + b.rejected
  shrunk := a.shrunk + b.shrunk
  shrunkAccepted := a.shrunkAccepted + b.shrunkAccepted
  unreadable := a.unreadable + b.unreadable
  reasons := b.reasons.foldl (fun l (k, n) =>
    if l.any (·.1 == k) then l.map fun (a, m) => if a == k then (a, m + n) else (a, m) else l ++ [(k, n)]) a.reasons

/-- The kinds of pair, in the order they are printed. -/
def kinds : List String := ["dead_slots", "mem_adce", "mem_cfg_cleanup", "composite"]

abbrev Tallies := List (String × Tally)

def Tallies.empty : Tallies := kinds.map (·, {})

def Tallies.sum (a b : Tallies) : Tallies := a.zip b |>.map fun ((k, x), (_, y)) => (k, x.sum y)

def Tallies.add (ts : Tallies) (kind : String) (f f' : HFunc) : Tallies :=
  ts.map fun (k, t) => if k == kind then (k, t.add f f') else (k, t)

def Tallies.unreadable (ts : Tallies) (kind : String) : Tallies :=
  ts.map fun (k, t) => if k == kind then (k, { t with unreadable := t.unreadable + 1 }) else (k, t)

/-- The snapshots of a pass: its steps, each as its kind and its snapshots. -/
def passSnaps (pass : Json) : Except String (List (String × List RawSnap)) := do
  (← pass.getObjValAs? (Array Json) "steps").toList.mapM fun st => do
    let k ← st.getObjValAs? String "kind"
    let outs ← (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
      parseRawSnap "snapshot" (← fs.getObjVal? "out")
    return (k, outs)

/-- The tallies of one section: each step of `mem_cleanup` and the composite step. -/
def sectionTallies (sec : Json) : Except String Tallies := do
  let pre ← (← sec.getObjVal? "lowering").getObjVal? "pre_machine_steps"
  let lowered ← (← pre.getObjValAs? (Array Json) "lowered").toList.mapM (parseRawSnap "lowered")
  let passes := (← pre.getObjValAs? (Array Json) "passes").toList
  let some les := passes[0]? | throw "no passes"
  let some ml := passes[1]? | throw "no passes"
  let some mc := passes[2]? | throw "no passes"
  let (les, ml, mc) := (← passSnaps les, ← passSnaps ml, ← passSnaps mc)
  let upd (cur : List RawSnap) (o : RawSnap) : List RawSnap := cur.map fun g => if g.name == o.name then o else g
  let afterLes := les.flatMap (·.2) |>.foldl upd lowered
  let mut cur := afterLes
  for (_, outs) in ml do cur := outs.foldl upd cur
  let mut ts := Tallies.empty
  for (k, outs) in mc do
    for o in outs do
      match cur.find? (·.name == o.name) with
      | none => ts := ts.unreadable k
      | some b =>
        match (b.read "before" : Except String HFunc), (o.read "after" : Except String HFunc) with
        | .ok f, .ok f' => ts := ts.add k f f'
        | _, _ => ts := ts.unreadable k
      cur := upd cur o
  let listed := (ml ++ mc).flatMap (·.2.map (·.name))
  for g in cur do
    if listed.contains g.name then
      let before : Except String HFunc := match afterLes.find? (·.name == g.name) with
        | some b => b.read "before"
        | none => .error "no text after legalize_edge_split"
      match before, (g.read "after" : Except String HFunc) with
      | .ok f, .ok f' => ts := ts.add "composite" f f'
      | _, _ => ts := ts.unreadable "composite"
  return ts

def sidecarTallies (text : String) : Except String Tallies := do
  let json ← Json.parse text
  (← json.getObjValAs? (Array Json) "sections").toList.foldlM (init := Tallies.empty) fun ts sec =>
    return ts.sum (← sectionTallies sec)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def Tallies.print (ts : Tallies) (what : String) : IO Unit := do
  IO.println s!"# {what}"
  for (k, t) in ts do
    IO.println s!"#   {k}: {t.pairs} pairs, {t.same} equal, {t.accepted} accepted (not equal), {t.rejected} rejected, \
      {t.unreadable} unreadable; output has fewer blocks: {t.shrunk}, of them accepted {t.shrunkAccepted}"
    for (r, n) in t.reasons do IO.println s!"#       {n} rejected: {r}"

def main (roots : List String) : IO Unit := do
  let mut all := Tallies.empty
  for root in roots do
    let mut t := Tallies.empty
    for p in ← sidecarsUnder root do
      match sidecarTallies (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\treader error\t{e}"
      | .ok ts =>
        t := t.sum ts
        if ts.any fun (_, x) => x.accepted > 0 then
          IO.println s!"{p}\t{" ".intercalate (ts.map fun (k, x) => s!"{k} {x.accepted}/{x.pairs - x.same}")}"
    t.print root
    all := all.sum t
  if roots.length > 1 then all.print "total"
