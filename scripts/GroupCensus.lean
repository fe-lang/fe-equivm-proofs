import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Stage3.Steps.AdceAlloc
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.AdceHUpdate
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Stage3.Steps.Tunnel
import Fe.Sonatina.Stage3.Steps.Trim
import Fe.Sonatina.Stage3.Steps.FoldConst
import Fe.Sonatina.Stage3.Steps.Prune

/-!
# The census of the function steps of the 71 passes, and what the existing checkers accept as they are

`lake lean scripts/GroupCensus.lean -- --run scripts/GroupCensus.lean [--standin] ROOT…`: for each sidecar (`*.sidecar.json`,
version 12) under each `ROOT` and each section, every function step of the first 66 passes (the groups and every other pass
before the last five), as `(pass, step kind, function)`, with the text of the function before the step (the output of the
last step that listed it, else the text before the pass) and the step's `out`.  Both texts are read as H functions
(`RawSnap.read`) and each existing step checker is tried on the pair, as it stands, on a section that holds the output
function alone (the checkers read the function by name, and `structs` of the declarations before the pass):

    N `AdceNorm`, L `AdceAlloc`, V `AdceVia`, H `AdceH`, T `Tunnel`, M `Merge`, R `Trim`, F `FoldConst.checkFunc`, P `Prune`

`P` is for the functions a pass dropped (`removed`): accepted when none has the name of a function the pass leaves.
`--standin` replaces each word terminal (`evm_return_word w`, `evm_revert_bare_word w`) by `evm_return w w` or
`evm_revert w w` in the whole text first, so that H can read it: the checkers that look at uses (the dead code ones) decide as if
the terminal used `w`.  Prints one line per function step, tab separated:

    path, section, place, pass, step kind, function, status, same, bits

`status` is `ok`, or `unread: <reason>` (a text H cannot read), `same` is `1` when the two texts are equal and `bits` has one
`1`/`0` per checker in the order `N L V H T M R F P` (`-` for the ones that do not apply).  A sidecar the reader refuses
prints `# path: error`.  `w` in the path column's suffix marks a sidecar with a word terminal (`:w`).
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- `text` with each word terminal replaced by a terminal H reads that uses the same operand. -/
def standIn (text : String) : String :=
  let one (marker repl : String) (t : String) : String :=
    match t.splitOn marker with
    | [] => t
    | first :: rest =>
      first ++ String.join (rest.map fun piece =>
        let op := piece.takeWhile (· != ';')
        let tail := piece.drop op.length
        s!"{repl} {op} {op}{tail}")
  one "evm_revert_bare_word " "evm_revert" (one "evm_return_word " "evm_return" text)

/-- A section that holds the function `f` alone, with the struct types `ds`. -/
def mini (ds : Early.Head.Decls) (f : HFunc) : HSection :=
  { module := { structs := ds.structs, funcs := [f], fixedLimit := ds.fixedLimit, globals := ds.globals },
    entry := f.name, symbols := [] }

/-- The bits of the checkers on the pair `f → f'`. -/
def bitsOf (ds : Early.Head.Decls) (f f' : HFunc) : String :=
  let h : H.Object := ⟨mini ds f', mini ds f'⟩
  let b (x : Bool) : String := if x then "1" else "0"
  b (AdceNorm.checkUpdate h [f] []) ++ b (AdceAlloc.checkUpdate h [f] []) ++ b (AdceVia.checkUpdate h [f] []) ++
    b (Cfg.AdceH.checkUpdate h [f] []) ++ b (Tunnel.checkUpdate h [f] []) ++ b (Merge.checkUpdate h [f] []) ++
    b (Trim.checkUpdate h [f] []) ++ b (FoldConst.checkFunc ds.structs ds.globals f f') ++ "-"

def censusSection (path sec : String) (w : Bool) (pre : PreSteps) : Except String (Array String) := do
  let ps := pre.early.passes
  let startDecls := pre.early.startDecls
  let table := ((parseDeclsText startDecls).toOption.map (·.structs)).getD []
  let mut cur := pre.early.lowered.map (·, "lowered")
  let mut lines : Array String := #[]
  let tag := if w then ":w" else ""
  for (p, k) in ps.zipIdx do
    let lastDecls := ((ps.take k).filterMap (·.decls)).getLast?.getD startDecls
    let ds := (parseDeclsText lastDecls).toOption.getD ⟨[], none, []⟩
    let tbl := if k ≤ plObjLower then table else []
    let mut step := cur
    for (sk, outs) in p.steps do
      for o in outs do
        let line (status same bits : String) : String :=
          s!"{path}{tag}\t{sec}\t{k}\t{p.kind}\t{sk}\t{o.name}\t{status}\t{same}\t{bits}"
        match step.find? (·.1.name == o.name) with
        | none => lines := lines.push (line "unread: no text before" "0" "---------")
        | some (b, _) =>
          match b.read "before" tbl, o.read "after" tbl with
          | .ok f, .ok f' =>
            lines := lines.push (line "ok" (if decide (f = f') then "1" else "0") (bitsOf ds f f'))
          | .error e, _ | _, .error e => lines := lines.push (line s!"unread: {(e.take 80).toString}" "0" "---------")
      step := step.map fun (g, wh) => match outs.find? (·.name == g.name) with
        | some o => (o, s!"pass {p.kind}, step {sk}")
        | none => (g, wh)
    let next ← applyEarly p cur
    -- the functions the pass dropped: accepted when none has the name of a function the pass leaves
    unless p.removed.isEmpty do
      let after : List HFunc := next.map fun (s, _) => { name := s.name, params := [], rets := [], blocks := [] }
      let S : HSection := { module := { structs := ds.structs, funcs := after, fixedLimit := ds.fixedLimit, globals := ds.globals },
                            entry := "", symbols := [] }
      let dropped : List HFunc := p.removed.map fun n => { name := n, params := [], rets := [], blocks := [] }
      let ok := Prune.checkUpdate ⟨S, S⟩ ⟨dropped, []⟩
      for n in p.removed do
        lines := lines.push s!"{path}{tag}\t{sec}\t{k}\t{p.kind}\t<removed>\t{n}\tok\t0\t--------{if ok then "1" else "0"}"
    cur := next
  return lines

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (args : List String) : IO Unit := do
  let (standin, roots) := match args with
    | "--standin" :: rest => (true, rest)
    | rest => (false, rest)
  for root in roots do
    for p in ← sidecarsUnder root do
      let text ← IO.FS.readFile p
      let w := ["evm_return_word", "evm_revert_bare_word"].any fun m => (text.splitOn m).length > 1
      let text := if standin then standIn text else text
      let res : Except String (Array String) := do
        let json ← Json.parse text
        let sections ← json.getObjValAs? (Array Json) "sections"
        let mut out : Array String := #[]
        for s in sections do
          let name ← s.getObjValAs? String "name"
          let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
          out := out ++ (← censusSection p.toString name w pre)
        return out
      match res with
      | .ok lines => for l in lines do IO.println l
      | .error e => IO.println s!"# {p}: {(e.take 200).toString}"
