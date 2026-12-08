import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.HopDecide
import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The check of `jump_thread` and `loop_rotate` on the corpus (`s4/passes/DESIGN-CFG.md` §0.4, M1 and M3)

`lake lean scripts/HopCount.lean -- --run scripts/HopCount.lean MODE …`

Mode `sidecars ROOT…`: for each sidecar (`*.sidecar.json`, version 15) under each `ROOT`, the record of the module optimizer
(`ModRead.recordOf`) and the objects after each pass (from the object `ir` denotes back, as `scripts/ModPassTable.lean`); for each
pass `jump_thread` or `loop_rotate`, each function step against the function of its name in the object after the step: one line
`step<TAB>path<TAB>pass<TAB>app<TAB>func<TAB>v1<TAB>imm<TAB>hPre<TAB>reason` (as below), a line `unread<TAB>path<TAB>pass<TAB>app<TAB>reason`
for a pass the reader could not read, `error<TAB>path<TAB>reason` for a sidecar whose record cannot be read, and per pass and
application the counts, and the contracts all of whose steps of the pass are accepted.

Mode `funcs ROOT…`: for each sidecar, the replay of the record (`ModRead.applyPass`, pass by pass) and, for every function a
module step lists, its text as it stood before the step and after it, read by H's reader (`ModRead.funcOf`) and checked by
`hPre`: one line `bad<TAB>path<TAB>pass<TAB>func<TAB>before|after<TAB>parse|hPre<TAB>reason` per failure, and per pass kind the
texts, those that do not parse and those that fail `hPre`, with the reasons and their counts.

Mode `jsonl FILE`:

`FILE` holds one JSON object per function step of the two passes: `contract`, `pass`, `app` (the application of the pass),
`func`, the function's text `before` and `after` the step, and the module's `header` (its declarations), so that each text
parses alone (`H.Parse.parseModule`).  For each step, one line: `step<TAB>contract<TAB>pass<TAB>app<TAB>func<TAB>v1<TAB>imm<TAB>hPre<TAB>reason`,
`v1` the verdict of `Cfg.Hop.checkFunc HopDecide.hopKb` (the branch decisions of tip T4), `imm` that of `checkFunc immKb`
(immediates only, tip T3), `hPre` whether `hPre` holds of the function before the step, and the reason `whyFunc` gives for a
refusal of `v1`.  Then the counts per pass and application, and the reasons with their counts.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]

def readFn (header text name : String) : Except String HFunc := do
  let m ← H.Parse.parseModule (header ++ text)
  match m.funcs.find? (·.name == name) with
  | some f => pure f
  | none => throw s!"no function {name}"

/-- The reason with its numbers and names blanked, for counting. -/
def shape (r : String) : String :=
  String.ofList ((r.toList.foldl (fun (acc : List Char × Bool) c =>
    if c.isDigit then (if acc.2 then acc else ('#' :: acc.1, true)) else (c :: acc.1, false)) ([], false)).1.reverse)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def symbolsOf (json : Json) : Except String (List (String × Nat × Nat) × List (String × Nat × Nat)) := do
  let (_, sections) ← Parse.sidecarSections json
  let tableOf (name : String) : Except String (List (String × Nat × Nat)) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name) | throw s!"no section {name}"
    Parse.parseSymbols s
  return (← tableOf "init", ← tableOf "runtime")

/-- Each pass with the object after it, from the object `h` after the last. -/
def passesAfter (mo : ModOpt.Rec) (h : H.Object) : List (ModOpt.Pass × H.Object) :=
  (mo.foldr (fun p (acc : H.Object × List (ModOpt.Pass × H.Object)) =>
    (p.step.apply Group.Changed.before acc.1, (p, acc.1) :: acc.2)) (h, [])).2

def tsv (s : String) : String := s.replace "\t" " " |>.replace "\n" " "

def main (args : List String) : IO UInt32 := do
  match args with
  | "sidecars" :: roots =>
    let out ← IO.getStdout
    let mut counts : List (String × Nat) := []
    let mut reasons : List (String × Nat) := []
    for root in roots do
      for path in ← sidecarsUnder root do
        let text ← IO.FS.readFile path
        let r : Except String (ModOpt.Rec × H.Object) := do
          let (_, mo) ← ModRead.recordOf text
          let M ← Select.moduleOf text
          let (si, sr) ← symbolsOf (← Json.parse text)
          return (mo, ModOpt.objOf M si sr)
        match r with
        | .error e => IO.println s!"error\t{path}\t{tsv e}"
        | .ok (mo, h) =>
          let mut apps : List (String × Nat) := []
          let mut allOk : List (String × Bool) := []
          for (p, hp) in passesAfter mo h do
            unless p.name == "jump_thread" || p.name == "loop_rotate" do continue
            apps := bump apps p.name
            let app := (apps.lookup p.name).getD 0
            let key := s!"{p.name}\tapp{app}"
            match p.step with
            | .unread r =>
              IO.println s!"unread\t{path}\t{p.name}\t{app}\t{tsv r}"
              counts := bump counts s!"{key}\tunread passes"
              allOk := (p.name, false) :: allOk
            | .step c =>
              let hDropped := c.dropped.before hp
              for (sub, j) in c.steps.zipIdx do
                let hStep := Group.subsBefore (c.steps.drop (j + 1)) hDropped
                for f in sub.changed.runtime do
                  counts := bump counts s!"{key}\tsteps"
                  match hStep.runtime.module.func? f.name with
                  | none =>
                    IO.println s!"step\t{path}\t{p.name}\t{app}\t{f.name}\tfalse\tfalse\t{hPre f}\tnot in the object after the step"
                    allOk := (p.name, false) :: allOk
                  | some f' =>
                    let same := decide (f' = f)
                    let v1 := same || checkFunc HopDecide.hopKb f f'
                    let imm := same || checkFunc immKb f f'
                    let pre := hPre f
                    let why := if v1 then "" else (whyFunc HopDecide.hopKb f f').getD "refused"
                    IO.println s!"step\t{path}\t{p.name}\t{app}\t{f.name}\t{v1}\t{imm}\t{pre}\t{tsv why}"
                    out.flush
                    if v1 then counts := bump counts s!"{key}\tv1" else allOk := (p.name, false) :: allOk
                    if imm then counts := bump counts s!"{key}\timm"
                    if pre then counts := bump counts s!"{key}\thPre"
                    if !v1 then reasons := bump reasons s!"{p.name}\t{shape why}"
          for k in ["jump_thread", "loop_rotate"] do
            if apps.lookup k |>.isSome then
              counts := bump counts s!"{k}\tcontracts with the pass"
              unless allOk.any (· == (k, false)) do counts := bump counts s!"{k}\tcontracts all accepted"
    for (k, n) in counts do IO.println s!"count\t{k}\t{n}"
    for (k, n) in reasons do IO.println s!"reason\t{k}\t{n}"
    return 0
  | ["probe", root, outdir, which] =>
    -- one scratch file per function step of the pass `which`: the pair as terms, and the check decided by the kernel
    let mut n := 0
    for path in ← sidecarsUnder root do
      let text ← IO.FS.readFile path
      let some (mo, h) := (do
          let (_, mo) ← ModRead.recordOf text
          let M ← Select.moduleOf text
          let (si, sr) ← symbolsOf (← Json.parse text)
          return (mo, ModOpt.objOf M si sr) : Except String (ModOpt.Rec × H.Object)).toOption | continue
      for (p, hp) in passesAfter mo h do
        unless p.name == which do continue
        let .step c := p.step | continue
        let hDropped := c.dropped.before hp
        for (sub, j) in c.steps.zipIdx do
          let hStep := Group.subsBefore (c.steps.drop (j + 1)) hDropped
          for f in sub.changed.runtime do
            let some f' := hStep.runtime.module.func? f.name | continue
            if decide (f' = f) then continue
            n := n + 1
            let file := s!"{outdir}/P{n}.lean"
            IO.FS.writeFile file s!"import Fe.Sonatina.Stage3.Steps.HopDecide\n\n-- {path} {p.name} %{f.name}: {f.blocks.length} blocks before, {f'.blocks.length} after\n\nset_option maxRecDepth 1000000\n\nopen Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place\n\ndef f : HFunc :=\n{repr f}\n\ndef f' : HFunc :=\n{repr f'}\n\ntheorem probe : checkFunc HopDecide.hopKb f f' = true := by decide +kernel\n"
            IO.println s!"{file}\t{path}\t{p.name}\t{f.name}\t{f.blocks.length}\t{f'.blocks.length}"
            -- the inference alone, and the check of the inferred witness given as a constant
            let hdr := s!"import Fe.Sonatina.Stage3.Steps.HopDecide\n\nset_option maxRecDepth 1000000\n\nopen Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place\n\ndef f : HFunc :=\n{repr f}\n\ndef f' : HFunc :=\n{repr f'}\n\n"
            IO.FS.writeFile s!"{outdir}/I{n}.lean" (hdr ++ "theorem probe : (infer HopDecide.hopKb f f').isSome = true := by decide +kernel\n")
            match infer HopDecide.hopKb f f' with
            | some W =>
              IO.FS.writeFile s!"{outdir}/C{n}.lean" (hdr ++ s!"def W : Witness :=\n{repr W}\n\ntheorem probe : checkPair HopDecide.hopKb f f' W = true := by decide +kernel\n")
            | none => pure ()
    return 0
  | ["probejsonl", path, outdir, contract, func, app] =>
    -- the same, from a JSONL file of steps
    let mut n := 0
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      let get (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
      unless get "contract" == contract && get "func" == func && s!"{(j.getObjValAs? Nat "app").toOption.getD 0}" == app do continue
      let f ← IO.ofExcept (readFn (get "header") (get "before") func)
      let f' ← IO.ofExcept (readFn (get "header") (get "after") func)
      n := n + 1
      let file := s!"{outdir}/Q{n}.lean"
      IO.FS.writeFile file s!"import Fe.Sonatina.Stage3.Steps.HopDecide\n\n-- {contract} {get "pass"} {app} %{func}: {f.blocks.length} blocks before, {f'.blocks.length} after\n\nset_option maxRecDepth 1000000\n\nopen Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place\n\ndef f : HFunc :=\n{repr f}\n\ndef f' : HFunc :=\n{repr f'}\n\ntheorem probe : checkFunc HopDecide.hopKb f f' = true := by decide +kernel\n"
      IO.println s!"{file}\t{contract}\t{func}\t{f.blocks.length}\t{f'.blocks.length}"
      let hdr := s!"import Fe.Sonatina.Stage3.Steps.HopDecide\n\nset_option maxRecDepth 1000000\n\nopen Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place\n\ndef f : HFunc :=\n{repr f}\n\ndef f' : HFunc :=\n{repr f'}\n\n"
      IO.FS.writeFile s!"{outdir}/QI{n}.lean" (hdr ++ "theorem probe : (infer HopDecide.hopKb f f').isSome = true := by decide +kernel\n")
      match infer HopDecide.hopKb f f' with
      | some W =>
        IO.FS.writeFile s!"{outdir}/QC{n}.lean" (hdr ++ s!"def W : Witness :=\n{repr W}\n\ntheorem probe : checkPair HopDecide.hopKb f f' W = true := by decide +kernel\n")
      | none => pure ()
    return 0
  | "funcs" :: roots =>
    let mut counts : List (String × Nat) := []
    let mut reasons : List (String × Nat) := []
    for root in roots do
      for path in ← sidecarsUnder root do
        let text ← IO.FS.readFile path
        let r : Except String (List (String × List (String × String × String) × List (String × List Ty) ×
            List (String × List Ty))) := do
          let json ← Json.parse text
          let ms ← json.getObjVal? "module_steps"
          let passes ← (← ms.getObjValAs? (Array Json) "passes").toList.mapM ModRead.readPass
          let start ← ModText.ModuleText.parse (← json.getObjValAs? String "ir_unoptimized")
          let mut st : ModRead.State := { decls := start.decls, funcs := start.funcs }
          let mut rows := []
          for (p, n) in passes.zipIdx do
            let (st', info) ← ModRead.applyPass n p st
            let tableAfter := (← S13.parseDeclsText st'.decls).structs
            -- each listed function: before its step, and after it (its text before the next step that lists it, else the
            -- pass's end)
            let listed := info.steps.flatMap (·.2)
            let pairs := listed.zipIdx.map fun ((f, before, _), i) =>
              let after := match (listed.drop (i + 1)).find? (·.1 == f) with
                | some (_, b, _) => b
                | none => ((st'.funcs.find? (·.1 == f)).map (·.2)).getD ""
              (f, before, after)
            rows := (p.kind, pairs, info.table, tableAfter) :: rows
            st := st'
          return rows.reverse
        match r with
        | .error e => IO.println s!"error\t{path}\t{tsv e}"
        | .ok rows =>
          for (kind, pairs, tb, ta) in rows do
            for (f, before, after) in pairs do
              for (which, t, table) in [("before", before, tb), ("after", after, ta)] do
                counts := bump counts s!"{kind}\ttexts"
                match ModRead.funcOf table f t with
                | .error e =>
                  IO.println s!"bad\t{path}\t{kind}\t{f}\t{which}\tparse\t{tsv e}"
                  counts := bump counts s!"{kind}\tparse failures"
                  reasons := bump reasons s!"{kind}\tparse\t{shape e}"
                | .ok fn =>
                  if !hPre fn then
                    let w := (hWhy fn).map (fun (a, b) => s!"{a}: {b}") |>.getD "hPre"
                    IO.println s!"bad\t{path}\t{kind}\t{f}\t{which}\thPre\t{tsv w}"
                    counts := bump counts s!"{kind}\thPre failures"
                    reasons := bump reasons s!"{kind}\thPre\t{((hWhy fn).map (·.1)).getD "hPre"}"
    for (k, n) in counts do IO.println s!"count\t{k}\t{n}"
    for (k, n) in reasons do IO.println s!"reason\t{k}\t{n}"
    return 0
  | ["jsonl", path] =>
    let lines ← IO.FS.lines path
    let mut counts : List (String × Nat) := []
    let mut reasons : List (String × Nat) := []
    for line in lines do
      if line.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      let get (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
      let app := (j.getObjValAs? Nat "app").toOption.getD 0
      let (contract, pass, func) := (get "contract", get "pass", get "func")
      let key := s!"{pass}\tapp{app}"
      counts := bump counts s!"{key}\tsteps"
      match readFn (get "header") (get "before") func, readFn (get "header") (get "after") func with
      | .ok f, .ok f' =>
        let inf := inferStats HopDecide.hopKb f f'
        let v1 := match inf with
          | some (W, _, _) => checkPair HopDecide.hopKb f f' W
          | none => false
        let imm := checkFunc immKb f f'
        let pre := hPre f
        let why := if v1 then "" else match inf with
          | some (W, _, _) => (whyPair HopDecide.hopKb f f' W).getD "refused"
          | none => s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed"
        let stats := match inf with
          | some (_, r, w) => s!"{r}\t{w}"
          | none => "-\t-"
        IO.println s!"step\t{contract}\t{pass}\t{app}\t{func}\t{v1}\t{imm}\t{pre}\t{why}\t{stats}"
        (← IO.getStdout).flush
        if v1 then counts := bump counts s!"{key}\tv1"
        if imm then counts := bump counts s!"{key}\timm"
        if pre then counts := bump counts s!"{key}\thPre"
        if !v1 then reasons := bump reasons s!"{pass}\t{shape why}"
      | .error e, _ | _, .error e =>
        IO.println s!"step\t{contract}\t{pass}\t{app}\t{func}\tunreadable\t\t\t{e}"
        counts := bump counts s!"{key}\tunreadable"
    for (k, n) in counts do IO.println s!"count\t{k}\t{n}"
    for (k, n) in reasons do IO.println s!"reason\t{k}\t{n}"
    return 0
  | ["time", path] =>
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      let get (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
      let func := get "func"
      let f ← IO.ofExcept (readFn (get "header") (get "before") func)
      let f' ← IO.ofExcept (readFn (get "header") (get "after") func)
      let t0 ← IO.monoMsNow
      let p := hPre f
      let t1 ← IO.monoMsNow
      let W := (infer HopDecide.hopKb f f').getD []
      let n := W.length
      let t2 ← IO.monoMsNow
      let ok := checkPair HopDecide.hopKb f f' W
      let t3 ← IO.monoMsNow
      let sz := W.foldl (fun a (_, e) => a + e.corr.length) 0
      IO.println s!"{func} blocks {f.blocks.length}/{f'.blocks.length} hPre {p} {t1 - t0}ms infer {n} entries, corr size {sz}, {t2 - t1}ms check {ok} {t3 - t2}ms"
    return 0
  | ["rounds", path] =>
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      let get (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
      let func := get "func"
      let f ← IO.ofExcept (readFn (get "header") (get "before") func)
      let f' ← IO.ofExcept (readFn (get "header") (get "after") func)
      let out ← IO.getStdout
      match f'.blocks.head? with
      | none => pure ()
      | some e' =>
        let X := Ctx.of f f'
        let preds := predsOf f'
        let mut S : IState := (.empty, .empty)
        for r in List.range 12 do
          let t1 ← IO.monoMsNow
          let Sold := S
          let (S', changed) := round X HopDecide.hopKb f' preds e'.id S
          S := S'
          let ents := f'.blocks.filterMap fun b => S.1.find? b.id
          let sz := ents.foldl (fun a e => a + e.corr.length) 0
          let mx := ents.foldl (fun a e => max a e.corr.length) 0
          IO.println s!"round {r} changed {changed} entries {ents.length} corr total {sz} max {mx} {(← IO.monoMsNow) - t1}ms"
          out.flush
          let diffs := f'.blocks.filterMap fun b =>
            if decide (S.1.find? b.id = Sold.1.find? b.id) then none else some (b.id, (S.1.find? b.id).map (·.corr))
          if r ≥ 5 && r < 9 then IO.println s!"  changed {repr diffs}"
          if !changed then break
    return 0
  | _ =>
    IO.eprintln "usage: HopCount jsonl FILE"
    return 1
