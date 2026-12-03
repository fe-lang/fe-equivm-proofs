import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.EvmLegSec

/-!
# `EvmLeg.whyFunc` on the `evm_legalize` pass of a corpus

`lake lean scripts/EvmLegCount.lean -- --run scripts/EvmLegCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11; the JSON is read directly) under each `ROOT`, and each section, the
function texts just before the pass `evm_legalize` (`lowered`, then each earlier pass's `removed`,
steps and `added`) and just after it (the step's `out`s), and the struct types before and after
(`start_decls`, the last `decls`).  Every function the step lists is a pair `(f, f')`; every other
function of the section is the pair `(f, f)`.  Each pair goes through `EvmLeg.whyFunc` with the
module of the input (its struct types and functions).

Prints one line per refused changed pair, `path<TAB>section<TAB>function<TAB>reason`, a line per
sidecar or section that could not be read, and per `ROOT`: the pairs read by
`H.Parse.parseSnapshot`, the changed ones accepted and refused (each reason with a count and an
example), the changed accepted ones that use `uaddo` or `usubo` (the rules that need H to keep a
pointer's origin there), the unchanged functions accepted and refused, the sections whose struct
table changes, and the sidecars all of whose changed functions are accepted (with the struct tables
unchanged) and all of whose functions are accepted.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.EvmLeg

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

/-- The function texts of a section just before and just after the pass `evm_legalize`, the names the
    step lists, and the declarations before and after. -/
def passTexts (pre : Json) : Except String (List (String × String) × List (String × String) ×
    List String × String × String) := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut cur : List (String × String) := []
  for f in lowered do
    cur := cur ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  let mut decls := (pre.getObjValAs? String "start_decls").toOption.getD ""
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let kind ← p.getObjValAs? String "kind"
    let isLeg := kind == "evm_legalize"
    let before := cur
    let declsBefore := decls
    for a in (p.getObjValAs? (Array Json) "added").toOption.getD #[] do
      cur := cur ++ [(← a.getObjValAs? String "func", ← a.getObjValAs? String "text")]
    for r in (p.getObjValAs? (Array String) "removed").toOption.getD #[] do
      cur := cur.filter (·.1 != r)
    if let some d := (p.getObjValAs? String "decls").toOption then decls := d
    let mut changed : List String := []
    for st in ← p.getObjValAs? (Array Json) "steps" do
      for fn in ← st.getObjValAs? (Array Json) "funcs" do
        let o ← fn.getObjVal? "out"
        let name ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        changed := changed ++ [name]
        cur := cur.map fun (n, t) => if n == name then (n, text) else (n, t)
    if isLeg then return (before, cur, changed, declsBefore, decls)
  throw "no pass evm_legalize"

def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- A function the reader cannot read, as its header only (its signature, for the calls to it). -/
def readStub (text : String) : Except String HFunc := do
  match (Fe.Sonatina.Parse.lines text).head? with
  | some line =>
    let (name, params, rets) ← Fe.Sonatina.Parse.funcHeader line
    return ⟨name, params, rets, []⟩
  | none => throw "no header"

/-- The first reason a statement of some block is refused (before the phis and terminators of
    earlier blocks, which a later block's rewrites can make differ): for counting only. -/
def bodyWhy (M : HModule) (f f' : HFunc) : Option String :=
  let m := infer M.structs f f'
  (f.blocks.zip f'.blocks).findSome? fun (b, b') =>
    match bodyOk M.structs M f.decls (renId m) [] b.body b'.body with
    | .error e => some e
    | .ok _ => none

def usesOvf (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with | .base (.ovf ..) => true | _ => false

/-- The function has an aggregate statement: `agg.make`, `extract_value`, an aggregate `mload` or `mstore`
    or an aggregate phi. -/
def usesAgg (f : HFunc) : Bool :=
  f.blocks.any fun b => b.phis.any (fun φ => !Ty.value φ.ty) || b.body.any fun s => match s.inst with
    | .aggMake .. | .extractConst .. => true
    | .base (.mload _ t) | .base (.mstore _ _ t) => !Ty.value t
    | _ => false

def main (args : List String) : IO Unit := do
  for root in args do
    let paths ← sidecarsUnder root
    let mut unreadable := 0
    let mut pairs := 0
    let mut unread := 0
    let mut acc := 0
    let mut rej := 0
    let mut accOvf := 0
    let mut accAgg := 0
    let mut accU := 0
    let mut accC := 0
    let mut rejU := 0
    let mut rejC := 0
    let mut typeOnlyU := 0
    let mut typeOnlyC := 0
    let mut uAcc := 0
    let mut uRej := 0
    let mut secs := 0
    let mut secsStructs := 0
    let mut secsBadGlobals := 0
    let mut sidecarsChanged := 0
    let mut sidecarsAll := 0
    let mut sidecarsNoOvf := 0
    let mut reasons : List (String × Nat × String) := []
    let mut uReasons : List (String × Nat × String) := []
    for p in paths do
      let text ← IO.FS.readFile p
      match (do
          let json ← Json.parse text
          let sections ← json.getObjValAs? (Array Json) "sections"
          let mut out : List (String × (List (String × String) × List (String × String) × List String ×
            String × String)) := []
          let mut syms : List (String × List String) := []
          for s in sections do
            let name ← s.getObjValAs? String "name"
            let low ← s.getObjVal? "lowering"
            out := out ++ [(name, ← passTexts (← low.getObjVal? "pre_machine_steps"))]
            let symbols ← s.getObjValAs? (Array Json) "symbols"
            syms := syms ++ [(name, ← symbols.toList.mapM fun j => j.getObjValAs? String "symbol")]
          return (out, syms) : Except String _) with
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok (sections, syms) =>
        let mut okChanged := true
        let mut okAll := true
        let mut anyOvf := false
        for (sec, before, after, changed, dBefore, dAfter) in sections do
          secs := secs + 1
          match H.Parse.parseModule dBefore, H.Parse.parseModule dAfter with
          | .ok mb, .ok ma =>
            let structsChanged := mb.structs != ma.structs
            let emitted := (syms.lookup sec).getD []
            let globalsOk := mb.globals.all fun g =>
              !emitted.contains g.name ||
              (encodeGlobal ma.structs g.ty g.init).map (·.data.toList) ==
                (encodeGlobal mb.structs g.ty g.init).map (·.data.toList)
            if structsChanged then secsStructs := secsStructs + 1
            if !globalsOk then
              secsBadGlobals := secsBadGlobals + 1
              okChanged := false
              okAll := false
            -- the module of the input: its struct types and the functions the reader reads
            let fs := before.map fun (n, t) => (n, readFunc t)
            let fs' := after.map fun (n, t) => (n, readFunc t)
            let M : HModule := { mb with funcs := (before.zip fs).filterMap fun ((_, t), _, r) =>
              (match r with | .ok f => some f | .error _ => (readStub t).toOption) }
            for (name, r) in fs do
              pairs := pairs + 1
              let isChanged := changed.contains name
              let key := s!"{p} {sec} {name}"
              match r, (fs'.lookup name).bind (·.toOption) with
              | .ok f, some f' =>
                match (if !((fnTypes f).all (tyIn ma.structs mb.structs sizeFuel) &&
                    gepsIn ma.structs mb.structs f) then some "a struct type the pass left as it was"
                  else whyFuncFull M ma.structs f f') with
                | none =>
                  if isChanged then
                    acc := acc + 1
                    if structsChanged then accC := accC + 1 else accU := accU + 1
                    if usesAgg f then accAgg := accAgg + 1
                    if usesOvf f then
                      accOvf := accOvf + 1
                      anyOvf := true
                  else uAcc := uAcc + 1
                | some w₀ =>
                  let w := (bodyWhy M f f').getD w₀
                  if isChanged then
                    rej := rej + 1
                    if structsChanged then rejC := rejC + 1 else rejU := rejU + 1
                    if (typesWhy M.structs f).isSome && (whyRest M f f' (infer M.structs f f')).isNone then
                      if structsChanged then typeOnlyC := typeOnlyC + 1 else typeOnlyU := typeOnlyU + 1
                    okChanged := false
                    okAll := false
                    IO.println s!"{p}\t{sec}\t{name}\t{w}"
                    reasons := bump reasons (w.take 100).toString key
                  else
                    uRej := uRej + 1
                    okAll := false
                    uReasons := bump uReasons (w.take 100).toString key
              | _, _ =>
                let e := match r with | .error e => e | .ok _ => "the output is not read"
                unread := unread + 1
                okAll := false
                if isChanged then
                  okChanged := false
                  rej := rej + 1
                  IO.println s!"{p}\t{sec}\t{name}\tnot read: {e}"
                  reasons := bump reasons s!"not read: {(e.take 40).toString}" key
                else
                  uRej := uRej + 1
                  uReasons := bump uReasons s!"not read: {(e.take 40).toString}" key
          | .error e, _ | _, .error e =>
            IO.println s!"{p}\t{sec}\tdecls not read\t{e}"
            unread := unread + 1
            okChanged := false
            okAll := false
        if okChanged then sidecarsChanged := sidecarsChanged + 1
        if okAll then sidecarsAll := sidecarsAll + 1
        if okChanged && !anyOvf then sidecarsNoOvf := sidecarsNoOvf + 1
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {secs} sections, {pairs} functions read; {unread} not read"
    IO.println s!"#   sections whose struct table changes: {secsStructs}; a global's bytes change: {secsBadGlobals}"
    IO.println s!"#   changed functions: accepted {acc} (using uaddo or usubo: {accOvf}; using an aggregate: {accAgg}), refused {rej}"
    IO.println s!"#     in sections whose struct table is unchanged: accepted {accU}, refused {rejU} ({typeOnlyU} only for a declared type)"
    IO.println s!"#     in sections whose struct table changes: accepted {accC}, refused {rejC} ({typeOnlyC} only for a declared type)"
    for (k, n, x) in reasons do
      IO.println s!"#   refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   unchanged functions: accepted {uAcc}, refused {uRej}"
    for (k, n, x) in uReasons do
      IO.println s!"#   unchanged refused: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   sidecars with every changed function and the section accepted: {sidecarsChanged}; with every function accepted too: {sidecarsAll}; of the first, without a uaddo or usubo: {sidecarsNoOvf}"
