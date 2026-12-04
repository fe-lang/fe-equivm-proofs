import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Cfg.AdceH

/-!
# `AdceH.checkFunc` on the `mem_adce` steps of a corpus

`lake lean scripts/AdceHCount.lean -- --run scripts/AdceHCount.lean MODE ROOT…`, `MODE` `mem` or
`evm`: for each sidecar (`*.sidecar.json`; the JSON is read directly) under each `ROOT`, and each
section, every function a step of the pass lists is a pair: its text before the step (the last text
any earlier step of any pass gave it, a function a pass added included, else its `lowered` text) and
the step's `out`.  `mem` is the `mem_adce` steps of `mem_cleanup` (sidecar version 11, the
section's struct types those of its `source_ir`); `evm` is the `evm_legalize_adce` pass of version 11
(the struct types those of the declarations at that point: `start_decls`, or the last `decls` of an
earlier pass).  A pair whose block ids are the same in the same order is run through
`AdceH.whyFunc`; a pair that also removes blocks is counted as out of scope (it is not this
check's: `Cfg/AdceH.lean`) and classified: each removed block is a lone `jump` (no phis, no
statements), a `jump` whose phis and statements this check removes, a `jump` with other statements,
or ends in another terminator; each kept block whose terminator changed goes from a `br` to a `jump`
(a conditional branch became a jump), from a `jump` to another `jump` (retargeted), or otherwise;
and whether the kept blocks' statements are the input's minus removable ones.

Prints one line per refused pair, `path<TAB>section<TAB>function<TAB>reason`, a line per sidecar
that could not be read, and per `ROOT`: the sidecars, the `mem_adce` pairs, those with the same block
ids, those that remove blocks, the accepted and refused ones, each distinct refusal reason with a
count and one example, the removed statements and phis of the accepted pairs by class, the accepted
pairs whose output fails `hPre` (the next checker would refuse them), and `DISAGREES` where
`checkFunc` and `whyFunc` differ (a bug of the diagnostic).
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def bump (reasons : List (String × Nat × String)) (key ex : String) : List (String × Nat × String) :=
  match reasons.find? (·.1 == key) with
  | some _ => reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
  | none => reasons ++ [(key, 1, ex)]

/-- A section's pairs of the pass `target` (`mem_adce` steps of `mem_cleanup`, or the pass
    `evm_legalize_adce`): function, text before, text after; and the declarations text in force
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

/-- The class of a removed statement, and whether the check can remove it. -/
def classOf (structs : List (String × List Ty)) (globals : List HGlobal) (f : HFunc) (s : HStmt) : String :=
  let c := match s.inst with
    | .aggMake .. => "agg.make"
    | .extractConst .. => "extract_value"
    | .base (.mload _ ty) => if Ty.value ty then "mload (scalar)" else "mload (aggregate)"
    | .gep .. => "gep"
    | .truncNuw .. => "trunc_nuw"
    | .base (.bin ..) => "bin"
    | .base (.cast ..) => "cast"
    | .base (.cmp ..) | .base (.isZero _) => "cmp"
    | .base (.alloca _) => "alloca"
    | .base (.malloc _) => "evm_malloc"
    | .base (.call ..) => "call"
    | .base (.evm ..) => "evm operation"
    | .base (.mstore ..) | .base (.memzero ..) => "store"
    | .mloadBytes .. | .base (.keccakWords _) => "memory or hash read"
    | _ => "other"
  if rmInst structs globals f.decls s then c else s!"{c} [not removable]"

/-- The statements the output lacks, in the order the check matches them. -/
def removedStmts : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | a :: inp, [] => a :: removedStmts inp []
  | a :: inp, o :: out => if a = o then removedStmts inp out else a :: removedStmts inp (o :: out)

def removedPhis : List Phi → List Phi → List Phi
  | [], _ => []
  | a :: inp, [] => a :: removedPhis inp []
  | a :: inp, o :: out => if a = o then removedPhis inp out else a :: removedPhis inp (o :: out)

/-- What a removed block is, for the pairs that remove blocks. -/
def blockClass (structs : List (String × List Ty)) (globals : List HGlobal) (f : HFunc) (b : HBlock) : String :=
  match b.term with
  | .base (.jump _) =>
    if b.phis.isEmpty && b.body.isEmpty then "lone jump"
    else if b.phis.all (rmPhi structs f.decls) && b.body.all (rmInst structs globals f.decls) then
      "jump block of removable phis and statements"
    else "jump block with other statements"
  | .base (.br ..) | .base (.brTable ..) =>
    if b.phis.isEmpty && b.body.isEmpty then "branch block, no statements"
    else if b.phis.all (rmPhi structs f.decls) && b.body.all (rmInst structs globals f.decls) then
      "branch block of removable phis and statements"
    else "branch block with other statements"
  | _ => "block ending in another terminator"

/-- How a kept block's terminator changed. -/
def termClass (t' t : HTerm) : String :=
  match t, t' with
  | .base (.br ..), .base (.jump _) => "br became jump"
  | .base (.jump _), .base (.jump _) => "jump retargeted"
  | .base (.br ..), .base (.br ..) => "br retargeted"
  | .base (.brTable ..), .base (.brTable ..) => "br_table retargeted"
  | .base (.brTable ..), .base (.jump _) => "br_table became jump"
  | _, _ => "other"

/-- Some removed block lies on a cycle of the input's control flow made of removed blocks: a region
    whose run needs a termination argument. -/
def removedCycle (f : HFunc) (rm : List Nat) : Bool :=
  let step (s : List Nat) : List Nat := s.filter fun id => match f.block? id with
    | some b => b.term.succs.any (s.contains ·)
    | none => false
  let rec go : Nat → List Nat → List Nat
    | 0, s => s
    | n + 1, s => let s' := step s; if s'.length == s.length then s else go n s'
  !(go (rm.length + 1) rm).isEmpty

/-- The statements of the output's kept blocks are the input's minus removable ones, so that
    only the blocks and the terminators and phis differ (the phis' operands may differ too). -/
def keptBodiesOk (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  f'.blocks.all fun b' => match f.blocks.find? (·.id == b'.id) with
    | some b => mergeOk (fun s => rmInst structs globals f.decls s) b.body b'.body
    | none => false

def main (args : List String) : IO Unit := do
  let evm := args.head? == some "evm"
  let roots := args.drop 1
  for root in roots do
    let paths ← sidecarsUnder root
    let mut unreadable := 0
    let mut pairs := 0
    let mut same := 0
    let mut blockPairs := 0
    let mut acc := 0
    let mut rej := 0
    let mut disagree := 0
    let mut badOut := 0
    let mut reasons : List (String × Nat × String) := []
    let mut classes : List (String × Nat × String) := []
    let mut removedPhiCount := 0
    let mut unread := 0
    let mut blockCls : List (String × Nat × String) := []
    let mut termCls : List (String × Nat × String) := []
    let mut pairCls : List (String × Nat × String) := []
    let mut keptCls : List (String × Nat × String) := []
    let mut inBlockCls : List (String × Nat × String) := []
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
      | .error e => IO.println s!"{p}\tunreadable\t{e}"; unreadable := unreadable + 1
      | .ok secs =>
        for (sec, structs, globals, prs) in secs do
          for (name, before, after) in prs do
            pairs := pairs + 1
            match readFunc before, readFunc after with
            | .ok f, .ok f' =>
              if f.blocks.map (·.id) != f'.blocks.map (·.id) then
                blockPairs := blockPairs + 1
                let key := s!"{p} {sec} {name}"
                let rm := f.blocks.filter fun b => !(f'.blocks.any (·.id == b.id))
                for b in rm do
                  blockCls := bump blockCls (blockClass structs globals f b) key
                  for st in b.body do
                    inBlockCls := bump inBlockCls (classOf structs globals f st) key
                for (b, b') in (f.blocks.filter fun b => f'.blocks.any (·.id == b.id)).filterMap
                    (fun b => (f'.blocks.find? (·.id == b.id)).map (b, ·)) do
                  for st in removedStmts b.body b'.body do
                    keptCls := bump keptCls (classOf structs globals f st) key
                let mut tc : List String := []
                for b' in f'.blocks do
                  if let some b := f.blocks.find? (·.id == b'.id) then
                    if b'.term != b.term then
                      let k := termClass b'.term b.term
                      termCls := bump termCls k key
                      tc := tc ++ [k]
                let rcs := (rm.map (blockClass structs globals f)).eraseDups
                pairCls := bump pairCls
                  s!"removed blocks: {rcs}; terminator changes: {tc.eraseDups}; kept statements removable-only: {keptBodiesOk structs globals f f'}; removed blocks on a cycle: {removedCycle f (rm.map (·.id))}; output passes hPre: {hPre f'}" key
              else
                same := same + 1
                let why := whyFunc structs globals f f'
                if checkFunc structs globals f f' != why.isNone then
                  disagree := disagree + 1
                  IO.println s!"{p}\t{sec}\t{name}\tDISAGREES"
                match why with
                | none =>
                  acc := acc + 1
                  if !hPre f' then
                    badOut := badOut + 1
                    IO.println s!"{p}\t{sec}\t{name}\taccepted, but the output fails hPre"
                  for (b, b') in f.blocks.zip f'.blocks do
                    for s in removedStmts b.body b'.body do
                      classes := bump classes (classOf structs globals f s) s!"{p} {sec} {name}"
                    removedPhiCount := removedPhiCount + (removedPhis b.phis b'.phis).length
                | some w =>
                  rej := rej + 1
                  IO.println s!"{p}\t{sec}\t{name}\t{w}"
                  reasons := bump reasons ((w.take 100).toString) s!"{p} {sec} {name}"
            | .error e, _ | _, .error e =>
              unread := unread + 1
              IO.println s!"{p}\t{sec}\t{name}\tnot read: {e}"
              reasons := bump reasons s!"not read: {(e.take 80).toString}" s!"{p} {sec} {name}"
    IO.println s!"# {root}: {paths.size} sidecars ({unreadable} unreadable), {pairs} function steps; {unread} not read by H.Parse.parseSnapshot"
    IO.println s!"#   block ids unchanged: {same}; blocks removed (out of scope): {blockPairs}"
    IO.println s!"#   of the {same}: accepted {acc}, refused {rej}; accepted with an output that fails hPre: {badOut}; DISAGREES: {disagree}"
    for (k, n, x) in reasons do
      IO.println s!"#   refused: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in classes do
      IO.println s!"#   removed statements, accepted pairs: {n}\t{k}\t(e.g. {x})"
    IO.println s!"#   removed phis, accepted pairs: {removedPhiCount}"
    for (k, n, x) in blockCls do
      IO.println s!"#   removed blocks of pairs that remove blocks: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in inBlockCls do
      IO.println s!"#   statements of removed blocks: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in keptCls do
      IO.println s!"#   statements removed from kept blocks of pairs that remove blocks: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in termCls do
      IO.println s!"#   kept blocks whose terminator changed: {n}\t{k}\t(e.g. {x})"
    for (k, n, x) in pairCls do
      IO.println s!"#   pairs that remove blocks: {n}\t{k}\t(e.g. {x})"
