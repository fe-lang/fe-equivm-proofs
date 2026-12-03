import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ExpandAbi

/-!
# `expand_abi` on a sidecar (`s3/s5`)

The function texts of a section just before and just after the pass `expand_abi`, read from a
sidecar of version 11 (the JSON is read directly: the record's early passes are raw text): a
function's text before the step is the `out` of the last earlier pass that lists it, else `lowered`
(`passTexts`), the struct types are the last `decls` or `start_decls`.  `reportSec` runs
`ExpandAbi.whyPair` on every function of the section (a pair, the same text twice for a function
the step does not list), with the plans read off the pairs.

A function the H reader cannot read is a header only (`readStub`), enough for its plan.  The reader on
this branch has no `bswap`, `evm_udivo` or `evm_sdivo` (they are in `chain-h1`); a text that
differs only by them is read with the nearest instruction of the same shape instead (`standIn`:
`not`, `uaddo`, `saddo`), which the pass does not touch, and counted as read through a stand-in.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Lean Fe.Sonatina Fe.Sonatina.H

/-- The texts of a section around the pass. -/
structure SecTexts where
  name : String
  before : List (String × String)
  after : List (String × String)
  changed : List String
  declsBefore : String
  declsAfter : String

/-- The function texts of a section just before and just after the pass `expand_abi`, the names the
    step lists, and the declarations before and after. -/
def passTexts (name : String) (pre : Json) : Except String SecTexts := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut cur : List (String × String) := []
  for f in lowered do
    cur := cur ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  let mut decls := (pre.getObjValAs? String "start_decls").toOption.getD ""
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let kind ← p.getObjValAs? String "kind"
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
        let n ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        changed := changed ++ [n]
        cur := cur.map fun (m, t) => if m == n then (m, text) else (m, t)
    if kind == "expand_abi" then return ⟨name, before, cur, changed, declsBefore, decls⟩
  throw "no pass expand_abi"

/-- The sections of a sidecar's text. -/
def sectionsOf (text : String) : Except String (List SecTexts) := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let mut out : List SecTexts := []
  for s in sections do
    let name ← s.getObjValAs? String "name"
    let low ← s.getObjVal? "lowering"
    out := out ++ [← passTexts name (← low.getObjVal? "pre_machine_steps")]
  return out

def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- A function the reader cannot read, as its header only. -/
def readStub (text : String) : Except String HFunc := do
  match (Fe.Sonatina.Parse.lines text).head? with
  | some line =>
    let (name, params, rets) ← Fe.Sonatina.Parse.funcHeader line
    return ⟨name, params, rets, []⟩
  | none => throw "no header"

/-- The text with the instructions `chain-h1` adds replaced by the same shape the reader has. -/
def standIn (text : String) : String :=
  ((text.replace " = bswap " " = not ").replace " = evm_udivo " " = uaddo ").replace
    " = evm_sdivo " " = saddo "

/-- The function, and whether it was read through a stand-in. -/
def readFn (text : String) : Except String (HFunc × Bool) :=
  match readFunc text with
  | .ok f => .ok (f, false)
  | .error e => match readFunc (standIn text) with
    | .ok f => .ok (f, true)
    | .error _ => .error e

/-- What `whyPair` finds on a section. -/
structure SecReport where
  declsErr : Option String := none
  planErr : Option String := none
  /-- The functions the step lists. -/
  changed : Nat := 0
  accepted : Nat := 0
  /-- Of the accepted, those that keep their signature. -/
  callerOnly : Nat := 0
  planned : Nat := 0
  /-- Refused changed functions and the reason. -/
  refused : List (String × String) := []
  uAccepted : Nat := 0
  uRefused : List (String × String) := []
  /-- A function that cannot be read: its name, whether the step lists it, the reason. -/
  notRead : List (String × Bool × String) := []
  /-- The functions read through a stand-in, accepted. -/
  standInAccepted : Nat := 0

def SecReport.ok (r : SecReport) : Bool :=
  r.declsErr.isNone && r.planErr.isNone && r.refused.isEmpty && r.uRefused.isEmpty && r.notRead.isEmpty

/-- The report on the section: every function of it is a pair. -/
def reportSec (st : SecTexts) : SecReport :=
  match H.Parse.parseModule st.declsBefore, H.Parse.parseModule st.declsAfter with
  | .ok mb, .ok ma =>
    let structs := mb.structs
    let r₀ : SecReport := if mb.structs != ma.structs then { declsErr := some "the struct types differ" } else {}
    let fs : List (String × Except String (HFunc × Bool) × Except String HFunc) :=
      st.before.map fun (n, t) => (n, readFn t, readStub t)
    let fs' : List (String × Except String (HFunc × Bool) × Except String HFunc) :=
      st.after.map fun (n, t) => (n, readFn t, readStub t)
    let pick (r : Except String (HFunc × Bool)) (s : Except String HFunc) : Option HFunc :=
      match r with | .ok (f, _) => some f | .error _ => s.toOption
    let pairs := fs.map fun (n, r, s) =>
      let (r', s') : Except String (HFunc × Bool) × Except String HFunc :=
        match fs'.lookup n with
        | some (r', s') => (r', s')
        | none => (.error "no output", .error "no output")
      (n, r, r', pick r s, pick r' s')
    let sigPairs : List (HFunc × HFunc) := pairs.filterMap fun (_, _, _, a, b) =>
      match a, b with
      | some a, some b => some (a, b)
      | _, _ => none
    match sigMapOf structs sigPairs with
    | .error e => { r₀ with planErr := some e }
    | .ok sigMap =>
      pairs.foldl (init := { r₀ with planned := sigMap.length }) fun r (n, a, b, _, _) =>
        let isCh := st.changed.contains n
        let r := if isCh then { r with changed := r.changed + 1 } else r
        match a, b with
        | .ok (f, s₁), .ok (f', s₂) =>
          match whyPair structs sigMap f f' with
          | none =>
            let viaStandIn := if s₁ || s₂ then 1 else 0
            let keeps := if (sigMap.lookup n).isNone then 1 else 0
            let r := { r with standInAccepted := r.standInAccepted + viaStandIn }
            if isCh then { r with accepted := r.accepted + 1, callerOnly := r.callerOnly + keeps }
            else { r with uAccepted := r.uAccepted + 1 }
          | some w =>
            if isCh then { r with refused := r.refused ++ [(n, w)] }
            else { r with uRefused := r.uRefused ++ [(n, w)] }
        | .error e, _ => { r with notRead := r.notRead ++ [(n, isCh, s!"before: {e}")] }
        | _, .error e => { r with notRead := r.notRead ++ [(n, isCh, s!"after: {e}")] }
  | .error e, _ | _, .error e => { declsErr := some e }

end Fe.Sonatina.Stage3.Place.ExpandAbi
