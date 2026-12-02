import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.MemLeg

/-!
# The pairs of functions the memory legalization changed, from a sidecar (`s3/memleg`)

For the tests and the corpus script (`scripts/MemLegCount.lean`): the JSON of a sidecar (version 9)
has, per section, `lowering.pre_machine_steps` with `lowered` (each function's text before the
four memory passes) and the passes `legalize_edge_split`, `mem_legalize`, `mem_cleanup`,
`raw_memory_cleanup`, each with steps listing the functions they changed and each one's new text
(`out`).  The memory legalization is checked as one composite step: its input is the function
after `legalize_edge_split` (its last `out` there, else its `lowered` text), its output the
function after `mem_cleanup` (its last `out` among the three passes, else the same).  The section's
struct types are those of its `source_ir`.  This reads the texts; `MemLeg.checkFunc` checks them.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Lean Fe.Sonatina Fe.Sonatina.H

/-- A function the memory legalization changed: its name, and its text before and after. -/
structure RawPair where
  name : String
  before : String
  after : String

/-- A section's changed functions with the struct types of its module. -/
structure SecPairs where
  name : String
  structs : List (String × List Ty)
  pairs : List RawPair

/-- The text of each function after the passes `kinds` (the last `out` among their steps) in the
    record `pre`, else its `lowered` text. -/
def textsAfter (pre : Json) (kinds : List String) : Except String (List (String × String)) := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut texts : List (String × String) := []
  for f in lowered do
    texts := texts ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    if kinds.contains (← p.getObjValAs? String "kind") then
      for st in ← p.getObjValAs? (Array Json) "steps" do
        for fn in ← st.getObjValAs? (Array Json) "funcs" do
          let o ← fn.getObjVal? "out"
          let name ← o.getObjValAs? String "func"
          let text ← o.getObjValAs? String "text"
          texts := texts.map fun (n, t) => if n == name then (n, text) else (n, t)
  return texts

/-- The sections of a sidecar's text, each with the functions the memory legalization changed. -/
def pairsOfSidecar (text : String) : Except String (List SecPairs) := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let mut out : List SecPairs := []
  for s in sections do
    let name ← s.getObjValAs? String "name"
    let low ← s.getObjVal? "lowering"
    let module ← H.Parse.parseModule (← low.getObjValAs? String "source_ir")
    let pre ← low.getObjVal? "pre_machine_steps"
    let before ← textsAfter pre ["legalize_edge_split"]
    let after ← textsAfter pre ["legalize_edge_split", "mem_legalize", "mem_cleanup"]
    let pairs := (before.zip after).filterMap fun ((n, b), (_, a)) =>
      if a == b then none else some ⟨n, b, a⟩
    out := out ++ [⟨name, module.structs, pairs⟩]
  return out

/-- The function of a snapshot's text. -/
def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- The check of a changed function's texts: `none` if accepted, else the reason. -/
def whyRaw (structs : List (String × List Ty)) (p : RawPair) : Option String :=
  match readFunc p.before, readFunc p.after with
  | .ok f, .ok f' => whyFunc structs f f'
  | .error e, _ => some s!"the input is not read: {e}"
  | _, .error e => some s!"the output is not read: {e}"

end Fe.Sonatina.Stage3.Place.MemLeg
