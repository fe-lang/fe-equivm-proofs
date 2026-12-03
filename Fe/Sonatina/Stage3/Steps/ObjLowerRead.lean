import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ObjLower
import Fe.Sonatina.Stage3.Steps.ExpandAbiRead

/-!
# `obj_lower` on a sidecar (`s3/s4d`)

The function texts of a section just before and just after the pass `obj_lower`, read from a sidecar
of version 11 as `ExpandAbi`'s are (`ExpandAbiRead.lean`), with the struct types before and after.
`reportSec` runs `ObjLower.whyFn` on every function of the section (a pair, the same text twice for a
function the step does not list) and the table check, and says why each is refused.  A function the H
reader cannot read is a header only, enough for its signature; if its text mentions an enum it is
refused as enum lowering.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ExpandAbi

/-- The texts of a section around the pass `kind`. -/
def passTextsOf (kind : String) (name : String) (pre : Json) : Except String SecTexts := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut cur : List (String × String) := []
  for f in lowered do
    cur := cur ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  let mut decls := (pre.getObjValAs? String "start_decls").toOption.getD ""
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let k ← p.getObjValAs? String "kind"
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
    if k == kind then return ⟨name, before, cur, changed, declsBefore, decls⟩
  throw s!"no pass {kind}"

/-- The sections of a sidecar's text, around `obj_lower`. -/
def sectionsOf (text : String) : Except String (List SecTexts) := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let mut out : List SecTexts := []
  for s in sections do
    let name ← s.getObjValAs? String "name"
    let low ← s.getObjVal? "lowering"
    out := out ++ [← passTextsOf "obj_lower" name (← low.getObjVal? "pre_machine_steps")]
  return out

/-- What `whyFn` finds on a section. -/
structure SecReport where
  /-- The declarations differ otherwise than by the lowering (or cannot be read), and why. -/
  declsErr : Option String := none
  /-- The functions the step lists. -/
  changed : Nat := 0
  accepted : Nat := 0
  /-- Refused changed functions and the reason. -/
  refused : List (String × String) := []
  uAccepted : Nat := 0
  uRefused : List (String × String) := []
  /-- A function that cannot be read: its name, whether the step lists it, the reason. -/
  notRead : List (String × Bool × String) := []
  /-- The changed functions with an object instruction in them (accepted or not). -/
  withObjects : Nat := 0
  /-- The pass lowered the struct table (a struct has an `objref` field) and nothing else changed in it. -/
  tableLowered : Bool := false

def SecReport.ok (r : SecReport) : Bool :=
  r.declsErr.isNone && r.refused.isEmpty && r.uRefused.isEmpty && r.notRead.isEmpty

/-- Whether the text mentions an enum. -/
def mentionsEnum (text : String) : Bool :=
  (text.splitOn "enum").length > 1

def hasObj (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with
    | .objAlloc _ | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objMaterializeStack .. => true
    | _ => false

/-- The report on the section: every function of it is a pair. -/
def reportSec (st : SecTexts) : SecReport :=
  match H.Parse.parseModule st.declsBefore, H.Parse.parseModule st.declsAfter with
  | .ok mb, .ok ma =>
    let r₀ : SecReport :=
      if ma.structs.map (·.1) != mb.structs.map (·.1) then
        { declsErr := some "the struct table gains or loses a struct (enum lowering)" }
      else if ma.structs != lowerTable mb.structs then
        { declsErr := some "the struct table is not the input's lowered" }
      else if ma.globals != mb.globals || ma.fixedLimit != mb.fixedLimit then
        { declsErr := some "the globals or the fixed memory limit differ" }
      else { tableLowered := decide (ma.structs ≠ mb.structs) }
    let structs := mb.structs
    let fs := st.before.map fun (n, t) => (n, t, readFunc t, readStub t)
    let fs' := st.after.map fun (n, t) => (n, t, readFunc t, readStub t)
    let stub (r : Except String HFunc) (s : Except String HFunc) : Option HFunc :=
      match r with | .ok f => some f | .error _ => s.toOption
    let sigs : List (String × (List Ty × List Ty)) := fs.filterMap fun (n, _, r, s) =>
      (stub r s).map fun f => (n, (f.params.map (·.2), f.rets))
    fs.foldl (init := r₀) fun r (n, tb, a, _) =>
      let isCh := st.changed.contains n
      let r := if isCh then { r with changed := r.changed + 1 } else r
      match a, fs'.find? (·.1 == n) with
      | .ok f, some (_, _, .ok f', _) =>
        let r := if isCh && hasObj f then { r with withObjects := r.withObjects + 1 } else r
        match whyFn structs sigs f f' with
        | .ok () => if isCh then { r with accepted := r.accepted + 1 } else { r with uAccepted := r.uAccepted + 1 }
        | .error w =>
          let w := if (fs'.find? (·.1 == n)).any (fun (_, ta, _, _) => (ta.splitOn "__enum_lowered").length > 1)
            then "enum" else w
          if isCh then { r with refused := r.refused ++ [(n, w)] }
          else { r with uRefused := r.uRefused ++ [(n, w)] }
      | .error e, _ =>
        let why := if mentionsEnum tb || mentionsEnum e then "enum" else e
        { r with notRead := r.notRead ++ [(n, isCh, why)] }
      | _, some (_, ta, .error e, _) =>
        let why := if mentionsEnum ta || mentionsEnum e then "enum" else e
        { r with notRead := r.notRead ++ [(n, isCh, why)] }
      | _, _ => { r with notRead := r.notRead ++ [(n, isCh, "no output")] }
  | .error e, _ | _, .error e => { declsErr := some e }

end Fe.Sonatina.Stage3.Place.ObjLower
