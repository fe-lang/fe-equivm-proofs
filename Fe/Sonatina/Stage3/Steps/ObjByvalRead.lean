import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.ObjByval
import Fe.Sonatina.Stage3.Steps.ObjLowerRead

/-!
# `obj_byval_abi` on a sidecar (`s3/s4b`)

The function texts of a section just before and just after the pass `obj_byval_abi`, read from a
sidecar of version 11 as `ObjLowerRead`'s are, with the struct types before and after.  `reportSec`
runs `ObjByval.whyPair` on every function of the section (a pair, the same text twice for a function the
step does not list), with the plans read off the pairs, and counts the modes of the accepted functions.
A function the H reader cannot read is a header only, enough for its plan; if its text mentions an enum it
is not read.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ExpandAbi

/-- The sections of a sidecar's text, around `obj_byval_abi`. -/
def sectionsOf (text : String) : Except String (List SecTexts) := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let mut out : List SecTexts := []
  for s in sections do
    let name ← s.getObjValAs? String "name"
    let low ← s.getObjVal? "lowering"
    out := out ++ [← ObjLower.passTextsOf "obj_byval_abi" name (← low.getObjVal? "pre_machine_steps")]
  return out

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
  /-- Of the accepted planned functions: by-value parameters loaded, folded; hidden outputs stored, folded;
      rewritten calls. -/
  nLoad : Nat := 0
  nFold : Nat := 0
  nStore : Nat := 0
  nRFold : Nat := 0
  nCalls : Nat := 0
  refused : List (String × String) := []
  uAccepted : Nat := 0
  uRefused : List (String × String) := []
  notRead : List (String × Bool × String) := []

def SecReport.ok (r : SecReport) : Bool :=
  r.declsErr.isNone && r.planErr.isNone && r.refused.isEmpty && r.uRefused.isEmpty && r.notRead.isEmpty

def mentionsEnum (text : String) : Bool := (text.splitOn "enum").length > 1

/-- The function of a snapshot's text, read at the section's struct table (the enums its text names). -/
def readFuncIn (structs : List (String × List Ty)) (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text structs
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

/-- The report on the section: every function of it is a pair. -/
def reportSec (st : SecTexts) : SecReport :=
  match H.Parse.parseModule st.declsBefore, H.Parse.parseModule st.declsAfter with
  | .ok mb, .ok ma =>
    let structs := mb.structs
    let r₀ : SecReport := if mb.structs != ma.structs then { declsErr := some "the struct types differ" } else {}
    let fs : List (String × String × Except String HFunc × Except String HFunc) :=
      st.before.map fun (n, t) => (n, t, readFuncIn structs t, readStub t)
    let fs' : List (String × (String × Except String HFunc × Except String HFunc)) :=
      st.after.map fun (n, t) => (n, (t, readFuncIn structs t, readStub t))
    let pick (r : Except String HFunc) (s : Except String HFunc) : Option HFunc :=
      match r with | .ok f => some f | .error _ => s.toOption
    let pairs := fs.map fun (n, tb, r, s) =>
      let (ta, r', s') : String × Except String HFunc × Except String HFunc :=
        (fs'.lookup n).getD ("", .error "no output", .error "no output")
      (n, tb, ta, r, r', pick r s, pick r' s')
    let sigPairs : List (HFunc × HFunc) := pairs.filterMap fun (_, _, _, _, _, a, b) =>
      match a, b with
      | some a, some b => some (a, b)
      | _, _ => none
    match sigMapOf structs sigPairs with
    | .error e => { r₀ with planErr := some e }
    | .ok sigMap =>
      pairs.foldl (init := { r₀ with planned := sigMap.length }) fun r (n, tb, ta, a, b, _, _) =>
        let isCh := st.changed.contains n
        let r := if isCh then { r with changed := r.changed + 1 } else r
        match a, b with
        | .ok f, .ok f' =>
          match whyPair structs sigMap f f' with
          | none =>
            if isCh then
              let r := { r with accepted := r.accepted + 1 }
              match sigMap.lookup n with
              | none => { r with callerOnly := r.callerOnly + 1 }
              | some p =>
                let bv := match paramsOk p f.params f'.params with | .ok (_, bv) => bv | .error _ => []
                let hid := match paramsOk p f.params f'.params with | .ok (h, _) => h | .error _ => []
                let hints := infer sigMap bv hid f f'
                let nl := hints.loads.length
                let nf := hints.folds.length
                let nr := hints.rfolds.length
                let r := { r with nLoad := r.nLoad + nl, nFold := r.nFold + nf }
                { r with nRFold := r.nRFold + nr, nStore := r.nStore + p.outTys.length - nr }
            else { r with uAccepted := r.uAccepted + 1 }
          | some w =>
            if isCh then { r with refused := r.refused ++ [(n, w)] }
            else { r with uRefused := r.uRefused ++ [(n, w)] }
        | .error e, _ =>
          let why := if mentionsEnum tb || mentionsEnum e then "enum" else s!"before: {e}"
          { r with notRead := r.notRead ++ [(n, isCh, why)] }
        | _, .error e =>
          let why := if mentionsEnum ta || mentionsEnum e then "enum" else s!"after: {e}"
          { r with notRead := r.notRead ++ [(n, isCh, why)] }
  | .error e, _ | _, .error e => { declsErr := some e }

end Fe.Sonatina.Stage3.Place.ObjByval
