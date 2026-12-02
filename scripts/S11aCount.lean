import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.H.Parse

/-! Counts the `keccak_words` steps of sidecars (version 9) that `S11a.checkFunc` accepts: the
function of each step as `pre_machine_steps` has it before the pass and the pass's output. -/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def fnOf (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => pure f
  | _ => throw "not one function"

def main (args : List String) : IO UInt32 := do
  let mut ok := 0
  let mut bad := 0
  for path in args do
    let text ← IO.FS.readFile path
    let j ← IO.ofExcept (Json.parse text)
    let secs ← IO.ofExcept (j.getObjValAs? (Array Json) "sections")
    for sec in secs do
      let some low := (sec.getObjVal? "lowering").toOption | continue
      let some pre := (low.getObjVal? "pre_machine_steps").toOption | continue
      let lowered ← IO.ofExcept (pre.getObjValAs? (Array Json) "lowered")
      let mut cur : List (String × String) := []
      for f in lowered do
        cur := (← IO.ofExcept (f.getObjValAs? String "func"), ← IO.ofExcept (f.getObjValAs? String "text")) :: cur
      let passes ← IO.ofExcept (pre.getObjValAs? (Array Json) "passes")
      for p in passes do
        let kind ← IO.ofExcept (p.getObjValAs? String "kind")
        let steps ← IO.ofExcept (p.getObjValAs? (Array Json) "steps")
        for st in steps do
          let funcs ← IO.ofExcept (st.getObjValAs? (Array Json) "funcs")
          for fn in funcs do
            let out ← IO.ofExcept (fn.getObjVal? "out")
            let name ← IO.ofExcept (out.getObjValAs? String "func")
            let newText ← IO.ofExcept (out.getObjValAs? String "text")
            if kind == "keccak_words" then
              let some oldText := cur.lookup name | throw (IO.userError s!"{path}: no {name}")
              match fnOf oldText, fnOf newText with
              | .ok f, .ok f' =>
                match S11a.whyFunc f f' with
                | none => ok := ok + 1
                | some why => bad := bad + 1; IO.println s!"{path}: {name}: {why}"
              | .error e, _ | _, .error e => throw (IO.userError s!"{path}: {name}: {e}")
            cur := (name, newText) :: cur.filter (·.1 != name)
  IO.println s!"accepted {ok}, rejected {bad}"
  return 0
