import Lean.Data.Json

/-!
# The function texts just before `legalize_edge_split`, from the JSON (sidecar version 13)

For the corpus scripts and the tests that read a section's `lowering.pre_machine_steps` as JSON, not as
the reader of `S13Read.lean` does (which checks the whole record and reads the texts into objects):
`startTexts pre` composes `lowered` (every function of the section just after its selection) with the
forty-one early passes (`removed` names dropped, each step's `out` in place of the function's text,
`added` functions last), which gives, as name and text, each function as it stands before the memory
legalization, in the order the passes leave them.  Nothing is
checked here.
-/

namespace Fe.Sonatina.Stage3.Place.PreJson

open Lean

/-- The number of early passes a section's record starts with: those before `legalize_edge_split`.  The last of
    them is `post_validate_prune`; `S13Read.plEdgeSplit` is the same number. -/
def earlyCount : Nat := 41

/-- The functions of the record `pre` just before the memory legalization, each as its name and text. -/
def startTexts (pre : Json) : Except String (List (String × String)) := do
  let mut texts : List (String × String) := []
  for f in ← pre.getObjValAs? (Array Json) "lowered" do
    texts := texts ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  for p in (← pre.getObjValAs? (Array Json) "passes").toList.take earlyCount do
    let removed ← p.getObjValAs? (List String) "removed"
    texts := texts.filter fun (n, _) => !removed.contains n
    for st in ← p.getObjValAs? (Array Json) "steps" do
      for fn in ← st.getObjValAs? (Array Json) "funcs" do
        let o ← fn.getObjVal? "out"
        let name ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        texts := texts.map fun (n, t) => if n == name then (n, text) else (n, t)
    for a in ← p.getObjValAs? (Array Json) "added" do
      texts := texts ++ [(← a.getObjValAs? String "func", ← a.getObjValAs? String "text")]
  return texts

/-- The passes of the record after the early ones: the three of the memory legalization, the twenty-two of the raw
    cleanup and the five after them. -/
def laterPasses (pre : Json) : Except String (List Json) := do
  return (← pre.getObjValAs? (Array Json) "passes").toList.drop earlyCount

end Fe.Sonatina.Stage3.Place.PreJson
