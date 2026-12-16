import Fe.Sonatina.Link2.RevertErrorCheck
import Fe.Sonatina.Link2.Read

/-!
# `revertErrorOk` on real `revert_error` plans

`lake lean scripts/RevertErrorCheckTest.lean -- --run scripts/RevertErrorCheckTest.lean CORPUS` (or the corpus in
`FE_LINK2_CORPUS`); the landing stage `link2census` runs it.  Exit status 1 when a plan listed as accepted is refused, unread or
gone.  A plan listed as not accepted yet may become accepted (`GAIN`: then list it so).
-/

open Lean Fe.IR Fe.Link2 Fe.Link2.RevertError Fe.Sonatina.H

/-- The `revert_error` plans of a contract: those that must be accepted, those not accepted yet. -/
def testDir (label : String) (dir : System.FilePath) (name : String) (accepted : List String) (notYet : List String) : IO Bool := do
  let libText ← IO.FS.readFile (dir / "spec-ir.library.json")
  let progText ← IO.FS.readFile (dir / s!"{name}.spec-ir.json")
  let sideText ← IO.FS.readFile (dir / s!"{name}.sidecar.json")
  let l2Text ← IO.FS.readFile (dir / s!"{name}.link2.json")
  let .ok linked := Program.link libText progText | throw <| IO.userError s!"link failed: {label}"
  let .ok U := Fe.Sonatina.Stage3.Place.Select.moduleOfUnoptimized sideText | throw <| IO.userError s!"sidecar failed: {label}"
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let .ok entries := Read.planOf linked.program keys.get? (Fe.IR.Link.resolve tkeys keys) U.module l2Text | throw <| IO.userError s!"planOf failed: {label}"
  let mut good := true
  let mut seen : List String := []
  for (sym, res) in entries do
    if (sym.splitOn "revert_error").length > 1 then
      seen := sym :: seen
      let (ok, what) := match res with
        | .ok r => (revertErrorOk linked.program U.module [(r.symbol, 64)] r, s!"params={r.params.length}")
        | .error e => (false, s!"unread: {e}")
      let must := accepted.contains sym
      let tag := if ok then (if must then "PASS" else "GAIN")
        else if !must && notYet.contains sym then "NOT YET" else "FAIL"
      if tag == "FAIL" then good := false
      IO.println s!"[{tag}] {label} {sym} {what}"
  for sym in accepted ++ notYet do
    unless seen.contains sym do
      good := false
      IO.println s!"[FAIL] {label} {sym}: no such plan"
  return good

/-- The corpus: the first argument, or else the environment variable `FE_LINK2_CORPUS`: a directory with `top265-O0/` and
    `e2e-O1v/` (the landing tools' `LAND_CORPUS`). -/
def corpusRoot (args : List String) : IO System.FilePath := do
  let some root := args.head? <|> (← IO.getEnv "FE_LINK2_CORPUS")
    | throw <| IO.userError "no corpus: give its directory as the argument or in FE_LINK2_CORPUS"
  for d in ["top265-O0", "e2e-O1v"] do
    unless ← (System.FilePath.mk root / d).isDir do throw <| IO.userError s!"no directory {d} in the corpus {root}"
  return root

def main (args : List String) : IO UInt32 := do
  let root ← corpusRoot args
  let one := ["revert_error"]
  -- label, directory, contract, accepted, not accepted yet
  let targets : List (String × System.FilePath × String × List String × List String) := [
    ("WETH9 -O1v", root / "e2e-O1v" / "WETH9", "WETH9", one, []),
    ("WETH9 -O0", root / "top265-O0" / "WETH9", "WETH9", one, []),
    ("Probe (0-field)", root / "top265-O0" / "event_zero_fields", "Probe", one, []),
    ("Implementation", root / "top265-O0" / "forward_delegatecall", "Implementation", one, []),
    ("Box (multicall)", root / "top265-O0" / "multicall", "Box",
      ["revert_error__g6774", "revert_error__geb2e", "revert_error__gaed0"], []),
    ("Forwarder (0-field)", root / "top265-O0" / "revert_helpers", "Forwarder", one, []),
    ("Mock (revert_helpers)", root / "top265-O0" / "revert_helpers", "Mock", [],
      ["revert_error__g8a30", "revert_error__gd681"]),
    ("Heaps (0-field)", root / "top265-O0" / "storage_heap", "Heaps", one, []),
    ("Viewer (Panic)", root / "top265-O0" / "abi_array_view", "Viewer", one, []),
    ("C (abi_struct)", root / "top265-O0" / "abi_struct", "C", one, []),
    ("Arr (Panic)", root / "top265-O0" / "dyn_array_get", "Arr", one, []),
    ("VecContract (Panic)", root / "top265-O0" / "mem_vec", "VecContract", one, [])
  ]
  let mut ok := true
  for (lbl, dir, nm, accepted, notYet) in targets do
    ok := (← testDir lbl dir nm accepted notYet) && ok
  return if ok then 0 else 1
