import Fe.Sonatina.Link2.SendValueCheck
import Fe.Sonatina.Link2.Read

/-!
# `sendValueOk` on real `send_value` plans

`lake lean scripts/SendValueCheckTest.lean -- --run scripts/SendValueCheckTest.lean CORPUS` (or the corpus in
`FE_LINK2_CORPUS`); the landing stage `link2census` runs it.
-/

open Lean Fe.IR Fe.Link2 Fe.Link2.SendValue Fe.Sonatina.H

def testOne (label : String) (dir : System.FilePath) (name : String) : IO Bool := do
  let libText ← IO.FS.readFile (dir / "spec-ir.library.json")
  let progText ← IO.FS.readFile (dir / s!"{name}.spec-ir.json")
  let sideText ← IO.FS.readFile (dir / s!"{name}.sidecar.json")
  let l2Text ← IO.FS.readFile (dir / s!"{name}.link2.json")
  let .ok linked := Program.link libText progText | throw <| IO.userError "link failed"
  let .ok U := Fe.Sonatina.Stage3.Place.Select.moduleOfUnoptimized sideText | throw <| IO.userError "sidecar failed"
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let .ok entries := Read.planOf linked.program keys.get? (Fe.IR.Link.resolve tkeys keys) U.module l2Text | throw <| IO.userError "planOf failed"
  match entries.lookup "send_value" with
  | some (.ok r) =>
    let ok := sendValueOk linked.program U.module [("send_value", 32)] r
    IO.println s!"[{if ok then "PASS" else "FAIL"}] {label}: sendValueOk = {ok}"
    return ok
  | _ =>
    IO.println s!"[FAIL] {label}: send_value unread"
    return false

/-- The corpus: the first argument, or else the environment variable `FE_LINK2_CORPUS`: a directory with `top265-O0/` and
    `e2e-O1v/` (the landing tools' `LAND_CORPUS`). -/
def corpusRoot (args : List String) : IO System.FilePath := do
  let some root := args.head? <|> (← IO.getEnv "FE_LINK2_CORPUS")
    | throw <| IO.userError "no corpus: give its directory as the argument or in FE_LINK2_CORPUS"
  for d in ["top265-O0", "e2e-O1v"] do
    unless ← (System.FilePath.mk root / d).isDir do throw <| IO.userError s!"no directory {d} in the corpus {root}"
  return root

def main (args : List String) : IO Unit := do
  let root ← corpusRoot args
  let mut ok := true
  ok := (← testOne "WETH9 -O1v" (root / "e2e-O1v" / "WETH9") "WETH9") && ok
  ok := (← testOne "WETH9 -O0" (root / "top265-O0" / "WETH9") "WETH9") && ok
  ok := (← testOne "Account -O0" (root / "top265-O0" / "erc4337") "Account") && ok
  ok := (← testOne "Bank -O0" (root / "top265-O0" / "wei_units") "Bank") && ok
  if !ok then IO.Process.exit 1
