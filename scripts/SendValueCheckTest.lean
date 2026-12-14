import Fe.Sonatina.Link2.SendValueCheck
import Fe.Sonatina.Link2.Read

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

def main : IO Unit := do
  let mut ok := true
  ok := (← testOne "WETH9 -O1v" "/home/sean/code/fe-correctness-scratch/provable-pipeline/s4/v25/e2e-o1v-targets/WETH9" "WETH9") && ok
  ok := (← testOne "WETH9 -O0" "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/WETH9" "WETH9") && ok
  ok := (← testOne "Account -O0" "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/erc4337" "Account") && ok
  ok := (← testOne "Bank -O0" "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/wei_units" "Bank") && ok
  if !ok then IO.Process.exit 1
