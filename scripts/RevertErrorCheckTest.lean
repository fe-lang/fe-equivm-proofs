import Fe.Sonatina.Link2.RevertErrorCheck
import Fe.Sonatina.Link2.Read

open Lean Fe.IR Fe.Link2 Fe.Link2.RevertError Fe.Sonatina.H

def testDir (label : String) (dir : System.FilePath) (name : String) : IO Unit := do
  let libText ← IO.FS.readFile (dir / "spec-ir.library.json")
  let progText ← IO.FS.readFile (dir / s!"{name}.spec-ir.json")
  let sideText ← IO.FS.readFile (dir / s!"{name}.sidecar.json")
  let l2Text ← IO.FS.readFile (dir / s!"{name}.link2.json")
  let .ok linked := Program.link libText progText | throw <| IO.userError s!"link failed: {label}"
  let .ok U := Fe.Sonatina.Stage3.Place.Select.moduleOfUnoptimized sideText | throw <| IO.userError s!"sidecar failed: {label}"
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let .ok entries := Read.planOf linked.program keys.get? (Fe.IR.Link.resolve tkeys keys) U.module l2Text | throw <| IO.userError s!"planOf failed: {label}"
  for (sym, res) in entries do
    if (sym.splitOn "revert_error").length > 1 then
      match res with
      | .ok r =>
        let ok := revertErrorOk linked.program U.module [(r.symbol, 64)] r
        IO.println s!"[{if ok then "PASS" else "FAIL"}] {label} {sym} params={r.params.length}"
      | .error e =>
        IO.println s!"[UNREAD] {label} {sym}: {e}"

def main : IO Unit := do
  let targets : List (String × System.FilePath × String) := [
    ("WETH9 -O1v", "/home/sean/code/fe-correctness-scratch/provable-pipeline/s4/v25/e2e-o1v-targets/WETH9", "WETH9"),
    ("WETH9 -O0", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/WETH9", "WETH9"),
    ("Probe (0-field)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/event_zero_fields", "Probe"),
    ("Implementation (Rejected)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/forward_delegatecall", "Implementation"),
    ("Box (multicall)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/multicall", "Box"),
    ("Forwarder (0-field)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/revert_helpers", "Forwarder"),
    ("Mock (revert_helpers)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/revert_helpers", "Mock"),
    ("Heaps (0-field)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/storage_heap", "Heaps"),
    ("Viewer (Panic)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/abi_array_view", "Viewer"),
    ("C (abi_struct)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/abi_struct", "C"),
    ("Arr (Panic)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/dyn_array_get", "Arr"),
    ("VecContract (Panic)", "/home/sean/code/fe-correctness-scratch/provable-pipeline/corpus-v25/top265-O0/mem_vec", "VecContract")
  ]
  for (lbl, dir, nm) in targets do
    testDir lbl dir nm
