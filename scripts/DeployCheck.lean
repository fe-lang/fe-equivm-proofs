import Fe.Sonatina.Stage3.Place.Deploy

/-!
# `deployTail` on sidecars

`lake lean scripts/DeployCheck.lean -- --run scripts/DeployCheck.lean SIDECAR...`: for each
sidecar, `DEPLOY<TAB>file<TAB>accepted<TAB>K` if `Sidecar.deployTail` (`Place/Deploy.lean`) is
`some K` of it and its handover object (the constructor returns the runtime bytes followed by `K`
bytes), else `DEPLOY<TAB>file<TAB>rejected<TAB>reasons`, separated by ` | `: no runtime symbol,
the runtime bytes not at it in the init bytes (`embedsRuntime`), each init block whose terminator
`HBlock.tailOf` refuses (with the block's last statements), returning blocks that append different
lengths, the runtime bytes and `K` bytes not under `2 ^ 256`; then `DEPLOYTOTAL`.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def reasons (s : Sidecar) (h : H.Object) : List String := Id.run do
  let mut out : List String := []
  match s.runtimeSym with
  | none => out := out ++ ["no runtime symbol"]
  | some sym =>
    unless s.embedsRuntime do out := out ++ [s!"embedsRuntime false (sym {sym}, at {s.runtimeAt})"]
    let mut ks : List Nat := []
    for f in h.init.module.funcs do
      for b in f.blocks do
        match b.tailOf h.init.symbols sym f with
        | none =>
          let tail := (b.body.reverse.take 6).reverse.map fun st => reprStr st.inst
          out := out ++ [s!"{f.name} block{b.id}: {reprStr b.term} refused; last: {tail}"]
        | some (some k) => ks := ks ++ [k]
        | some none => pure ()
    if ks.eraseDups.length > 1 then
      out := out ++ [s!"returning blocks append different lengths {ks.eraseDups}"]
    if let some K := h.init.deployTail sym then
      unless (s.code "runtime").size + K < 2 ^ 256 do
        out := out ++ [s!"the runtime bytes and {K} bytes not under 2^256"]
  return out

def main (args : List String) : IO Unit := do
  let mut acc := 0
  for path in args do
    let text ← IO.FS.readFile path
    let file := (System.FilePath.mk path).fileName.getD path
    match Parse.parseSidecar text, H.Parse.objectOfSidecar text with
    | .ok s, .ok h =>
      match s.deployTail h with
      | some K =>
        acc := acc + 1
        IO.println s!"DEPLOY\t{file}\taccepted\t{K}"
      | none => IO.println s!"DEPLOY\t{file}\trejected\t{" | ".intercalate (reasons s h)}"
    | .error e, _ => IO.println s!"DEPLOY\t{file}\tunread\t{e}"
    | _, .error e => IO.println s!"DEPLOY\t{file}\thunread\t{e}"
  IO.println s!"DEPLOYTOTAL {args.length} accepted={acc}"
