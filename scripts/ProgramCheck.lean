import Fe.Sonatina.Link2.ProgramOk.Check
import Fe.IR.Json
import Fe.IR.Check

/-!
# The program check on a corpus

`lake lean scripts/ProgramCheck.lean -- --run scripts/ProgramCheck.lean ROOT…`: for each contract file
(`<C>.spec-ir.json`) under each `ROOT`, with the library file beside it (`*library.json`), link the program
and evaluate `programOk`, `selectorsOk` and fe-spec's `Program.check`.  Each part that refuses is printed
with its reason, tab separated (`refused` path, part, reason); `error` lines are files that do not link.
The reasons are found with the functions `programOk` is made of; `mismatch` says that they and its verdict
disagree (none expected).  The exit code is 0 only if nothing was refused.
-/

open Lean Fe.IR Fe.Sem Fe.Link2.ProgramOk

def laneText : Option Lane → String
  | none => ""
  | some l => s!" bytes {l.offset}..{l.offset + l.width}{if l.shared then " shared" else ""}"

def Fe.Link2.ProgramOk.Placed.text (prog : Program) (p : Placed) : String :=
  s!"{tyName prog p.ty} at {(reprStr p.space).splitOn "." |>.getLast!} {p.slot}+{slotsOf prog p.ty}{laneText p.lane}"

/-- The pairs of `placed` that are not apart. -/
def overlaps (prog : Program) : List Placed → List String
  | [] => []
  | a :: rest => (rest.filter (!apart prog a ·)).map (fun b => s!"{a.text prog} overlaps {b.text prog}") ++
      overlaps prog rest

def typeReasons (prog : Program) (ty : TypeId) (info : TypeInfo) : List String :=
  match info.storage with
  | none => []
  | some layout =>
    if stateTypeOk prog ty info layout then [] else
    let parts := ((fieldTys info).map (·.toList)).getD []
    let places := ((layout.fields).map (·.toList)).getD []
    let why := ((parts.zip places).zipIdx.filterMap fun ((part, p), i) =>
        if !hasStorage prog part then some s!"part {i} ({tyName prog part}) has no storage layout"
        else if p.slot + slotsOf prog part > layout.slots then some s!"part {i} ends past the {layout.slots} slots"
        else if !(placementLane p).all (laneOk prog part) then
          some s!"part {i}: lane{laneText (placementLane p)} of {tyName prog part} (needs {laneNeed prog (typeFuel prog) part})"
        else none) ++
      overlaps prog (placedParts prog .storage parts places) ++
      overlaps prog (placedParts prog .transient parts places) ++
      (if laneRuns prog [] none (parts.zip places) then [] else ["lanes of one slot are not next to each other"])
    why.map (s!"type {info.name}: " ++ ·) ++
      (if why.isEmpty then [s!"type {info.name}: its slots ({layout.slots}) or widths do not fit its parts: {repr info.kind}"]
       else [])

def memoryReasons (prog : Program) : List String :=
  prog.types.toList.filterMap fun info => info.memory.bind fun layout =>
    if memTypeWF? prog info layout then none else some s!"memory of {info.name}: {repr layout} for {repr info.kind}"

def entryReasons (prog : Program) (func : FuncId) (owner : Owner) (argsTy : TypeId) (argFields : List Nat)
    (effects : List EntryEffect) : List String :=
  match planBody? prog owner func with
  | none => ["its function is no body of its kind"]
  | some (_, body) =>
    (if argsOk prog func body argsTy argFields then [] else ["arguments"]) ++
    (if effectsOk prog body effects then [] else ["effects"])

def armReasons (prog : Program) (arm : ArmPlan) : List String :=
  if armOk prog arm then [] else
  let why := entryReasons prog arm.func .recv arm.argsTy arm.argFields.toList arm.effects.toList ++
    (if arm.fallback || arm.selector.any (· < 2 ^ 32) then [] else [s!"selector {arm.selector}"]) ++
    (if arm.fallback && arm.selector.isSome then ["a fallback with a selector"] else []) ++
    (if arm.fallback || arm.decode.isSome then [] else ["no decoder"])
  (if why.isEmpty then
      [s!"decoder or result: retTy {arm.retTy}, returnValue {arm.returnValue}, body gives {resultTy? prog arm.func}"]
    else why).map (s!"arm {arm.name}: " ++ ·)

def reasons (prog : Program) : List (String × String) :=
  let arms := prog.contract.runtime.arms.toList
  let part := fun (name : String) (why : List String) => why.map (name, ·)
  part "state layout" (prog.types.toList.zipIdx.flatMap fun (info, ty) => typeReasons prog ty info) ++
  part "memory layout" (memoryReasons prog) ++
  part "field" (prog.contract.fields.toList.filterMap fun f =>
    if fieldOk prog f then none else some s!"{f.name}: {repr f} of {tyName prog f.ty}") ++
  part "field overlap" (overlaps prog ((stateFields prog).map (placedField prog)) ++
    if codeApart (codeFields prog) then [] else ["immutable fields share a code word"]) ++
  part "collection" ((collections prog).eraseDups.filterMap fun ty =>
    if collectionOk prog ty then none else some (tyName prog ty)) ++
  part "init" (if initOk prog prog.contract.init then [] else
    let i := prog.contract.init
    "init's plan" :: entryReasons prog i.func .init i.argsTy i.argFields.toList i.effects.toList) ++
  part "arm" (arms.flatMap (armReasons prog)) ++
  part "selectors" (if distinct (selectors arms) then [] else [s!"two arms with one selector: {selectors arms}"]) ++
  part "fallback" (if (arms.filter (·.fallback)).length ≤ 1 then [] else ["several fallback arms"]) ++
  part "root provider" (if arms.isEmpty || prog.contract.runtime.rootProvider.isSome then [] else ["none"])

partial def contractFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.isDir) then return if dir.toString.endsWith ".spec-ir.json" then #[dir] else #[]
  let mut out := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    out := out ++ (← contractFiles entry.path)
  pure out

def main (roots : List String) : IO UInt32 := do
  let mut refused := 0
  for root in roots do
    let mut programs := 0; let mut accepted := 0; let mut signed := 0; let mut arms := 0; let mut types := 0
    for file in ← contractFiles root do
      let dir := file.parent.getD "."
      let libs := (← dir.readDir).filter (·.fileName.endsWith "library.json")
      let some lib := libs[0]? | IO.println s!"error\t{file}\tno library file"; refused := refused + 1; continue
      match Program.ofJson (← IO.FS.readFile lib.path) (← IO.FS.readFile file) with
      | .error e => IO.println s!"error\t{file}\t{e}"; refused := refused + 1
      | .ok prog =>
        programs := programs + 1
        types := types + prog.types.size
        let why := reasons prog
        for (part, reason) in why do IO.println s!"refused\t{file}\t{part}\t{reason}"
        if why.isEmpty != programOk prog then IO.println s!"mismatch\t{file}\tprogramOk is {programOk prog}"
        let mut ok := programOk prog
        for arm in prog.contract.runtime.arms do
          arms := arms + 1
          if arm.signature.isSome then signed := signed + 1
          if !selectorOk arm then
            ok := false
            IO.println s!"refused\t{file}\tselector\t{arm.name}: {arm.signature} gives {arm.signature.map selectorOf}, not {arm.selector}"
        if let .error e := prog.check then
          ok := false
          IO.println s!"refused\t{file}\tProgram.check\t{e}"
        if ok then accepted := accepted + 1 else refused := refused + 1
    IO.println s!"# {root}: {programs} programs, {accepted} accepted; {types} types, {arms} arms, {signed} with a signature"
  return if refused == 0 then 0 else 1
