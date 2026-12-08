import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.Read

/-!
# Link 2's checker on a corpus (tip T4a)

`lake lean scripts/Link2Census.lean -- --run scripts/Link2Census.lean ROOT…`: for each lowering record
(`<C>.link2.json`) under each `ROOT`, with the same compile's spec IR (`<C>.spec-ir.json`, `spec-ir.library.json`) and
sidecar (`<C>.sidecar.json`, its module `ir_unoptimized`) beside it, read the plans (`Link2.Read.planOf`) and ask the
checker, tab separated:

- `plan` path, symbol, origin (`body`, or the entry function's kind), `read` or `unread`, the classes the plan names
  (or, unread, why), `checkFn`'s verdict for a body plan that reads (`true`, `false`, `-` otherwise), the first reason
  `checkFn` refuses (`whyFn`, the checker's own order), what the body needs beyond slice S1 (`needsOf`);
- `arm` path, arm index, name, `true`/`false` (B5, `recvOk`, the arm covered), the first reason, then the functions
  the arm's ABI function reaches by calls in U: how many, how many unread, how many read and refused, and the
  categories of what blocks them (gap kinds, refusal categories);
- `init` path, `true`/`false` (B1, B2, `initOk`), the first reason;
- `check` path, `Link2.check` with no arm left out, and with the arms B5 refuses left out (`true`/`false`);
- `mismatch` path, symbol: `whyFn` and `checkFn` disagree (a consistency check of this script's mirror; none expected);
- `error` path, why the files do not read.

Per `ROOT`, the counts follow (`#` lines), each tally largest first.  `whyFn`, `recvWhy` and `initWhy` mirror
`shapeOf`, `recvOk` and `initOk` step by step to name the first refusal; the verdicts printed are the checker's own.
-/

open Lean Fe.IR Fe.Link2 Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-! ## Names of what a body holds -/

/-- The last component of `repr x`: a constructor's name. -/
def ctorName {α : Type} [Repr α] (x : α) : String :=
  let s := ((reprStr x).takeWhile (· != ' ')).toString
  (s.splitOn ".").getLast?.getD s

def baseName : PlaceBase → String
  | .root _ => "root"
  | .capabilityTarget _ => "capabilityTarget"
  | .deref _ => "deref"

def binName : Fe.IR.BinOp → String
  | .add o => s!"add {ctorName o}"
  | .sub o => s!"sub {ctorName o}"
  | .mul o => s!"mul {ctorName o}"
  | .div o => s!"div {ctorName o}"
  | .pow o => s!"pow {ctorName o}"
  | .comp c => s!"comp {ctorName c}"
  | op => ctorName op

def calleeName (P : Program) (f : FuncId) : String :=
  match P.funcs[f]? with
  | some func =>
    match func.kind with
    | .intrinsic (.builtin b) .. => s!"builtin {ctorName b}"
    | .intrinsic (.numeric _) .. => "numeric intrinsic"
    | .intrinsic .bitcast .. => "bitcast"
    | .intrinsic (.contractMetadata ..) .. => "contract metadata"
    | .body _ proj _ _ _ => if proj then "projection" else "body"
  | none => "unknown"

def exprName (P : Program) : Fe.IR.Expr → String
  | .forward _ => "forward"
  | .projectValue .. => "projectValue"
  | .load p _ => s!"load {baseName p.base}{if p.path.isEmpty then "" else " path"}"
  | .borrow p k _ => s!"borrow {ctorName k} {baseName p.base}"
  | .makeView p _ => s!"makeView {baseName p.base}"
  | .structuralRepack .. => "structuralRepack"
  | .codeRegionRef .. => "codeRegionRef"
  | .const c => s!"const {ctorName c}"
  | .unary op _ => s!"unary {ctorName op}"
  | .binary op _ _ => s!"binary {binName op}"
  | .pointerCast .. => "pointerCast"
  | .scalarCast .. => "scalarCast"
  | .arrayRepeat .. => "arrayRepeat"
  | .aggregateMake .. => "aggregateMake"
  | .enumMake .. => "enumMake"
  | .getEnumTag .. => "getEnumTag"
  | .isEnumVariant .. => "isEnumVariant"
  | .codeRegionOffset .. => "codeRegionOffset"
  | .codeRegionLen .. => "codeRegionLen"
  | .call _ f _ _ => s!"call {calleeName P f}"

def stmtName (P : Program) (st : Statement) : String :=
  match st.kind with
  | .define _ e => exprName P e
  | .store p _ => s!"store {baseName p.base}{if p.path.isEmpty then "" else " path"}"
  | .«end» _ => "end"
  | .checkIndex .. => "checkIndex"
  | .drop _ => "drop"

def termName : Terminator → String
  | .goto t => if t.args.isEmpty then "goto" else "goto args"
  | t => ctorName t

/-- What a body needs beyond slice S1's templates (A1–A6): its statement and terminator kinds S1 has no template for,
    more than one block, drop elaboration. -/
def needsOf (P : Program) (b : Body) : List String :=
  let s1 := ["forward", "const value", "const ref", "load root", "store root"]
  let stmts := b.blocks.toList.flatMap fun blk => blk.statements.toList.map (stmtName P)
  let terms := b.blocks.toList.map (termName ·.terminator)
  let extra := (stmts.filter (!s1.contains ·)) ++ (terms.filter (· != "return"))
  let dedup := extra.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  (if b.blocks.size > 1 then ["blocks"] else []) ++
    (if b.drops.any (!·.updates.isEmpty) then ["drop flags"] else []) ++ dedup

/-! ## The first refusal, in the checker's order -/

/-- `segsOf`'s refusal. -/
def segsWhy (r : FnRec) (bu : Nat) (body : List HStmt) : List Statement → Nat → Option String
  | [], pos =>
    if pos = body.length then none
    else some s!"ranges: instructions from {pos} of block {bu} carry no statement of the entry block"
  | st :: sts, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ pos + 1 then segsWhy r bu body sts z
      else if b' ≠ bu then some s!"ranges: an entry-block statement in another U block"
      else if z > pos + 1 then some s!"ranges: a statement of more than one instruction"
      else some s!"ranges: not in order"
    | some [] => some "ranges: a statement with no range"
    | some _ => some "ranges: a statement over several ranges"
    | none => some "ranges: a statement the plan omits"

/-- `segsOk`'s refusal: the first statement no template takes. -/
def segsOkWhy (P : Program) (b : Body) (r : FnRec) : List ValueId → List Nat → List (Statement × List HStmt) →
    Option String
  | _, _, [] => none
  | dN, dU, (st, seg) :: rest =>
    match stmtOk P b r dN dU st seg with
    | some p => segsOkWhy P b r p.1 p.2 rest
    | none => some s!"statement: {stmtName P st} ({seg.length} instructions)"

/-- `shapeOf`'s first refusal, `none` when it accepts. -/
def whyFn (P : Program) (U : HModule) (r : FnRec) : Option String := do
  let some f := U.func? r.symbol | return "no U function"
  let some fid := r.func? | return "synthetic"
  let some func := P.funcs[fid]? | return "no function"
  let some body := func.body? | return "intrinsic"
  let some pro := f.blocks.head? | return "no block"
  let some bUid := jump? pro.term | return "prologue: no jump"
  let some bU := f.block? bUid | return "prologue: jumps nowhere"
  let some blkN := body.blocks[body.entry]? | return "no entry block"
  let some segs := segsOf r bUid bU.body blkN.statements.toList 0 |
    return (segsWhy r bUid bU.body blkN.statements.toList 0).getD "ranges"
  let some d := segsOk P body r (inputTargets body) (f.params.map (·.1)) segs |
    return (segsOkWhy P body r (inputTargets body) (f.params.map (·.1)) segs).getD "statement"
  if entryOk P body r f.params = false then return "entry"
  if pro.phis ≠ [] then return "prologue: phis"
  if pro.body.isEmpty = false then return "prologue: instructions"
  if r.prologue ≠ [] then return "prologue: slot objects"
  if r.helpers ≠ [] then return "helper blocks"
  if r.phis ≠ [] then return "phis"
  if r.blocks ≠ [(body.entry, [bUid])] then return "blocks: more than one"
  if bU.phis ≠ [] then return "block phis"
  if termOk P body r d.1 blkN.terminator bU.term = false then return s!"terminator: {termName blkN.terminator}"
  none

/-- The category of a refusal: its text up to the first parenthesis. -/
def category (s : String) : String := ((s.splitOn " (").headD s).trimAscii.toString

/-- `entryCallOk`'s refusal. -/
def callWhy (P : Program) (M : HModule) (fns : List FnRec) (func : FuncId) (effects : Array EntryEffect)
    (g : String) (os : List Fe.Sonatina.Operand) : Option String :=
  match recOf fns g with
  | some r =>
    if r.func? ≠ some func then some "callee: another body"
    else if r.arity != 0 then some "callee: takes arguments"
    else if !effectArgsOk P effects r.params os then some "callee: effect arguments"
    else if !checkFn P M r then some s!"callee: {(whyFn P M r).getD "?"}"
    else none
  | none => some "callee: no record"

/-- `recvOk`'s first refusal. -/
def recvWhy (P : Program) (M : HModule) (fns : List FnRec) (i : Nat) (w : String) : Option String :=
  match P.contract.runtime.arms[i]? with
  | some arm =>
    if arm.decode.isSome then some "decodes"
    else if arm.returnValue.isSome then some "returns a value"
    else if !rootEmpty P then some "root provider holds data"
    else if !arm.effects.toList.all (fun e => (effectSlot? P e).isSome) then some "effect: no field slot"
    else if !synthOk fns w (.recvAbi i) then some "ABI function: no record"
    else match M.func? w with
      | some f =>
        match entryStart? f arm.payable with
        | some bC =>
          match f.block? bC with
          | some ⟨_, [], [⟨[], .base (.call g os)⟩], .base (.evmReturn (.imm 256 0) (.imm 256 0))⟩ =>
            callWhy P M fns arm.func arm.effects g os
          | _ => some "ABI function: shape"
        | none => some "ABI function: no prologue or guard"
      | none => some "ABI function: none"
  | none => some "no arm"

/-- `initOk`'s first refusal. -/
def initWhy (P : Program) (M : HModule) (entry : String) (fns : List FnRec) : Option String :=
  if P.contract.init.decode.isSome then some "decodes"
  else if P.contract.codeSlotCount != 0 then some "immutables"
  else if !P.contract.init.effects.toList.all (fun e => (effectSlot? P e).isSome) then some "effect: no field slot"
  else match (M.func? entry).bind initRoot? with
    | some (abi, _) =>
      if !synthOk fns entry .initRoot then some "root: no record"
      else match initAbi? P M fns abi with
        | some user => if synthOk fns abi (.initAbi user) then none else some "ABI function: no record"
        | none =>
          match M.func? abi with
          | some f =>
            match entryStart? f P.contract.init.payable with
            | some bC =>
              match f.block? bC with
              | some ⟨_, [], [], .base (.ret [])⟩ => some "init omitted, body not empty"
              | some ⟨_, [], [⟨[], .base (.call g os)⟩], .base (.ret [])⟩ =>
                callWhy P M fns P.contract.init.func P.contract.init.effects g os
              | _ => some "ABI function: shape"
            | none => some "ABI function: no prologue or guard"
          | none => some "ABI function: none"
    | none => some "root: shape"

/-! ## The ABI functions of the arms, and what they reach -/

/-- The ABI function of each arm the dispatch runs, by the arm's index. -/
def armAbis (P : Program) (M : HModule) (entry : String) : List (Nat × String) := Id.run do
  let some f := M.func? entry | return []
  let some (bD, cases) := runtimeRoot? f | return []
  let arms := P.contract.runtime.arms.toList
  let mut out := []
  for (arm, i) in arms.zipIdx do
    let b? := if arm.fallback then some bD else
      (cases.find? fun c => match c.1, arm.selector with
        | .imm 32 k, some k' => k == k'
        | _, _ => false).map (·.2)
    if let some b := b? then
      if let some w := callArm? f b then out := out ++ [(i, w)]
  return out

/-- The functions `g` calls. -/
def callees (f : HFunc) : List String :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.inst with
    | .base (.call g _) => some g
    | _ => none

/-- The functions reachable from `g` by calls, `g` first. -/
def reach (M : HModule) (g : String) : List String := Id.run do
  let mut seen := [g]
  let mut todo := [g]
  for _ in [0:M.funcs.length] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for c in (M.func? x).map callees |>.getD [] do
        unless seen.contains c do
          seen := seen ++ [c]
          todo := todo ++ [c]
  return seen

/-! ## A contract -/

/-- A tally: each key with its count. -/
abbrev Tally := Std.HashMap String Nat

def Tally.add (t : Tally) (k : String) (n : Nat := 1) : Tally := t.insert k (t.getD k 0 + n)

def Tally.lines (t : Tally) (what : String) : List String :=
  (t.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))).toList.map fun (k, n) => s!"#   {what}\t{n}\t{k}"

structure Counts where
  contracts : Nat := 0
  errors : Nat := 0
  plans : Nat := 0
  bodyPlans : Nat := 0
  read : Nat := 0
  bodyRead : Nat := 0
  accepted : Nat := 0
  mismatches : Nat := 0
  arms : Nat := 0
  armsOk : Nat := 0
  armsReachRead : Nat := 0
  armsReachAccepted : Nat := 0
  inits : Nat := 0
  checkAll : Nat := 0
  checkSome : Nat := 0
  unread : Tally := {}
  refused : Tally := {}
  needs : Tally := {}
  armWhy : Tally := {}
  armBlock : Tally := {}
  armOnly : Tally := {}
  initWhy : Tally := {}

/-- The classes a plan names (`Class` constructors, the unsupported ones by kind). -/
def classesOf (p : Json) : List String :=
  let rec go (j : Json) : List String :=
    match j with
    | .str "erased" => ["erased"]
    | .obj kvs => match kvs.toList with
      | [("word", _)] => ["word"]
      | [("stateRef", _)] => ["stateRef"]
      | [("unsupported", k)] => [s!"unsupported {k.compress}"]
      | _ => []
    | _ => []
  let ps := ((p.getObjValD "params").getArr?.toOption.getD #[]).toList.flatMap fun q => go (q.getObjValD "class")
  let os := (((p.getObjValD "origin").getObjValD "body").getObjValD "params").getArr?.toOption.getD #[]
  let all := ps ++ os.toList.flatMap go ++ go (p.getObjValD "ret")
  all.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def tab (s : String) : String := s.replace "\t" " "

/-- Read one contract and print its lines. -/
def contract (path : System.FilePath) (c : Counts) : IO Counts := do
  let dir := path.parent.getD "."
  let name := ((path.fileName.getD "").dropEnd ".link2.json".length).toString
  let files := (dir / s!"{name}.spec-ir.json", dir / "spec-ir.library.json", dir / s!"{name}.sidecar.json")
  let mut c := { c with contracts := c.contracts + 1 }
  let text ← IO.FS.readFile path
  let libText ← IO.FS.readFile files.2.1
  let progText ← IO.FS.readFile files.1
  let sideText ← IO.FS.readFile files.2.2
  let linked ← match Program.link libText progText with
    | .ok l => pure (some l)
    | .error e => IO.println s!"error\t{path}\tspec ir: {tab e}"; pure none
  let U ← match Select.moduleOfUnoptimized sideText with
    | .ok u => pure (some u)
    | .error e => IO.println s!"error\t{path}\tsidecar: {tab e}"; pure none
  let some linked := linked | return { c with errors := c.errors + 1 }
  let some U := U | return { c with errors := c.errors + 1 }
  let P := linked.program
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let plans ← match Read.planOf keys.get? text with
    | .ok ps => pure ps
    | .error e => IO.println s!"error\t{path}\trecord: {tab e}"; return { c with errors := c.errors + 1 }
  let jsonPlans := ((Json.parse text).toOption.map fun j => (j.getObjValD "plans").getArr?.toOption.getD #[]).getD #[]
  let fns := plans.filterMap (·.2.toOption)
  let M := U.module
  -- per plan
  let mut status : Std.HashMap String (Option String) := {}  -- none: accepted; some why
  for ((sym, r), j) in plans.zip jsonPlans.toList do
    let isBody := (j.getObjValD "origin").getObjValD "body" != .null
    let kind := if isBody then "body" else ((j.getObjValD "origin").getObjValD "synthetic").compress
    let cls := ", ".intercalate (classesOf j)
    c := { c with plans := c.plans + 1, bodyPlans := c.bodyPlans + (if isBody then 1 else 0) }
    match r with
    | .error e =>
      let gaps := if e.startsWith "gaps: " then (((e.drop 6).toString.splitOn ", ").foldl
        (fun acc x => if acc.contains x then acc else acc ++ [x]) []) else [e]
      for g in gaps do c := { c with unread := c.unread.add g }
      status := status.insert sym (some s!"unread: {gaps.headD e}")
      IO.println s!"plan\t{path}\t{sym}\t{kind}\tunread\t{tab e}\t-\t\t"
    | .ok r =>
      c := { c with read := c.read + 1, bodyRead := c.bodyRead + (if isBody then 1 else 0) }
      if isBody then
        let ok := checkFn P M r
        let why := whyFn P M r
        if ok != why.isNone then
          c := { c with mismatches := c.mismatches + 1 }
          IO.println s!"mismatch\t{path}\t{sym}\t{ok}\t{why}"
        let needs := match r.func? with
          | some fid => match (P.funcs[fid]?).bind Func.body? with
            | some b => needsOf P b
            | none => []
          | none => []
        if ok then c := { c with accepted := c.accepted + 1 }
        else c := { c with refused := c.refused.add (category (why.getD "?")) }
        for n in needs do c := { c with needs := c.needs.add n }
        status := status.insert sym (if ok then none else some (category (why.getD "?")))
        IO.println s!"plan\t{path}\t{sym}\t{kind}\tread\t{cls}\t{ok}\t{tab (why.getD "")}\t{", ".intercalate needs}"
      else
        status := status.insert sym none
        IO.println s!"plan\t{path}\t{sym}\t{kind}\tread\t{cls}\t-\t\t"
  -- per arm
  let abis := armAbis P M U.runtimeEntry
  let mut refusedArms : List Nat := []
  for (arm, i) in P.contract.runtime.arms.toList.zipIdx do
    c := { c with arms := c.arms + 1 }
    match abis.lookup i with
    | none =>
      refusedArms := refusedArms ++ [i]
      c := { c with armWhy := c.armWhy.add "no ABI function in the dispatch" }
      IO.println s!"arm\t{path}\t{i}\t{arm.name}\tfalse\tno ABI function in the dispatch"
    | some w =>
      let ok := recvOk P M fns i w
      let why := if ok then "" else (recvWhy P M fns i w).getD "?"
      unless ok do refusedArms := refusedArms ++ [i]
      c := { c with armsOk := c.armsOk + (if ok then 1 else 0) }
      unless ok do c := { c with armWhy := c.armWhy.add (category why) }
      let fs := (reach M w).drop 1
      let blocks := fs.filterMap fun g => match status.get? g with
        | some (some why) => some why
        | some none => none
        | none => some "no plan"
      let unread := blocks.filter (·.startsWith "unread")
      let cats := blocks.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
      for k in cats do c := { c with armBlock := c.armBlock.add k }
      if cats.length == 1 then c := { c with armOnly := c.armOnly.add (cats.headD "") }
      c := { c with armsReachRead := c.armsReachRead + (if unread.isEmpty then 1 else 0) }
      c := { c with armsReachAccepted := c.armsReachAccepted + (if blocks.isEmpty then 1 else 0) }
      IO.println s!"arm\t{path}\t{i}\t{arm.name}\t{ok}\t{tab why}\t{fs.length}\t{unread.length}\t{blocks.length - unread.length}\t{tab (", ".intercalate cats)}"
  -- init, and the whole check
  let iok := initOk P M U.initEntry fns
  let iwhy := if iok then "" else (initWhy P M U.initEntry fns).getD "?"
  c := { c with inits := c.inits + (if iok then 1 else 0), initWhy := if iok then c.initWhy else c.initWhy.add (category iwhy) }
  IO.println s!"init\t{path}\t{iok}\t{tab iwhy}"
  let all := check P U ⟨fns, []⟩
  let part := check P U ⟨fns, refusedArms⟩
  c := { c with checkAll := c.checkAll + (if all then 1 else 0), checkSome := c.checkSome + (if part then 1 else 0) }
  IO.println s!"check\t{path}\t{all}\t{part}\t{refusedArms.length}"
  return c

def recordsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".link2.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut c : Counts := {}
    for p in ← recordsUnder root do
      c ← contract p c
    IO.println s!"# {root}: {c.contracts} contracts, {c.errors} not read"
    IO.println s!"# plans {c.plans} (bodies {c.bodyPlans}); read {c.read} (bodies {c.bodyRead}); checkFn accepts {c.accepted}; mismatches {c.mismatches}"
    for l in c.unread.lines "unread" do IO.println l
    for l in c.refused.lines "refused" do IO.println l
    for l in c.needs.lines "needs" do IO.println l
    IO.println s!"# arms {c.arms}: B5 accepts {c.armsOk}; reach all read {c.armsReachRead}; reach all accepted {c.armsReachAccepted}"
    for l in c.armWhy.lines "arm refused" do IO.println l
    for l in c.armBlock.lines "arm reach blocked" do IO.println l
    for l in c.armOnly.lines "arm reach blocked only" do IO.println l
    IO.println s!"# inits {c.contracts - c.errors}: accepted {c.inits}"
    for l in c.initWhy.lines "init refused" do IO.println l
    IO.println s!"# check: nothing left out {c.checkAll}; refused arms left out {c.checkSome}"
