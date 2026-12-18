import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.EntryInitImm
import Fe.Sonatina.Link2.Read

/-!
# Link 2's checker on a corpus (tip T4a)

`lake lean scripts/Link2Census.lean -- --run scripts/Link2Census.lean ROOT…`: for each lowering record
(`<C>.link2.json`) under each `ROOT`, with the same compile's spec IR (`<C>.spec-ir.json`, `spec-ir.library.json`) and
sidecar (`<C>.sidecar.json`, its module `ir_unoptimized`) beside it, read the plans (`Link2.Read.planOf`) and ask the
checker, tab separated:

- `plan` path, symbol, origin (`body`, or the entry function's kind), `read` or `unread`, the classes the plan names
  (or, unread, why), `checkFn`'s verdict for a body plan that reads (`true`, `false`, `-` otherwise), the first reason
  `checkFn` refuses (`whyFn`, the checker's own order), what the body needs beyond slice S1 (`needsOf`), in its live
  blocks (`liveNeedsOf`), and there less the folds (`liveNeedsAfter`, a read body plan), and whether `checkFn` accepts
  every record of the plan's `closure` (`covered`: `checkFns` over it, what `checkFn_sound` needs);
- `arm` path, arm index, name, `true`/`false` (B5, `recvOk`, the arm covered), the first reason, then the functions
  the arm's ABI function reaches by calls in U: how many, how many unread, how many read and refused, and the
  categories of what blocks them (gap kinds, refusal categories);
- `init` path, `true`/`false` (B1, B2, `initOk`), the first reason;
- `check` path, `Link2.check` with no arm left out, and with the arms B5 refuses left out (`true`/`false`);
- `mismatch` path, symbol: `whyFn` and `checkFn` disagree (a consistency check of this script's mirror; none expected);
- `fold` path, symbol, the first refusal before tip T4c1 (the plan read in N2's numbering, `stmtOk` without folds) where
  that refusal is a fold's (`foldWhy`), and the first refusal now (`accepted` if none);
- `error` path, why the files do not read.

Per `ROOT`, the counts follow (`#` lines), each tally largest first.  `whyFn`, `recvWhy` and `initWhy` mirror
`shapeOf`, `recvOk` and `initOk` step by step to name the first refusal; the verdicts printed are the checker's own.
-/

open Lean Fe.IR Fe.Link2 Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-! ## Names of what a body holds -/

/-- The last component of `repr x`: a constructor's name. -/
def ctorName {α : Type} [Repr α] (x : α) : String :=
  let s := ((reprStr x).takeWhile (!·.isWhitespace)).toString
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

/-- A known constant of a body: a `bool` or an integer. -/
abbrev Known := Std.HashMap ValueId (Bool ⊕ Int)

/-- The constant an expression is, from the constants known (W1's `const_of`). -/
def constOf (known : Known) : Fe.IR.Expr → Option (Bool ⊕ Int)
  | .const (.value (.bool _ v)) | .const (.ref _ _ (some (.bool _ v))) => some (.inl v)
  | .const (.value (.int _ v)) | .const (.ref _ _ (some (.int _ v))) => some (.inr v.val)
  | .forward src => known.get? src.value
  | .unary .not x => match known.get? x.value with
    | some (.inl c) => some (.inl !c)
    | _ => none
  | .binary (.comp op) a b => match known.get? a.value, known.get? b.value with
    | some (.inr x), some (.inr y) => some (.inl (match op with
      | .eq => x == y | .notEq => x != y | .lt => x < y | .ltEq => x ≤ y | .gt => x > y | .gtEq => x ≥ y))
    | some (.inl x), some (.inl y) => match op with
      | .eq => some (.inl (x == y))
      | .notEq => some (.inl (x != y))
      | _ => none
    | _, _ => none
  | _ => none

/-- The blocks of `b` reachable when a branch on a known constant takes its one side: W1's `live_blocks`, which
    approximates N2's folds. -/
def liveBlocks (b : Body) : List BlockId := Id.run do
  let mut known : Known := {}
  for _ in [0:3] do
    for blk in b.blocks do
      for st in blk.statements do
        if let .define r e := st.kind then
          if let some c := constOf known e then known := known.insert r c
  let mut seen : List BlockId := []
  let mut todo := [b.entry]
  for _ in [0:b.blocks.size + 1] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      if seen.contains x then continue
      seen := seen ++ [x]
      let next := match (b.blocks[x]?).map (·.terminator) with
        | some (.goto t) => [t.block]
        | some (.branch c t e) => match known.get? c.value with
          | some (.inl true) => [t.block]
          | some (.inl false) => [e.block]
          | _ => [t.block, e.block]
        | some (.matchEnum _ _ cs d) => cs.toList.map (·.target.block) ++ (d.map (·.block)).toList
        | some (.yield _ r) => [r.block]
        | _ => []
      todo := todo ++ next
  return seen

/-- `needsOf` over the live blocks. -/
def liveNeedsOf (P : Program) (b : Body) : List String :=
  let live := liveBlocks b
  let blks := (b.blocks.toList.zipIdx.filter fun (_, i) => live.contains i).map (·.1)
  let s1 := ["forward", "const value", "const ref", "load root", "store root"]
  let stmts := blks.flatMap fun blk => blk.statements.toList.map (stmtName P)
  let terms := blks.map (termName ·.terminator)
  let extra := (stmts.filter (!s1.contains ·)) ++ (terms.filter (· != "return"))
  let dedup := extra.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  (if live.length > 1 then ["blocks"] else []) ++
    (if b.drops.any (!·.updates.isEmpty) then ["drop flags"] else []) ++ dedup

/-- The N values an expression reads by value. -/
def operandsOf : Fe.IR.Expr → List ValueId
  | .forward a | .projectValue a _ | .structuralRepack a _ | .unary _ a | .pointerCast a _ | .scalarCast a _
  | .arrayRepeat _ a | .getEnumTag a | .isEnumVariant a _ => [a.value]
  | .binary _ a z => [a.value, z.value]
  | .aggregateMake _ fs | .enumMake _ _ fs | .call _ _ fs _ => fs.toList.map (·.value)
  | _ => []

/-- The value of `u` U holds as an immediate of a word class, as `known` gives it with every value defined. -/
def knownAll (P : Program) (b : Body) (r : FnRec) (u : ValueId) : Option Fe.Sem.Value :=
  match valClass P b u, r.val u with
  | some (.word bits sg), some (.imm _ x) => if 0 < bits then some (wordValue bits sg x) else none
  | _, _ => none

/-- A `define` the plan carries by no instruction with its value held as an immediate or nowhere, other than a
    builtin's call (whose code U may carry in a terminator) and the templates A3–A5: the census's upper bound on folds;
    with the evaluator's verdict (`foldOk`'s, from every immediate U holds): `none` when it accepts, else why not. -/
def foldVerdict (P : Program) (b : Body) (r : FnRec) (st : Statement) : Option (Option String) :=
  match st.kind, r.stmts.lookup st.id with
  | .define v e, some [⟨_, a, z⟩] =>
    if a == z && !(stmtName P st).startsWith "call builtin" && !(e matches .forward _ | .const _) &&
        (match r.val v with | some (.imm ..) | none => true | _ => false) then
      some <| match valClass P b v, Fold.foldP P b (knownAll P b r) e with
        | some c, some x => if heldAs r v c x then none else some "another value"
        | none, _ => some "no class"
        | some _, none =>
          if (operandsOf e).all fun u => (knownAll P b r u).isSome then some "evaluator"
          else some "an operand held in no immediate"
    else none
  | _, _ => none

/-- `liveNeedsOf` less the folds the evaluator accepts (`foldVerdict`). -/
def liveNeedsAfter (P : Program) (b : Body) (r : FnRec) : List String :=
  let live := liveBlocks b
  let blks := (b.blocks.toList.zipIdx.filter fun (_, i) => live.contains i).map (·.1)
  let s1 := ["forward", "const value", "const ref", "load root", "store root"]
  let fold := fun (st : Statement) => foldVerdict P b r st == some none
  let stmts := blks.flatMap fun blk => (blk.statements.toList.filter (!fold ·)).map (stmtName P)
  let terms := blks.map (termName ·.terminator)
  let extra := (stmts.filter (!s1.contains ·)) ++ (terms.filter (· != "return"))
  let dedup := extra.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  (if live.length > 1 then ["blocks"] else []) ++
    (if b.drops.any (!·.updates.isEmpty) then ["drop flags"] else []) ++ dedup

/-- The verdicts on the upper bound's folds of the live blocks: (statement kind, `none` or why not). -/
def foldVerdicts (P : Program) (b : Body) (r : FnRec) : List (String × Option String) :=
  let live := liveBlocks b
  let blks := (b.blocks.toList.zipIdx.filter fun (_, i) => live.contains i).map (·.1)
  blks.flatMap fun blk => blk.statements.toList.filterMap fun st => (foldVerdict P b r st).map (stmtName P st, ·)

/-! ## The first refusal, in the checker's order -/

/-- `segsOf`'s refusal. -/
def segsWhy (r : FnRec) (bu : Nat) (body : List HStmt) : List Statement → Nat → Option String
  | [], pos =>
    if pos = body.length then none
    else some s!"ranges: instructions from {pos} of block {bu} carry no statement of the entry block"
  | st :: sts, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ body.length then segsWhy r bu body sts z
      else if b' ≠ bu then some s!"ranges: an entry-block statement in another U block"
      else if z > body.length then some s!"ranges: range past end of block"
      else some s!"ranges: not in order"
    | some [] => some "ranges: a statement with no range"
    | some _ => some "ranges: a statement over several ranges"
    | none => some "ranges: a statement the plan omits"

/-- `stmtOkB`, or, if `folds` is false, `stmtOkB` before tip T4c1: without the fold kind. -/
def stmtOkT (B : Budgets) (_myBudget : Nat) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program)
    (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt)
    (zeroRet : List String := []) : Option Abs :=
  if folds then stmtOkB B P fns b r a st seg structs zeroRet
  else match st.kind with
    | .define _ (.load ..) | .store .. | .define _ (.forward _) | .define _ (.const _) =>
      stmtOkB B P fns b r a st seg structs zeroRet
    | _ => none

/-- Why `callOkB` refuses a call of a body, in its order. -/
def callOkWhy (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs)
    (st : Statement) : List HStmt → String
  | [⟨dsts, .base (.call g ops)⟩] =>
    if !(a.spent + budgetOf B g ≤ myBudget) then "budget"
    else match st.kind, recOf fns g with
    | .define v (.call _ f args effs), some r' =>
      if r'.func? ≠ some f then "callee: another body"
      else if args.size ≠ r'.arity then "arity"
      else if ops.length ≠ r'.params.length then "U arguments"
      else if !args.all (fun o => (a.cls o.value).isSome) then "argument undefined"
      else if !effs.all (fun e => (effectArgSrc P b r a e).isSome) then "effect arguments"
      else if !(r'.params.zip ops).all (fun (p, o) => callParamOk P b r a args effs p o) then "argument not held"
      else if !(v < b.values.size) then "result"
      else if valClass P b v ≠ some r'.ret then "result class"
      else match dsts with
        | [] => if valIs r v none then "?" else "result held"
        | [(y, _)] => if y ∈ a.dU then "result bound" else if !valIs r v (some (.var y)) then "result held" else "?"
        | _ => "results"
    | .define _ (.call ..), none => "callee: no record"
    | _, _ => "not a call"
  | [] => "no U instruction"
  | [_] => "U: not a call"
  | _ => "U: several"

/-- `segsOkB`'s refusal: the first statement no template takes. -/
def segsOkWhy (B : Budgets) (myBudget : Nat) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program)
    (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (segs : List (Statement × List HStmt))
    (zeroRet : List String := []) : Option String :=
  match segs with
  | [] => none
  | (st, seg) :: rest =>
    match stmtOkT B myBudget structs folds P fns b r a st seg zeroRet with
    | some a' => segsOkWhy B myBudget structs folds P fns b r a' rest zeroRet
    | none =>
      let why := match st.kind with
        | .define _ (.call _ f _ _) => match P.funcs[f]? with
          | some func => match func.kind with
            | .body .. => s!"; {callOkWhy B myBudget P fns b r a st seg}"
            | _ => ""
          | none => ""
        | _ => ""
      some s!"statement: {stmtName P st} ({seg.length} instructions{why})"

/-- The statement of the entry block at which `segsOf` or `segsOk` refuses first (with `stmtOkT folds`). -/
def whereFn (folds : Bool) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option Nat := do
  let f ← U.func? r.symbol
  let body ← (P.funcs[← r.func?]?).bind Func.body?
  let pro ← f.blocks.head?
  let bUid ← jump? pro.term
  let bU ← f.block? bUid
  let blkN ← body.blocks[body.entry]?
  let rec ranges : List Statement → Nat → Option Nat
    | [], _ => none
    | st :: sts, pos => match r.stmts.lookup st.id with
      | some [⟨b', a, z⟩] => if b' = bUid ∧ a = pos ∧ pos ≤ z ∧ z ≤ bU.body.length then ranges sts z else some st.id
      | _ => some st.id
  let rec stmts : Abs → List (Statement × List HStmt) → Option Nat
    | _, [] => none
    | a, (st, seg) :: rest => match stmtOkT [] 0 U.structs folds P fns body r a st seg with
      | some a' => stmts a' rest
      | none => some st.id
  match segsOf r bUid bU.body blkN.statements.toList 0 with
  | none => ranges blkN.statements.toList 0
  | some segs => stmts (proAbs P body r f ((deadObjsIn f [] pro.body).getD [])) segs

/-- `segsOkB` with `stmtOkT folds`. -/
def segsOkT (B : Budgets) (myBudget : Nat) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program)
    (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (segs : List (Statement × List HStmt))
    (zeroRet : List String := []) : Option Abs :=
  match segs with
  | [] => some a
  | (st, seg) :: rest =>
    (stmtOkT B myBudget structs folds P fns b r a st seg zeroRet).bind
      (segsOkT B myBudget structs folds P fns b r · rest zeroRet)

/-- The U terminator's kind. -/
def uTermName : HTerm → String
  | .base t => ctorName t
  | t => ctorName t

/-- `helpersOk`'s first refusal. -/
def helpersWhy (f : HFunc) (helpers : List (Nat × Helper)) : Option String :=
  helpers.findSome? fun (u, hk) =>
    match f.block? u with
    | none => some "helper blocks (missing block)"
    | some bH =>
      if !bH.phis.isEmpty then some "helper blocks (phis)"
      else if !bH.body.isEmpty then some "helper blocks (instructions)"
      else if !helperTermOk hk bH.term then some "helper blocks (terminator)"
      else none

/-- `blockPhisOk`'s first refusal. -/
def blockPhisWhy (b : Body) (r : FnRec) (n : BlockId) (u : Nat) (blkN : Fe.IR.Block) (bU : HBlock) (base : Abs) :
    Option String :=
  if blockPhisOk b r n u blkN bU base then none
  else if bU.id != u then some "phis (U block id)"
  else if !blkN.params.toList.Nodup || !blkN.params.all (· < b.values.size) then some "block parameters"
  else if !(phiDsts bU).Nodup || !(phiSlotRoots r bU).Nodup then some "phis (duplicate)"
  else if !(rootVars r base.slots).all base.dU.contains then some "phis (roots not closed)"
  else match (bU.phis.zipIdx).findSome? (fun (phi, idx) =>
    match r.phis.lookup (u, idx) with
    | none => some "phis (unplanned phi)"
    | some (.built _) => some "phis (built)"
    | some (.blockParam blk param) =>
      if blk != n then some "phis (blockParam block)"
      else match blkN.params[param]? with
      | some v =>
        if valIs r v (some (.var phi.dst)) && (base.cls v).isSome && base.dU.contains phi.dst then none
        else some "phis (blockParam state)"
      | none => some "phis (blockParam index)"
    | some (.slot root) =>
      if ssaSlot b r root && base.dU.contains phi.dst &&
          (match base.slots.slots.lookup root with
          | some (.var k, c) => k == phi.dst && c.cellFree
          | _ => false) then none
      else some "phis (slot)") with
  | some w => some w
  | none => some "block parameters (unplanned)"

/-- `takeStagePrefix`'s refusal, or `(preSegs, splitStmt, remSts)`. -/
def takeStagePrefixWhy (r : FnRec) (bu : Nat) (body : List HStmt) :
    List Statement → Nat → Except String (List (Statement × List HStmt) × Statement × List Statement)
  | [], _ => throw "ranges: split stage reached end of statements"
  | st :: rest, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ a ≤ z ∧ z < body.length then do
        let (pre, sp, rem) ← takeStagePrefixWhy r bu body rest z
        pure ((st, (body.drop a).take (z - a)) :: pre, sp, rem)
      else if b' = bu ∧ a = pos ∧ (a + 1 = body.length ∨ a + 2 = body.length) ∧ z = body.length then
        pure ([], st, rest)
      else if b' ≠ bu then throw "ranges: an entry-block statement in another U block"
      else if a ≠ pos || z < a then throw "ranges: not in order"
      else throw "ranges: split stage boundary"
    | some [⟨b', a, z⟩, _] =>
      if b' = bu ∧ a = pos ∧ a + 1 = body.length ∧ z = body.length then
        pure ([], st, rest)
      else if b' ≠ bu then throw "ranges: an entry-block statement in another U block"
      else if a ≠ pos then throw "ranges: not in order"
      else throw "ranges: split stage boundary"
    | some [] => throw "ranges: a statement with no range"
    | some _ => throw "ranges: a statement over several ranges"
    | none => throw "ranges: a statement the plan omits"

/-- `readStage`'s refusal, or `(stage, remSts)`, with `stmtOkT folds`. -/
def readStageWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (b : Body) (r : FnRec)
    (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) (uNext : Nat)
    (zeroRet : List String := []) :
    Except String (SplitStage × List Statement) := do
  let myBudget := budgetOf B r.symbol
  let (preSegs, sp, remSts) ← takeStagePrefixWhy r u bU.body sts pos
  let preExit ← match segsOkT B myBudget structs folds P fns b r a preSegs zeroRet with
    | some e => pure e
    | none => throw ((segsOkWhy B myBudget structs folds P fns b r a preSegs zeroRet).getD "statement")
  let some bUNext := f.block? uNext | throw "split: no next U block"
  let some i1 := bU.body[bU.body.length - 1]? | throw "split: empty U block"
  unless bUNext.phis.isEmpty do throw "split: next U block has phis"
  match r.stmts.lookup sp.id with
  | some [⟨_, a1, z1⟩] =>
    if z1 - a1 = 1 then
      match sp.kind with
      | .checkIndex _ _ =>
        let some (kind, postExit) := splitCheckIndexOk P r bU uNext preExit sp i1 none
          | throw s!"statement: {stmtName P sp} (split checkIndex)"
        pure (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
      | _ =>
        let some (kind, postExit) := splitCheckedOk P b r bU uNext preExit sp i1
          | throw s!"statement: {stmtName P sp} (split checked)"
        pure (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
    else if z1 - a1 = 2 then
      if 2 ≤ bU.body.length then
        let some i0 := bU.body[bU.body.length - 2]? | throw "split: short U block"
        let some (kind, postExit) := splitCheckIndexOk P r bU uNext preExit sp i0 (some i1)
          | throw s!"statement: {stmtName P sp} (split checkIndex)"
        pure (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
      else throw "split: short U block"
    else throw "split: stage tail length"
  | some [_, ⟨bu2, a2, z2⟩] =>
    if bu2 = uNext ∧ a2 = 0 ∧ z2 = 1 then
      let some i2 := bUNext.body[0]? | throw "split: next U block empty"
      let some (kind, postExit) := splitDivRemOk P b r bU uNext preExit sp i1 i2
        | throw s!"statement: {stmtName P sp} (split divRem)"
      pure (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 1, postExit⟩, remSts)
    else if a2 = 0 ∧ z2 = 1 ∧ r.sides.lookup bu2 = some (.stmt sp.id) then
      let some bMid := f.block? bu2 | throw "split: no side U block"
      let some (kind, postExit) := splitDivCheckedOk P b r bU bu2 bMid uNext preExit sp i1
        | throw s!"statement: {stmtName P sp} (split divChecked)"
      pure (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
    else throw "split: second range not next or side block"
  | _ => throw "split: unexpected ranges"

/-- `readStages`'s refusal, with `stmtOkT folds`. -/
def readStagesWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (b : Body) (r : FnRec)
    (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) (restUs : List Nat)
    (zeroRet : List String := []) (tailCut : Nat := 0) :
    Except String (List SplitStage × Nat × HBlock × Nat × Abs × List (Statement × List HStmt) × Abs) :=
  match restUs with
  | [] => do
    let myBudget := budgetOf B r.symbol
    let tailBody := if tailCut = 0 then bU.body else bU.body.take (bU.body.length - tailCut)
    let some tailSegs := segsOf r u tailBody sts pos | throw ((segsWhy r u tailBody sts pos).getD "ranges")
    let some exit := segsOkT B myBudget structs folds P fns b r a tailSegs zeroRet
      | throw ((segsOkWhy B myBudget structs folds P fns b r a tailSegs zeroRet).getD "statement")
    pure ([], u, bU, pos, a, tailSegs, exit)
  | uNext :: rest => do
    let (stg, remSts) ← readStageWhy B structs folds P f fns b r u bU pos a sts uNext zeroRet
    let some bUNext := f.block? uNext | throw "split: no next U block"
    let (stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit) ←
      readStagesWhy B structs folds P f fns b r uNext bUNext stg.nextPos stg.postExit remSts rest zeroRet tailCut
    pure (stg :: stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit)

/-- `mkChain`'s refusal, with `stmtOkT folds`. -/
def mkChainWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (n : BlockId) (base : Abs)
    (zeroRet : List String := []) : Except String ChainSh := do
  let some (u0 :: rest) := r.blocks.lookup n | throw "blocks: no U block for N block"
  let some exitU := (u0 :: rest).getLast? | throw "blocks: no U block for N block"
  let some entryBU := f.block? u0 | throw "blocks: no U block"
  let some exitBU := f.block? exitU | throw "blocks: no U block"
  let some blkN := body.blocks[n]? | throw "blocks: no N block"
  if let some why := blockPhisWhy body r n u0 blkN entryBU base then throw why
  match termTagOf r n exitU exitBU with
  | some termTag? =>
    let tailCut := if termTag?.isSome then 1 else 0
    let (stages, exitU', exitBU', tailOffset, tailBase, tailSegs, exit) ←
      readStagesWhy B structs folds P f fns body r u0 entryBU 0 base (carried blkN exitBU.term) rest zeroRet tailCut
    if exitU' != exitU then throw "blocks: exit block mismatch"
    pure ⟨n, u0, exitU, blkN, entryBU, exitBU', base, stages, tailOffset, tailBase, tailSegs, exit, none, termTag?⟩
  | none =>
    if !B.isEmpty && rest.isEmpty && blkN.statements.isEmpty then
      match blkN.terminator with
      | .fail (.assert (some msg)) =>
        match assertMsgBlockOk msg entryBU with
        | some allocLen =>
          return ⟨n, u0, u0, blkN, entryBU, entryBU, base, [], 0, base, [],
            { base with spent := base.spent + Fe.Sonatina.H.align32 allocLen }, some allocLen, none⟩
        | none => throw "assertMsg: block mismatch"
      | _ => throw "terminator instructions"
    else throw "terminator instructions" 

/-- `refineStep`'s refusal, with `stmtOkT folds`. -/
def refineStepWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs)
    (blks : List ChainSh) (zeroRet : List String := []) : Except String (List ChainSh × Bool) :=
  (blks.map (·.n)).foldlM (fun (cur, changed) n => do
    let init := if n = body.entry then some a0 else none
    let base' := phiBaseOf P f body r cur n init
    let some cs := cur.find? (·.n == n) | throw "blocks: missing chain"
    if base' == cs.base then pure (cur, changed)
    else do
      let cs' ← mkChainWhy B structs folds P f fns body r n base' zeroRet
      pure (cur.map (fun x => if x.n == n then cs' else x), true)) (blks, false)

/-- `refineChains`'s refusal, with `stmtOkT folds`. -/
def refineChainsWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) (fuel : Nat) (blks : List ChainSh)
    (zeroRet : List String := []) : Except String (List ChainSh) :=
  match fuel with
  | 0 => pure blks
  | fuel + 1 => do
    let (blks', changed) ← refineStepWhy B structs folds P f fns body r a0 blks zeroRet
    if changed then refineChainsWhy B structs folds P f fns body r a0 fuel blks' zeroRet else pure blks'

/-- `chainsOf`'s refusal, with `stmtOkT folds`. -/
def chainsWhy (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (folds : Bool) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) (zeroRet : List String := []) :
    Except String (List ChainSh) := do
  let ns := (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2
  let blks ← ns.foldlM
    (fun blks n => (mkChainWhy B structs folds P f fns body r n
      (phiBaseOf P f body r blks n (if n = body.entry then some a0 else none)) zeroRet).map (blks ++ [·])) []
  refineChainsWhy B structs folds P f fns body r a0 (blks.length + 2) blks zeroRet

/-- `Abs.le`'s refusal. -/
def leWhy (r : FnRec) (a a' : Abs) : String :=
  if !a.dN.all (fun p => a'.cls p.1 == a.cls p.1) then "a value the source does not define so"
  else if !(a.dN.all fun p => match r.val p.1 with
    | some (.var k) => a.dU.contains k
    | _ => true) then "not closed"
  else if !(rootVars r a.slots).all a.dU.contains then "roots not closed"
  else if !SlotAbs.le a.slots a'.slots then "slot states differ"
  else if !a.written.all (fun w => a.dU.contains w.1 && a'.written.contains w) then "written ranges differ"
  else if !decide (a'.spent ≤ a.spent) then "budget spend differs"
  else "extSnaps differ"

/-- `chainEdgeOk`'s refusal. -/
def chainEdgeWhy (r : FnRec) (blks : List ChainSh) (cs : ChainSh) (t : Successor) (d : Nat) : String :=
  let entryBlks := blks.map (·.entryBlockSh)
  match entryBlks.find? (·.n == t.block) with
  | some bt =>
    if bt.u != d then "edge: another U block"
    else if bt.blkN.params.size != t.args.size then "edge: arguments"
    else if !Abs.le r (preAbs r bt) cs.exit then s!"edge: base ({leWhy r (preAbs r bt) cs.exit})"
    else if !(bt.blkN.params.toList.zip t.args.toList).all (fun (v, arg) =>
        match bt.base.cls v with
        | some c => cs.exit.cls arg.value == some c
        | none => false) then "edge: argument class"
    else if !(bt.bU.phis.zipIdx).all (fun (phi, idx) =>
        match phi.incoming.find? (·.2 == cs.exitU), r.phis.lookup (bt.u, idx) with
        | some (oInc, _), some (.blockParam blk param) =>
          blk == bt.n &&
          match t.args[param]? with
          | some arg => valIs r arg.value (some oInc)
          | none => false
        | some (oInc, _), some (.slot root) =>
          match bt.base.slots.slots.lookup root, cs.exit.slots.slots.lookup root with
          | some (_, c), some (oSrc, cSrc) => opEq oSrc oInc && decide (cSrc = c)
          | _, _ => false
        | _, _ => false) then "edge: phi incoming"
    else "edge"
  | none => "edge: target not read"

/-- `haltOk`'s refusal. -/
def haltWhy (P : Program) (r : FnRec) (bs : BlockSh) : String :=
  match bs.blkN.terminator, bs.bU.term, lastCall? bs.blkN with
  | .unreachable, .revertWord (.imm _ sel) o, some (g, args) =>
    if sel != panicSel then "halt: revertWord, another selector"
    else if !builtinIs P g .PanicCode (fun ps => match ps.toList with
        | [pty] => (wordTy? P pty).isSome
        | _ => false) then "halt: revertWord, no PanicCode call"
    else match args.toList with
      | [code] =>
        if (match bs.exit.cls code.value with
            | some (.word 256 _) => false
            | _ => true) then "halt: PanicCode, code class"
        else if !valIs r code.value (some o) then "halt: PanicCode, U code"
        else "halt: PanicCode"
      | _ => "halt: PanicCode, arguments"
  | .unreachable, .base (.evmRevert (.imm _ _) (.imm _ 0)), some (g, args) =>
    if !args.isEmpty then "halt: RevertEmpty, arguments" else "halt: evm_revert, no RevertEmpty call"
  | .fail (.assert none), .revertWord .., _ => "halt: fail, U not Panic(1)"
  | t, u, _ => s!"terminator: {termName t} against {uTermName u}"

/-- `stopOk`'s refusal, then `haltOk`'s. -/
def stopWhy (P : Program) (r : FnRec) (bs : BlockSh) : String :=
  match bs.blkN.terminator, bs.bU.term, lastCall? bs.blkN with
  | .unreachable, .returnWord o, some (g, args) =>
    if !builtinIs P g .ReturnWord (fun ps => match ps.toList with
        | [pty] => (wordTy? P pty).isSome
        | _ => false) then "stop: returnWord, no ReturnWord call"
    else match args.toList with
      | [x] =>
        if (match bs.exit.cls x.value with
            | some (.word 256 _) => false
            | _ => true) then "stop: ReturnWord, value class"
        else if !valIs r x.value (some o) then "stop: ReturnWord, U value"
        else "stop: ReturnWord"
      | _ => "stop: ReturnWord, arguments"
  | _, _, _ => haltWhy P r bs

/-- `chainTermOk`'s refusal. -/
def chainTermWhy (P : Program) (_U : HModule) (r : FnRec) (blks : List ChainSh) (cs : ChainSh) : String :=
  if cs.termTag?.isSome then "terminator: matchEnum" else
  match cs.blkN.terminator, cs.exitBU.term with
  | .return _, .base (.ret _) => "terminator: return"
  | .goto t, .base (.jump d) => chainEdgeWhy r blks cs t d
  | .branch c t e, .base (.br o nz z) =>
    if !condOk r cs.exit c.value o then "terminator: branch condition"
    else match o with
      | .imm _ x => if x != 0 then chainEdgeWhy r blks cs t nz else chainEdgeWhy r blks cs e z
      | .var _ => if !chainEdgeOk r blks cs t nz then chainEdgeWhy r blks cs t nz else chainEdgeWhy r blks cs e z
  | .unreachable, .base .unreachable => "terminator: unreachable, U call may return"
  | _, _ => stopWhy P r cs.exitBlockSh

/-- `checkFnB`'s first refusal but for the heap tier's check, `none` when it accepts; with `stmtOkT B folds`. -/
def whyFnTB₀ (B : Budgets) (folds : Bool) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option String :=
  if folds && specialZeroRetOk B U r &&
      (mappingSlotOk P U B r || eventEmitRecOk P U B r || SendValue.sendValueOk P U B r ||
      RevertError.revertErrorOk P U B r || DynString.dynStringStoreRecOk B P U r ||
      DynString.dynStringLoadRecOk B P U r || DynString.returnValueDynRecOk B P U r ||
      BytesByteAt.bytesByteAtRecOk P U r || BytesDecode.bytesDecodeRecOk B P U r ||
      SolSlotWrite.solSlotWriteRecOk B P U fns r) then none else do
  let some f := U.func? r.symbol | return "no U function"
  let some fid := r.func? | return "synthetic"
  let some func := P.funcs[fid]? | return "no function"
  let some body := func.body? | return "intrinsic"
  let some pro := f.blocks.head? | return "no block"
  let some u0 := jump? pro.term | return "prologue: no jump"
  if entryOk P body r f.params = false then return "entry"
  if pro.phis ≠ [] then return "prologue: phis"
  let some zs := deadObjsIn f [] pro.body | return "prologue: instructions"
  if r.prologue ≠ [] then return "prologue: slot objects"
  if let some why := helpersWhy f r.helpers then return why
  if r.edges ≠ [] then return "edge blocks"
  let zeroRet := zeroRetSyms B U
  let a0 := proAbs P body r f zs (!B.isEmpty)
  let chains ← match chainsWhy B U.structs folds P f fns body r a0 zeroRet with
    | .ok chains => pure chains
    | .error e => return e
  let some b0 := chains.find? (·.n == body.entry) | return "no entry block"
  if !r.sides.all (fun s => (chains.flatMap (·.usedSides)).contains s) then return "side blocks"
  if deadObjsIn f (liveUBlocks f r chains) pro.body != some zs then return "prologue: instructions"
  if b0.u ≠ u0 then return "prologue: jumps to another block"
  if !b0.entryBU.phis.isEmpty then return "phis (entry)"
  if !b0.blkN.params.isEmpty then return "block parameters (entry)"
  if Abs.le r (headAbsChain b0) a0 = false then return s!"entry: base ({leWhy r (headAbsChain b0) a0})"
  if let some cs := chains.find? (!chainTermOk P body U r chains ·) then return chainTermWhy P U r chains cs
  if !chains.all (fun cs => decide (cs.exit.spent ≤ budgetOf B r.symbol)) then return "budget exceeded"
  if !(!zeroRet.contains r.symbol || chains.all (fun cs => !isRetTerm cs.exitBU.term || cs.exit.spent == 0)) then
    return "zeroRet violated"
  none

/-- `checkFnB`'s first refusal, `none` when it accepts; with `stmtOkT B folds`. -/
def whyFnTB (B : Budgets) (folds : Bool) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option String :=
  (whyFnTB₀ B folds P U fns r).filter fun _ => !(folds && specialZeroRetOk B U r && heapFuncOk P U B fns r)

/-- `shapeOf`'s first refusal at zero budget, `none` when it accepts; with `stmtOkT [] folds`. -/
def whyFnT (folds : Bool) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option String :=
  whyFnTB [] folds P U fns r

/-- `checkFnB`'s first refusal, `none` when it accepts. -/
def whyFnB (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option String :=
  whyFnTB B true P U fns r

/-- `shapeOf`'s first refusal at zero budget, `none` when it accepts. -/
def whyFn (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option String := whyFnTB [] true P U fns r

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
    else
      let fs := closureP P M fns r
      let B := computeBudgets P M fs
      if !(budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) then some "callee: budget"
      else match fs.find? (fun r' => !(r'.isHeap || checkFnB B P M fs r')) with
        | some r' => some s!"callee: {(whyFnB B P M fs r').getD "?"}"
        | none => none
  | none => some "callee: no record"

/-- `checkFnsB` over `r`'s closure, naming the first failing record's category under `who`. -/
def closureWhy (P : Program) (M : HModule) (fns : List FnRec) (r : FnRec) (who : String) (used : Nat := 0) :
    Option String :=
  let fs := closureP P M fns r
  let B := computeBudgets P M fs
  if !(used + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) then some s!"{who} callee: budget"
  else match fs.find? (fun r' => !(r'.isHeap || checkFnB B P M fs r')) with
    | some r' => some s!"{who} callee: {(whyFnB B P M fs r').getD "?"}"
    | none => none

/-- `armEffectOk`'s refusal. -/
def armEffectWhy (P : Program) (e : EntryEffect) : Option String :=
  match e.source with
  | .contractField index => if (fieldSlot? P index).isSome then none else some "effect: no field slot"
  | .rootProvider => if (emptyVal? P (P.types.size + 1) e.ty).isSome then none else some "effect: root provider holds data"
  | .usesParam _ => some "effect: uses param"

/-- `recvEffectOk`'s refusal: `armEffectWhy`, but for an immutable field. -/
def recvEffectWhy (P : Program) (e : EntryEffect) : Option String :=
  if recvEffectOk P e then none else armEffectWhy P e

/-- `recvTailOk`'s first refusal. -/
def recvTailWhy (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (vRes? : Option (Nat × Class)) (stmts : List HStmt) (term : HTerm)
    (used : Nat := 0) : Option String :=
  match arm.returnValue, stmts, term with
  | none, [], .base (.evmReturn (.imm 256 0) (.imm 256 0)) => none
  | some ret, [⟨[], .base (.call gRet opsRet)⟩], .base .unreachable =>
    match recOf fns gRet with
    | none => some "returnValue callee: no record"
    | some rRet =>
      if rRet.func? != some ret then some "returnValue callee: another body"
      else if rRet.arity != 2 then some "returnValue callee: arity"
      else if !retArgsOk vRoot? vRes? rRet.params opsRet then some "returnValue callee: arguments"
      else if !noRet M gRet then some "returnValue callee: not noRet"
      else closureWhy P M fns rRet "returnValue" used
  | some _, _, _ => some "recv shape: return_value"
  | none, _, _ => some "recv shape: evm_return"

/-- `recvCodeArmTailOk`'s first refusal. -/
def recvArmAndTailWhy (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (ex : List (Nat × Nat × Class)) (stmts : List HStmt) (term : HTerm)
    (used : Nat := 0) : Option String :=
  let q := takeCodeAddrs (vRoot?.toList ++ ex.map (·.2.1)) stmts
  match q.2 with
  | ⟨resArm, .base (.call gArm opsArm)⟩ :: rest =>
    match recOf fns gArm with
    | none => some "arm callee: no record"
    | some rArm =>
      if rArm.func? != some arm.func then some "arm callee: another body"
      else if rArm.arity != (if arm.decode.isSome then arm.argFields.size else 0) then some "arm callee: arity"
      else if !armArgsOk P arm vRoot? ex q.1 rArm.params opsArm then some "arm callee: arguments"
      else match closureWhy P M fns rArm "arm" used with
        | some w => some w
        | none =>
          let used' := used + budgetOf (computeBudgets P M (closureP P M fns rArm)) rArm.symbol
          match rArm.ret, resArm with
          | .erased, [] => recvTailWhy P M fns arm vRoot? none rest term used'
          | c, [(vRes, _)] =>
            if c == .erased then some "arm callee: result shape"
            else if !vRoot?.all (· != vRes) then some "recv shape: arm clobbers root"
            else recvTailWhy P M fns arm vRoot? (some (vRes, c)) rest term used'
          | _, _ => some "arm callee: result shape"
  | _ => some "recv shape: arm call"

/-- `recvDecodeAndRestOk`'s first refusal. -/
def recvDecodeAndRestWhy (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (stmts : List HStmt) (term : HTerm) : Option String :=
  match arm.decode with
  | none => recvArmAndTailWhy P M fns arm vRoot? [] stmts term 0
  | some dec =>
    match stmts with
    | ⟨resDec, .base (.call gDec opsDec)⟩ :: rest =>
      match recOf fns gDec with
      | none => some "decode callee: no record"
      | some rDec =>
        if rDec.func? != some dec then some "decode callee: another body"
        else if rDec.arity != 1 then some "decode callee: arity"
        else if !decodeArgsOk vRoot? rDec.params opsDec then some "decode callee: arguments"
        else match closureWhy P M fns rDec "decode" 0 with
          | some w => some w
          | none =>
            let used' := budgetOf (computeBudgets P M (closureP P M fns rDec)) rDec.symbol
            match rDec.ret, resDec with
            | .erased, [] =>
              if !arm.argFields.isEmpty then some "recv shape: decode erased with argFields"
              else if !aggRetOk P (P.funcs.size + 1) dec then some "decode callee: not aggRet"
              else recvArmAndTailWhy P M fns arm vRoot? [] rest term used'
            | .agg cs, [(vMsg, _)] =>
              if !vRoot?.all (· != vMsg) then some "recv shape: decode clobbers root"
              else if !arm.argFields.toList.all (fun field => (cs.get? field).isSome) then
                some "recv shape: missing decoded field"
              else match takeExtracts vRoot? vMsg cs [] rest with
                | some (ex, rest') => recvArmAndTailWhy P M fns arm vRoot? ex rest' term used'
                | none => some "recv shape: extract_value"
            | _, _ => some "decode callee: result shape"
    | _ => some "recv shape: decode call"

/-- `recvOk`'s first refusal. -/
def recvWhy (P : Program) (M : HModule) (fns : List FnRec) (i : Nat) (w : String) : Option String :=
  match P.contract.runtime.arms[i]? with
  | some arm =>
    if !rootEmpty P then some "root provider holds data"
    else match arm.effects.toList.findSome? (recvEffectWhy P) with
      | some why => some why
      | none =>
        if !synthOk fns w (.recvAbi i) then some "ABI function: no record"
        else match M.func? w with
          | some f =>
            match entryStart? f arm.payable with
            | some bC =>
              match f.block? bC with
              | some ⟨_, [], stmts, term⟩ =>
                let (vRoot?, stmts') := takeObjAlloc stmts
                recvDecodeAndRestWhy P M fns arm vRoot? stmts' term
              | _ => some "ABI function: shape"
            | none => some "ABI function: no prologue or guard"
          | none => some "ABI function: none"
  | none => some "no arm"

/-- `initCallOk`'s refusal. -/
def initCallWhy (P : Program) (M : HModule) (fns : List FnRec) (ex : List (Nat × Nat × Class))
    (g : String) (os : List Fe.Sonatina.Operand) (used : Nat := 0) : Option String :=
  match recOf fns g with
  | some r =>
    let arity := if P.contract.init.decode.isSome then P.contract.init.argFields.size else 0
    if r.func? ≠ some P.contract.init.func then some "callee: another body"
    else if r.arity != arity then some "callee: arity"
    else if !initArgsOk P ex r.params os then some "callee: arguments"
    else if r.ret != .erased then some "callee: non-erased return"
    else closureWhy P M fns r "init" used
  | none => some "callee: no record"

/-- `initTailOk`'s refusal. -/
def initTailWhy (P : Program) (M : HModule) (fns : List FnRec) (ex : List (Nat × Nat × Class))
    (stmts : List HStmt) (term : HTerm) (used : Nat := 0) : Option String :=
  match stmts, term with
  | [], .base (.ret []) =>
    if emptyBody P P.contract.init.func && (!P.contract.init.decode.isSome || P.contract.init.argFields.isEmpty) then
      none
    else some "init omitted, body not empty"
  | [⟨[], .base (.call g os)⟩], .base (.ret []) => initCallWhy P M fns ex g os used
  | _, _ => some "ABI function: shape"

/-- `initAbiArgs?`'s refusal. -/
def initAbiArgsWhy (P : Program) (M : HModule) (fns : List FnRec) (abi : String) (dec : InitDecode) : Option String :=
  match M.func? abi with
  | none => some "ABI function: none"
  | some f =>
    match prologueAlloc? f with
    | none => some "ABI function: no prologue alloc"
    | some (v0, layout, b1) =>
      if M.structs.lookup layout != some [.int 256] then some "ABI function: bad CodeArgs layout"
      else
        let bLen? := if P.contract.init.payable then some b1 else guardNotClobber? f b1 v0
        match bLen? with
        | none => some "ABI function: no prologue or guard"
        | some bLen =>
          match f.block? bLen with
          | some ⟨_, [], [⟨[(v5, _)], .base (.symSize ".")⟩, ⟨[(v6, _)], .base (.evm .codeSize [])⟩,
              ⟨[(v7, _)], .base (.cmp .lt (.var v6') (.var v5'))⟩], .base (.br (.var v7') bRev bSub)⟩ =>
            if !(v6' = v6 ∧ v5' = v5 ∧ v7' = v7 ∧ v5 ≠ v0 ∧ v6 ≠ v0 ∧ v7 ≠ v0 ∧ v6 ≠ v5 ∧ v7 ≠ v5 ∧ v7 ≠ v6 ∧
                revertEmpty f bRev = true) then
              some "ABI function: length check shape"
            else
              match f.block? bSub with
              | some ⟨_, [], [⟨[(v10, _), (v11, _)], .base (.ovf .usubo (.var v6'') (.var v5''))⟩],
                  .base (.br (.var v11') _bPan bDec)⟩ =>
                if !(v6'' = v6 ∧ v5'' = v5 ∧ v11' = v11 ∧ v10 ≠ v0 ∧ v10 ≠ v5 ∧ v11 ≠ v0 ∧ v11 ≠ v5 ∧ v11 ≠ v10) then
                  some "ABI function: sub shape"
                else
                  match f.block? bDec with
                  | some ⟨_, [],
                      ⟨[(v15, _)], .objProj (.struct layout') (.var v0') [.imm 256 0]⟩ ::
                      ⟨[], .objStore (.int 256) (.var v15') (.var v5''')⟩ ::
                      ⟨[(vMsg, _)], .base (.call gDec [.var v0'', .imm 256 0, .var v10'])⟩ :: rest, term⟩ =>
                    if !(layout' = layout ∧ v0' = v0 ∧ v15' = v15 ∧ v5''' = v5 ∧ v0'' = v0 ∧ v10' = v10 ∧
                        v15 ≠ v0 ∧ v15 ≠ v5 ∧ v15 ≠ v10) then
                      some "ABI function: decode block shape"
                    else
                      match recOf fns gDec with
                      | none => some "decode callee: no record"
                      | some rDec =>
                        match rDec.ret with
                        | .agg cs =>
                          if rDec.func? != some dec.decode then some "decode callee: another body"
                          else if rDec.arity != 3 then some "decode callee: arity"
                          else if rDec.params != [⟨.param 0, .obj codeArgsClass⟩, ⟨.param 1, .word 256 false⟩,
                              ⟨.param 2, .word 256 false⟩] then some "decode callee: arguments"
                          else if !(decMatOk P dec.decode).isSome then some "decode callee: decMatOk"
                          else match closureWhy P M fns rDec "decode" 0 with
                            | some w => some w
                            | none =>
                              let used' := budgetOf (computeBudgets P M (closureP P M fns rDec)) rDec.symbol
                              if !P.contract.init.argFields.toList.all (fun field => (cs.get? field).isSome) then
                                some "init shape: missing decoded field"
                              else match takeExtracts none vMsg cs [] rest with
                                | some (ex, rest') => initTailWhy P M fns ex rest' term used'
                                | none => some "init shape: extract_value"
                        | _ => some "decode callee: result shape"
                  | _ => some "ABI function: decode block shape"
              | _ => some "ABI function: sub shape"
          | _ => some "ABI function: length check shape"

/-- `initOkFull`'s first refusal; none where `initOkImm` (one immutable word) accepts. -/
def initWhy (P : Program) (M : HModule) (entry : String) (fns : List FnRec) : Option String :=
  if initOkImm P M entry fns then none
  else if P.contract.codeSlotCount != 0 then some "immutables"
  else match P.contract.init.effects.toList.findSome? (armEffectWhy P) with
    | some why => some why
    | none =>
      let decTyOk := match P.contract.init.decode with
        | none => true
        | some dec => codeArgsTyOk P dec.inputTy
      if !decTyOk then some "init: bad CodeArgs type"
      else match (M.func? entry).bind initRoot? with
        | some (abi, _) =>
          if !synthOk fns entry .initRoot then some "root: no record"
          else match initAbiFull? P M fns abi with
            | some user => if synthOk fns abi (.initAbi user) then none else some "ABI function: no record"
            | none =>
              match P.contract.init.decode with
              | some dec => initAbiArgsWhy P M fns abi dec
              | none =>
                match M.func? abi with
                | some f =>
                  match entryStart? f P.contract.init.payable with
                  | some bC =>
                    match f.block? bC with
                    | some ⟨_, [], stmts, term⟩ => initTailWhy P M fns [] stmts term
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

/-- The functions `f` calls in U. -/
def uCallees (f : HFunc) : List String :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.inst with
    | .base (.call g _) => some g
    | _ => none

/-- The functions `f` calls in its blocks reachable when a branch on an immediate takes its one side
    (`Read.liveUBlocks`). -/
def liveCallees (f : HFunc) : List String :=
  (Read.liveUBlocks f).flatMap fun x => ((f.block? x).map fun blk => blk.body.filterMap fun s => match s.inst with
    | .base (.call g _) => some g
    | _ => none).getD []

/-- The functions reachable from `g` by calls in live blocks, `g` first. -/
def liveReach (M : HModule) (g : String) : List String := Id.run do
  let mut seen := [g]
  let mut todo := [g]
  for _ in [0:M.funcs.length] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for c in (M.func? x).map liveCallees |>.getD [] do
        unless seen.contains c do
          seen := seen ++ [c]
          todo := todo ++ [c]
  return seen

/-- The functions reachable from `g` by calls, `g` first. -/
def reach (M : HModule) (g : String) : List String := Id.run do
  let mut seen := [g]
  let mut todo := [g]
  for _ in [0:M.funcs.length] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for c in (M.func? x).map uCallees |>.getD [] do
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
  /-- Body plans whose `closure` `checkFn` accepts whole; those `checkFn` accepts that it does not, by the first refused
      record's refusal. -/
  covered : Nat := 0
  uncovered : Tally := {}
  mismatches : Nat := 0
  arms : Nat := 0
  armsOk : Nat := 0
  armsReachRead : Nat := 0
  armsReachAccepted : Nat := 0
  armsLiveRead : Nat := 0
  armsLiveAccepted : Nat := 0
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
  /-- Body plans whose only gaps are located ones (`check_v2.py`'s count), and those with all of them in dead code. -/
  locatedOnly : Nat := 0
  locatedDead : Nat := 0
  locatedLive : Tally := {}
  /-- Body plans read that have a located gap, and those of them that have a class gap too. -/
  readLocated : Nat := 0
  readLocatedClass : Nat := 0
  /-- Before tip T4c1 (the plans in N2's numbering, no fold kind): body plans read, accepted. -/
  readBefore : Nat := 0
  acceptedBefore : Nat := 0
  /-- Body plans whose first refusal before tip T4c1 is a fold's, by what it is now. -/
  foldNow : Tally := {}
  foldBefore : Tally := {}
  /-- Body plans whose N2 is not N0: renamed, and refused by the renaming. -/
  renamed : Nat := 0
  renameWhy : Tally := {}
  /-- Over the read body plans' live blocks: the census's upper bound on folds, those the evaluator accepts, and the
      others by statement kind and why. -/
  foldCounted : Nat := 0
  foldAccepted : Nat := 0
  foldRefused : Tally := {}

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
  let M := U.module
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let resolve := Link.resolve tkeys keys
  let plans ← match Read.planOf P keys.get? resolve M text with
    | .ok ps => pure ps
    | .error e => IO.println s!"error\t{path}\trecord: {tab e}"; return { c with errors := c.errors + 1 }
  let before := (Read.planOf P keys.get? resolve M text (hints := false)).toOption.getD []
  -- The record's bodies by key, and per body plan the N0 statements its N2 folded or dropped.
  let bodies : Std.HashMap String Json := (((Json.parse text).toOption.bind fun j =>
    ((j.getObjValD "bodies").getArr?.toOption)).getD #[]).foldl (fun m b =>
      match b.getObjValAs? String "key" with
      | .ok k => m.insert k b
      | .error _ => m) {}
  let jsonPlans := ((Json.parse text).toOption.map fun j => (j.getObjValD "plans").getArr?.toOption.getD #[]).getD #[]
  let fns := plans.filterMap (·.2.toOption)
  let B := computeBudgets P M fns
  -- `checkFnB` per record, then per body plan whether it accepts the plan's whole closure (`checkFnsB` over it).
  let zrM := zeroRetSyms B M
  let localOk : Std.HashMap String Bool := fns.foldl (fun m r => m.insert r.symbol (checkFnBZ B P M fns zrM r)) {}
  let covered := fun (r : FnRec) =>
    let fs := closureP P M fns r
    let Bfs := computeBudgets P M fs
    decide (budgetOf Bfs r.symbol < Fe.Sonatina.H.heapBudget) && checkFnsB Bfs P M fs
  -- per plan
  let mut status : Std.HashMap String (Option String) := {}  -- none: accepted; some why
  for ((sym, r), j) in plans.zip jsonPlans.toList do
    let isBody := (j.getObjValD "origin").getObjValD "body" != .null
    let kind := if isBody then "body" else ((j.getObjValD "origin").getObjValD "synthetic").compress
    let cls := ", ".intercalate (classesOf j)
    c := { c with plans := c.plans + 1, bodyPlans := c.bodyPlans + (if isBody then 1 else 0) }
    let kinds := ((j.getObjValD "gaps").getArr?.toOption.getD #[]).toList.map fun g =>
      (g.getObjValAs? String "kind").toOption.getD "?"
    let located := ["unsited", "unsitedBlock", "slotWithoutRoot", "projectionCall"]
    if isBody && !kinds.isEmpty && kinds.all located.contains then
      let why := ((M.func? sym).map fun f => (Read.gapsWhy f j).toOption.getD ["unreadable"]).getD ["no U function"]
      c := { c with locatedOnly := c.locatedOnly + 1, locatedDead := c.locatedDead + (if why.isEmpty then 1 else 0) }
      for w in why do c := { c with locatedLive := c.locatedLive.add w }
    if isBody && r.isOk && kinds.any located.contains then
      c := { c with readLocated := c.readLocated + 1,
                    readLocatedClass := c.readLocatedClass + (if kinds.contains "class" then 1 else 0) }
    -- A plan read for the heap tier alone (`Origin.heap`) has no verdict of its own: as one not read.
    let r := r.bind fun r => if r.isHeap then .error "class scalar: T5: a memory address (heap tier)" else .ok r
    match r with
    | .error e =>
      let gaps := if e.startsWith "gaps: " then (((e.drop 6).toString.splitOn ", ").foldl
        (fun acc x => if acc.contains x then acc else acc ++ [x]) [])
        else if e.startsWith "class " then [((e.splitOn " (").headD e)] else [e]
      for g in gaps do c := { c with unread := c.unread.add g }
      status := status.insert sym (some s!"unread: {gaps.headD e}")
      let body? := ((((j.getObjValD "origin").getObjValD "body").getObjValAs? String "key").toOption.bind keys.get?).bind
        fun fid => (P.funcs[fid]?).bind Func.body?
      let (needs, live) := match body? with
        | some b => (needsOf P b, liveNeedsOf P b)
        | none => ([], [])
      IO.println s!"plan\t{path}\t{sym}\t{kind}\tunread\t{tab e}\t-\t\t{", ".intercalate needs}\t{", ".intercalate live}"
    | .ok r =>
      c := { c with read := c.read + 1, bodyRead := c.bodyRead + (if isBody then 1 else 0) }
      if isBody then
        let ok := localOk.getD r.symbol false
        let cov := covered r
        let why := whyFnB B P M fns r
        if ok != why.isNone then
          c := { c with mismatches := c.mismatches + 1 }
          IO.println s!"mismatch\t{path}\t{sym}\t{ok}\t{why}"
        let (needs, live, after) := match r.func? with
          | some fid => match (P.funcs[fid]?).bind Func.body? with
            | some b => (needsOf P b, liveNeedsOf P b, liveNeedsAfter P b r)
            | none => ([], [], [])
          | none => ([], [], [])
        if let some fid := r.func? then
          if let some b := (P.funcs[fid]?).bind Func.body? then
            for (k, v) in foldVerdicts P b r do
              c := { c with foldCounted := c.foldCounted + 1, foldAccepted := c.foldAccepted + (if v.isNone then 1 else 0) }
              if let some why := v then c := { c with foldRefused := c.foldRefused.add s!"{k}: {why}" }
        if cov then c := { c with covered := c.covered + 1 }
        else if ok then
          let fs := closureP P M fns r
          let Bfs := computeBudgets P M fs
          let why' :=
            if !(budgetOf Bfs r.symbol < Fe.Sonatina.H.heapBudget) then "budget"
            else match fs.find? (fun r' => !(r'.isHeap || checkFnB Bfs P M fs r')) with
              | some r' => category ((whyFnB Bfs P M fs r').getD "?")
              | none => "?"
          c := { c with uncovered := c.uncovered.add why' }
        if ok then c := { c with accepted := c.accepted + 1 }
        else c := { c with refused := c.refused.add (category (why.getD "?")) }
        for n in needs do c := { c with needs := c.needs.add n }
        status := status.insert sym (if ok then none else some (category (why.getD "?")))
        IO.println s!"plan\t{path}\t{sym}\t{kind}\tread\t{cls}\t{ok}\t{tab (why.getD "")}\t{", ".intercalate needs}\t{", ".intercalate live}\t{", ".intercalate after}\t{cov}"
      else
        status := status.insert sym none
        IO.println s!"plan\t{path}\t{sym}\t{kind}\tread\t{cls}\t-\t\t"
  -- before tip T4c1 and now, per body plan
  for (((sym, r0), (_, r1)), j) in (before.zip plans).zip jsonPlans.toList do
    let .ok key := ((j.getObjValD "origin").getObjValD "body").getObjValAs? String "key" | continue
    let some fid := keys[key]? | continue
    let some b0 := (P.funcs[fid]?).bind Func.body? | continue
    let nowWhy := match r1 with
      | .error e => s!"unread: {e}"
      | .ok r => (whyFnB B P M fns r).getD "accepted"
    let now := category nowWhy
    let n2 := (bodies[key]?).map (Read.n2Body resolve ·)
    let differs := match n2 with
      | some (.ok n) => n.body.blocks != b0.blocks
      | _ => false
    if differs then
      c := { c with renamed := c.renamed + 1 }
      if let .error e := r1 then if e.startsWith "N2" then c := { c with renameWhy := c.renameWhy.add (category e) }
    let .ok r0 := r0 | continue
    c := { c with readBefore := c.readBefore + 1 }
    let why0 := whyFnT false P M fns r0
    if why0.isNone then c := { c with acceptedBefore := c.acceptedBefore + 1 }
    -- A fold's refusal: at an N0 statement N2 folded or dropped, or a range refusal after one.
    let some (.ok n) := n2 | continue
    unless differs do continue
    let some why0 := why0 | continue
    let some s := whereFn false P M fns r0 | continue
    let some al := (Read.align P b0 n.body n.corr).toOption | continue
    let entry := ((al.stmts.lookup b0.entry).getD [])
    let gone := entry.filterMap fun (s0, s2?) =>
      match s2? with
      | none => some s0
      | some s2 => match ((b0.blocks[b0.entry]?).bind fun bl => bl.statements.toList.find? (·.id == s0)),
          ((n.body.blocks[b0.entry]?).bind fun bl => bl.statements.toList.find? (·.id == s2)) with
        | some a, some z => match a.kind, z.kind with
          | .define _ e, .define _ (.const _) => if e matches .const _ then none else some s0
          | _, _ => none
        | _, _ => none
    let upTo := (entry.map (·.1)).takeWhile (· != s) ++ [s]
    let isFold := (why0.startsWith "statement" && gone.contains s) || (why0.startsWith "ranges" && upTo.any gone.contains)
    if isFold then
      c := { c with foldBefore := c.foldBefore.add (category why0), foldNow := c.foldNow.add now }
      IO.println s!"fold\t{path}\t{sym}\t{tab why0}\t{tab nowWhy}"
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
      let whyOpt := recvWhy P M fns i w
      if ok != whyOpt.isNone then
        c := { c with mismatches := c.mismatches + 1 }
        IO.println s!"armMismatch\t{path}\t{i}\t{arm.name}\t{ok}\t{whyOpt}"
      let why := if ok then "" else whyOpt.getD "?"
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
      let live := (liveReach M w).drop 1
      let liveBlocked := live.filter fun g => match status.get? g with
        | some none => false
        | _ => true
      let liveUnread := live.filter fun g => match status.get? g with
        | some (some why) => why.startsWith "unread"
        | some none => false
        | none => true
      c := { c with armsLiveRead := c.armsLiveRead + (if liveUnread.isEmpty then 1 else 0),
                    armsLiveAccepted := c.armsLiveAccepted + (if liveBlocked.isEmpty then 1 else 0) }
      IO.println s!"arm\t{path}\t{i}\t{arm.name}\t{ok}\t{tab why}\t{fs.length}\t{unread.length}\t{blocks.length - unread.length}\t{tab (", ".intercalate cats)}\t{",".intercalate live}"
  -- init, and the whole check
  let iok := initOkFull P M U.initEntry fns || initOkImm P M U.initEntry fns
  let iwhyOpt := initWhy P M U.initEntry fns
  if iok != iwhyOpt.isNone then
    c := { c with mismatches := c.mismatches + 1 }
    IO.println s!"initMismatch\t{path}\t{iok}\t{iwhyOpt}"
  let iwhy := if iok then "" else iwhyOpt.getD "?"
  c := { c with inits := c.inits + (if iok then 1 else 0), initWhy := if iok then c.initWhy else c.initWhy.add (category iwhy) }
  IO.println s!"init\t{path}\t{iok}\t{tab iwhy}"
  let all := checkFull P U ⟨fns, []⟩
  let part := checkFull P U ⟨fns, refusedArms⟩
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
    IO.println s!"# plans {c.plans} (bodies {c.bodyPlans}); read {c.read} (bodies {c.bodyRead}); checkFn accepts {c.accepted}; closure covered {c.covered}; mismatches {c.mismatches}"
    IO.println s!"# before tip T4c1: body plans read {c.readBefore}, accepted {c.acceptedBefore}; N2 not N0 {c.renamed}"
    for l in c.renameWhy.lines "renaming refused" do IO.println l
    IO.println s!"# first refusal a fold's before tip T4c1: {c.foldNow.fold (fun n _ k => n + k) 0}"
    for l in c.foldBefore.lines "fold: before" do IO.println l
    for l in c.foldNow.lines "fold: now" do IO.println l
    IO.println s!"# folds (upper bound, live blocks of read body plans) {c.foldCounted}: the evaluator accepts {c.foldAccepted}"
    for l in c.foldRefused.lines "fold refused" do IO.println l
    IO.println s!"# located-only body plans {c.locatedOnly}: all located gaps dead {c.locatedDead}"
    for l in c.locatedLive.lines "located-only live" do IO.println l
    IO.println s!"# body plans read with a located gap {c.readLocated} (with a class gap too {c.readLocatedClass})"
    for l in c.unread.lines "unread" do IO.println l
    for l in c.refused.lines "refused" do IO.println l
    for l in c.uncovered.lines "accepted, a callee refused" do IO.println l
    for l in c.needs.lines "needs" do IO.println l
    IO.println s!"# arms {c.arms}: S6 accepts {c.armsOk}; reach all read {c.armsReachRead}; reach all accepted {c.armsReachAccepted}; live reach all read {c.armsLiveRead}; live reach all accepted {c.armsLiveAccepted}"
    for l in c.armWhy.lines "arm refused" do IO.println l
    for l in c.armBlock.lines "arm reach blocked" do IO.println l
    for l in c.armOnly.lines "arm reach blocked only" do IO.println l
    IO.println s!"# inits {c.contracts - c.errors}: accepted {c.inits}"
    for l in c.initWhy.lines "init refused" do IO.println l
    IO.println s!"# check: nothing left out {c.checkAll}; refused arms left out {c.checkSome}"
