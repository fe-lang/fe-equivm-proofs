import Fe.Sonatina.Link2.HeapHalt
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The heap tier's statement rules on a corpus

`lake lean scripts/HeapStmtCensus.lean -- --run scripts/HeapStmtCensus.lean [-v] ROOT…`: for each `<C>.link2.json` under
each `ROOT`, with its sidecar and spec IR beside it, the calls of memory builtins in the N bodies of the families that
reach raw memory, each asked of `heapOk` with the facts every variant's walk has before the instructions that carry it.
A record is read as far as the rules need it, though `Read.planOf` refuse it (the reasons are counted); the N side is a guess in the rule's favour: every value is defined, at its type's class, a pointer's being `memWord`.
So the count bounds from above what the rules cover, and names the shapes they do not.  The other statements that define or
read a pointer are counted by shape.
-/

open Fe.IR Fe.Sonatina Fe.Sonatina.H Fe.Link2 Lean
open Fe.Sonatina.Stage3.Place (Select.moduleOfUnoptimized)

def has (s t : String) : Bool := (s.splitOn t).length > 1

def family? (k : String) : Option String :=
  if k.startsWith "std::evm::layout::mapping_slot<" then some "mapping_slot"
  else if has k " as std::evm::event::Event>::emit<" then some "emit"
  else if k.startsWith "std::evm::effects::revert_error<" then some "revert_error"
  else if k.startsWith "std::evm::effects::Call::send_value<" then some "send_value"
  else if has k "::return_value<" then some "return_value"
  else none

/-- The builtins that touch raw memory. -/
def memBuiltin : Builtin → Bool
  | .Malloc | .PtrOffsetBytes | .Mload | .Mstore | .Mstore8 | .Mcopy | .ZeroMem | .CallDataCopy | .ReturnDataCopy
  | .CodeCopy | .Keccak256 | .Log0 | .Log1 | .Log2 | .Log3 | .Log4 | .Revert | .ReturnData | .Call | .StaticCall
  | .DelegateCall | .Create | .Create2 | .ExtCodeCopy | .TryMalloc | .Realloc | .TryRealloc | .IntrinsicKeccak256
  | .IntrinsicKeccakWords => true
  | _ => false

/-- The N values an expression reads by value. -/
def operandsOf : Fe.IR.Expr → List ValueId
  | .forward a | .projectValue a _ | .structuralRepack a _ | .unary _ a | .pointerCast a _ | .scalarCast a _
  | .arrayRepeat _ a | .getEnumTag a | .isEnumVariant a _ => [a.value]
  | .binary _ a z => [a.value, z.value]
  | .aggregateMake _ fs | .enumMake _ _ fs | .call _ _ fs _ => fs.toList.map (·.value)
  | _ => []

def ctor {α : Type} [Repr α] (x : α) : String :=
  (((reprStr x).takeWhile (fun c => c != ' ' && c != '\n')).toString.splitOn ".").getLast?.getD ""

def instName (i : HStmt) : String := match i.inst with
  | .base (.bin op ..) => s!"bin {ctor op}"
  | .base (.cast op ..) => s!"cast {ctor op}"
  | .base (.evm op ..) => s!"evm {ctor op}"
  | .base x => ctor x
  | x => ctor x

/-- The facts before each instruction, on every path from block `b`. -/
partial def trace (specs : List HSpec) (U : HModule) (f : HFunc) (prev b : Nat) (F : AbsU) :
    StateM (Array (Nat × Nat × AbsU)) Unit := do
  if (← get).size > 200000 then return
  let some blk := f.block? b | return
  let some vals := phiFacts F prev blk.phis F.vals | return
  let mut F : AbsU := { F with vals }
  let mut k := 0
  for i in blk.body do
    modify (·.push (b, k, F))
    match stmtsU (checkOps specs) U f [i] F 0 with
    | some (some (F', _)) => F := F'
    | _ => return
    k := k + 1
  modify (·.push (b, k, F))
  match blk.term with
  | .base t => for d in succsU F t do trace specs U f b d F
  | _ => return

def bodyOf (P : Program) (r : FnRec) : Option Body := do
  match (← P.funcs[← r.func?]?).kind with
  | .body _ _ _ _ b => some b
  | _ => none

abbrev Tally := Std.HashMap String Nat

def Tally.lines (t : Tally) : List (String × Nat) := (t.toArray.qsort fun a b => a.2 > b.2).toList

partial def records (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← records e.path)
    else if e.fileName.endsWith ".link2.json" then out := out.push e.path
  return out

/-- The record of a plan as far as the statement rules read it, its gaps and classes passed over. -/
def laxRec (P : Program) (keyOf : String → Option FuncId) (resolve : Json → Except String Json)
    (bodies : String → Option Json) (p : Json) : Except String FnRec := do
  let key ← (← (← p.getObjVal? "origin").getObjVal? "body").getObjValAs? String "key"
  let some fid := keyOf key | throw "no function"
  let some (FuncKind.body _ _ _ _ b0) := (P.funcs[fid]?).map (·.kind) | throw "no body"
  let r : FnRec :=
    { symbol := ← p.getObjValAs? String "symbol", origin := .body fid [] false, params := [], ret := .erased, prologue := []
      blocks := [], helpers := [], roots := [], phis := [], paramStores := [], edges := [], sides := [], terms := []
      values := ← (← Read.listAt p "values").mapM fun x => do
        return (← Read.natAt x "n", ← Read.valSrc (← x.getObjVal? "u"))
      stmts := ← (← Read.listAt p "stmts").mapM fun x => do
        return (← Read.natAt x "n", ← Read.rangesAt x "at") }
  match bodies key with
  | some bj => do
    let n2 ← Read.n2Body resolve bj
    if n2.body.blocks == b0.blocks then pure r else pure (Read.rename P b0 (← Read.align P b0 n2.body n2.corr) r)
  | none => pure r

/-- Why `heapOk` refuses, its first part that does. -/
def why (P : Program) (r : FnRec) (a : Abs) (structs : List (String × List Ty)) (F : AbsU) (v : ValueId) (bn : Builtin)
    (ps : Array TypeId) (res : TypeId) (args : Array Fe.IR.Operand) (seg : List HStmt) : String := match seg with
  | [i] => match heapInst bn i.inst, heapRes P bn res, stepU structs F i with
    | none, _, _ => s!"no rule for {instName i}"
    | _, none, _ => "result type"
    | _, _, none => "facts"
    | some ops, some _, some _ =>
      if !ps.toList.all (wordParam P) then "parameter types"
      else if !opsOk r a args.toList ops then
        "operands " ++ toString (args.toList.map fun o => (reprStr (a.cls o.value)).take 40)
      else if !heapSide F i.inst then "side: offset out of block or unknown"
      else s!"result held {(reprStr (r.val v)).take 40}, U binds {i.dsts.length}"
  | _ => s!"shape: {", ".intercalate (seg.map instName)}"

def main (args : List String) : IO Unit := do
  let verbose := args.contains "-v"
  let mut ok : Tally := {}
  let mut all : Tally := {}
  let mut bad : Tally := {}
  let mut errors := 0
  let mut ptrs : Tally := {}
  let mut bodies : Tally := {}
  for root in args.filter (· != "-v") do
    for p in (← records root).qsort (·.toString < ·.toString) do
      let dir := p.parent.getD "."
      let name := ((p.fileName.getD "").dropEnd ".link2.json".length).toString
      let text ← IO.FS.readFile p
      let .ok linked := Program.link (← IO.FS.readFile (dir / "spec-ir.library.json"))
        (← IO.FS.readFile (dir / s!"{name}.spec-ir.json")) | errors := errors + 1
      let .ok U := Select.moduleOfUnoptimized (← IO.FS.readFile (dir / s!"{name}.sidecar.json")) | errors := errors + 1
      let P := linked.program
      let M := U.module
      let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
      let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
      let .ok plans := Read.planOf P keys.get? (Link.resolve tkeys keys) M text | errors := errors + 1
      let keyOf : Std.HashMap Nat String := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert i k) {}
      let j := (Json.parse text).toOption.getD .null
      let byKey : Std.HashMap String Json := ((j.getObjValD "bodies").getArr?.toOption.getD #[]).foldl (fun m b =>
        match b.getObjValAs? String "key" with | .ok k => m.insert k b | .error _ => m) {}
      let recs : Std.HashMap String (Except String FnRec) := ((j.getObjValD "plans").getArr?.toOption.getD #[]).foldl
        (fun m p => match p.getObjValAs? String "symbol" with
          | .ok s => m.insert s (laxRec P keys.get? (Link.resolve tkeys keys) (byKey[·]?) p)
          | .error _ => m) {}
      let unread : Std.HashMap String String := plans.foldl (fun m (s, r) => match r with
        | .ok _ => m | .error e => m.insert s ((e.take 60).toString)) {}
      for (sym, _) in plans do
        let some f := M.func? sym | continue
        let some (.ok r) := recs[sym]? | continue
        let some fam := (r.func?.bind (keyOf[·]?)).bind family? | continue
        let (res, st) := computeU M sym (f.params.map fun _ => .top) []
        let .ok _ := res | do bodies := bodies.alter s!"{fam}: no variant" (fun n => some (n.getD 0 + 1)); continue
        bodies := bodies.alter s!"{fam}: walked" (fun n => some (n.getD 0 + 1))
        for g in (st.specs.map (·.symbol)).eraseDups do
          let some gf := M.func? g | continue
          if let some e := unread[g]? then bodies := bodies.alter s!"{fam}: reader refuses: {e}" (fun n => some (n.getD 0 + 1))
          let r ← match recs[g]? with
            | some (.ok r) => pure r
            | some (.error e) => bodies := bodies.alter s!"{fam}: no record: {e.take 60}" (fun n => some (n.getD 0 + 1)); continue
            | none => bodies := bodies.alter s!"{fam}: no plan" (fun n => some (n.getD 0 + 1)); continue
          let some b := bodyOf P r | continue
          let some entry := gf.blocks.head? | continue
          let mut facts : Std.HashMap (Nat × Nat) (List AbsU) := {}
          for s in st.specs.filter (·.symbol == g) do
            let ((), t) := (trace st.specs M gf entry.id entry.id
              { vals := (gf.params.map (·.1)).zip s.args, blks := s.pre }).run #[]
            for (bu, k, F) in t do facts := facts.alter (bu, k) fun l => some (F :: l.getD [])
          let dN := (List.range b.values.size).filterMap fun v => do
            let info ← b.values[v]?
            if isPtrTy P (unwrapViewTy P info.ty) then some (v, Class.memWord) else (classOf P info.ty).map (v, ·)
          let a : Abs := { dN, dU := [], slots := default }
          for (blk : Fe.IR.Block) in b.blocks do
            for (sm : Statement) in blk.statements do
              if let .define v e := sm.kind then
                let ptr := fun (v : ValueId) => a.cls v == some .memWord
                let memCall := match e with
                  | .call _ h _ _ => match (P.funcs[h]?).map (·.kind) with
                    | some (FuncKind.intrinsic (.builtin bn) ..) => memBuiltin bn
                    | _ => false
                  | _ => false
                if !memCall && (ptr v || (operandsOf e).any ptr) then
                  let shape := match r.stmts.lookup sm.id with
                    | some [⟨bu, x, z⟩] => match gf.block? bu with
                      | some ub => ", ".intercalate (((ub.body.drop x).take (z - x)).map instName)
                      | none => "no block"
                    | _ => "no one range"
                  ptrs := ptrs.alter s!"{ctor e}: {shape}{if (aliasOk P b r a sm).isSome then " (aliasOk)" else ""}" (fun n => some (n.getD 0 + 1))
              let .define v (.call _ h xs effs) := sm.kind | continue
              let some fn := P.funcs[h]? | continue
              let .intrinsic (.builtin bn) ps rty _ := fn.kind | continue
              unless memBuiltin bn do continue
              let line := s!"{fam}\t{ctor bn}"
              let verdict := match r.stmts.lookup sm.id with
                | some [⟨bu, x, z⟩] => match gf.block? bu with
                  | some ub =>
                    let seg := (ub.body.drop x).take (z - x)
                    match facts[(bu, x)]? with
                    | none => some "not reached"
                    | some Fs =>
                      if x == ub.body.length && Fs.all (fun F => heapHaltOk P r a F sm ub.term) then none
                      else if Fs.all fun F => (heapOk P b r M.structs (heapBudget - 1) a F sm seg).isSome then none
                      else match Fs.find? fun F => (heapOk P b r M.structs (heapBudget - 1) a F sm seg).isNone with
                        | some F => some ((if effs.isEmpty then "" else "effects; ") ++ why P r a M.structs F v bn ps rty xs seg)
                        | none => none
                  | none => some "no block"
                | some rs => some s!"{rs.length} ranges"
                | none => some "no range"
              if verdict == some "not reached" then
                bodies := bodies.alter s!"{fam}: statement not reached" (fun n => some (n.getD 0 + 1))
                continue
              all := all.alter line (fun n => some (n.getD 0 + 1))
              match verdict with
              | none => ok := ok.alter line (fun n => some (n.getD 0 + 1))
              | some w =>
                bad := bad.alter s!"{line}\t{w}" (fun n => some (n.getD 0 + 1))
                if verbose then IO.println s!"{p}\t{g}\t{sm.id}\t{line}\t{w}"
  for (k, n) in bodies.lines do IO.println s!"# {k} {n}"
  IO.println s!"# programs not read {errors}"
  for (k, n) in all.lines do IO.println s!"{k}\t{ok.getD k 0}/{n}"
  for (k, n) in ptrs.lines.take 25 do IO.println s!"# other statement on a pointer: {k} {n}"
  for (k, n) in bad.lines.take 60 do IO.println s!"refused {n}\t{k}"
