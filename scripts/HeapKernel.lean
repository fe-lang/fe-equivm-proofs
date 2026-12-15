import Fe.Sonatina.Link2.HeapVariants
import Fe.Sonatina.Stage3.Steps.SelectRead
import Fe.Sonatina.Link2.Read

/-!
# The kernel's time for the heap tier's variants

`FILE=<C>.sidecar.json FN=<symbol>|* lake env lean scripts/HeapKernel.lean`: finds the variants (`computeU`) that the
heap families' functions of the program need (`FN=*`), or one function, then has the kernel decide `specOk` of each
against the list, over the module cut to the functions the variants name, and prints the times.
-/

open Fe.Sonatina Fe.Sonatina.H Fe.Link2 Lean Elab Command

deriving instance ToExpr for GInit
deriving instance ToExpr for AggArg
deriving instance ToExpr for DivOvfOp
deriving instance ToExpr for HInst
deriving instance ToExpr for HTerm
deriving instance ToExpr for HStmt
deriving instance ToExpr for HBlock
deriving instance ToExpr for HFunc
deriving instance ToExpr for HGlobal
deriving instance ToExpr for HModule
deriving instance ToExpr for AVal
deriving instance ToExpr for ABlk
deriving instance ToExpr for HPost
deriving instance ToExpr for HSpec

def rawMemory (k : String) : Bool :=
  ["std::evm::layout::mapping_slot<", "std::evm::effects::revert_error<", "std::evm::effects::Call::send_value<"].any
    (fun s => k.startsWith s) || (k.splitOn " as std::evm::event::Event>::emit<").length > 1 ||
    (k.splitOn "::return_value<").length > 1

def addDef (n : Name) (ty v : Expr) : CommandElabM Unit := liftCoreM <| addDecl <|
  .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

run_cmd do
  let some file ← IO.getEnv "FILE" | throwError "FILE"
  let fn := (← IO.getEnv "FN").getD "*"
  let .ok U := Stage3.Place.Select.moduleOfUnoptimized (← IO.FS.readFile file) | throwError "unread"
  let M := U.module
  let link := file.replace ".sidecar.json" ".link2.json"
  let .ok j := Json.parse (← IO.FS.readFile link) | throwError "unread"
  let mut st : FindState := {}
  let t0 ← IO.monoMsNow
  for q in (j.getObjValD "plans").getArr?.toOption.getD #[] do
    let some sym := (q.getObjValAs? String "symbol").toOption | continue
    let some key := (((q.getObjValD "origin").getObjValD "body").getObjValAs? String "key").toOption | continue
    unless (if fn == "*" then rawMemory key else sym == fn) do continue
    let some f := M.func? sym | continue
    let (_, st') := computeU M sym (f.params.map fun _ => .top) [] st
    st := { st' with stack := [], steps := 0 }
  let t1 ← IO.monoMsNow
  let names := (st.specs.map (·.symbol)).eraseDups
  let M' : HModule := { M with funcs := M.funcs.filter fun f => names.contains f.name, globals := [] }
  logInfo m!"{st.specs.length} variants of {names.length} functions, found in {t1 - t0} ms"
  addDef `HeapKernel.U (mkConst ``HModule) (toExpr M')
  addDef `HeapKernel.specs (toTypeExpr (List HSpec)) (toExpr st.specs)
  let t2 ← IO.monoMsNow
  logInfo m!"literals added in {t2 - t1} ms"
  -- The kernel is called directly: `addDecl` checks a theorem on another thread, which no timer here would see.
  let env := (← getEnv)
  let check (k : Nat) (s : HSpec) : CommandElabM Bool := do
    let lhs := mkApp3 (mkConst ``specOk) (mkConst `HeapKernel.U) (mkConst `HeapKernel.specs) (toExpr s)
    let prop := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``true)
    let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let d : Declaration :=
      .thmDecl { name := .num `HeapKernel.ok k, levelParams := [], type := prop, value := pf }
    match env.toKernelEnv.addDeclCore 0 100000 d none with
    | .ok e => return (e.find? (.num `HeapKernel.ok k)).isSome
    | .error _ => return false
  let mut times : Array (Nat × String) := #[]
  let mut refused : Nat := 0
  let mut k : Nat := 0
  for s in st.specs do
    let a ← IO.monoMsNow
    unless ← check k s do refused := refused + 1
    k := k + 1
    times := times.push ((← IO.monoMsNow) - a, s.symbol)
  let sorted := times.qsort fun a b => a.1 > b.1
  logInfo m!"kernel total {times.foldl (· + ·.1) 0} ms, refused {refused}; slowest {(sorted.toList.take 10)}"
  -- Controls the kernel must refuse: a variant promising the wrong budget, one promising a return that is not there.
  let mut caught : Nat := 0
  let mut tried : Nat := 0
  for s in st.specs do
    if s.budget > 0 then
      tried := tried + 1
      unless ← check k { s with budget := s.budget - 1 } do caught := caught + 1
      k := k + 1
  logInfo m!"controls (budget one too small) refused {caught} of {tried}"
