import Fe.Sonatina.Link2.HeapVariants
import Fe.Sonatina.Stage3.Steps.SelectRead
import Lean.Data.Json

/-!
# The heap tier's facts on a corpus

`lake lean scripts/HeapCensus.lean -- --run scripts/HeapCensus.lean ROOT…`: for each `<C>.sidecar.json` with its
`<C>.link2.json` under each `ROOT`, the functions of the families that reach raw memory, found by the key of the body
they lower (`origin.body.key`), each walked by `computeU` with nothing known of its arguments.  It counts, per family,
the functions whose heap accesses the facts prove, the heap they take, and why the others fail; per program the variants
found, and that `specOk` accepts each of them.  It reads U alone.
-/

open Fe.Sonatina Fe.Sonatina.H Fe.Link2 Lean

def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The family of a body's key. -/
def family? (k : String) : Option String :=
  if k.startsWith "std::evm::layout::mapping_slot<" then some "mapping_slot"
  else if has k " as std::evm::event::Event>::emit<" then some "emit"
  else if k.startsWith "std::evm::effects::revert_error<" then some "revert_error"
  else if k.startsWith "std::evm::effects::Call::send_value<" then some "send_value"
  else if has k "::return_value<" then some "return_value"
  else if ["call<", "decode_call_output<", "contract_init_code<", "Create::create<", "Create::create2<"].any
      (fun s => k.startsWith ("std::evm::effects::" ++ s)) then some "other raw memory"
  else none

abbrev Tally := List (String × Nat)

def Tally.add (t : Tally) (k : String) : Tally := match t with
  | [] => [(k, 1)]
  | (q, n) :: t => if q == k then (q, n + 1) :: t else (q, n) :: Tally.add t k

structure Fam where
  ok : Nat := 0
  budgets : Tally := []
  fails : Tally := []
  deriving Inhabited

partial def sidecars (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← sidecars e.path)
    else if e.fileName.endsWith ".sidecar.json" then out := out.push e.path
  return out

def main (args : List String) : IO Unit := do
  let verbose := args.contains "-v"
  let mut fams : List (String × Fam) := []
  let mut vars : Array (Nat × Nat × String) := #[]
  let mut bad := 0
  let mut unread := 0
  for root in args.filter (· != "-v") do
    for p in (← sidecars root).qsort (·.toString < ·.toString) do
      let stem := (p.fileName.getD "").dropEnd ".sidecar.json".length |>.toString
      let dir := p.parent.getD "."
      let side ← IO.FS.readFile p
      let .ok j := Json.parse (← IO.FS.readFile (dir / s!"{stem}.link2.json")) | unread := unread + 1
      let .ok U := Stage3.Place.Select.moduleOfUnoptimized side | do
        unread := unread + 1
        IO.println s!"unread\t{p}"
      let M := U.module
      let mut st : FindState := {}
      for q in (j.getObjValD "plans").getArr?.toOption.getD #[] do
        let some sym := (q.getObjValAs? String "symbol").toOption | continue
        let some key := (((q.getObjValD "origin").getObjValD "body").getObjValAs? String "key").toOption | continue
        let some fam := family? key | continue
        let some f := M.func? sym | continue
        let (r, st') := computeU M sym (f.params.map fun _ => .top) [] st
        st := { st' with stack := [], steps := 0 }
        let t := (fams.lookup fam).getD {}
        let t := match r with
          | .ok s => { t with
              ok := t.ok + 1, budgets := t.budgets.add (if s.post.isSome then toString s.budget else "halts") }
          | .error e => { t with fails := t.fails.add ((e.take 160).toString) }
        fams := (fam, t) :: fams.filter (·.1 != fam)
        if verbose then
          let verdict := match r with | .ok s => s!"ok {s.budget}" | .error e => (e.take 160).toString
          IO.println s!"{fam}\t{stem}\t{sym}\t{verdict}"
      for s in st.specs do
        unless specOk M st.specs s do
          bad := bad + 1
          IO.println s!"specOk refuses\t{p}\t{s.symbol}"
      vars := vars.push (st.specs.length, (st.specs.map (·.symbol)).eraseDups.length, stem)
  for (fam, t) in fams do
    IO.println s!"{fam}: {t.ok}/{t.ok + (t.fails.map (·.2)).foldl (· + ·) 0}  spent {t.budgets}"
    for (w, n) in (t.fails.toArray.qsort (·.2 > ·.2)).toList.take 14 do IO.println s!"    {n} {w.replace "\n" " "}"
  let vs := vars.qsort fun a b => a.1 > b.1
  IO.println s!"variants (count, functions, program): {(vs.toList.take 6)}"
  IO.println <| s!"total variants {vs.foldl (· + ·.1) 0}, functions {vs.foldl (· + ·.2.1) 0}, programs {vs.size}; " ++
    s!"unread {unread}; specOk refuses {bad}"
