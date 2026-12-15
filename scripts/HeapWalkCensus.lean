import Fe.Sonatina.Link2.HeapWalk
import Fe.Sonatina.Link2.Read

/-!
# The heap tier's check on a corpus

`lake lean scripts/HeapWalkCensus.lean -- --run scripts/HeapWalkCensus.lean [-v] ROOT…`: for each `<C>.link2.json` under
each `ROOT`, with its spec IR and sidecar, `heapFuncOk` on the plans of the families that reach raw memory, found by the
key of the body they lower.  A refusal is traced (`walkWhy`, which follows `walk`): the variant, the statement and what
the walk knew there.
-/

open Lean Fe.IR Fe.Link2 Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def has (s t : String) : Bool := (s.splitOn t).length > 1

def family? (k : String) : Option String :=
  if k.startsWith "std::evm::layout::mapping_slot<" then some "mapping_slot"
  else if has k " as std::evm::event::Event>::emit<" then some "emit"
  else if k.startsWith "std::evm::effects::revert_error<" then some "revert_error"
  else if k.startsWith "std::evm::effects::Call::send_value<" then some "send_value"
  else if has k "::return_value<" then some "return_value"
  else if ["call<", "decode_call_output<", "contract_init_code<", "Create::create<", "Create::create2<"].any
      (fun s => k.startsWith ("std::evm::effects::" ++ s)) then some "other raw memory"
  else none

/-- A text on one line. -/
def oneLine (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· != ""))

/-- `walk`, with the first place it refuses. -/
partial def walkWhy (C : HCtx) (sp : HSpec) (n : BlockId) (bN : Fe.IR.Block) (k u : Nat) (tm : HTerm) (is : List HStmt)
    (a : Abs) (F : AbsU) (τ : List (Nat × Class)) : Except String Unit := do
  let fail {α : Type} (s : String) : Except String α :=
    throw s!"{sp.symbol}: block {n} statement {k} u{u}: {s}"
  let (u', len) := C.hint n u bN.statements[k]?
  let show_ := s!"{(reprStr bN.statements[k]?).take 300} ~ {(reprStr (is.take len)).take 400} facts {(reprStr F).take 700} tau {reprStr τ} slots {(reprStr a.slots).take 500} spent {a.spent} val {match bN.statements[k]? with | some ⟨_, .define v _⟩ => reprStr (C.r.val v) | _ => ""} dN {(reprStr (a.dN.take 12)).take 700}"
  if is.isEmpty && u' != u then
    let .base (.jump d) := tm | fail s!"a U block on the way to {u'}"
    let some bU := C.f.block? d | fail "no block"
    unless bU.phis.isEmpty && bU.id == d do fail "a phi on the way"
    walkWhy C sp n bN k d bU.term bU.body a F τ
  else match bN.statements[k]? with
    | some st =>
      if is.isEmpty && haltTerm tm && k == (carried bN tm).length then
        if heapHaltOk C.P C.r a F st tm || blkTermOk C.P C.U C.r [] (endSh n bN u tm a) then return ()
        else fail s!"a halt {reprStr tm} {show_}"
      else
        let seg := is.take len
        match seg with
        | [i] =>
          if noCall i then
            match tm, is with
            | .base (.br _ _ d), [_] => match C.f.block? d with
              | some bU => match splitCheckedOk C.P C.b C.r ⟨u, [], [], tm⟩ d a st i, factsStep C.U.structs F i with
                | some (_, a'), some F' => walkWhy C sp n bN (k + 1) d bU.term bU.body a' F' τ
                | _, _ => match segOk C a F τ st [i] with
                  | some (a', F') => walkWhy C sp n bN (k + 1) u tm [] a' F' τ
                  | none => fail show_
              | none => fail "no block"
            | _, _ => match segOk C a F τ st [i] with
              | some (a', F') => walkWhy C sp n bN (k + 1) u tm (is.drop len) a' F' τ
              | none => fail show_
          else match callHOk C.P C.fns C.specs C.budget C.b C.r a F τ st i with
            | some (some (a', F')) => walkWhy C sp n bN (k + 1) u tm (is.drop len) a' F' τ
            | some none => return ()
            | none =>
              let more := match i.inst with
                | .base (.call g ops) =>
                  let cs := ops.map F.op
                  let (args, pre, γ) := F.callArgs cs
                  match findSpec C.specs g args pre, recOf C.fns g with
                  | some sp, some r' =>
                    s!"gives {F.gives γ cs sp.args sp.pre} tau {reprStr (specTau r' sp.args)} callOk {(callOkB [(g, sp.budget)] C.budget C.P C.fns C.b C.r a st [i] true).isSome} facts {sp.post.map (F.callOk γ)} params {reprStr r'.params} ret {reprStr r'.ret} budget {sp.budget} of {C.budget} plain {(callOk C.P C.fns C.b C.r a st [i]).isSome} caps {match st.kind with | .define _ (.call _ _ as _) => erasedCapsCallOk C.P a r' as | _ => false}"
                  | none, _ => s!"no variant {reprStr args} {reprStr pre}"
                  | _, none => s!"no record"
                | _ => ""
              fail s!"call: {more} {show_}"
        | seg => match segOk C a F τ st seg with
          | some (a', F') => walkWhy C sp n bN (k + 1) u tm (is.drop len) a' F' τ
          | none => match lentOk C a F bN k tm is with
            | some (a', F', d', bU, is') => walkWhy C sp n bN (k + 4) d' bU.term is' a' F' []
            | none => fail show_
    | none =>
      unless is.isEmpty && k == (carried bN tm).length do fail s!"instructions left {reprStr is}"
      let bs := endSh n bN u tm a
      let blks := (succsOf bN tm).filterMap fun (t, d) => targetOf C a t d
      unless blkTermOk C.P C.U C.r blks bs do fail s!"terminator {reprStr bN.terminator} ~ {reprStr tm} {show_}"
      match tm with
      | .base (.ret vs) => unless retOk sp a F vs.head? do fail s!"return {reprStr sp} spent {a.spent} {show_}"
      | _ => for bt in blks do
          unless deadEdge F tm bt.u do
            let some vals := phiFacts F u bt.bU.phis F.vals | fail "phi facts"
            unless blockPhisOk C.b C.r bt.n bt.u bt.blkN bt.bU bt.base do fail s!"phis of {bt.n} {show_}"
            walkWhy C sp bt.n bt.blkN 0 bt.u bt.bU.term bt.bU.body bt.base { F with vals } τ

def specWhy (P : Program) (U : HModule) (fns : List FnRec) (specs : List HSpec) (sp : HSpec) : Except String Unit := do
  let some r := recOf fns sp.symbol | throw s!"no record of {sp.symbol}"
  let some f := U.func? sp.symbol | throw "no function"
  let some func := r.func?.bind (P.funcs[·]?) | throw "no N function"
  let some b := func.body? | throw "no body"
  let r₀ := r.atEntry b
  let some pro := f.blocks.head? | throw "no block"
  let some bN := b.blocks[b.entry]? | throw "no entry"
  let .base (.jump d) := pro.term | throw s!"{sp.symbol}: entry terminator"
  let some bU := f.block? d | throw "no block"
  let some x := pro.body.foldlM (proStep U.structs P b r.prologue)
      ⟨r₀, entryAbsB true P b r₀ f.params, ⟨(f.params.map (·.1)).zip sp.args, sp.pre⟩, specTau r sp.args, []⟩
    | throw s!"{sp.symbol}: prologue {(reprStr pro.body).take 300} {reprStr r.prologue} dU {reprStr (entryAbsB true P b r₀ f.params)} roots {reprStr r₀.roots} cls {r.prologue.map fun p => (b.roots[p.1]?).map fun i => reprStr (classOf P i.ty)} facts {(factsStep U.structs ⟨[], []⟩ (pro.body.headD default)).isSome}"
  unless entryOk P b r₀ f.params do throw s!"{sp.symbol}: entryOk"
  unless helpersOk f x.r.helpers do throw s!"{sp.symbol}: helpers"
  walkWhy ⟨P, U, fns, specs, sp.budget, b, x.r, f, x.dead⟩ sp b.entry bN 0 d bU.term bU.body x.a x.F x.τ

partial def recordsUnder (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← recordsUnder e.path)
    else if e.fileName.endsWith ".link2.json" then out := out.push e.path
  return out

def main (args : List String) : IO Unit := do
  let verbose := args.contains "-v"
  let mut tally : List ((String × String) × Nat) := []
  for root in args.filter (· != "-v") do
    for path in (← recordsUnder root).qsort (·.toString < ·.toString) do
      let dir := path.parent.getD "."
      let name := ((path.fileName.getD "").dropEnd ".link2.json".length).toString
      let text ← IO.FS.readFile path
      let .ok linked := Program.link (← IO.FS.readFile (dir / "spec-ir.library.json"))
        (← IO.FS.readFile (dir / s!"{name}.spec-ir.json")) | IO.println s!"error\t{path}\tspec ir"
      let .ok U := Select.moduleOfUnoptimized (← IO.FS.readFile (dir / s!"{name}.sidecar.json"))
        | IO.println s!"error\t{path}\tsidecar"
      let P := linked.program
      let M := U.module
      let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
      let tkeys : Std.HashMap String Nat := linked.typeKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
      let .ok plans := Read.planOf P keys.get? (Link.resolve tkeys keys) M text | IO.println s!"error\t{path}\trecord"
      let fns := plans.filterMap (·.2.toOption)
      let js := ((Json.parse text).toOption.map fun j => (j.getObjValD "plans").getArr?.toOption.getD #[]).getD #[]
      for ((sym, r), j) in plans.zip js.toList do
        let some key := (((j.getObjValD "origin").getObjValD "body").getObjValAs? String "key").toOption | continue
        let some fam := family? key | continue
        let verdict : Except String Unit := do
          let r ← r
          let some f := M.func? sym | throw "no function"
          let (res, st) := computeU M sym (f.params.map fun _ => .top) []
          let sp ← match res with
            | .ok sp => pure sp
            | .error e => throw s!"facts: {e}"
          if heapFuncOk P M [(sym, sp.budget)] fns r then return ()
          let mut done := []
          for sp in st.specs do
            specWhy P M (r :: fns.map FnRec.asBody) done sp
            unless specWalkOk P M (r :: fns.map FnRec.asBody) done sp do throw s!"{sp.symbol}: refused, no reason found"
            done := sp :: done
          throw "refused, no reason found"
        let (k, why) := match verdict with
          | .ok _ => ("ok", "")
          | .error e => ("refused", e)
        tally := match tally.lookup (fam, k) with
          | some n => ((fam, k), n + 1) :: tally.filter (·.1 != (fam, k))
          | none => ((fam, k), 1) :: tally
        if verbose then IO.println s!"{name}\t{sym}\t{fam}\t{k}\t{oneLine why}"
  for ((fam, k), n) in tally.mergeSort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)) do
    IO.println s!"# {fam}\t{k}\t{n}"
