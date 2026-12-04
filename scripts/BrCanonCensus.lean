import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Cfg.DefinedH

/-!
# `branch_canonicalize` and `sccp_fold` steps by change class (`s3/brcanon`)

`lake lean scripts/BrCanonCensus.lean -- --run scripts/BrCanonCensus.lean ROOT…`: for each sidecar (version 13) under each
`ROOT`, every function a step of kind `branch_canonicalize` or `sccp_fold` lists, as it stood before the step, against the
function of its name in the object after the step (`Group.subsBefore`, as `PassTable` has it), classified by the change.
One line per function step, tab separated: `row`, the sidecar, the place, the pass, the step kind, the section, the function,
the class.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

structure Row where
  place : Nat
  pass : String
  kind : String
  sec : String
  f : HFunc
  f' : Option HFunc
  structs : List (String × List Ty)

def rowsOf (place : Nat) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) : List Row :=
  (pcs.zip cs).zipIdx.flatMap fun ((pc, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := Group.before (cs.drop (i + 1)) h
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        s.changed.init.map (fun f => ⟨place + i, pc.name, s.kind, "init", f, hStep.init.module.func? f.name,
          hStep.init.module.structs⟩) ++
        s.changed.runtime.map fun f => ⟨place + i, pc.name, s.kind, "runtime", f, hStep.runtime.module.func? f.name,
          hStep.runtime.module.structs⟩

def rowsOfText (text : String) : Except String (List Row) := do
  let (f, d, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  let h₁ := e.before h₀
  let h₂ := d.before h₁
  let h7 := f.objLower.apply Early.Head.DChanged.before h₂
  let h5 := f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before h7)
  let h1 := f.constData.apply Early.Head.DChanged.before (f.objectCombine.apply Pre.Changed.before
    (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before h5)))
  return rowsOf 0 Group.constrefPasses f.constref h1 ++
    rowsOf plAggregate Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    rowsOf plRaw Group.rawPasses m.rawMemoryCleanup (r.before h)

/-! ## `branch_canonicalize` -/

def word256 : Ty → Bool
  | .int 256 => true
  | .ptr _ => true
  | _ => false

/-- The class of a changed block of a `branch_canonicalize` step: the comparison before the `br`, and what it became. -/
def brBlock (decls : List (Nat × Ty)) (ids : List Nat) (b b' : HBlock) : String :=
  match b.term, b'.term with
  | .base (.br (.var c) nz z), .base (.br (.var c') nz' z') =>
    match b.body.reverse, b'.body.reverse with
    | ⟨[(cd, .int 1)], .base (.cmp .ne x y)⟩ :: pre, ⟨[(cd', .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
      if cd == c && c' == cd' && pre == pre' && x == x' && y == y' && nz' == z && z' == nz && !(ids.contains c')
      then "ne->eq" else "other: ne->eq shape"
    | ⟨[(cd, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ :: pre, ⟨[(cd', .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
      if cd == c && c' == cd' && pre == pre' && x == x' && nz' == z && z' == nz && !(ids.contains c')
      then (if (decls.lookup x).any word256 then "ne0->is_zero" else "ne0->is_zero (x not 256-bit)")
      else "other: ne0 shape"
    | ⟨[(cd, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre, pre' =>
      if cd == c && pre == pre' && c' == x && nz' == nz && z' == z
      then (if decls.lookup x == some (.int 1) then "eq1->x" else "eq1->x (x not i1)")
      else "other: eq1 shape"
    | _, _ => "other: body shape"
  | _, _ => "other: terminator"

def brFunc (f f' : HFunc) : String :=
  if f.name != f'.name || f.params != f'.params || f.rets != f'.rets || f.blocks.length != f'.blocks.length then "other: header"
  else
    let cls := (f.blocks.zip f'.blocks).filterMap fun (b, b') =>
      if b == b' then none
      else if b.id != b'.id || b.phis != b'.phis then some "other: block id or phis"
      else some (brBlock f.decls f.ids b b')
    let kinds := (cls.eraseDups).toArray.qsort (· < ·) |>.toList
    if kinds.isEmpty then "unchanged" else " + ".intercalate kinds

/-! ## `sccp_fold` -/

def instTag : HInst → String
  | .base i => ((toString (repr i)).splitOn " ").headD "?" |>.replace "Fe.Sonatina.Inst." ""
  | i => ((toString (repr i)).splitOn " ").headD "?" |>.replace "Fe.Sonatina.H.HInst." ""

def zeroIdx : Operand → Option H.Val
  | .imm bits 0 => some (.int bits 0)
  | _ => none

/-- `gep ty b 0 … 0` and `bitcast b T`, with the same result: `gep` with zero offset. -/
def gepPair (structs : List (String × List Ty)) (s s' : HStmt) : String :=
  match s, s' with
  | ⟨[(d, t)], .gep ty b idxs⟩, ⟨[(d', t')], .base (.cast .bitcast b' t'')⟩ =>
    if d == d' && t == t' && t == t'' && b == b' && (match t with | .ptr _ => true | _ => false) then
      match idxs.mapM zeroIdx, ty with
      | some vs, .ptr _ =>
        if (gepOffset structs (fun v => v.word (fun _ => 0)) ty vs) == some 0 then "gep0->bitcast"
        else "gep0->bitcast (gep undefined)"
      | _, _ => "gep->bitcast (a nonzero index or a non-pointer base type)"
    else "other: gep->bitcast shape"
  | _, _ => s!"other: {instTag s.inst} -> {instTag s'.inst}"

def sccpFunc (structs : List (String × List Ty)) (f f' : HFunc) : String :=
  if f.name != f'.name || f.params != f'.params || f.rets != f'.rets || f.blocks.length != f'.blocks.length then "other: header"
  else
    let cls := (f.blocks.zip f'.blocks).flatMap fun (b, b') =>
      if b == b' then []
      else if b.id != b'.id then ["other: block id"]
      else (if b.phis != b'.phis then ["other: phis"] else []) ++ (if b.term != b'.term then ["other: terminator"] else []) ++
        (if b.body.length != b'.body.length then [s!"other: {b.body.length - b'.body.length} statements fewer"]
         else (b.body.zip b'.body).filterMap fun (s, s') => if s == s' then none else some (gepPair structs s s'))
    let kinds := (cls.eraseDups).toArray.qsort (· < ·) |>.toList
    if kinds.isEmpty then "unchanged" else " + ".intercalate kinds

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    for p in (← sidecarsUnder root) do
      match rowsOfText (← IO.FS.readFile p) with
      | .error e => IO.println s!"error\t{p}\t{e.replace "\t" " "}"
      | .ok rows =>
        for r in rows do
          let cls? : Option String :=
            if r.kind == "branch_canonicalize" then (r.f'.map (brFunc r.f))
            else if r.kind == "sccp_fold" then (r.f'.map (sccpFunc r.structs r.f))
            else none
          if r.kind == "branch_canonicalize" || r.kind == "sccp_fold" then
            IO.println s!"row\t{p}\t{r.place}\t{r.pass}\t{r.kind}\t{r.sec}\t{r.f.name}\t{cls?.getD "other: no function after the step"}"
