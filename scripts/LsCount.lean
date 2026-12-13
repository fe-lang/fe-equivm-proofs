import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.LsDead
import Fe.Sonatina.Stage3.Steps.LoadStore

/-!
# `load_store` function steps (`s3/loops`)

`lake lean scripts/LsCount.lean -- --run scripts/LsCount.lean ROOT`: for each sidecar under `ROOT` (a directory, a `.sidecar.json`
or a `.list` file), every function step of a `load_store` step with the pair of functions before and after it.  One line per
function step, tab separated:

    ls, path, place, section, function, ok, pass, d1, d2, m, hint, fwd, rmLoads, sload, dwo, dgen, ds, alloc, addr, other, why

`ok` is `LoadStore.checkFunc` on the pair, `pass` is the checker of the pass at its place (`Group.PassCheck.check`, on the whole
step: `true` when every function of the step is accepted), `why` the reason `LoadStore.whyFunc` gives for a refusal (`-` if none);
`d1`: `AdceH` on the aliases, `d2`: `deadOk`, `m`: `AdceNorm`, each on the functions between the hops, `hint`: `MemAvail.hintOk` on the claims at the
entry of each block (`availHint`); the counts are of the
changes the pair makes, by class: `fwd` the loads the scan forwards from those claims (`LsPlan.fwdList`), `rmLoads` the `mload`s the output lacks,
`sload` the `evm_sload`s it lacks, `dwo` the `mstore`s it lacks (by address) at an address derived from a root that is write-only
once every removed load is gone, `dgen` the other `mstore`s it lacks, `ds` the `evm_sstore`/`evm_tstore` it lacks, `alloc` the
`alloca`/`evm_malloc`s it lacks, `addr` the `gep`s and casts it lacks, `other` the other statements with a result it lacks.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead Fe.Sonatina.Stage3.Place.ImmFold

/-- The address operands of the `mstore`s of `f`, in order. -/
def storeKeys (f : HFunc) : List Operand :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.inst with
    | .base (.mstore a _ _) => some a
    | _ => none

/-- The statements of `f` with a result that `f'` lacks, by kind. -/
def lostKind (s : HStmt) : String :=
  match s.inst with
  | .base (.mload ..) => "mload"
  | .base (.evm .sload _) => "sload"
  | .base (.malloc _) | .base (.alloca _) => "alloc"
  | .base (.cast ..) | .gep .. => "addr"
  | _ => "other"

def analyse (path : String) (place : Nat) (sec : String) (passOk : Bool) (structs : List (String × List Ty))
    (globals : List HGlobal) (f f' : HFunc) : List String :=
  let ids' := f'.ids
  let lost := f.blocks.flatMap fun b => b.body.filter fun s => !s.dsts.isEmpty && s.dsts.all fun d => !ids'.contains d.1
  let rmLoads := lost.filter fun s => lostKind s == "mload"
  let L := fwdList structs f f'
  let f₁ := mapFunc L f
  let f₂ := dropDefs L f₁
  let D := deadVals structs f₂ f'
  let f₃ := dropStores D f₂ f'
  let d1 := Cfg.AdceH.checkFunc structs globals f₁ f₂
  let d2 := deadOk structs D f₂ f₃
  let m := Cfg.AdceNorm.checkFunc structs globals f₃ f'
  let hint := hintOk structs f (privRoots structs f) (availHint structs f (privRoots structs f))
  -- the classes of change, with every removed load taken as forwarded: the stores `f'` lacks (by address), at an address
  -- of a root that is write-only once those loads are gone (`dwo`) or not (`dgen`)
  let fAll := dropDefs (lost.filterMap fun s => if lostKind s == "mload" then s.dsts.head?.map (·.1, .imm 0 0) else none) f
  let DAll := deadVals structs fAll f'
  let gone := (storeKeys f).diff (storeKeys f')
  let dwo := gone.filter (inD DAll)
  let sst := f.blocks.flatMap fun b => b.body.filter fun s =>
    match s.inst with
    | .base (.evm .sstore _) | .base (.evm .tstore _) => true
    | _ => false
  let sst' := f'.blocks.flatMap fun b => b.body.filter fun s =>
    match s.inst with
    | .base (.evm .sstore _) | .base (.evm .tstore _) => true
    | _ => false
  let cnt (k : String) := (lost.filter fun s => lostKind s == k).length
  let ok := LoadStore.checkFunc structs globals f f'
  let why := ((LoadStore.whyFunc structs globals f f').getD "-").replace "\t" " " |>.replace "\n" " "
  [s!"ls\t{path}\t{place}\t{sec}\t{f.name}\t{ok}\t{passOk}\t{d1}\t{d2}\t{m}\t{hint}\t{L.length}\t{rmLoads.length}\t{cnt "sload"}\t{dwo.length}\t{gone.length - dwo.length}\t{sst.length - sst'.length}\t{cnt "alloc"}\t{cnt "addr"}\t{cnt "other"}\t{why}"]

def lsSteps (place : Nat) (path : String) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) : List String :=
  (pcs.zip cs).zipIdx.flatMap fun ((pc, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := (Group.before (cs.drop (i + 1)) h)
      let passOk := pc.check hPass c
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        if s.kind != "load_store" then [] else
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        let one (sec : String) (obj : H.HSection) (f : H.HFunc) : List String :=
          match obj.module.func? f.name with
          | some f' => analyse path (place + i) sec passOk obj.module.structs obj.module.globals f f'
          | none => [s!"nofn\t{path}\t{place + i}\t{sec}\t{f.name}"]
        s.changed.init.flatMap (one "init" hStep.init) ++ s.changed.runtime.flatMap (one "runtime" hStep.runtime)

def linesOf (path text : String) : Except String (List String) := do
  let (_, _, e, m, r, h, _) ← objectsOf text
  let h₀ := m.before (r.before h)
  return lsSteps plAggregate path Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    lsSteps plRaw path Group.rawPasses m.rawMemoryCleanup (r.before h)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  if root.endsWith ".sidecar.json" then return #[root]
  if root.endsWith ".list" then
    return ((← IO.FS.readFile root).splitOn "\n").filter (· ≠ "") |>.map System.FilePath.mk |>.toArray
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut rows : Array (List String) := #[]
    for p in paths do
      let text ← IO.FS.readFile p
      match linesOf p.toString text with
      | .ok ls =>
        for l in ls do
          IO.println l
          rows := rows.push (l.splitOn "\t")
      | .error e => IO.println s!"error\t{p}\t{e.replace "\t" " "}"
    let acc := rows.filter fun r => r.getD 5 "" == "true"
    let sidecars := (rows.map (·.getD 1 "")).toList.eraseDups
    let allOk := sidecars.filter fun sc => (rows.filter fun r => r.getD 1 "" == sc).all fun r => r.getD 5 "" == "true"
    let passAcc := rows.filter fun r => r.getD 6 "" == "true"
    IO.println s!"# {root}: {paths.size} sidecars; {rows.size} load_store function steps; accepted {acc.size}, passes accepting {passAcc.size}; sidecars with a load_store step {sidecars.length}, with every one accepted {allOk.length}"
