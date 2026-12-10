import Std.Data.HashMap
import Fe.Sonatina.FrameSafe
import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead
import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.Stage3.Steps.InlineSplit

/-!
# Standalone `.lean` contract instance generator

Generates self-contained directories of plain `.lean` files with:
- zero `elab` macros and explicit audit-visible theorem names;
- `noncomputable def` data fixtures with balanced-append 32-element list/byte chunks
  (default recursion depth, zero LCNF compilation of data literals);
- lightweight Layer 1 leaf check modules importing only `*Check.lean` modules
  (`Place.SidecarCheck`, `Place.DeployCheck`, `ObjLsCheck`, `InlineCheck`, `Check`);
- thin Layer 2 proof-composition modules (`Refines.lean`, `Sound.lean`, `InlineChain.lean`)
  with zero `decide +kernel`.

Usage:
  lake --log-level=error lean --run scripts/GenInstance.lean slice3f SIDECAR INIT.BIN RUNTIME.BIN OUTDIR MODPREFIX NAME
  lake --log-level=error lean --run scripts/GenInstance.lean objls SIDECAR FUNC OUTDIR MODPREFIX NAME [--split]
  lake --log-level=error lean --run scripts/GenInstance.lean inline SIDECAR OUTDIR MODPREFIX NAME [--chunk N]
-/

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

namespace GenInstance

/-! ## Balanced-append literal formatters -/

def rep {α : Type} [Repr α] (x : α) : String :=
  Std.Format.pretty (repr x) 100000000

def fmtStr (s : String) : String := rep s

def fmtOpt {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some x => s!"(some ({f x}))"

def fmtPair {α β : Type} (fa : α → String) (fb : β → String) (p : α × β) : String :=
  s!"({fa p.1}, {fb p.2})"

/-- Split a list into slices of at most `k` elements. -/
partial def chunksOf {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  if xs.isEmpty then []
  else xs.take k :: chunksOf k (xs.drop k)

/-- Combine non-empty chunk strings in a balanced binary `++` tree (depth `⌈log₂ n⌉`). -/
partial def balancedAppend (chunks : Array String) (lo hi : Nat) : String :=
  if hi ≤ lo + 1 then chunks[lo]!
  else
    let mid := (lo + hi) / 2
    s!"({balancedAppend chunks lo mid} ++ {balancedAppend chunks mid hi})"

/-- Build a balanced binary proof term matching `balancedAppend` over `hi - lo` leaves. -/
partial def balancedProof (leaf : String) (comb : String → String → String) (lo hi : Nat) : String :=
  if hi ≤ lo + 1 then leaf
  else
    let mid := (lo + hi) / 2
    comb (balancedProof leaf comb lo mid) (balancedProof leaf comb mid hi)

/-- Format any list as a balanced `++` tree of at most `chunk`-element `[...]` literals. -/
def fmtList {α : Type} (f : α → String) (xs : List α) (chunk : Nat := 32) : String :=
  if xs.isEmpty then "[]"
  else if xs.length ≤ chunk then
    "[" ++ ", ".intercalate (xs.map f) ++ "]"
  else
    let parts := (chunksOf chunk xs).map fun c => "[" ++ ", ".intercalate (c.map f) ++ "]"
    balancedAppend parts.toArray 0 parts.length

/-- Format a `ByteArray` as `ByteArray.mk (Array.mk <balanced 64-byte list>)`. -/
def fmtByteArray (bs : ByteArray) : String :=
  let bytes := bs.data.toList.map fun b => toString b.toNat
  s!"ByteArray.mk (Array.mk {fmtList id bytes 64})"

/-! ## Chunked AST formatters -/

def fmtHBlock (b : HBlock) : String :=
  s!"\{ id := {b.id}, phis := {fmtList rep b.phis}, body := {fmtList rep b.body}, term := ({rep b.term}) }"

def fmtHFunc (f : HFunc) : String :=
  s!"\{ name := {fmtStr f.name}, params := {fmtList rep f.params}, rets := {fmtList rep f.rets}, blocks := {fmtList fmtHBlock f.blocks} }"

def fmtHModule (m : HModule) : String :=
  s!"\{ structs := {fmtList rep m.structs}, fixedLimit := {rep m.fixedLimit}, globals := {fmtList rep m.globals}, funcs := {fmtList fmtHFunc m.funcs} }"

def fmtHSection (s : HSection) : String :=
  s!"\{ entry := {fmtStr s.entry}, symbols := {fmtList rep s.symbols}, module := {fmtHModule s.module} }"

def fmtHObject (h : H.Object) : String :=
  s!"\{ init := {fmtHSection h.init}, runtime := {fmtHSection h.runtime} }"

def fmtBlock (b : Block) : String :=
  s!"\{ id := {b.id}, phis := {fmtList rep b.phis}, body := {fmtList rep b.body}, term := ({rep b.term}) }"

def fmtFunc (f : Func) : String :=
  s!"\{ name := {fmtStr f.name}, params := {fmtList rep f.params}, rets := {fmtList rep f.rets}, blocks := {fmtList fmtBlock f.blocks} }"

def fmtModule (m : Module) : String :=
  s!"\{ structs := {fmtList rep m.structs}, funcs := {fmtList fmtFunc m.funcs} }"

def fmtBlockHint (bh : BlockHint) : String :=
  s!"\{ block := {bh.block}, sources := {fmtList rep bh.sources}, offset := {rep bh.offset}, aliasOf := {rep bh.aliasOf}, entryStack := {fmtList rep bh.entryStack} }"

def fmtFuncHint (fh : FuncHint) : String :=
  s!"\{ name := {fmtStr fh.name}, offset := {rep fh.offset}, blocks := {fmtList fmtBlockHint fh.blocks}, spills := {fmtList rep fh.spills}, frame := ({rep fh.frame}) }"

def fmtFuncSnap (fs : FuncSnap) : String :=
  s!"\{ func := {fmtFunc fs.func}, funcRef := {fs.funcRef}, insts := {fmtList (fmtList rep) fs.insts} }"

def fmtGvnFacts (g : Steps.Schemas.GvnFacts) : String :=
  s!"\{ deadEdges := {fmtList rep g.deadEdges}, cls := {fmtList rep g.cls}, preds := {fmtList rep g.preds}, phis := {fmtList rep g.phis}, valuePhis := {fmtList rep g.valuePhis} }"

def fmtStepFacts (sf : Steps.Schemas.StepFacts) : String :=
  s!"\{ knownBits := {fmtList rep sf.knownBits}, demanded := {fmtOpt (fmtList rep) sf.demanded}, consts := {fmtOpt (fmtList rep) sf.consts}, deadEdges := {fmtList rep sf.deadEdges}, finiteLoops := {fmtList rep sf.finiteLoops}, gvn := {fmtOpt fmtGvnFacts sf.gvn}, unread := {fmtList fmtStr sf.unread} }"

def fmtFuncStep (fs : FuncStep) : String :=
  s!"\{ func := {fmtStr fs.func}, out := {fmtFuncSnap fs.out}, facts := {fmtStepFacts fs.facts} }"

def fmtStep (st : Steps.Step) : String :=
  s!"\{ kind := ({rep st.kind}), funcs := {fmtList fmtFuncStep st.funcs} }"

def fmtPass (p : Steps.Pass) : String :=
  s!"\{ name := {fmtStr p.name}, funcBehavior := {fmtOpt (fmtList rep) p.funcBehavior}, steps := {fmtList fmtStep p.steps} }"

def fmtMachineSteps (ms : MachineSteps) : String :=
  s!"\{ profile := {fmtStr ms.profile}, lowered := {fmtList fmtFuncSnap ms.lowered}, passes := {fmtList fmtPass ms.passes} }"

def fmtLowering (l : Lowering) : String :=
  s!"\{ source := {fmtOpt fmtModule l.source}, machine := {fmtModule l.machine}, codeSize := {l.codeSize}, arenaBase := {l.arenaBase}, dynBase := {l.dynBase}, entryFreePtr := {rep l.entryFreePtr}, funcs := {fmtList fmtFuncHint l.funcs}, units := {fmtList rep l.units}, redirects := {fmtList rep l.redirects}, machineSteps := {fmtMachineSteps l.machineSteps} }"

def fmtCodeSection (cs : CodeSection) : String :=
  s!"\{ name := {fmtStr cs.name}, bytecode := {fmtByteArray cs.bytecode}, symbols := {fmtList rep cs.symbols}, lowering := {fmtOpt fmtLowering cs.lowering} }"

def fmtSidecar (s : Sidecar) : String :=
  s!"\{ object := {fmtStr s.object}, objects := {fmtList rep s.objects}, module := {fmtOpt fmtModule s.module}, sections := {fmtList fmtCodeSection s.sections} }"

def fmtFuncRec (fr : FuncRec) : String :=
  s!"\{ name := {fmtStr fr.name}, allocas := {fmtList rep fr.allocas}, mallocs := {fmtList rep fr.mallocs}, restoresFp := {fr.restoresFp}, dynFrame := {fr.dynFrame}, lazyFrame := {fr.lazyFrame}, callPreserves := {fr.callPreserves}, dynSpClamp := {fr.dynSpClamp}, reserves := {fmtList rep fr.reserves}, slots := {fmtList rep fr.slots}, blockMap := {fmtOpt (fmtList rep) fr.blockMap}, mfunc := {fr.mfunc}, calls := {fmtList (fmtList rep) fr.calls}, vmCert := {fmtOpt (fmtList rep) fr.vmCert}, liveCert := {fmtOpt (fmtList (fmtPair rep (fmtList rep))) fr.liveCert}, origCert := {fmtOpt (fmtList (fmtPair rep (fmtList rep))) fr.origCert} }"

def fmtRecord (r : Record) : String :=
  s!"\{ arenaBase := {r.arenaBase}, heapLo := {r.heapLo}, funcs := {fmtList fmtFuncRec r.funcs}, fixedSlots := {r.fixedSlots}, flagsCert := {fmtOpt (fmtList (fmtPair rep (fmtList rep))) r.flagsCert}, fpCert := {fmtOpt (fmtList (fmtPair rep (fmtList rep))) r.fpCert}, derivedCert := {fmtOpt (fun d => s!"({fmtList (fmtPair rep (fmtList rep)) d.1}, {fmtList (fmtPair rep (fmtList rep)) d.2.1}, {fmtList rep d.2.2})") r.derivedCert} }"

def fmtSpill (sp : Spill) : String :=
  s!"\{ value := {sp.value}, word := {sp.word}, reloads := {fmtList rep sp.reloads} }"

def fmtSpillPlan (p : SpillPlan) : String :=
  fmtList (fmtPair fmtStr (fmtList fmtSpill)) p

def fmtPreChanged (c : Pre.Changed) : String :=
  s!"\{ init := {fmtList fmtHFunc c.init}, runtime := {fmtList fmtHFunc c.runtime} }"

def fmtPreRec (r : Pre.Rec) : String :=
  s!"\{ foldFresh := {fmtPreChanged r.foldFresh}, keccakWords := {fmtPreChanged r.keccakWords}, promoteMallocs := {fmtPreChanged r.promoteMallocs}, unitErasure := {fmtPreChanged r.unitErasure} }"

def fmtInlineSite (s : OptFacts.InlineSite) : String :=
  s!"\{ caller := {fmtStr s.caller}, callee := {fmtStr s.callee}, block := {s.block}, index := {s.index}, shape := ({rep s.shape}), blocks := {fmtList rep s.blocks}, values := {fmtList rep s.values}, cont := {rep s.cont}, returns := {fmtList rep s.returns}, results := {fmtList rep s.results} }"

def fmtFuncFacts (ff : OptFacts.FuncFacts) : String :=
  s!"\{ func := {fmtStr ff.func}, ranges := {rep ff.ranges}, hoists := {fmtList rep ff.hoists}, strength := {fmtList rep ff.strength}, loadStore := {rep ff.loadStore} }"

def fmtSubFacts (sf : OptFacts.SubFacts) : String :=
  s!"\{ init := {fmtList fmtFuncFacts sf.init}, runtime := {fmtList fmtFuncFacts sf.runtime}, sites := {fmtList fmtInlineSite sf.sites} }"

def fmtGroupSub (s : Group.Sub) : String :=
  s!"\{ kind := {fmtStr s.kind}, changed := {fmtPreChanged s.changed}, facts := {fmtSubFacts s.facts} }"

def fmtPruneDropped (d : Prune.Dropped) : String :=
  s!"\{ init := {fmtList fmtHFunc d.init}, runtime := {fmtList fmtHFunc d.runtime} }"

def fmtCloneAdded (a : Clone.Added) : String :=
  s!"\{ init := {fmtList rep a.init}, runtime := {fmtList rep a.runtime} }"

def fmtGroupChanged (c : Group.Changed) : String :=
  s!"\{ steps := {fmtList fmtGroupSub c.steps}, dropped := {fmtPruneDropped c.dropped}, added := {fmtCloneAdded c.added} }"

def fmtSlot {α : Type} (f : α → String) : Early.Head.Slot α → String
  | .step x => s!"(.step ({f x}))"
  | .unread s => s!"(.unread {fmtStr s})"

def fmtGroupStep (s : Group.Step) : String := fmtSlot fmtGroupChanged s

def fmtMemRec (m : Mem.Rec) : String :=
  s!"\{ legalizeEdgeSplit := {fmtPreChanged m.legalizeEdgeSplit}, memLegalize := {fmtPreChanged m.memLegalize}, memCfgCleanup := {fmtPreChanged m.memCfgCleanup}, rawMemoryCleanup := {fmtList fmtGroupStep m.rawMemoryCleanup} }"

def fmtEarlyRec (e : Early.Rec) : String :=
  s!"\{ evmLegalizeAdce := {fmtList fmtPreChanged e.evmLegalizeAdce}, evmLegalizeCfgCleanup := {fmtPreChanged e.evmLegalizeCfgCleanup}, postEvmLegalizeCfgCleanup := {fmtPreChanged e.postEvmLegalizeCfgCleanup}, aggregateCleanup := {fmtList fmtGroupStep e.aggregateCleanup}, postValidatePrune := {fmtPruneDropped e.postValidatePrune} }"

def fmtDecls (d : Early.Head.Decls) : String :=
  s!"\{ structs := {fmtList rep d.structs}, fixedLimit := {rep d.fixedLimit}, globals := {fmtList rep d.globals} }"

def fmtDChanged (c : Early.Head.DChanged) : String :=
  s!"\{ changed := {fmtPreChanged c.changed}, declsInit := {fmtOpt fmtDecls c.declsInit}, declsRuntime := {fmtOpt fmtDecls c.declsRuntime} }"

def fmtEarlyHeadRec (d : Early.Head.Rec) : String :=
  s!"\{ expandAbi := {fmtSlot fmtPreChanged d.expandAbi}, pruneFuncs := {fmtSlot fmtPruneDropped d.pruneFuncs}, evmLegalize := {fmtSlot fmtDChanged d.evmLegalize} }"

def fmtEarlyFrontRec (f : Early.Front.Rec) : String :=
  s!"\{ constref := {fmtList fmtGroupStep f.constref}, constData := {fmtSlot fmtDChanged f.constData}, objectCombine := {fmtSlot fmtPreChanged f.objectCombine}, objOutParam := {fmtSlot fmtPreChanged f.objOutParam}, objByvalAbi := {fmtSlot fmtPreChanged f.objByvalAbi}, objAbiElide := {fmtSlot fmtPreChanged f.objAbiElide}, objLoadStore := {fmtSlot fmtPreChanged f.objLoadStore}, objLower := {fmtSlot fmtDChanged f.objLower} }"

def fmtHandover (h : Select.Handover) : String :=
  s!"\{ module := {fmtHModule h.module}, initEntry := {fmtStr h.initEntry}, runtimeEntry := {fmtStr h.runtimeEntry} }"

def fmtObjLsEntry (e : Cfg.MemAvail.Entry) : String :=
  fmtList (fmtPair rep (fmtList rep)) e

/-- Format a `Module` using separate `private def`s for each function so no single definition is huge. -/
def emitModuleDefs (pfx : String) (m : Module) : String × String := Id.run do
  let mut defs := ""
  let mut refs : List String := []
  for (f, idx) in m.funcs.zipIdx do
    let nm := s!"{pfx}_f{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : Func :=\n  {fmtFunc f}\n\n"
    refs := refs ++ [nm]
  let expr := s!"\{ structs := {fmtList rep m.structs}, funcs := {fmtList id refs} }"
  (defs, expr)

/-- Format an `HModule` using separate `private def`s for each `HFunc`. -/
def emitHModuleDefs (pfx : String) (m : HModule) : String × String := Id.run do
  let mut defs := ""
  let mut refs : List String := []
  for (f, idx) in m.funcs.zipIdx do
    let nm := s!"{pfx}_f{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : HFunc :=\n  {fmtHFunc f}\n\n"
    refs := refs ++ [nm]
  let expr := s!"\{ structs := {fmtList rep m.structs}, fixedLimit := {rep m.fixedLimit}, globals := {fmtList rep m.globals}, funcs := {fmtList id refs} }"
  (defs, expr)

/-- Format a `CodeSection` using separate `private def`s for its source/machine functions, hints,
    lowered snapshots, and machine passes so elaboration stays well below default heartbeats. -/
def emitCodeSectionDefs (pfx : String) (cs : CodeSection) : String × String := Id.run do
  let mut defs := ""
  let bcNm := s!"{pfx}_bc"
  defs := defs ++ s!"private noncomputable def {bcNm} : ByteArray :=\n  {fmtByteArray cs.bytecode}\n\n"
  let lowExpr ←
    match cs.lowering with
    | none => pure "none"
    | some l =>
      let srcExpr ←
        match l.source with
        | none => pure "none"
        | some m =>
          let (d, e) := emitModuleDefs s!"{pfx}_src" m
          defs := defs ++ d
          pure s!"some ({e})"
      let (md, mExpr) := emitModuleDefs s!"{pfx}_mach" l.machine
      defs := defs ++ md
      let mut fhRefs : List String := []
      for (fh, idx) in l.funcs.zipIdx do
        let nm := s!"{pfx}_fh{idx}"
        defs := defs ++ s!"private noncomputable def {nm} : FuncHint :=\n  {fmtFuncHint fh}\n\n"
        fhRefs := fhRefs ++ [nm]
      let mut lowRefs : List String := []
      for (fs, idx) in l.machineSteps.lowered.zipIdx do
        let nm := s!"{pfx}_low{idx}"
        defs := defs ++ s!"private noncomputable def {nm} : Steps.FuncSnap :=\n  {fmtFuncSnap fs}\n\n"
        lowRefs := lowRefs ++ [nm]
      let mut passRefs : List String := []
      for (p, idx) in l.machineSteps.passes.zipIdx do
        let nm := s!"{pfx}_pass{idx}"
        defs := defs ++ s!"private noncomputable def {nm} : Steps.Pass :=\n  {fmtPass p}\n\n"
        passRefs := passRefs ++ [nm]
      let msExpr := s!"\{ profile := {fmtStr l.machineSteps.profile}, lowered := {fmtList id lowRefs}, passes := {fmtList id passRefs} }"
      let lNm := s!"{pfx}_low"
      defs := defs ++
        s!"private noncomputable def {lNm} : Lowering :=\n  \{ source := {srcExpr}, machine := {mExpr}, codeSize := {l.codeSize}, arenaBase := {l.arenaBase}, dynBase := {l.dynBase}, entryFreePtr := {rep l.entryFreePtr}, funcs := {fmtList id fhRefs}, units := {fmtList rep l.units}, redirects := {fmtList rep l.redirects}, machineSteps := {msExpr} }\n\n"
      pure s!"some {lNm}"
  let expr := s!"\{ name := {fmtStr cs.name}, bytecode := {bcNm}, symbols := {fmtList rep cs.symbols}, lowering := {lowExpr} }"
  (defs, expr)

/-- Format a `Early.Rec` using separate `private def`s for each step in `aggregateCleanup` and
    `evmLegalizeAdce` so no single definition is huge during elaboration. -/
def emitEarlyRecDefs (e : Early.Rec) : String × String := Id.run do
  let mut defs := ""
  let mut adceRefs : List String := []
  for (c, idx) in e.evmLegalizeAdce.zipIdx do
    let nm := s!"eadce_{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : Pre.Changed :=\n  {fmtPreChanged c}\n\n"
    adceRefs := adceRefs ++ [nm]
  let mut aggRefs : List String := []
  for (st, idx) in e.aggregateCleanup.zipIdx do
    if Group.emptyStep st then
      aggRefs := aggRefs ++ [fmtGroupStep st]
    else
      let nm := s!"eagg_{idx}"
      defs := defs ++ s!"private noncomputable def {nm} : Group.Step :=\n  {fmtGroupStep st}\n\n"
      aggRefs := aggRefs ++ [nm]
  let expr :=
    s!"\{ evmLegalizeAdce := {fmtList id adceRefs}, evmLegalizeCfgCleanup := {fmtPreChanged e.evmLegalizeCfgCleanup}, postEvmLegalizeCfgCleanup := {fmtPreChanged e.postEvmLegalizeCfgCleanup}, aggregateCleanup := {fmtList id aggRefs}, postValidatePrune := {fmtPruneDropped e.postValidatePrune} }"
  (defs, expr)

/-! ## File emission helper -/

def writeOut (dir file content : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/{file}" content

/-! ## Mode 1: `slice3f` whole-contract instance -/

def runSlice3f (sidecarPath initBinPath runtimeBinPath outDir modPrefix name : String) : IO Unit := do
  let text ← IO.FS.readFile sidecarPath
  let initHex ← IO.FS.readFile initBinPath
  let runtimeHex ← IO.FS.readFile runtimeBinPath
  let .ok initBin := Parse.hexBytes initHex.trimAscii.toString
    | throw (IO.userError s!"cannot parse {initBinPath}")
  let .ok runtimeBin := Parse.hexBytes runtimeHex.trimAscii.toString
    | throw (IO.userError s!"cannot parse {runtimeBinPath}")
  let .ok (s, h, rr, ri) := slice1FixtureOf text
    | throw (IO.userError s!"slice1FixtureOf failed on {sidecarPath}")
  let .ok (front, head, early, mem, pre, before, _) := S13.objectsOf text
    | throw (IO.userError s!"S13.objectsOf failed on {sidecarPath}")
  let .ok ir := Select.moduleOf text
    | throw (IO.userError s!"Select.moduleOf failed on {sidecarPath}")
  let planRuntime : SpillPlan := s.spillPlan "runtime"
  let planInit : SpillPlan := s.spillPlan "init"
  let plan : String → SpillPlan := fun sec =>
    if sec == "runtime" then planRuntime else if sec == "init" then planInit else []
  -- Pre-flight check in compiled mode
  unless s.validate do throw (IO.userError "pre-flight failed: Sidecar.validate")
  unless Check.checkWith plan s do throw (IO.userError "pre-flight failed: Check.checkWith")
  unless s.placeCheckWith plan h rr ri do throw (IO.userError "pre-flight failed: placeCheckWith")
  let some tailK := s.deployTail h
    | throw (IO.userError "pre-flight failed: Sidecar.deployTail")
  unless S13.check before h do throw (IO.userError "pre-flight failed: S13.check")
  unless Pre.check pre before do throw (IO.userError "pre-flight failed: Pre.check")
  unless Mem.check mem (pre.before before) do throw (IO.userError "pre-flight failed: Mem.check")
  unless Early.check early (mem.before (pre.before before)) do
    throw (IO.userError "pre-flight failed: Early.check")
  unless Early.Head.check head (early.before (mem.before (pre.before before))) do
    throw (IO.userError "pre-flight failed: Early.Head.check")
  unless Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) do
    throw (IO.userError "pre-flight failed: Early.Front.check")
  unless Select.check ir.module ir.initEntry ir.runtimeEntry
      (front.before (head.before (early.before (mem.before (pre.before before))))) do
    throw (IO.userError "pre-flight failed: Select.check")
  IO.println s!"pre-flight OK: {name} (deployTail = some {tailK}, runtimeSpills = {planRuntime.length}, initSpills = {planInit.length})"

  let ns := s!"Fe.Generated.{name}"
  let imp (m : String) := s!"import {modPrefix}.{m}"

  -- Layer 0: Bin.lean (~0.80 GB)
  writeOut outDir "Bin.lean" <|
    s!"namespace {ns}\n\n" ++
    s!"noncomputable def initBin : ByteArray :=\n  {fmtByteArray initBin}\n\n" ++
    s!"noncomputable def runtimeBin : ByteArray :=\n  {fmtByteArray runtimeBin}\n\n" ++
    s!"end {ns}\n"

  -- Layer 0: Sharded Slice1Data (Slice1Sec_i, Slice1H, optional Slice1Mod -> thin Slice1Data)
  let mut s1Imports : List String := []
  let mut s1SecRefs : List String := []
  for (sec, idx) in s.sections.zipIdx do
    let modNm := s!"Slice1Sec_{idx}"
    let secDefNm := s!"s_sec_{idx}"
    let (sDefs, sExpr) := emitCodeSectionDefs s!"sec{idx}" sec
    writeOut outDir s!"{modNm}.lean" <|
      "import Fe.Sonatina.Stage3.Place.SidecarCheck\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
      sDefs ++
      s!"noncomputable def {secDefNm} : CodeSection :=\n  {sExpr}\n\n" ++
      s!"end {ns}\n"
    s1Imports := s1Imports ++ [imp modNm]
    s1SecRefs := s1SecRefs ++ [secDefNm]
  let sModExpr ←
    match s.module with
    | none => pure "none"
    | some m =>
      let (mDefs, mExpr) := emitModuleDefs "smod" m
      writeOut outDir "Slice1Mod.lean" <|
        "import Fe.Sonatina.Stage3.Place.SidecarCheck\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
        mDefs ++
        s!"noncomputable def s_mod : Module :=\n  {mExpr}\n\n" ++
        s!"end {ns}\n"
      s1Imports := s1Imports ++ [imp "Slice1Mod"]
      pure "some s_mod"
  let (hInitDefs, hInitExpr) := emitHModuleDefs "hinit" h.init.module
  let (hRtDefs, hRtExpr) := emitHModuleDefs "hrt" h.runtime.module
  writeOut outDir "Slice1H.lean" <|
    "import Fe.Sonatina.Stage3.Place.SidecarCheck\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    hInitDefs ++ hRtDefs ++
    s!"noncomputable def h : H.Object :=\n  \{ init := \{ entry := {fmtStr h.init.entry}, symbols := {fmtList rep h.init.symbols}, module := {hInitExpr} }, runtime := \{ entry := {fmtStr h.runtime.entry}, symbols := {fmtList rep h.runtime.symbols}, module := {hRtExpr} } }\n\n" ++
    s!"noncomputable def rr : Record :=\n  {fmtRecord rr}\n\n" ++
    s!"noncomputable def ri : Record :=\n  {fmtRecord ri}\n\n" ++
    s!"noncomputable def planRuntime : SpillPlan :=\n  {fmtSpillPlan planRuntime}\n\n" ++
    s!"noncomputable def planInit : SpillPlan :=\n  {fmtSpillPlan planInit}\n\n" ++
    "noncomputable def plan (sec : String) : SpillPlan :=\n" ++
    "  if sec == \"runtime\" then planRuntime else if sec == \"init\" then planInit else []\n\n" ++
    s!"end {ns}\n"
  s1Imports := s1Imports ++ [imp "Slice1H"]
  writeOut outDir "Slice1Data.lean" <|
    "import Fe.Sonatina.Stage3.Place.SidecarCheck\n" ++
    String.intercalate "\n" s1Imports ++ "\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def s : Sidecar :=\n  \{ object := {fmtStr s.object}, objects := {fmtList rep s.objects}, module := {sModExpr}, sections := {fmtList id s1SecRefs} }\n\n" ++
    s!"end {ns}\n"

  -- Layer 0: Sharded PipeData (6 parallel files -> thin PipeData.lean)
  let (bInitDefs, bInitExpr) := emitHModuleDefs "binit" before.init.module
  let (bRtDefs, bRtExpr) := emitHModuleDefs "brt" before.runtime.module
  writeOut outDir "PipeBefore.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    bInitDefs ++ bRtDefs ++
    s!"noncomputable def before : H.Object :=\n  \{ init := \{ entry := {fmtStr before.init.entry}, symbols := {fmtList rep before.init.symbols}, module := {bInitExpr} }, runtime := \{ entry := {fmtStr before.runtime.entry}, symbols := {fmtList rep before.runtime.symbols}, module := {bRtExpr} } }\n\n" ++
    s!"noncomputable def pre : Pre.Rec :=\n  {fmtPreRec pre}\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "PipeMem.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def mem : Mem.Rec :=\n  {fmtMemRec mem}\n\n" ++
    s!"end {ns}\n"
  let (earlyDefs, earlyExpr) := emitEarlyRecDefs early
  writeOut outDir "PipeEarly.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    earlyDefs ++
    s!"noncomputable def early : Early.Rec :=\n  {earlyExpr}\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "PipeHead.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def head : Early.Head.Rec :=\n  {fmtEarlyHeadRec head}\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "PipeFront.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def front : Early.Front.Rec :=\n  {fmtEarlyFrontRec front}\n\n" ++
    s!"end {ns}\n"
  let (irDefs, irModExpr) := emitHModuleDefs "irmod" ir.module
  writeOut outDir "PipeIr.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    irDefs ++
    s!"noncomputable def ir : Select.Handover :=\n  \{ module := {irModExpr}, initEntry := {fmtStr ir.initEntry}, runtimeEntry := {fmtStr ir.runtimeEntry} }\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "PipeData.lean" <|
    s!"{imp "PipeBefore"}\n{imp "PipeMem"}\n{imp "PipeEarly"}\n{imp "PipeHead"}\n{imp "PipeFront"}\n{imp "PipeIr"}\n"

  -- Layer 1: Code.lean (~0.83 GB)
  writeOut outDir "Code.lean" <|
    s!"{imp "Bin"}\n{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "theorem code_runtime : s.code \"runtime\" = runtimeBin :=\n" ++
    "  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))\n\n" ++
    "theorem code_init : s.code \"init\" = initBin :=\n" ++
    "  ByteArray.ext (Array.toList_inj.mp (by decide +kernel))\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: CheckSpills.lean (~2.05 GB, witness-passing Check.checkWith)
  writeOut outDir "CheckSpills.lean" <|
    "import Fe.Sonatina.Check\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "theorem check_spills : Fe.Sonatina.Check.checkWith plan s = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: PlaceCheck.lean (~0.83 GB, witness-passing SidecarCheck)
  writeOut outDir "PlaceCheck.lean" <|
    "import Fe.Sonatina.Stage3.Place.SidecarCheck\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem place_runtime : placeSec s.asLowered h.runtime \"runtime\" rr = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem place_init : placeSec s.asLowered h.init \"init\" ri = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem spill_link_runtime : spillLinkSecWith (plan \"runtime\") s h.runtime \"runtime\" rr = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem spill_link_init : spillLinkSecWith (plan \"init\") s h.init \"init\" ri = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem embeds_globals : s.embedsGlobals h = true := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem place_check : s.placeCheckWith plan h rr ri = true := by\n" ++
    "  simp only [Sidecar.placeCheckWith, place_runtime, place_init, spill_link_runtime, spill_link_init,\n" ++
    "    embeds_globals, Bool.and_self]\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: DeployCheck.lean (~0.83 GB, lightweight DeployCheck)
  writeOut outDir "DeployCheck.lean" <|
    "import Fe.Sonatina.Stage3.Place.DeployCheck\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    s!"theorem deploy_tail : s.deployTail h = some {tailK} := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: ValidateInit.lean & ValidateRuntime.lean (split per section!)
  writeOut outDir "ValidateInit.lean" <|
    "import Fe.Sonatina.Steps.ValidateCheck\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina\n\n" ++
    "theorem validate_init : Steps.validate (s.symbolsOf \"init\") (s.stepsOf \"init\") (s.machineOf \"init\") = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  writeOut outDir "ValidateRuntime.lean" <|
    "import Fe.Sonatina.Steps.ValidateCheck\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina\n\n" ++
    "theorem validate_runtime : Steps.validate (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\") = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: S13..Select checks (~0.85 GB each via lightweight *Check + GroupCheck modules!)
  let fmtNatList (xs : List Nat) : String :=
    "[" ++ String.intercalate ", " (xs.map toString) ++ "]"
  let splitGroup (cs : List Group.Step) (pureChk : Nat → H.Object → Group.Step → Bool) (hAfter : H.Object) :
      List Nat × List Nat :=
    let active := (cs.zipIdx).filterMap fun (c, i) => if Group.emptyStep c then none else some i
    let pureIdxs := active.filter fun i => pureChk i (Group.stepBefore cs i hAfter) (Group.stepAt cs i)
    let heavyIdxs := active.filter fun i => !(pureChk i (Group.stepBefore cs i hAfter) (Group.stepAt cs i))
    (pureIdxs, heavyIdxs)
  let hAfterMem := pre.before before
  let hAfterEarly := early.postValidatePrune.before (mem.before hAfterMem)
  let hAfterFront := Early.Front.constrefAfter front (head.before (early.before (mem.before hAfterMem)))
  let (rawPure, rawHeavy) := splitGroup mem.rawMemoryCleanup Group.pureRawCheckAt hAfterMem
  let (aggPure, aggHeavy) := splitGroup early.aggregateCleanup Group.pureAggregateCheckAt hAfterEarly
  let (crPure, crHeavy) := splitGroup front.constref Group.pureConstrefCheckAt hAfterFront
  let emptyRaw := rawPure.isEmpty && rawHeavy.isEmpty && mem.rawMemoryCleanup.length == 22
  let emptyAgg := aggPure.isEmpty && aggHeavy.isEmpty && early.aggregateCleanup.length == 21
  let emptyCr := crPure.isEmpty && crHeavy.isEmpty && front.constref.length == 6
  let mut extraImports : List String := []
  let mut extraFiles : Nat := 0

  writeOut outDir "S13Check.lean" <|
    "import Fe.Sonatina.Stage3.Steps.S13Check\n" ++
    s!"{imp "Slice1Data"}\n{imp "PipeData"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem s13_check : S13.check before h = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  writeOut outDir "PreCheck.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PreCheck\n" ++
    s!"{imp "PipeData"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem pre_check : Pre.check pre before = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- MemCheck: always pure lightweight (~0.85 GB)
  writeOut outDir "MemCheck.lean" <|
    if emptyRaw then
      "import Fe.Sonatina.Stage3.Steps.MemCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem mem_check_core : Mem.checkCore mem (pre.before before) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem mem_raw_len : mem.rawMemoryCleanup.length = 22 := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem mem_raw_empty : Group.allEmpty mem.rawMemoryCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
    else
      "import Fe.Sonatina.Stage3.Steps.MemCheck\n" ++
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem mem_check_core : Mem.checkCore mem (pre.before before) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem mem_raw_len : mem.rawMemoryCleanup.length = 22 := by\n" ++
      "  decide +kernel\n\n" ++
      s!"theorem mem_raw_nonactive : Group.nonActiveEmpty ({fmtNatList rawPure} ++ {fmtNatList rawHeavy}) mem.rawMemoryCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyRaw && !rawPure.isEmpty then
    extraImports := extraImports ++ [imp "MemPure"]
    extraFiles := extraFiles + 1
    writeOut outDir "MemPure.lean" <|
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem mem_raw_pure : Group.checkIndices Group.pureRawCheckAt {fmtNatList rawPure} mem.rawMemoryCleanup (pre.before before) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyRaw && !rawHeavy.isEmpty then
    extraImports := extraImports ++ [imp "MemGroup"]
    extraFiles := extraFiles + 1
    writeOut outDir "MemGroup.lean" <|
      "import Fe.Sonatina.Stage3.Steps.Group\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem mem_raw_heavy : Group.checkPassIndices Group.rawPasses {fmtNatList rawHeavy} mem.rawMemoryCleanup (pre.before before) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"

  -- EarlyCheck: always pure lightweight (~0.85 GB)
  writeOut outDir "EarlyCheck.lean" <|
    if emptyAgg then
      "import Fe.Sonatina.Stage3.Steps.EarlyCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem early_check_core : Early.checkCore early (mem.before (pre.before before)) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem early_agg_len : early.aggregateCleanup.length = 21 := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem early_agg_empty : Group.allEmpty early.aggregateCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
    else
      "import Fe.Sonatina.Stage3.Steps.EarlyCheck\n" ++
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem early_check_core : Early.checkCore early (mem.before (pre.before before)) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem early_agg_len : early.aggregateCleanup.length = 21 := by\n" ++
      "  decide +kernel\n\n" ++
      s!"theorem early_agg_nonactive : Group.nonActiveEmpty ({fmtNatList aggPure} ++ {fmtNatList aggHeavy}) early.aggregateCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyAgg && !aggPure.isEmpty then
    extraImports := extraImports ++ [imp "EarlyPure"]
    extraFiles := extraFiles + 1
    writeOut outDir "EarlyPure.lean" <|
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem early_agg_pure : Group.checkIndices Group.pureAggregateCheckAt {fmtNatList aggPure} early.aggregateCleanup (early.postValidatePrune.before (mem.before (pre.before before))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyAgg && !aggHeavy.isEmpty then
    extraImports := extraImports ++ [imp "EarlyGroup"]
    extraFiles := extraFiles + 1
    writeOut outDir "EarlyGroup.lean" <|
      "import Fe.Sonatina.Stage3.Steps.Group\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem early_agg_heavy : Group.checkPassIndices Group.aggregatePasses {fmtNatList aggHeavy} early.aggregateCleanup (early.postValidatePrune.before (mem.before (pre.before before))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"

  writeOut outDir "HeadCheck.lean" <|
    "import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck\n" ++
    s!"{imp "PipeData"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem head_check : Early.Head.check head (early.before (mem.before (pre.before before))) = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- FrontCheck: always pure lightweight (~0.85 GB)
  writeOut outDir "FrontCheck.lean" <|
    if emptyCr then
      "import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem front_check_core : Early.Front.checkCore front (head.before (early.before (mem.before (pre.before before)))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem front_cr_len : front.constref.length = 6 := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem front_cr_empty : Group.allEmpty front.constref = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
    else
      "import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck\n" ++
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      "theorem front_check_core : Early.Front.checkCore front (head.before (early.before (mem.before (pre.before before)))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem front_cr_len : front.constref.length = 6 := by\n" ++
      "  decide +kernel\n\n" ++
      s!"theorem front_cr_nonactive : Group.nonActiveEmpty ({fmtNatList crPure} ++ {fmtNatList crHeavy}) front.constref = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyCr && !crPure.isEmpty then
    extraImports := extraImports ++ [imp "FrontPure"]
    extraFiles := extraFiles + 1
    writeOut outDir "FrontPure.lean" <|
      "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
      "import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem front_cr_pure : Group.checkIndices Group.pureConstrefCheckAt {fmtNatList crPure} front.constref (Early.Front.constrefAfter front (head.before (early.before (mem.before (pre.before before))))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyCr && !crHeavy.isEmpty then
    extraImports := extraImports ++ [imp "FrontGroup"]
    extraFiles := extraFiles + 1
    writeOut outDir "FrontGroup.lean" <|
      "import Fe.Sonatina.Stage3.Steps.Group\n" ++
      "import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck\n" ++
      s!"{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem front_cr_heavy : Group.checkPassIndices Group.constrefPasses {fmtNatList crHeavy} front.constref (Early.Front.constrefAfter front (head.before (early.before (mem.before (pre.before before))))) = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"

  writeOut outDir "SelectCheck.lean" <|
    "import Fe.Sonatina.Stage3.Steps.SelectCheck\n" ++
    s!"{imp "PipeData"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem select_check : Select.check ir.module ir.initEntry ir.runtimeEntry\n" ++
    "    (front.before (head.before (early.before (mem.before (pre.before before))))) = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- Layer 2: Refines.lean (ZERO decide +kernel!)
  let liftMem :=
    if emptyRaw then
      "private theorem mem_check : Mem.check mem (pre.before before) = true :=\n" ++
      "  Mem.check_of_checkCore mem_check_core mem_raw_len mem_raw_empty\n\n"
    else
      let pArg := if rawPure.isEmpty then "rfl" else "mem_raw_pure"
      let hArg := if rawHeavy.isEmpty then "rfl" else "mem_raw_heavy"
      "private theorem mem_check : Mem.check mem (pre.before before) = true :=\n" ++
      s!"  Mem.check_of_parts mem_check_core (Group.check_raw_of_split mem_raw_len mem_raw_nonactive {pArg} {hArg})\n\n"
  let liftEarly :=
    if emptyAgg then
      "private theorem early_check : Early.check early (mem.before (pre.before before)) = true :=\n" ++
      "  Early.check_of_checkCore early_check_core early_agg_len early_agg_empty\n\n"
    else
      let pArg := if aggPure.isEmpty then "rfl" else "early_agg_pure"
      let hArg := if aggHeavy.isEmpty then "rfl" else "early_agg_heavy"
      "private theorem early_check : Early.check early (mem.before (pre.before before)) = true :=\n" ++
      s!"  Early.check_of_parts early_check_core (Group.check_aggregate_of_split early_agg_len early_agg_nonactive {pArg} {hArg})\n\n"
  let liftFront :=
    if emptyCr then
      "private theorem front_check : Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) = true :=\n" ++
      "  Early.Front.check_of_checkCore front_check_core front_cr_len front_cr_empty\n\n"
    else
      let pArg := if crPure.isEmpty then "rfl" else "front_cr_pure"
      let hArg := if crHeavy.isEmpty then "rfl" else "front_cr_heavy"
      "private theorem front_check : Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) = true :=\n" ++
      s!"  Early.Front.check_of_parts front_check_core (Group.check_constref_of_split front_cr_len front_cr_nonactive {pArg} {hArg})\n\n"
  let extraImpStr := if extraImports.isEmpty then "" else String.intercalate "\n" extraImports ++ "\n"
  let objExpr :=
    "Object.ofModule ir.module ir.initEntry ir.runtimeEntry\n" ++
    "      (front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols\n" ++
    "      (front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols"
  let deployConcl :=
    if tailK == 0 then
      "code = runtimeBin"
    else
      s!"∃ tail, code = runtimeBin ++ tail ∧ tail.size = {tailK}"
  let deployStep :=
    if tailK == 0 then
      "  refine Or.imp_left tail_zero ?_\n"
    else ""
  writeOut outDir "Refines.lean" <|
    "import Fe.Sonatina.Stage3.Steps.Slice3f\n" ++
    s!"{imp "Code"}\n{imp "ValidateInit"}\n{imp "ValidateRuntime"}\n{imp "CheckSpills"}\n{imp "PlaceCheck"}\n" ++
    s!"{imp "DeployCheck"}\n{imp "S13Check"}\n{imp "PreCheck"}\n{imp "MemCheck"}\n" ++
    s!"{imp "EarlyCheck"}\n{imp "HeadCheck"}\n{imp "FrontCheck"}\n{imp "SelectCheck"}\n" ++
    extraImpStr ++ "\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    liftMem ++ liftEarly ++ liftFront ++
    "theorem validate : s.validate = true := by\n" ++
    "  rw [Sidecar.validate, validate_runtime, validate_init, Bool.and_self]\n\n" ++
    s!"theorem refines_bin_ir :\n" ++
    s!"    RefinesOnH .P1 runtimeBin ({objExpr}) CalldataFits ∧\n" ++
    s!"      RefinesDeployH .P1 initBin ({objExpr}) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by\n" ++
    "  rw [← code_runtime, ← code_init]\n" ++
    "  exact slice3f_sound_with validate check_spills place_check s13_check pre_check mem_check\n" ++
    "    early_check head_check front_check select_check\n\n" ++
    "theorem deploy_code_bin_ir {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}\n" ++
    "    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)\n" ++
    "    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)\n" ++
    "    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}\n" ++
    "    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :\n" ++
    s!"    ({deployConcl}) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧\n" ++
    s!"      (({objExpr}).Deploy args I (World.init σ A feed) .ub ∨\n" ++
    s!"        ({objExpr}).Deploy args I (World.init σ A feed) .exhausted) := by\n" ++
    "  rw [← code_init] at hI\n" ++
    "  rw [← code_runtime]\n" ++
    deployStep ++
    "  exact slice3f_deploy_code_with validate check_spills place_check deploy_tail s13_check\n" ++
    "    pre_check mem_check early_check head_check front_check select_check hI ho hperm hcf hcs hx\n\n" ++
    "theorem globalsRead_ir :\n" ++
    s!"    ({objExpr}).runtime.GlobalsRead runtimeBin ∧\n" ++
    s!"      ({objExpr}).init.GlobalsRead initBin := by\n" ++
    "  rw [← code_runtime, ← code_init]\n" ++
    "  exact slice3f_globalsRead_with (r := pre) (m := mem) (e := early) (d := head) (f := front)\n" ++
    "    place_check s13_check head_check front_check select_check\n\n" ++
    s!"end {ns}\n"
  IO.println s!"generated slice3f instance in {outDir} ({16 + extraFiles} files; raw pure={rawPure} heavy={rawHeavy}; agg pure={aggPure} heavy={aggHeavy}; cr pure={crPure} heavy={crHeavy})"

/-! ## Mode 2: `objls` witness-passing function step -/

def findObjLsStep (mo : ModOpt.Rec) (M : Select.Handover) (funcName : String) :
    Option (List (String × List Ty) × List HGlobal × HFunc × HFunc) :=
  let rec go : List ModOpt.Pass → H.Object → Option (List (String × List Ty) × List HGlobal × HFunc × HFunc)
    | [], _ => none
    | p :: ps, hEnd =>
      let hAfter := ModOpt.before ps hEnd
      if p.name == "object_load_store" then
        match p.step with
        | .step ch =>
          let hDrop := ch.dropped.before hAfter
          let found := ch.steps.zipIdx.findSome? fun (sub, j) =>
            let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDrop
            sub.changed.runtime.findSome? fun f =>
              if f.name != funcName then none
              else match hStep.runtime.module.func? f.name with
                | some f' =>
                  if f == f' then none
                  else some (hStep.runtime.module.structs, hStep.runtime.module.globals, f, f')
                | none => none
          found <|> go ps hEnd
        | .unread _ => go ps hEnd
      else go ps hEnd
  go mo (ModOpt.objOf M [] [])

def runObjLs (sidecarPath funcName outDir modPrefix name : String) (split : Bool) : IO Unit := do
  let text ← IO.FS.readFile sidecarPath
  let .ok (_, mo) := ModRead.recordOf text
    | throw (IO.userError s!"ModRead.recordOf failed on {sidecarPath}")
  let .ok M := Select.moduleOf text
    | throw (IO.userError s!"Select.moduleOf failed on {sidecarPath}")
  let some (structs, globals, f, f') := findObjLsStep mo M funcName
    | throw (IO.userError s!"no object_load_store step found for {funcName} in {sidecarPath}")
  let P := ObjLs.plan structs f f'
  let L := ObjLs.fwdsOf structs f' P
  let f₂ := LoadStore.stage2With L [] P.f₁
  let f₃ := LoadStore.stage2With (ObjLs.foldsOf P f₂) [] f₂
  let aliasL := AggAlias.aliases f₂ f₃
  let D := LsPlan.deadVals structs f₃ f'
  let f₄ := LsPlan.dropStores D f₃ f'
  -- Pre-flight check
  unless AddFresh.addOkB f P.f₁ do throw (IO.userError "pre-flight failed: AddFresh.addOkB")
  unless hPre P.f₁ do throw (IO.userError "pre-flight failed: hPre f1")
  unless Cfg.MemAvail.hintOk structs P.f₁ P.R do throw (IO.userError "pre-flight failed: hintOk")
  unless LoadStore.locatedB P.f₁ L do throw (IO.userError "pre-flight failed: locatedB")
  unless Cfg.AdceH.checkFunc structs globals (ImmFold.mapFunc L P.f₁) f₂ do
    throw (IO.userError "pre-flight failed: AdceH")
  unless hPre f₂ do throw (IO.userError "pre-flight failed: hPre f2")
  unless AggAlias.aliasWfWith f₂ (Steps.defsOf f₂.skel) f₂.dom aliasL do
    throw (IO.userError "pre-flight failed: AggAlias.aliasWfWith")
  unless Cfg.AdceH.checkFunc structs globals (ImmFold.mapFunc aliasL f₂) f₃ do
    throw (IO.userError "pre-flight failed: AggAlias AdceH")
  unless LsDead.deadOk structs D f₃ f₄ do throw (IO.userError "pre-flight failed: deadOk")
  unless Cfg.AdceNorm.checkFunc structs globals f₄ f' do
    throw (IO.userError "pre-flight failed: AdceNorm")
  IO.println s!"pre-flight OK: {name} ({funcName}, {f.blocks.length} blocks, split = {split})"

  let ns := s!"Fe.Generated.{name}"
  let imp (m : String) := s!"import {modPrefix}.{m}"

  -- Layer 0: Data.lean (imports ONLY ObjLsCheck -> ~822 MB!)
  writeOut outDir "Data.lean" <|
    "import Fe.Sonatina.Stage3.Steps.ObjLsCheck\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def structs : List (String × List Ty) :=\n  {fmtList rep structs}\n\n" ++
    s!"noncomputable def globals : List HGlobal :=\n  {fmtList rep globals}\n\n" ++
    s!"noncomputable def pre : HFunc :=\n  {fmtHFunc f}\n\n" ++
    s!"noncomputable def post : HFunc :=\n  {fmtHFunc f'}\n\n" ++
    s!"noncomputable def kf1 : HFunc :=\n  {fmtHFunc P.f₁}\n\n" ++
    s!"noncomputable def kf2 : HFunc :=\n  {fmtHFunc f₂}\n\n" ++
    s!"noncomputable def kf3 : HFunc :=\n  {fmtHFunc f₃}\n\n" ++
    s!"noncomputable def kf4 : HFunc :=\n  {fmtHFunc f₄}\n\n" ++
    s!"noncomputable def kX : List (Nat × Nat) :=\n  {fmtList rep P.X}\n\n" ++
    s!"noncomputable def kR : Cfg.MemAvail.Entry :=\n  {fmtObjLsEntry P.R}\n\n" ++
    s!"noncomputable def kL : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
    s!"noncomputable def kAliasL : List (Nat × Operand) :=\n  {fmtList rep aliasL}\n\n" ++
    s!"noncomputable def kD : List Nat :=\n  {fmtList rep D}\n\n" ++
    s!"end {ns}\n"

  let checks : List (String × String × String) := [
    ("C1", "c1_add", "AddFresh.addOkB pre kf1 = true"),
    ("C2", "c2_hPre1", "hPre kf1 = true"),
    ("C3", "c3_hintOk", "Cfg.MemAvail.hintOk structs kf1 kR = true"),
    ("C4", "c4_fwds", "Cfg.MemAvail.fwdOf structs kf1 kX kR (fun y => !inSet (natSet post.ids) y) = kL"),
    ("C5", "c5_loc", "LoadStore.locatedB kf1 kL = true"),
    ("C6", "c6_adceH", "Cfg.AdceH.checkFunc structs globals (ImmFold.mapFunc kL kf1) kf2 = true"),
    ("C7p", "c7p_hPre2", "hPre kf2 = true"),
    ("C7a", "c7a_aliasWf", "AggAlias.aliasWfWith kf2 (Steps.defsOf kf2.skel) kf2.dom kAliasL = true"),
    ("C7b", "c7b_aliasAdce", "Cfg.AdceH.checkFunc structs globals (ImmFold.mapFunc kAliasL kf2) kf3 = true"),
    ("C8", "c8_deadOk", "LsDead.deadOk structs kD kf3 kf4 = true"),
    ("C9", "c9_adceNorm", "Cfg.AdceNorm.checkFunc structs globals kf4 post = true")
  ]

  let checkImports ←
    if split then
      let mut imps := ""
      for (mod, thm, prop) in checks do
        writeOut outDir s!"{mod}.lean" <|
          "import Fe.Sonatina.Stage3.Steps.ObjLsCheck\n" ++
          s!"{imp "Data"}\n\n" ++
          s!"namespace {ns}\n\n" ++
          "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
          s!"theorem {thm} : {prop} := by\n  decide +kernel\n\n" ++
          s!"end {ns}\n"
        imps := imps ++ s!"{imp mod}\n"
      pure imps
    else
      let mut body :=
        "import Fe.Sonatina.Stage3.Steps.ObjLsCheck\n" ++
        s!"{imp "Data"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n"
      for (_, thm, prop) in checks do
        body := body ++ s!"theorem {thm} : {prop} := by\n  decide +kernel\n\n"
      body := body ++ s!"end {ns}\n"
      writeOut outDir "Check.lean" body
      pure s!"{imp "Check"}\n"

  -- Layer 2: Sound.lean (ZERO decide +kernel!)
  writeOut outDir "Sound.lean" <|
    "import Fe.Sonatina.Stage3.Steps.ObjLs\n" ++
    s!"{imp "Data"}\n{checkImports}\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem sound (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :\n" ++
    "    FuncSimV c I kf3 pre ∧ FuncSim (HLang c I) (Rel.injW c I) kf4 kf3 ∧\n" ++
    "      Cfg.AdceNorm.checkFunc structs globals kf4 post = true := by\n" ++
    "  have hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) kf3 kf2 :=\n" ++
    "    AggAlias.checkWitness_sound c7p_hPre2 c7a_aliasWf c7b_aliasAdce c I hc hg\n" ++
    "  have hD : FuncSim (HLang c I) (Rel.injW c I) kf4 kf3 :=\n" ++
    "    LsDeadSim.deadOk_sound (hc.symm ▸ c8_deadOk)\n" ++
    "  exact ⟨ObjLs.witnessHopV c1_add c2_hPre1 c3_hintOk c4_fwds c5_loc c6_adceH c I hc hg hG, hD, c9_adceNorm⟩\n\n" ++
    s!"end {ns}\n"
  IO.println s!"generated objls instance in {outDir}"

/-! ## Mode 3: `inline` chunked pass proof -/

def findInlinePass (mo : ModOpt.Rec) (M : Select.Handover) :
    Option (HModule × List OptFacts.InlineSite) :=
  let rec go : List ModOpt.Pass → H.Object → Option (HModule × List OptFacts.InlineSite)
    | [], _ => none
    | p :: ps, hEnd =>
      let hAfter := ModOpt.before ps hEnd
      match p.step with
      | .step ⟨[s], D, _⟩ =>
        if p.name == "inline" && !s.facts.sites.isEmpty then
          let M0 := (Prune.addFuncs hAfter.runtime D.runtime).module.updateF s.changed.runtime
          some (M0, s.facts.sites)
        else go ps hEnd
      | _ => go ps hEnd
  go mo (ModOpt.objOf M [] [])

partial def combineChunkTree (chunkSize numSites : Nat) (tag : String) (a b : Nat) :
    String × String × String × Nat × Nat × List Nat :=
  if b ≤ a + 1 then
    let lo := a * chunkSize
    let hi := Nat.min (lo + chunkSize) numSites
    ("", s!"chunk_{a}", s!"chunkSites_{a}", lo, hi, [a])
  else
    let mid := (a + b) / 2
    let (c1, n1, e1, lo1, hi1, cs1) := combineChunkTree chunkSize numSites s!"{tag}L" a mid
    let (c2, n2, e2, _lo2, hi2, cs2) := combineChunkTree chunkSize numSites s!"{tag}R" mid b
    let thm := s!"tree_{tag}"
    let e := s!"({e1} ++ {e2})"
    let lenLemmas := ", ".intercalate (cs1.map fun c => s!"len_chunkSites_{c}")
    let simpArgs := if cs1.length == 1 then lenLemmas else s!"List.length_append, {lenLemmas}"
    let step :=
      s!"private theorem {thm} : Inline.replayOk M_{lo1} ok_{lo1} {lo1} {e} = .ok (M_{hi2}, ok_{hi2}) := by\n" ++
      s!"  have h := Inline.replayOk_append {n1} {e2}\n" ++
      s!"  rw [show {lo1} + ({e1}).length = {hi1} by simp only [{simpArgs}]] at h\n" ++
      s!"  exact h.trans {n2}\n"
    (c1 ++ c2 ++ step, thm, e, lo1, hi2, cs1 ++ cs2)

def runInline (sidecarPath outDir modPrefix name : String) (chunkSize : Nat) : IO Unit := do
  let text ← IO.FS.readFile sidecarPath
  let .ok (_, mo) := ModRead.recordOf text
    | throw (IO.userError s!"ModRead.recordOf failed on {sidecarPath}")
  let .ok M := Select.moduleOf text
    | throw (IO.userError s!"Select.moduleOf failed on {sidecarPath}")
  let some (M0, sites) := findInlinePass mo M
    | throw (IO.userError s!"no non-empty inline pass found in {sidecarPath}")
  let numSites := sites.length
  let numChunks := (numSites + chunkSize - 1) / chunkSize
  -- Replay offline and record/deduplicate HFuncs only at chunk boundaries
  let mut fnBuckets : Std.HashMap String (List (HFunc × Nat)) := {}
  let mut fnList : Array HFunc := #[]
  let mut boundaryMods : Array (Nat × List Nat) := #[]
  let mut boundaryOks : Array (Nat × List String) := #[]
  let mut curM := M0
  let mut curOk : List String := []
  let recordBoundary (k : Nat) (m : HModule) (ok : List String)
      (fnBuckets : Std.HashMap String (List (HFunc × Nat))) (fnList : Array HFunc)
      (boundaryMods : Array (Nat × List Nat)) (boundaryOks : Array (Nat × List String)) :=
    Id.run do
      let mut fb := fnBuckets
      let mut fl := fnList
      let mut ids : List Nat := []
      for f in m.funcs do
        let bucket := fb.getD f.name []
        match bucket.find? (fun p => p.1 == f) with
        | some (_, idx) => ids := ids ++ [idx]
        | none =>
          let idx := fl.size
          fl := fl.push f
          fb := fb.insert f.name ((f, idx) :: bucket)
          ids := ids ++ [idx]
      return (fb, fl, boundaryMods.push (k, ids), boundaryOks.push (k, ok))
  let (fb, fl, bm, bo) := recordBoundary 0 curM curOk fnBuckets fnList boundaryMods boundaryOks
  fnBuckets := fb; fnList := fl; boundaryMods := bm; boundaryOks := bo
  for (site, k) in sites.zipIdx do
    match Inline.site curM curOk site with
    | .error e => throw (IO.userError s!"pre-flight failed at inline site {k}: {e}")
    | .ok (M', ok') =>
      curM := M'
      curOk := ok'
      let next := k + 1
      if next % chunkSize == 0 || next == numSites then
        let (fb, fl, bm, bo) := recordBoundary next curM curOk fnBuckets fnList boundaryMods boundaryOks
        fnBuckets := fb; fnList := fl; boundaryMods := bm; boundaryOks := bo
  let mut seenNames : Std.HashMap String Unit := {}
  let mut isNodup := true
  for f in M0.funcs do
    if seenNames.contains f.name then isNodup := false
    seenNames := seenNames.insert f.name ()
  let nSlices := (chunksOf 32 M0.funcs).length
  let fmtMasked (mask : List Bool) (ids : List Nat) : String :=
    let slices := chunksOf 32 (mask.zip ids)
    if slices.isEmpty then "[]"
    else
      let parts := slices.map fun sl =>
        let kept := sl.filterMap fun (b, idx) => if b then some s!"fn_{idx}" else none
        "[" ++ ", ".intercalate kept ++ "]"
      balancedAppend parts.toArray 0 parts.length
  let mut chunkMasks : Array (List Bool × List Nat × List Nat × Nat) := #[]
  if isNodup then
    for c in List.range numChunks do
      let lo := c * chunkSize
      let hi := Nat.min (lo + chunkSize) numSites
      let chunkSites := (sites.drop lo).take (hi - lo)
      let mut touched : Std.HashMap String Unit := {}
      for s in chunkSites do
        touched := touched.insert s.caller ()
        touched := touched.insert s.callee ()
      let mask := M0.funcs.map (fun f => touched.contains f.name)
      let loIds := (boundaryMods[c]!).2
      let hiIds := (boundaryMods[c + 1]!).2
      let keptCount := (mask.filter id).length
      chunkMasks := chunkMasks.push (mask, loIds, hiIds, keptCount)
  let scopedInfo :=
    if isNodup && numChunks > 0 then
      let counts := chunkMasks.toList.map fun (_, _, _, k) => toString k
      s!", scoped funcs/chunk: [{", ".intercalate counts}]/{M0.funcs.length}"
    else ""
  IO.println s!"pre-flight OK: {name} inline ({sites.length} sites, {fnList.size} boundary HFuncs, {numChunks} chunks of {chunkSize}{scopedInfo})"

  let ns := s!"Fe.Generated.{name}Inline"
  let imp (m : String) := s!"import {modPrefix}.{m}"

  -- Layer 0: Sharded InlineFns_0..K (round-robin striped so post-inline big functions balance across shards!)
  let fnShardSize := 30
  let numFnShards := Nat.max 1 ((fnList.size + fnShardSize - 1) / fnShardSize)
  let mut fnShardImps := ""
  for sh in List.range numFnShards do
    let mut sBody :=
      "import Fe.Sonatina.Stage3.Steps.InlineCheck\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n"
    for k in List.range fnList.size do
      if k % numFnShards == sh then
        sBody := sBody ++ s!"noncomputable def fn_{k} : HFunc :=\n  {fmtHFunc fnList[k]!}\n\n"
    sBody := sBody ++ s!"end {ns}\n"
    writeOut outDir s!"InlineFns_{sh}.lean" sBody
    fnShardImps := fnShardImps ++ s!"{imp s!"InlineFns_{sh}"}\n"

  let mut defs :=
    "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
    fnShardImps ++ "\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"noncomputable def structs : List (String × List Ty) :=\n  {fmtList rep M0.structs}\n\n" ++
    s!"noncomputable def fixedLimit : Option Nat := {rep M0.fixedLimit}\n\n" ++
    s!"noncomputable def globals : List HGlobal :=\n  {fmtList rep M0.globals}\n\n"
  for (site, k) in sites.zipIdx do
    defs := defs ++ s!"noncomputable def site_{k} : OptFacts.InlineSite :=\n  {fmtInlineSite site}\n\n"
  for c in List.range numChunks do
    let lo := c * chunkSize
    let hi := Nat.min (lo + chunkSize) numSites
    let sRefs := fmtList (fun i => s!"site_{i}") ((List.range (hi - lo)).map (· + lo))
    defs := defs ++ s!"noncomputable def chunkSites_{c} : List OptFacts.InlineSite := {sRefs}\n"
  let allChunksExpr :=
    if numChunks == 0 then "[]"
    else balancedAppend ((List.range numChunks).map (fun c => s!"chunkSites_{c}")).toArray 0 numChunks
  defs := defs ++ s!"\nnoncomputable def allSites : List OptFacts.InlineSite := {allChunksExpr}\n\n"
  for (k, ids) in boundaryMods.toList do
    let fnRefs := fmtList (fun idx => s!"fn_{idx}") ids
    defs := defs ++ s!"noncomputable def M_{k} : HModule := \{ structs := structs, funcs := {fnRefs}, fixedLimit := fixedLimit, globals := globals }\n"
  defs := defs ++ "\n"
  if isNodup && numChunks > 0 then
    for ((mask, loIds, hiIds, _), c) in chunkMasks.toList.zipIdx do
      let maskStr := fmtList rep mask
      let loRefs := fmtMasked mask loIds
      let hiRefs := fmtMasked mask hiIds
      defs := defs ++
        s!"noncomputable def mask_{c} : List Bool := {maskStr}\n" ++
        s!"noncomputable def sub_{c} : HModule := \{ structs := structs, funcs := {loRefs}, fixedLimit := fixedLimit, globals := globals }\n" ++
        s!"noncomputable def sub'_{c} : HModule := \{ structs := structs, funcs := {hiRefs}, fixedLimit := fixedLimit, globals := globals }\n"
    defs := defs ++ "\n"
  for (k, ok) in boundaryOks.toList do
    defs := defs ++ s!"noncomputable def ok_{k} : List String := {fmtList fmtStr ok}\n"
  defs := defs ++ s!"\nend {ns}\n"
  writeOut outDir "InlineDefs.lean" defs

  -- Layer 1: Chunk_0 .. Chunk_C (each imports ONLY InlineCheck + InlineDefs -> ~822 MB!)
  let mut chunkImports := ""
  for c in List.range numChunks do
    let lo := c * chunkSize
    let hi := Nat.min (lo + chunkSize) numSites
    let thmDecl :=
      if isNodup then
        s!"theorem sub_chunk_{c} : Inline.replayOk sub_{c} ok_{lo} {lo} chunkSites_{c} = .ok (sub'_{c}, ok_{hi}) :=\n" ++
        "  Inline.replayOk_of_replayOkB (by decide +kernel)\n\n"
      else
        s!"theorem chunk_{c} : Inline.replayOk M_{lo} ok_{lo} {lo} chunkSites_{c} = .ok (M_{hi}, ok_{hi}) :=\n" ++
        "  Inline.replayOk_of_replayOkB (by decide +kernel)\n\n"
    let body :=
      "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
      s!"{imp "InlineDefs"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      thmDecl ++
      s!"end {ns}\n"
    writeOut outDir s!"Chunk_{c}.lean" body
    chunkImports := chunkImports ++ s!"{imp s!"Chunk_{c}"}\n"

  -- Layer 2: InlineChain.lean (imports ONLY InlineCheck -> ~850 MB!)
  let mut chain :=
    "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
    s!"{imp "InlineDefs"}\n{chunkImports}\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.Stage3.Place\n\n"
  if isNodup && numChunks > 0 then
    let names0 := fmtList fmtStr (M0.funcs.map (·.name))
    let namesProof := balancedProof "rfl" (fun a b => s!"(Inline.map_append_eq {a} {b})") 0 nSlices
    let maskProof := balancedProof "Inline.MaskChunk.of_rfl" (fun a b => s!"(Inline.MaskChunk.append {a} {b})") 0 nSlices
    chain := chain ++
      s!"private theorem names_0 : M_0.funcs.map (·.name) = {names0} :=\n" ++
      s!"  {namesProof}\n\n" ++
      "private theorem nodup_0 : (M_0.funcs.map (·.name)).Nodup := by\n" ++
      "  rw [names_0]\n" ++
      "  exact (nodupN_iff _).mp (by decide +kernel)\n\n"
    for c in List.range numChunks do
      let lo := c * chunkSize
      let hi := Nat.min (lo + chunkSize) numSites
      chain := chain ++
        s!"private theorem chunk_{c}_step :\n" ++
        s!"    Inline.replayOk M_{lo} ok_{lo} {lo} chunkSites_{c} = .ok (M_{hi}, ok_{hi}) ∧\n" ++
        s!"      M_{hi}.funcs.map (·.name) = M_{lo}.funcs.map (·.name) :=\n" ++
        s!"  Inline.replayOk_frame_chunk (ms := mask_{c}) (sub := sub_{c}) (sub' := sub'_{c}) nodup_{lo}\n" ++
        s!"    (by dsimp only [mask_{c}, M_{lo}, M_{hi}, sub_{c}, sub'_{c}]; exact {maskProof}) rfl rfl sub_chunk_{c}\n\n" ++
        s!"private theorem chunk_{c} : Inline.replayOk M_{lo} ok_{lo} {lo} chunkSites_{c} = .ok (M_{hi}, ok_{hi}) :=\n" ++
        s!"  chunk_{c}_step.1\n\n"
      if c + 1 < numChunks then
        chain := chain ++
          s!"private theorem nodup_{hi} : (M_{hi}.funcs.map (·.name)).Nodup :=\n" ++
          s!"  chunk_{c}_step.2.symm ▸ nodup_{lo}\n\n"
  for c in List.range numChunks do
    let lo := c * chunkSize
    let hi := Nat.min (lo + chunkSize) numSites
    let lenProof :=
      if hi - lo ≤ 32 then s!"simp only [chunkSites_{c}, List.length_cons, List.length_nil]"
      else s!"simp only [chunkSites_{c}, List.length_append]; rfl"
    chain := chain ++
      s!"private theorem len_chunkSites_{c} : chunkSites_{c}.length = {hi - lo} := by\n" ++
      s!"  {lenProof}\n"
  chain := chain ++ "\n"
  let (treeCode, rootThm, _, _, _, _) :=
    if numChunks == 0 then ("", "rfl", "[]", 0, 0, [])
    else combineChunkTree chunkSize numSites "root" 0 numChunks
  chain := chain ++ treeCode ++
    s!"\ntheorem replay_ok : Inline.replayOk M_0 [] 0 allSites = .ok (M_{numSites}, ok_{numSites}) :=\n" ++
    s!"  {rootThm}\n\n" ++
    s!"theorem replay_eq : Inline.replay M_0 [] 0 allSites = .ok M_{numSites} :=\n" ++
    "  Inline.replay_of_replayOk replay_ok\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "InlineChain.lean" chain
  IO.println s!"generated inline instance in {outDir} ({numChunks + 2} files)"

end GenInstance

def main (args : List String) : IO Unit := do
  match args with
  | ["slice3f", sidecar, initBin, runtimeBin, outDir, modPrefix, name] =>
    GenInstance.runSlice3f sidecar initBin runtimeBin outDir modPrefix name
  | "objls" :: sidecar :: func :: outDir :: modPrefix :: name :: rest =>
    GenInstance.runObjLs sidecar func outDir modPrefix name (rest.contains "--split")
  | "inline" :: sidecar :: outDir :: modPrefix :: name :: rest =>
    let chunkSize := match rest with
      | ["--chunk", n] => n.toNat?.getD 25
      | _ => 25
    GenInstance.runInline sidecar outDir modPrefix name chunkSize
  | _ =>
    IO.println "usage:"
    IO.println "  slice3f SIDECAR INIT.BIN RUNTIME.BIN OUTDIR MODPREFIX NAME"
    IO.println "  objls SIDECAR FUNC OUTDIR MODPREFIX NAME [--split]"
    IO.println "  inline SIDECAR OUTDIR MODPREFIX NAME [--chunk N]"
