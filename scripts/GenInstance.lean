import Std.Data.HashMap
import Fe.Sonatina.FrameSafe
import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead
import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.Slice3g
import Fe.Sonatina.Stage3.Steps.ModStep
import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.Stage3.Steps.InlineSplit
import Fe.Sonatina.Stage3.Steps.GroupWitnessCheck
import Fe.IR.Json
import Fe.Host.Keccak
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.EntryInitImm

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
  lake --log-level=error lean --run scripts/GenInstance.lean e2e SIDECAR INIT.BIN RUNTIME.BIN LINK2 SPEC_IR LIBRARY OUTDIR MODPREFIX NAME [--fe-program REL_LIB REL_SPEC_IR]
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

/-- Format a `ByteArray`, splitting arrays larger than 1024 bytes into 1024-byte `List UInt8`
    `private noncomputable def` chunks so large `-O0` bytecode stays well within default heartbeats. -/
def emitByteArrayDefs (pfx : String) (bs : ByteArray) : String × String := Id.run do
  if bs.size ≤ 1024 then
    return ("", fmtByteArray bs)
  let bytes := bs.data.toList.map fun b => toString b.toNat
  let chunks := chunksOf 1024 bytes
  let mut defs := ""
  let mut refs : Array String := #[]
  for (c, idx) in chunks.zipIdx do
    let nm := s!"{pfx}_l{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : List UInt8 :=\n  {fmtList id c 64}\n\n"
    refs := refs.push nm
  return (defs, s!"ByteArray.mk (Array.mk {balancedAppend refs 0 refs.size})")

/-! ## Compact AST formatters -/

/-- Format a `Ty` using short unqualified constructors. -/
partial def fmtTy : Ty → String
  | .int bits => s!"Ty.int {bits}"
  | .ptr p => s!"Ty.ptr {fmtTyArg p}"
  | .struct n => s!"Ty.struct {fmtStr n}"
  | .array e len => s!"Ty.array {fmtTyArg e} {len}"
  | .unit => "Ty.unit"
  | .objRef p => s!"Ty.objRef {fmtTyArg p}"
  | .constRef p => s!"Ty.constRef {fmtTyArg p}"
  | .enum n => s!"Ty.enum {fmtStr n}"
where
  fmtTyArg : Ty → String
    | .unit => "Ty.unit"
    | t => s!"({fmtTy t})"

/-- Format a `Ty` as an atomic function argument. -/
def fmtTyArg : Ty → String
  | .unit => "Ty.unit"
  | t => s!"({fmtTy t})"

/-- Format an `Operand` using short unqualified constructors. -/
def fmtOp : Operand → String
  | .var id => s!"Operand.var {id}"
  | .imm bits val => s!"Operand.imm {bits} {val}"

/-- Format an `Operand` as an atomic function argument. -/
def fmtOpArg (o : Operand) : String := s!"({fmtOp o})"

/-- Format a `BinOp` constructor. -/
def fmtBinOp : BinOp → String
  | .add => "BinOp.add" | .sub => "BinOp.sub" | .mul => "BinOp.mul"
  | .udiv => "BinOp.udiv" | .sdiv => "BinOp.sdiv" | .umod => "BinOp.umod" | .smod => "BinOp.smod"
  | .shl => "BinOp.shl" | .shr => "BinOp.shr" | .sar => "BinOp.sar"
  | .and => "BinOp.and" | .or => "BinOp.or" | .xor => "BinOp.xor"
  | .evmUdiv => "BinOp.evmUdiv" | .evmSdiv => "BinOp.evmSdiv"
  | .evmUmod => "BinOp.evmUmod" | .evmSmod => "BinOp.evmSmod"
  | .evmExp => "BinOp.evmExp" | .evmByte => "BinOp.evmByte" | .evmSignExtend => "BinOp.evmSignExtend"

/-- Format a `CmpOp` constructor. -/
def fmtCmpOp : CmpOp → String
  | .lt => "CmpOp.lt" | .gt => "CmpOp.gt" | .le => "CmpOp.le" | .ge => "CmpOp.ge"
  | .slt => "CmpOp.slt" | .sgt => "CmpOp.sgt" | .sle => "CmpOp.sle" | .sge => "CmpOp.sge"
  | .eq => "CmpOp.eq" | .ne => "CmpOp.ne"

/-- Format an `OvfOp` constructor. -/
def fmtOvfOp : OvfOp → String
  | .uaddo => "OvfOp.uaddo" | .saddo => "OvfOp.saddo"
  | .usubo => "OvfOp.usubo" | .ssubo => "OvfOp.ssubo"
  | .umulo => "OvfOp.umulo" | .smulo => "OvfOp.smulo"

/-- Format a `SatOp` constructor. -/
def fmtSatOp : SatOp → String
  | .uadd => "SatOp.uadd" | .sadd => "SatOp.sadd"
  | .usub => "SatOp.usub" | .ssub => "SatOp.ssub"
  | .umul => "SatOp.umul" | .smul => "SatOp.smul"

/-- Format a `CastOp` constructor. -/
def fmtCastOp : CastOp → String
  | .zext => "CastOp.zext" | .sext => "CastOp.sext" | .trunc => "CastOp.trunc"
  | .ptrToInt => "CastOp.ptrToInt" | .intToPtr => "CastOp.intToPtr" | .bitcast => "CastOp.bitcast"

/-- Format an `EvmOp` as an atomic argument. -/
def fmtEvmOpArg : EvmOp → String
  | .address => "EvmOp.address" | .balance => "EvmOp.balance" | .origin => "EvmOp.origin"
  | .caller => "EvmOp.caller" | .callValue => "EvmOp.callValue"
  | .calldataLoad => "EvmOp.calldataLoad" | .calldataSize => "EvmOp.calldataSize"
  | .calldataCopy => "EvmOp.calldataCopy" | .codeSize => "EvmOp.codeSize"
  | .codeCopy => "EvmOp.codeCopy" | .gasPrice => "EvmOp.gasPrice"
  | .extCodeSize => "EvmOp.extCodeSize" | .extCodeHash => "EvmOp.extCodeHash"
  | .extCodeCopy => "EvmOp.extCodeCopy" | .returnDataSize => "EvmOp.returnDataSize"
  | .returnDataCopy => "EvmOp.returnDataCopy" | .blockHash => "EvmOp.blockHash"
  | .coinbase => "EvmOp.coinbase" | .timestamp => "EvmOp.timestamp"
  | .number => "EvmOp.number" | .prevRandao => "EvmOp.prevRandao"
  | .gasLimit => "EvmOp.gasLimit" | .chainId => "EvmOp.chainId"
  | .selfBalance => "EvmOp.selfBalance" | .baseFee => "EvmOp.baseFee"
  | .blobHash => "EvmOp.blobHash" | .blobBaseFee => "EvmOp.blobBaseFee"
  | .gas => "EvmOp.gas" | .codeLoad => "EvmOp.codeLoad"
  | .mload => "EvmOp.mload" | .mstore => "EvmOp.mstore"
  | .sload => "EvmOp.sload" | .sstore => "EvmOp.sstore"
  | .tload => "EvmOp.tload" | .tstore => "EvmOp.tstore"
  | .keccak256 => "EvmOp.keccak256" | .mcopy => "EvmOp.mcopy" | .mstore8 => "EvmOp.mstore8"
  | .log n => s!"(EvmOp.log {n})"
  | .create => "EvmOp.create" | .create2 => "EvmOp.create2"
  | .call => "EvmOp.call" | .staticCall => "EvmOp.staticCall"
  | .delegateCall => "EvmOp.delegateCall" | .callCode => "EvmOp.callCode"
  | .addMod => "EvmOp.addMod" | .mulMod => "EvmOp.mulMod" | .msize => "EvmOp.msize"

/-- Format an `Inst` using short unqualified constructors. -/
def fmtInst : Inst → String
  | .bin op l r => s!"Inst.bin {fmtBinOp op} {fmtOpArg l} {fmtOpArg r}"
  | .cmp op l r => s!"Inst.cmp {fmtCmpOp op} {fmtOpArg l} {fmtOpArg r}"
  | .isZero a => s!"Inst.isZero {fmtOpArg a}"
  | .not a => s!"Inst.not {fmtOpArg a}"
  | .neg a => s!"Inst.neg {fmtOpArg a}"
  | .clz a => s!"Inst.clz {fmtOpArg a}"
  | .ctz a => s!"Inst.ctz {fmtOpArg a}"
  | .ovf op l r => s!"Inst.ovf {fmtOvfOp op} {fmtOpArg l} {fmtOpArg r}"
  | .sat op l r t => s!"Inst.sat {fmtSatOp op} {fmtOpArg l} {fmtOpArg r} {fmtTyArg t}"
  | .cast op a t => s!"Inst.cast {fmtCastOp op} {fmtOpArg a} {fmtTyArg t}"
  | .select c t f => s!"Inst.select {fmtOpArg c} {fmtOpArg t} {fmtOpArg f}"
  | .evm op args => s!"Inst.evm {fmtEvmOpArg op} {fmtList fmtOp args}"
  | .mload a t => s!"Inst.mload {fmtOpArg a} {fmtTyArg t}"
  | .mstore a v t => s!"Inst.mstore {fmtOpArg a} {fmtOpArg v} {fmtTyArg t}"
  | .memzero d l => s!"Inst.memzero {fmtOpArg d} {fmtOpArg l}"
  | .malloc sz => s!"Inst.malloc {fmtOpArg sz}"
  | .alloca t => s!"Inst.alloca {fmtTyArg t}"
  | .symAddr s => s!"Inst.symAddr {fmtStr s}"
  | .symSize s => s!"Inst.symSize {fmtStr s}"
  | .funcPtr f => s!"Inst.funcPtr {fmtStr f}"
  | .blackBox a => s!"Inst.blackBox {fmtOpArg a}"
  | .insertValue a i v => s!"Inst.insertValue {fmtOpArg a} {fmtOpArg i} {fmtOpArg v}"
  | .extractValue a i => s!"Inst.extractValue {fmtOpArg a} {fmtOpArg i}"
  | .keccakWords ws => s!"Inst.keccakWords {fmtList fmtOp ws}"
  | .call c args => s!"Inst.call {fmtStr c} {fmtList fmtOp args}"

/-- Format a `Term` using short unqualified constructors. -/
def fmtTerm : Term → String
  | .jump d => s!"Term.jump {d}"
  | .br c nz z => s!"Term.br {fmtOpArg c} {nz} {z}"
  | .brTable s d cs =>
    let dStr := match d with | none => "none" | some x => s!"(some {x})"
    s!"Term.brTable {fmtOpArg s} {dStr} {fmtList (fmtPair fmtOp toString) cs}"
  | .ret vs => s!"Term.ret {fmtList fmtOp vs}"
  | .evmReturn a l => s!"Term.evmReturn {fmtOpArg a} {fmtOpArg l}"
  | .evmRevert a l => s!"Term.evmRevert {fmtOpArg a} {fmtOpArg l}"
  | .evmStop => "Term.evmStop"
  | .evmInvalid => "Term.evmInvalid"
  | .evmSelfDestruct a => s!"Term.evmSelfDestruct {fmtOpArg a}"
  | .unreachable => "Term.unreachable"

/-- Format a `Term` as an atomic argument. -/
def fmtTermArg : Term → String
  | .evmStop => "Term.evmStop"
  | .evmInvalid => "Term.evmInvalid"
  | .unreachable => "Term.unreachable"
  | t => s!"({fmtTerm t})"

/-- Format a `Phi` using positional `Phi.mk` constructor. -/
def fmtPhi (p : Phi) : String :=
  s!"Phi.mk {p.dst} {fmtTyArg p.ty} {fmtList (fmtPair fmtOp toString) p.incoming}"

/-- Format an `AggArg` using short unqualified constructors. -/
def fmtAggArg : AggArg → String
  | .op o => s!"AggArg.op {fmtOpArg o}"
  | .zero t => s!"AggArg.zero {fmtTyArg t}"

/-- Format a `DivOvfOp` constructor. -/
def fmtDivOvfOp : DivOvfOp → String
  | .udivo => "DivOvfOp.udivo"
  | .sdivo => "DivOvfOp.sdivo"

/-- Format an `HInst` using short unqualified constructors. -/
def fmtHInst : HInst → String
  | .base i => s!"HInst.base ({fmtInst i})"
  | .gep t b idxs => s!"HInst.gep {fmtTyArg t} {fmtOpArg b} {fmtList fmtOp idxs}"
  | .mloadBytes a l => s!"HInst.mloadBytes {fmtOpArg a} {fmtOpArg l}"
  | .truncNuw a t => s!"HInst.truncNuw {fmtOpArg a} {fmtTyArg t}"
  | .aggMake t args => s!"HInst.aggMake {fmtTyArg t} {fmtList fmtAggArg args}"
  | .extractConst a i => s!"HInst.extractConst {fmtOpArg a} {i}"
  | .enumMake n v args => s!"HInst.enumMake {fmtStr n} {v} {fmtList fmtAggArg args}"
  | .enumTag a => s!"HInst.enumTag {fmtOpArg a}"
  | .enumIsVariant a v => s!"HInst.enumIsVariant {fmtOpArg a} {v}"
  | .enumAssertVariant a v => s!"HInst.enumAssertVariant {fmtOpArg a} {v}"
  | .enumExtract a v i => s!"HInst.enumExtract {fmtOpArg a} {v} {i}"
  | .enumGetTag n o => s!"HInst.enumGetTag {fmtStr n} {fmtOpArg o}"
  | .enumAssertVariantRef n o v => s!"HInst.enumAssertVariantRef {fmtStr n} {fmtOpArg o} {v}"
  | .enumProj n o v i => s!"HInst.enumProj {fmtStr n} {fmtOpArg o} {v} {i}"
  | .divOvf op l r => s!"HInst.divOvf {fmtDivOvfOp op} {fmtOpArg l} {fmtOpArg r}"
  | .bswap a => s!"HInst.bswap {fmtOpArg a}"
  | .objAlloc t => s!"HInst.objAlloc {fmtTyArg t}"
  | .objProj t b idxs => s!"HInst.objProj {fmtTyArg t} {fmtOpArg b} {fmtList fmtOp idxs}"
  | .objIndex t b i => s!"HInst.objIndex {fmtTyArg t} {fmtOpArg b} {fmtOpArg i}"
  | .objLoad t o => s!"HInst.objLoad {fmtTyArg t} {fmtOpArg o}"
  | .objStore t o v => s!"HInst.objStore {fmtTyArg t} {fmtOpArg o} {fmtOpArg v}"
  | .objStoreV t o v => s!"HInst.objStoreV {fmtTyArg t} {fmtOpArg o} {fmtOpArg v}"
  | .objMaterializeStack t o => s!"HInst.objMaterializeStack {fmtTyArg t} {fmtOpArg o}"
  | .constRef t g => s!"HInst.constRef {fmtTyArg t} {fmtStr g}"
  | .constProj t b idxs => s!"HInst.constProj {fmtTyArg t} {fmtOpArg b} {fmtList fmtOp idxs}"
  | .constIndex t b i => s!"HInst.constIndex {fmtTyArg t} {fmtOpArg b} {fmtOpArg i}"
  | .constLoad t r => s!"HInst.constLoad {fmtTyArg t} {fmtOpArg r}"

/-- Format an `HTerm` using short unqualified constructors. -/
def fmtHTerm : HTerm → String
  | .base t => s!"HTerm.base {fmtTermArg t}"
  | .returnCode o l => s!"HTerm.returnCode {fmtOpArg o} {fmtOpArg l}"
  | .revertWord s w => s!"HTerm.revertWord {fmtOpArg s} {fmtOpArg w}"
  | .returnWord w => s!"HTerm.returnWord {fmtOpArg w}"
  | .revertBareWord w => s!"HTerm.revertBareWord {fmtOpArg w}"

/-- Format an `HStmt` using positional `HStmt.mk` constructor. -/
def fmtHStmt (s : HStmt) : String :=
  s!"HStmt.mk {fmtList (fmtPair toString fmtTy) s.dsts} ({fmtHInst s.inst})"

/-- Format a `Stmt` using positional `Stmt.mk` constructor. -/
def fmtStmt (s : Stmt) : String :=
  s!"Stmt.mk {fmtList (fmtPair toString fmtTy) s.dsts} ({fmtInst s.inst})"

/-! ## Chunked AST formatters -/

def fmtHBlock (b : HBlock) : String :=
  s!"HBlock.mk {b.id} {fmtList fmtPhi b.phis} {fmtList fmtHStmt b.body} ({fmtHTerm b.term})"

def fmtHFunc (f : HFunc) : String :=
  s!"HFunc.mk {fmtStr f.name} {fmtList (fmtPair toString fmtTy) f.params} {fmtList fmtTy f.rets} {fmtList fmtHBlock f.blocks}"

def fmtHModule (m : HModule) : String :=
  s!"\{ structs := {fmtList rep m.structs}, fixedLimit := {rep m.fixedLimit}, globals := {fmtList rep m.globals}, funcs := {fmtList fmtHFunc m.funcs} }"

def fmtHSection (s : HSection) : String :=
  s!"\{ entry := {fmtStr s.entry}, symbols := {fmtList rep s.symbols}, module := {fmtHModule s.module} }"

def fmtHObject (h : H.Object) : String :=
  s!"\{ init := {fmtHSection h.init}, runtime := {fmtHSection h.runtime} }"

def fmtBlock (b : Block) : String :=
  s!"Block.mk {b.id} {fmtList fmtPhi b.phis} {fmtList fmtStmt b.body} {fmtTermArg b.term}"

def fmtFunc (f : Func) : String :=
  s!"Func.mk {fmtStr f.name} {fmtList (fmtPair toString fmtTy) f.params} {fmtList fmtTy f.rets} {fmtList fmtBlock f.blocks}"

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
  s!"\{ knownBits := {fmtList rep sf.knownBits}, demanded := {fmtOpt (fmtList rep) sf.demanded}, consts := {fmtOpt (fmtList rep) sf.consts}, deadEdges := {fmtList rep sf.deadEdges}, finiteLoops := {fmtList rep sf.finiteLoops}, gvn := {fmtOpt fmtGvnFacts sf.gvn}, unread := {fmtList fmtStr sf.unread}, constArgs := {fmtList rep sf.constArgs} }"

def fmtFuncStep (fs : FuncStep) : String :=
  s!"\{ func := {fmtStr fs.func}, out := {fmtFuncSnap fs.out}, facts := {fmtStepFacts fs.facts} }"

def fmtStep (st : Steps.Step) : String :=
  s!"\{ kind := ({rep st.kind}), funcs := {fmtList fmtFuncStep st.funcs} }"

def fmtPass (p : Steps.Pass) : String :=
  s!"\{ name := {fmtStr p.name}, funcBehavior := {fmtOpt (fmtList rep) p.funcBehavior}, steps := {fmtList fmtStep p.steps} }"

def fmtMachineSteps (ms : MachineSteps) : String :=
  s!"\{ profile := {fmtStr ms.profile}, lowered := {fmtList fmtFuncSnap ms.lowered}, passes := {fmtList fmtPass ms.passes}, roots := {fmtList fmtStr ms.roots} }"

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

/-- Emit deduplicated local `Fact` and `List Fact` definitions for a `Cfg.MemAvail.Entry`
    (large `ObjLs` hints repeat identical facts and fact lists across dozens of blocks),
    returning `(helperDefs, entryExpr)`. -/
def emitObjLsEntryDefs (pfx : String) (e : Cfg.MemAvail.Entry) : String × String := Id.run do
  let mut factCnt : Std.HashMap String Nat := {}
  for (_, fs) in e do
    for φ in fs do
      let s := rep φ
      factCnt := factCnt.insert s (factCnt.getD s 0 + 1)
  let mut factId : Std.HashMap String String := {}
  let mut defs := ""
  let mut nextF : Nat := 0
  for (_, fs) in e do
    for φ in fs do
      let s := rep φ
      if factCnt.getD s 0 ≥ 2 && !factId.contains s then
        let nm := s!"{pfx}_f{nextF}"
        nextF := nextF + 1
        factId := factId.insert s nm
        defs := defs ++ s!"private noncomputable def {nm} : Cfg.MemAvail.Fact := {s}\n"
  let fmtF (φ : Cfg.MemAvail.Fact) : String :=
    let s := rep φ
    factId.getD s s
  let mut listStrs : Array (Nat × String) := #[]
  let mut listCnt : Std.HashMap String Nat := {}
  for (b, fs) in e do
    if fs.isEmpty then
      listStrs := listStrs.push (b, "[]")
    else
      let ls := fmtList fmtF fs
      listStrs := listStrs.push (b, ls)
      listCnt := listCnt.insert ls (listCnt.getD ls 0 + 1)
  let mut listId : Std.HashMap String String := {}
  let mut nextL : Nat := 0
  for (_, ls) in listStrs do
    if ls != "[]" && listCnt.getD ls 0 ≥ 2 && !listId.contains ls then
      let nm := s!"{pfx}_l{nextL}"
      nextL := nextL + 1
      listId := listId.insert ls nm
      defs := defs ++ s!"private noncomputable def {nm} : List Cfg.MemAvail.Fact := {ls}\n"
  let pairs := listStrs.toList.map fun (b, ls) => s!"({b}, {listId.getD ls ls})"
  (defs, fmtList id pairs)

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
  let (bcDefs, bcExpr) := emitByteArrayDefs bcNm cs.bytecode
  defs := defs ++ bcDefs ++ s!"private noncomputable def {bcNm} : ByteArray :=\n  {bcExpr}\n\n"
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

/-- Format a `Record` using separate `private def`s for each `FuncRecord` and optional cert tables
    so large `-O0` records stay well within default elaboration heartbeats. -/
def emitRecordDefs (pfx : String) (r : Record) : String × String := Id.run do
  if r.funcs.length ≤ 16 then
    return ("", fmtRecord r)
  let mut defs := ""
  let mut fRefs : List String := []
  for (fr, idx) in r.funcs.zipIdx do
    let nm := s!"{pfx}_fr{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : FuncRec :=\n  {fmtFuncRec fr}\n\n"
    fRefs := fRefs ++ [nm]
  let flagsExpr ← match r.flagsCert with
    | none => pure "none"
    | some xs =>
      let nm := s!"{pfx}_flagsCert"
      defs := defs ++ s!"private noncomputable def {nm} : Option (List (Nat × List Nat)) :=\n  some ({fmtList (fmtPair rep (fmtList rep)) xs})\n\n"
      pure nm
  let fpExpr ← match r.fpCert with
    | none => pure "none"
    | some xs =>
      let chunks := chunksOf 16 xs
      let mut refs : Array String := #[]
      for (c, idx) in chunks.zipIdx do
        let cnm := s!"{pfx}_fp_{idx}"
        defs := defs ++ s!"private noncomputable def {cnm} : List (Nat × List (Nat × Nat)) :=\n  {fmtList (fmtPair rep (fmtList rep)) c}\n\n"
        refs := refs.push cnm
      let nm := s!"{pfx}_fpCert"
      let body := if refs.isEmpty then "[]" else balancedAppend refs 0 refs.size
      defs := defs ++ s!"private noncomputable def {nm} : Option (List (Nat × List (Nat × Nat))) :=\n  some ({body})\n\n"
      pure nm
  let drvExpr ← match r.derivedCert with
    | none => pure "none"
    | some (a, b, c) =>
      let mut aRefs : Array String := #[]
      for (ch, idx) in (chunksOf 16 a).zipIdx do
        let cnm := s!"{pfx}_da_{idx}"
        defs := defs ++ s!"private noncomputable def {cnm} : List (Nat × List Nat) :=\n  {fmtList (fmtPair rep (fmtList rep)) ch}\n\n"
        aRefs := aRefs.push cnm
      let mut bRefs : Array String := #[]
      for (ch, idx) in (chunksOf 16 b).zipIdx do
        let cnm := s!"{pfx}_db_{idx}"
        defs := defs ++ s!"private noncomputable def {cnm} : List (Nat × List Nat) :=\n  {fmtList (fmtPair rep (fmtList rep)) ch}\n\n"
        bRefs := bRefs.push cnm
      let aBody := if aRefs.isEmpty then "[]" else balancedAppend aRefs 0 aRefs.size
      let bBody := if bRefs.isEmpty then "[]" else balancedAppend bRefs 0 bRefs.size
      let nm := s!"{pfx}_derivedCert"
      defs := defs ++ s!"private noncomputable def {nm} : Option (List (Nat × List Nat) × List (Nat × List Nat) × List Nat) :=\n  some ({aBody}, {bBody}, {fmtList rep c})\n\n"
      pure nm
  let expr := s!"\{ arenaBase := {r.arenaBase}, heapLo := {r.heapLo}, funcs := {fmtList id fRefs}, fixedSlots := {r.fixedSlots}, flagsCert := {flagsExpr}, fpCert := {fpExpr}, derivedCert := {drvExpr} }"
  (defs, expr)

/-- Format a list of `HFunc`s using separate `private def`s when there are multiple functions. -/
def emitHFuncListDefs (pfx : String) (fs : List HFunc) : String × String := Id.run do
  if fs.isEmpty then
    return ("", "[]")
  let mut defs := ""
  let mut refs : List String := []
  for (f, idx) in fs.zipIdx do
    let nm := s!"{pfx}_f{idx}"
    defs := defs ++ s!"private noncomputable def {nm} : HFunc :=\n  {fmtHFunc f}\n\n"
    refs := refs ++ [nm]
  (defs, fmtList id refs)

/-- Format a `Pre.Changed` with one `private def` per `HFunc`. -/
def emitPreChangedDefs (pfx : String) (c : Pre.Changed) : String × String :=
  if c.init.isEmpty && c.runtime.isEmpty then ("", "{ init := [], runtime := [] }")
  else
    let (di, ei) := emitHFuncListDefs s!"{pfx}_i" c.init
    let (dr, er) := emitHFuncListDefs s!"{pfx}_r" c.runtime
    (di ++ dr, s!"\{ init := {ei}, runtime := {er} }")

/-- Format a `Prune.Dropped` with one `private def` per `HFunc`. -/
def emitPruneDroppedDefs (pfx : String) (d : Prune.Dropped) : String × String :=
  if d.init.isEmpty && d.runtime.isEmpty then ("", "{ init := [], runtime := [] }")
  else
    let (di, ei) := emitHFuncListDefs s!"{pfx}_i" d.init
    let (dr, er) := emitHFuncListDefs s!"{pfx}_r" d.runtime
    (di ++ dr, s!"\{ init := {ei}, runtime := {er} }")

/-- Format a `Early.Head.DChanged` with one `private def` per `HFunc`. -/
def emitDChangedDefs (pfx : String) (c : Early.Head.DChanged) : String × String :=
  let (dc, ec) := emitPreChangedDefs s!"{pfx}_c" c.changed
  (dc, s!"\{ changed := {ec}, declsInit := {fmtOpt fmtDecls c.declsInit}, declsRuntime := {fmtOpt fmtDecls c.declsRuntime} }")

/-- Format a `Early.Head.Slot` using a def-emitting formatter. -/
def emitSlotDefs {α : Type} (f : α → String × String) : Early.Head.Slot α → String × String
  | .step x =>
    let (d, e) := f x
    (d, s!"(.step ({e}))")
  | .unread s => ("", s!"(.unread {fmtStr s})")

/-- Format a `Group.Step` with per-`HFunc` `private def`s so giant `-O0` steps never timeout. -/
def emitGroupStepDefs (pfx : String) (st : Group.Step) : String × String :=
  if Group.emptyStep st then ("", fmtGroupStep st)
  else
    emitSlotDefs (fun gc => Id.run do
      let mut defs := ""
      let mut subRefs : List String := []
      for (sub, idx) in gc.steps.zipIdx do
        let (cd, ce) := emitPreChangedDefs s!"{pfx}_s{idx}" sub.changed
        let nm := s!"{pfx}_sub{idx}"
        defs := defs ++ cd ++
          s!"private noncomputable def {nm} : Group.Sub :=\n  \{ kind := {fmtStr sub.kind}, changed := {ce}, facts := {fmtSubFacts sub.facts} }\n\n"
        subRefs := subRefs ++ [nm]
      let (dd, de) := emitPruneDroppedDefs s!"{pfx}_dr" gc.dropped
      defs := defs ++ dd
      (defs, s!"\{ steps := {fmtList id subRefs}, dropped := {de}, added := {fmtCloneAdded gc.added} }")
    ) st

/-- Format a `Pre.Rec` using per-`HFunc` `private def`s. -/
def emitPreRecDefs (r : Pre.Rec) : String × String :=
  let (d1, e1) := emitPreChangedDefs "pre_ff" r.foldFresh
  let (d2, e2) := emitPreChangedDefs "pre_kw" r.keccakWords
  let (d3, e3) := emitPreChangedDefs "pre_pm" r.promoteMallocs
  let (d4, e4) := emitPreChangedDefs "pre_ue" r.unitErasure
  (d1 ++ d2 ++ d3 ++ d4,
   s!"\{ foldFresh := {e1}, keccakWords := {e2}, promoteMallocs := {e3}, unitErasure := {e4} }")

/-- Format a `Mem.Rec` using per-`HFunc` `private def`s. -/
def emitMemRecDefs (m : Mem.Rec) : String × String := Id.run do
  let (d1, e1) := emitPreChangedDefs "mem_es" m.legalizeEdgeSplit
  let (d2, e2) := emitPreChangedDefs "mem_ml" m.memLegalize
  let (d3, e3) := emitPreChangedDefs "mem_cc" m.memCfgCleanup
  let mut defs := d1 ++ d2 ++ d3
  let mut rawRefs : List String := []
  for (st, idx) in m.rawMemoryCleanup.zipIdx do
    let (ds, es) := emitGroupStepDefs s!"mem_raw{idx}" st
    defs := defs ++ ds
    if ds.isEmpty then
      rawRefs := rawRefs ++ [es]
    else
      let nm := s!"mraw_{idx}"
      defs := defs ++ s!"private noncomputable def {nm} : Group.Step :=\n  {es}\n\n"
      rawRefs := rawRefs ++ [nm]
  (defs, s!"\{ legalizeEdgeSplit := {e1}, memLegalize := {e2}, memCfgCleanup := {e3}, rawMemoryCleanup := {fmtList id rawRefs} }")

/-- Format a `Early.Rec` using per-`HFunc` `private def`s for each step in `aggregateCleanup`,
    `evmLegalizeAdce`, and cleanup passes so no single definition is huge during elaboration. -/
def emitEarlyRecDefs (e : Early.Rec) : String × String := Id.run do
  let mut defs := ""
  let mut adceRefs : List String := []
  for (c, idx) in e.evmLegalizeAdce.zipIdx do
    let (dc, ec) := emitPreChangedDefs s!"eadce{idx}" c
    let nm := s!"eadce_{idx}"
    defs := defs ++ dc ++ s!"private noncomputable def {nm} : Pre.Changed :=\n  {ec}\n\n"
    adceRefs := adceRefs ++ [nm]
  let (dcc1, ecc1) := emitPreChangedDefs "ecc1" e.evmLegalizeCfgCleanup
  let (dcc2, ecc2) := emitPreChangedDefs "ecc2" e.postEvmLegalizeCfgCleanup
  defs := defs ++ dcc1 ++ dcc2
  let mut aggRefs : List String := []
  for (st, idx) in e.aggregateCleanup.zipIdx do
    let (ds, es) := emitGroupStepDefs s!"eagg{idx}" st
    defs := defs ++ ds
    if ds.isEmpty then
      aggRefs := aggRefs ++ [es]
    else
      let nm := s!"eagg_{idx}"
      defs := defs ++ s!"private noncomputable def {nm} : Group.Step :=\n  {es}\n\n"
      aggRefs := aggRefs ++ [nm]
  let (dp, ep) := emitPruneDroppedDefs "epvp" e.postValidatePrune
  defs := defs ++ dp
  let expr :=
    s!"\{ evmLegalizeAdce := {fmtList id adceRefs}, evmLegalizeCfgCleanup := {ecc1}, postEvmLegalizeCfgCleanup := {ecc2}, aggregateCleanup := {fmtList id aggRefs}, postValidatePrune := {ep} }"
  (defs, expr)

/-- Format an `Early.Head.Rec` using per-`HFunc` `private def`s. -/
def emitEarlyHeadRecDefs (d : Early.Head.Rec) : String × String :=
  let (d1, e1) := emitSlotDefs (emitPreChangedDefs "hd_ea") d.expandAbi
  let (d2, e2) := emitSlotDefs (emitPruneDroppedDefs "hd_pf") d.pruneFuncs
  let (d3, e3) := emitSlotDefs (emitDChangedDefs "hd_el") d.evmLegalize
  (d1 ++ d2 ++ d3, s!"\{ expandAbi := {e1}, pruneFuncs := {e2}, evmLegalize := {e3} }")

/-- Format an `Early.Front.Rec` using per-`HFunc` `private def`s. -/
def emitEarlyFrontRecDefs (f : Early.Front.Rec) : String × String := Id.run do
  let mut defs := ""
  let mut crRefs : List String := []
  for (st, idx) in f.constref.zipIdx do
    let (ds, es) := emitGroupStepDefs s!"fcr{idx}" st
    defs := defs ++ ds
    if ds.isEmpty then
      crRefs := crRefs ++ [es]
    else
      let nm := s!"fcr_{idx}"
      defs := defs ++ s!"private noncomputable def {nm} : Group.Step :=\n  {es}\n\n"
      crRefs := crRefs ++ [nm]
  let (d1, e1) := emitSlotDefs (emitDChangedDefs "fr_cd") f.constData
  let (d2, e2) := emitSlotDefs (emitPreChangedDefs "fr_oc") f.objectCombine
  let (d3, e3) := emitSlotDefs (emitPreChangedDefs "fr_op") f.objOutParam
  let (d4, e4) := emitSlotDefs (emitPreChangedDefs "fr_ba") f.objByvalAbi
  let (d5, e5) := emitSlotDefs (emitPreChangedDefs "fr_ae") f.objAbiElide
  let (d6, e6) := emitSlotDefs (emitPreChangedDefs "fr_ls") f.objLoadStore
  let (d7, e7) := emitSlotDefs (emitDChangedDefs "fr_ol") f.objLower
  defs := defs ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7
  (defs,
   s!"\{ constref := {fmtList id crRefs}, constData := {e1}, objectCombine := {e2}, objOutParam := {e3}, objByvalAbi := {e4}, objAbiElide := {e5}, objLoadStore := {e6}, objLower := {e7} }")

/-! ## File emission helper -/

def writeOut (dir file content : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/{file}" content

/-! ## Mode 1: `slice3f` whole-contract instance -/

/-- Summary of generated `slice3f` modules and handover metadata, reused by `runSlice3g`. -/
structure Slice3fMeta where
  s : Sidecar
  initBin : ByteArray
  runtimeBin : ByteArray
  h : H.Object
  front : Early.Front.Rec
  head : Early.Head.Rec
  early : Early.Rec
  mem : Mem.Rec
  pre : Pre.Rec
  before : H.Object
  ir : Select.Handover
  tailK : Nat
  useEntry : Bool := false
  layer0Mods : List (String × List String)
  layer1LightMods : List (String × List String)
  layer1HeavyMods : List (String × List String)
  refinesDeps : List String

/-- Combine per-index `Group.checkPassIndices` theorems via `Group.checkPassIndices_cons`. -/
def combineGroupHeavy (pfx : String) : List Nat → String
  | [] => "rfl"
  | [i] => s!"{pfx}_{i}"
  | i :: rest => s!"(Group.checkPassIndices_cons {pfx}_{i} {combineGroupHeavy pfx rest})"

/-- Strip Euler-tour fields from a `DomTree` for compact kernel witness emission (~60 KB vs ~170 KB). -/
def stripEuler (T : Steps.DomTree) : Steps.DomTree :=
  { T with tin := .empty, tout := .empty, atTime := .empty, euler := [], eulerLen := 0 }

/-- Format an `Option` compactly for witness tries. -/
def fmtOptCompact (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"(some {f a})"

/-- Format a `Steps.NatMap` as a direct `.node`/`.empty` trie expression. -/
def fmtNatMapCompact (f : α → String) : Steps.NatMap α → String
  | .empty => ".empty"
  | .node v c0 c1 c2 c3 =>
    s!"(.node {fmtOptCompact f v} {fmtNatMapCompact f c0} {fmtNatMapCompact f c1} {fmtNatMapCompact f c2} {fmtNatMapCompact f c3})"

/-- Format a stripped `Steps.DomTree` (no Euler tour) for fast kernel `hPreWith` validation. -/
def fmtDomTreeCompact (T : Steps.DomTree) : String :=
  let T := stripEuler T
  s!"\{ idom := {fmtNatMapCompact (fun n => s!"{n}") T.idom}, reach := {fmtNatMapCompact (fun _ => "()") T.reach}, size := {T.size}, post := {fmtNatMapCompact (fun n => s!"{n}") T.post}, tin := .empty, tout := .empty, atTime := .empty, euler := [], eulerLen := 0 }"

/-- Simulate `AdceNorm.go` offline to collect the stripped `DomTree` for each `deadStep?` round. -/
def collectAdceNormDomsAux (f' : HFunc) : Nat → HFunc → List Steps.DomTree → List Steps.DomTree
  | 0, _, acc => acc.reverse
  | n + 1, g, acc =>
    match Cfg.AdceNorm.collapseStep? g f' with
    | some c => collectAdceNormDomsAux f' n c acc
    | none =>
      match Cfg.AdceNorm.deadStep? g f' with
      | some d => collectAdceNormDomsAux f' n d (stripEuler g.dom :: acc)
      | none => acc.reverse

/-- Collect witness `DomTree`s for `AdceNorm.checkFuncWithDom` on functions with `≥ 25` blocks. -/
def collectAdceNormDoms (f f' : HFunc) : List Steps.DomTree :=
  if f.blocks.length < 12 then []
  else collectAdceNormDomsAux f' (2 * f.blocks.length + 3) f []

/-- Format a `Cfg.RangeH.Hint` compactly. -/
def fmtRangeHint (R : Cfg.RangeH.Hint) : String :=
  fmtList (fun (b, ivs) =>
    s!"({b}, {fmtList (fun (v, i) => s!"({v}, \{ lo := {i.lo}, hi := {i.hi} })") ivs})") R

/-- Format a `Group.FuncWitness` compactly for light-tier `MemWit_*` / `EarlyWit_*` modules. -/
def fmtFuncWitness : Group.FuncWitness → String
  | .same => "Group.FuncWitness.same"
  | .adceNorm => "Group.FuncWitness.adceNorm"
  | .merge => "Group.FuncWitness.merge"
  | .trivPhi => "Group.FuncWitness.trivPhi"
  | .gepFold => "Group.FuncWitness.gepFold"
  | .branchPrunePure => "Group.FuncWitness.branchPrunePure"
  | .scalarCanon => "Group.FuncWitness.scalarCanon"
  | .loadStore => "Group.FuncWitness.loadStore"
  | .castAlias => "Group.FuncWitness.castAlias"
  | .aggAlias L => s!"(Group.FuncWitness.aggAlias {fmtList (fmtPair toString fmtOp) L})"
  | .aggSplit => "Group.FuncWitness.aggSplit"
  | .aggComb => "Group.FuncWitness.aggComb"
  | .kbDemand => "Group.FuncWitness.kbDemand"
  | .kbAlias code R RW L =>
    s!"(Group.FuncWitness.kbAlias {code} {fmtRangeHint R} {fmtRangeHint RW} {fmtList (fmtPair toString fmtOp) L})"
  | .sccpAlias useIntCls L =>
    s!"(Group.FuncWitness.sccpAlias {useIntCls} {fmtList (fmtPair toString fmtOp) L})"
  | .rangeR L R RW =>
    s!"(Group.FuncWitness.rangeR {fmtList (fmtPair toString fmtOp) L} {fmtRangeHint R} {fmtRangeHint RW})"
  | .rangeZ L RI RW RZ =>
    s!"(Group.FuncWitness.rangeZ {fmtList (fmtPair toString fmtOp) L} {fmtRangeHint RI} {fmtRangeHint RW} {fmtRangeHint RZ})"
  | .gvn L Φ =>
    s!"(Group.FuncWitness.gvn {fmtList (fmtPair toString fmtOp) L} {fmtList (fmtPair toString fmtHInst) Φ})"
  | .adceNormW doms =>
    s!"(Group.FuncWitness.adceNormW {fmtList fmtDomTreeCompact doms})"
  | .loadStoreW RM RS R doms3 =>
    s!"(Group.FuncWitness.loadStoreW {fmtList (fmtPair rep (fmtList rep)) RM} {fmtList (fmtPair rep (fmtList rep)) RS} {fmtObjLsEntry R} {fmtList fmtDomTreeCompact doms3})"
  | .aggAliasW dom L =>
    s!"(Group.FuncWitness.aggAliasW {fmtDomTreeCompact dom} {fmtList (fmtPair toString fmtOp) L})"
  | .kbAliasW code dom R RW L =>
    s!"(Group.FuncWitness.kbAliasW {code} {fmtDomTreeCompact dom} {fmtRangeHint R} {fmtRangeHint RW} {fmtList (fmtPair toString fmtOp) L})"
  | .sccpAliasW dom useIntCls L =>
    s!"(Group.FuncWitness.sccpAliasW {fmtDomTreeCompact dom} {useIntCls} {fmtList (fmtPair toString fmtOp) L})"
  | .rangeRW dom L R RW =>
    s!"(Group.FuncWitness.rangeRW {fmtDomTreeCompact dom} {fmtList (fmtPair toString fmtOp) L} {fmtRangeHint R} {fmtRangeHint RW})"
  | .rangeZW dom L RI RW RZ =>
    s!"(Group.FuncWitness.rangeZW {fmtDomTreeCompact dom} {fmtList (fmtPair toString fmtOp) L} {fmtRangeHint RI} {fmtRangeHint RW} {fmtRangeHint RZ})"
  | .gvnPrune L L2s =>
    s!"(Group.FuncWitness.gvnPrune {fmtList (fmtPair toString fmtOp) L} {fmtList (fmtList (fmtPair toString fmtOp)) L2s})"
  | .scalarCanonW dom =>
    s!"(Group.FuncWitness.scalarCanonW {fmtDomTreeCompact dom})"

/-- Offline per-function witness planner for `Group.checkStepWitness`. -/
def planGroupFuncWitness (allowCode : Bool) (structs : List (String × List Ty)) (globals : List HGlobal)
    (syms : List String) (subKind : String) (records : List (String × Cfg.RangeH.Hint))
    (f f' : HFunc) : Option Group.FuncWitness :=
  if f' == f then some .same
  else
    let big := f.blocks.length ≥ 12
    let recHint := (records.lookup f.name).getD []
    let mkKb (code : Bool) (R RW : Cfg.RangeH.Hint) (L : List (Nat × Operand)) : Group.FuncWitness :=
      if big then .kbAliasW code (stripEuler f.dom) R RW L else .kbAlias code R RW L
    let mkRangeR (L : List (Nat × Operand)) (R RW : Cfg.RangeH.Hint) : Group.FuncWitness :=
      if big then .rangeRW (stripEuler f.dom) L R RW else .rangeR L R RW
    let mkRangeZ (L : List (Nat × Operand)) (RI RW RZ : Cfg.RangeH.Hint) : Group.FuncWitness :=
      if big then .rangeZW (stripEuler f.dom) L RI RW RZ else .rangeZ L RI RW RZ
    let tryKbWith (code : Bool) (rh : Cfg.RangeH.Hint) : Option Group.FuncWitness :=
      let sm := if code then Cfg.RangeH.codeStepM else Cfg.RangeH.stepFactsM
      let T : Cfg.RangeH.Transfer := if code then .code else .int
      let L0 := KbAlias.aliasesM sm f [] f'
      if KbAlias.checkWitness code structs globals f f' [] [] L0 then some (mkKb code [] [] L0)
      else
        let S := Cfg.DomScope.of f
        let pre := Cfg.RangeH.hintPreWith f f.blockMap S.dom.reach
        let R := Cfg.RangeH.deriveHintTM sm T f pre rh
        let L := KbAlias.aliasesM sm f R f'
        if KbAlias.checkWitness code structs globals f f' R [] L then some (mkKb code R [] L)
        else
          let RW := Cfg.RangeH.wordHintWith f pre rh
          if KbAlias.checkWitness code structs globals f f' R RW L then some (mkKb code R RW L)
          else none
    let tryRange : Option Group.FuncWitness :=
      match BranchPrune.decideOf f f' with
      | none => none
      | some L =>
        if BranchPrune.checkWitnessR structs globals f f' L [] [] then some (mkRangeR L [] [])
        else
          let S := Cfg.DomScope.of f
          let pre := Cfg.RangeH.hintPreWith f f.blockMap S.dom.reach
          let R := Cfg.RangeH.deriveHintTM Cfg.RangeH.stepFactsM .int f pre recHint
          if BranchPrune.checkWitnessR structs globals f f' L R [] then some (mkRangeR L R [])
          else
            let RW := Cfg.RangeH.wordHintWith f pre recHint
            if BranchPrune.checkWitnessR structs globals f f' L R RW then some (mkRangeR L R RW)
            else
              let tys := f.tyMap
              let T : Cfg.RangeH.Transfer := ⟨Cae.zextStep tys, fun _ => []⟩
              let RI := Cfg.RangeH.deriveHintTM (Cae.zextStepM tys) T f pre recHint
              if BranchPrune.checkWitnessZ structs globals f f' L RI RW [] then some (mkRangeZ L RI RW [])
              else
                let RZ := Cae.zHintWith f tys pre
                if BranchPrune.checkWitnessZ structs globals f f' L RI RW RZ then some (mkRangeZ L RI RW RZ)
                else none
    let tryAdce : Option Group.FuncWitness :=
      if Cfg.AdceNorm.checkFunc structs globals f f' then
        let doms := collectAdceNormDoms f f'
        some (if doms.isEmpty then .adceNorm else .adceNormW doms)
      else none
    let tryAggAlias : Option Group.FuncWitness :=
      if AggAlias.checkFunc structs globals f f' then
        let L := AggAlias.aliases f f'
        some (if big then .aggAliasW (stripEuler f.dom) L else .aggAlias L)
      else none
    match subKind with
    | "known_bits_simplify" =>
      if KbDemand.checkFunc structs globals f f' then some .kbDemand
      else
        tryKbWith false [] <|> tryKbWith false recHint <|>
          (if allowCode then tryKbWith true [] <|> tryKbWith true recHint else none)
    | "sccp_fold" =>
      if GepFold.checkFunc structs f f' then some .gepFold
      else
        let f₁ := if SccpLoad.hasConstLoad f then SccpLoad.rewriteLoads structs globals f f' else f
        let L := SccpAlias.aliasesOf f₁ f'
        if SccpAlias.checkWitness structs globals f f' false L then
          some (if big then .sccpAliasW (stripEuler f.dom) false L else .sccpAlias false L)
        else if SccpAlias.checkWitness structs globals f f' true L then
          some (if big then .sccpAliasW (stripEuler f.dom) true L else .sccpAlias true L)
        else none
    | "sccp_prune" =>
      if BranchPrune.checkFuncPure structs globals f f' then some .branchPrunePure else none
    | "range_branch_simplify" => tryRange
    | "gvn_prune" =>
      let gp? := match GvnPrune.planWitnessPure f f' with
        | some (L, L2s) =>
          if GvnPrune.checkWitnessPure structs globals f f' L L2s then some (.gvnPrune L L2s) else none
        | none => none
      gp? <|> tryRange
    | "gvn_rewrite" =>
      let (L, Φ) := Gvn.planWitness f f'
      if Gvn.checkWitnessPure structs globals syms f f' L Φ then some (.gvn L Φ) else none
    | "aggregate_combine" =>
      tryAggAlias <|>
      (if AggSplit.checkFunc structs globals f f' then some .aggSplit
       else if AggComb.checkFunc structs globals f f' then some .aggComb
       else none)
    | "aggregate_scalarize" =>
      tryAggAlias <|>
      (if AggSplit.checkFunc structs globals f f' then some .aggSplit
       else if AggComb.checkFunc structs globals f f' then some .aggComb
       else tryAdce)
    | "scalar_canonicalize" =>
      if ScalarCanon.checkFunc structs globals f f' then
        some (if big then .scalarCanonW (stripEuler f.dom) else .scalarCanon)
      else if CastAlias.checkFunc structs globals f f' then some .castAlias
      else none
    | "load_store" =>
      let (RM, RS, R, f₃) := LoadStore.planWitness structs f f'
      let doms3 := collectAdceNormDoms f₃ f'
      if LoadStore.checkWitness structs globals f f' RM RS R doms3 then
        some (.loadStoreW RM RS R doms3)
      else if LoadStore.checkFunc structs globals f f' then some .loadStore
      else tryAdce
    | "adce" | "mem_adce" => tryAdce
    | "cfg_cleanup" | "mem_cfg_cleanup" =>
      if Cfg.checkMergeH f f' then some .merge
      else if TrivPhi.checkFunc structs globals f f' then some .trivPhi
      else none
    | "cast_alias" =>
      if CastAlias.checkFunc structs globals f f' then some .castAlias else none
    | _ => none

/-- Plan lightweight per-sub-step `Group.FuncWitness` lists for a single `Group.Step` ending at `h`,
    verified against `Group.checkStepWitness`. Returns `none` if any sub-step needs a heavy checker. -/
def planGroupStepWitness (h : H.Object) (c : Group.Step) :
    Option (List (List Group.FuncWitness × List Group.FuncWitness)) := do
  match c with
  | .unread _ => none
  | .step st =>
    if !st.added.isEmpty || !st.dropped.isEmpty then none
    else
      let mut curH := h
      let mut accRev : List (List Group.FuncWitness × List Group.FuncWitness) := []
      for s in st.steps.reverse do
        let recI := RangeRecord.recordsOf s.facts.init
        let recR := RangeRecord.recordsOf s.facts.runtime
        let mut wI : List Group.FuncWitness := []
        for f in s.changed.init do
          let f' ← curH.init.module.func? f.name
          let w ← planGroupFuncWitness true curH.init.module.structs curH.init.module.globals
            curH.init.declared s.kind recI f f'
          wI := wI ++ [w]
        let mut wR : List Group.FuncWitness := []
        for f in s.changed.runtime do
          let f' ← curH.runtime.module.func? f.name
          let w ← planGroupFuncWitness false curH.runtime.module.structs curH.runtime.module.globals
            curH.runtime.declared s.kind recR f f'
          wR := wR ++ [w]
        accRev := (wI, wR) :: accRev
        curH := s.changed.before curH
      let ws := accRev
      if Group.checkStepWitness h c ws then some ws else none

/-- Build a `Group.AllStepRefines` proof chain from per-step proof terms. -/
def buildAllStepRefines : List String → String
  | [] => "(Group.AllStepRefines.nil _ _ _ _)"
  | t :: rest => s!"(Group.AllStepRefines.cons {t} {buildAllStepRefines rest})"

def runSlice3fWithMeta (sidecarPath initBinPath runtimeBinPath outDir modPrefix name : String) (nsOverride : Option String := none) : IO Slice3fMeta := do
  let text ← IO.FS.readFile sidecarPath
  let .ok (s, h, rr, ri) := slice1FixtureOf text
    | throw (IO.userError s!"slice1FixtureOf failed on {sidecarPath}")
  let initBin ←
    if initBinPath == "-" then pure (s.code "init")
    else
      let initHex ← IO.FS.readFile initBinPath
      match Parse.hexBytes initHex.trimAscii.toString with
      | .ok b => pure b
      | .error _ => throw (IO.userError s!"cannot parse {initBinPath}")
  let runtimeBin ←
    if runtimeBinPath == "-" then pure (s.code "runtime")
    else
      let runtimeHex ← IO.FS.readFile runtimeBinPath
      match Parse.hexBytes runtimeHex.trimAscii.toString with
      | .ok b => pure b
      | .error _ => throw (IO.userError s!"cannot parse {runtimeBinPath}")
  let .ok (front, head, early, mem, pre, before, _) := S13.objectsOf text
    | throw (IO.userError s!"S13.objectsOf failed on {sidecarPath}")
  let .ok ir := Select.moduleOf text
    | throw (IO.userError s!"Select.moduleOf failed on {sidecarPath}")
  let planRuntime : SpillPlan := s.spillPlan "runtime"
  let planInit : SpillPlan := s.spillPlan "init"
  let plan : String → SpillPlan := fun sec =>
    if sec == "runtime" then planRuntime else if sec == "init" then planInit else []
  -- Pre-flight check in compiled mode
  let useEntry := !s.validate
  unless !useEntry || s.validateEntry do throw (IO.userError "pre-flight failed: Sidecar.validateEntry")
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

  let ns := nsOverride.getD s!"Fe.Generated.{name}"
  let imp (m : String) := s!"import {modPrefix}.{m}"

  -- Layer 0: Bin.lean (~0.80 GB)
  let (initDefs, initExpr) := emitByteArrayDefs "initBin" initBin
  let (rtDefs, rtExpr) := emitByteArrayDefs "runtimeBin" runtimeBin
  writeOut outDir "Bin.lean" <|
    s!"namespace {ns}\n\n" ++
    initDefs ++ rtDefs ++
    s!"noncomputable def initBin : ByteArray :=\n  {initExpr}\n\n" ++
    s!"noncomputable def runtimeBin : ByteArray :=\n  {rtExpr}\n\n" ++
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
  let (rrDefs, rrExpr) := emitRecordDefs "rr" rr
  let (riDefs, riExpr) := emitRecordDefs "ri" ri
  writeOut outDir "Slice1H.lean" <|
    "import Fe.Sonatina.Stage3.Place.SidecarCheck\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    hInitDefs ++ hRtDefs ++
    s!"noncomputable def h : H.Object :=\n  \{ init := \{ entry := {fmtStr h.init.entry}, symbols := {fmtList rep h.init.symbols}, module := {hInitExpr} }, runtime := \{ entry := {fmtStr h.runtime.entry}, symbols := {fmtList rep h.runtime.symbols}, module := {hRtExpr} } }\n\n" ++
    rrDefs ++
    s!"noncomputable def rr : Record :=\n  {rrExpr}\n\n" ++
    riDefs ++
    s!"noncomputable def ri : Record :=\n  {riExpr}\n\n" ++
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
  let (preDefs, preExpr) := emitPreRecDefs pre
  writeOut outDir "PipeBefore.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    bInitDefs ++ bRtDefs ++ preDefs ++
    s!"noncomputable def before : H.Object :=\n  \{ init := \{ entry := {fmtStr before.init.entry}, symbols := {fmtList rep before.init.symbols}, module := {bInitExpr} }, runtime := \{ entry := {fmtStr before.runtime.entry}, symbols := {fmtList rep before.runtime.symbols}, module := {bRtExpr} } }\n\n" ++
    s!"noncomputable def pre : Pre.Rec :=\n  {preExpr}\n\n" ++
    s!"end {ns}\n"
  let (memDefs, memExpr) := emitMemRecDefs mem
  writeOut outDir "PipeMem.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    memDefs ++
    s!"noncomputable def mem : Mem.Rec :=\n  {memExpr}\n\n" ++
    s!"end {ns}\n"
  let (earlyDefs, earlyExpr) := emitEarlyRecDefs early
  writeOut outDir "PipeEarly.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    earlyDefs ++
    s!"noncomputable def early : Early.Rec :=\n  {earlyExpr}\n\n" ++
    s!"end {ns}\n"
  let (headDefs, headExpr) := emitEarlyHeadRecDefs head
  writeOut outDir "PipeHead.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    headDefs ++
    s!"noncomputable def head : Early.Head.Rec :=\n  {headExpr}\n\n" ++
    s!"end {ns}\n"
  let (frontDefs, frontExpr) := emitEarlyFrontRecDefs front
  writeOut outDir "PipeFront.lean" <|
    "import Fe.Sonatina.Stage3.Steps.PipeData\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    frontDefs ++
    s!"noncomputable def front : Early.Front.Rec :=\n  {frontExpr}\n\n" ++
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

  -- Helper: partition indices `[0, n)` by per-index weight into contiguous `(lo, hi)` ranges
  let partitionByWeight (weights : Array Nat) (budget : Nat) : List (Nat × Nat) := Id.run do
    if weights.isEmpty then return []
    let mut ranges : List (Nat × Nat) := []
    let mut start : Nat := 0
    let mut curW : Nat := 0
    for (w, i) in weights.toList.zipIdx do
      if i > start && curW + w > budget then
        ranges := ranges ++ [(start, i)]
        start := i
        curW := w
      else
        curW := curW + w
    ranges := ranges ++ [(start, weights.size)]
    return ranges

  let fmtRanges (rs : List (Nat × Nat)) : String :=
    "[" ++ String.intercalate ", " (rs.map fun (a, b) => s!"({a}, {b})") ++ "]"

  let mkRcases (n : Nat) : String :=
    String.intercalate " | " (List.replicate n "rfl")

  -- Layer 1: CheckSpills (split per section & function range when total blocks >= 30)
  let csEntries := Check.entries s
  let mut csTotalBlks : Nat := 0
  let mut csEntryPlans : List (Nat × String × String × List (Nat × Nat)) := []
  for ((secNm, entFn), ei) in csEntries.zipIdx do
    let lowFuncs := match (s.section? secNm).bind (·.lowering) with
      | some low => low.funcs
      | none => []
    let mach? := (s.section? secNm).bind (·.lowering) |>.map (·.machine)
    let weights : Array Nat := lowFuncs.toArray.map fun fh =>
      let bcnt := match mach?.bind (·.func? fh.name) with
        | some fn => fn.blocks.length
        | none => 1
      Nat.max 1 bcnt
    let secBlks := weights.foldl (· + ·) 0
    csTotalBlks := csTotalBlks + secBlks
    let rs := partitionByWeight weights 50
    csEntryPlans := csEntryPlans ++ [(ei, secNm, entFn, rs)]
  let csTotalChunks := csEntryPlans.foldl (fun acc (_, _, _, rs) => acc + rs.length) 0
  let mut csSubMods : List (String × List String) := []
  let mut csDeps : List String := ["Slice1Data"]
  if csTotalBlks ≥ 400 && csTotalChunks ≥ 2 && !csEntries.isEmpty &&
      csEntryPlans.all (fun (_, _, _, rs) => !rs.isEmpty) then
    let mut hdrThms :=
      s!"theorem check_spills_entries : Fe.Sonatina.Check.entries s = {fmtList (fun (a, b) => s!"({fmtStr a}, {fmtStr b})") csEntries} := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem check_spills_secs : ((s.section? \"init\").isSome && (s.section? \"runtime\").isSome && ((Fe.Sonatina.Check.entries s).lookup \"init\").isSome && ((Fe.Sonatina.Check.entries s).lookup \"runtime\").isSome) = true := by\n" ++
      "  decide +kernel\n\n"
    let mut subImps : List String := [imp "CheckSpills_H"]
    csSubMods := csSubMods ++ [("CheckSpills_H", ["Slice1Data"])]
    csDeps := ["CheckSpills_H"]
    let mut body :=
      "theorem check_spills : Fe.Sonatina.Check.checkWith plan s = true := by\n" ++
      "  refine Fe.Sonatina.Check.checkWith_of_entries check_spills_secs fun p hp => ?_\n" ++
      "  rw [check_spills_entries] at hp\n" ++
      "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n" ++
      s!"  rcases hp with {mkRcases csEntryPlans.length}\n"
    for (ei, secNm, entFn, rs) in csEntryPlans do
      hdrThms := hdrThms ++
        s!"theorem check_spills_hdr_{ei} : Fe.Sonatina.Check.checkEntryHeader s {fmtStr secNm} {fmtStr entFn} = true := by\n" ++
        "  decide +kernel\n\n" ++
        s!"theorem check_spills_cov_{ei} : Fe.Sonatina.Check.checkEntryCovers s {fmtStr secNm} {fmtRanges rs} = true := by\n" ++
        "  decide +kernel\n\n"
      body := body ++
        s!"  · refine Fe.Sonatina.Check.checkEntry_of_ranges check_spills_hdr_{ei} check_spills_cov_{ei} fun r hr => ?_\n" ++
        "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr\n" ++
        s!"    rcases hr with {mkRcases rs.length}\n"
      for ((lo, hi), ci) in rs.zipIdx do
        let cMod := s!"CheckSpills_E{ei}_C{ci}"
        subImps := subImps ++ [imp cMod]
        csSubMods := csSubMods ++ [(cMod, ["Slice1Data"])]
        csDeps := csDeps ++ [cMod]
        writeOut outDir s!"{cMod}.lean" <|
          "import Fe.Sonatina.Check\n" ++
          s!"{imp "Slice1Data"}\n\n" ++
          s!"namespace {ns}\n\n" ++
          s!"theorem check_spills_e{ei}_c{ci} : Fe.Sonatina.Check.checkEntryRange s plan {fmtStr secNm} {fmtStr entFn} {lo} {hi} = true := by\n" ++
          "  decide +kernel\n\n" ++
          s!"end {ns}\n"
        body := body ++ s!"    · exact check_spills_e{ei}_c{ci}\n"
    writeOut outDir "CheckSpills_H.lean" <|
      "import Fe.Sonatina.Check\n" ++
      s!"{imp "Slice1Data"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      hdrThms ++
      s!"end {ns}\n"
    writeOut outDir "CheckSpills.lean" <|
      "import Fe.Sonatina.Check\n" ++
      String.intercalate "\n" subImps ++ "\n\n" ++
      s!"namespace {ns}\n\n" ++
      body ++ "\n" ++
      s!"end {ns}\n"
  else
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
  let viThm :=
    if useEntry then
      "theorem validate_init : s.validateSecEntry \"init\" = true := by\n"
    else
      "theorem validate_init : Steps.validate (s.symbolsOf \"init\") (s.stepsOf \"init\") (s.machineOf \"init\") = true := by\n"
  writeOut outDir "ValidateInit.lean" <|
    "import Fe.Sonatina.Steps.ValidateCheck\n" ++
    s!"{imp "Slice1Data"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina\n\n" ++
    viThm ++
    "  decide +kernel\n\n" ++
    s!"end {ns}\n"

  -- Layer 1: ValidateRuntime (split across pass ranges when total runtime pass blocks >= 60)
  let rtSteps := s.stepsOf "runtime"
  let rtPassWeights : Array Nat := rtSteps.passes.toArray.map fun p =>
    let w := p.steps.foldl (fun acc st => acc + st.funcs.foldl (fun a fs => a + fs.out.func.blocks.length) 0) 0
    Nat.max 1 w
  let rtTotalW := rtPassWeights.foldl (· + ·) 0
  let rtRanges := partitionByWeight rtPassWeights (Nat.max 400 ((rtTotalW + 2) / 3))
  let mut vrSubMods : List (String × List String) := []
  let mut vrDeps : List String := ["Slice1Data"]
  let rtEntryOpt := s.entryOf "runtime"
  let useEntryRt := useEntry && rtEntryOpt.isSome
  if rtTotalW ≥ 1500 && rtRanges.length ≥ 2 then
    vrSubMods := vrSubMods ++ [("ValidateRuntime_H", ["Slice1Data"])]
    vrDeps := ["ValidateRuntime_H"]
    let mut vrImps : List String := [imp "ValidateRuntime_H"]
    let rtEntryStr := fmtStr (rtEntryOpt.getD "")
    let hdrAllowed := if useEntryRt then "Steps.StepKind.provedWithConstCallArgs" else "Steps.StepKind.proved"
    let entryThm :=
      if useEntryRt then
        s!"theorem validate_rt_entry : s.entryOf \"runtime\" = some {rtEntryStr} := by\n  decide +kernel\n\n"
      else ""
    writeOut outDir "ValidateRuntime_H.lean" <|
      "import Fe.Sonatina.Steps.ValidateCheck\n" ++
      s!"{imp "Slice1Data"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina\n\n" ++
      entryThm ++
      s!"theorem validate_rt_hdr : Steps.validateHeader {hdrAllowed} (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\") = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"theorem validate_rt_cov : Steps.validatePassesCover (s.stepsOf \"runtime\") {fmtRanges rtRanges} = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
    let mut vrBody :=
      if useEntryRt then
        "theorem validate_runtime : s.validateSecEntry \"runtime\" = true := by\n" ++
        "  rw [Sidecar.validateSecEntry, validate_rt_entry]\n" ++
        "  refine Steps.validateRoot_of_ranges validate_rt_hdr validate_rt_cov fun r hr => ?_\n" ++
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr\n" ++
        s!"  rcases hr with {mkRcases rtRanges.length}\n"
      else if useEntry then
        "theorem validate_runtime : s.validateSecEntry \"runtime\" = true := by\n" ++
        "  decide +kernel\n"
      else
        "theorem validate_runtime : Steps.validate (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\") = true := by\n" ++
        "  refine Steps.validate_of_ranges validate_rt_hdr validate_rt_cov fun r hr => ?_\n" ++
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr\n" ++
        s!"  rcases hr with {mkRcases rtRanges.length}\n"
    for ((lo, hi), ci) in rtRanges.zipIdx do
      let cMod := s!"ValidateRuntime_C{ci}"
      vrImps := vrImps ++ [imp cMod]
      vrSubMods := vrSubMods ++ [(cMod, ["Slice1Data"])]
      vrDeps := vrDeps ++ [cMod]
      let cThm :=
        if useEntryRt then
          s!"theorem validate_rt_c{ci} : Steps.validatePassRangeRoot [{rtEntryStr}] (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\").structs {lo} {hi} = true := by\n"
        else
          s!"theorem validate_rt_c{ci} : Steps.validatePassRange (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\").structs {lo} {hi} = true := by\n"
      writeOut outDir s!"{cMod}.lean" <|
        "import Fe.Sonatina.Steps.ValidateCheck\n" ++
        s!"{imp "Slice1Data"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina\n\n" ++
        cThm ++
        "  decide +kernel\n\n" ++
        s!"end {ns}\n"
      if useEntryRt || !useEntry then
        vrBody := vrBody ++ s!"  · exact validate_rt_c{ci}\n"
    writeOut outDir "ValidateRuntime.lean" <|
      "import Fe.Sonatina.Steps.ValidateCheck\n" ++
      String.intercalate "\n" vrImps ++ "\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina\n\n" ++
      vrBody ++ "\n" ++
      s!"end {ns}\n"
  else
    let vrThm :=
      if useEntry then
        "theorem validate_runtime : s.validateSecEntry \"runtime\" = true := by\n"
      else
        "theorem validate_runtime : Steps.validate (s.symbolsOf \"runtime\") (s.stepsOf \"runtime\") (s.machineOf \"runtime\") = true := by\n"
    writeOut outDir "ValidateRuntime.lean" <|
      "import Fe.Sonatina.Steps.ValidateCheck\n" ++
      s!"{imp "Slice1Data"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina\n\n" ++
      vrThm ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"

  -- Layer 1: S13..Select checks (~0.85 GB each via lightweight *Check + GroupCheck modules!)
  let fmtNatList (xs : List Nat) : String :=
    "[" ++ String.intercalate ", " (xs.map toString) ++ "]"
  let splitGroupWit (cs : List Group.Step) (pureChk : Nat → H.Object → Group.Step → Bool) (hAfter : H.Object) :
      List Nat × List (Nat × List (List Group.FuncWitness × List Group.FuncWitness)) × List Nat := Id.run do
    let active := (cs.zipIdx).filterMap fun (c, i) => if Group.emptyStep c then none else some i
    let mut pureIdxs : List Nat := []
    let mut witIdxs : List (Nat × List (List Group.FuncWitness × List Group.FuncWitness)) := []
    let mut heavyIdxs : List Nat := []
    for i in active do
      let hStep := Group.stepBefore cs i hAfter
      let step := Group.stepAt cs i
      let preferWit : Bool := match step with
        | .step st => st.steps.any fun sub =>
            (sub.kind == "load_store" || sub.kind == "scalar_canonicalize" ||
              sub.kind == "adce" || sub.kind == "mem_adce" ||
              sub.kind == "aggregate_combine" || sub.kind == "aggregate_scalarize") &&
            (sub.changed.init.any (·.blocks.length ≥ 25) || sub.changed.runtime.any (·.blocks.length ≥ 25))
        | .unread _ => false
      if preferWit then
        match planGroupStepWitness hStep step with
        | some ws => witIdxs := witIdxs ++ [(i, ws)]
        | none =>
          if pureChk i hStep step then pureIdxs := pureIdxs ++ [i]
          else heavyIdxs := heavyIdxs ++ [i]
      else if pureChk i hStep step then
        pureIdxs := pureIdxs ++ [i]
      else
        match planGroupStepWitness hStep step with
        | some ws => witIdxs := witIdxs ++ [(i, ws)]
        | none => heavyIdxs := heavyIdxs ++ [i]
    return (pureIdxs, witIdxs, heavyIdxs)
  let splitGroup (cs : List Group.Step) (pureChk : Nat → H.Object → Group.Step → Bool) (hAfter : H.Object) :
      List Nat × List Nat :=
    let active := (cs.zipIdx).filterMap fun (c, i) => if Group.emptyStep c then none else some i
    let pureIdxs := active.filter fun i => pureChk i (Group.stepBefore cs i hAfter) (Group.stepAt cs i)
    let heavyIdxs := active.filter fun i => !(pureChk i (Group.stepBefore cs i hAfter) (Group.stepAt cs i))
    (pureIdxs, heavyIdxs)
  let hAfterMem := pre.before before
  let hAfterEarly := early.postValidatePrune.before (mem.before hAfterMem)
  let hAfterFront := Early.Front.constrefAfter front (head.before (early.before (mem.before hAfterMem)))
  let isV17Raw := mem.rawMemoryCleanup.length == 23
  let rawLen : Nat := if isV17Raw then 23 else 22
  let rawPureFn := if isV17Raw then Group.pureRawCheckAtV17 else Group.pureRawCheckAt
  let rawPureFnName := if isV17Raw then "Group.pureRawCheckAtV17" else "Group.pureRawCheckAt"
  let rawPassesName := if isV17Raw then "Group.rawPassesV17" else "Group.rawPasses"
  let rawStepRefName := if isV17Raw then "Group.stepRefines_of_pureRawV17" else "Group.stepRefines_of_pureRaw"
  let memCoreName := if isV17Raw then "Mem.check_of_checkCoreV17" else "Mem.check_of_checkCore"
  let (rawPure, rawWit, rawHeavy) := splitGroupWit mem.rawMemoryCleanup rawPureFn hAfterMem
  let (aggPure, aggWit, aggHeavy) := splitGroupWit early.aggregateCleanup Group.pureAggregateCheckAt hAfterEarly
  let (crPure, crHeavy) := splitGroup front.constref Group.pureConstrefCheckAt hAfterFront
  let emptyRaw := rawPure.isEmpty && rawWit.isEmpty && rawHeavy.isEmpty && mem.rawMemoryCleanup.length == rawLen
  let emptyAgg := aggPure.isEmpty && aggWit.isEmpty && aggHeavy.isEmpty && early.aggregateCleanup.length == 21
  let emptyCr := crPure.isEmpty && crHeavy.isEmpty && front.constref.length == 6
  let rawActive := rawPure ++ rawWit.map (·.1) ++ rawHeavy
  let aggActive := aggPure ++ aggWit.map (·.1) ++ aggHeavy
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
      s!"theorem mem_raw_len : mem.rawMemoryCleanup.length = {rawLen} := by\n" ++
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
      s!"theorem mem_raw_len : mem.rawMemoryCleanup.length = {rawLen} := by\n" ++
      "  decide +kernel\n\n" ++
      s!"theorem mem_raw_nonactive : Group.nonActiveEmpty {fmtNatList rawActive} mem.rawMemoryCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyRaw then
    for idx in rawPure do
      let modNm := s!"MemPure_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina.Stage3.Place\n\n" ++
        s!"theorem mem_raw_pure_{idx} : Group.checkIndices {rawPureFnName} [{idx}] mem.rawMemoryCleanup (pre.before before) = true := by\n" ++
        "  decide +kernel\n\n" ++
        s!"end {ns}\n"
    for (idx, ws) in rawWit do
      let modNm := s!"MemWit_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      let wsStr := fmtList (fmtPair (fmtList fmtFuncWitness) (fmtList fmtFuncWitness)) ws
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.GroupWitnessCheck\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
        s!"noncomputable def mem_raw_wit_{idx}_data : List (List Group.FuncWitness × List Group.FuncWitness) :=\n  {wsStr}\n\n" ++
        s!"theorem mem_raw_wit_{idx} : Group.checkStepWitness (Group.stepBefore mem.rawMemoryCleanup {idx} (pre.before before)) (Group.stepAt mem.rawMemoryCleanup {idx}) mem_raw_wit_{idx}_data = true := by\n" ++
        "  decide +kernel\n\n" ++
        s!"end {ns}\n"
    for idx in rawHeavy do
      let modNm := s!"MemGroup_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.Group\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina.Stage3.Place\n\n" ++
        s!"theorem mem_raw_heavy_{idx} : Group.checkPassIndices {rawPassesName} [{idx}] mem.rawMemoryCleanup (pre.before before) = true := by\n" ++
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
      s!"theorem early_agg_nonactive : Group.nonActiveEmpty {fmtNatList aggActive} early.aggregateCleanup = true := by\n" ++
      "  decide +kernel\n\n" ++
      s!"end {ns}\n"
  if !emptyAgg then
    for idx in aggPure do
      let modNm := s!"EarlyPure_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.GroupCheck\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina.Stage3.Place\n\n" ++
        s!"theorem early_agg_pure_{idx} : Group.checkIndices Group.pureAggregateCheckAt [{idx}] early.aggregateCleanup (early.postValidatePrune.before (mem.before (pre.before before))) = true := by\n" ++
        "  decide +kernel\n\n" ++
        s!"end {ns}\n"
    for (idx, ws) in aggWit do
      let modNm := s!"EarlyWit_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      let wsStr := fmtList (fmtPair (fmtList fmtFuncWitness) (fmtList fmtFuncWitness)) ws
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.GroupWitnessCheck\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
        s!"noncomputable def early_agg_wit_{idx}_data : List (List Group.FuncWitness × List Group.FuncWitness) :=\n  {wsStr}\n\n" ++
        s!"theorem early_agg_wit_{idx} : Group.checkStepWitness (Group.stepBefore early.aggregateCleanup {idx} (early.postValidatePrune.before (mem.before (pre.before before)))) (Group.stepAt early.aggregateCleanup {idx}) early_agg_wit_{idx}_data = true := by\n" ++
        "  decide +kernel\n\n" ++
        s!"end {ns}\n"
    for idx in aggHeavy do
      let modNm := s!"EarlyGroup_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.Group\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina.Stage3.Place\n\n" ++
        s!"theorem early_agg_heavy_{idx} : Group.checkPassIndices Group.aggregatePasses [{idx}] early.aggregateCleanup (early.postValidatePrune.before (mem.before (pre.before before))) = true := by\n" ++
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
    for idx in crHeavy do
      let modNm := s!"FrontGroup_{idx}"
      extraImports := extraImports ++ [imp modNm]
      extraFiles := extraFiles + 1
      writeOut outDir s!"{modNm}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.Group\n" ++
        "import Fe.Sonatina.Stage3.Steps.EarlyFrontCheck\n" ++
        s!"{imp "PipeData"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina.Stage3.Place\n\n" ++
        s!"theorem front_cr_heavy_{idx} : Group.checkPassIndices Group.constrefPasses [{idx}] front.constref (Early.Front.constrefAfter front (head.before (early.before (mem.before (pre.before before))))) = true := by\n" ++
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
      "theorem mem_refines : ObjRefinesQ (s.code \"runtime\") (s.code \"init\") (mem.before (pre.before before)) (pre.before before) :=\n" ++
      s!"  Mem.check_sound _ _ ({memCoreName} mem_check_core mem_raw_len mem_raw_empty)\n\n"
    else
      let rawTerms :=
        rawPure.map (fun idx => s!"({rawStepRefName} _ _ (by simp only [{rawPassesName}, List.length_cons, List.length_nil]; decide) mem_raw_pure_{idx})") ++
        rawWit.map (fun (idx, _) => s!"(Group.checkStepWitness_sound _ _ mem_raw_wit_{idx})") ++
        rawHeavy.map (fun idx => s!"(Group.stepRefines_of_heavy _ _ mem_raw_heavy_{idx})")
      "theorem mem_refines : ObjRefinesQ (s.code \"runtime\") (s.code \"init\") (mem.before (pre.before before)) (pre.before before) :=\n" ++
      s!"  Mem.refines_of_core_and_group _ _ mem_check_core (Group.refines_of_nonActiveEmpty mem_raw_nonactive {buildAllStepRefines rawTerms})\n\n"
  let liftEarly :=
    if emptyAgg then
      "theorem early_refines : ObjRefinesQ (s.code \"runtime\") (s.code \"init\") (early.before (mem.before (pre.before before))) (mem.before (pre.before before)) :=\n" ++
      "  Early.check_sound _ _ (Early.check_of_checkCore early_check_core early_agg_len early_agg_empty)\n\n"
    else
      let aggTerms :=
        aggPure.map (fun idx => s!"(Group.stepRefines_of_pureAggregate _ _ (by simp only [Group.aggregatePasses, List.length_cons, List.length_nil]; decide) early_agg_pure_{idx})") ++
        aggWit.map (fun (idx, _) => s!"(Group.checkStepWitness_sound _ _ early_agg_wit_{idx})") ++
        aggHeavy.map (fun idx => s!"(Group.stepRefines_of_heavy _ _ early_agg_heavy_{idx})")
      "theorem early_refines : ObjRefinesQ (s.code \"runtime\") (s.code \"init\") (early.before (mem.before (pre.before before))) (mem.before (pre.before before)) :=\n" ++
      s!"  Early.refines_of_core_and_group _ _ early_check_core (Group.refines_of_nonActiveEmpty early_agg_nonactive {buildAllStepRefines aggTerms})\n\n"
  let liftFront :=
    if emptyCr then
      "theorem front_check : Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) = true :=\n" ++
      "  Early.Front.check_of_checkCore front_check_core front_cr_len front_cr_empty\n\n"
    else
      let pArg := if crPure.isEmpty then "rfl" else "front_cr_pure"
      let hArg := combineGroupHeavy "front_cr_heavy" crHeavy
      "theorem front_check : Early.Front.check front (head.before (early.before (mem.before (pre.before before)))) = true :=\n" ++
      s!"  Early.Front.check_of_parts front_check_core (Group.check_constref_of_split front_cr_len front_cr_nonactive {pArg} {hArg})\n\n"
  let extraImpStr := if extraImports.isEmpty then "" else String.intercalate "\n" extraImports ++ "\n"
  let groupWitImp := if !emptyRaw || !emptyAgg then "import Fe.Sonatina.Stage3.Steps.GroupWitness\n" else ""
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
    groupWitImp ++
    s!"{imp "Code"}\n{imp "ValidateInit"}\n{imp "ValidateRuntime"}\n{imp "CheckSpills"}\n{imp "PlaceCheck"}\n" ++
    s!"{imp "DeployCheck"}\n{imp "S13Check"}\n{imp "PreCheck"}\n{imp "MemCheck"}\n" ++
    s!"{imp "EarlyCheck"}\n{imp "HeadCheck"}\n{imp "FrontCheck"}\n{imp "SelectCheck"}\n" ++
    extraImpStr ++ "\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    liftMem ++ liftEarly ++ liftFront ++
    (if useEntry then
      "theorem validate : s.validateEntry = true := by\n" ++
      "  rw [Sidecar.validateEntry, validate_runtime, validate_init, Bool.and_self]\n\n"
    else
      "theorem validate : s.validate = true := by\n" ++
      "  rw [Sidecar.validate, validate_runtime, validate_init, Bool.and_self]\n\n") ++
    s!"theorem refines_bin_ir :\n" ++
    s!"    RefinesOnH .P1 runtimeBin ({objExpr}) CalldataFits ∧\n" ++
    s!"      RefinesDeployH .P1 initBin ({objExpr}) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by\n" ++
    "  rw [← code_runtime, ← code_init]\n" ++
    s!"  exact {if useEntry then "slice3f_sound_with_refines_entry" else "slice3f_sound_with_refines"} validate check_spills place_check s13_check pre_check mem_refines\n" ++
    "    early_refines head_check front_check select_check\n\n" ++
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
    s!"  exact {if useEntry then "slice3f_deploy_code_with_refines_entry" else "slice3f_deploy_code_with_refines"} validate check_spills place_check deploy_tail s13_check\n" ++
    "    pre_check mem_refines early_refines head_check front_check select_check hI ho hperm hcf hcs hx\n\n" ++
    "theorem globalsRead_ir :\n" ++
    s!"    ({objExpr}).runtime.GlobalsRead runtimeBin ∧\n" ++
    s!"      ({objExpr}).init.GlobalsRead initBin := by\n" ++
    "  rw [← code_runtime, ← code_init]\n" ++
    "  exact slice3f_globalsRead_with (r := pre) (m := mem) (e := early) (d := head) (f := front)\n" ++
    "    place_check s13_check head_check front_check select_check\n\n" ++
    s!"end {ns}\n"
  IO.println s!"generated slice3f instance in {outDir} ({16 + extraFiles} files; raw pure={rawPure} wit={rawWit.map (·.1)} heavy={rawHeavy}; agg pure={aggPure} wit={aggWit.map (·.1)} heavy={aggHeavy}; cr pure={crPure} heavy={crHeavy})"
  let s1LeafNames := (List.range s.sections.length).map (fun i => s!"Slice1Sec_{i}") ++
    (if s.module.isSome then ["Slice1Mod"] else []) ++ ["Slice1H"]
  let layer0Mods : List (String × List String) :=
    [("Bin", [])] ++
    s1LeafNames.map (·, []) ++
    [("Slice1Data", s1LeafNames),
     ("PipeBefore", []), ("PipeMem", []), ("PipeEarly", []), ("PipeHead", []), ("PipeFront", []), ("PipeIr", []),
     ("PipeData", ["PipeBefore", "PipeMem", "PipeEarly", "PipeHead", "PipeFront", "PipeIr"])]
  let mut layer1Light : List (String × List String) := [
    ("Code", ["Bin", "Slice1Data"])
  ] ++ csSubMods ++ [
    ("CheckSpills", csDeps),
    ("PlaceCheck", ["Slice1Data"]),
    ("DeployCheck", ["Slice1Data"]),
    ("ValidateInit", ["Slice1Data"])
  ] ++ vrSubMods ++ [
    ("ValidateRuntime", vrDeps),
    ("S13Check", ["Slice1Data", "PipeData"]),
    ("PreCheck", ["PipeData"]),
    ("MemCheck", ["PipeData"]),
    ("EarlyCheck", ["PipeData"]),
    ("HeadCheck", ["PipeData"]),
    ("FrontCheck", ["PipeData"]),
    ("SelectCheck", ["PipeData"])
  ]
  let mut layer1Heavy : List (String × List String) := []
  let mut extraNames : List String := []
  if !emptyRaw then
    for idx in rawPure do
      let modNm := s!"MemPure_{idx}"
      layer1Light := layer1Light ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
    for (idx, _) in rawWit do
      let modNm := s!"MemWit_{idx}"
      layer1Light := layer1Light ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
    for idx in rawHeavy do
      let modNm := s!"MemGroup_{idx}"
      layer1Heavy := layer1Heavy ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
  if !emptyAgg then
    for idx in aggPure do
      let modNm := s!"EarlyPure_{idx}"
      layer1Light := layer1Light ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
    for (idx, _) in aggWit do
      let modNm := s!"EarlyWit_{idx}"
      layer1Light := layer1Light ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
    for idx in aggHeavy do
      let modNm := s!"EarlyGroup_{idx}"
      layer1Heavy := layer1Heavy ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
  if !emptyCr && !crPure.isEmpty then
    layer1Light := layer1Light ++ [("FrontPure", ["PipeData"])]
    extraNames := extraNames ++ ["FrontPure"]
  if !emptyCr && !crHeavy.isEmpty then
    for idx in crHeavy do
      let modNm := s!"FrontGroup_{idx}"
      layer1Heavy := layer1Heavy ++ [(modNm, ["PipeData"])]
      extraNames := extraNames ++ [modNm]
  let refinesDeps := ["Code", "ValidateInit", "ValidateRuntime", "CheckSpills", "PlaceCheck",
    "DeployCheck", "S13Check", "PreCheck", "MemCheck", "EarlyCheck", "HeadCheck", "FrontCheck", "SelectCheck"] ++ extraNames
  return { s, initBin, runtimeBin, h, front, head, early, mem, pre, before, ir, tailK, useEntry, layer0Mods, layer1LightMods := layer1Light, layer1HeavyMods := layer1Heavy, refinesDeps }

def runSlice3f (sidecarPath initBinPath runtimeBinPath outDir modPrefix name : String) : IO Unit := do
  let _ ← runSlice3fWithMeta sidecarPath initBinPath runtimeBinPath outDir modPrefix name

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
  let Pr := Cfg.MemAvail.privRoots structs P.f₁
  let L := ObjLs.fwdsOf structs f' P Pr
  let f₂ := LoadStore.stage2With L [] P.f₁
  let f₃ := LoadStore.stage2With (ObjLs.foldsOf P f₂) [] f₂
  let aliasL := AggAlias.aliases f₂ f₃
  let D := LsPlan.deadVals structs f₃ f'
  let f₄ := LsPlan.dropStores D f₃ f'
  -- Pre-flight check
  unless AddFresh.addOkB f P.f₁ do throw (IO.userError "pre-flight failed: AddFresh.addOkB")
  unless hPre P.f₁ do throw (IO.userError "pre-flight failed: hPre f1")
  unless Cfg.MemAvail.hintOk structs P.f₁ Pr P.R do throw (IO.userError "pre-flight failed: hintOk")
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
    ("C3", "c3_hintOk", "Cfg.MemAvail.hintOk structs kf1 (Cfg.MemAvail.privRoots structs kf1) kR = true"),
    ("C4", "c4_fwds", "Cfg.MemAvail.fwdOf structs kf1 (Cfg.MemAvail.privRoots structs kf1) kX kR (fun y => !inSet (natSet post.ids) y) = kL"),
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

/-- Balanced tree combining variable-sized inline chunks given boundary site indices `bounds`. -/
partial def combineChunkTreeBounds (bounds : Array Nat) (tag : String) (a b : Nat) :
    String × String × String × Nat × Nat × List Nat :=
  if b ≤ a + 1 then
    let lo := bounds[a]!
    let hi := bounds[a + 1]!
    ("", s!"chunk_{a}", s!"chunkSites_{a}", lo, hi, [a])
  else
    let mid := (a + b) / 2
    let (c1, n1, e1, lo1, hi1, cs1) := combineChunkTreeBounds bounds s!"{tag}L" a mid
    let (c2, n2, e2, _lo2, hi2, cs2) := combineChunkTreeBounds bounds s!"{tag}R" mid b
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

/-! ## Mode 4: `slice3g` end-to-end (`ir_unoptimized` → `.bin`) whole-contract instance -/

/-- Relation class for a `ModStep.FuncsRel` transition. -/
inductive RelKind where
  | funcSimV | funcSimVSyms | injSub | injLeSub | threeHop
  deriving BEq, Repr

/-- Winning checker arm and offline-computed witness for a single changed function pair `(f, f')`. -/
inductive PairArm where
  | adceNorm (doms : List Steps.DomTree)
  | merge
  | trivPhi
  | cleanupX (L : List (Nat × Operand)) (f2Id f3Id : Nat) (dom? : Option Steps.DomTree)
  | brCanon
  | brCanonX (f1Id f2Id : Nat) (dom? : Option Steps.DomTree)
  | aggAlias (L : List (Nat × Operand)) (dom? : Option Steps.DomTree)
  | aggEnumSplit (L : List (Nat × Operand)) (dom? : Option Steps.DomTree)
  | aggSplit
  | aggComb
  | gepFold
  | objLs (kf1 kf2 kf3 kf4 : Nat) (kX : List (Nat × Nat)) (kR : Cfg.MemAvail.Entry)
      (kL kAliasL : List (Nat × Operand)) (kD : List Nat)
      (dom2? : Option Steps.DomTree) (dom4 : List Steps.DomTree)
  | objSplit (kfs kf1 kf2 kf3 kfcov kf4 : Nat) (kX : List (Nat × Nat)) (kR : Cfg.MemAvail.Entry)
      (kL kAliasL : List (Nat × Operand)) (kD : List Nat)
      (dom2? : Option Steps.DomTree) (dom4 : List Steps.DomTree) (spEq aEq covEq : Bool)
  | rangeR (L : List (Nat × Operand)) (R RW : Cfg.RangeH.Hint) (dom? dom2? : Option Steps.DomTree)
  | rangeZ (L : List (Nat × Operand)) (RI RW RZ : Cfg.RangeH.Hint) (dom? dom2? : Option Steps.DomTree)
  | cae (midId : Nat) (vals flags : List (Nat × Operand)) (R RW RZ : Cfg.RangeH.Hint) (dom? : Option Steps.DomTree)
  | hop (W : Cfg.Hop.Witness) (dom? : Option Steps.DomTree)
  | sccpW (useIntCls : Bool) (L : List (Nat × Operand)) (dom? : Option Steps.DomTree)
  | sccp
  | branchPrunePure
  | branchPrune
  | branchPruneX
  | scalarCanon
  | gvnW (L : List (Nat × Operand)) (Φ : List (Nat × HInst))
  | gvn
  | gvnPrune
  | licm
  | loadStore
  | kbDemand
  | kbAliasW (code : Bool) (R RW : Cfg.RangeH.Hint) (L : List (Nat × Operand))
  | kbAlias (rec : Cfg.RangeH.Hint)

def PairArm.relKind : PairArm → RelKind
  | .adceNorm .. => .injLeSub
  | .brCanon => .injSub
  | .objLs .. | .objSplit .. | .loadStore => .threeHop
  | .gvnW .. | .gvn | .licm => .funcSimVSyms
  | _ => .funcSimV

def PairArm.bucket : PairArm → String
  | .adceNorm .. => "AdceNorm"
  | .merge => "Merge"
  | .trivPhi => "TrivPhi"
  | .cleanupX .. => "CleanupX"
  | .brCanon => "BrCanon"
  | .brCanonX .. => "BrCanonX"
  | .aggAlias .. => "AggAlias"
  | .aggEnumSplit .. => "AggEnumSplit"
  | .aggSplit => "AggSplit"
  | .aggComb => "AggComb"
  | .gepFold => "GepFold"
  | .objLs .. => "ObjLs"
  | .objSplit .. => "ObjSplit"
  | .rangeR .. => "RangeR"
  | .rangeZ .. => "RangeZ"
  | .cae .. => "Cae"
  | .hop .. => "Hop"
  | .sccpW .. => "SccpW"
  | .sccp => "Sccp"
  | .branchPrunePure => "BranchPrunePure"
  | .branchPrune => "BranchPrune"
  | .branchPruneX => "BranchPruneX"
  | .scalarCanon => "ScalarCanon"
  | .gvnW .. => "GvnW"
  | .gvn => "Gvn"
  | .gvnPrune => "GvnPrune"
  | .licm => "Licm"
  | .loadStore => "LoadStore"
  | .kbDemand => "KbDemand"
  | .kbAliasW .. => "KbAliasW"
  | .kbAlias .. => "KbAlias"

def PairArm.isLight : PairArm → Bool
  | .adceNorm .. | .merge | .trivPhi | .cleanupX .. | .brCanon | .brCanonX .. | .aggAlias ..
  | .aggEnumSplit .. | .aggSplit | .aggComb | .gepFold | .objLs .. | .objSplit .. | .rangeR .. | .rangeZ .. | .cae .. | .hop ..
  | .sccpW .. | .branchPrunePure | .scalarCanon | .gvnW .. | .loadStore | .kbDemand | .kbAliasW .. => true
  | _ => false

def PairArm.leafImport : PairArm → String
  | .adceNorm .. => "Fe.Sonatina.Stage3.Steps.AdceNormCheck"
  | .merge => "Fe.Sonatina.Cfg.MergeCheck"
  | .trivPhi => "Fe.Sonatina.Stage3.Steps.TrivPhiCheck"
  | .cleanupX .. => "Fe.Sonatina.Stage3.Steps.CleanupXCheck"
  | .brCanon => "Fe.Sonatina.Stage3.Steps.BrCanonCheck"
  | .brCanonX .. => "Fe.Sonatina.Stage3.Steps.BrCanonXCheck"
  | .aggAlias .. => "Fe.Sonatina.Stage3.Steps.AggAliasCheck"
  | .aggEnumSplit .. => "Fe.Sonatina.Stage3.Steps.AggEnumSplitCheck"
  | .aggSplit => "Fe.Sonatina.Stage3.Steps.AggSplitCheck"
  | .aggComb => "Fe.Sonatina.Stage3.Steps.AggCombCheck"
  | .gepFold => "Fe.Sonatina.Stage3.Steps.SccpAliasCheck"
  | .objLs .. => "Fe.Sonatina.Stage3.Steps.ObjLsCheck"
  | .objSplit .. => "Fe.Sonatina.Stage3.Steps.ObjSplitCheck"
  | .rangeR .. | .rangeZ .. => "Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck"
  | .cae .. => "Fe.Sonatina.Stage3.Steps.CaeCheck"
  | .hop .. => "Fe.Sonatina.Stage3.Steps.HopDecideCheck"
  | .sccpW .. => "Fe.Sonatina.Stage3.Steps.SccpAliasCheck"
  | .sccp => "Fe.Sonatina.Stage3.Steps.SccpAlias"
  | .branchPrunePure => "Fe.Sonatina.Stage3.Steps.BranchPruneCheck"
  | .branchPrune => "Fe.Sonatina.Stage3.Steps.BranchPrune"
  | .branchPruneX => "Fe.Sonatina.Stage3.Steps.BranchPruneX"
  | .scalarCanon => "Fe.Sonatina.Stage3.Steps.ScalarCanonCheck"
  | .gvnW .. => "Fe.Sonatina.Stage3.Steps.GvnCheck"
  | .gvn => "Fe.Sonatina.Stage3.Steps.Gvn"
  | .gvnPrune => "Fe.Sonatina.Stage3.Steps.GvnPrune"
  | .licm => "Fe.Sonatina.Stage3.Steps.Licm"
  | .loadStore => "Fe.Sonatina.Stage3.Steps.LoadStoreCheck"
  | .kbDemand => "Fe.Sonatina.Stage3.Steps.KbDemandCheck"
  | .kbAliasW .. => "Fe.Sonatina.Stage3.Steps.KbAliasCheck"
  | .kbAlias .. => "Fe.Sonatina.Stage3.Steps.KbAlias"

def PairArm.soundImport : PairArm → String
  | .adceNorm .. => "Fe.Sonatina.Stage3.Steps.AdceNorm"
  | .merge => "Fe.Sonatina.Stage3.Steps.Merge"
  | .trivPhi => "Fe.Sonatina.Stage3.Steps.TrivPhi"
  | .cleanupX .. => "Fe.Sonatina.Stage3.Steps.CleanupX"
  | .brCanon => "Fe.Sonatina.Stage3.Steps.BrCanon"
  | .brCanonX .. => "Fe.Sonatina.Stage3.Steps.BrCanonX"
  | .aggAlias .. => "Fe.Sonatina.Stage3.Steps.AggAlias"
  | .aggEnumSplit .. => "Fe.Sonatina.Stage3.Steps.AggEnumSplit"
  | .aggSplit => "Fe.Sonatina.Stage3.Steps.AggSplit"
  | .aggComb => "Fe.Sonatina.Stage3.Steps.AggComb"
  | .gepFold => "Fe.Sonatina.Stage3.Steps.GepFold"
  | .objLs .. => "Fe.Sonatina.Stage3.Steps.ObjLs"
  | .objSplit .. => "Fe.Sonatina.Stage3.Steps.ObjSplit"
  | .rangeR .. | .rangeZ .. => "Fe.Sonatina.Stage3.Steps.BranchPruneRange"
  | .cae .. => "Fe.Sonatina.Stage3.Steps.Cae"
  | .hop .. => "Fe.Sonatina.Stage3.Steps.Hop"
  | .sccpW .. | .sccp => "Fe.Sonatina.Stage3.Steps.SccpAlias"
  | .branchPrunePure | .branchPrune => "Fe.Sonatina.Stage3.Steps.BranchPrune"
  | .branchPruneX => "Fe.Sonatina.Stage3.Steps.BranchPruneX"
  | .scalarCanon => "Fe.Sonatina.Stage3.Steps.ScalarCanon"
  | .gvnW .. | .gvn => "Fe.Sonatina.Stage3.Steps.Gvn"
  | .gvnPrune => "Fe.Sonatina.Stage3.Steps.GvnPrune"
  | .licm => "Fe.Sonatina.Stage3.Steps.Licm"
  | .loadStore => "Fe.Sonatina.Stage3.Steps.LoadStore"
  | .kbDemand => "Fe.Sonatina.Stage3.Steps.KbDemand"
  | .kbAliasW .. | .kbAlias .. => "Fe.Sonatina.Stage3.Steps.KbAlias"

def PairArm.extraFnIds : PairArm → List Nat
  | .cleanupX _ f2Id f3Id _ => [f2Id, f3Id]
  | .brCanonX f1Id f2Id _ => [f1Id, f2Id]
  | .objLs kf1 kf2 kf3 kf4 _ _ _ _ _ _ _ => [kf1, kf2, kf3, kf4]
  | .objSplit kfs kf1 kf2 kf3 kfcov kf4 _ _ _ _ _ _ _ _ _ _ => [kfs, kf1, kf2, kf3, kfcov, kf4]
  | .cae midId _ _ _ _ _ _ => [midId]
  | _ => []

/-- Collect all witness `DomTree`s carried by a `PairArm` for global Layer-0 deduplication. -/
def PairArm.domTrees : PairArm → List Steps.DomTree
  | .adceNorm doms => doms
  | .cleanupX _ _ _ dom? | .brCanonX _ _ dom? | .aggAlias _ dom? | .aggEnumSplit _ dom?
  | .cae _ _ _ _ _ _ dom? | .hop _ dom? | .sccpW _ _ dom? => dom?.toList
  | .objLs _ _ _ _ _ _ _ _ _ dom2? dom4
  | .objSplit _ _ _ _ _ _ _ _ _ _ _ dom2? dom4 _ _ _ => dom2?.toList ++ dom4
  | .rangeR _ _ _ dom? dom2? | .rangeZ _ _ _ _ dom? dom2? => dom?.toList ++ dom2?.toList
  | _ => []

/-- Global deduplicated `HFunc` table shared across all `ModOpt` steps. -/
structure FnStore where
  buckets : Std.HashMap String (List (HFunc × Nat)) := {}
  arr : Array HFunc := #[]

def FnStore.intern (st : FnStore) (f : HFunc) : Nat × FnStore :=
  let b := st.buckets.getD f.name []
  match b.find? (fun p => p.1 == f) with
  | some (_, idx) => (idx, st)
  | none =>
    let idx := st.arr.size
    (idx, { buckets := st.buckets.insert f.name ((f, idx) :: b), arr := st.arr.push f })

def FnStore.internList (st : FnStore) (fs : List HFunc) : List Nat × FnStore :=
  fs.foldl (fun (ids, s) f => let (i, s') := s.intern f; (ids ++ [i], s')) ([], st)

def fmtHopWitness (W : Cfg.Hop.Witness) : String :=
  fmtList rep W

/-- One resolved pair check item with its unique integer id. -/
structure PairItem where
  id : Nat
  preId : Nat
  postId : Nat
  blks : Nat
  arm : PairArm

/-- Forward module transition from `mod_{mPre}` to `mod_{mPost}`. -/
inductive ModTrans where
  | sub (tag : String) (mPre mPost : Nat)
  | inline (inlIdx : Nat) (mPre mPost : Nat) (sites : List OptFacts.InlineSite)
      (boundaryMods : Array (Nat × List Nat)) (boundaryOks : Array (Nat × List String))
      (chunkDoms : Array (List (String × Steps.DomTree)))
  | sigOpt (sigIdx : Nat) (mPre mPost : Nat) (preIds : List Nat)
  | cleanupCut (cutIdx : Nat) (mPre mPost : Nat) (preIds : List Nat)
  | sccpInt (sccpIntIdx : Nat) (mPre mPost : Nat) (preIds : List Nat)
      (ip : SccpIntParam.IntParamTable) (wits : List SccpIntParam.FuncWit)
  | rel (relKind : RelKind) (mPre mPost : Nat) (slots : List (Nat × Nat)) -- (slotIdx, pairItemId)

/-- Build a balanced binary tree of `Inline.ReplaySteps.trans` over `chunk_{lo} .. chunk_{hi - 1}`. -/
partial def combineStepsTree (lo hi : Nat) : String :=
  if hi - lo ≤ 1 then s!"(Inline.ReplaySteps.step chunk_{lo})"
  else
    let mid := (lo + hi) / 2
    s!"(Inline.ReplaySteps.trans {combineStepsTree lo mid} {combineStepsTree mid hi})"

/-- Build a balanced binary tree of `Inline.ReplayMaskSteps.trans` over `chunk_{lo} .. chunk_{hi - 1}`. -/
partial def combineMaskStepsTree (lo hi : Nat) : String :=
  if hi - lo ≤ 1 then s!"(Inline.ReplayMaskSteps.step chunk_{lo})"
  else
    let mid := (lo + hi) / 2
    s!"(Inline.ReplayMaskSteps.trans {combineMaskStepsTree lo mid} {combineMaskStepsTree mid hi})"

/-- Detect winning checker arm and compute minimal witness offline for `(f, f')`. -/
def solvePairArm (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (subKind : String) (facts : OptFacts.SubFacts) (f f' : HFunc) (st : FnStore) :
    Except String (PairArm × FnStore) := do
  let tryObjLs (st : FnStore) : Except String (PairArm × FnStore) := do
    let P := ObjLs.plan structs f f'
    let L := ObjLs.fwdsOf structs f' P (Cfg.MemAvail.privRoots structs P.f₁)
    let f₂ := LoadStore.stage2With L [] P.f₁
    let f₃ := LoadStore.stage2With (ObjLs.foldsOf P f₂) [] f₂
    let aliasL := AggAlias.aliases f₂ f₃
    let D := LsPlan.deadVals structs f₃ f'
    let f₄ := LsPlan.dropStores D f₃ f'
    unless ObjLs.checkHopA structs globals f f' P.f₁ f₂ P.X P.R L do throw "ObjLs checkHopA"
    let dom2? : Option Steps.DomTree :=
      if f₂.blocks.length >= 12 then
        let T := stripEuler f₂.dom
        if AggAlias.checkWitnessWithDom structs globals T f₂ f₃ aliasL then some T else none
      else none
    if dom2?.isNone then
      unless AggAlias.checkWitness structs globals f₂ f₃ aliasL do throw "ObjLs AggAlias checkWitness"
    unless LsDead.deadOk structs D f₃ f₄ do throw s!"ObjLs deadOk on {f.name}"
    let dom4 := collectAdceNormDoms f₄ f'
    let dom4 := if !dom4.isEmpty && Cfg.AdceNorm.checkFuncWithDom structs globals dom4 f₄ f' then dom4 else []
    if dom4.isEmpty then
      unless Cfg.AdceNorm.checkFunc structs globals f₄ f' do
        throw s!"ObjLs AdceNorm on {f.name} (ObjLs.checkFunc={ObjLs.checkFunc structs globals f f'})"
    let (id1, st) := st.intern P.f₁
    let (id2, st) := st.intern f₂
    let (id3, st) := st.intern f₃
    let (id4, st) := st.intern f₄
    return (.objLs id1 id2 id3 id4 P.X P.R L aliasL D dom2? dom4, st)
  let tryObjSplit (st : FnStore) : Except String (PairArm × FnStore) := do
    let f_s := ObjSplit.splitFunc structs f f'
    let spEq := f_s == f
    unless spEq || ObjSplit.splitOk structs f f_s do throw "ObjSplit splitOk"
    let P := ObjLs.plan structs f_s f'
    let L := ObjLs.fwdsOf structs f' P (Cfg.MemAvail.privRoots structs P.f₁)
    let f₂ := LoadStore.stage2With L [] P.f₁
    let aEq := f₂ == f_s
    unless aEq || ObjLs.checkHopA structs globals f_s f' P.f₁ f₂ P.X P.R L do throw "ObjSplit checkHopA"
    let f₃ := LoadStore.stage2With (ObjLs.foldsOf P f₂) [] f₂
    let aliasL := AggAlias.aliases f₂ f₃
    let dom2? : Option Steps.DomTree :=
      if f₂.blocks.length >= 12 then
        let T := stripEuler f₂.dom
        if AggAlias.checkWitnessWithDom structs globals T f₂ f₃ aliasL then some T else none
      else none
    if dom2?.isNone then
      unless AggAlias.checkWitness structs globals f₂ f₃ aliasL do throw "ObjSplit AggAlias checkWitness"
    let f_cov := LsCover.dropCov structs f₃ f'
    let covEq := f_cov == f₃
    unless covEq || LsCover.covOk structs f₃ f_cov do throw "ObjSplit covOk"
    let D := LsPlan.deadVals structs f_cov f'
    let f₄ := LsPlan.dropStores D f_cov f'
    unless LsDead.deadOk structs D f_cov f₄ do throw s!"ObjSplit deadOk on {f.name}"
    let dom4 := collectAdceNormDoms f₄ f'
    let dom4 := if !dom4.isEmpty && Cfg.AdceNorm.checkFuncWithDom structs globals dom4 f₄ f' then dom4 else []
    if dom4.isEmpty then
      unless Cfg.AdceNorm.checkFunc structs globals f₄ f' do
        throw s!"ObjSplit AdceNorm on {f.name} (ObjSplit.checkFunc={ObjSplit.checkFunc structs globals f f'})"
    let (ids, st) := st.intern f_s
    let (id1, st) := st.intern P.f₁
    let (id2, st) := st.intern f₂
    let (id3, st) := st.intern f₃
    let (idcov, st) := st.intern f_cov
    let (id4, st) := st.intern f₄
    return (.objSplit ids id1 id2 id3 idcov id4 P.X P.R L aliasL D dom2? dom4 spEq aEq covEq, st)
  let tryRange (st : FnStore) : Except String (PairArm × FnStore) := do
    let record := ((RangeRecord.recordsOf facts.runtime).lookup f.name).getD []
    let some L := BranchPrune.decideOf f f' | throw "Range decideOf=none"
    let f₁ := ImmFold.mapFuncM L f
    let f₂ := BranchPrune.restrictF (BranchPrune.jumpsOf f₁ f') f'
    let dom? : Option Steps.DomTree :=
      if f.blocks.length >= 12 then some (stripEuler f.dom) else none
    let dom2? : Option Steps.DomTree :=
      if f₂ != f' && f₂.blocks.length >= 12 then some (stripEuler f₂.dom) else none
    let chkR (R RW : Cfg.RangeH.Hint) : Bool :=
      match dom?, dom2? with
      | some T, some T₂ => BranchPrune.checkWitnessRWithDoms structs globals T T₂ f f' L R RW
      | some T, none => BranchPrune.checkWitnessRWithDom structs globals T f f' L R RW
      | none, some T₂ => BranchPrune.checkWitnessRWithTailDom structs globals T₂ f f' L R RW
      | none, none => BranchPrune.checkWitnessR structs globals f f' L R RW
    let chkZ (RI RW RZ : Cfg.RangeH.Hint) : Bool :=
      match dom?, dom2? with
      | some T, some T₂ => BranchPrune.checkWitnessZWithDoms structs globals T T₂ f f' L RI RW RZ
      | some T, none => BranchPrune.checkWitnessZWithDom structs globals T f f' L RI RW RZ
      | none, some T₂ => BranchPrune.checkWitnessZWithTailDom structs globals T₂ f f' L RI RW RZ
      | none, none => BranchPrune.checkWitnessZ structs globals f f' L RI RW RZ
    if chkR [] [] then
      return (.rangeR L [] [] dom? dom2?, st)
    let S := Cfg.DomScope.of f
    let bm := f.blockMap
    let pre := Cfg.RangeH.hintPreWith f bm S.dom.reach
    let R := Cfg.RangeH.deriveHintTM Cfg.RangeH.stepFactsM .int f pre record
    if chkR R [] then
      return (.rangeR L R [] dom? dom2?, st)
    let RW := Cfg.RangeH.wordHintWith f pre record
    if chkR R RW then
      return (.rangeR L R RW dom? dom2?, st)
    let tys := f.tyMap
    let T : Cfg.RangeH.Transfer := ⟨Cae.zextStep tys, fun _ => []⟩
    let RI := Cfg.RangeH.deriveHintTM (Cae.zextStepM tys) T f pre record
    if chkZ RI RW [] then
      return (.rangeZ L RI RW [] dom? dom2?, st)
    let RZ := Cae.zHintWith f tys pre
    if chkZ RI RW RZ then
      return (.rangeZ L RI RW RZ dom? dom2?, st)
    throw s!"range_branch_simplify witness failed on {f.name}"
  let tryCae (st : FnStore) : Except String (PairArm × FnStore) := do
    let P := Cae.plan f f'
    let f₂ := ImmFold.mapFuncM P.vals P.mid
    let (midId, st) := st.intern P.mid
    let dom? : Option Steps.DomTree :=
      if P.mid.blocks.length >= 12 then some (stripEuler P.mid.dom) else none
    let chkCae (R RW RZ : Cfg.RangeH.Hint) : Bool :=
      match dom? with
      | some TD => Cae.checkWitnessWithDom structs globals TD f f' P.mid P.vals P.flags R RW RZ
      | none => Cae.checkWitness structs globals f f' P.mid P.vals P.flags R RW RZ
    if chkCae [] [] [] then
      return (.cae midId P.vals P.flags [] [] [] dom?, st)
    let S₁ := Cfg.DomScope.of P.mid
    let tys := f₂.tyMap
    let pre := Cfg.RangeH.hintPreWith f₂ f₂.blockMap S₁.dom.reach
    let T : Cfg.RangeH.Transfer := ⟨Cae.zextStep tys, fun _ => []⟩
    let R := Cfg.RangeH.deriveHintTM (Cae.zextStepM tys) T f₂ pre []
    if chkCae R [] [] then
      return (.cae midId P.vals P.flags R [] [] dom?, st)
    let RW := Cfg.RangeH.wordHintWith f₂ pre []
    if chkCae R RW [] then
      return (.cae midId P.vals P.flags R RW [] dom?, st)
    let RZ := Cae.zHintWith f₂ tys pre
    if chkCae R RW RZ then
      return (.cae midId P.vals P.flags R RW RZ dom?, st)
    throw s!"checked_arith_elim witness failed on {f.name}"
  let tryAdceNorm : Option PairArm :=
    let doms := collectAdceNormDoms f f'
    if !doms.isEmpty && Cfg.AdceNorm.checkFuncWithDom structs globals doms f f' then some (.adceNorm doms)
    else if Cfg.AdceNorm.checkFunc structs globals f f' then some (.adceNorm [])
    else none
  match subKind with
  | "adce" =>
    match tryAdceNorm with
    | some arm => return (arm, st)
    | none => throw s!"adce failed on {f.name}"
  | "cfg_cleanup" =>
    if Cfg.checkMergeH f f' then return (.merge, st)
    else if TrivPhi.checkFunc structs globals f f' then return (.trivPhi, st)
    else
      let L := TrivPhi.infer f f'
      let f₁ := CleanupX.aliased L f
      let f₂ := CleanupX.dropDead f₁ f'
      let f₃ :=
        let c := (CleanupX.collapseAll? f₂ f').getD f₂
        if Cfg.checkMergeH c f' then c else (CleanupX.collapseAllDom? f₂ f').getD c
      let dom? : Option Steps.DomTree :=
        if f.blocks.length >= 12 then
          let T := stripEuler f.dom
          if CleanupX.checkWitnessWithDom structs globals T f f' L f₂ f₃ then some T else none
        else none
      if dom?.isSome || CleanupX.checkWitness structs globals f f' L f₂ f₃ then
        let (id2, st) := st.intern f₂
        let (id3, st) := st.intern f₃
        return (.cleanupX L id2 id3 dom?, st)
      else throw s!"cfg_cleanup needs CleanupCut on {f.name}"
  | "aggregate_combine" =>
    let tryAggEnumSplit : Option PairArm :=
      let g := AggEnumSplit.addNew f f'
      if !AddFresh.addOkB f g then none
      else
        let g₁ := AggEnum.dropFunc (AggEnum.keepOfM f'.blockMap) g
        let Sc := DomScope.of g₁
        if !hPreWith Sc.skel Sc.dom then none
        else
          let L := AggEnumSplit.inferL g₁ f' Sc.defs Sc.dom
          let dom? : Option Steps.DomTree :=
            if g₁.blocks.length >= 12 then
              let T := stripEuler Sc.dom
              if AggEnumSplit.checkWitnessWithDom structs globals T f f' L then some T else none
            else none
          if dom?.isSome || AggEnumSplit.checkWitness structs globals f f' L then
            some (.aggEnumSplit L dom?)
          else none
    if AggAlias.checkFunc structs globals f f' then
      let L := AggAlias.aliases f f'
      let dom? : Option Steps.DomTree :=
        if f.blocks.length >= 12 then
          let T := stripEuler f.dom
          if AggAlias.checkWitnessWithDom structs globals T f f' L then some T else none
        else none
      return (.aggAlias L dom?, st)
    else if AggSplit.checkFunc structs globals f f' then return (.aggSplit, st)
    else if AggComb.checkFunc structs globals f f' then return (.aggComb, st)
    else match tryAggEnumSplit with
      | some arm => return (arm, st)
      | none => throw s!"aggregate_combine failed on {f.name}"
  | "aggregate_scalarize" =>
    let tryAggEnumSplit : Option PairArm :=
      let g := AggEnumSplit.addNew f f'
      if !AddFresh.addOkB f g then none
      else
        let g₁ := AggEnum.dropFunc (AggEnum.keepOfM f'.blockMap) g
        let Sc := DomScope.of g₁
        if !hPreWith Sc.skel Sc.dom then none
        else
          let L := AggEnumSplit.inferL g₁ f' Sc.defs Sc.dom
          let dom? : Option Steps.DomTree :=
            if g₁.blocks.length >= 12 then
              let T := stripEuler Sc.dom
              if AggEnumSplit.checkWitnessWithDom structs globals T f f' L then some T else none
            else none
          if dom?.isSome || AggEnumSplit.checkWitness structs globals f f' L then
            some (.aggEnumSplit L dom?)
          else none
    if AggAlias.checkFunc structs globals f f' then
      let L := AggAlias.aliases f f'
      let dom? : Option Steps.DomTree :=
        if f.blocks.length >= 12 then
          let T := stripEuler f.dom
          if AggAlias.checkWitnessWithDom structs globals T f f' L then some T else none
        else none
      return (.aggAlias L dom?, st)
    else if AggSplit.checkFunc structs globals f f' then return (.aggSplit, st)
    else if AggComb.checkFunc structs globals f f' then return (.aggComb, st)
    else match tryAggEnumSplit with
      | some arm => return (arm, st)
      | none => match tryAdceNorm with
        | some arm => return (arm, st)
        | none => tryObjLs st
  | "branch_canonicalize" =>
    if BrCanon.checkFunc f f' then return (.brCanon, st)
    else
      let (f₁, f₂) := BrCanonX.mids f f'
      let dom? : Option Steps.DomTree :=
        if f₁.blocks.length >= 12 then
          let T := stripEuler f₁.dom
          if BrCanonX.checkWitnessWithDom structs globals T f f' f₁ f₂ then some T else none
        else none
      if dom?.isSome || BrCanonX.checkWitness structs globals f f' f₁ f₂ then
        let (id1, st) := st.intern f₁
        let (id2, st) := st.intern f₂
        return (.brCanonX id1 id2 dom?, st)
      else throw s!"branch_canonicalize failed on {f.name}"
  | "object_load_store" =>
    match tryAdceNorm with
    | some arm => return (arm, st)
    | none =>
      match tryObjLs st with
      | .ok res => return res
      | .error _ => tryObjSplit st
  | "range_branch_simplify" => tryRange st
  | "checked_arith_elim" => tryCae st
  | "jump_thread" | "loop_rotate" =>
    match Cfg.Hop.infer HopDecide.hopKb f f' with
    | some W =>
      let dom? : Option Steps.DomTree :=
        if f.blocks.length >= 12 then
          let T := stripEuler f.dom
          if Hop.checkPairHopKbWithDom T f f' W then some T else none
        else none
      if dom?.isSome || Hop.checkPairHopKb f f' W then return (.hop W dom?, st)
      else throw s!"hop checkPairHopKb failed on {f.name}"
    | none => throw s!"hop infer failed on {f.name}"
  | "sccp_fold" =>
    if GepFold.checkFunc structs f f' then return (.gepFold, st)
    else
      let f₁ := if SccpLoad.hasConstLoad f then SccpLoad.rewriteLoads structs globals f f' else f
      let L := SccpAlias.aliasesOf f₁ f'
      let dom? : Option Steps.DomTree :=
        if f.blocks.length >= 12 then some (stripEuler f.dom) else none
      let chkSccp (useInt : Bool) : Bool :=
        match dom? with
        | some TD => SccpAlias.checkWitnessWithDom structs globals TD f f' useInt L
        | none => SccpAlias.checkWitness structs globals f f' useInt L
      if chkSccp false then return (.sccpW false L dom?, st)
      else if chkSccp true then return (.sccpW true L dom?, st)
      else if SccpAlias.checkWitness structs globals f f' false L then return (.sccpW false L none, st)
      else if SccpAlias.checkWitness structs globals f f' true L then return (.sccpW true L none, st)
      else if SccpAlias.checkFunc structs globals f f' then return (.sccp, st)
      else throw s!"sccp_fold failed on {f.name}"
  | "sccp_prune" =>
    if BranchPrune.checkFuncPure structs globals f f' then return (.branchPrunePure, st)
    else if BranchPrune.checkFunc structs globals f f' then return (.branchPrune, st)
    else if BranchPruneX.checkFunc structs globals f f' then return (.branchPruneX, st)
    else throw s!"sccp_prune failed on {f.name}"
  | "scalar_canonicalize" =>
    if ScalarCanon.checkFunc structs globals f f' then return (.scalarCanon, st)
    else throw s!"scalar_canonicalize failed on {f.name}"
  | "gvn_rewrite" =>
    let (L, Φ) := Gvn.planWitness f f'
    if Gvn.checkWitnessPure structs globals syms f f' L Φ then return (.gvnW L Φ, st)
    else if Gvn.checkFunc structs globals syms f f' then return (.gvn, st)
    else throw s!"gvn_rewrite failed on {f.name}"
  | "gvn_prune" =>
    if GvnPrune.checkFunc structs globals f f' then return (.gvnPrune, st)
    else tryRange st
  | "licm" =>
    if Licm.checkFunc structs globals syms f f' then return (.licm, st)
    else throw s!"licm failed on {f.name}"
  | "load_store" =>
    if LoadStore.checkFunc structs globals f f' then return (.loadStore, st)
    else throw s!"load_store failed on {f.name}"
  | "known_bits_simplify" =>
    if KbDemand.checkFunc structs globals f f' then return (.kbDemand, st)
    else
      let record := ((RangeRecord.recordsOf facts.runtime).lookup f.name).getD []
      let tryKbW (recHint : Cfg.RangeH.Hint) : Option (Cfg.RangeH.Hint × Cfg.RangeH.Hint × List (Nat × Operand)) :=
        let L0 := KbAlias.aliasesM Cfg.RangeH.stepFactsM f [] f'
        if KbAlias.checkWitness false structs globals f f' [] [] L0 then some ([], [], L0)
        else
          let S := Cfg.DomScope.of f
          let pre := Cfg.RangeH.hintPreWith f f.blockMap S.dom.reach
          let R := Cfg.RangeH.deriveHintTM Cfg.RangeH.stepFactsM .int f pre recHint
          let L := KbAlias.aliasesM Cfg.RangeH.stepFactsM f R f'
          if KbAlias.checkWitness false structs globals f f' R [] L then some (R, [], L)
          else
            let RW := Cfg.RangeH.wordHintWith f pre recHint
            if KbAlias.checkWitness false structs globals f f' R RW L then some (R, RW, L)
            else none
      match tryKbW [] with
      | some (R, RW, L) => return (.kbAliasW false R RW L, st)
      | none =>
        match tryKbW record with
        | some (R, RW, L) => return (.kbAliasW false R RW L, st)
        | none =>
          if KbAlias.checkFunc false structs globals [] f f' then return (.kbAlias [], st)
          else if KbAlias.checkFunc false structs globals record f f' then return (.kbAlias record, st)
          else throw s!"known_bits_simplify failed on {f.name}"
  | k => throw s!"unsupported ModOpt sub-step kind: {k}"

/-- Build a balanced-append `ModStep.FuncsRel` proof term matching `fmtList` over `chunksOf 32`. -/
partial def buildFuncsRelTree (preSlices postSlices : Array (List Nat × Nat))
    (slotProofs : Std.HashMap Nat String) (lo hi : Nat) : String :=
  if hi ≤ lo then "ModStep.FuncsRel.nil"
  else if hi == lo + 1 then
    let (ps, baseOff) := preSlices[lo]!
    let (qs, _) := postSlices[lo]!
    if ps == qs then "(ModStep.FuncsRel.refl _)"
    else
      let rec go : List Nat → List Nat → Nat → String
        | [], [], _ => "ModStep.FuncsRel.nil"
        | a :: as, b :: bs, k =>
          let tail := go as bs (k + 1)
          if a == b then s!"(ModStep.FuncsRel.same {tail})"
          else
            let pf := slotProofs.getD k "rfl"
            s!"(ModStep.FuncsRel.step rfl ({pf}) {tail})"
        | _, _, _ => "ModStep.FuncsRel.nil"
      go ps qs baseOff
  else
    let allEq := (List.range (hi - lo)).all fun off =>
      (preSlices[lo + off]!).1 == (postSlices[lo + off]!).1
    if allEq then "(ModStep.FuncsRel.refl _)"
    else
      let mid := (lo + hi) / 2
      let l := buildFuncsRelTree preSlices postSlices slotProofs lo mid
      let r := buildFuncsRelTree preSlices postSlices slotProofs mid hi
      s!"(ModStep.FuncsRel.append {l} {r})"

def buildFuncsRelProof (preIds postIds : List Nat) (slotProofs : Std.HashMap Nat String) : String :=
  if preIds == postIds then "ModStep.FuncsRel.refl _"
  else
    let mkSlices (ids : List Nat) : Array (List Nat × Nat) :=
      let cs := chunksOf 32 ids
      (cs.foldl (fun (acc, off) sl => (acc.push (sl, off), off + sl.length)) (#[], 0)).1
    let preS := mkSlices preIds
    let postS := mkSlices postIds
    buildFuncsRelTree preS postS slotProofs 0 preS.size

/-- Build a balanced binary tree of `ObjRefinesQ.trans` over step theorem names. -/
partial def buildTransTree (names : Array String) (lo hi : Nat) : String :=
  if hi ≤ lo then "ObjRefinesQ.refl _ _ _"
  else if hi == lo + 1 then names[lo]!
  else
    let mid := (lo + hi) / 2
    s!"({buildTransTree names lo mid}).trans ({buildTransTree names mid hi})"

def fmtJsonStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def fmtJsonStrList (xs : List String) : String :=
  "[" ++ ", ".intercalate (xs.map fmtJsonStr) ++ "]"

def fmtManifestEntry (modName layer tier : String) (deps : List String) : String :=
  "  {\"module\": " ++ fmtJsonStr modName ++ ", \"layer\": " ++ fmtJsonStr layer ++
    ", \"tier\": " ++ fmtJsonStr tier ++ ", \"deps\": " ++ fmtJsonStrList deps ++ "}"

structure Slice3gMeta where
  s3f : Slice3fMeta
  unopt : Select.Handover
  isO0 : Bool
  manifestEntries : Array String

def runSlice3gWithMeta (sidecarPath initBinPath runtimeBinPath outDir modPrefix name : String)
    (chunkSize : Nat := 25) (nsOverride : Option String := none) (emitAudit : Bool := true) : IO Slice3gMeta := do
  -- 1. Emit Slice3f files first
  let s3f ← runSlice3fWithMeta sidecarPath initBinPath runtimeBinPath outDir modPrefix name nsOverride
  let text ← IO.FS.readFile sidecarPath
  let .ok U := Select.moduleOfUnoptimized text
    | throw (IO.userError s!"Select.moduleOfUnoptimized failed on {sidecarPath}")
  let .ok (_, mo) := ModRead.recordOf text
    | throw (IO.userError s!"ModRead.recordOf failed on {sidecarPath}")
  let M := s3f.ir
  unless U.initEntry == M.initEntry && U.runtimeEntry == M.runtimeEntry do
    throw (IO.userError "entries differ between ir_unoptimized and ir")
  unless U.module.structs == M.module.structs && U.module.globals == M.module.globals do
    throw (IO.userError "structs or globals differ between ir_unoptimized and ir")

  let hTop := s3f.front.before (s3f.head.before (s3f.early.before (s3f.mem.before (s3f.pre.before s3f.before))))
  let si := hTop.init.symbols
  let sr := hTop.runtime.symbols
  let commonSyms : List String :=
    (si.filterMap fun (nm, off, _) =>
      if off < 2 ^ 256 then
        match sr.lookup nm with
        | some (offR, _) => if offR < 2 ^ 256 then some nm else none
        | none => none
      else none).eraseDups

  let ns := nsOverride.getD s!"Fe.Generated.{name}"
  let imp (m : String) := s!"import {modPrefix}.{m}"
  let mut manifestEntries : Array String := #[]
  for (m, ds) in s3f.layer0Mods do
    manifestEntries := manifestEntries.push (fmtManifestEntry m "0" "light" ds)
  for (m, ds) in s3f.layer1LightMods do
    manifestEntries := manifestEntries.push (fmtManifestEntry m "1" "light" ds)
  for (m, ds) in s3f.layer1HeavyMods do
    manifestEntries := manifestEntries.push (fmtManifestEntry m "1" "heavy" ds)
  manifestEntries := manifestEntries.push (fmtManifestEntry "Refines" "2" "heavy" s3f.refinesDeps)

  let symExprI := "(front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols"
  let symExprR := "(front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols"
  let deployConcl :=
    if s3f.tailK == 0 then "code = runtimeBin"
    else s!"∃ tail, code = runtimeBin ++ tail ∧ tail.size = {s3f.tailK}"
  let deployProof :=
    if s3f.tailK == 0 then
      s!"  have h := {if s3f.useEntry then "slice3g_deploy_code_of_refines_full_entry" else "slice3g_deploy_code_of_refines_full"} validate check_spills place_check deploy_tail s13_check\n" ++
      "    pre_check mem_refines early_refines head_check front_check select_check\n" ++
      "    (by rw [code_runtime, code_init]; exact modopt_refines) hI ho hperm hcf hcs hx\n" ++
      "  exact h.imp_left fun ⟨t, hEq, ht⟩ => by rw [hEq, ByteArray.size_eq_zero_iff.mp ht]; simp\n\n"
    else
      s!"  exact {if s3f.useEntry then "slice3g_deploy_code_of_refines_full_entry" else "slice3g_deploy_code_of_refines_full"} validate check_spills place_check deploy_tail s13_check\n" ++
      "    pre_check mem_refines early_refines head_check front_check select_check\n" ++
      "    (by rw [code_runtime, code_init]; exact modopt_refines) hI ho hperm hcf hcs hx\n\n"

  -- Fast path: -O0 (empty ModOpt record and U.module == M.module)
  if mo.all ModOpt.Pass.isEmpty && U.module == M.module then
    let objUnopt0 :=
      s!"Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry\n      {symExprI}\n      {symExprR}"
    writeOut outDir "Slice3gRefines.lean" <|
      "import Fe.Sonatina.Stage3.Steps.Slice3g\n" ++
      s!"{imp "Refines"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
      "noncomputable abbrev unopt : Select.Handover := ir\n\n" ++
      "theorem refines_bin_unopt :\n" ++
      s!"    RefinesOnH .P1 runtimeBin ({objUnopt0}) CalldataFits ∧\n" ++
      s!"      RefinesDeployH .P1 initBin ({objUnopt0}) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=\n" ++
      "  refines_bin_ir\n\n" ++
      "theorem deploy_code_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}\n" ++
      "    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)\n" ++
      "    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)\n" ++
      "    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}\n" ++
      "    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :\n" ++
      s!"    ({deployConcl}) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧\n" ++
      s!"      (({objUnopt0}).Deploy args I (World.init σ A feed) .ub ∨\n" ++
      s!"        ({objUnopt0}).Deploy args I (World.init σ A feed) .exhausted) :=\n" ++
      "  deploy_code_bin_ir hI ho hperm hcf hcs hx\n\n" ++
      "theorem deployed_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}\n" ++
      "    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)\n" ++
      "    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)\n" ++
      "    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}\n" ++
      "    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :\n" ++
      "    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,\n" ++
      s!"      ({objUnopt0}).Deploy args I (World.init σ A feed) out ∧\n" ++
      "      (out = .ub ∨ out = .exhausted ∨\n" ++
      "        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧\n" ++
      s!"        (∃ tail, code = runtimeBin ++ tail ∧ tail.size = {s3f.tailK}) ∧\n" ++
      "        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →\n" ++
      s!"          RefinesForH .P1 ({objUnopt0}) σ₁ σ₁₀ g₁ A₁ I₁) := by\n" ++
      "  rw [← code_init] at hI\n" ++
      "  rw [← code_runtime]\n" ++
      s!"  exact {if s3f.useEntry then "slice3g_deployed_of_refines_full_entry" else "slice3g_deployed_of_refines_full"} validate check_spills place_check s13_check\n" ++
      "    pre_check mem_refines early_refines head_check front_check select_check\n" ++
      "    (ObjRefinesQ.refl _ _ _) deploy_tail hI ho hperm hcf hcs hx\n\n" ++
      "theorem globalsRead_unopt :\n" ++
      s!"    ({objUnopt0}).runtime.GlobalsRead runtimeBin ∧\n" ++
      s!"      ({objUnopt0}).init.GlobalsRead initBin :=\n" ++
      "  globalsRead_ir\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "Slice3gRefines" "2" "heavy" ["Refines"])
    if emitAudit then
      writeOut outDir "Audit.lean" <|
        s!"{imp "Slice3gRefines"}\n\n" ++
        s!"#check @{ns}.refines_bin_unopt\n" ++
        s!"#print axioms {ns}.refines_bin_unopt\n" ++
        s!"#print axioms {ns}.deploy_code_bin_unopt\n" ++
        s!"#print axioms {ns}.deployed_bin_unopt\n" ++
        s!"#print axioms {ns}.globalsRead_unopt\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry "Audit" "3" "light" ["Slice3gRefines"])
      writeOut outDir "manifest.json" ("[\n" ++ ",\n".intercalate manifestEntries.toList ++ "\n]\n")
    IO.println s!"generated -O0 slice3g instance in {outDir} (0 ModOpt leaves)"
    return { s3f, unopt := U, isO0 := true, manifestEntries }

  -- 2. Replay ModOpt backwards to collect forward transitions + deduplicated HFunc store
  let mut st : FnStore := {}
  let mut modStates : Array (List Nat) := #[]
  let mut transRev : List ModTrans := []
  let mut pairItems : Array PairItem := #[]
  let mut inlCount : Nat := 0
  let mut sigCount : Nat := 0
  let mut cutCount : Nat := 0
  let mut sccpIntCount : Nat := 0
  let mut usesSyms : Bool := false

  let solveSccpInt (postM : HModule) (ei er : String) (preList : List HFunc) :
      Option (SccpIntParam.IntParamTable × List SccpIntParam.FuncWit) :=
    let secI : HSection := ⟨postM, ei, []⟩
    let secR : HSection := ⟨postM, er, []⟩
    let fullIP := (SccpIntParam.inferIP secR preList).filter fun (nm, _) => nm != ei && nm != er
    let minIP := fullIP.filter fun (nm, _) => preList.any (·.name == nm)
    let tryIP (ip : SccpIntParam.IntParamTable) :
        Option (SccpIntParam.IntParamTable × List SccpIntParam.FuncWit) :=
      if ip.isEmpty then none
      else
        let mkWit (f : HFunc) : Option SccpIntParam.FuncWit :=
          match postM.func? f.name with
          | none => none
          | some f' =>
            if f' == f then none
            else
              let C := SccpIntParam.classOfP (SccpIntParam.ipAt ip f.name) f
              let L := SccpIntParam.inferIntL f f' C
              let g := if L.isEmpty then f else SccpAlias.dropLost (ImmFold.mapFuncM L f) f'
              let dom? : Option Steps.DomTree :=
                if !L.isEmpty && f.blocks.length >= 12 then some (stripEuler f.dom) else none
              let tw? : Option SccpIntParam.TailWit :=
                if f' == g then some .eq
                else if GepFold.checkFunc postM.structs g f' then some .gepFold
                else
                  let L2 := SccpAlias.aliasesOf g f'
                  let d2? : Option Steps.DomTree :=
                    if g.blocks.length >= 12 then some (stripEuler g.dom) else none
                  let cands : List SccpIntParam.TailWit :=
                    (match d2? with
                     | some T => [.sccpW false L2 (some T), .sccpW true L2 (some T)]
                     | none => []) ++
                    [.sccpW false L2 none, .sccpW true L2 none]
                  cands.find? fun tw => SccpIntParam.checkTailWit postM.structs postM.globals g f' tw
              tw?.map fun tw => { name := f.name, L, dom?, tail := tw }
        let wits := preList.filterMap mkWit
        if SccpIntParam.secCheckWitness ip wits secI preList &&
           SccpIntParam.secCheckWitness ip wits secR preList then
          some (ip, wits)
        else none
    match tryIP minIP with
    | some r => some r
    | none => tryIP fullIP

  let pushMod (m : HModule) (st : FnStore) (ms : Array (List Nat)) : Nat × FnStore × Array (List Nat) :=
    let (ids, st') := st.internList m.funcs
    (ms.size, st', ms.push ids)

  let (mEndIdx, st1, ms1) := pushMod M.module st modStates
  st := st1; modStates := ms1
  let mut curM := M.module
  let mut curMIdx := mEndIdx

  for p in mo.reverse do
    if p.isEmpty then continue
    match p.step with
    | .unread r => throw (IO.userError s!"unread ModOpt pass {p.name}: {r}")
    | .step c =>
      unless c.added.isEmpty do
        throw (IO.userError s!"unsupported added funcs in pass {p.name}")
      let ds := c.dropped.runtime
      let inlOpt : Option Group.Sub :=
        match p.name == "inline", c.steps with
        | true, [s0] => if !s0.facts.sites.isEmpty then some s0 else none
        | _, _ => none
      if let some s0 := inlOpt then
        let sites := s0.facts.sites
        let mBefore := (Prune.addFuncs ⟨curM, M.runtimeEntry, []⟩ ds).module.updateF s0.changed.runtime
        -- Replay inline offline to get cost-weighted chunk boundaries, per-chunk DomTree witnesses, and M_mid.
        -- With DomTree witnesses + scoped chunk imports, simple sites are cheap while .full sites are weighted higher.
        let blkBudget := Nat.max 250 (chunkSize * 85)
        let maxSitesPerChunk := 22
        let mut curInl := mBefore
        let mut curOk : List String := []
        let mut bMods : Array (Nat × List Nat) := #[]
        let mut bOks : Array (Nat × List String) := #[]
        let mut chunkDoms : Array (List (String × Steps.DomTree)) := #[]
        let (ids0, st') := st.internList curInl.funcs
        st := st'
        bMods := bMods.push (0, ids0)
        bOks := bOks.push (0, curOk)
        let mut curChunkSites : Nat := 0
        let mut curChunkBlks : Nat := 0
        let mut curChunkDoms : Array (String × Steps.DomTree) := #[]
        let mut curChunkDomNames : Std.HashMap String Unit := {}
        for (site, k) in sites.zipIdx do
          let callerFn? := curInl.func? site.caller
          let calleeFn? := curInl.func? site.callee
          let callerBlks := match callerFn? with | some f => f.blocks.length | none => 1
          let calleeBlks := match calleeFn? with | some f => f.blocks.length | none => 1
          let calleeNew := !curOk.any (nameEq · site.callee)
          let callerNew := !curOk.any (nameEq · site.caller)
          let domConflict :=
            (calleeNew && curChunkDomNames.contains site.callee) ||
            (callerNew && curChunkDomNames.contains site.caller)
          let shapeMult := if site.shape == .full then 2 else 1
          let callerCost := if callerNew then callerBlks else Nat.max 1 (callerBlks / 3)
          let calleeCost := shapeMult * (if calleeNew then calleeBlks else Nat.max 1 (calleeBlks / 3))
          let siteBlks := Nat.max 1 (callerCost + calleeCost)
          if curChunkSites > 0 && (domConflict || curChunkBlks + siteBlks > blkBudget || curChunkSites >= maxSitesPerChunk) then
            let (idsK, st') := st.internList curInl.funcs
            st := st'
            bMods := bMods.push (k, idsK)
            bOks := bOks.push (k, curOk)
            chunkDoms := chunkDoms.push curChunkDoms.toList
            curChunkSites := 0
            curChunkBlks := 0
            curChunkDoms := #[]
            curChunkDomNames := {}
          if calleeNew && !curChunkDomNames.contains site.callee then
            if let some g := calleeFn? then
              if g.blocks.length >= 12 then
                curChunkDoms := curChunkDoms.push (g.name, stripEuler g.dom)
                curChunkDomNames := curChunkDomNames.insert g.name ()
          if callerNew && !curChunkDomNames.contains site.caller then
            if let some f := callerFn? then
              if f.blocks.length >= 12 then
                curChunkDoms := curChunkDoms.push (f.name, stripEuler f.dom)
                curChunkDomNames := curChunkDomNames.insert f.name ()
          match Inline.site curInl curOk site with
          | .error e => throw (IO.userError s!"inline pre-flight failed at site {k}: {e}")
          | .ok (m', ok') =>
            curInl := m'
            curOk := ok'
            curChunkSites := curChunkSites + 1
            curChunkBlks := curChunkBlks + siteBlks
        if sites.length > 0 then
          let (idsEnd, st') := st.internList curInl.funcs
          st := st'
          bMods := bMods.push (sites.length, idsEnd)
          bOks := bOks.push (sites.length, curOk)
          chunkDoms := chunkDoms.push curChunkDoms.toList
        let mMid := curInl
        let mMidIdx ← do
          if mMid.funcs == curM.funcs then pure curMIdx
          else
            unless Select.funcsSubB mMid curM do
              throw (IO.userError s!"inline drop funcsSubB failed on pass {p.name}")
            let (idxMid, st', ms') := pushMod mMid st modStates
            st := st'; modStates := ms'
            transRev := (.sub s!"inlDrop_{inlCount}" idxMid curMIdx) :: transRev
            pure idxMid
        let (mBefIdx, st', ms') := pushMod mBefore st modStates
        st := st'; modStates := ms'
        transRev := (.inline inlCount mBefIdx mMidIdx sites bMods bOks chunkDoms) :: transRev
        inlCount := inlCount + 1
        curM := mBefore
        curMIdx := mBefIdx
      else
        -- Handle dropped functions first (closest to curM)
        if !ds.isEmpty then
          let mDrop : HModule := { curM with funcs := curM.funcs ++ ds }
          unless Select.funcsSubB mDrop curM do
            throw (IO.userError s!"drop funcsSubB failed on pass {p.name}")
          let (idxDrop, st', ms') := pushMod mDrop st modStates
          st := st'; modStates := ms'
          transRev := (.sub s!"drop_{transRev.length}" idxDrop curMIdx) :: transRev
          curM := mDrop
          curMIdx := idxDrop
        -- Handle sub-steps backwards (c.steps is in forward order!)
        for sub in c.steps.reverse do
          if sub.changed.isEmpty then continue
          let preList := sub.changed.runtime
          if p.name == "dead_arg_elim" then
            unless SigOpt.secCheckUpdate ⟨curM, M.initEntry, []⟩ preList &&
                SigOpt.secCheckUpdate ⟨curM, M.runtimeEntry, []⟩ preList do
              throw (IO.userError s!"pre-flight failed in {p.name}: SigOpt refused")
            let mPrev := curM.update preList
            let (preIds, st') := st.internList preList
            st := st'
            let (idxPrev, st', ms') := pushMod mPrev st modStates
            st := st'; modStates := ms'
            transRev := (.sigOpt sigCount idxPrev curMIdx preIds) :: transRev
            sigCount := sigCount + 1
            curM := mPrev
            curMIdx := idxPrev
          else
            let mPrev := curM.update preList
            -- Pair changed slots
            let mut byRel : List (RelKind × List (Nat × Nat × HFunc × HFunc × PairArm)) := []
            let mut needCut := false
            let mut sccpIntFailed : List HFunc := []
            let mut firstSccpErr : String := ""
            for (fPre, idx) in mPrev.funcs.zipIdx do
              let fPost := curM.funcs[idx]!
              if fPre == fPost then continue
              match solvePairArm M.module.structs M.module.globals commonSyms sub.kind sub.facts fPre fPost st with
              | .ok (arm, st') =>
                st := st'
                let rk := arm.relKind
                if rk == .funcSimVSyms then usesSyms := true
                let (preId, st') := st.intern fPre
                let (postId, st') := st'.intern fPost
                st := st'
                let itemId := pairItems.size
                pairItems := pairItems.push { id := itemId, preId, postId, blks := fPre.blocks.length, arm }
                match byRel.find? (·.1 == rk) with
                | some _ =>
                  byRel := byRel.map fun (r, xs) => if r == rk then (r, xs ++ [(idx, itemId, fPre, fPost, arm)]) else (r, xs)
                | none =>
                  byRel := byRel ++ [(rk, [(idx, itemId, fPre, fPost, arm)])]
              | .error msg =>
                if sub.kind == "cfg_cleanup" then needCut := true
                else if sub.kind == "sccp_fold" then
                  sccpIntFailed := sccpIntFailed ++ [fPre]
                  if firstSccpErr.isEmpty then firstSccpErr := msg
                else throw (IO.userError s!"pre-flight failed in {p.name}/{sub.kind}: {msg}")
            if needCut then
              unless CleanupCut.secCheckUpdate ⟨curM, M.runtimeEntry, []⟩ preList do
                throw (IO.userError s!"pre-flight failed in {p.name}/cfg_cleanup: CleanupCut refused")
              let (preIds, st') := st.internList preList
              st := st'
              let (idxPrev, st', ms') := pushMod mPrev st modStates
              st := st'; modStates := ms'
              transRev := (.cleanupCut cutCount idxPrev curMIdx preIds) :: transRev
              cutCount := cutCount + 1
              curM := mPrev
              curMIdx := idxPrev
            else if !sccpIntFailed.isEmpty then
              -- First try applying byRel and running SccpIntParam only on sccpIntFailed; fallback to full preList on curM.
              let mut simArr := curM.funcs.toArray
              for (_, entries) in byRel.reverse do
                for (slotIdx, _, fPre, _, _) in entries do
                  simArr := simArr.set! slotIdx fPre
              let simRunM : HModule := { curM with funcs := simArr.toList }
              match solveSccpInt simRunM M.initEntry M.runtimeEntry sccpIntFailed with
              | some (ip, wits) =>
                let mut runM := curM
                let mut runIdx := curMIdx
                for (rk, entries) in byRel.reverse do
                  let mut fArr := runM.funcs.toArray
                  let mut slots : List (Nat × Nat) := []
                  for (slotIdx, itemId, fPre, _, _) in entries do
                    fArr := fArr.set! slotIdx fPre
                    slots := slots ++ [(slotIdx, itemId)]
                  let stepM : HModule := { runM with funcs := fArr.toList }
                  let (idxStep, st', ms') := pushMod stepM st modStates
                  st := st'; modStates := ms'
                  transRev := (.rel rk idxStep runIdx slots) :: transRev
                  runM := stepM
                  runIdx := idxStep
                let (preIds, st') := st.internList sccpIntFailed
                st := st'
                let (idxPrev, st', ms') := pushMod (runM.update sccpIntFailed) st modStates
                st := st'; modStates := ms'
                transRev := (.sccpInt sccpIntCount idxPrev runIdx preIds ip wits) :: transRev
                sccpIntCount := sccpIntCount + 1
                curM := runM.update sccpIntFailed
                curMIdx := idxPrev
              | none =>
                match solveSccpInt curM M.initEntry M.runtimeEntry preList with
                | some (ip, wits) =>
                  let (preIds, st') := st.internList preList
                  st := st'
                  let (idxPrev, st', ms') := pushMod mPrev st modStates
                  st := st'; modStates := ms'
                  transRev := (.sccpInt sccpIntCount idxPrev curMIdx preIds ip wits) :: transRev
                  sccpIntCount := sccpIntCount + 1
                  curM := mPrev
                  curMIdx := idxPrev
                | none =>
                  throw (IO.userError s!"pre-flight failed in {p.name}/{sub.kind}: {firstSccpErr} (SccpIntParam also refused)")
            else if !byRel.isEmpty then
              -- Apply each relation group cleanly (in reverse order since we walk backward)
              let mut runM := curM
              let mut runIdx := curMIdx
              for (rk, entries) in byRel.reverse do
                let mut fArr := runM.funcs.toArray
                let mut slots : List (Nat × Nat) := []
                for (slotIdx, itemId, fPre, _, _) in entries do
                  fArr := fArr.set! slotIdx fPre
                  slots := slots ++ [(slotIdx, itemId)]
                let stepM : HModule := { runM with funcs := fArr.toList }
                let (idxStep, st', ms') := pushMod stepM st modStates
                st := st'; modStates := ms'
                transRev := (.rel rk idxStep runIdx slots) :: transRev
                runM := stepM
                runIdx := idxStep
              curM := runM
              curMIdx := runIdx

  -- Connect U.module to curM (M_0)
  let (mUIdx, st', ms') := pushMod U.module st modStates
  st := st'; modStates := ms'
  unless Select.funcsSubB U.module curM do
    throw (IO.userError "pre-flight failed: Select.funcsSubB U.module M_0")
  if U.module.funcs != curM.funcs then
    transRev := (.sub "selectU" mUIdx curMIdx) :: transRev
  else
    -- U.module == curM, replace first target with mUIdx via sub
    transRev := (.sub "selectU" mUIdx curMIdx) :: transRev

  let transitions := transRev
  IO.println s!"pre-flight OK: {name} slice3g ({transitions.length} transitions, {pairItems.size} fn-steps, {st.arr.size} unique HFuncs, {inlCount} inline passes)"

  -- 3. Emit Layer 0: ModDecls.lean + ModFns_0..S.lean + ModDoms_0..D.lean + ModMeta.lean
  writeOut outDir "ModDecls.lean" <|
    "import Fe.Sonatina.H.Syntax\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H\n\n" ++
    s!"noncomputable def mStructs : List (String × List Ty) :=\n  {fmtList rep M.module.structs}\n\n" ++
    s!"noncomputable def mGlobals : List HGlobal :=\n  {fmtList rep M.module.globals}\n\n" ++
    s!"noncomputable def mLim : Option Nat := {rep M.module.fixedLimit}\n\n" ++
    s!"noncomputable def mSyms : List String :=\n  {fmtList fmtStr commonSyms}\n\n" ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "ModDecls" "0" "light" [])

  -- Name-clustered ModFns sharding (LPT bin-packing by block count) so all pass versions of a
  -- function share a single shard, maximizing intra-shard HBlock deduplication and cutting leaf
  -- import fan-in.
  let fnShardSize := 100
  let totalModBlks := st.arr.foldl (fun acc f => acc + f.blocks.length) 0
  let numFnShards := Nat.max 1 (Nat.max ((st.arr.size + fnShardSize - 1) / fnShardSize) ((totalModBlks + 3499) / 3500))
  let mut nameGroups : Array (Nat × Array Nat) := #[]
  for (_, entries) in st.buckets.toList do
    let idxs := (entries.map (·.2)).toArray.qsort (· < ·)
    -- Split only extreme single-function groups (> 8000 raw blocks) in version order
    let mut cur : Array Nat := #[]
    let mut curB : Nat := 0
    for idx in idxs do
      let b := st.arr[idx]!.blocks.length
      if !cur.isEmpty && curB + b > 8000 then
        nameGroups := nameGroups.push (curB, cur)
        cur := #[idx]
        curB := b
      else
        cur := cur.push idx
        curB := curB + b
    if !cur.isEmpty then nameGroups := nameGroups.push (curB, cur)
  let nameGroupsSorted := nameGroups.qsort fun a b => a.1 > b.1
  let mut shardLoad : Array Nat := Array.replicate numFnShards 0
  let mut shardFns : Array (Array Nat) := Array.replicate numFnShards #[]
  let mut fnShard : Array Nat := Array.replicate st.arr.size 0
  for (gBlks, gIdxs) in nameGroupsSorted do
    let mut bestSh : Nat := 0
    let mut bestLoad : Nat := shardLoad[0]!
    for sh in [1:numFnShards] do
      let ld := shardLoad[sh]!
      if ld < bestLoad then
        bestSh := sh
        bestLoad := ld
    shardLoad := shardLoad.set! bestSh (bestLoad + gBlks)
    let mut arr := shardFns[bestSh]!
    for idx in gIdxs do
      arr := arr.push idx
      fnShard := fnShard.set! idx bestSh
    shardFns := shardFns.set! bestSh arr
  let shardOf (fnIdx : Nat) : Nat := fnShard[fnIdx]!
  let mut modFnsNames : List String := []
  for sh in List.range numFnShards do
    let idxs := (shardFns[sh]!).qsort (· < ·)
    if idxs.isEmpty then continue
    let mName := s!"ModFns_{sh}"
    modFnsNames := modFnsNames ++ [mName]
    let mut body :=
      "import Fe.Sonatina.H.Syntax\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina Fe.Sonatina.H\n\n"
    -- Intra-shard HBlock deduplication: share blocks appearing >= 2 times across pass versions.
    let mut blkCnt : Std.HashMap String Nat := {}
    for k in idxs do
      for b in st.arr[k]!.blocks do
        let s := fmtHBlock b
        blkCnt := blkCnt.insert s (blkCnt.getD s 0 + 1)
    let mut blkId : Std.HashMap String String := {}
    let mut nextB : Nat := 0
    for k in idxs do
      for b in st.arr[k]!.blocks do
        let s := fmtHBlock b
        if blkCnt.getD s 0 ≥ 2 && !blkId.contains s then
          let nm := s!"b_{sh}_{nextB}"
          nextB := nextB + 1
          blkId := blkId.insert s nm
          body := body ++ s!"private noncomputable def {nm} : HBlock :=\n  {s}\n\n"
    for k in idxs do
      let f := st.arr[k]!
      let fmtB (b : HBlock) : String :=
        let s := fmtHBlock b
        blkId.getD s s
      let fExpr := s!"HFunc.mk {fmtStr f.name} {fmtList (fmtPair toString fmtTy) f.params} {fmtList fmtTy f.rets} {fmtList fmtB f.blocks}"
      body := body ++ s!"noncomputable def mfn_{k} : HFunc :=\n  {fExpr}\n\n"
    body := body ++ s!"end {ns}\n"
    writeOut outDir s!"{mName}.lean" body
    manifestEntries := manifestEntries.push (fmtManifestEntry mName "0" "light" [])

  -- Deduplicate all witness DomTrees into lightweight Layer-0 ModDoms_0..D modules so each unique
  -- DomTree trie is elaborated once in parallel with ModFns instead of repeatedly in Layer-1 leaves.
  let mut domMap : Std.HashMap String Nat := {}
  let mut domArr : Array String := #[]
  let internDom (dm : Std.HashMap String Nat) (da : Array String) (T : Steps.DomTree) :
      Std.HashMap String Nat × Array String :=
    let s := fmtDomTreeCompact T
    if dm.contains s then (dm, da)
    else (dm.insert s da.size, da.push s)
  for it in pairItems do
    for T in it.arm.domTrees do
      let (dm', da') := internDom domMap domArr T
      domMap := dm'; domArr := da'
  for tr in transitions do
    match tr with
    | .inline _ _ _ _ _ _ chunkDoms =>
      for domsC in chunkDoms do
        for (_, T) in domsC do
          let (dm', da') := internDom domMap domArr T
          domMap := dm'; domArr := da'
    | _ => pure ()
  let totalDomBytes := domArr.foldl (fun acc s => acc + s.length) 0
  let numDomShards := if domArr.isEmpty then 0 else Nat.max 1 ((totalDomBytes + 299999) / 300000)
  let mut domShard : Array Nat := Array.replicate domArr.size 0
  if numDomShards > 0 then
    let mut domIdxBySize : Array (Nat × Nat) := #[]
    for k in List.range domArr.size do
      domIdxBySize := domIdxBySize.push (domArr[k]!.length, k)
    let domSorted := domIdxBySize.qsort fun a b => a.1 > b.1
    let mut dLoad : Array Nat := Array.replicate numDomShards 0
    let mut dBuckets : Array (Array Nat) := Array.replicate numDomShards #[]
    for (sz, k) in domSorted do
      let mut bestSh : Nat := 0
      let mut bestLd : Nat := dLoad[0]!
      for sh in [1:numDomShards] do
        let ld := dLoad[sh]!
        if ld < bestLd then
          bestSh := sh
          bestLd := ld
      dLoad := dLoad.set! bestSh (bestLd + sz)
      dBuckets := dBuckets.set! bestSh ((dBuckets[bestSh]!).push k)
      domShard := domShard.set! k bestSh
    for sh in List.range numDomShards do
      let ks := (dBuckets[sh]!).qsort (· < ·)
      if ks.isEmpty then continue
      let dName := s!"ModDoms_{sh}"
      let mut dBody :=
        "import Fe.Sonatina.Steps.Dom\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina\n\n"
      for k in ks do
        dBody := dBody ++ s!"noncomputable def mdom_{k} : Steps.DomTree :=\n  {domArr[k]!}\n\n"
      dBody := dBody ++ s!"end {ns}\n"
      writeOut outDir s!"{dName}.lean" dBody
      manifestEntries := manifestEntries.push (fmtManifestEntry dName "0" "light" [])
  let domIdOf (T : Steps.DomTree) : Nat := domMap.getD (fmtDomTreeCompact T) 0
  let domRef (T : Steps.DomTree) : String := s!"mdom_{domIdOf T}"
  let emitDomShardsImp (Ts : List Steps.DomTree) : List String × String :=
    let shs := (Ts.map fun T => domShard[domIdOf T]!).eraseDups
    let names := shs.map fun s => s!"ModDoms_{s}"
    let lines := if names.isEmpty then "" else "\n" ++ String.intercalate "\n" (names.map imp)
    (names, lines)

  let mut metaBody :=
    "import Fe.Sonatina.Stage3.Steps.SelectCheck\n" ++
    s!"{imp "ModDecls"}\n" ++
    String.intercalate "\n" (modFnsNames.map imp) ++ "\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n"
  for (ids, k) in modStates.toList.zipIdx do
    let refs := fmtList (fun i => s!"mfn_{i}") ids
    metaBody := metaBody ++ s!"noncomputable def mmod_{k} : HModule := \{ structs := mStructs, funcs := {refs}, fixedLimit := mLim, globals := mGlobals }\n"
  metaBody := metaBody ++
    s!"\nnoncomputable def unopt : Select.Handover := \{ module := mmod_{mUIdx}, initEntry := {fmtStr U.initEntry}, runtimeEntry := {fmtStr U.runtimeEntry} }\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "ModMeta.lean" metaBody
  manifestEntries := manifestEntries.push (fmtManifestEntry "ModMeta" "0" "light" ("ModDecls" :: modFnsNames))

  -- 4. Emit Layer 1: batched pair checks, inline chunks, sub checks, sigopt/cut checks
  -- Map pairItemId -> (leafModName, proofExprInModOptChain)
  let mut pairLeafMod : Std.HashMap Nat String := {}
  let mut pairProofExpr : Std.HashMap Nat String := {}
  let mut modChainDeps : Array String := #["ModMeta", "PipeData", "Code"]
  let mut usedSoundImports : Std.HashMap String Unit := {}

  -- Bucket pairItems by arm.bucket
  let mut buckets : Std.HashMap String (Array PairItem) := {}
  for item in pairItems do
    let b := item.arm.bucket
    buckets := buckets.insert b ((buckets.getD b #[]).push item)

  let emitShardsImp (fnIds : List Nat) : List String × String :=
    let shs := (fnIds.map shardOf).eraseDups
    let names := shs.map fun s => s!"ModFns_{s}"
    (names, String.intercalate "\n" (names.map imp))

  let emitPairBody (item : PairItem) : String × String :=
    let p := s!"mfn_{item.preId}"
    let q := s!"mfn_{item.postId}"
    let id := item.id
    match item.arm with
    | .adceNorm doms =>
      if doms.isEmpty then
        (s!"theorem p_{id} : Cfg.AdceNorm.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
         s!"fun c I hc hg => Cfg.AdceNorm.checkFunc_sound p_{id} c I hc hg")
      else
        (s!"theorem p_{id} : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals {fmtList domRef doms} {p} {q} = true := by\n  decide +kernel\n\n",
         s!"fun c I hc hg => Cfg.AdceNorm.checkFuncWithDom_sound p_{id} c I hc hg")
    | .merge =>
      (s!"theorem p_{id} : Cfg.checkMergeH {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I _ _ _ => FuncSim.ofEqSub (Cfg.mergeH_funcSim p_{id} S.ctx I)")
    | .trivPhi =>
      (s!"theorem p_{id} : TrivPhi.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (TrivPhi.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .cleanupX L f2Id f3Id dom? =>
      let f2 := s!"mfn_{f2Id}"; let f3 := s!"mfn_{f3Id}"
      match dom? with
      | some T =>
        (s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : CleanupX.checkWitnessWithDom mStructs mGlobals {domRef T} {p} {q} wL_{id} {f2} {f3} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (CleanupX.checkWitnessWithDom_sound p_{id} S I hs hg)")
      | none =>
        (s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : CleanupX.checkWitness mStructs mGlobals {p} {q} wL_{id} {f2} {f3} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (CleanupX.checkWitness_sound p_{id} S I hs hg)")
    | .brCanon =>
      (s!"theorem p_{id} : BrCanon.checkFunc {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun c I _ _ => BrCanon.checkFunc_sound p_{id} c I")
    | .brCanonX f1Id f2Id dom? =>
      let f1 := s!"mfn_{f1Id}"; let f2 := s!"mfn_{f2Id}"
      match dom? with
      | some T =>
        (s!"theorem p_{id} : BrCanonX.checkWitnessWithDom mStructs mGlobals {domRef T} {p} {q} {f1} {f2} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => BrCanonX.checkWitnessWithDom_sound p_{id} S.ctx I hs hg")
      | none =>
        (s!"theorem p_{id} : BrCanonX.checkWitness mStructs mGlobals {p} {q} {f1} {f2} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => BrCanonX.checkWitness_sound p_{id} S.ctx I hs hg")
    | .aggAlias L dom? =>
      let w := s!"wL_{id}"
      match dom? with
      | some T =>
        (s!"noncomputable def {w} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : AggAlias.checkWitnessWithDom mStructs mGlobals {domRef T} {p} {q} {w} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (AggAlias.checkWitnessWithDom_sound p_{id} S.ctx I hs hg)")
      | none =>
        (s!"noncomputable def {w} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : AggAlias.checkWitness mStructs mGlobals {p} {q} {w} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (AggAlias.checkWitness_combined_sound p_{id} S.ctx I hs hg)")
    | .aggEnumSplit L dom? =>
      let w := s!"wL_{id}"
      match dom? with
      | some T =>
        (s!"noncomputable def {w} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : AggEnumSplit.checkWitnessWithDom mStructs mGlobals {domRef T} {p} {q} {w} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (AggEnumSplit.checkWitnessWithDom_sound p_{id} S.ctx I hs hg)")
      | none =>
        (s!"noncomputable def {w} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : AggEnumSplit.checkWitness mStructs mGlobals {p} {q} {w} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (AggEnumSplit.checkWitness_sound p_{id} S.ctx I hs hg)")
    | .aggSplit =>
      (s!"theorem p_{id} : AggSplit.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (AggSplit.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .aggComb =>
      (s!"theorem p_{id} : AggComb.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (AggComb.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .gepFold =>
      (s!"theorem p_{id} : GepFold.checkFunc mStructs {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs _ _ => FuncSim.ofEqSub (GepFold.checkFunc_sound p_{id} S.ctx I hs)")
    | .objLs kf1 kf2 kf3 kf4 kX kR kL kAliasL kD dom2? dom4 =>
      let f1 := s!"mfn_{kf1}"; let f2 := s!"mfn_{kf2}"; let f3 := s!"mfn_{kf3}"; let f4 := s!"mfn_{kf4}"
      let (wRHelpers, wRExpr) := emitObjLsEntryDefs s!"wR_{id}" kR
      let pAStmt :=
        s!"theorem p_{id}_A : ObjLs.checkHopA mStructs mGlobals {p} {q} {f1} {f2} wX_{id} wR_{id} wL_{id} = true := by decide +kernel\n"
      let (p7Stmt, aggSound) := match dom2? with
        | some T =>
          (s!"theorem p_{id}_7 : AggAlias.checkWitnessWithDom mStructs mGlobals {domRef T} {f2} {f3} wAL_{id} = true := by decide +kernel\n",
           "AggAlias.checkWitnessWithDom_sound")
        | none =>
          (s!"theorem p_{id}_7 : AggAlias.checkWitness mStructs mGlobals {f2} {f3} wAL_{id} = true := by decide +kernel\n",
           "AggAlias.checkWitness_combined_sound")
      let p11Stmt := if dom4.isEmpty then
        s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFunc mStructs mGlobals {f4} {q} = true := by decide +kernel\n\n"
      else
        s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals {fmtList domRef dom4} {f4} {q} = true := by decide +kernel\n\n"
      let adceNormSound := if dom4.isEmpty then "Cfg.AdceNorm.checkFunc_sound" else "Cfg.AdceNorm.checkFuncWithDom_sound"
      let defs :=
        s!"noncomputable def wX_{id} : List (Nat × Nat) :=\n  {fmtList rep kX}\n" ++
        wRHelpers ++
        s!"noncomputable def wR_{id} : Cfg.MemAvail.Entry :=\n  {wRExpr}\n" ++
        s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep kL}\n" ++
        s!"noncomputable def wAL_{id} : List (Nat × Operand) :=\n  {fmtList rep kAliasL}\n" ++
        s!"noncomputable def wD_{id} : List Nat :=\n  {fmtList rep kD}\n\n" ++
        pAStmt ++ p7Stmt ++
        s!"theorem p_{id}_10 : LsDead.deadOk mStructs wD_{id} {f3} {f4} = true := by decide +kernel\n" ++
        p11Stmt
      let pf :=
        s!"⟨{f3}, {f4}, rfl, rfl, " ++
        s!"fun c I hc hg => (ObjLs.witnessHopVFast p_{id}_A c I hc hg ({aggSound} p_{id}_7 c I hc hg)).toVO, " ++
        s!"fun _ _ hc _ => LsDeadSim.deadOk_sound (hc.symm ▸ p_{id}_10), " ++
        s!"fun c I hc hg => {adceNormSound} p_{id}_11 c I hc hg⟩"
      (defs, pf)
    | .objSplit kfs kf1 kf2 kf3 kfcov kf4 kX kR kL kAliasL kD dom2? dom4 spEq aEq covEq =>
      let fs := s!"mfn_{kfs}"; let f1 := s!"mfn_{kf1}"; let f2 := s!"mfn_{kf2}"
      let f3 := s!"mfn_{kf3}"; let fcov := s!"mfn_{kfcov}"; let f4 := s!"mfn_{kf4}"
      let pSpStmt := if spEq then "" else
        s!"theorem p_{id}_Sp : ObjSplit.splitOk mStructs {p} {fs} = true := by decide +kernel\n"
      let pAStmt := if aEq then "" else
        s!"theorem p_{id}_A : ObjLs.checkHopA mStructs mGlobals {fs} {q} {f1} {f2} wX_{id} wR_{id} wL_{id} = true := by decide +kernel\n"
      let (p7Stmt, aggSound) := match dom2? with
        | some T =>
          (s!"theorem p_{id}_7 : AggAlias.checkWitnessWithDom mStructs mGlobals {domRef T} {f2} {f3} wAL_{id} = true := by decide +kernel\n",
           "AggAlias.checkWitnessWithDom_sound")
        | none =>
          (s!"theorem p_{id}_7 : AggAlias.checkWitness mStructs mGlobals {f2} {f3} wAL_{id} = true := by decide +kernel\n",
           "AggAlias.checkWitness_combined_sound")
      let pCovStmt := if covEq then "" else
        s!"theorem p_{id}_Cov : LsCover.covOk mStructs {f3} {fcov} = true := by decide +kernel\n"
      let p11Stmt := if dom4.isEmpty then
        s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFunc mStructs mGlobals {f4} {q} = true := by decide +kernel\n\n"
      else
        s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals {fmtList domRef dom4} {f4} {q} = true := by decide +kernel\n\n"
      let adceNormSound := if dom4.isEmpty then "Cfg.AdceNorm.checkFunc_sound" else "Cfg.AdceNorm.checkFuncWithDom_sound"
      let aDefs := if aEq then "" else
        let (wRHelpers, wRExpr) := emitObjLsEntryDefs s!"wR_{id}" kR
        s!"noncomputable def wX_{id} : List (Nat × Nat) :=\n  {fmtList rep kX}\n" ++
        wRHelpers ++
        s!"noncomputable def wR_{id} : Cfg.MemAvail.Entry :=\n  {wRExpr}\n" ++
        s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep kL}\n"
      let defs :=
        aDefs ++
        s!"noncomputable def wAL_{id} : List (Nat × Operand) :=\n  {fmtList rep kAliasL}\n" ++
        s!"noncomputable def wD_{id} : List Nat :=\n  {fmtList rep kD}\n\n" ++
        pSpStmt ++ pAStmt ++ p7Stmt ++ pCovStmt ++
        s!"theorem p_{id}_10 : LsDead.deadOk mStructs wD_{id} {fcov} {f4} = true := by decide +kernel\n" ++
        p11Stmt
      let spPf := if spEq then "(Or.inl rfl)" else s!"(Or.inr p_{id}_Sp)"
      let aPf := if aEq then "(Or.inl rfl)" else s!"(Or.inr p_{id}_A)"
      let covPf := if covEq then "(Or.inl rfl)" else s!"(Or.inr p_{id}_Cov)"
      let pf :=
        s!"⟨{fcov}, {f4}, rfl, rfl, " ++
        s!"fun c I hc hg => (ObjSplit.witnessHopV {spPf} {aPf} c I hc hg ({aggSound} p_{id}_7 c I hc hg) {covPf}).toVO, " ++
        s!"fun _ _ hc _ => LsDeadSim.deadOk_sound (hc.symm ▸ p_{id}_10), " ++
        s!"fun c I hc hg => {adceNormSound} p_{id}_11 c I hc hg⟩"
      (defs, pf)
    | .rangeR L R RW dom? dom2? =>
      let hdr :=
        s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n" ++
        s!"noncomputable def wR_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint R}\n" ++
        s!"noncomputable def wRW_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RW}\n\n"
      match dom?, dom2? with
      | some T, some T₂ =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessRWithDoms mStructs mGlobals {domRef T} {domRef T₂} {p} {q} wL_{id} wR_{id} wRW_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessRWithDoms_sound p_{id} S.ctx I hs hg hcf")
      | some T, none =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessRWithDom mStructs mGlobals {domRef T} {p} {q} wL_{id} wR_{id} wRW_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessRWithDom_sound p_{id} S.ctx I hs hg hcf")
      | none, some T₂ =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessRWithTailDom mStructs mGlobals {domRef T₂} {p} {q} wL_{id} wR_{id} wRW_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessRWithTailDom_sound p_{id} S.ctx I hs hg hcf")
      | none, none =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessR mStructs mGlobals {p} {q} wL_{id} wR_{id} wRW_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessR_sound p_{id} S.ctx I hs hg hcf")
    | .rangeZ L RI RW RZ dom? dom2? =>
      let hdr :=
        s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n" ++
        s!"noncomputable def wRI_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RI}\n" ++
        s!"noncomputable def wRW_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RW}\n" ++
        s!"noncomputable def wRZ_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RZ}\n\n"
      match dom?, dom2? with
      | some T, some T₂ =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessZWithDoms mStructs mGlobals {domRef T} {domRef T₂} {p} {q} wL_{id} wRI_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessZWithDoms_sound p_{id} S.ctx I hs hg hcf")
      | some T, none =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessZWithDom mStructs mGlobals {domRef T} {p} {q} wL_{id} wRI_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessZWithDom_sound p_{id} S.ctx I hs hg hcf")
      | none, some T₂ =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessZWithTailDom mStructs mGlobals {domRef T₂} {p} {q} wL_{id} wRI_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessZWithTailDom_sound p_{id} S.ctx I hs hg hcf")
      | none, none =>
        (hdr ++
         s!"theorem p_{id} : BranchPrune.checkWitnessZ mStructs mGlobals {p} {q} wL_{id} wRI_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => BranchPrune.checkWitnessZ_sound p_{id} S.ctx I hs hg hcf")
    | .cae midId vals flags R RW RZ dom? =>
      let mf := s!"mfn_{midId}"
      let hdr :=
        s!"noncomputable def wV_{id} : List (Nat × Operand) :=\n  {fmtList rep vals}\n" ++
        s!"noncomputable def wF_{id} : List (Nat × Operand) :=\n  {fmtList rep flags}\n" ++
        s!"noncomputable def wR_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint R}\n" ++
        s!"noncomputable def wRW_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RW}\n" ++
        s!"noncomputable def wRZ_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RZ}\n\n"
      match dom? with
      | some TD =>
        (hdr ++
         s!"theorem p_{id} : Cae.checkWitnessWithDom mStructs mGlobals {domRef TD} {p} {q} {mf} wV_{id} wF_{id} wR_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => Cae.checkWitnessWithDom_sound p_{id} S.ctx I hs hg hcf")
      | none =>
        (hdr ++
         s!"theorem p_{id} : Cae.checkWitness mStructs mGlobals {p} {q} {mf} wV_{id} wF_{id} wR_{id} wRW_{id} wRZ_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg hcf => Cae.checkWitness_sound p_{id} S.ctx I hs hg hcf")
    | .hop W dom? =>
      match dom? with
      | some T =>
        (s!"noncomputable def wH_{id} : Cfg.Hop.Witness :=\n  {fmtHopWitness W}\n\n" ++
         s!"theorem p_{id} : Hop.checkPairHopKbWithDom {domRef T} {p} {q} wH_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I _ _ _ => FuncSim.ofEqSub (Hop.checkPairHopKbWithDom_sound p_{id} S.ctx I)")
      | none =>
        (s!"noncomputable def wH_{id} : Cfg.Hop.Witness :=\n  {fmtHopWitness W}\n\n" ++
         s!"theorem p_{id} : Hop.checkPairHopKb {p} {q} wH_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I _ _ _ => FuncSim.ofEqSub (Hop.checkPairHopKb_sound p_{id} S.ctx I)")
    | .sccpW useIntCls L dom? =>
      match dom? with
      | some TD =>
        (s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : SccpAlias.checkWitnessWithDom mStructs mGlobals {domRef TD} {p} {q} {useIntCls} wL_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkWitnessWithDom_sound p_{id} S.ctx I hs hg)")
      | none =>
        (s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
         s!"theorem p_{id} : SccpAlias.checkWitness mStructs mGlobals {p} {q} {useIntCls} wL_{id} = true := by\n  decide +kernel\n\n",
         s!"fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkWitness_sound p_{id} S.ctx I hs hg)")
    | .sccp =>
      (s!"theorem p_{id} : SccpAlias.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (SccpAlias.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .branchPrunePure =>
      (s!"theorem p_{id} : BranchPrune.checkFuncPure mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (BranchPrune.checkFuncPure_sound p_{id} S.ctx I hs hg)")
    | .branchPrune =>
      (s!"theorem p_{id} : BranchPrune.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (BranchPrune.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .branchPruneX =>
      (s!"theorem p_{id} : BranchPruneX.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (BranchPruneX.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .scalarCanon =>
      (s!"theorem p_{id} : ScalarCanon.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => FuncSim.ofEqSub (ScalarCanon.checkFunc_sound p_{id} S.ctx I hs hg)")
    | .gvnW L Φ =>
      (s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList (fmtPair toString fmtOp) L}\n" ++
       s!"noncomputable def wPhi_{id} : List (Nat × HInst) :=\n  {fmtList (fmtPair toString fmtHInst) Φ}\n\n" ++
       s!"theorem p_{id} : Gvn.checkWitnessPure mStructs mGlobals mSyms {p} {q} wL_{id} wPhi_{id} = true := by\n  decide +kernel\n\n",
       s!"fun c I hc hg hsyms _ => Gvn.checkWitnessPure_sound p_{id} c I hc hg hsyms")
    | .gvn =>
      (s!"theorem p_{id} : Gvn.checkFunc mStructs mGlobals mSyms {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun c I hc hg hsyms _ => Gvn.checkFunc_sound p_{id} c I hc hg hsyms")
    | .gvnPrune =>
      (s!"theorem p_{id} : GvnPrune.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => GvnPrune.checkFunc_sound p_{id} S.ctx I hs hg")
    | .licm =>
      (s!"theorem p_{id} : Licm.checkFunc mStructs mGlobals mSyms {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun c I hc hg hsyms _ => Licm.checkFunc_sound p_{id} c I hc hg hsyms")
    | .loadStore =>
      (s!"theorem p_{id} : LoadStore.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"⟨LoadStore.stage2 mStructs {p} {q}, LoadStore.stage3 mStructs {p} {q}, LoadStore.stage2_name mStructs {p} {q}, LoadStore.stage3_name mStructs {p} {q}, " ++
       s!"fun c I hc hg => LoadStore.hopV p_{id} c I hc hg, fun c I hc _ => LoadStore.hopInj p_{id} c I hc, " ++
       s!"fun c I hc hg => Cfg.AdceNorm.checkFunc_sound (LoadStore.checkFunc_spec p_{id}).2.2.2.2.2.2.2 c I hc hg⟩")
    | .kbDemand =>
      (s!"theorem p_{id} : KbDemand.checkFunc mStructs mGlobals {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg _ => KbDemand.checkFunc_sound p_{id} S.ctx I hs hg")
    | .kbAliasW code R RW L =>
      (s!"noncomputable def wR_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint R}\n" ++
       s!"noncomputable def wRW_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint RW}\n" ++
       s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep L}\n\n" ++
       s!"theorem p_{id} : KbAlias.checkWitness {code} mStructs mGlobals {p} {q} wR_{id} wRW_{id} wL_{id} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg hcf => KbAlias.checkWitness_sound p_{id} S.ctx I hs hg hcf (fun h => by cases h)")
    | .kbAlias record =>
      (s!"noncomputable def wRec_{id} : Cfg.RangeH.Hint :=\n  {fmtRangeHint record}\n\n" ++
       s!"theorem p_{id} : KbAlias.checkFunc false mStructs mGlobals wRec_{id} {p} {q} = true := by\n  decide +kernel\n\n",
       s!"fun S I hs hg hcf => KbAlias.checkFunc_sound p_{id} S.ctx I hs hg hcf (fun h => by cases h)")

  -- Emit batched leaf files per bucket; large ObjLs items (> 80 blocks or > 400 wR facts)
  -- split into 3 parallel conjunct leaves.  Sort items by ModFns shard so batched leaves minimize
  -- ModFns import fan-in.
  for (bName, itemsRaw) in buckets.toList do
    if hItems : 0 < itemsRaw.size then
    let items := itemsRaw.qsort fun a b =>
      let sa := shardOf a.preId; let sb := shardOf b.preId
      if sa != sb then sa < sb else a.id < b.id
    let firstArm := itemsRaw[0].arm
    usedSoundImports := usedSoundImports.insert firstArm.soundImport ()
    let leafImp := firstArm.leafImport
    let tier := if firstArm.isLight then "light" else "heavy"
    let maxBlks :=
      match firstArm with
      | .merge => 2000
      | .trivPhi | .gepFold | .brCanon | .branchPrunePure => 1000
      | .objLs .. | .objSplit .. => 85
      | .adceNorm _ | .aggAlias _ _ | .aggEnumSplit _ _ | .aggComb | .aggSplit | .brCanonX _ _ _ => 380
      | _ => if firstArm.isLight then 320 else 220
    let maxCnt :=
      match firstArm with
      | .merge => 200
      | .trivPhi | .gepFold | .brCanon | .branchPrunePure => 64
      | .objLs .. | .objSplit .. => 12
      | .adceNorm _ | .aggAlias _ _ | .aggEnumSplit _ _ | .aggComb | .aggSplit | .brCanonX _ _ _ => 28
      | _ => if firstArm.isLight then 24 else 12
    let mut batches : Array (Array PairItem) := #[]
    let mut curBatch : Array PairItem := #[]
    let mut curBlks : Nat := 0
    for it in items do
      match it.arm with
      | .objLs kf1 kf2 kf3 kf4 kX kR kL kAliasL kD dom2? dom4 =>
        let rFactCnt := kR.foldl (fun a (_, fs) => a + fs.length) 0
        if it.blks > 80 || rFactCnt > 400 then
          let id := it.id
          let p := s!"mfn_{it.preId}"; let q := s!"mfn_{it.postId}"
          let f1 := s!"mfn_{kf1}"; let f2 := s!"mfn_{kf2}"; let f3 := s!"mfn_{kf3}"; let f4 := s!"mfn_{kf4}"
          let (wRHelpers, wRExpr) := emitObjLsEntryDefs s!"wR_{id}" kR
          let pAStmt :=
            s!"theorem p_{id}_A : ObjLs.checkHopA mStructs mGlobals {p} {q} {f1} {f2} wX_{id} wR_{id} wL_{id} = true := by decide +kernel\n"
          let (p7Stmt, aggSound) := match dom2? with
            | some T =>
              (s!"theorem p_{id}_7 : AggAlias.checkWitnessWithDom mStructs mGlobals {domRef T} {f2} {f3} wAL_{id} = true := by decide +kernel\n",
               "AggAlias.checkWitnessWithDom_sound")
            | none =>
              (s!"theorem p_{id}_7 : AggAlias.checkWitness mStructs mGlobals {f2} {f3} wAL_{id} = true := by decide +kernel\n",
               "AggAlias.checkWitness_combined_sound")
          let p11Stmt := if dom4.isEmpty then
            s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFunc mStructs mGlobals {f4} {q} = true := by decide +kernel\n"
          else
            s!"theorem p_{id}_11 : Cfg.AdceNorm.checkFuncWithDom mStructs mGlobals {fmtList domRef dom4} {f4} {q} = true := by decide +kernel\n"
          let adceNormSound := if dom4.isEmpty then "Cfg.AdceNorm.checkFunc_sound" else "Cfg.AdceNorm.checkFuncWithDom_sound"
          let bodyA :=
            s!"noncomputable def wX_{id} : List (Nat × Nat) :=\n  {fmtList rep kX}\n" ++
            wRHelpers ++
            s!"noncomputable def wR_{id} : Cfg.MemAvail.Entry :=\n  {wRExpr}\n" ++
            s!"noncomputable def wL_{id} : List (Nat × Operand) :=\n  {fmtList rep kL}\n\n" ++
            pAStmt
          let bodyB :=
            s!"noncomputable def wAL_{id} : List (Nat × Operand) :=\n  {fmtList rep kAliasL}\n" ++
            s!"noncomputable def wD_{id} : List Nat :=\n  {fmtList rep kD}\n\n" ++
            p7Stmt ++
            s!"theorem p_{id}_10 : LsDead.deadOk mStructs wD_{id} {f3} {f4} = true := by decide +kernel\n"
          let bodyC := p11Stmt
          let chunks : List (String × List Nat × List Steps.DomTree × String) := [
            ("A", [it.preId, kf1, kf2, it.postId], [], bodyA),
            ("B", [kf2, kf3, kf4], dom2?.toList, bodyB),
            ("C", [kf4, it.postId], dom4, bodyC)
          ]
          for (sfx, fnIds, domsUsed, body) in chunks do
            let cMod := s!"Mod_ObjLs_S{id}_{sfx}"
            let (shNames, shImps) := emitShardsImp fnIds
            let (domNames, domImps) := emitDomShardsImp domsUsed
            writeOut outDir s!"{cMod}.lean" <|
              "import Fe.Sonatina.Stage3.Steps.ObjLsCheck\n" ++
              s!"{imp "ModDecls"}\n{shImps}{domImps}\n\n" ++
              s!"namespace {ns}\n\n" ++
              "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
              body ++ "\n" ++
              s!"end {ns}\n"
            manifestEntries := manifestEntries.push (fmtManifestEntry cMod "1" "light" ("ModDecls" :: shNames ++ domNames))
            modChainDeps := modChainDeps.push cMod
          let pf :=
            s!"⟨{f3}, {f4}, rfl, rfl, " ++
            s!"fun c I hc hg => (ObjLs.witnessHopVFast p_{id}_A c I hc hg ({aggSound} p_{id}_7 c I hc hg)).toVO, " ++
            s!"fun _ _ hc _ => LsDeadSim.deadOk_sound (hc.symm ▸ p_{id}_10), " ++
            s!"fun c I hc hg => {adceNormSound} p_{id}_11 c I hc hg⟩"
          pairProofExpr := pairProofExpr.insert id pf
          continue
      | _ => pure ()
      if !curBatch.isEmpty && (curBlks + it.blks > maxBlks || curBatch.size >= maxCnt) then
        batches := batches.push curBatch
        curBatch := #[it]
        curBlks := it.blks
      else
        curBatch := curBatch.push it
        curBlks := curBlks + it.blks
    if !curBatch.isEmpty then batches := batches.push curBatch

    for (batch, bIdx) in batches.toList.zipIdx do
      let modName := s!"Mod_{bName}_B{bIdx}"
      let mut allFnIds : List Nat := []
      let mut allDoms : List Steps.DomTree := []
      let mut decls := ""
      for it in batch do
        allFnIds := allFnIds ++ [it.preId, it.postId] ++ it.arm.extraFnIds
        allDoms := allDoms ++ it.arm.domTrees
        let (body, pf) := emitPairBody it
        decls := decls ++ body
        pairLeafMod := pairLeafMod.insert it.id modName
        pairProofExpr := pairProofExpr.insert it.id pf
      let (shardNames, shardImps) := emitShardsImp allFnIds
      let (domNames, domImps) := emitDomShardsImp allDoms
      let leafCode :=
        s!"import {leafImp}\n" ++
        s!"{imp "ModDecls"}\n" ++
        s!"{shardImps}{domImps}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
        decls ++
        s!"end {ns}\n"
      writeOut outDir s!"{modName}.lean" leafCode
      let deps := "ModDecls" :: shardNames ++ domNames
      manifestEntries := manifestEntries.push (fmtManifestEntry modName "1" tier deps)
      modChainDeps := modChainDeps.push modName

  -- 5. Emit inline passes (scoped per-chunk ModFns imports + per-chunk DomTree witnesses + ReplayMaskSteps!)
  let mut inlChainThm : Std.HashMap Nat String := {}
  let mut inlChainMask : Std.HashMap Nat String := {}
  for tr in transitions do
    match tr with
    | .inline inlIdx mPre mPost sites bMods bOks chunkDoms =>
      let bounds : Array Nat := bMods.map (·.1)
      let numChunks := if bounds.size > 1 then bounds.size - 1 else 0
      let m0Ids := (bMods[0]!).2
      let m0Fns := m0Ids.map fun i => st.arr[i]!
      let mut seenN : Std.HashMap String Unit := {}
      let mut isNodup := true
      for f in m0Fns do
        if seenN.contains f.name then isNodup := false
        seenN := seenN.insert f.name ()
      let useMask := isNodup && numChunks > 0
      let nSlices := (chunksOf 32 m0Fns).length
      let fmtMasked (mask : List Bool) (ids : List Nat) : String :=
        let slices := chunksOf 32 (mask.zip ids)
        if slices.isEmpty then "[]"
        else
          let parts := slices.map fun sl =>
            let kept := sl.filterMap fun (b, idx) => if b then some s!"mfn_{idx}" else none
            "[" ++ ", ".intercalate kept ++ "]"
          balancedAppend parts.toArray 0 parts.length
      let fmtMaskedBool (mask : List Bool) (bs : List Bool) : String :=
        let slices := chunksOf 32 (mask.zip bs)
        if slices.isEmpty then "[]"
        else
          let parts := slices.map fun sl =>
            let kept := sl.filterMap fun (m, v) => if m then some (toString v) else none
            "[" ++ ", ".intercalate kept ++ "]"
          balancedAppend parts.toArray 0 parts.length
      let keptIds (mask : List Bool) (ids : List Nat) : List Nat :=
        (mask.zip ids).filterMap fun (b, idx) => if b then some idx else none
      let mut chunkMasks : Array (List Bool × List Nat × List Nat) := #[]
      let mut bOkMasks : Array (List Bool) := #[]
      if useMask then
        for (_, okList) in bOks.toList do
          let okMask := m0Fns.map fun f => okList.any (nameEq · f.name)
          bOkMasks := bOkMasks.push okMask
        for c in List.range numChunks do
          let lo := bounds[c]!
          let hi := bounds[c + 1]!
          let cs := (sites.drop lo).take (hi - lo)
          let mut touched : Std.HashMap String Unit := {}
          for s in cs do
            touched := touched.insert s.caller ()
            touched := touched.insert s.callee ()
          let mask := m0Fns.map fun f => touched.contains f.name
          chunkMasks := chunkMasks.push (mask, (bMods[c]!).2, (bMods[c + 1]!).2)
      let pfx := s!"Inl{inlIdx}"
      let defsName := s!"Mod_{pfx}_Defs"
      let mut allInlFnIds : List Nat := []
      for (_, ids) in bMods.toList do allInlFnIds := allInlFnIds ++ ids
      let (shardNames, shardImps) := emitShardsImp allInlFnIds
      let mut defs :=
        "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
        s!"{imp "ModMeta"}\n" ++
        s!"{shardImps}\n\n" ++
        s!"namespace {ns}.{pfx}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n"
      for ((k, ids), idx) in bMods.toList.zipIdx do
        if idx == 0 then
          defs := defs ++ s!"noncomputable def M_{k} : HModule := mmod_{mPre}\n"
        else if idx + 1 == bMods.size then
          defs := defs ++ s!"noncomputable def M_{k} : HModule := mmod_{mPost}\n"
        else
          let fnRefs := fmtList (fun i => s!"mfn_{i}") ids
          defs := defs ++ s!"noncomputable def M_{k} : HModule := \{ structs := mStructs, funcs := {fnRefs}, fixedLimit := mLim, globals := mGlobals }\n"
      defs := defs ++ "\n"
      if useMask then
        for ((mask, _, _), c) in chunkMasks.toList.zipIdx do
          defs := defs ++ s!"noncomputable def mask_{c} : List Bool := {fmtList rep mask}\n"
        for (okM, c) in bOkMasks.toList.zipIdx do
          defs := defs ++ s!"noncomputable def okM_{c} : List Bool := {fmtList rep okM}\n"
        defs := defs ++ "\n"
      defs := defs ++ s!"end {ns}.{pfx}\n"
      writeOut outDir s!"{defsName}.lean" defs
      manifestEntries := manifestEntries.push (fmtManifestEntry defsName "0" "light" ("ModMeta" :: shardNames))

      -- Batch consecutive inline chunks into multi-chunk leaf modules (Mod_{pfx}_G{g}) to
      -- amortize Lean startup and ModFns import overhead while keeping per-chunk kernel theorems.
      let mut inlGroups : Array (Array Nat) := #[]
      let mut curGrp : Array Nat := #[]
      let mut curGrpSites : Nat := 0
      let mut curGrpBlks : Nat := 0
      for c in List.range numChunks do
        let lo := bounds[c]!
        let hi := bounds[c + 1]!
        let cSites := hi - lo
        let cBlks :=
          if useMask then
            let (mask, loIds, _) := chunkMasks[c]!
            (keptIds mask loIds).foldl (fun a i => a + st.arr[i]!.blocks.length) 0
          else cSites * 20
        if !curGrp.isEmpty && (curGrp.size >= 3 || curGrpSites + cSites > 70 || curGrpBlks + cBlks > 1400) then
          inlGroups := inlGroups.push curGrp
          curGrp := #[c]
          curGrpSites := cSites
          curGrpBlks := cBlks
        else
          curGrp := curGrp.push c
          curGrpSites := curGrpSites + cSites
          curGrpBlks := curGrpBlks + cBlks
      if !curGrp.isEmpty then inlGroups := inlGroups.push curGrp

      let mut chunkModNames : List String := []
      for (grp, gIdx) in inlGroups.toList.zipIdx do
        let gName := s!"Mod_{pfx}_G{gIdx}"
        chunkModNames := chunkModNames ++ [gName]
        let mut grpBody := ""
        let mut grpFnIds : List Nat := []
        let mut grpDoms : List Steps.DomTree := []
        for c in grp do
          let lo := bounds[c]!
          let hi := bounds[c + 1]!
          let cs := (sites.drop lo).take (hi - lo)
          let domsC := chunkDoms[c]!
          for (_, T) in domsC do grpDoms := grpDoms ++ [T]
          let domsDef :=
            s!"noncomputable def doms_{c} : List (String × Steps.DomTree) :=\n  " ++
            fmtList (fun p => s!"({fmtStr p.1}, {domRef p.2})") domsC ++ "\n"
          let sitesDef :=
            s!"noncomputable def chunkSites_{c} : List OptFacts.InlineSite :=\n  {fmtList fmtInlineSite cs}\n"
          if useMask then
            let (mask, loIds, hiIds) := chunkMasks[c]!
            let okMLo := bOkMasks[c]!
            let okMHi := bOkMasks[c + 1]!
            grpFnIds := grpFnIds ++ keptIds mask loIds ++ keptIds mask hiIds
            let subDefs :=
              s!"noncomputable def sub_{c} : HModule := \{ structs := mStructs, funcs := {fmtMasked mask loIds}, fixedLimit := mLim, globals := mGlobals }\n" ++
              s!"noncomputable def sub'_{c} : HModule := \{ structs := mStructs, funcs := {fmtMasked mask hiIds}, fixedLimit := mLim, globals := mGlobals }\n" ++
              s!"noncomputable def subOk_{c} : List Bool := {fmtMaskedBool mask okMLo}\n" ++
              s!"noncomputable def subOk'_{c} : List Bool := {fmtMaskedBool mask okMHi}\n"
            let thmDecl :=
              s!"theorem sub_chunk_{c} : Inline.replayMaskWithDoms doms_{c} sub_{c} subOk_{c} {lo} chunkSites_{c} = .ok (sub'_{c}, subOk'_{c}) :=\n" ++
              "  Inline.replayMaskWithDoms_of_B rfl (by decide +kernel)\n\n"
            grpBody := grpBody ++ sitesDef ++ domsDef ++ subDefs ++ "\n" ++ thmDecl
          else
            let okLo := (bOks[c]!).2
            let okHi := (bOks[c + 1]!).2
            let oksDef :=
              s!"noncomputable def okIn_{c} : List String := {fmtList fmtStr okLo}\n" ++
              s!"noncomputable def okOut_{c} : List String := {fmtList fmtStr okHi}\n"
            let thmDecl :=
              s!"theorem chunk_{c} : Inline.replayOkWithDoms doms_{c} M_{lo} okIn_{c} {lo} chunkSites_{c} = .ok (M_{hi}, okOut_{c}) :=\n" ++
              "  Inline.replayOkWithDoms_of_B (by decide +kernel)\n\n"
            grpBody := grpBody ++ sitesDef ++ oksDef ++ domsDef ++ "\n" ++ thmDecl
        let (domNames, domImps) := emitDomShardsImp grpDoms
        if useMask then
          let (cShardNames, cShardImps) := emitShardsImp grpFnIds
          writeOut outDir s!"{gName}.lean" <|
            "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
            s!"{imp "ModDecls"}\n" ++
            s!"{cShardImps}{domImps}\n\n" ++
            s!"namespace {ns}.{pfx}\n\n" ++
            "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
            grpBody ++
            s!"end {ns}.{pfx}\n"
          manifestEntries := manifestEntries.push (fmtManifestEntry gName "1" "light" ("ModDecls" :: cShardNames ++ domNames))
        else
          writeOut outDir s!"{gName}.lean" <|
            "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
            s!"{imp defsName}{domImps}\n\n" ++
            s!"namespace {ns}.{pfx}\n\n" ++
            "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
            grpBody ++
            s!"end {ns}.{pfx}\n"
          manifestEntries := manifestEntries.push (fmtManifestEntry gName "1" "light" (defsName :: domNames))

      let chainName := s!"Mod_{pfx}_Chain"
      let mut chain :=
        "import Fe.Sonatina.Stage3.Steps.InlineCheck\n" ++
        s!"{imp defsName}\n" ++
        String.intercalate "\n" (chunkModNames.map imp) ++ "\n\n" ++
        s!"namespace {ns}.{pfx}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.Stage3.Place\n\n"
      if useMask then
        let names0 := fmtList fmtStr (m0Fns.map (·.name))
        let namesProof := balancedProof "rfl" (fun a b => s!"(Inline.map_append_eq {a} {b})") 0 nSlices
        let maskProof := balancedProof "Inline.MaskChunk.of_rfl" (fun a b => s!"(Inline.MaskChunk.append {a} {b})") 0 nSlices
        chain := chain ++
          s!"private theorem names_0 : M_0.funcs.map (·.name) = {names0} :=\n" ++
          s!"  {namesProof}\n\n" ++
          "theorem nodup_0 : (M_0.funcs.map (·.name)).Nodup := by\n" ++
          "  rw [names_0]\n" ++
          "  exact (nodupN_iff _).mp (by decide +kernel)\n\n" ++
          "theorem okM_0_false : ∀ i, okM_0.getD i false = false :=\n" ++
          "  Inline.all_false_getD (by decide +kernel)\n\n"
        for c in List.range numChunks do
          let lo := bounds[c]!
          let hi := bounds[c + 1]!
          chain := chain ++
            s!"private theorem chunk_{c}_step :\n" ++
            s!"    Inline.replayMaskWithDoms doms_{c} M_{lo} okM_{c} {lo} chunkSites_{c} = .ok (M_{hi}, okM_{c + 1}) ∧\n" ++
            s!"      M_{hi}.funcs.map (·.name) = M_{lo}.funcs.map (·.name) :=\n" ++
            s!"  Inline.replayMaskWithDoms_frame_chunk (ms := mask_{c}) (sub := sub_{c}) (sub' := sub'_{c}) (subOk := subOk_{c}) (subOk' := subOk'_{c}) nodup_{lo}\n" ++
            s!"    (by dsimp only [mask_{c}, M_{lo}, M_{hi}, mmod_{mPre}, mmod_{mPost}, sub_{c}, sub'_{c}]; exact {maskProof})\n" ++
            s!"    (by dsimp only [mask_{c}, okM_{c}, okM_{c + 1}, subOk_{c}, subOk'_{c}]; exact {maskProof}) rfl rfl sub_chunk_{c}\n\n" ++
            s!"private theorem chunk_{c} : Inline.replayMaskWithDoms doms_{c} M_{lo} okM_{c} {lo} chunkSites_{c} = .ok (M_{hi}, okM_{c + 1}) :=\n" ++
            s!"  chunk_{c}_step.1\n\n"
          if c + 1 < numChunks then
            chain := chain ++
              s!"private theorem nodup_{hi} : (M_{hi}.funcs.map (·.name)).Nodup :=\n" ++
              s!"  chunk_{c}_step.2.symm ▸ nodup_{lo}\n\n"
        let rootProof := combineMaskStepsTree 0 numChunks
        chain := chain ++
          s!"theorem replay_mask_steps : Inline.ReplayMaskSteps mmod_{mPre} okM_0 mmod_{mPost} okM_{numChunks} :=\n" ++
          s!"  {rootProof}\n\n" ++
          s!"end {ns}.{pfx}\n"
        writeOut outDir s!"{chainName}.lean" chain
        manifestEntries := manifestEntries.push (fmtManifestEntry chainName "1" "light" (defsName :: chunkModNames))
        modChainDeps := modChainDeps.push chainName
        inlChainMask := inlChainMask.insert inlIdx pfx
      else
        let (okEndExpr, rootProof) :=
          if numChunks == 0 then ("[]", s!"Inline.ReplaySteps.nil mmod_{mPre} []")
          else (s!"okOut_{numChunks - 1}", combineStepsTree 0 numChunks)
        chain := chain ++
          s!"theorem replay_steps : Inline.ReplaySteps mmod_{mPre} [] mmod_{mPost} {okEndExpr} :=\n" ++
          s!"  {rootProof}\n\n" ++
          s!"end {ns}.{pfx}\n"
        writeOut outDir s!"{chainName}.lean" chain
        manifestEntries := manifestEntries.push (fmtManifestEntry chainName "1" "light" (defsName :: chunkModNames))
        modChainDeps := modChainDeps.push chainName
        inlChainThm := inlChainThm.insert inlIdx s!"{pfx}.replay_steps"
    | _ => pure ()

  -- 6. Emit SigOpt & CleanupCut leaves if any
  for tr in transitions do
    match tr with
    | .sigOpt sigIdx mPre mPost preIds =>
      let mName := s!"Mod_SigOpt_{sigIdx}"
      let preExpr := fmtList (fun i => s!"mfn_{i}") preIds
      writeOut outDir s!"{mName}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.SigOpt\n" ++
        s!"{imp "ModMeta"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
        s!"noncomputable def sigPre_{sigIdx} : List HFunc := {preExpr}\n" ++
        s!"theorem sigEq_{sigIdx} : mmod_{mPost}.update sigPre_{sigIdx} = mmod_{mPre} := by decide +kernel\n" ++
        s!"theorem sigI_{sigIdx} : SigOpt.secCheckUpdate \{ module := mmod_{mPost}, entry := {fmtStr M.initEntry}, symbols := [] } sigPre_{sigIdx} = true := by decide +kernel\n" ++
        s!"theorem sigR_{sigIdx} : SigOpt.secCheckUpdate \{ module := mmod_{mPost}, entry := {fmtStr M.runtimeEntry}, symbols := [] } sigPre_{sigIdx} = true := by decide +kernel\n\n" ++
        s!"end {ns}\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry mName "1" "light" ["ModMeta"])
      modChainDeps := modChainDeps.push mName
    | .cleanupCut cutIdx mPre mPost preIds =>
      let mName := s!"Mod_CleanupCut_{cutIdx}"
      let preExpr := fmtList (fun i => s!"mfn_{i}") preIds
      usedSoundImports := usedSoundImports.insert "Fe.Sonatina.Stage3.Steps.CleanupCut" ()
      writeOut outDir s!"{mName}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.CleanupCut\n" ++
        s!"{imp "ModMeta"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
        s!"noncomputable def cutPre_{cutIdx} : List HFunc := {preExpr}\n" ++
        s!"theorem cutEq_{cutIdx} : mmod_{mPost}.update cutPre_{cutIdx} = mmod_{mPre} := by decide +kernel\n" ++
        s!"theorem cutOk_{cutIdx} : CleanupCut.secCheckUpdate \{ module := mmod_{mPost}, entry := {fmtStr M.runtimeEntry}, symbols := [] } cutPre_{cutIdx} = true := by decide +kernel\n\n" ++
        s!"end {ns}\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry mName "1" "heavy" ["ModMeta"])
      modChainDeps := modChainDeps.push mName
    | .sccpInt siIdx mPre mPost preIds ip wits =>
      let mName := s!"Mod_SccpInt_{siIdx}"
      let preExpr := fmtList (fun i => s!"mfn_{i}") preIds
      let fmtBool (b : Bool) : String := if b then "true" else "false"
      let ipExpr := fmtList (fun (nm, bs) => s!"({fmtStr nm}, {fmtList fmtBool bs})") ip
      let fmtTailWit : SccpIntParam.TailWit → String
        | .eq => "SccpIntParam.TailWit.eq"
        | .gepFold => "SccpIntParam.TailWit.gepFold"
        | .sccpW useInt L none => s!"(SccpIntParam.TailWit.sccpW {fmtBool useInt} {fmtList rep L} none)"
        | .sccpW useInt L (some T) => s!"(SccpIntParam.TailWit.sccpW {fmtBool useInt} {fmtList rep L} (some {fmtDomTreeCompact T}))"
      let fmtFuncWit (w : SccpIntParam.FuncWit) : String :=
        let dStr := match w.dom? with
          | none => "none"
          | some T => s!"(some {fmtDomTreeCompact T})"
        s!"\{ name := {fmtStr w.name}, L := {fmtList rep w.L}, dom? := {dStr}, tail := {fmtTailWit w.tail} }"
      let witsExpr := fmtList fmtFuncWit wits
      usedSoundImports := usedSoundImports.insert "Fe.Sonatina.Stage3.Steps.SccpIntParam" ()
      writeOut outDir s!"{mName}.lean" <|
        "import Fe.Sonatina.Stage3.Steps.SccpIntParamCheck\n" ++
        s!"{imp "ModMeta"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        "open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
        s!"noncomputable def sccpIntPre_{siIdx} : List HFunc := {preExpr}\n" ++
        s!"noncomputable def sccpIntIP_{siIdx} : SccpIntParam.IntParamTable := {ipExpr}\n" ++
        s!"noncomputable def sccpIntWits_{siIdx} : List SccpIntParam.FuncWit := {witsExpr}\n" ++
        s!"theorem sccpIntEq_{siIdx} : mmod_{mPost}.update sccpIntPre_{siIdx} = mmod_{mPre} := by decide +kernel\n" ++
        s!"theorem sccpIntI_{siIdx} : SccpIntParam.secCheckWitness sccpIntIP_{siIdx} sccpIntWits_{siIdx} \{ module := mmod_{mPost}, entry := {fmtStr M.initEntry}, symbols := [] } sccpIntPre_{siIdx} = true := by decide +kernel\n" ++
        s!"theorem sccpIntR_{siIdx} : SccpIntParam.secCheckWitness sccpIntIP_{siIdx} sccpIntWits_{siIdx} \{ module := mmod_{mPost}, entry := {fmtStr M.runtimeEntry}, symbols := [] } sccpIntPre_{siIdx} = true := by decide +kernel\n\n" ++
        s!"end {ns}\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry mName "1" "light" ["ModMeta"])
      modChainDeps := modChainDeps.push mName
    | _ => pure ()

  -- Helper: compute bit-paths matching `Select.FTree.ofList` for a list of length `n`,
  -- and format a balanced `Select.FTree` expression matching `Select.FTree.ofList` shape.
  let buildFTreePaths (n : Nat) : Array (List Bool) := Id.run do
    if n == 0 then return #[]
    let mut nodes : Array (Array (Nat × List Bool)) := (List.range n).toArray.map fun i => #[(i, [])]
    let mut fuel := 16
    while nodes.size > 1 && fuel > 0 do
      fuel := fuel - 1
      let mut nxt : Array (Array (Nat × List Bool)) := #[]
      let mut i := 0
      while i < nodes.size do
        if i + 1 < nodes.size then
          let l := nodes[i]!.map fun (idx, p) => (idx, false :: p)
          let r := nodes[i + 1]!.map fun (idx, p) => (idx, true :: p)
          nxt := nxt.push (l ++ r)
          i := i + 2
        else
          nxt := nxt.push nodes[i]!
          i := i + 1
      nodes := nxt
    let mut out : Array (List Bool) := Array.replicate n []
    for (idx, p) in nodes[0]! do
      out := out.set! idx p
    return out
  let fmtFTreePaths (ps : Array (List Bool)) : String := Id.run do
    if ps.isEmpty then return "Select.FTree.leaf"
    let fmtP (p : List Bool) : String :=
      "[" ++ String.intercalate ", " (p.map fun b => if b then "true" else "false") ++ "]"
    let mut nodes : Array String := ps.map fun p => s!"(Select.FTree.single {fmtP p})"
    let mut fuel := 16
    while nodes.size > 1 && fuel > 0 do
      fuel := fuel - 1
      let mut nxt : Array String := #[]
      let mut i := 0
      while i < nodes.size do
        if i + 1 < nodes.size then
          nxt := nxt.push s!"(Select.FTree.node {nodes[i]!} {nodes[i + 1]!})"
          i := i + 2
        else
          nxt := nxt.push nodes[i]!
          i := i + 1
      nodes := nxt
    return nodes[0]!

  -- 7. Emit ModSubChecks.lean (all Select.funcsSub checks in one lightweight leaf!)
  let mut subDecls := ""
  let mut subFastSet : Std.HashMap Nat Bool := {}
  for (tr, tIdx) in transitions.zipIdx do
    match tr with
    | .sub _ mPre mPost =>
      let preIds := modStates[mPre]!
      let postIds := modStates[mPost]!
      let mut preIdxMap : Std.HashMap Nat Nat := {}
      for (fid, pos) in preIds.zipIdx do
        if !preIdxMap.contains fid then
          preIdxMap := preIdxMap.insert fid pos
      let mut idxs : Array Nat := #[]
      let mut maxIdx : Nat := 0
      let mut allFound := true
      for fid in postIds do
        match preIdxMap[fid]? with
        | some pos =>
          idxs := idxs.push pos
          if pos + 1 > maxIdx then maxIdx := pos + 1
        | none => allFound := false
      let k := maxIdx
      if allFound && k ≤ 65536 && postIds.length ≤ 65536 &&
          Select.namesNodupB ((preIds.take k).map fun i => st.arr[i]!) then
        subFastSet := subFastSet.insert tIdx true
        let pmap := buildFTreePaths k
        let pathTreeExpr := fmtFTreePaths (idxs.map fun pos => pmap[pos]!)
        subDecls := subDecls ++
          s!"theorem sub_{tIdx} : ∀ f ∈ mmod_{mPost}.funcs, mmod_{mPre}.func? f.name = some f :=\n" ++
          s!"  Select.funcsSub_of_ftree {k} (by decide +kernel) {pathTreeExpr} rfl\n\n"
      else
        subDecls := subDecls ++
          s!"theorem sub_{tIdx} : Select.funcsSubB mmod_{mPre} mmod_{mPost} = true := by\n  decide +kernel\n\n"
    | _ => pure ()
  subDecls := subDecls ++
    s!"theorem sub_end : Select.funcsSubB mmod_{mEndIdx} ir.module = true := by\n  decide +kernel\n\n" ++
    "theorem end_structs_eq : ir.module.structs = mStructs := by\n  decide +kernel\n\n" ++
    "theorem end_globals_eq : ir.module.globals = mGlobals := by\n  decide +kernel\n\n"
  writeOut outDir "ModSubChecks.lean" <|
    "import Fe.Sonatina.Stage3.Steps.SelectCheck\n" ++
    s!"{imp "ModMeta"}\n{imp "PipeIr"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Fe.Sonatina.Stage3.Place\n\n" ++
    subDecls ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "ModSubChecks" "1" "light" ["ModMeta", "PipeIr"])
  modChainDeps := modChainDeps.push "ModSubChecks"

  -- Optional ModSymsCheck.lean if Gvn or Licm is used
  if usesSyms then
    writeOut outDir "ModSymsCheck.lean" <|
      "import Fe.Sonatina.Stage3.Steps.PipeData\n" ++
      s!"{imp "ModDecls"}\n{imp "PipeData"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open Fe.Sonatina.Stage3.Place\n\n" ++
      s!"theorem syms_init_ok : mSyms.all (fun sym => match ({symExprI}).lookup sym with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true := by\n  decide +kernel\n\n" ++
      s!"theorem syms_runtime_ok : mSyms.all (fun sym => match ({symExprR}).lookup sym with | some (off, _) => decide (off < 2 ^ 256) | none => false) = true := by\n  decide +kernel\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "ModSymsCheck" "1" "light" ["ModDecls", "PipeData"])
    modChainDeps := modChainDeps.push "ModSymsCheck"

  -- 8. Emit Layer 2: ModOptChain.lean (ZERO decide +kernel!)
  let soundImpsStr := String.intercalate "\n" ((usedSoundImports.toList.map fun (m, _) => s!"import {m}"))
  let depImpsStr := String.intercalate "\n" (modChainDeps.toList.map imp)
  let mut chainBody :=
    "import Fe.Sonatina.Stage3.Steps.ModStep\n" ++
    (if soundImpsStr.isEmpty then "" else soundImpsStr ++ "\n") ++
    s!"{depImpsStr}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place\n\n" ++
    s!"private noncomputable abbrev symI := {symExprI}\n" ++
    s!"private noncomputable abbrev symR := {symExprR}\n" ++
    s!"private abbrev ei := {fmtStr M.initEntry}\n" ++
    s!"private abbrev er := {fmtStr M.runtimeEntry}\n\n"

  let mut stepNames : Array String := #[]
  for (tr, tIdx) in transitions.zipIdx do
    let sName := s!"modstep_{tIdx}"
    stepNames := stepNames.push sName
    match tr with
    | .sub _ mPre mPost =>
      let bridge := if subFastSet.getD tIdx false then "ModStep.modSubFn_objRefinesQ" else "ModStep.modSub_objRefinesQ"
      chainBody := chainBody ++
        s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) :=\n" ++
        s!"  {bridge} runtimeBin initBin ei er symI symR rfl rfl sub_{tIdx}\n\n"
    | .inline inlIdx mPre mPost _ _ _ _ =>
      match inlChainMask[inlIdx]? with
      | some pfx =>
        chainBody := chainBody ++
          s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) :=\n" ++
          s!"  ModStep.modInlineMaskSteps_objRefinesQ runtimeBin initBin ei er symI symR {pfx}.nodup_0 {pfx}.okM_0_false {pfx}.replay_mask_steps\n\n"
      | none =>
        let thm := inlChainThm.getD inlIdx "rfl"
        chainBody := chainBody ++
          s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) :=\n" ++
          s!"  ModStep.modInlineSteps_objRefinesQ runtimeBin initBin ei er symI symR {thm}\n\n"
    | .sigOpt sigIdx mPre mPost _ =>
      chainBody := chainBody ++
        s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) := by\n" ++
        s!"  rw [← sigEq_{sigIdx}]\n" ++
        s!"  exact ModStep.modSigOpt_objRefinesQ runtimeBin initBin ei er symI symR sigI_{sigIdx} sigR_{sigIdx}\n\n"
    | .cleanupCut cutIdx mPre mPost _ =>
      chainBody := chainBody ++
        s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) := by\n" ++
        s!"  rw [← cutEq_{cutIdx}]\n" ++
        s!"  have hI : CleanupCut.secCheckUpdate \{ module := mmod_{mPost}, entry := ei, symbols := symI } cutPre_{cutIdx} = true := cutOk_{cutIdx}\n" ++
        s!"  have hR : CleanupCut.secCheckUpdate \{ module := mmod_{mPost}, entry := er, symbols := symR } cutPre_{cutIdx} = true := cutOk_{cutIdx}\n" ++
        s!"  exact (ObjRefines.of_secs (CleanupCut.secCheckUpdate_sound hI) (CleanupCut.secCheckUpdate_sound hR)).toQ\n\n"
    | .sccpInt siIdx mPre mPost _ _ _ =>
      chainBody := chainBody ++
        s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) := by\n" ++
        s!"  rw [← sccpIntEq_{siIdx}]\n" ++
        s!"  have hI : SccpIntParam.secCheckWitness sccpIntIP_{siIdx} sccpIntWits_{siIdx} \{ module := mmod_{mPost}, entry := ei, symbols := symI } sccpIntPre_{siIdx} = true := sccpIntI_{siIdx}\n" ++
        s!"  have hR : SccpIntParam.secCheckWitness sccpIntIP_{siIdx} sccpIntWits_{siIdx} \{ module := mmod_{mPost}, entry := er, symbols := symR } sccpIntPre_{siIdx} = true := sccpIntR_{siIdx}\n" ++
        s!"  exact (ObjRefines.of_secs (SccpIntParam.secCheckWitness_sound hI) (SccpIntParam.secCheckWitness_sound hR)).toQ\n\n"
    | .rel rk mPre mPost slots =>
      let mut slotMap : Std.HashMap Nat String := {}
      for (slotIdx, itemId) in slots do
        slotMap := slotMap.insert slotIdx (pairProofExpr.getD itemId "rfl")
      let relTerm := buildFuncsRelProof modStates[mPre]! modStates[mPost]! slotMap
      let lifter := match rk with
        | .funcSimV => "ModStep.modRel_objRefinesQ runtimeBin initBin ei er symI symR"
        | .funcSimVSyms => "ModStep.modRel_objRefinesQ_syms runtimeBin initBin ei er symI symR syms_init_ok syms_runtime_ok"
        | .injSub => "ModStep.modRel_injSub_objRefinesQ runtimeBin initBin ei er symI symR"
        | .injLeSub => "ModStep.modRel_injLeSub_objRefinesQ runtimeBin initBin ei er symI symR"
        | .threeHop => "ModStep.modRel_threeHop_objRefinesQ runtimeBin initBin ei er symI symR"
      chainBody := chainBody ++
        s!"private theorem {sName} : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mPre} ei er symI symR) (Object.ofModule mmod_{mPost} ei er symI symR) :=\n" ++
        s!"  {lifter}\n    {relTerm}\n\n"

  -- Final link mmod_{mEndIdx} -> ir.module
  stepNames := stepNames.push "modstep_end"
  chainBody := chainBody ++
    s!"private theorem modstep_end : ObjRefinesQ runtimeBin initBin (Object.ofModule mmod_{mEndIdx} ei er symI symR) (Object.ofModule ir.module ir.initEntry ir.runtimeEntry symI symR) :=\n" ++
    "  ModStep.modSub_objRefinesQ runtimeBin initBin ei er symI symR end_structs_eq end_globals_eq sub_end\n\n" ++
    "theorem modopt_refines :\n" ++
    "    ObjRefinesQ runtimeBin initBin\n" ++
    "      (Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry symI symR)\n" ++
    "      (Object.ofModule ir.module ir.initEntry ir.runtimeEntry symI symR) :=\n" ++
    s!"  {buildTransTree stepNames 0 stepNames.size}\n\n" ++
    s!"end {ns}\n"
  writeOut outDir "ModOptChain.lean" chainBody
  manifestEntries := manifestEntries.push (fmtManifestEntry "ModOptChain" "2" "heavy" modChainDeps.toList)

  -- 9. Emit Layer 2: Slice3gRefines.lean + Audit.lean + manifest.json
  let objUnopt :=
    s!"Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry\n      {symExprI}\n      {symExprR}"
  writeOut outDir "Slice3gRefines.lean" <|
    "import Fe.Sonatina.Stage3.Steps.Slice3g\n" ++
    s!"{imp "Refines"}\n{imp "ModOptChain"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    "theorem refines_bin_unopt :\n" ++
    s!"    RefinesOnH .P1 runtimeBin ({objUnopt}) CalldataFits ∧\n" ++
    s!"      RefinesDeployH .P1 initBin ({objUnopt}) (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by\n" ++
    "  rw [← code_runtime, ← code_init]\n" ++
    s!"  exact {if s3f.useEntry then "slice3g_sound_of_refines_full_entry" else "slice3g_sound_of_refines_full"} validate check_spills place_check s13_check pre_check mem_refines\n" ++
    "    early_refines head_check front_check select_check (by rw [code_runtime, code_init]; exact modopt_refines)\n\n" ++
    "theorem deploy_code_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}\n" ++
    "    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)\n" ++
    "    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)\n" ++
    "    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}\n" ++
    "    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :\n" ++
    s!"    ({deployConcl}) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧\n" ++
    s!"      (({objUnopt}).Deploy args I (World.init σ A feed) .ub ∨\n" ++
    s!"        ({objUnopt}).Deploy args I (World.init σ A feed) .exhausted) := by\n" ++
    "  rw [← code_init] at hI\n" ++
    "  rw [← code_runtime]\n" ++
    deployProof ++
    "theorem deployed_bin_unopt {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}\n" ++
    "    {I : ExecutionEnv} {args : ByteArray} (hI : I.code = initBin ++ args)\n" ++
    "    (ho : OwnerExists σ I) (hperm : I.perm = true) (hcf : CalldataFits I) (hcs : CodeFits I)\n" ++
    "    {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}\n" ++
    "    (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :\n" ++
    "    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,\n" ++
    s!"      ({objUnopt}).Deploy args I (World.init σ A feed) out ∧\n" ++
    "      (out = .ub ∨ out = .exhausted ∨\n" ++
    "        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧\n" ++
    s!"        (∃ tail, code = runtimeBin ++ tail ∧ tail.size = {s3f.tailK}) ∧\n" ++
    "        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →\n" ++
    s!"          RefinesForH .P1 ({objUnopt}) σ₁ σ₁₀ g₁ A₁ I₁) := by\n" ++
    "  rw [← code_init] at hI\n" ++
    "  rw [← code_runtime]\n" ++
    s!"  exact {if s3f.useEntry then "slice3g_deployed_of_refines_full_entry" else "slice3g_deployed_of_refines_full"} validate check_spills place_check s13_check\n" ++
    "    pre_check mem_refines early_refines head_check front_check select_check\n" ++
    "    (by rw [code_runtime, code_init]; exact modopt_refines) deploy_tail hI ho hperm hcf hcs hx\n\n" ++
    "theorem globalsRead_unopt :\n" ++
    s!"    ({objUnopt}).runtime.GlobalsRead runtimeBin ∧\n" ++
    s!"      ({objUnopt}).init.GlobalsRead initBin :=\n" ++
    "  globalsRead_of_module_eq end_structs_eq.symm end_globals_eq.symm globalsRead_ir\n\n" ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "Slice3gRefines" "2" "heavy" ["Refines", "ModOptChain"])

  if emitAudit then
    writeOut outDir "Audit.lean" <|
      s!"{imp "Slice3gRefines"}\n\n" ++
      s!"#check @{ns}.refines_bin_unopt\n" ++
      s!"#print axioms {ns}.refines_bin_unopt\n" ++
      s!"#print axioms {ns}.deploy_code_bin_unopt\n" ++
      s!"#print axioms {ns}.deployed_bin_unopt\n" ++
      s!"#print axioms {ns}.globalsRead_unopt\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "Audit" "3" "light" ["Slice3gRefines"])
    writeOut outDir "manifest.json" ("[\n" ++ ",\n".intercalate manifestEntries.toList ++ "\n]\n")
  IO.println s!"generated slice3g instance in {outDir} ({manifestEntries.size} modules total)"
  return { s3f, unopt := U, isO0 := false, manifestEntries }

def runSlice3g (sidecarPath initBinPath runtimeBinPath outDir modPrefix name : String)
    (chunkSize : Nat := 25) (nsOverride : Option String := none) (emitAudit : Bool := true) : IO Unit := do
  let _ ← runSlice3gWithMeta sidecarPath initBinPath runtimeBinPath outDir modPrefix name chunkSize nsOverride emitAudit

/-- Batch mode for corpus sweeps: reads TSV rows `slug\tsidecar\toutDir\tmodPrefix\tname`,
    runs `runSlice3g` on each in a single Lean startup, and prints `BATCH\t<slug>\t<status>\t<ms>\t<detail>`. -/
def runSlice3gBatch (tsvPath : String) (chunkSize : Nat) : IO Unit := do
  let content ← IO.FS.readFile tsvPath
  for rawLine in content.splitOn "\n" do
    let line := rawLine.replace "\r" ""
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [slug, sidecar, outDir, modPrefix, name] =>
      let t0 ← IO.monoMsNow
      try
        runSlice3g sidecar "-" "-" outDir modPrefix name chunkSize
        let dt := (← IO.monoMsNow) - t0
        IO.println s!"BATCH\t{slug}\tok\t{dt}\t"
      catch e =>
        let dt := (← IO.monoMsNow) - t0
        let msg := (toString e).replace "\n" " " |>.replace "\t" " "
        let hasSub (sub : String) : Bool := (msg.splitOn sub).length > 1
        let status := if hasSub "pre-flight failed" || hasSub "unread ModOpt" ||
            hasSub "unsupported added" || hasSub "slice3f pre-flight" then
          "refused"
        else "error"
        IO.println s!"BATCH\t{slug}\t{status}\t{dt}\t{msg}"
    | _ =>
      IO.println s!"BATCH\t<bad-row>\terror\t0\t{line}"


/-! ## Mode 5: `e2e` end-to-end (`fe-spec` → `.bin`) whole-contract instance

`RefinesFe.lean` ends in `deploy_refines_fe` and `runtime_refines_fe`.  Generation fails unless

- the checkers accept (`Link2.checkFull`, and slice 3g's);
- the `.bin` files are the code the spec-ir file records the hashes of (`checkBytecodeHash`);
- each section's own symbol `.` has the length of its code.

The generator is not trusted: the kernel checks what it prints, and `InputCheck.lean` compares the program and the code in
the theorems with the files.  The hashes are checked here only, not by a theorem.

`ProgramOk.lean` and `ProgramSpecCheck.lean` (`program_ok`, `selectors_ok`, `spec_check`) check the program itself: its
layout and entry plan, its selectors, and fe-spec's `Program.check`.

With `Audit.lean` comes `Ends.lean`, if `scripts/TermBound.lean` finds gas bounds for the code: `runtime_ends_fe` and
`deploy_ends_fe`, the two end theorems without the excuse for running out of gas or of stack.  If it finds none, the
reason is printed and the instance has no such module. -/

/-- `scripts/TermBound.lean ends` on the instance in `dir`, whose `Bin.lean` and `RefinesFe.lean` it reads: whether it wrote
    `Ends.lean`.  Code 3 is its refusal, for want of a bound; any other is an error. -/
def runTermBound (modPrefix ns dir : String) : IO Bool := do
  let out ← IO.Process.output { cmd := "lake", args := #["--log-level=error", "lean", "scripts/TermBound.lean", "--",
    "--run", "scripts/TermBound.lean", "ends", modPrefix, ns, dir] }
  IO.print out.stdout
  match out.exitCode with
  | 0 => return true
  | 3 => return false
  | c => throw <| IO.userError s!"scripts/TermBound.lean ended with code {c}: {out.stdout}{out.stderr}"

/-- String-literal-aware replacer quoting Lean keyword structure field names (`partial`, `at`)
    emitted by `deriving Repr` for `Fe.IR` values. -/
def fixIrRepr (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut out : String := ""
  let mut inStr : Bool := false
  let mut esc : Bool := false
  let mut i : Nat := 0
  let matchAt (pos : Nat) (pat : String) : Bool := Id.run do
    let ps := pat.toList.toArray
    if pos + ps.size > n then return false
    for j in [:ps.size] do
      if cs[pos + j]! != ps[j]! then return false
    return true
  while i < n do
    let c := cs[i]!
    if inStr then
      out := out.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      i := i + 1
    else if c == '"' then
      inStr := true
      out := out.push c
      i := i + 1
    else if matchAt i "{ partial :=" then
      out := out ++ "{ «partial» :="
      i := i + 12
    else if matchAt i ", partial :=" then
      out := out ++ ", «partial» :="
      i := i + 12
    else if matchAt i "{ at :=" then
      out := out ++ "{ «at» :="
      i := i + 7
    else if matchAt i ", at :=" then
      out := out ++ ", «at» :="
      i := i + 7
    else
      out := out.push c
      i := i + 1
  return out

def repIr {α : Type} [Repr α] (x : α) : String :=
  fixIrRepr (rep x)

def fmtArrayBalanced {α : Type} (f : α → String) (xs : Array α) (chunk : Nat := 32) : String :=
  s!"Array.mk ({fmtList f xs.toList chunk})"

def fmtIrBlock (b : Fe.IR.Block) : String :=
  s!"\{ params := {fmtArrayBalanced repIr b.params 32}, statements := {fmtArrayBalanced repIr b.statements 16}, terminator := {repIr b.terminator} }"

def fmtIrBody (b : Fe.IR.Body) : String :=
  s!"\{ paramCount := {b.paramCount}, inputs := {fmtArrayBalanced repIr b.inputs 32}, values := {fmtArrayBalanced repIr b.values 32}, roots := {fmtArrayBalanced repIr b.roots 32}, blocks := {fmtArrayBalanced fmtIrBlock b.blocks 16}, entry := {b.entry}, unsafeSplits := {repIr b.unsafeSplits}, drops := {repIr b.drops}, entries := {fmtArrayBalanced repIr b.entries 16}, requirements := {fmtArrayBalanced repIr b.requirements 32} }"

def fmtIrFunc (f : Fe.IR.Func) : String :=
  let kindStr := match f.kind with
    | .intrinsic kind params result tyArgs =>
      s!"Fe.IR.FuncKind.intrinsic ({repIr kind}) ({repIr params}) {result} ({repIr tyArgs})"
    | .body owner projection dropImpl result body =>
      s!"Fe.IR.FuncKind.body ({repIr owner}) {projection} {dropImpl} {result} ({fmtIrBody body})"
  s!"\{ name := {fmtStr f.name}, mayReturn := {f.mayReturn}, kind := {kindStr} }"

def fmtFnRec (r : Fe.Link2.FnRec) : String :=
  s!"\{ symbol := {fmtStr r.symbol}, origin := {rep r.origin}, params := {fmtList rep r.params 32}, ret := {rep r.ret}, prologue := {fmtList rep r.prologue 32}, blocks := {fmtList rep r.blocks 32}, helpers := {fmtList rep r.helpers 32}, values := {fmtList rep r.values 32}, roots := {fmtList rep r.roots 32}, stmts := {fmtList rep r.stmts 32}, phis := {fmtList rep r.phis 32}, paramStores := {fmtList rep r.paramStores 32}, edges := {fmtList rep r.edges 32}, sides := {fmtList rep r.sides 32}, terms := {fmtList rep r.terms 32} }"

/-- The hash the spec-ir file records of the code the same compile produced must be that of the code in the file `path`,
    in hex. -/
def checkBytecodeHash (what : String) (recorded : Option ByteArray) (path : String) : IO Unit := do
  let some hash := recorded
    | throw (IO.userError s!"e2e pre-flight failed: the spec-ir provenance records no {what} code hash")
  let code ← IO.ofExcept (Fe.IR.hexBytes (← IO.FS.readFile path).trimAscii.toString)
  unless Fe.Host.Keccak.keccak256 code == hash do
    throw (IO.userError s!"e2e pre-flight failed: the {what} code in {path} is not the code the spec-ir provenance records")

/-! ## Contracts with immutable fields, and the deployed contract

An instance whose program has `words` immutable words differs from one with none in the check of the init section
(`initOkImm` for `initOkFull`) and in the `32 * words` bytes the deployed code has after `runtimeBin`. -/

/-- Link 2's checks of `P` against `U`, run before anything is written; the runtime section's embed in the init section. -/
def link2PreFlight (P : Fe.IR.Program) (U : Select.Handover) (plan : Fe.Link2.Plan) (name : String) : IO String := do
  let embed ←
    if P.contract.codeSlotCount == 0 then
      unless Fe.Link2.checkFull P U plan do
        throw (IO.userError s!"e2e pre-flight failed: Fe.Link2.checkFull returned false on {name}")
      pure (Fe.Link2.initEmbed? U.module U.initEntry)
    else
      unless Fe.Link2.runtimeOk P U.module U.runtimeEntry plan do
        throw (IO.userError s!"e2e pre-flight failed: Fe.Link2.runtimeOk returned false on {name}")
      unless Fe.Link2.initOkImm P U.module U.initEntry plan.fns do
        throw (IO.userError <| s!"e2e pre-flight failed: Fe.Link2.initOkImm returned false on {name} " ++
          s!"(codeSlotCount = {P.contract.codeSlotCount}; only one immutable word is supported)")
      pure (Fe.Link2.immEmbed? U.module U.initEntry)
  let some e := embed
    | throw (IO.userError s!"e2e pre-flight failed: the init section of {name} returns no embed")
  return e

/-- The chain's and link 2's counts of the bytes after the runtime code must agree, and the embed must be one
    `initOkImm_deploy` takes. -/
def immutablesPreFlight (words tailK size : Nat) : IO Unit := do
  unless tailK == words * 32 do
    throw (IO.userError s!"e2e pre-flight failed: deployTail = {tailK}, but the program has {words} immutable words")
  unless words == 0 || (size != 0 && size ≤ 2 ^ 253) do
    throw (IO.userError s!"e2e pre-flight failed: the runtime section's embed has {size} bytes")

/-- `Link2Check.lean`: the kernel's check of both sections, and the init section's embed. -/
def link2CheckThms (words : Nat) (irUExpr embedName : String) : String :=
  if words == 0 then
    s!"theorem link2_check_ok : Fe.Link2.checkFull P {irUExpr} link2Plan = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"theorem link2_embed : Fe.Link2.initEmbed? {irUExpr}.module {irUExpr}.initEntry = some {fmtStr embedName} := by\n" ++
    "  decide +kernel\n\n"
  else
    s!"theorem link2_runtime_ok : Fe.Link2.runtimeOk P {irUExpr}.module {irUExpr}.runtimeEntry link2Plan = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"theorem link2_init_ok : Fe.Link2.initOkImm P {irUExpr}.module {irUExpr}.initEntry records = true := by\n" ++
    "  decide +kernel\n\n" ++
    s!"theorem link2_embed : Fe.Link2.immEmbed? {irUExpr}.module {irUExpr}.initEntry = some {fmtStr embedName} := by\n" ++
    "  decide +kernel\n\n"

/-- `Link2Check.lean`: the bytes after the runtime code, and the bound on the deployed code's size. -/
def link2SizeThms (words : Nat) (model : String) : String :=
  s!"theorem link2_immutables : {model}.immutables = {words * 32} := by\n" ++
  "  decide +kernel\n\n" ++
  s!"theorem link2_runtime_size : runtimeBin.size {if words == 0 then "" else s!"+ {words * 32} "}< 2 ^ 256 := by\n" ++
  "  decide +kernel\n\n"

/-- `RefinesFe.lean`: the proof of `deploy_hrefines_fe`. -/
def deployHRefinesProof (words : Nat) : String :=
  let lens := "initBin.size runtimeBin.size"
  let fits := "(fun _ h => Nat.lt_trans h.2 (by decide))"
  if words == 0 then
    s!"  Fe.Link2.checkFull_deploy_sound link2_check_ok link2_embed si_runtime code_read {lens} (fun _ => si_own) link2_init_size [] _ _ {fits}\n\n"
  else
    "  Fe.Link2.initOkImm_deploy link2_init_ok link2_embed si_runtime (by decide) (by decide) code_read\n" ++
    s!"    {lens} si_own link2_init_size [] _ _ {fits}\n\n"

/-- `RefinesFe.lean`: the proof of `runtime_hrefines_fe`. -/
def runtimeHRefinesProof (words : Nat) : String :=
  if words == 0 then
    "  Fe.Link2.checkFull_runtime_sound_all (fns := records) link2_check_ok _ _ initBin.size runtimeBin.size []\n\n"
  else
    "  Fe.Link2.runtimeOk_sound_all (fns := records) link2_runtime_ok _ _ initBin.size runtimeBin.size []\n\n"

/-- `DeployedFe.lean`: the creation and runtime bytes against the program in one statement, and the same at a creation. -/
def deployedFe (words : Nat) (ns imports model : String) : String :=
  let codeTop := if words == 0 then "runtimeBin" else "runtimeBin ++ tail"
  let returns := if words == 0 then "the code it returns is `runtimeBin`; fe-spec's `initEntry` under the deployment's\nreal feed succeeds with the same accounts and the same logs;"
    else s!"the code it returns is `runtimeBin` and then {words * 32} bytes `tail`, the immutable fields; fe-spec's\n`initEntry` under the deployment's real feed succeeds with that `tail`, the same\naccounts and the same logs;"
  imports ++
  s!"namespace {ns}\n\n" ++
  "open Ethereum Ethereum.EVM Ethereum.EVM.Invariant Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H\n\n" ++
  s!"/-- **The deployed contract behaves as the program `P` means.**  When a deployment by `initBin` and any argument bytes\nsucceeds, {returns} and every call that runs that code runs out of gas or of\nstack, or ends as fe-spec's `runtime` does under that call's real feed.\n`creations := []`: as in `deploy_refines_fe`. -/\n" ++
  "theorem deployed_refines_fe :\n" ++
  s!"    RefinesDeployed .P1 initBin runtimeBin {model}\n" ++
  "      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) CalldataFits :=\n" ++
  "  Fe.Sonatina.H.deployed_refines_fe refines_bin_unopt.2 deploy_hrefines_fe refines_bin_unopt.1 runtime_hrefines_fe\n" ++
  "    (by rw [link2_immutables]; exact link2_runtime_size)\n" ++
  "    (fun σ σ₀ g A I args _ hI ho hp ha accounts g' A' code hx => by\n" ++
  "      rw [link2_immutables]\n" ++
  (if words == 0 then
    "      exact (deploy_code_bin_unopt hI ho hp ha.1 ha.2 hx).imp_left fun h => ⟨.empty, by rw [h]; simp, rfl⟩)\n\n"
  else
    "      exact deploy_code_bin_unopt hI ho hp ha.1 ha.2 hx)\n\n") ++
  s!"/-- The same at a creation: a creation `L` by an account that exists, not in a static frame, whose init code is `initBin`\nand any argument bytes, at most 49152 bytes in all, and that succeeds, leaves at `L.addr` an account with that code, and the\naccount map and logs fe-spec's `initEntry` ends with; and every call that runs that code refines fe-spec's `runtime`. -/\n" ++
  "theorem created_refines_fe {L : LambdaCall} {args : ByteArray} (hi : L.i = initBin ++ args) (hsz : L.i.size ≤ 49152)\n" ++
  "    (hs : ∃ acc, L.σ[L.s]? = some acc) (hw : L.w = true) (hz : L.run.2.2.2.2.1 = true) :\n" ++
  (if words == 0 then "    L.run.1 = L.addr ∧ " else s!"    L.run.1 = L.addr ∧ ∃ tail : ByteArray, tail.size = {words * 32} ∧\n      ") ++
  s!"(∃ acc, L.run.2.1[L.addr]? = some acc ∧ acc.code = {codeTop}) ∧\n" ++
  "      (∃ feed w, RealFeed L.frame.1 L.σ₀ L.g L.frame.2.1 L.frame.2.2 feed ∧\n" ++
  s!"        {model}.Constructs runtimeBin args\n" ++
  s!"          L.frame.2.2 (World.init L.frame.1 L.frame.2.1 feed) {if words == 0 then ".empty" else "tail"} w ∧\n" ++
  s!"        L.run.2.1 = w.accounts.insert L.addr \{ w.accounts.getD L.addr default with code := {codeTop} } ∧\n" ++
  "        w.logs = L.run.2.2.2.1.logSeries) ∧\n" ++
  s!"      ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = {codeTop} → OwnerExists σ₁ I₁ → CalldataFits I₁ →\n" ++
  s!"        RefinesForFut .P1 {model} σ₁ σ₁₀ g₁ A₁ I₁ := by\n" ++
  "  obtain ⟨ha, tail, ht, hacc, ⟨feed, w, hreal, hcon, hrun, hlog⟩, hcalls⟩ :=\n" ++
  "    deployed_refines_fe.create trivial hi hs hw (LambdaCall.frame_fits hsz) hz\n" ++
  "  rw [link2_immutables] at ht\n" ++
  (if words == 0 then
    "  obtain rfl := ByteArray.size_eq_zero_iff.mp ht\n" ++
    "  simp only [ByteArray.append_empty] at hacc hrun hcalls\n" ++
    "  exact ⟨ha, hacc, ⟨feed, w, hreal, hcon, hrun, hlog rfl⟩, hcalls⟩\n\n"
  else
    "  exact ⟨ha, tail, ht, hacc, ⟨feed, w, hreal, hcon, hrun, hlog rfl⟩, hcalls⟩\n\n") ++
  s!"end {ns}\n"

def runE2e (sidecarPath initBinPath runtimeBinPath link2Path specIrPath libraryPath
    outDir modPrefix name : String)
    (chunkSize : Nat := 10)
    (feProgram : Option (String × String) := none)
    (nsOverride : Option String := none)
    (emitAuditOpt : Option Bool := none) : IO Unit := do
  -- 1. Link2 pre-flight checks before generating files
  let sidecarText ← IO.FS.readFile sidecarPath
  let .ok U0 := Select.moduleOfUnoptimized sidecarText
    | throw (IO.userError s!"Select.moduleOfUnoptimized failed on {sidecarPath}")
  let libText ← IO.FS.readFile libraryPath
  let specIrText ← IO.FS.readFile specIrPath
  let .ok linked := Fe.IR.Program.link libText specIrText
    | throw (IO.userError s!"Fe.IR.Program.link failed on {libraryPath} + {specIrPath}")
  let P := linked.program
  let prov ← match Fe.IR.Provenance.ofJson linked.provenance with
    | .ok prov => pure prov
    | .error e => throw (IO.userError s!"e2e pre-flight failed: {specIrPath} has no provenance: {e}")
  checkBytecodeHash "creation" prov.creation initBinPath
  checkBytecodeHash "runtime" prov.runtime runtimeBinPath
  let words := P.contract.codeSlotCount
  let ids (keys : Array String) : Std.HashMap String Nat :=
    keys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let funcIds := ids linked.funcKeys
  let resolve := Fe.IR.Link.resolve (ids linked.typeKeys) funcIds
  let link2Text ← IO.FS.readFile link2Path
  let recs ← match Fe.Link2.Read.recordsOf P (fun k => funcIds[k]?) resolve U0.module link2Text with
    | .ok rs => pure rs
    | .error e => throw (IO.userError s!"Fe.Link2.Read.recordsOf failed on {link2Path}: {e}")
  let plan : Fe.Link2.Plan := { fns := recs, uncovered := [] }
  let embedName ← link2PreFlight P U0 plan name

  -- 2. Emit Slice3g files (without Audit/manifest so e2e owns them)
  let s3g ← runSlice3gWithMeta sidecarPath initBinPath runtimeBinPath outDir modPrefix name chunkSize nsOverride false
  let s3f := s3g.s3f
  let some (off, size) := s3f.before.init.symbols.lookup embedName
    | throw (IO.userError s!"e2e pre-flight failed: before.init.symbols missing {embedName}")
  unless s3f.s.runtimeAt == some (off, size) do
    throw (IO.userError s!"e2e pre-flight failed: s.runtimeAt ({repr s3f.s.runtimeAt}) != some ({off}, {size})")
  immutablesPreFlight words s3f.tailK size
  -- The model's two lengths are the sizes of the code: each section's own symbol `.` must say the same.
  for (sec, syms, len) in [("init", s3f.before.init.symbols, s3f.initBin.size),
      ("runtime", s3f.before.runtime.symbols, s3f.runtimeBin.size)] do
    unless syms.lookup "." == some (0, len) do
      throw (IO.userError s!"e2e pre-flight failed: the {sec} symbol '.' is {repr (syms.lookup ".")}, the {sec} code has {len} bytes")
  unless s3f.initBin.size < 2 ^ 256 do
    throw (IO.userError s!"e2e pre-flight failed: initBin.size >= 2^256")
  unless s3f.runtimeBin.size < 2 ^ 256 do
    throw (IO.userError s!"e2e pre-flight failed: runtimeBin.size >= 2^256")

  let ns := nsOverride.getD s!"Fe.Generated.{name}"
  let imp (m : String) := s!"import {modPrefix}.{m}"
  let emitAudit := emitAuditOpt.getD feProgram.isNone
  let mut manifestEntries := s3g.manifestEntries

  -- 3. Emit Link2Prog.lean (either `fe_program` macro mode or zero-macro sharded mode)
  match feProgram with
  | some (relLib, relSpecIr) =>
    unless (← IO.FS.readFile relLib) == libText && (← IO.FS.readFile relSpecIr) == specIrText do
      throw (IO.userError s!"e2e pre-flight failed: {relLib}, {relSpecIr} are not the files {libraryPath}, {specIrPath}")
    writeOut outDir "Link2Prog.lean" <|
      "import Fe.IR.Load\n\n" ++
      s!"namespace {ns}\n\n" ++
      s!"fe_library lib from {fmtStr relLib}\n" ++
      s!"fe_program P from {fmtStr relSpecIr} using lib\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "Link2Prog" "0" "light" [])
  | none =>
    let mut tyBody :=
      "import Fe.IR.Program\n\n" ++
      s!"namespace {ns}\n\n"
    let mut tyRefs : List String := []
    for i in [:P.types.size] do
      tyBody := tyBody ++ s!"private noncomputable def progTy_{i} : Fe.IR.TypeInfo :=\n  {repIr P.types[i]!}\n\n"
      tyRefs := tyRefs ++ [s!"progTy_{i}"]
    tyBody := tyBody ++
      s!"noncomputable def progTypes : Array Fe.IR.TypeInfo :=\n  Array.mk ({fmtList id tyRefs 16})\n\n" ++
      s!"end {ns}\n"
    writeOut outDir "Link2ProgTypes.lean" tyBody
    manifestEntries := manifestEntries.push (fmtManifestEntry "Link2ProgTypes" "0" "light" [])

    let fnShardSize := 24
    let mut fnShardMods : List String := []
    let mut fnRefs : List String := []
    let mut shIdx := 0
    let mut fIdx := 0
    while fIdx < P.funcs.size do
      let stop := min (fIdx + fnShardSize) P.funcs.size
      let modNm := s!"Link2ProgFns_{shIdx}"
      let mut fb :=
        "import Fe.IR.Program\n\n" ++
        s!"namespace {ns}\n\n"
      for j in [fIdx:stop] do
        fb := fb ++ s!"noncomputable def progFn_{j} : Fe.IR.Func :=\n  {fmtIrFunc P.funcs[j]!}\n\n"
        fnRefs := fnRefs ++ [s!"progFn_{j}"]
      fb := fb ++ s!"end {ns}\n"
      writeOut outDir s!"{modNm}.lean" fb
      manifestEntries := manifestEntries.push (fmtManifestEntry modNm "0" "light" [])
      fnShardMods := fnShardMods ++ [modNm]
      shIdx := shIdx + 1
      fIdx := stop

    let progDeps := ["Link2ProgTypes"] ++ fnShardMods
    let progImps := String.intercalate "\n" (progDeps.map imp)
    writeOut outDir "Link2Prog.lean" <|
      "import Fe.IR.Program\n" ++
      s!"{progImps}\n\n" ++
      s!"namespace {ns}\n\n" ++
      s!"private noncomputable def progContract : Fe.IR.Contract :=\n  {repIr P.contract}\n\n" ++
      "noncomputable def P : Fe.IR.Program where\n" ++
      s!"  version := {P.version}\n" ++
      s!"  target := {repIr P.target}\n" ++
      "  types := progTypes\n" ++
      s!"  funcs := Array.mk ({fmtList id fnRefs 16})\n" ++
      "  contract := progContract\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "Link2Prog" "0" "light" progDeps)

  -- 4. Emit InputCheck.lean: the printed constants against the files they were printed from, by the kernel
  let inputPath (path : String) : IO String := do
    if feProgram.isSome then return path
    return (← IO.FS.realPath path).toString
  -- Comparing two lists of bytes recurses once for each byte.
  let deep := if max s3f.initBin.size s3f.runtimeBin.size > 8000 then "set_option maxRecDepth 100000 in\n" else ""
  let progCheck ← match feProgram with
    | some _ => pure ""
    | none => pure <|
      s!"fe_program_check P_eq : P from {fmtStr (← inputPath specIrPath)}\n  using {fmtStr (← inputPath libraryPath)}\n\n"
  writeOut outDir "InputCheck.lean" <|
    "import Fe.Sonatina.Link2.ProgramCheck\n" ++
    s!"{imp "Bin"}\n{imp "Link2Prog"}\n\n" ++
    "/-!\nThe constants the theorems are about, against the compiler's files.  Each command adds a theorem of the kernel,\n" ++
    "`constant = literal`.  That the literal is the file's content is not a theorem: it rests on the reader and on `ToExpr`\n" ++
    "(`Fe/Sonatina/Link2/ProgramCheck.lean`)" ++
    (if feProgram.isSome then ", as `P` itself does, which `fe_program` loads.\n-/\n\n" else ".\n-/\n\n") ++
    s!"namespace {ns}\n\n" ++ progCheck ++
    s!"{deep}fe_code_check initBin_eq : initBin from {fmtStr (← inputPath initBinPath)}\n\n" ++
    s!"{deep}fe_code_check runtimeBin_eq : runtimeBin from {fmtStr (← inputPath runtimeBinPath)}\n\n" ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "InputCheck" "1" "light" ["Bin", "Link2Prog"])

  -- The checks of the program itself, beside the end theorems.  `program_ok` is quick; the other two are not, and take up
  -- to 15 GB (FeERC20).  For small programs, `ProgramSpecCheck` checks both in one module after `RefinesFe`.  For large
  -- programs (> 80 functions or > 6 arms, e.g. WETH9), `SpecCheckSplit` shards `P.funcs` and `selectorsOk` across
  -- bounded-memory heavy modules and reassembles `selectors_ok` and `spec_check` in `ProgramSpecCheck`.
  writeOut outDir "ProgramOk.lean" <|
    s!"import Fe.Sonatina.Link2.ProgramOk\n{imp "Link2Prog"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "/-- The program's layout and entry plan pass the check (`Fe/Sonatina/Link2/ProgramOk.lean` says what that guarantees). -/\n" ++
    "theorem program_ok : Fe.Link2.ProgramOk.programOk P = true := by decide +kernel\n\n" ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "ProgramOk" "1" "light" ["Link2Prog"])
  let shardSpecCheck := P.funcs.size > 80 || P.contract.runtime.arms.size > 6
  let mut specCheckDeps : List String := ["Link2Prog", "RefinesFe"]
  if !shardSpecCheck then
    writeOut outDir "ProgramSpecCheck.lean" <|
      s!"import Fe.Sonatina.Link2.ProgramOk\nimport Fe.IR.Check\n{imp "Link2Prog"}\n" ++
      s!"-- Not needed: it keeps two large modules from being compiled at once.\n{imp "RefinesFe"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "/-- Each selector is the first four bytes of the Keccak-256 of its signature. -/\n" ++
      "theorem selectors_ok : Fe.Link2.ProgramOk.selectorsOk P = true := by decide +kernel\n\n" ++
      "/-- fe-spec's well-formedness check accepts the program. -/\n" ++
      "theorem spec_check : (P.check matches .ok _) = true := by decide +kernel\n\n" ++
      s!"end {ns}\n"
  else
    let fnChunk := 60
    let selChunk := 4
    let nFns := P.funcs.size
    let nArms := P.contract.runtime.arms.size
    writeOut outDir "SpecCheckHead.lean" <|
      s!"import Fe.Sonatina.Link2.SpecCheckSplit\n{imp "Link2Prog"}\n\n" ++
      s!"namespace {ns}\n\n" ++
      s!"theorem spec_funcs_le : P.funcs.size ≤ {nFns} := by decide +kernel\n\n" ++
      s!"theorem spec_arms_le : P.contract.runtime.arms.size ≤ {nArms} := by decide +kernel\n\n" ++
      "theorem spec_check_head : Fe.Link2.SpecCheckSplit.isOk (Fe.Link2.SpecCheckSplit.checkHead P) = true := by decide +kernel\n\n" ++
      "theorem spec_check_tail : Fe.Link2.SpecCheckSplit.isOk (Fe.Link2.SpecCheckSplit.checkTail P) = true := by decide +kernel\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "SpecCheckHead" "1" "light" ["Link2Prog"])
    let mut fnMods : List String := []
    let mut fnThms : List String := []
    let numFnShards := max 1 ((nFns + fnChunk - 1) / fnChunk)
    for si in [:numFnShards] do
      let lo := si * fnChunk
      let hi := min (lo + fnChunk) nFns
      let modName := s!"SpecCheckFns_{si}"
      let thmName := s!"spec_funcs_slice_{si}"
      writeOut outDir s!"{modName}.lean" <|
        s!"import Fe.Sonatina.Link2.SpecCheckSplit\n{imp "Link2Prog"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        s!"theorem {thmName} : Fe.Link2.SpecCheckSplit.funcsSliceOk P {lo} {hi} = true := by decide +kernel\n\n" ++
        s!"end {ns}\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry modName "1" "heavy" ["Link2Prog"])
      fnMods := fnMods ++ [modName]
      fnThms := fnThms ++ [thmName]
    let mut selMods : List String := []
    let mut selThms : List String := []
    let numSelShards := max 1 ((nArms + selChunk - 1) / selChunk)
    for sj in [:numSelShards] do
      let lo := sj * selChunk
      let hi := min (lo + selChunk) nArms
      let modName := s!"SpecCheckSel_{sj}"
      let thmName := s!"spec_sel_slice_{sj}"
      writeOut outDir s!"{modName}.lean" <|
        s!"import Fe.Sonatina.Link2.SpecCheckSplit\n{imp "Link2Prog"}\n\n" ++
        s!"namespace {ns}\n\n" ++
        s!"theorem {thmName} : Fe.Link2.SpecCheckSplit.selectorsSliceOk P {lo} {hi} = true := by decide +kernel\n\n" ++
        s!"end {ns}\n"
      manifestEntries := manifestEntries.push (fmtManifestEntry modName "1" "heavy" ["Link2Prog"])
      selMods := selMods ++ [modName]
      selThms := selThms ++ [thmName]
    let combineExpr (combFn : String) (thms : List String) : String :=
      match thms with
      | [] => "by decide +kernel"
      | t :: rest => rest.foldl (fun acc t' => s!"({combFn} (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) {acc} {t'})") t
    let fnProof := combineExpr "Fe.Link2.SpecCheckSplit.funcsSliceOk_combine" fnThms
    let selProof := combineExpr "Fe.Link2.SpecCheckSplit.selectorsSliceOk_combine" selThms
    let allShardMods := ["SpecCheckHead"] ++ fnMods ++ selMods
    let shardImps := "\n".intercalate (allShardMods.map imp)
    writeOut outDir "ProgramSpecCheck.lean" <|
      s!"import Fe.Sonatina.Link2.ProgramOk\nimport Fe.IR.Check\nimport Fe.Sonatina.Link2.SpecCheckSplit\n{imp "Link2Prog"}\n{shardImps}\n\n" ++
      s!"namespace {ns}\n\n" ++
      "/-- Each selector is the first four bytes of the Keccak-256 of its signature. -/\n" ++
      "theorem selectors_ok : Fe.Link2.ProgramOk.selectorsOk P = true :=\n" ++
      s!"  Fe.Link2.SpecCheckSplit.selectorsOk_of_slice spec_arms_le {selProof}\n\n" ++
      "/-- fe-spec's well-formedness check accepts the program. -/\n" ++
      "theorem spec_check : (P.check matches .ok _) = true := by\n" ++
      s!"  rw [Fe.Link2.SpecCheckSplit.check_of_split spec_funcs_le spec_check_head {fnProof} spec_check_tail]\n\n" ++
      s!"end {ns}\n"
    specCheckDeps := ["Link2Prog"] ++ allShardMods

  -- 5. Emit Link2Plan.lean (sharded if large so no file is huge)
  let recArr := recs.toArray
  let recShardSize := 25
  if recArr.size <= recShardSize then
    let mut pb :=
      "import Fe.Sonatina.Link2.Plan\n\n" ++
      s!"namespace {ns}\n\n"
    let mut recRefs : List String := []
    for i in [:recArr.size] do
      pb := pb ++ s!"private noncomputable def rec_{i} : Fe.Link2.FnRec :=\n  {fmtFnRec recArr[i]!}\n\n"
      recRefs := recRefs ++ [s!"rec_{i}"]
    pb := pb ++
      s!"noncomputable def records : List Fe.Link2.FnRec :=\n  {fmtList id recRefs 16}\n\n" ++
      "noncomputable def link2Plan : Fe.Link2.Plan := { fns := records, uncovered := [] }\n\n" ++
      s!"end {ns}\n"
    writeOut outDir "Link2Plan.lean" pb
    manifestEntries := manifestEntries.push (fmtManifestEntry "Link2Plan" "0" "light" [])
  else
    let mut recShardMods : List String := []
    let mut recRefs : List String := []
    let mut shIdx := 0
    let mut rIdx := 0
    while rIdx < recArr.size do
      let stop := min (rIdx + recShardSize) recArr.size
      let modNm := s!"Link2Plan_{shIdx}"
      let mut sb :=
        "import Fe.Sonatina.Link2.Plan\n\n" ++
        s!"namespace {ns}\n\n"
      for j in [rIdx:stop] do
        sb := sb ++ s!"noncomputable def rec_{j} : Fe.Link2.FnRec :=\n  {fmtFnRec recArr[j]!}\n\n"
        recRefs := recRefs ++ [s!"rec_{j}"]
      sb := sb ++ s!"end {ns}\n"
      writeOut outDir s!"{modNm}.lean" sb
      manifestEntries := manifestEntries.push (fmtManifestEntry modNm "0" "light" [])
      recShardMods := recShardMods ++ [modNm]
      shIdx := shIdx + 1
      rIdx := stop
    let planImps := String.intercalate "\n" (recShardMods.map imp)
    writeOut outDir "Link2Plan.lean" <|
      "import Fe.Sonatina.Link2.Plan\n" ++
      s!"{planImps}\n\n" ++
      s!"namespace {ns}\n\n" ++
      s!"noncomputable def records : List Fe.Link2.FnRec :=\n  {fmtList id recRefs 16}\n\n" ++
      "noncomputable def link2Plan : Fe.Link2.Plan := { fns := records, uncovered := [] }\n\n" ++
      s!"end {ns}\n"
    manifestEntries := manifestEntries.push (fmtManifestEntry "Link2Plan" "0" "light" recShardMods)

  -- The model the theorems state: both lengths are the sizes of the code itself, and no creation code is known.
  let model := "(Fe.Link2.feModel P initBin.size runtimeBin.size (creations := []))"

  -- 6. Emit Link2Check.lean (Layer 1 kernel check)
  let unoptMod := if s3g.isO0 then "PipeIr" else "ModMeta"
  let irUExpr := if s3g.isO0 then "ir" else "unopt"
  writeOut outDir "Link2Check.lean" <|
    (if words == 0 then "import Fe.Sonatina.Link2.Check\n" else "import Fe.Sonatina.Link2.EntryInitImm\n") ++
    "import Fe.Sonatina.Stage3.Place.DeployCheck\n" ++
    s!"{imp "Bin"}\n{imp "Slice1Data"}\n{imp "PipeBefore"}\n{imp unoptMod}\n{imp "Link2Prog"}\n{imp "Link2Plan"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    link2CheckThms words irUExpr embedName ++
    s!"theorem link2_si_runtime : before.init.symbols.lookup {fmtStr embedName} = some ({off}, {size}) := by\n" ++
    "  decide +kernel\n\n" ++
    "/-- The init section's length in its symbol table is the size of the init code. -/\n" ++
    "theorem link2_si_own : before.init.symbols.lookup \".\" = some (0, initBin.size) := by\n" ++
    "  decide +kernel\n\n" ++
    "/-- The runtime section's length in its symbol table is the size of the runtime code. -/\n" ++
    "theorem link2_sr_own : before.runtime.symbols.lookup \".\" = some (0, runtimeBin.size) := by\n" ++
    "  decide +kernel\n\n" ++
    "theorem link2_init_size : initBin.size < 2 ^ 256 := by\n" ++
    "  decide +kernel\n\n" ++
    s!"theorem link2_runtime_at : s.runtimeAt = some ({off}, {size}) := by\n" ++
    "  decide +kernel\n\n" ++
    link2SizeThms words model ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "Link2Check" "1" "heavy" ["Bin", "Slice1Data", "PipeBefore", unoptMod, "Link2Prog", "Link2Plan"])

  -- 7. Emit RefinesFe.lean (Layer 2 composition: ZERO decide +kernel!)
  let symExprI := "(front.before (head.before (early.before (mem.before (pre.before before))))).init.symbols"
  let symExprR := "(front.before (head.before (early.before (mem.before (pre.before before))))).runtime.symbols"
  let objUnopt := s!"Object.ofModule unopt.module unopt.initEntry unopt.runtimeEntry\n        {symExprI}\n        {symExprR}"
  let creationsDoc := "`creations := []`: the model knows the creation code of no other contract.  A run that needs one has no meaning\n" ++
    "in it, and the theorem does not excuse such a run."
  writeOut outDir "RefinesFe.lean" <|
    "import Fe.Sonatina.Link2.Check\n" ++
    s!"{imp "Slice3gRefines"}\n{imp "Link2Check"}\n{imp "InputCheck"}\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place\n\n" ++
    s!"theorem code_read (args : ByteArray) : (initBin ++ args).readWithPadding {off} {size} = runtimeBin := by\n" ++
    "  obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read (Sidecar.deployTail_embeds deploy_tail)\n" ++
    "  rw [link2_runtime_at] at hat\n" ++
    "  cases hat\n" ++
    "  rw [code_init, code_runtime] at hread\n" ++
    "  exact hread args\n\n" ++
    "private theorem si_runtime :\n" ++
    s!"    {symExprI}.lookup {fmtStr embedName} = some ({off}, {size}) := by\n" ++
    "  rw [(pipe_before_symbols front head early mem pre before).1]\n" ++
    "  exact link2_si_runtime\n\n" ++
    "private theorem si_own :\n" ++
    s!"    {symExprI}.lookup \".\" = some (0, initBin.size) := by\n" ++
    "  rw [(pipe_before_symbols front head early mem pre before).1]\n" ++
    "  exact link2_si_own\n\n" ++
    "theorem deploy_hrefines_fe :\n" ++
    "    Fe.Link2.HRefinesDeployFe\n" ++
    s!"      ({objUnopt})\n" ++
    s!"      {model} initBin runtimeBin\n" ++
    "      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=\n" ++
    deployHRefinesProof words ++
    "theorem runtime_hrefines_fe :\n" ++
    "    Fe.Link2.HRefinesFe\n" ++
    s!"      ({objUnopt})\n" ++
    s!"      {model} CalldataFits :=\n" ++
    runtimeHRefinesProof words ++
    s!"/-- Deployment by `initBin`, with any arguments, runs out of gas or of stack or ends as the program `P` means.\n{creationsDoc} -/\n" ++
    "theorem deploy_refines_fe :\n" ++
    s!"    RefinesDeployFutOn .P1 initBin runtimeBin {model}\n" ++
    "      (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=\n" ++
    "  refines_bin_unopt.2.toFe deploy_hrefines_fe\n\n" ++
    s!"/-- Every call of `runtimeBin` runs out of gas or of stack or ends as the program `P` means.\n{creationsDoc} -/\n" ++
    "theorem runtime_refines_fe :\n" ++
    s!"    RefinesOnFut .P1 runtimeBin {model}\n      CalldataFits :=\n" ++
    "  refines_bin_unopt.1.toFe runtime_hrefines_fe link2_immutables link2_runtime_size\n\n" ++
    s!"end {ns}\n"
  manifestEntries := manifestEntries.push (fmtManifestEntry "RefinesFe" "2" "heavy" ["Slice3gRefines", "Link2Check", "InputCheck"])

  writeOut outDir "DeployedFe.lean" <|
    deployedFe words ns s!"import Fe.Sonatina.Link2.Deployed\n{imp "RefinesFe"}\n\n" model
  manifestEntries := manifestEntries.push (fmtManifestEntry "DeployedFe" "3" "light" ["RefinesFe"])

  manifestEntries := manifestEntries.push (fmtManifestEntry "ProgramSpecCheck" (if shardSpecCheck then "2" else "3") (if shardSpecCheck then "light" else "heavy") specCheckDeps)

  if emitAudit then
    let ends ← runTermBound modPrefix ns outDir
    if ends then manifestEntries := manifestEntries.push (fmtManifestEntry "Ends" "3" "light" ["RefinesFe"])
    writeOut outDir "Audit.lean" <|
      s!"{imp "DeployedFe"}\n{imp "ProgramOk"}\n{imp "ProgramSpecCheck"}\n" ++ (if ends then s!"{imp "Ends"}\n" else "") ++ "\n" ++
      s!"#check @{ns}.deploy_refines_fe\n" ++
      s!"#check @{ns}.runtime_refines_fe\n" ++
      s!"#check @{ns}.deployed_refines_fe\n" ++
      s!"#check @{ns}.created_refines_fe\n" ++
      s!"#print axioms {ns}.deployed_refines_fe\n" ++
      s!"#print axioms {ns}.created_refines_fe\n" ++
      s!"#print axioms {ns}.deploy_refines_fe\n" ++
      s!"#print axioms {ns}.runtime_refines_fe\n" ++
      (if feProgram.isSome then "" else s!"#print axioms {ns}.P_eq\n") ++
      s!"#print axioms {ns}.initBin_eq\n" ++
      s!"#print axioms {ns}.runtimeBin_eq\n" ++
      s!"#print axioms {ns}.program_ok\n" ++
      s!"#print axioms {ns}.selectors_ok\n" ++
      s!"#print axioms {ns}.spec_check\n" ++
      (if ends then s!"#print axioms {ns}.runtime_ends_fe\n#print axioms {ns}.deploy_ends_fe\n" else "")
    manifestEntries := manifestEntries.push (fmtManifestEntry "Audit" "4" "light"
      (["DeployedFe", "ProgramOk", "ProgramSpecCheck"] ++ if ends then ["Ends"] else []))
    writeOut outDir "manifest.json" ("[\n" ++ ",\n".intercalate manifestEntries.toList ++ "\n]\n")
  IO.println s!"generated e2e instance in {outDir} ({manifestEntries.size} modules total; initBin.size={s3f.initBin.size}, runtimeBin.size={s3f.runtimeBin.size}, embed={embedName}@({off},{size}), recs={recArr.size})"

end GenInstance

private def parseFlags (rest : List String) :
    Nat × Option (String × String) × Option String × Option Bool := Id.run do
  let mut chunkSize := 10
  let mut feProgram : Option (String × String) := none
  let mut nsOverride : Option String := none
  let mut emitAuditOpt : Option Bool := none
  let mut cur := rest
  while !cur.isEmpty do
    match cur with
    | "--chunk" :: n :: tl =>
      chunkSize := n.toNat?.getD 10
      cur := tl
    | "--fe-program" :: relLib :: relSpec :: tl =>
      feProgram := some (relLib, relSpec)
      cur := tl
    | "--ns" :: ns :: tl =>
      nsOverride := some ns
      cur := tl
    | "--no-audit" :: tl =>
      emitAuditOpt := some false
      cur := tl
    | "--audit" :: tl =>
      emitAuditOpt := some true
      cur := tl
    | _ :: tl =>
      cur := tl
    | [] => break
  return (chunkSize, feProgram, nsOverride, emitAuditOpt)

def main (args : List String) : IO Unit := do
  match args with
  | ["slice3f", sidecar, initBin, runtimeBin, outDir, modPrefix, name] =>
    GenInstance.runSlice3f sidecar initBin runtimeBin outDir modPrefix name
  | "slice3g" :: sidecar :: initBin :: runtimeBin :: outDir :: modPrefix :: name :: rest =>
    let (chunkSize, _, nsOverride, emitAuditOpt) := parseFlags rest
    GenInstance.runSlice3g sidecar initBin runtimeBin outDir modPrefix name chunkSize nsOverride (emitAuditOpt.getD true)
  | "e2e" :: sidecar :: initBin :: runtimeBin :: link2 :: specIr :: library :: outDir :: modPrefix :: name :: rest =>
    let (chunkSize, feProgram, nsOverride, emitAuditOpt) := parseFlags rest
    GenInstance.runE2e sidecar initBin runtimeBin link2 specIr library outDir modPrefix name chunkSize feProgram nsOverride emitAuditOpt
  | "slice3g-batch" :: tsvPath :: rest =>
    let (chunkSize, _, _, _) := parseFlags rest
    GenInstance.runSlice3gBatch tsvPath chunkSize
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
    IO.println "  slice3g SIDECAR INIT.BIN RUNTIME.BIN OUTDIR MODPREFIX NAME [--chunk N] [--ns NS] [--no-audit]"
    IO.println "  e2e SIDECAR INIT.BIN RUNTIME.BIN LINK2 SPEC_IR LIBRARY OUTDIR MODPREFIX NAME [--chunk N] [--fe-program REL_LIB REL_SPEC_IR] [--ns NS] [--no-audit]"
    IO.println "  objls SIDECAR FUNC OUTDIR MODPREFIX NAME [--split]"
    IO.println "  inline SIDECAR OUTDIR MODPREFIX NAME [--chunk N]"
