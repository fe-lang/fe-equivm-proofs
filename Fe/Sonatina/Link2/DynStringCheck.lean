import Fe.Sonatina.Link2.EventsCheck
import Fe.Sonatina.Link2.DynStringMem
import Fe.Sonatina.Link2.RevertErrorCheck

/-!
# Link 2 M5b Phase 1: Decidable structural checkers for `DynString` storage, literals, and dynamic ABI return

Kernel-decidable structural matchers (`HFunc` + `Fe.IR.Body` + `Fe.IR.Program`) for:
1. String literal `const value` heap allocation (`dynStringLitUOk`, `dynStringLitNOk`, `dynStringInitLiteralsOk`),
2. `keccak_words<1>`, `array_data_slot`, `Payload::locate`, `leading_bytes`, `word_count`, `stored_len`,
   `MemSlice::word_at`, `payload_word`, and `SolString::store` (`dynStringStoreOk`),
3. `alloc_bytes`, `round_up_words`, `mem_word_at`, `from_validated_abi_tail`, `from_abi_tail`,
   and `SolString::load` (`dynStringLoadOk`),
4. Dynamic ABI return chain: `DynString::encoded_size`, `DynString::payload_size`, `abi_field_size<DynString>`,
   `abi_single_root_size<DynString>`, `AbiFrame::len`, `copy_raw`, `copy`, `AbiFrame::copy_from`,
   `DynString::encode`, `encode_field<Sol, DynString>`, `encode_single_root_alloc<Sol, DynString>`,
   `encode_return_alloc<Sol, DynString>`, `return_data`, `return_bytes`, and `return_value<Sol, DynString>`
   (`returnValueDynOk`),
5. Mutable `objectRef` helpers: `SolWord::set<u8>` (`solWordSetOk`), `SolSlot::write<u8>` (`solSlotWriteOk`),
   `MemBuffer::set_len` (`memBufferSetLenOk`), and `recv_Name` / `recv_Symbol` wrappers (`recvLoadDynStringOk`).

Reuses M3/M4 checkers from `EventsCheck.lean` and `MappingSlotHelpers2.lean` without duplication.
-/

namespace Fe.Link2.DynString

open Fe.IR Fe.Sonatina Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule)

/-! ## Section 1: Small U/N helpers and hex literal decoding -/

/-- Pure total hex decoder matching `Fe.Sem.hexBytes`. -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexPairs : List Nat → Option (List Nat)
  | [] => some []
  | hi :: lo :: rest => (hexPairs rest).map ((hi * 16 + lo) :: ·)
  | [_] => none

def hexBytes? (hex : String) : Option (List Nat) :=
  (hex.toList.mapM hexDigit?).bind hexPairs

/-- Pack up to 32 bytes into a single left-aligned big-endian 256-bit word. -/
def packWordLeft (bs : List Nat) : Nat :=
  let pad := bs ++ List.replicate (32 - bs.length) 0
  pad.foldl (fun acc b => acc * 256 + b) 0

/-- Split a byte list into left-aligned 32-byte big-endian words (fuel = `bs.length`). -/
def bytesToBeWordsAux : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs => packWordLeft (bs.take 32) :: bytesToBeWordsAux fuel (bs.drop 32)

def bytesToBeWords (bs : List Nat) : List Nat :=
  bytesToBeWordsAux bs.length bs

/-- Check whether a U struct type is `{i256, i256, i256}` (`DynString` / `MemBuffer`). -/
def isTripleI256Struct (U : HModule) : Ty → Bool
  | .struct s => U.structs.lookup s == some [.int 256, .int 256, .int 256]
  | _ => false

/-- Check whether a U struct type is `{i256, i256}` (`MemSlice` / `AbiFrame` / `Location`). -/
def isPairI256Struct (U : HModule) : Ty → Bool
  | .struct s => U.structs.lookup s == some [.int 256, .int 256]
  | _ => false

/-- Check whether a U struct type is `{i256}` (`SolWord` / `Panic` / `Address`). -/
def isSingleI256Struct (U : HModule) : Ty → Bool
  | .struct s => U.structs.lookup s == some [.int 256]
  | _ => false

/-- Check whether a `Statement` is a no-op unit define (`define v (const unit)`). -/
def hasCapFieldDS (P : Program) (b : Body) (v : ValueId) (fidx : Nat) : Bool :=
  match b.values[v]? with
  | some vi =>
    match P.types[vi.ty]? with
    | some ti =>
      match ti.kind with
      | .capability _ sty =>
        match P.types[sty]? with
        | some si =>
          match si.kind with
          | .struct fs => fidx < fs.size
          | _ => false
        | none => false
      | _ => false
    | none => false
  | none => false

def hasCapTargetDS (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi =>
    match P.types[vi.ty]? with
    | some ti => match ti.kind with | .capability _ _ => true | _ => false
    | none => false
  | none => false

def isU256Val (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi => isIntTy P vi.ty 256 false
  | none => false

def isAnyIntVal (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi =>
    match P.types[vi.ty]? with
    | some ti => match ti.kind with | .int _ _ => true | _ => false
    | none => false
  | none => false

def isRootSlot (rt : RootInfo) : Bool :=
  match rt.kind with | .localSlot _ | .paramPlace _ => true | _ => false

/-- Check that `sid` is a single unconditional drop with empty path and empty flags. -/
def dropSingleOkDS (b : Body) (sid : Nat) : Bool :=
  match b.drops with
  | some d =>
    match d.drops.find? (·.statement == sid) with
    | some dr =>
      match dr.parts.toList with
      | [pt] => pt.flags.isEmpty && pt.path.isEmpty
      | _ => false
    | none => false
  | none => false

/-- Check `core::ptr::cast<u8, u8>` on N: 1-param simple body with 2 forwards returning param 0. -/
def castPtrNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.forward f0)⟩,
         ⟨_, .define v2 (.forward f1)⟩],
        .return (some nr) =>
        v1 < b.values.size && v2 < b.values.size &&
        f0.value == 0 && f1.value == v1 && nr.value == v2
      | _, _ => false
    | none => false
  | none => false

/-- Check `core::ptr::dealloc_raw`: intrinsic `Builtin.Free` with 1 parameter. -/
def deallocRawNOk (P : Program) (gN : FuncId) : Bool :=
  match P.funcs[gN]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .Free) params _ _ =>
      params.size == 1 && (params[0]?.bind (P.types[·]?)).isSome
    | _ => false
  | none => false

/-- Check `core::ptr::dealloc<u8>`: 1-block body calling `castPtrNOk` then `deallocRawNOk`. -/
def deallocNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk0 =>
      blk0.params.isEmpty &&
      match blk0.statements.toList, blk0.terminator with
      | [⟨_, .define v1 (.call _ gCast args1 effs1)⟩,
         ⟨_, .define v2 (.call _ gRaw args2 effs2)⟩],
        .return none =>
        v1 < b.values.size && v2 < b.values.size && v1 != 0 && v2 != 0 && v2 != v1 &&
        args1.toList.map (·.value) == [0] && effs1.isEmpty &&
        args2.toList.map (·.value) == [v1] && effs2.isEmpty &&
        castPtrNOk P gCast && deallocRawNOk P gRaw
      | _, _ => false
    | none => false
  | none => false

/-- Check `<core::abi::DynString as core::ops::Drop>::drop`: `dropImpl = true`, projects field 0,
    calls `deallocNOk`, field-wise drops `self` (whose 3 fields all have `dropGlue = false`), returns unit. -/
def dynStringDropImplNOk (P : Program) (gDrop : FuncId) (dsTy : TypeId) : Bool :=
  match P.funcs[gDrop]? with
  | some fn =>
    match fn.kind with
    | .body _ _ true _ b =>
      b.entry == 0 && b.paramCount == 1 && b.roots.isEmpty &&
      b.inputs.size == 1 && b.values.size > 2 &&
      (match b.drops with | none => false | some d => d.flags.isEmpty && d.updates.isEmpty) &&
      (match b.inputs[0]?, b.values[0]? with
       | some inp, some vi0 =>
         (inp.input matches .param 0 _ _) && inp.target == .value 0 &&
         vi0.ty == dsTy && (vi0.definition == .entryParam 0) &&
         match P.types[dsTy]? with
         | some ti =>
           isDynBytesLike P ti && !capTy P dsTy &&
           match Fe.Sem.fieldTys ti with
           | some fts =>
             fts.size == 3 &&
             fts.all fun fty =>
               match P.types[fty]? with
               | some fti => !fti.dropGlue
               | none => false
           | none => false
         | none => false
       | _, _ => false) &&
      match b.blocks[0]? with
      | some blk0 =>
        blk0.params.isEmpty &&
        match blk0.statements.toList, blk0.terminator with
        | [⟨_, .define v1 (.projectValue op0 pth0)⟩,
           ⟨_, .define v2 (.call _ gDealloc args1 effs1)⟩,
           ⟨sidD, .drop (.value vd)⟩],
          .return none =>
          v1 < b.values.size && v2 < b.values.size && v1 != 0 && v2 != 0 && v2 != v1 &&
          op0.value == 0 && pth0.toList == [.field 0] &&
          args1.toList.map (·.value) == [v1] && effs1.isEmpty &&
          vd == 0 && deallocNOk P gDealloc && dropSingleOkDS b sidD
        | _, _ => false
      | none => false
    | _ => false
  | none => false

def allocBytesPanic65Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some f, some b =>
    match b1.body, b1.term with
    | [⟨[(vGt, .int 1)], .base (.cmp .gt (.var a0) (.imm 256 maxA))⟩],
      .base (.br (.var aGt) bidOom _) =>
      a0 == v0 && aGt == vGt && maxA == 2 ^ 64 - 1 &&
      match f.block? bidOom, b.blocks[0]?, b.blocks[1]? with
      | some bOom, some nb0, some nb1 =>
        bOom.phis.isEmpty && bOom.body.isEmpty &&
        bOom.term == .revertWord (.imm 32 1313373041) (.imm 256 65) &&
        nb1.params.isEmpty &&
        (match nb0.terminator with
         | .branch _ tT _ => tT.block == 1 && tT.args.isEmpty
         | _ => false) &&
        (match nb1.statements.toList, nb1.terminator with
         | [⟨_, .define v4 (.const c65)⟩,
            ⟨_, .define v5 (.call _ pcN aPc ePc)⟩],
           .unreachable =>
           v4 < b.values.size && v5 < b.values.size &&
           sconstInt? P c65 == some 65 && callArgsIs aPc ePc [v4] &&
           match P.funcs[pcN]? with
           | some fn =>
             match fn.kind with
             | .intrinsic (.builtin .PanicCode) ps _ _ =>
               ps.size == 1 && isIntTy P (unwrapViewTy P ps[0]!) 256 false
             | _ => false
           | none => false
         | _, _ => false)
      | _, _, _ => false
    | _, _ => false
  | _, _, _ => false

def newUninitPanic65Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(p0, .int 256)], b1), some b =>
    match b1.body, b.blocks[0]? with
    | ⟨[(v2, .int 256)], .base (.call gAllocU [.var a0])⟩ :: _, some nb0 =>
      a0 == p0 && v2 != p0 &&
      match nb0.statements.toList with
      | ⟨_, .define _ (.call _ gAllocN _ _)⟩ :: _ =>
        allocBytesPanic65Ok P U gAllocU gAllocN
      | _ => false
    | _, _ => false
  | _, _ => false

def memBufferNewPanic65Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some b =>
    match b1.body, b.blocks[0]? with
    | ⟨[(_, .struct _)], .base (.call nuU [.var a0])⟩ :: _, some nb0 =>
      a0 == v0 &&
      match nb0.statements.toList with
      | ⟨_, .define _ (.call _ nuN _ _)⟩ :: _ => newUninitPanic65Ok P U nuU nuN
      | _ => false
    | _, _ => false
  | _, _ => false

def isUnitDefine (st : Statement) : Bool :=
  match st.kind with
  | .define _ (.const (.value .unit)) => true
  | _ => false

/-- Check whether an N function `fid` is `core::ptr::offset_bytes<u8>` (builtin `PtrOffsetBytes`). -/
def isPtrOffsetBytesN (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .PtrOffsetBytes) ps res _ =>
      ps.size == 2 && P.types[ps[0]!]?.isSome && P.types[ps[1]!]?.isSome &&
      isPtrTy P (unwrapViewTy P ps[0]!) &&
      isIntTy P (unwrapViewTy P ps[1]!) 256 false &&
      isPtrTy P res
    | _ => false
  | none => false

/-- Check whether an N function `fid` is `core::num::from_be<u256>` (identity on big-endian EVM). -/
def isFromBeU256N (P : Program) (fid : FuncId) : Bool :=
  P.target.name == "evm" &&
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .FromBigEndian) ps res _ =>
      ps.size == 1 && P.types[ps[0]!]?.isSome &&
      isIntTy P (unwrapViewTy P ps[0]!) 256 false &&
      isIntTy P res 256 false
    | _ => false
  | none => false

/-- Check whether an N function `fid` is `core::abi::DynString::span#ref` (projection returning
    `MemSlice<u8>` from `(ptr + 32, len)`). -/
def dynStringSpanRefNOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 [0] && b.blocks.size == 2 &&
    match b.blocks[0]?, b.blocks[1]? with
    | some blk, some blk1 =>
      blk.params.isEmpty && blk1.params.isEmpty &&
      match blk.statements.toList, blk.terminator, blk1.statements.toList, blk1.terminator with
      | [⟨_, .define vPtr (.load pl0 _)⟩,
         ⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vOff (.call _ offN argsOff effsOff)⟩,
         ⟨_, .define vLen (.load pl1 _)⟩,
         ⟨_, .define vSl (.call _ frpN argsFrp effsFrp)⟩],
        .yield yv res,
        [⟨_, .end acc⟩], .return none =>
        vPtr < b.values.size && v32 < b.values.size && vOff < b.values.size &&
        vLen < b.values.size && vSl < b.values.size &&
        vPtr != 0 && v32 != 0 && v32 != vPtr && vOff != 0 && vOff != vPtr &&
        vLen != 0 && vLen != vOff && vSl != 0 &&
        hasCapFieldDS P b 0 0 && hasCapFieldDS P b 0 1 &&
        pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
        sconstInt? P c32 == some 32 &&
        isPtrOffsetBytesN P offN && callArgsIs argsOff effsOff [vPtr, v32] &&
        pl1.base == .capabilityTarget 0 && projFieldIs pl1.path 1 &&
        memSliceFromRawPartsRefOk P frpN && callArgsIs argsFrp effsFrp [vOff, vLen] &&
        yv.value == vSl && res.block == 1 && res.args.isEmpty && acc == vSl
      | _, _, _, _ => false
    | _, _ => false
  | none => false

/-- Check whether an N function `fid` is `core::abi::DynString::encoded_span` (projection returning
    `MemSlice<u8>` from `(ptr, word_to_usize(encoded_size))`). -/
def dynStringEncodedSpanNOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 [0] && b.blocks.size == 2 &&
    match b.blocks[0]?, b.blocks[1]? with
    | some blk, some blk1 =>
      blk.params.isEmpty && blk1.params.isEmpty &&
      match blk.statements.toList, blk.terminator, blk1.statements.toList, blk1.terminator with
      | [⟨_, .define vPtr (.load pl0 _)⟩,
         ⟨_, .define vEnc (.load pl2 _)⟩,
         ⟨_, .define vUsz (.call _ wtuN argsWtu effsWtu)⟩,
         ⟨_, .define vSl (.call _ frpN argsFrp effsFrp)⟩],
        .yield yv res,
        [⟨_, .end acc⟩], .return none =>
        vPtr < b.values.size && vEnc < b.values.size && vUsz < b.values.size && vSl < b.values.size &&
        vPtr != 0 && vEnc != vPtr && vUsz != vPtr && vSl != vPtr &&
        hasCapFieldDS P b 0 0 && hasCapFieldDS P b 0 2 &&
        pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
        pl2.base == .capabilityTarget 0 && projFieldIs pl2.path 2 &&
        wordToUsizeNOk P wtuN && callArgsIs argsWtu effsWtu [vEnc] &&
        memSliceFromRawPartsRefOk P frpN && callArgsIs argsFrp effsFrp [vPtr, vUsz] &&
        yv.value == vSl && res.block == 1 && res.args.isEmpty && acc == vSl
      | _, _, _, _ => false
    | _, _ => false
  | none => false

/-! ## Section 2: `DynString` literal `const value` allocation checker -/

/-- Match the trailing payload word stores `v_k = add ptr (32*(k+1)); mstore v_k word_k i256`
    of a `DynString` literal allocation. -/
def matchLitWordStores (ptrVar : Nat) (nextOff : Nat) : List Nat → List HStmt → Option (List HStmt)
  | [], rest => some rest
  | w :: ws,
    ⟨[(vOff, .int 256)], .base (.bin .add (.var p1) (.imm 256 off))⟩ ::
    ⟨[], .base (.mstore (.var vOff') (.imm 256 w') (.int 256))⟩ :: rest =>
    if p1 == ptrVar && off == nextOff && vOff' == vOff && w' == w then
      matchLitWordStores ptrVar (nextOff + 32) ws rest
    else none
  | _, _ => none

/-- Match a `DynString` literal allocation sequence in U for byte list `bytes`:
    `vRaw.*i8 = evm_malloc encSize; vPtr.i256 = ptr_to_int vRaw i256;
     vAgg.@layout = agg.make @layout vPtr len encSize; mstore vPtr len i256;
     [word stores...]`. Returns `(vAgg, remainingStmts)`. -/
def dynStringLitUOk (U : HModule) (bytes : List Nat) (stmts : List HStmt) : Option (Nat × List HStmt) :=
  let len := bytes.length
  let encSize := 32 + roundUpWords len
  let words := bytesToBeWords bytes
  match stmts with
  | ⟨[(vRaw, .ptr (.int 8))], .base (.malloc (.imm 256 sz0))⟩ ::
    ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var vRaw') (.int 256))⟩ ::
    ⟨[(vAgg, aggTy)], .aggMake aggTy' [.op (.var vPtr1), .op (.imm 256 len1), .op (.imm 256 sz1)]⟩ ::
    ⟨[], .base (.mstore (.var vPtr2) (.imm 256 len2) (.int 256))⟩ :: rest =>
    if sz0 == encSize && vRaw' == vRaw && isTripleI256Struct U aggTy && aggTy' == aggTy &&
       vPtr1 == vPtr && vPtr2 == vPtr && len1 == len && len2 == len && sz1 == encSize then
      (matchLitWordStores vPtr 32 words rest).map (vAgg, ·)
    else none
  | _ => none

/-- Match an N statement `.define r (.const (.value (.bytes ty hex)))` where `ty` is `DynString`. -/
def dynStringLitNOk (P : Program) (st : Statement) : Option (ValueId × String × List Nat) :=
  match st.kind with
  | .define r (.const (.value (.bytes ty hex))) =>
    match P.types[ty]? with
    | some ti =>
      if ti.dynString then
        (hexBytes? hex).map (fun bs => (r, hex, bs))
      else none
    | none => none
  | _ => none

/-- Scan a U block for all `DynString` literal allocations matching the list of byte lists extracted
    from the corresponding N block. Returns `some [(hex, len, encSize), ...]` when every N `DynString`
    literal matches a corresponding U allocation in order. -/
def matchAllLitAllocU (U : HModule) : List (String × List Nat) → List HStmt → Option (List (String × Nat × Nat))
  | [], _ => some []
  | _ :: _, [] => none
  | (hex, bs) :: lits, s :: rest =>
    match dynStringLitUOk U bs (s :: rest) with
    | some (_, after) =>
      (matchAllLitAllocU U lits after).map ((hex, bs.length, 32 + roundUpWords bs.length) :: ·)
    | none => matchAllLitAllocU U ((hex, bs) :: lits) rest

/-- Verify all `DynString` literals inside a single-block init function (`__WETH9_init`) match
    between `U` and `N`. -/
def dynStringInitLiteralsOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) :
    Option (List (String × Nat × Nat)) := do
  let (_, b1) ← uSingleBlock? U gU
  let b ← bodyOf P gN
  let nb0 ← b.blocks[0]?
  let nLits := nb0.statements.toList.filterMap fun st =>
    (dynStringLitNOk P st).map fun (_, hex, bs) => (hex, bs)
  matchAllLitAllocU U nLits b1.body

/-! ## Section 3: Storage & keccak helpers (`keccak_words`, `array_data_slot`, `Payload::locate`, `leading_bytes`, `word_count`, `stored_len`, `word_at`, `payload_word`) -/

/-- Synthetic `FnRec` for `std::evm::effects::revert_error<std::evm::panic::Panic>` used by `stored_len`. -/
def panicRevertRec (revU : String) (revN : FuncId) : FnRec :=
  { symbol := revU
    origin := .body revN [.agg (.cons (.word 256 false) .nil)] false
    params := [⟨.param 0, .agg (.cons (.word 256 false) .nil)⟩]
    ret := .erased
    prologue := [], blocks := [], helpers := [], values := [], roots := [],
    stmts := [], phis := [], paramStores := [], edges := [], sides := [], terms := [] }

def isBoolVal (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi => isBoolTy P vi.ty
  | none => false

/-- Check `<u256 as core::num::Bounded>::max`: 0-param 1-block returning `2^256 - 1`. -/
def boundedMaxU256NOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 0 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some nb0 =>
      nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v (.const c)⟩], .return (some r) =>
        v < b.values.size && isU256Val P b v &&
        sconstInt? P c == some (2 ^ 256 - 1) && r.value == v
      | _, _ => false
    | none => false
  | none => false

/-- Check that value `v` in `b` is a capability to `SolString` whose field 0 is `payTy` (at storage slot 0,
    no lane, non-newtype), and `payTy` is pinned to storage with field 0 `u256` at storage slot 0 (no lane, non-newtype). -/
def solStringStorageCapOk (P : Program) (b : Body) (v : ValueId) (payTy : TypeId) : Bool :=
  match b.values[v]? with
  | some vi =>
    match P.types[vi.ty]? with
    | some ti =>
      match ti.kind with
      | .capability _ sty =>
        match P.types[sty]?, P.types[payTy]? with
        | some si, some pi =>
          match si.kind, si.storage, pi.kind, pi.storage with
          | .struct sfs, some sSt, .struct pfs, some pSt =>
            sSt.laneBytes.isNone && pSt.laneBytes.isNone &&
            (si.pinned == none || si.pinned == some .storage) &&
            pi.pinned == some .storage &&
            (match sfs[0]?, sSt.fields.bind (·[0]?) with
             | some sf0, some sp0 =>
               sf0.ty == payTy && sp0.slot == 0 && sp0.lane.isNone && !sp0.shared && !sp0.narrowed && !sp0.partial
             | _, _ => false) &&
            (match pfs[0]?, pSt.fields.bind (·[0]?) with
             | some pf0, some pp0 =>
               isIntTy P pf0.ty 256 false && P.types[pf0.ty]?.map (·.pinned) == some none &&
               pp0.slot == 0 && pp0.lane.isNone && !pp0.shared && !pp0.narrowed && !pp0.partial
             | _, _ => false)
          | _, _, _, _ => false
        | _, _ => false
      | _ => false
    | none => false
  | none => false

/-- `std::evm::crypto::keccak_words<1>` (`extract_value v0 0; evm_keccak256_words` <-> `IntrinsicKeccakWords`). -/
def keccakWords1Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .array (.int 256) 1)], b1), some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vW, .int 256)], .extractConst (.var a0) 0⟩,
       ⟨[(vH, .int 256)], .base (.keccakWords [.var aW])⟩],
      .base (.ret [.var rH]),
      some nb0 =>
      a0 == v0 && aW == vW && rH == vH && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vRes (.call _ biN args effs)⟩], .return (some r) =>
        vRes < b.values.size &&
        (match P.funcs[biN]? with
         | some fn =>
           match fn.kind with
           | .intrinsic (.builtin .IntrinsicKeccakWords) ps res _ =>
             ps.size == 1 && isViewTy P ps[0]! && isIntTy P res 256 false
           | _ => false
         | none => false) &&
        callArgsIs args effs [0] && r.value == vRes
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `std::evm::layout::array_data_slot` (`agg.make [i256; 1] v0; call keccak_words`). -/
def arrayDataSlotOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some b =>
    b.entry == 0 && b.paramCount == 1 && b.blocks.size == 1 && b.roots.size == 1 &&
    b.inputs.size == 1 && simpleNoFlags b && 1 ≤ b.values.size &&
    (match b.inputs.toList, b.roots.toList, b.values[0]? with
     | [i0], [r0], some vi0 =>
       (match i0.input with | .param 0 _ false => true | _ => false) &&
       i0.target == .value 0 && isRootSlot r0 && P.types[r0.ty]?.isSome &&
       P.types[vi0.ty]?.isSome && !capTy P vi0.ty && isIntTy P vi0.ty 256 false
     | _, _, _ => false) &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vArr, .array (.int 256) 1)], .aggMake (.array (.int 256) 1) [.op (.var a0)]⟩,
       ⟨[(vH, .int 256)], .base (.call kwU [.var aArr])⟩],
      .base (.ret [.var rH]),
      some nb0 =>
      a0 == v0 && aArr == vArr && rH == vH && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.forward f0)⟩,
         ⟨_, .define vArrN (.aggregateMake _ flds)⟩,
         ⟨_, .store plS sv⟩,
         ⟨_, .define vView (.makeView plV .read)⟩,
         ⟨_, .define vRes (.call _ kwN argsKw effsKw)⟩],
        .return (some r) =>
        v1 < b.values.size && vArrN < b.values.size && vView < b.values.size && vRes < b.values.size &&
        f0.value == 0 && argVals flds == [v1] &&
        plS.base == .root 0 && plS.path.isEmpty && sv.value == vArrN &&
        plV.base == .root 0 && plV.path.isEmpty &&
        callArgsIs argsKw effsKw [vView] && r.value == vRes &&
        keccakWords1Ok P U kwU kwN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `<u256 as WrappingAdd<u256>>::wrapping_add`. -/
def wrappingAddOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (v1, .int 256)], b1), some b =>
    simpleBody P b 2 && b.blocks.size == 1 && v0 != v1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vR, .int 256)], .base (.bin .add (.var a0) (.var a1))⟩],
      .base (.ret [.var rR]),
      some nb0 =>
      a0 == v0 && a1 == v1 && rR == vR && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vRes (.call _ addN args effs)⟩], .return (some r) =>
        vRes < b.values.size && callArgsIs args effs [0, 1] && r.value == vRes &&
        match P.funcs[addN]? with
        | some fn =>
          match fn.kind with
          | .intrinsic (.numeric (.binary (.add .wrapping))) ps res _ =>
            ps.size == 2 && P.types[ps[0]!]?.isSome && P.types[ps[1]!]?.isSome &&
            isIntTy P (unwrapViewTy P ps[0]!) 256 false && isIntTy P res 256 false
          | _ => false
        | none => false
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `<weth9::sol_string::Payload as core::ops::StateIndex>::locate`. -/
def payloadLocateOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (vBase, .int 256), (vIdx, .int 256)], b1), some b =>
    b.entry == 0 && b.paramCount == 3 && b.roots.isEmpty && b.inputs.size == 3 && simpleNoFlags b &&
    b.blocks.size == 1 && [v0, vBase, vIdx].Nodup && 3 ≤ b.values.size &&
    (match b.inputs.toList, b.values[0]?, b.values[1]?, b.values[2]? with
     | [i0, i1, i2], some vi0, some vi1, some vi2 =>
       (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
       (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .value 1 &&
       (match i2.input with | .param 2 _ false => true | _ => false) && i2.target == .value 2 &&
       P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
       P.types[vi1.ty]?.isSome && !capTy P vi1.ty && isIntTy P vi1.ty 256 false &&
       P.types[vi2.ty]?.isSome && !capTy P vi2.ty && isIntTy P vi2.ty 256 false
     | _, _, _, _ => false) &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vData, .int 256)], .base (.call adsU [.var aBase])⟩,
       ⟨[(vSlot, .int 256)], .base (.call waddU [.var aData, .var aIdx])⟩,
       ⟨[(vLoc, locTy)], .aggMake locTy' [.op (.var aSlot), .op (.imm 256 0)]⟩],
      .base (.ret [.var rLoc]),
      some nb0 =>
      aBase == vBase && aData == vData && aIdx == vIdx && aSlot == vSlot && rLoc == vLoc &&
      vData != vIdx &&
      isPairI256Struct U locTy && locTy' == locTy && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vDataN (.call _ adsN argsAds effsAds)⟩,
         ⟨_, .define vIdxF (.forward fIdx)⟩,
         ⟨_, .define vSlotN (.call _ waddN argsWa effsWa)⟩,
         ⟨_, .define vZero (.const cZero)⟩,
         ⟨_, .define vLocN (.aggregateMake _ flds)⟩],
        .return (some r) =>
        vDataN < b.values.size && vIdxF < b.values.size && vSlotN < b.values.size &&
        vZero < b.values.size && vLocN < b.values.size &&
        vDataN != 2 && vIdxF != vDataN && vZero != vSlotN &&
        callArgsIs argsAds effsAds [1] && fIdx.value == 2 &&
        callArgsIs argsWa effsWa [vDataN, vIdxF] && sconstInt? P cZero == some 0 &&
        argVals flds == [vSlotN, vZero] && r.value == vLocN &&
        arrayDataSlotOk P U adsU adsN && wrappingAddOk P U waddU waddN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `weth9::sol_string::leading_bytes(word, n)`. -/
def leadingBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vW, .int 256), (vN, .int 256)], b1), some f, some b =>
    simpleBody P b 2 && b.blocks.size == 4 && vW != vN &&
    match b1.body, b1.term with
    | [⟨[(vLt, .int 1)], .base (.cmp .lt (.var aN) (.imm 256 32))⟩,
       ⟨[(vGe, .int 1)], .base (.isZero (.var aLt))⟩],
      .base (.br (.var aGe) bidGe bidLt) =>
      aN == vN && aLt == vLt && aGe == vGe && vLt != vW && vLt != vN && vGe != vW && vGe != vN &&
      match f.block? bidGe, f.block? bidLt with
      | some bGe, some bLt =>
        bGe.phis.isEmpty && bGe.body.isEmpty && bLt.phis.isEmpty && bidGe != bidLt &&
        match bGe.term, bLt.body, bLt.term with
        | .base (.jump bidJoin1),
          [⟨[(vBits, .int 256)], .base (.bin .mul (.var aN2) (.imm 256 8))⟩,
           ⟨[(vShr, .int 256)], .base (.bin .shr (.var aBits) (.imm 256 allOnes))⟩,
           ⟨[(vMask, .int 256)], .base (.not (.var aShr))⟩,
           ⟨[(vMasked, .int 256)], .base (.bin .and (.var aW) (.var aMask))⟩],
          .base (.jump bidJoin2) =>
          aN2 == vN && aBits == vBits && allOnes == 2 ^ 256 - 1 &&
          aShr == vShr && aW == vW && aMask == vMask && bidJoin1 == bidJoin2 &&
          vBits != vW && vShr != vW && vMask != vW &&
          match f.block? bidJoin1 with
          | some bJoin =>
            bJoin.body.isEmpty &&
            match bJoin.phis, bJoin.term with
            | [⟨vPhi, .int 256, [(.var wA, bidA), (.var wB, bidB)]⟩], .base (.ret [.var rPhi]) =>
              rPhi == vPhi &&
              ((bidA == bidGe && wA == vW && bidB == bidLt && wB == vMasked) ||
               (bidB == bidGe && wB == vW && bidA == bidLt && wA == vMasked)) &&
              match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
              | some nb0, some nb1, some nb2, some nb3 =>
                nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty &&
                (match nb0.statements.toList, nb0.terminator with
                 | [⟨_, .define vn1 (.forward fn1)⟩,
                    ⟨_, .define v32 (.const c32)⟩,
                    ⟨_, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩],
                   .branch cnd tGe tLt =>
                   vn1 < b.values.size && v32 < b.values.size && vCmp < b.values.size &&
                   [0, 1, vn1, v32, vCmp].Nodup &&
                   isU256Val P b vn1 && isU256Val P b v32 &&
                   fn1.value == 1 && sconstInt? P c32 == some 32 &&
                   lhs.value == vn1 && rhs.value == v32 && cnd.value == vCmp &&
                   tGe.block == 1 && tGe.args.isEmpty && tLt.block == 2 && tLt.args.isEmpty
                 | _, _ => false) &&
                (match nb1.statements.toList, nb1.terminator with
                 | [⟨_, .define va (.forward fa)⟩,
                    ⟨_, .define vb (.forward fb)⟩], .goto t =>
                   va < b.values.size && vb < b.values.size &&
                   fa.value == 0 && fb.value == va && t.block == 3 && argVals t.args == [vb]
                 | _, _ => false) &&
                (match nb2.statements.toList, nb2.terminator with
                 | [⟨_, .define vw (.forward fw)⟩,
                    ⟨_, .define vmax (.call _ maxN aMax eMax)⟩,
                    ⟨_, .define vn (.forward fn)⟩,
                    ⟨_, .define v8 (.const c8)⟩,
                    ⟨_, .define vbits (.binary (.mul .wrapping) l1 r1)⟩,
                    ⟨_, .define vshr (.binary .shr l2 r2)⟩,
                    ⟨_, .define vnot (.unary .bitNot u1)⟩,
                    ⟨_, .define vand (.binary .bitAnd l3 r3)⟩,
                    ⟨_, .define vout (.forward fo)⟩],
                   .goto t =>
                   vw < b.values.size && vmax < b.values.size && vn < b.values.size && v8 < b.values.size &&
                   vbits < b.values.size && vshr < b.values.size && vnot < b.values.size &&
                   vand < b.values.size && vout < b.values.size &&
                   [0, 1, vw, vmax, vn, v8, vbits, vshr, vnot, vand, vout].Nodup &&
                   isU256Val P b vw && isU256Val P b vmax && isU256Val P b vn && isU256Val P b v8 &&
                   isU256Val P b vbits && isU256Val P b vshr && isU256Val P b vnot && isU256Val P b vand &&
                   boundedMaxU256NOk P maxN && callArgsIs aMax eMax [] &&
                   fw.value == 0 && fn.value == 1 && sconstInt? P c8 == some 8 &&
                   l1.value == vn && r1.value == v8 && l2.value == vmax && r2.value == vbits &&
                   u1.value == vshr && l3.value == vw && r3.value == vnot && fo.value == vand &&
                   t.block == 3 && argVals t.args == [vout]
                 | _, _ => false) &&
                (match nb3.params.toList, nb3.statements.toList, nb3.terminator with
                 | [p], [], .return (some r) => p < b.values.size && r.value == p
                 | _, _, _ => false)
              | _, _, _, _ => false
            | _, _ => false
          | none => false
        | _, _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `weth9::sol_string::word_count(n) = (n + 31) / 32`. -/
def wordCountOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some f, some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b1.body, b1.term with
    | [⟨[(vAdd, .int 256)], .base (.bin .add (.var a0) (.imm 256 31))⟩,
       ⟨[(vDz, .int 1)], .base (.cmp .eq (.imm 256 32) (.imm 256 0))⟩],
      .base (.br (.var aDz) _ bidOk) =>
      a0 == v0 && aDz == vDz && vDz != vAdd &&
      match f.block? bidOk, b.blocks[0]? with
      | some bOk, some nb0 =>
        bOk.phis.isEmpty &&
        match bOk.body, bOk.term with
        | [⟨[(vDiv, .int 256)], .base (.bin .evmUdiv (.var aAdd) (.imm 256 32))⟩],
          .base (.ret [.var rDiv]) =>
          aAdd == vAdd && rDiv == vDiv && nb0.params.isEmpty &&
          match nb0.statements.toList, nb0.terminator with
          | [⟨_, .define vf (.forward f0)⟩,
             ⟨_, .define v31 (.const c31)⟩,
             ⟨_, .define vA (.binary (.add .wrapping) l1 r1)⟩,
             ⟨_, .define v32 (.const c32)⟩,
             ⟨_, .define vD (.binary (.div .wrapping) l2 r2)⟩],
            .return (some r) =>
            vf < b.values.size && v31 < b.values.size && vA < b.values.size &&
            v32 < b.values.size && vD < b.values.size &&
            v31 != vf && v32 != vA &&
            isU256Val P b vf && isU256Val P b v31 && isU256Val P b vA && isU256Val P b v32 &&
            f0.value == 0 && sconstInt? P c31 == some 31 && l1.value == vf && r1.value == v31 &&
            sconstInt? P c32 == some 32 && l2.value == vA && r2.value == v32 && r.value == vD
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `std::evm::panic::Panic::from(code)` (`agg.make @layout_2 v0`). -/
def panicFromOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vP, pTy)], .aggMake pTy' [.op (.var a0)]⟩], .base (.ret [.var rP]), some nb0 =>
      a0 == v0 && rP == vP && isSingleI256Struct U pTy && pTy' == pTy && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vf (.forward f0)⟩, ⟨_, .define vAgg (.aggregateMake _ flds)⟩], .return (some r) =>
        vf < b.values.size && vAgg < b.values.size &&
        f0.value == 0 && argVals flds == [vf] && r.value == vAgg
      | [⟨_, .define vAgg (.aggregateMake _ flds)⟩], .return (some r) =>
        vAgg < b.values.size && argVals flds == [0] && r.value == vAgg
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `weth9::sol_string::stored_len(slot0)` returning `(revertErrU, revertErrN)`. -/
def storedLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option (String × FuncId) := do
  let (params, b1) ← uSingleBlock? U gU
  let f ← U.func? gU
  let b ← bodyOf P gN
  let [(v0, .int 256)] := params | none
  if !(simpleBody P b 1 && b.blocks.size == 7) then none
  match b1.body, b1.term with
  | [⟨[(vBit, .int 256)], .base (.bin .and (.var a0) (.imm 256 1))⟩,
     ⟨[(vLong, .int 1)], .base (.cmp .eq (.var aBit) (.imm 256 1))⟩],
    .base (.br (.var aLong) bidLong bidShort) =>
    if !(a0 == v0 && aBit == vBit && aLong == vLong && vBit != v0 && vLong != v0) then none
    let bLong ← f.block? bidLong
    let bShort ← f.block? bidShort
    if !(bLong.phis.isEmpty && bShort.phis.isEmpty) then none
    let resLOpt := match bLong.body, bLong.term with
      | [⟨[(vDz, .int 1)], .base (.cmp .eq (.imm 256 2) (.imm 256 0))⟩], .base (.br (.var aDz) _ bidDiv) =>
        if aDz != vDz || vDz == v0 || vDz == vLong then none
        else do
          let bDiv ← f.block? bidDiv
          if !bDiv.phis.isEmpty then none
          match bDiv.body, bDiv.term with
          | [⟨[(vQ, .int 256)], .base (.bin .evmUdiv (.var a0') (.imm 256 2))⟩], .base (.jump bj) =>
            if a0' == v0 && vQ != vLong then some (bidDiv, vQ, bj) else none
          | _, _ => none
      | _, _ => none
    let (bidDivL, vLenL, bidJoinL) ← resLOpt
    let resSOpt := match bShort.body, bShort.term with
      | [⟨[(vLo, .int 256)], .base (.bin .and (.var a0') (.imm 256 255))⟩,
         ⟨[(vDz, .int 1)], .base (.cmp .eq (.imm 256 2) (.imm 256 0))⟩], .base (.br (.var aDz) _ bidDiv) =>
        if a0' != v0 || aDz != vDz || vLo == vLong || vDz == vLo || vDz == vLong then none
        else do
          let bDiv ← f.block? bidDiv
          if !bDiv.phis.isEmpty then none
          match bDiv.body, bDiv.term with
          | [⟨[(vQ, .int 256)], .base (.bin .evmUdiv (.var aLo) (.imm 256 2))⟩], .base (.jump bj) =>
            if aLo == vLo && vQ != vLong then some (bidDiv, vQ, bj) else none
          | _, _ => none
      | _, _ => none
    let (bidDivS, vLenS, bidJoin) ← resSOpt
    if !(bidJoinL == bidJoin && bidDivL != bidDivS) then none
    let bJoin ← f.block? bidJoin
    match bJoin.phis, bJoin.body, bJoin.term with
    | [⟨vLen, .int 256, [(.var q1, p1), (.var q2, p2)]⟩],
      [⟨[(vLt, .int 1)], .base (.cmp .lt (.var aLen) (.imm 256 32))⟩,
       ⟨[(vBad, .int 1)], .base (.cmp .eq (.var aLong') (.var aLt))⟩],
      .base (.br (.var aBad) bidBad bidOk) =>
      if !(aLen == vLen && aLong' == vLong && aLt == vLt && aBad == vBad &&
           [vLong, vLen, vLt, vBad].Nodup &&
           ((p1 == bidDivL && q1 == vLenL && p2 == bidDivS && q2 == vLenS) ||
            (p2 == bidDivL && q2 == vLenL && p1 == bidDivS && q1 == vLenS))) then none
      let bBad ← f.block? bidBad
      let bOk ← f.block? bidOk
      if !(bBad.phis.isEmpty && bOk.phis.isEmpty) then none
      let badResOpt := match bBad.body, bBad.term with
        | [⟨[(vP, _)], .base (.call fU [.imm 256 34])⟩,
           ⟨[], .base (.call rU [.var aP])⟩], .base .unreachable =>
          if aP == vP then some (fU, rU) else none
        | _, _ => none
      let (fromU, revU) ← badResOpt
      let retOk := match bOk.body, bOk.term with
        | [], .base (.jump bidRet) =>
          match f.block? bidRet with
          | some bRet => bRet.phis.isEmpty && bRet.body.isEmpty && bRet.term == .base (.ret [.var vLen])
          | none => false
        | [], .base (.ret [.var r]) => r == vLen
        | _, _ => false
      if !retOk then none
      let nb0 ← b.blocks[0]?
      let nb1 ← b.blocks[1]?
      let nb2 ← b.blocks[2]?
      let nb3 ← b.blocks[3]?
      let nb4 ← b.blocks[4]?
      let nb5 ← b.blocks[5]?
      let nb6 ← b.blocks[6]?
      if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty &&
           nb4.params.isEmpty && nb5.params.isEmpty && nb6.params.isEmpty) then none
      let vIsLongOpt := match nb0.statements.toList, nb0.terminator with
        | [⟨_, .define vf0 (.forward f0)⟩,
           ⟨_, .define v1a (.const c1a)⟩,
           ⟨_, .define vand (.binary .bitAnd l1 r1)⟩,
           ⟨_, .define v1b (.const c1b)⟩,
           ⟨_, .define veq (.binary (.comp .eq) l2 r2)⟩,
           ⟨_, .define vil (.forward feq)⟩],
          .branch cnd tT tF =>
          if vf0 < b.values.size && v1a < b.values.size && vand < b.values.size &&
             v1b < b.values.size && veq < b.values.size && vil < b.values.size &&
             [0, vf0, v1a, vand, v1b, veq, vil].Nodup &&
             isU256Val P b vf0 && isU256Val P b v1a && isU256Val P b vand && isU256Val P b v1b &&
             isBoolVal P b veq && isBoolVal P b vil &&
             f0.value == 0 && sconstInt? P c1a == some 1 && l1.value == vf0 && r1.value == v1a &&
             sconstInt? P c1b == some 1 && l2.value == vand && r2.value == v1b && feq.value == veq &&
             cnd.value == vil && tT.block == 1 && tT.args.isEmpty && tF.block == 2 && tF.args.isEmpty then
            some vil
          else none
        | _, _ => none
      let vIsLong ← vIsLongOpt
      let vLenNOpt := match nb3.params.toList, nb3.statements.toList, nb3.terminator with
        | [p],
          [⟨_, .define vlf (.forward fp)⟩,
           ⟨_, .define v32 (.const c32)⟩,
           ⟨_, .define vlt (.binary (.comp .lt) l1 r1)⟩,
           ⟨_, .define veq (.binary (.comp .eq) l2 r2)⟩],
          .branch cnd tBad tOk =>
          if p < b.values.size && vlf < b.values.size && v32 < b.values.size &&
             vlt < b.values.size && veq < b.values.size &&
             [vIsLong, p, vlf, v32, vlt, veq].Nodup &&
             isU256Val P b p && isU256Val P b vlf && isU256Val P b v32 &&
             isBoolVal P b vlt && isBoolVal P b veq &&
             fp.value == p && sconstInt? P c32 == some 32 && l1.value == vlf && r1.value == v32 &&
             l2.value == vIsLong && r2.value == vlt && cnd.value == veq &&
             tBad.block == 4 && tBad.args.isEmpty && tOk.block == 5 && tOk.args.isEmpty then
            some vlf
          else none
        | _, _, _ => none
      let vLenN ← vLenNOpt
      let frNOpt := match nb4.statements.toList, nb4.terminator with
        | [⟨_, .define vc (.const c34)⟩,
           ⟨_, .define vp (.call _ fN argsF effsF)⟩,
           ⟨_, .define vr (.call _ rN argsR effsR)⟩], .unreachable =>
          if vc < b.values.size && vp < b.values.size && vr < b.values.size &&
             sconstInt? P c34 == some 34 && callArgsIs argsF effsF [vc] && callArgsIs argsR effsR [vp] then
            some (fN, rN)
          else none
        | _, _ => none
      let (fromN, revN) ← frNOpt
      let nb1Ok := match nb1.statements.toList, nb1.terminator with
        | [⟨_, .define vf0 (.forward f0)⟩,
           ⟨_, .define v2 (.const c2)⟩,
           ⟨_, .define vd (.binary (.div .wrapping) l1 r1)⟩,
           ⟨_, .define vdf (.forward fd)⟩], .goto t =>
          vf0 < b.values.size && v2 < b.values.size && vd < b.values.size && vdf < b.values.size &&
          [0, vIsLong, vf0, v2, vd, vdf].Nodup &&
          isU256Val P b vf0 && isU256Val P b v2 && isU256Val P b vd &&
          f0.value == 0 && sconstInt? P c2 == some 2 && l1.value == vf0 && r1.value == v2 &&
          fd.value == vd && t.block == 3 && argVals t.args == [vdf]
        | _, _ => false
      let nb2Ok := match nb2.statements.toList, nb2.terminator with
        | [⟨_, .define vf0 (.forward f0)⟩,
           ⟨_, .define v255 (.const c255)⟩,
           ⟨_, .define va (.binary .bitAnd l1 r1)⟩,
           ⟨_, .define v2 (.const c2)⟩,
           ⟨_, .define vd (.binary (.div .wrapping) l2 r2)⟩,
           ⟨_, .define vdf (.forward fd)⟩], .goto t =>
          vf0 < b.values.size && v255 < b.values.size && va < b.values.size &&
          v2 < b.values.size && vd < b.values.size && vdf < b.values.size &&
          [0, vIsLong, vf0, v255, va, v2, vd, vdf].Nodup &&
          isU256Val P b vf0 && isU256Val P b v255 && isU256Val P b va && isU256Val P b v2 && isU256Val P b vd &&
          f0.value == 0 && sconstInt? P c255 == some 255 && l1.value == vf0 && r1.value == v255 &&
          sconstInt? P c2 == some 2 && l2.value == va && r2.value == v2 &&
          fd.value == vd && t.block == 3 && argVals t.args == [vdf]
        | _, _ => false
      let nb5Ok := match nb5.statements.toList, nb5.terminator with
        | [⟨_, .define vu (.const cu)⟩, ⟨_, .define vuf (.forward fu)⟩], .goto t =>
          vu < b.values.size && vuf < b.values.size && vu != vLenN && vuf != vLenN &&
          sconstUnitIs cu && fu.value == vu && t.block == 6 && t.args.isEmpty
        | _, _ => false
      let nb6Ok := match nb6.statements.toList, nb6.terminator with
        | [], .return (some r) => r.value == vLenN
        | _, _ => false
      if !(nb1Ok && nb2Ok && nb5Ok && nb6Ok && panicFromOk P U fromU fromN &&
           RevertError.revertErrorOk P U [(revU, 64)] (panicRevertRec revU revN)) then none
      some (revU, revN)
    | _, _, _ => none
  | _, _ => none

/-- `<core::ptr::MemSlice<u8> as core::abi::ByteSource>::word_at(slice, offset)`
    (handles both `< 32` remaining via `evm_mload_bytes` + `shl (256 - 8*rem)` and `>= 32` via `mload i256`,
    matching `Builtin.ReadPaddedWord` in N). -/
def memSliceWordAtOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vSl, .objRef (.struct _)), (vOff, .int 256)], b1), some f, some b =>
    simpleBody P b 2 [0] && b.blocks.size == 4 && vSl != vOff &&
    match b1.body, b1.term with
    | [⟨[(vLen, .int 256)], .base (.call lenU [.var aSl0])⟩,
       ⟨[(vLt, .int 1)], .base (.cmp .lt (.var aOff0) (.var aLen0))⟩,
       ⟨[(vGe, .int 1)], .base (.isZero (.var aLt0))⟩],
      .base (.br (.var aGe0) bidZero bidInb) =>
      aSl0 == vSl && aOff0 == vOff && aLen0 == vLen && aLt0 == vLt && aGe0 == vGe &&
      [vSl, vOff, vLen, vLt, vGe].Nodup &&
      match f.block? bidZero, f.block? bidInb with
      | some bZero, some bInb =>
        bZero.phis.isEmpty && bZero.body.isEmpty && bZero.term == .base (.ret [.imm 256 0]) &&
        bInb.phis.isEmpty && bInb.body.isEmpty &&
        match bInb.term with
        | .base (.jump bidWork) =>
          match f.block? bidWork with
          | some bWork =>
            bWork.phis.isEmpty &&
            match bWork.body, bWork.term with
            | [⟨[(vRem, .int 256)], .base (.bin .sub (.var aLen1) (.var aOff1))⟩,
               ⟨[(vRemU, .int 256)], .base (.call wtuU1 [.var aRem])⟩,
               ⟨[(vPtr, .int 256)], .base (.call ptrU [.var aSl1])⟩,
               ⟨[(vOffU, .int 256)], .base (.call wtuU2 [.var aOff2])⟩,
               ⟨[(vAddr, .int 256)], .base (.bin .add (.var aPtr) (.var aOffU))⟩,
               ⟨[(vShort, .int 1)], .base (.cmp .lt (.var aRemU) (.imm 256 32))⟩],
              .base (.br (.var aShort) bidShort bidFull) =>
              aLen1 == vLen && aOff1 == vOff && aRem == vRem && aSl1 == vSl &&
              aOff2 == vOff && aPtr == vPtr && aOffU == vOffU && aRemU == vRemU && aShort == vShort &&
              [vSl, vOff, vRem, vRemU, vPtr, vOffU, vAddr, vShort].Nodup &&
              wtuU1 == wtuU2 && bidShort != bidFull &&
              match f.block? bidShort, f.block? bidFull with
              | some bShort, some bFull =>
                bShort.phis.isEmpty && bFull.phis.isEmpty &&
                match bShort.body, bShort.term, bFull.body, bFull.term with
                | [⟨[(vRaw, .int 256)], .mloadBytes (.var aAddrS) (.var aRemS)⟩,
                   ⟨[(vBits, .int 256)], .base (.bin .shl (.imm 256 3) (.var aRemS2))⟩,
                   ⟨[(vSh, .int 256)], .base (.bin .sub (.imm 256 256) (.var aBits))⟩,
                   ⟨[(vShifted, .int 256)], .base (.bin .shl (.var aSh) (.var aRaw))⟩],
                  .base (.jump bidJoinS),
                  [⟨[(vFull, .int 256)], .base (.mload (.var aAddrF) (.int 256))⟩],
                  .base (.jump bidJoinF) =>
                  aAddrS == vAddr && aRemS == vRemU && aRemS2 == vRemU &&
                  aBits == vBits && aSh == vSh && aRaw == vRaw &&
                  [vRemU, vRaw, vBits, vSh].Nodup &&
                  aAddrF == vAddr && bidJoinS == bidJoinF &&
                  match f.block? bidJoinS with
                  | some bJoin =>
                    bJoin.body.isEmpty &&
                    match bJoin.phis, bJoin.term with
                    | [⟨vPhi, .int 256, [(.var r1, p1), (.var r2, p2)]⟩], .base (.ret [.var rPhi]) =>
                      rPhi == vPhi &&
                      ((p1 == bidFull && r1 == vFull && p2 == bidShort && r2 == vShifted) ||
                       (p2 == bidFull && r2 == vFull && p1 == bidShort && r1 == vShifted)) &&
                      match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
                      | some nb0, some nb1, some nb2, some nb3 =>
                        nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                        match nb0.statements.toList, nb0.terminator with
                        | [⟨_, .define vln (.call _ lenN argsL effsL)⟩,
                           ⟨_, .define vl256 (.scalarCast sc toTy)⟩,
                           ⟨_, .define vlf (.forward fl)⟩,
                           ⟨_, .define vof (.forward fo)⟩,
                           ⟨_, .define vcmp (.binary (.comp .gtEq) lc rc)⟩],
                          .branch cnd t1 t2 =>
                          vln < b.values.size && vl256 < b.values.size && vlf < b.values.size &&
                          vof < b.values.size && vcmp < b.values.size &&
                          [0, 1, vln, vl256, vlf, vof, vcmp].Nodup &&
                          isU256Val P b vln && isIntTy P toTy 256 false && isU256Val P b vl256 &&
                          isU256Val P b vlf && isU256Val P b vof &&
                          callArgsIs argsL effsL [0] && sc.value == vln && fl.value == vl256 &&
                          fo.value == 1 && lc.value == vof && rc.value == vlf && cnd.value == vcmp &&
                          t1.block == 1 && t1.args.isEmpty && t2.block == 2 && t2.args.isEmpty &&
                          memSliceFieldOk P U 1 lenU lenN &&
                          (match nb1.statements.toList, nb1.terminator with
                           | [⟨_, .define vz (.const cz)⟩], .return (some rz) =>
                             vz < b.values.size && sconstInt? P cz == some 0 && rz.value == vz
                           | _, _ => false) &&
                          (match nb2.statements.toList, nb2.terminator with
                           | [⟨_, .define vu (.const cu)⟩, ⟨_, .define vuf (.forward fu)⟩], .goto t3 =>
                             vu < b.values.size && vuf < b.values.size &&
                             [0, 1, vlf, vu, vuf].Nodup && sconstUnitIs cu && fu.value == vu &&
                             t3.block == 3 && t3.args.isEmpty
                           | _, _ => false) &&
                          (match nb3.statements.toList, nb3.terminator with
                           | [⟨_, .define vo1 (.forward fo1)⟩,
                              ⟨_, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
                              ⟨_, .define vrem (.call _ wtuN1 aW1 eW1)⟩,
                              ⟨_, .define vremF (.forward fRem)⟩,
                              ⟨_, .define vptrN (.call _ ptrN aP eP)⟩,
                              ⟨_, .define voffN (.call _ wtuN2 aW2 eW2)⟩,
                              ⟨_, .define vaddrN (.call _ offN aO eO)⟩,
                              ⟨_, .define vres (.call _ rpwN aR eR)⟩],
                             .return (some rr) =>
                             vo1 < b.values.size && vsub < b.values.size && vrem < b.values.size &&
                             vremF < b.values.size && vptrN < b.values.size && voffN < b.values.size &&
                             vaddrN < b.values.size && vres < b.values.size &&
                             [0, 1, vlf, vo1, vsub, vrem, vremF, vptrN, voffN, vaddrN, vres].Nodup &&
                             isU256Val P b vo1 && isU256Val P b vsub &&
                             fo1.value == 1 && ls.value == vlf && rs.value == vo1 && callArgsIs aW1 eW1 [vsub] &&
                             fRem.value == vrem && callArgsIs aP eP [0] && callArgsIs aW2 eW2 [1] &&
                             isPtrOffsetBytesN P offN && callArgsIs aO eO [vptrN, voffN] &&
                             (match P.funcs[rpwN]? with
                              | some fn =>
                                match fn.kind with
                                | .intrinsic (.builtin .ReadPaddedWord) ps res _ =>
                                  ps.size == 2 && P.types[ps[0]!]?.isSome && P.types[ps[1]!]?.isSome &&
                                  isPtrTy P (unwrapViewTy P ps[0]!) &&
                                  isIntTy P (unwrapViewTy P ps[1]!) 256 false &&
                                  isIntTy P res 256 false
                                | _ => false
                              | none => false) &&
                             callArgsIs aR eR [vaddrN, vremF] &&
                             rr.value == vres &&
                             memSliceFieldOk P U 0 ptrU ptrN &&
                             wordToUsizeOk P U wtuU1 wtuN1 && wordToUsizeOk P U wtuU2 wtuN2
                           | _, _ => false)
                        | _, _ => false
                      | _, _, _, _ => false
                    | _, _ => false
                  | none => false
                | _, _, _, _ => false
              | _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `weth9::sol_string::payload_word(slice, offset)`. -/
def payloadWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vSl, .objRef (.struct _)), (vOff, .int 256)], b1), some f, some b =>
    simpleBody P b 2 [0] && b.blocks.size == 4 && vSl != vOff &&
    match b1.body, b1.term with
    | [⟨[(vLen, .int 256)], .base (.call lenU [.var aSl0])⟩,
       ⟨[(vLt, .int 1)], .base (.cmp .lt (.var aOff0) (.var aLen0))⟩,
       ⟨[(vGe, .int 1)], .base (.isZero (.var aLt0))⟩],
      .base (.br (.var aGe0) bidZero bidInb) =>
      aSl0 == vSl && aOff0 == vOff && aLen0 == vLen && aLt0 == vLt && aGe0 == vGe &&
      [vSl, vOff, vLen, vLt, vGe].Nodup &&
      match f.block? bidZero, f.block? bidInb with
      | some bZero, some bInb =>
        bZero.phis.isEmpty && bZero.body.isEmpty && bZero.term == .base (.ret [.imm 256 0]) &&
        bInb.phis.isEmpty && bInb.body.isEmpty &&
        match bInb.term with
        | .base (.jump bidWork) =>
          match f.block? bidWork with
          | some bWork =>
            bWork.phis.isEmpty &&
            match bWork.body, bWork.term with
            | [⟨[(vWord, .int 256)], .base (.call waU [.var aSl1, .var aOff1])⟩,
               ⟨[(vRem, .int 256)], .base (.bin .sub (.var aLen1) (.var aOff2))⟩,
               ⟨[(vLead, .int 256)], .base (.call lbU [.var aWord, .var aRem])⟩],
              .base (.ret [.var rLead]) =>
              aSl1 == vSl && aOff1 == vOff && aLen1 == vLen && aOff2 == vOff &&
              aWord == vWord && aRem == vRem && rLead == vLead &&
              [vSl, vOff, vLen, vWord, vRem].Nodup &&
              match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
              | some nb0, some nb1, some nb2, some nb3 =>
                nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                match nb0.statements.toList, nb0.terminator with
                | [⟨_, .define vln (.call _ lenN aL eL)⟩,
                   ⟨_, .define vl256 (.scalarCast sc toTy)⟩,
                   ⟨_, .define vlf (.forward fl)⟩,
                   ⟨_, .define vof (.forward fo)⟩,
                   ⟨_, .define vcmp (.binary (.comp .gtEq) lc rc)⟩],
                  .branch cnd t1 t2 =>
                  vln < b.values.size && vl256 < b.values.size && vlf < b.values.size &&
                  vof < b.values.size && vcmp < b.values.size &&
                  [0, 1, vln, vl256, vlf, vof, vcmp].Nodup &&
                  isU256Val P b vln && isIntTy P toTy 256 false && isU256Val P b vl256 &&
                  isU256Val P b vlf && isU256Val P b vof &&
                  callArgsIs aL eL [0] && sc.value == vln && fl.value == vl256 &&
                  fo.value == 1 && lc.value == vof && rc.value == vlf && cnd.value == vcmp &&
                  t1.block == 1 && t1.args.isEmpty && t2.block == 2 && t2.args.isEmpty &&
                  memSliceFieldOk P U 1 lenU lenN &&
                  (match nb1.statements.toList, nb1.terminator with
                   | [⟨_, .define vz (.const cz)⟩], .return (some rz) =>
                     vz < b.values.size && sconstInt? P cz == some 0 && rz.value == vz
                   | _, _ => false) &&
                  (match nb2.statements.toList, nb2.terminator with
                   | [⟨_, .define vu (.const cu)⟩, ⟨_, .define vuf (.forward fu)⟩], .goto t3 =>
                     vu < b.values.size && vuf < b.values.size &&
                     [0, 1, vlf, vu, vuf].Nodup && sconstUnitIs cu && fu.value == vu &&
                     t3.block == 3 && t3.args.isEmpty
                   | _, _ => false) &&
                  (match nb3.statements.toList, nb3.terminator with
                   | [⟨_, .define vwa (.call _ waN aWa eWa)⟩,
                      ⟨_, .define vof2 (.forward fo2)⟩,
                      ⟨_, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
                      ⟨_, .define vlb (.call _ lbN aLb eLb)⟩],
                     .return (some rr) =>
                     vwa < b.values.size && vof2 < b.values.size && vsub < b.values.size && vlb < b.values.size &&
                     [0, 1, vlf, vwa, vof2, vsub, vlb].Nodup &&
                     isU256Val P b vof2 && isU256Val P b vsub &&
                     callArgsIs aWa eWa [0, 1] && fo2.value == 1 && ls.value == vlf && rs.value == vof2 &&
                     callArgsIs aLb eLb [vwa, vsub] && rr.value == vlb &&
                     memSliceWordAtOk P U waU waN && leadingBytesOk P U lbU lbN
                   | _, _ => false)
                | _, _ => false
              | _, _, _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-! ## Section 4: `SolString::store` checker -/

/-- Skip up to `fuel` empty jump-only blocks (projection end blocks), tracking `(prevBid, curBid)`. -/
def skipEmptyJumps (f : HFunc) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, prev, bid => some (prev, bid)
  | k + 1, prev, bid => do
    let blk ← f.block? bid
    if blk.phis.isEmpty && blk.body.isEmpty then
      match blk.term with
      | .base (.jump nxt) => skipEmptyJumps f k bid nxt
      | _ => some (prev, bid)
    else some (prev, bid)

/-- Check `weth9::sol_string::SolString::store at (0: storage)` structurally on BOTH `U` and `N`,
    recursively checking `MemSlice::len`, `payload_word`, `stored_len`, `word_count`, `Payload::locate`,
    and `DynString::span#ref`. Returns `some (revertErrU, revertErrN)` (the Panic `revert_error` callee
    from `stored_len`). -/
def dsStoreNB0 (P : Program) (b : Body) (nb0 : Fe.IR.Block) :
    Option (Nat × Nat × Nat × FuncId × FuncId) :=
  match nb0.statements.toList, nb0.terminator with
  | [⟨_, .define vSp (.call _ spN aSp eSp)⟩,
     ⟨_, .define vSpF (.forward fSp)⟩,
     ⟨_, .define vS0 (.load pl0 _)⟩,
     ⟨_, .define vS0F (.forward fS0)⟩,
     ⟨_, .define vOl (.call _ slN aSl eSl)⟩,
     ⟨_, .define vOlF (.forward fOl)⟩,
     ⟨_, .define v1 (.const c1)⟩,
     ⟨_, .define vBit (.binary .bitAnd l1 r1)⟩,
     ⟨_, .define v0 (.const c0)⟩,
     ⟨_, .define vEq (.binary (.comp .eq) l2 r2)⟩],
    .branch cnd t1 t2 =>
    if vSp < b.values.size && vSpF < b.values.size && vS0 < b.values.size && vS0F < b.values.size &&
       vOl < b.values.size && vOlF < b.values.size && v1 < b.values.size && vBit < b.values.size &&
       v0 < b.values.size && vEq < b.values.size &&
       [0, 1, vSp, vSpF, vS0, vS0F, vOl, vOlF, v1, vBit, v0, vEq].Nodup &&
       hasCapTargetDS P b vSpF &&
       isU256Val P b vS0F && isU256Val P b v1 && isU256Val P b vBit && isU256Val P b v0 &&
       callArgsIs aSp eSp [1] && fSp.value == vSp &&
       pl0.base == .capabilityTarget 0 && pl0.path.toList == [.field 0, .field 0] && isIntTy P pl0.ty 256 false &&
       fS0.value == vS0 && callArgsIs aSl eSl [vS0F] && fOl.value == vOl &&
       sconstInt? P c1 == some 1 && l1.value == vS0F && r1.value == v1 &&
       sconstInt? P c0 == some 0 && l2.value == vBit && r2.value == v0 &&
       cnd.value == vEq && t1.block == 1 && t1.args.isEmpty && t2.block == 2 && t2.args.isEmpty then
      some (vSp, vSpF, vOlF, spN, slN)
    else none
  | _, _ => none

def dsStoreNB2 (b : Body) (nb2 : Fe.IR.Block) (vSp vSpF vOlF : Nat) : Option FuncId :=
  match nb2.statements.toList, nb2.terminator with
  | [⟨_, .define vW0 (.call _ wN aW eW)⟩, ⟨_, .define vW1 (.forward fW0)⟩], .goto t =>
    if vW0 < b.values.size && vW1 < b.values.size &&
       [0, vSp, vSpF, vOlF, vW0, vW1].Nodup &&
       callArgsIs aW eW [vOlF] && fW0.value == vW0 && t.block == 3 && argVals t.args == [vW1] then
      some wN
    else none
  | _, _ => none

def dsStoreNB3 (P : Program) (b : Body) (nb3 : Fe.IR.Block) (vSp vSpF : Nat) :
    Option (Nat × Nat × FuncId) :=
  match nb3.params.toList, nb3.statements.toList, nb3.terminator with
  | [pOldW],
    [⟨_, .define vOldW (.forward fOld)⟩,
     ⟨_, .define vMS (.makeView plSp .read)⟩,
     ⟨_, .define vLenU (.call _ lN aL eL)⟩,
     ⟨_, .define vLen256 (.scalarCast sc toTy)⟩,
     ⟨_, .define vNewLen (.forward fL256)⟩,
     ⟨_, .define vZ0 (.const c0)⟩,
     ⟨_, .define vZ1 (.forward fZ0)⟩,
     ⟨_, .store plR0 svZ⟩,
     ⟨_, .define v32 (.const c32)⟩,
     ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩],
    .branch cnd t4 t5 =>
    if pOldW < b.values.size && vOldW < b.values.size && vMS < b.values.size && vLenU < b.values.size &&
       vLen256 < b.values.size && vNewLen < b.values.size && vZ0 < b.values.size && vZ1 < b.values.size &&
       v32 < b.values.size && vLt < b.values.size &&
       [0, vSp, vSpF, pOldW, vOldW, vMS, vLenU, vLen256, vNewLen, vZ0, vZ1, v32, vLt].Nodup &&
       isU256Val P b vLenU && isIntTy P toTy 256 false && isU256Val P b vLen256 &&
       isU256Val P b vNewLen && isU256Val P b v32 &&
       fOld.value == pOldW && plSp.base == .capabilityTarget vSpF && plSp.path.isEmpty &&
       callArgsIs aL eL [vMS] && sc.value == vLenU && fL256.value == vLen256 &&
       sconstInt? P c0 == some 0 && fZ0.value == vZ0 &&
       plR0.base == .root 0 && plR0.path.isEmpty && svZ.value == vZ1 &&
       sconstInt? P c32 == some 32 && l1.value == vNewLen && r1.value == v32 &&
       cnd.value == vLt && t4.block == 4 && t4.args.isEmpty && t5.block == 5 && t5.args.isEmpty then
      some (vOldW, vNewLen, lN)
    else none
  | _, _, _ => none

def dsStoreNB4 (P : Program) (b : Body) (nb4 : Fe.IR.Block) (vSp vSpF vOldW vNewLen : Nat) : Option FuncId :=
  match nb4.statements.toList, nb4.terminator with
  | [⟨_, .define v0 (.const c0)⟩,
     ⟨_, .define vMS (.makeView plSp .read)⟩,
     ⟨_, .define vPw (.call _ pN aP eP)⟩,
     ⟨_, .end acc⟩,
     ⟨_, .define v2 (.const c2)⟩,
     ⟨_, .define vMul (.binary (.mul .wrapping) l1 r1)⟩,
     ⟨_, .define vOr (.binary .bitOr l2 r2)⟩,
     ⟨_, .store plS0 svOr⟩,
     ⟨_, .define vU0 (.const cu0)⟩,
     ⟨_, .define vU1 (.forward fu0)⟩],
    .goto t =>
    if v0 < b.values.size && vMS < b.values.size && vPw < b.values.size && v2 < b.values.size &&
       vMul < b.values.size && vOr < b.values.size && vU0 < b.values.size && vU1 < b.values.size &&
       [0, vSp, vSpF, vOldW, vNewLen, v0, vMS, vPw, v2, vMul, vOr, vU0, vU1].Nodup &&
       isU256Val P b v2 && isU256Val P b vPw && isU256Val P b vMul &&
       sconstInt? P c0 == some 0 && plSp.base == .capabilityTarget vSpF && plSp.path.isEmpty &&
       callArgsIs aP eP [vMS, v0] && acc == vSp &&
       sconstInt? P c2 == some 2 && l1.value == vNewLen && r1.value == v2 &&
       l2.value == vPw && r2.value == vMul &&
       plS0.base == .capabilityTarget 0 && plS0.path.toList == [.field 0, .field 0] && isIntTy P plS0.ty 256 false && svOr.value == vOr &&
       sconstUnitIs cu0 && fu0.value == vU0 && t.block == 6 && t.args.isEmpty then
      some pN
    else none
  | _, _ => none

def dynStringStoreOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option (String × FuncId) := do
  let f ← U.func? gU
  let b ← bodyOf P gN
  let [(vSlot, .int 256), (vStr, strTy)] := f.params | none
  if !(isTripleI256Struct U strTy && vSlot != vStr) then none
  if !(b.entry == 0 && b.paramCount == 2 && b.blocks.size == 13 && simpleNoFlags b) then none
  -- Entry block allocates temporary MemSlice object
  let b0 ← f.blocks.head?
  if !b0.phis.isEmpty then none
  let r0 := match b0.body, b0.term with
    | [⟨[(vObj, .objRef sliceTy)], .objAlloc sliceTy'⟩], .base (.jump bid) =>
      if isPairI256Struct U sliceTy && sliceTy' == sliceTy && [vSlot, vStr, vObj].Nodup then
        some (vObj, bid) else none
    | _, _ => none
  let (vSliceObj, bid1) ← r0
  -- Follow jump chain from bid1 to span-projection block extracting (vStr.0 + 32, vStr.1)
  let b1 ← f.block? bid1
  if !b1.phis.isEmpty then none
  let r1 := match b1.body, b1.term with | [], .base (.jump bid) => some bid | _, _ => none
  let bidSpan ← r1
  let bSpan ← f.block? bidSpan
  if !bSpan.phis.isEmpty then none
  let rSpan := match bSpan.body, bSpan.term with
    | [⟨[(vPtr, .int 256)], .extractConst (.var aStr0) 0⟩,
       ⟨[(vDP, .int 256)], .base (.bin .add (.var aPtr) (.imm 256 32))⟩,
       ⟨[(vLen, .int 256)], .extractConst (.var aStr1) 1⟩],
      .base (.jump bidS) =>
      if aStr0 == vStr && aPtr == vPtr && aStr1 == vStr &&
         [vSlot, vStr, vSliceObj, vPtr, vDP, vLen].Nodup then
        some (vDP, vLen, bidS) else none
    | _, _ => none
  let (vDataPtr, vStrLen, bidSpanStore) ← rSpan
  let bSpanStore ← f.block? bidSpanStore
  if !bSpanStore.phis.isEmpty then none
  let rSpanStore := match bSpanStore.body, bSpanStore.term with
    | [⟨[(vSlAgg, slTy)], .aggMake slTy' [.op (.var aDP), .op (.var aLen)]⟩,
       ⟨[], .objStore slTy'' (.var aObj) (.var aSlAgg)⟩],
      .base (.jump bidA) =>
      if isPairI256Struct U slTy && slTy' == slTy && slTy'' == slTy &&
         aDP == vDataPtr && aLen == vStrLen && aObj == vSliceObj && aSlAgg == vSlAgg &&
         [vSlot, vSliceObj, vDataPtr, vStrLen, vSlAgg].Nodup then
        some bidA
      else none
    | _, _ => none
  let bidAfterSpan ← rSpanStore
  let bAfterSpan ← f.block? bidAfterSpan
  if !bAfterSpan.phis.isEmpty then none
  let rAfterSpan := match bAfterSpan.body, bAfterSpan.term with | [], .base (.jump bid) => some bid | _, _ => none
  let bidLoadOld ← rAfterSpan
  -- Load old slot0, decode old stored_len, branch on short/long old representation
  let bLoadOld ← f.block? bidLoadOld
  if !bLoadOld.phis.isEmpty then none
  let rLoadOld := match bLoadOld.body, bLoadOld.term with
    | [⟨[(vOld0, .int 256)], .base (.evm .sload [.var aSlot])⟩,
       ⟨[(vOL, .int 256)], .base (.call slU [.var aOld0])⟩,
       ⟨[(vBit, .int 256)], .base (.bin .and (.var aOld0') (.imm 256 1))⟩,
       ⟨[(vEq0, .int 1)], .base (.cmp .eq (.var aBit) (.imm 256 0))⟩],
      .base (.br (.var aEq0) bS bL) =>
      if aSlot == vSlot && aOld0 == vOld0 && aOld0' == vOld0 && aBit == vBit && aEq0 == vEq0 &&
         bS != bL && [vSlot, vSliceObj, vOld0, vOL, vBit, vEq0].Nodup then
        some (vOL, slU, bS, bL)
      else none
    | _, _ => none
  let (vOldLen, storedLenU, bidOldShort, bidOldLong) ← rLoadOld
  let bOldShort ← f.block? bidOldShort
  let bOldLong ← f.block? bidOldLong
  if !(bOldShort.phis.isEmpty && bOldLong.phis.isEmpty) then none
  let rOldShort := match bOldShort.body, bOldShort.term with | [], .base (.jump bj) => some bj | _, _ => none
  let bidOldJoin ← rOldShort
  let rOldLong := match bOldLong.body, bOldLong.term with
    | [⟨[(vWc, .int 256)], .base (.call wU [.var aOL])⟩], .base (.jump bj) =>
      if aOL == vOldLen && bj == bidOldJoin && [vSlot, vSliceObj, vWc].Nodup then some (wU, vWc) else none
    | _, _ => none
  let (wcU, vOldWc) ← rOldLong
  -- Check oldWords phi, MemSlice::len, branch len < 32
  let bOldJoin ← f.block? bidOldJoin
  let rOldJoin := match bOldJoin.phis, bOldJoin.body, bOldJoin.term with
    | [⟨vOW, .int 256, [(.imm 256 0, p1), (.var w2, p2)]⟩],
      [⟨[(vNL, .int 256)], .base (.call lU [.var aObj])⟩,
       ⟨[(vLt32, .int 1)], .base (.cmp .lt (.var aNL) (.imm 256 32))⟩],
      .base (.br (.var aLt32) bNS bNL) =>
      if p1 == bidOldShort && p2 == bidOldLong && w2 == vOldWc &&
         aObj == vSliceObj && aNL == vNL && aLt32 == vLt32 &&
         [vSlot, vSliceObj, vOW, vNL, vLt32].Nodup then
        some (vOW, lU, vNL, bNS, bNL)
      else none
    | _, _, _ => none
  let (vOldWords, lenU, vNewLen, bidNewShort, bidNewLong) ← rOldJoin
  -- Short new branch: payload_word(slice, 0) | (len * 2) -> evm_sstore vSlot
  let bNewShort ← f.block? bidNewShort
  if !bNewShort.phis.isEmpty then none
  let rNewShort := match bNewShort.body, bNewShort.term with
    | [⟨[(vPw, .int 256)], .base (.call pU [.var aObj, .imm 256 0])⟩], .base (.jump bm) =>
      if aObj == vSliceObj && [vSlot, vSliceObj, vOldWords, vNewLen, vPw].Nodup then some (pU, vPw, bm) else none
    | _, _ => none
  let (pwU, vShortPw, bidShortMid) ← rNewShort
  let (_, bidShortStore) ← skipEmptyJumps f 8 bidNewShort bidShortMid
  let bShortStore ← f.block? bidShortStore
  if !bShortStore.phis.isEmpty then none
  let rShortStore := match bShortStore.body, bShortStore.term with
    | [⟨[(vMul2, .int 256)], .base (.bin .mul (.var aNL) (.imm 256 2))⟩,
       ⟨[(vWord, .int 256)], .base (.bin .or (.var aPw) (.var aMul2))⟩,
       ⟨[], .base (.evm .sstore [.var aSlot, .var aWord])⟩],
      .base (.jump bj) =>
      if aNL == vNewLen && aPw == vShortPw && aMul2 == vMul2 && aSlot == vSlot && aWord == vWord &&
         [vSlot, vOldWords, vNewLen, vShortPw, vMul2, vWord].Nodup then
        some bj
      else none
    | _, _ => none
  let bidAfterShort ← rShortStore
  -- Long new branch: evm_sstore vSlot (len*2 + 1), loop storing payload_word(slice, i*32) to Payload::locate
  let bNewLong ← f.block? bidNewLong
  if !bNewLong.phis.isEmpty then none
  let rNewLong := match bNewLong.body, bNewLong.term with
    | [⟨[(vMul2, .int 256)], .base (.bin .mul (.var aNL) (.imm 256 2))⟩,
       ⟨[(vHdr, .int 256)], .base (.bin .add (.var aMul2) (.imm 256 1))⟩,
       ⟨[], .base (.evm .sstore [.var aSlot, .var aHdr])⟩,
       ⟨[(vNW, .int 256)], .base (.call wU' [.var aNL2])⟩],
      .base (.jump bLp) =>
      if aNL == vNewLen && aMul2 == vMul2 && aSlot == vSlot && aHdr == vHdr &&
         wU' == wcU && aNL2 == vNewLen &&
         [vSlot, vSliceObj, vOldWords, vNewLen, vMul2, vHdr, vNW].Nodup then some (vNW, bLp) else none
    | _, _ => none
  let (vNewWords, bidLongLoop) ← rNewLong
  let bLongLoop ← f.block? bidLongLoop
  let rLongLoop := match bLongLoop.phis, bLongLoop.body, bLongLoop.term with
    | [⟨vI, .int 256, [(.imm 256 0, p0), (.var vNxtPhi, pBack)]⟩],
      [⟨[(vC, .int 1)], .base (.cmp .lt (.var aI) (.var aNW))⟩],
      .base (.br (.var aC) bB bE) =>
      if p0 == bidNewLong && pBack == bB && bidNewLong != bB &&
         aI == vI && aNW == vNewWords && aC == vC &&
         [vSlot, vSliceObj, vOldWords, vNewWords, vI, vC].Nodup then
        some (vI, vNxtPhi, bB, bE)
      else none
    | _, _, _ => none
  let (vIdxL, vNextLPhi, bidLongBody, bidLongExit) ← rLongLoop
  let bLongBody ← f.block? bidLongBody
  if !bLongBody.phis.isEmpty then none
  let rLongBody := match bLongBody.body, bLongBody.term with
    | [⟨[(vOff, .int 256)], .base (.bin .mul (.var aI) (.imm 256 32))⟩,
       ⟨[(vPw, .int 256)], .base (.call pU' [.var aObj, .var aOff])⟩,
       ⟨[(vLoc, _)], .base (.call lU' [.var aS0, .var aS1, .var aI2])⟩,
       ⟨[(vSlotI, .int 256)], .extractConst (.var aLoc) 0⟩,
       ⟨[], .base (.evm .sstore [.var aSlotI, .var aPw])⟩,
       ⟨[(vNext, .int 256)], .base (.bin .add (.var aI3) (.imm 256 1))⟩],
      .base (.jump bBack) =>
      if aI == vIdxL && pU' == pwU && aObj == vSliceObj && aOff == vOff &&
         aS0 == vSlot && aS1 == vSlot && aI2 == vIdxL && aLoc == vLoc &&
         aSlotI == vSlotI && aPw == vPw && aI3 == vIdxL && bBack == bidLongLoop &&
         vNext == vNextLPhi &&
         [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vOff, vPw, vLoc, vSlotI, vNext].Nodup then
        some lU'
      else none
    | _, _ => none
  let locU ← rLongBody
  -- After long loop, skip jump chain to join with short branch, then tail zeroing loop
  let (prevLongExit, bidTailJoin) ← skipEmptyJumps f 8 bidLongLoop bidLongExit
  if bidTailJoin != bidAfterShort then none
  let bTailJoin ← f.block? bidTailJoin
  let rTailJoin := match bTailJoin.phis, bTailJoin.body, bTailJoin.term with
    | [⟨vSC, .int 256, [(.imm 256 0, pS), (.var vNW', pL)]⟩], [], .base (.jump bCL) =>
      if vNW' == vNewWords && pS == bidShortStore && pL == prevLongExit && bidShortStore != prevLongExit &&
         [vSlot, vOldWords, vSC].Nodup then some (vSC, bCL) else none
    | [⟨vSC, .int 256, [(.var vNW', pL), (.imm 256 0, pS)]⟩], [], .base (.jump bCL) =>
      if vNW' == vNewWords && pS == bidShortStore && pL == prevLongExit && bidShortStore != prevLongExit &&
         [vSlot, vOldWords, vSC].Nodup then some (vSC, bCL) else none
    | _, _, _ => none
  let (vStartClear, bidClearLoop) ← rTailJoin
  let bClearLoop ← f.block? bidClearLoop
  let rClearLoop := match bClearLoop.phis, bClearLoop.body, bClearLoop.term with
    | [⟨vI, .int 256, [(.var aSC, p0), (.var vNxtCPhi, pBackC)]⟩],
      [⟨[(vC, .int 1)], .base (.cmp .lt (.var aI) (.var aOW))⟩],
      .base (.br (.var aC) bB bD) =>
      if p0 == bidTailJoin && pBackC == bB && bidTailJoin != bB &&
         aSC == vStartClear && aI == vI && aOW == vOldWords && aC == vC &&
         [vSlot, vOldWords, vStartClear, vI, vC].Nodup then
        some (vI, vNxtCPhi, bB, bD)
      else none
    | _, _, _ => none
  let (vIdxC, vNextCPhi, bidClearBody, bidClearDone) ← rClearLoop
  let bClearBody ← f.block? bidClearBody
  if !bClearBody.phis.isEmpty then none
  let clearBodyOk := match bClearBody.body, bClearBody.term with
    | [⟨[(vLoc, _)], .base (.call lU' [.var aS0, .var aS1, .var aI])⟩,
       ⟨[(vSlotI, .int 256)], .extractConst (.var aLoc) 0⟩,
       ⟨[], .base (.evm .sstore [.var aSlotI, .imm 256 0])⟩,
       ⟨[(vNext, .int 256)], .base (.bin .add (.var aI2) (.imm 256 1))⟩],
      .base (.jump bBack) =>
      lU' == locU && aS0 == vSlot && aS1 == vSlot && aI == vIdxC && aLoc == vLoc &&
      aSlotI == vSlotI && aI2 == vIdxC && bBack == bidClearLoop &&
      vNext == vNextCPhi &&
      [vSlot, vOldWords, vIdxC, vLoc, vSlotI, vNext].Nodup
    | _, _ => false
  if !clearBodyOk then none
  let bClearDone ← f.block? bidClearDone
  if !(bClearDone.phis.isEmpty && bClearDone.body.isEmpty && bClearDone.term == .base (.ret [])) then none
  -- Check N side inputs, roots, entries, and all 13 blocks
  if !(b.inputs.size == 2 && b.roots.size == 3 && b.entries.size == 1 && 2 ≤ b.values.size) then none
  let entry0 ← b.entries[0]?
  if !(entry0.space == some .storage && entry0.codec.isNone &&
       isIntTy P entry0.keyTy 256 false && isIntTy P entry0.entryTy 256 false &&
       P.types[entry0.entryTy]?.map (·.pinned) == some none &&
       solStringStorageCapOk P b 0 entry0.collection) then none
  let inRootsOk := match b.inputs.toList, b.roots.toList, b.values[0]?, b.values[1]? with
    | [i0, i1], [rt0, rt1, rt2], some vi0, some vi1 =>
      (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
      (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .value 1 &&
      P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
      (match P.types[vi1.ty]? with
       | some ti1 =>
         match ti1.kind with
         | .capability _ innerTy => (P.types[innerTy]?.map (·.dynString)) == some true
         | _ => false
       | none => false) &&
      isRootSlot rt0 && isRootSlot rt1 && isRootSlot rt2 &&
      P.types[rt0.ty]?.isSome && P.types[rt1.ty]?.isSome && P.types[rt2.ty]?.isSome
    | _, _, _, _ => false
  if !inRootsOk then none
  let nb0 ← b.blocks[0]?
  let nb1 ← b.blocks[1]?
  let nb2 ← b.blocks[2]?
  let nb3 ← b.blocks[3]?
  let nb4 ← b.blocks[4]?
  let nb5 ← b.blocks[5]?
  let nb6 ← b.blocks[6]?
  let nb7 ← b.blocks[7]?
  let nb8 ← b.blocks[8]?
  let nb9 ← b.blocks[9]?
  let nb10 ← b.blocks[10]?
  let nb11 ← b.blocks[11]?
  let nb12 ← b.blocks[12]?
  if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb4.params.isEmpty &&
       nb5.params.isEmpty && nb6.params.isEmpty && nb7.params.isEmpty && nb8.params.isEmpty &&
       nb9.params.isEmpty && nb10.params.isEmpty && nb11.params.isEmpty && nb12.params.isEmpty) then none
  let (vSp, vSpF, vOlF, spanN, storedLenN) ← dsStoreNB0 P b nb0
  let nb1Ok := match nb1.statements.toList, nb1.terminator with
    | [⟨_, .define vZ0 (.const c0)⟩, ⟨_, .define vZ1 (.forward fZ0)⟩], .goto t =>
      vZ0 < b.values.size && vZ1 < b.values.size &&
      [0, vSp, vSpF, vZ0, vZ1].Nodup &&
      sconstInt? P c0 == some 0 && fZ0.value == vZ0 && t.block == 3 && argVals t.args == [vZ1]
    | _, _ => false
  let wcN ← dsStoreNB2 b nb2 vSp vSpF vOlF
  let (vOldW, vNewLen, lenN) ← dsStoreNB3 P b nb3 vSp vSpF
  let pwN ← dsStoreNB4 P b nb4 vSp vSpF vOldW vNewLen
  let nb5Ok := match nb5.statements.toList, nb5.terminator with
    | [⟨_, .define v2 (.const c2)⟩,
       ⟨_, .define vMul (.binary (.mul .wrapping) l1 r1)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vHdr (.binary (.add .wrapping) l2 r2)⟩,
       ⟨_, .store plS0 svHdr⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define vNw (.call _ wN2 aW2 eW2)⟩,
       ⟨_, .define vNwF (.forward fNw)⟩,
       ⟨_, .store plR0 svNw⟩,
       ⟨_, .define vU1 (.const cu1)⟩,
       ⟨_, .define v0 (.const c0)⟩,
       ⟨_, .define v0F (.forward f0)⟩,
       ⟨_, .store plR1 sv0⟩],
      .goto t =>
      v2 < b.values.size && vMul < b.values.size && v1 < b.values.size && vHdr < b.values.size &&
      vU0 < b.values.size && vNw < b.values.size && vNwF < b.values.size && vU1 < b.values.size &&
      v0 < b.values.size && v0F < b.values.size &&
      [0, vSp, vSpF, vOldW, vNewLen, v2, vMul, v1, vHdr, vU0, vNw, vNwF, vU1, v0, v0F].Nodup &&
      isU256Val P b v2 && isU256Val P b vMul && isU256Val P b v1 &&
      sconstInt? P c2 == some 2 && l1.value == vNewLen && r1.value == v2 &&
      sconstInt? P c1 == some 1 && l2.value == vMul && r2.value == v1 &&
      plS0.base == .capabilityTarget 0 && plS0.path.toList == [.field 0, .field 0] && isIntTy P plS0.ty 256 false && svHdr.value == vHdr &&
      sconstUnitIs cu0 && wN2 == wcN && callArgsIs aW2 eW2 [vNewLen] && fNw.value == vNw &&
      plR0.base == .root 0 && plR0.path.isEmpty && svNw.value == vNwF && sconstUnitIs cu1 &&
      sconstInt? P c0 == some 0 && f0.value == v0 &&
      plR1.base == .root 1 && plR1.path.isEmpty && sv0.value == v0F &&
      t.block == 7 && t.args.isEmpty
    | _, _ => false
  let nb6Ok := match nb6.statements.toList, nb6.terminator with
    | [⟨_, .define vSc (.load plR0 _)⟩,
       ⟨_, .define vScF (.forward fSc)⟩,
       ⟨_, .store plR2 svSc⟩],
      .goto t =>
      vSc < b.values.size && vScF < b.values.size &&
      [0, vOldW, vSc, vScF].Nodup &&
      plR0.base == .root 0 && plR0.path.isEmpty && fSc.value == vSc &&
      plR2.base == .root 2 && plR2.path.isEmpty && svSc.value == vScF &&
      t.block == 10 && t.args.isEmpty
    | _, _ => false
  let nb7Ok := match nb7.statements.toList, nb7.terminator with
    | [⟨_, .define vI (.load plR1 _)⟩,
       ⟨_, .define vIF (.forward fI)⟩,
       ⟨_, .define vNw (.load plR0 _)⟩,
       ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩],
      .branch cnd t8 t9 =>
      vI < b.values.size && vIF < b.values.size && vNw < b.values.size && vLt < b.values.size &&
      [0, vSp, vSpF, vOldW, vI, vIF, vNw, vLt].Nodup &&
      isU256Val P b vIF && isU256Val P b vNw &&
      plR1.base == .root 1 && plR1.path.isEmpty && fI.value == vI &&
      plR0.base == .root 0 && plR0.path.isEmpty && l1.value == vIF && r1.value == vNw &&
      cnd.value == vLt && t8.block == 8 && t8.args.isEmpty && t9.block == 9 && t9.args.isEmpty
    | _, _ => false
  let nb8Ok := match nb8.statements.toList, nb8.terminator with
    | [⟨_, .define vI0 (.load plR1a _)⟩,
       ⟨_, .define vIF0 (.forward fI0)⟩,
       ⟨_, .define v32 (.const c32)⟩,
       ⟨_, .define vOff (.binary (.mul .wrapping) l1 r1)⟩,
       ⟨_, .define vMS (.makeView plSp .read)⟩,
       ⟨_, .define vPw (.call _ pN2 aP2 eP2)⟩,
       ⟨_, .define vKey (.load plR1b _)⟩,
       ⟨_, .store plEnt svPw⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vI1 (.load plR1c _)⟩,
       ⟨_, .define vNxt (.binary (.add .wrapping) l2 r2)⟩,
       ⟨_, .define vNxtF (.forward fNxt)⟩,
       ⟨_, .store plR1d svNxt⟩,
       ⟨_, .define vU1 (.const cu1)⟩],
      .goto t =>
      vI0 < b.values.size && vIF0 < b.values.size && v32 < b.values.size && vOff < b.values.size &&
      vMS < b.values.size && vPw < b.values.size && vKey < b.values.size && vU0 < b.values.size &&
      v1 < b.values.size && vI1 < b.values.size && vNxt < b.values.size && vNxtF < b.values.size &&
      vU1 < b.values.size &&
      [0, vSp, vSpF, vOldW, vI0, vIF0, v32, vOff, vMS, vPw, vKey, vU0, v1, vI1, vNxt, vNxtF, vU1].Nodup &&
      isU256Val P b vIF0 && isU256Val P b v32 && isU256Val P b vI1 && isU256Val P b v1 &&
      plR1a.base == .root 1 && plR1a.path.isEmpty && fI0.value == vI0 &&
      sconstInt? P c32 == some 32 && l1.value == vIF0 && r1.value == v32 &&
      plSp.base == .capabilityTarget vSpF && plSp.path.isEmpty &&
      pN2 == pwN && callArgsIs aP2 eP2 [vMS, vOff] &&
      plR1b.base == .root 1 && plR1b.path.isEmpty &&
      plEnt.base == .capabilityTarget 0 && plEnt.path.toList == [.field 0, .entry vKey] && isIntTy P plEnt.ty 256 false && svPw.value == vPw &&
      sconstUnitIs cu0 && sconstInt? P c1 == some 1 &&
      plR1c.base == .root 1 && plR1c.path.isEmpty && l2.value == vI1 && r2.value == v1 &&
      fNxt.value == vNxt && plR1d.base == .root 1 && plR1d.path.isEmpty && svNxt.value == vNxtF &&
      sconstUnitIs cu1 && t.block == 7 && t.args.isEmpty
    | _, _ => false
  let nb9Ok := match nb9.statements.toList, nb9.terminator with
    | [⟨_, .end acc⟩, ⟨_, .define vU0 (.const cu0)⟩, ⟨_, .define vU1 (.forward fu0)⟩], .goto t =>
      vU0 < b.values.size && vU1 < b.values.size &&
      [0, vOldW, vU0, vU1].Nodup && acc == vSp && sconstUnitIs cu0 && fu0.value == vU0 &&
      t.block == 6 && t.args.isEmpty
    | _, _ => false
  let nb10Ok := match nb10.statements.toList, nb10.terminator with
    | [⟨_, .define vI (.load plR2 _)⟩,
       ⟨_, .define vIF (.forward fI)⟩,
       ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩],
      .branch cnd t11 t12 =>
      vI < b.values.size && vIF < b.values.size && vLt < b.values.size &&
      [0, vOldW, vI, vIF, vLt].Nodup && isU256Val P b vIF && isU256Val P b vOldW &&
      plR2.base == .root 2 && plR2.path.isEmpty && fI.value == vI &&
      l1.value == vIF && r1.value == vOldW && cnd.value == vLt &&
      t11.block == 11 && t11.args.isEmpty && t12.block == 12 && t12.args.isEmpty
    | _, _ => false
  let nb11Ok := match nb11.statements.toList, nb11.terminator with
    | [⟨_, .define v0 (.const c0)⟩,
       ⟨_, .define vKey (.load plR2a _)⟩,
       ⟨_, .store plEnt sv0⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vI1 (.load plR2b _)⟩,
       ⟨_, .define vNxt (.binary (.add .wrapping) l1 r1)⟩,
       ⟨_, .define vNxtF (.forward fNxt)⟩,
       ⟨_, .store plR2c svNxt⟩,
       ⟨_, .define vU1 (.const cu1)⟩],
      .goto t =>
      v0 < b.values.size && vKey < b.values.size && vU0 < b.values.size && v1 < b.values.size &&
      vI1 < b.values.size && vNxt < b.values.size && vNxtF < b.values.size && vU1 < b.values.size &&
      [0, vOldW, v0, vKey, vU0, v1, vI1, vNxt, vNxtF, vU1].Nodup &&
      isU256Val P b vI1 && isU256Val P b v1 &&
      sconstInt? P c0 == some 0 && plR2a.base == .root 2 && plR2a.path.isEmpty &&
      plEnt.base == .capabilityTarget 0 && plEnt.path.toList == [.field 0, .entry vKey] && isIntTy P plEnt.ty 256 false && sv0.value == v0 &&
      sconstUnitIs cu0 && sconstInt? P c1 == some 1 &&
      plR2b.base == .root 2 && plR2b.path.isEmpty && l1.value == vI1 && r1.value == v1 &&
      fNxt.value == vNxt && plR2c.base == .root 2 && plR2c.path.isEmpty && svNxt.value == vNxtF &&
      sconstUnitIs cu1 && t.block == 10 && t.args.isEmpty
    | _, _ => false
  let nb12Ok := match nb12.statements.toList, nb12.terminator with
    | [⟨_, .define vU0 (.const cu0)⟩], .return none =>
      vU0 < b.values.size && sconstUnitIs cu0
    | _, _ => false
  let locN := entry0.locate
  if !(nb1Ok && nb5Ok && nb6Ok && nb7Ok && nb8Ok && nb9Ok && nb10Ok && nb11Ok && nb12Ok &&
       dynStringSpanRefNOk P spanN && wordCountOk P U wcU wcN &&
       memSliceFieldOk P U 1 lenU lenN && payloadWordOk P U pwU pwN &&
       payloadLocateOk P U locU locN) then none
  storedLenOk P U storedLenU storedLenN

/-! ## Section 5: `SolString::load` and ABI tail helpers -/

/-- `core::ptr::alloc_bytes(n)` (`gt MAX_ALLOCATION` Panic 65 guard + `evm_malloc` + `ptr_to_int`). -/
def allocBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some f, some b =>
    simpleBody P b 1 && b.blocks.size == 4 &&
    match b1.body, b1.term with
    | [⟨[(vGt, .int 1)], .base (.cmp .gt (.var a0) (.imm 256 maxA))⟩],
      .base (.br (.var aGt) bidOom bidOk) =>
      a0 == v0 && aGt == vGt && maxA == 18446744073709551615 &&
      match f.block? bidOom, f.block? bidOk with
      | some bOom, some bOk =>
        bOom.phis.isEmpty && bOom.body.isEmpty &&
        bOom.term == .revertWord (.imm 32 1313373041) (.imm 256 65) &&
        bOk.phis.isEmpty && bOk.body.isEmpty &&
        match bOk.term with
        | .base (.jump bidAlloc) =>
          match f.block? bidAlloc with
          | some bAlloc =>
            bAlloc.phis.isEmpty &&
            match bAlloc.body, bAlloc.term with
            | [⟨[(vRaw, .ptr (.int 8))], .base (.malloc (.var a0'))⟩,
               ⟨[(vPtr, .int 256)], .base (.cast .ptrToInt (.var aRaw) (.int 256))⟩],
              .base (.ret [.var rPtr]) =>
              a0' == v0 && aRaw == vRaw && rPtr == vPtr &&
              match b.blocks[0]?, b.blocks[3]? with
              | some nb0, some nb3 =>
                (match nb0.statements.toList with
                 | [⟨_, .define vf (.forward f0)⟩,
                    ⟨_, .define vmax (.const cMax)⟩,
                    ⟨_, .define _ (.binary (.comp .gt) l r)⟩] =>
                   f0.value == 0 && sconstInt? P cMax == some 18446744073709551615 &&
                   l.value == vf && r.value == vmax
                 | _ => false) &&
                (match nb3.statements.toList, nb3.terminator with
                 | [⟨_, .define vres (.call _ malN args effs)⟩], .return (some r) =>
                   builtinOf P malN == some .Malloc && callArgsIs args effs [0] && r.value == vres
                 | _, _ => false)
              | _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `core::abi::round_up_words(n)`. -/
def roundUpWordsOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some f, some b =>
    simpleBody P b 1 && b.blocks.size == 4 &&
    match b1.body, b1.term with
    | [⟨[(vEq0, .int 1)], .base (.cmp .eq (.var a0) (.imm 256 0))⟩],
      .base (.br (.var aEq0) bidZ bidNz) =>
      a0 == v0 && aEq0 == vEq0 && vEq0 != v0 &&
      match f.block? bidZ, f.block? bidNz with
      | some bZ, some bNz =>
        bZ.phis.isEmpty && bZ.body.isEmpty && bZ.term == .base (.ret [.imm 256 0]) &&
        bNz.phis.isEmpty && bNz.body.isEmpty &&
        match bNz.term with
        | .base (.jump bid4) =>
          match f.block? bid4 with
          | some b4 =>
            b4.phis.isEmpty &&
            match b4.body, b4.term with
            | [⟨[(vSub, .int 256), (vSubO, .int 1)], .base (.ovf .usubo (.var a0') (.imm 256 1))⟩],
              .base (.br (.var aSubO) bidPanic bid6) =>
              a0' == v0 && aSubO == vSubO && vSub != vSubO &&
              match f.block? bidPanic, f.block? bid6 with
              | some bPan, some b6 =>
                bPan.term == .revertWord (.imm 32 1313373041) (.imm 256 17) &&
                b6.phis.isEmpty &&
                match b6.body, b6.term with
                | [⟨[(vDz, .int 1)], .base (.cmp .eq (.imm 256 32) (.imm 256 0))⟩],
                  .base (.br (.var aDz) _ bid8) =>
                  aDz == vDz && vDz != vSub &&
                  match f.block? bid8 with
                  | some b8 =>
                    b8.phis.isEmpty &&
                    match b8.body, b8.term with
                    | [⟨[(vQ, .int 256), (vQO, .int 1)], .divOvf .udivo (.var aSub) (.imm 256 32)⟩],
                      .base (.br (.var aQO) bidPan2 bid9) =>
                      aSub == vSub && aQO == vQO && vQ != vQO && bidPan2 == bidPanic &&
                      match f.block? bid9 with
                      | some b9 =>
                        b9.phis.isEmpty &&
                        match b9.body, b9.term with
                        | [⟨[(vP1, .int 256), (vP1O, .int 1)], .base (.ovf .uaddo (.var aQ) (.imm 256 1))⟩],
                          .base (.br (.var aP1O) bidPan3 bid10) =>
                          aQ == vQ && aP1O == vP1O && vP1 != vP1O && bidPan3 == bidPanic &&
                          match f.block? bid10 with
                          | some b10 =>
                            b10.phis.isEmpty &&
                            match b10.body, b10.term with
                            | [⟨[(vM, .int 256), (vMO, .int 1)], .base (.ovf .umulo (.var aP1) (.imm 256 32))⟩],
                              .base (.br (.var aMO) bidPan4 bid11) =>
                              aP1 == vP1 && aMO == vMO && vM != vMO && bidPan4 == bidPanic &&
                              match f.block? bid11 with
                              | some b11 =>
                                b11.phis.isEmpty && b11.body.isEmpty && b11.term == .base (.ret [.var vM]) &&
                                match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
                                | some nb0, some nb1, some nb2, some nb3 =>
                                  nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                                  (match nb0.statements.toList, nb0.terminator with
                                   | [⟨_, .define vf (.forward f0)⟩, ⟨_, .define vz (.const cz)⟩,
                                      ⟨_, .define veq (.binary (.comp .eq) l r)⟩], .branch cnd t1 t2 =>
                                     vf < b.values.size && vz < b.values.size && veq < b.values.size &&
                                     [0, vf, vz, veq].Nodup && isU256Val P b vf && isU256Val P b vz &&
                                     f0.value == 0 && sconstInt? P cz == some 0 && l.value == vf && r.value == vz &&
                                     cnd.value == veq && t1.block == 1 && t1.args.isEmpty && t2.block == 2 && t2.args.isEmpty
                                   | _, _ => false) &&
                                  (match nb1.statements.toList, nb1.terminator with
                                   | [⟨_, .define vz (.const cz)⟩], .return (some rz) =>
                                     vz < b.values.size && sconstInt? P cz == some 0 && rz.value == vz
                                   | _, _ => false) &&
                                  (match nb2.statements.toList, nb2.terminator with
                                   | [⟨_, .define vu (.const cu)⟩, ⟨_, .define vuf (.forward fu)⟩], .goto t3 =>
                                     vu < b.values.size && vuf < b.values.size && [0, vu, vuf].Nodup &&
                                     sconstUnitIs cu && fu.value == vu && t3.block == 3 && t3.args.isEmpty
                                   | _, _ => false) &&
                                  (match nb3.statements.toList, nb3.terminator with
                                   | [⟨_, .define vf0 (.forward f0)⟩,
                                      ⟨_, .define v1a (.const c1)⟩,
                                      ⟨_, .define vsub (.binary (.sub .checked) l1 r1)⟩,
                                      ⟨_, .define v32a (.const c32)⟩,
                                      ⟨_, .define vdiv (.binary (.div .checked) l2 r2)⟩,
                                      ⟨_, .define v1b (.const c1b)⟩,
                                      ⟨_, .define vadd (.binary (.add .checked) l3 r3)⟩,
                                      ⟨_, .define v32b (.const c32b)⟩,
                                      ⟨_, .define vres (.binary (.mul .checked) l4 r4)⟩],
                                     .return (some rr) =>
                                     vf0 < b.values.size && v1a < b.values.size && vsub < b.values.size &&
                                     v32a < b.values.size && vdiv < b.values.size && v1b < b.values.size &&
                                     vadd < b.values.size && v32b < b.values.size && vres < b.values.size &&
                                     [0, vf0, v1a, vsub, v32a, vdiv, v1b, vadd, v32b, vres].Nodup &&
                                     isU256Val P b vf0 && isU256Val P b v1a && isU256Val P b vsub &&
                                     isU256Val P b v32a && isU256Val P b vdiv && isU256Val P b v1b &&
                                     isU256Val P b vadd && isU256Val P b v32b &&
                                     f0.value == 0 && sconstInt? P c1 == some 1 && l1.value == vf0 && r1.value == v1a &&
                                     sconstInt? P c32 == some 32 && l2.value == vsub && r2.value == v32a &&
                                     sconstInt? P c1b == some 1 && l3.value == vdiv && r3.value == v1b &&
                                     sconstInt? P c32b == some 32 && l4.value == vadd && r4.value == v32b && rr.value == vres
                                   | _, _ => false)
                                | _, _, _, _ => false
                              | none => false
                            | _, _ => false
                          | none => false
                        | _, _ => false
                      | none => false
                    | _, _ => false
                  | none => false
                | _, _ => false
              | _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `core::abi::mem_word_at(ptr, offset)`. -/
def memWordAtOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vPtr, .int 256), (vOff, .int 256)], b1), some b =>
    simpleBody P b 2 && b.blocks.size == 1 && vPtr != vOff &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vOffU, .int 256)], .base (.call wtuU [.var aOff])⟩,
       ⟨[(vAddr, .int 256)], .base (.bin .add (.var aPtr) (.var aOffU))⟩,
       ⟨[(vCast, .int 256)], .base (.call castU [.var aAddr])⟩,
       ⟨[(vVal, .int 256)], .base (.mload (.var aCast) (.int 256))⟩],
      .base (.ret [.var rVal]),
      some nb0 =>
      aOff == vOff && aPtr == vPtr && aOffU == vOffU && aAddr == vAddr && aCast == vCast && rVal == vVal &&
      vOffU != vPtr && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vOffN (.call _ wtuN aW eW)⟩,
         ⟨_, .define vAddrN (.call _ offN aO eO)⟩,
         ⟨_, .define vCastN (.call _ castN aC eC)⟩,
         ⟨_, .define vLdN (.load pl _)⟩,
         ⟨_, .define vBeN (.call _ beN aB eB)⟩],
        .return (some rr) =>
        vOffN < b.values.size && vAddrN < b.values.size && vCastN < b.values.size &&
        vLdN < b.values.size && vBeN < b.values.size &&
        [0, 1, vOffN, vAddrN, vCastN, vLdN, vBeN].Nodup &&
        isIntTy P pl.ty 256 false && ((P.types[pl.ty]?.bind (·.memory)).map (·.size) == some 32) &&
        callArgsIs aW eW [1] && isPtrOffsetBytesN P offN && callArgsIs aO eO [0, vOffN] &&
        callArgsIs aC eC [vAddrN] && pl.base == .deref vCastN && pl.path.isEmpty &&
        (match b.values[vCastN]?.bind (fun vi => P.types[vi.ty]?) with
         | some ti => match ti.kind with | .ptr _ .memory => true | _ => false
         | none => false) &&
        isFromBeU256N P beN && callArgsIs aB eB [vLdN] && rr.value == vBeN &&
        wordToUsizeOk P U wtuU wtuN && castPtrOk P U castU castN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::DynString::from_validated_abi_tail(ptr, len, encoded_size)`. -/
def fromValidatedAbiTailOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vPtr, .int 256), (vLen, .int 256), (vEnc, .int 256)], b1), some b =>
    simpleBody P b 3 && b.blocks.size == 1 && [vPtr, vLen, vEnc].Nodup &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vAgg, aggTy)], .aggMake aggTy' [.op (.var a0), .op (.var a1), .op (.var a2)]⟩],
      .base (.ret [.var rAgg]),
      some nb0 =>
      isTripleI256Struct U aggTy && aggTy' == aggTy &&
      a0 == vPtr && a1 == vLen && a2 == vEnc && rAgg == vAgg && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define f0 (.forward o0)⟩,
         ⟨_, .define f1 (.forward o1)⟩,
         ⟨_, .define f2 (.forward o2)⟩,
         ⟨_, .define vRes (.aggregateMake _ flds)⟩],
        .return (some rr) =>
        f0 < b.values.size && f1 < b.values.size && f2 < b.values.size && vRes < b.values.size &&
        [0, 1, 2, f0, f1, f2, vRes].Nodup &&
        o0.value == 0 && o1.value == 1 && o2.value == 2 &&
        argVals flds == [f0, f1, f2] && rr.value == vRes
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::DynString::from_abi_tail(ptr, len, encoded_size)`. -/
def fromAbiTailOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vPtr, .int 256), (vLen, .int 256), (vEnc, .int 256)], b1), some f, some b =>
    simpleBody P b 3 && b.blocks.size == 5 && [vPtr, vLen, vEnc].Nodup &&
    match b1.body, b1.term with
    | [⟨[(vRw, .int 256)], .base (.call ruwU [.var aLen])⟩,
       ⟨[(vExp, .int 256), (vOvf, .int 1)], .base (.ovf .uaddo (.imm 256 32) (.var aRw))⟩],
      .base (.br (.var aOvf) bidPan bidCmpSz) =>
      aLen == vLen && aRw == vRw && aOvf == vOvf &&
      [vPtr, vLen, vEnc, vRw, vExp, vOvf].Nodup &&
      match f.block? bidPan, f.block? bidCmpSz with
      | some bPan, some bCmpSz =>
        bPan.term == .revertWord (.imm 32 1313373041) (.imm 256 17) &&
        bCmpSz.phis.isEmpty &&
        match bCmpSz.body, bCmpSz.term with
        | [⟨[(vEqSz, .int 1)], .base (.cmp .eq (.var aEnc) (.var aExp))⟩,
           ⟨[(vNeSz, .int 1)], .base (.isZero (.var aEqSz))⟩],
          .base (.br (.var aNeSz) bidInv bidChkW) =>
          aEnc == vEnc && aExp == vExp && aEqSz == vEqSz && aNeSz == vNeSz &&
          [vPtr, vLen, vEnc, vEqSz, vNeSz].Nodup &&
          match f.block? bidInv, f.block? bidChkW with
          | some bInv, some bChkW =>
            bInv.term == .base .evmInvalid && bChkW.phis.isEmpty &&
            match bChkW.body, bChkW.term with
            | [⟨[(vW0, .int 256)], .base (.call mwaU [.var aPtr, .imm 256 0])⟩,
               ⟨[(vEqL, .int 1)], .base (.cmp .eq (.var aW0) (.var aLen2))⟩,
               ⟨[(vNeL, .int 1)], .base (.isZero (.var aEqL))⟩],
              .base (.br (.var aNeL) bidInv2 bidOk) =>
              aPtr == vPtr && aW0 == vW0 && aLen2 == vLen && aEqL == vEqL && aNeL == vNeL &&
              [vPtr, vLen, vEnc, vW0, vEqL, vNeL].Nodup &&
              bidInv2 == bidInv &&
              match f.block? bidOk with
              | some bOk =>
                bOk.phis.isEmpty && bOk.body.isEmpty &&
                match bOk.term with
                | .base (.jump bidRet) =>
                  match f.block? bidRet with
                  | some bRet =>
                    bRet.phis.isEmpty &&
                    match bRet.body, bRet.term with
                    | [⟨[(vRes, resTy)], .base (.call fvatU [.var aP, .var aL, .var aE])⟩],
                      .base (.ret [.var rRes]) =>
                      isTripleI256Struct U resTy && aP == vPtr && aL == vLen && aE == vEnc && rRes == vRes &&
                      match b.blocks[0]?, b.blocks[2]?, b.blocks[3]?, b.blocks[4]? with
                      | some nb0, some nb2, some nb3, some nb4 =>
                        nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty && nb4.params.isEmpty &&
                        match nb0.statements.toList, nb0.terminator with
                        | [⟨_, .define v32 (.const c32)⟩,
                           ⟨_, .define vlf (.forward fl)⟩,
                           ⟨_, .define vl256 (.scalarCast sc toTy)⟩,
                           ⟨_, .define vrw (.call _ ruwN aRuw eRuw)⟩,
                           ⟨_, .define vadd (.binary (.add .checked) l1 r1)⟩,
                           ⟨_, .define vexp (.forward fa)⟩,
                           ⟨_, .define venc (.forward fe)⟩,
                           ⟨_, .define vne (.binary (.comp .notEq) l2 r2)⟩],
                          .branch cnd t1 t4 =>
                          v32 < b.values.size && vlf < b.values.size && vl256 < b.values.size &&
                          vrw < b.values.size && vadd < b.values.size && vexp < b.values.size &&
                          venc < b.values.size && vne < b.values.size &&
                          [0, 1, 2, v32, vlf, vl256, vrw, vadd, vexp, venc, vne].Nodup &&
                          isU256Val P b v32 && isU256Val P b vlf && isIntTy P toTy 256 false &&
                          isU256Val P b vrw && isU256Val P b vexp && isU256Val P b venc &&
                          sconstInt? P c32 == some 32 && fl.value == 1 && sc.value == vlf &&
                          callArgsIs aRuw eRuw [vl256] && l1.value == v32 && r1.value == vrw &&
                          fa.value == vadd && fe.value == 2 && l2.value == venc && r2.value == vexp &&
                          cnd.value == vne && t1.block == 1 && t1.args.isEmpty && t4.block == 4 && t4.args.isEmpty &&
                          (match nb2.statements.toList, nb2.terminator with
                           | [⟨_, .define vu (.const cu)⟩, ⟨_, .define vuf (.forward fu)⟩], .goto t3 =>
                             vu < b.values.size && vuf < b.values.size && [0, 1, 2, vu, vuf].Nodup &&
                             sconstUnitIs cu && fu.value == vu && t3.block == 3 && t3.args.isEmpty
                           | _, _ => false) &&
                          (match nb3.statements.toList, nb3.terminator with
                           | [⟨_, .define vres (.call _ fvatN aFv eFv)⟩], .return (some rr) =>
                             vres < b.values.size && callArgsIs aFv eFv [0, 1, 2] && rr.value == vres &&
                             fromValidatedAbiTailOk P U fvatU fvatN
                           | _, _ => false) &&
                          (match nb4.statements.toList, nb4.terminator with
                           | [⟨_, .define vz (.const cz)⟩,
                              ⟨_, .define vw0 (.call _ mwaN aMw eMw)⟩,
                              ⟨_, .define vlf2 (.forward fl2)⟩,
                              ⟨_, .define vl256b (.scalarCast sc2 toTy2)⟩,
                              ⟨_, .define vne2 (.binary (.comp .notEq) l3 r3)⟩],
                             .branch cnd2 t1b t2b =>
                             vz < b.values.size && vw0 < b.values.size && vlf2 < b.values.size &&
                             vl256b < b.values.size && vne2 < b.values.size &&
                             [0, 1, 2, vz, vw0, vlf2, vl256b, vne2].Nodup &&
                             isU256Val P b vw0 && isU256Val P b vlf2 && isIntTy P toTy2 256 false && isU256Val P b vl256b &&
                             sconstInt? P cz == some 0 && callArgsIs aMw eMw [0, vz] && fl2.value == 1 &&
                             sc2.value == vlf2 && l3.value == vw0 && r3.value == vl256b && cnd2.value == vne2 &&
                             t1b.block == 1 && t1b.args.isEmpty && t2b.block == 2 && t2b.args.isEmpty &&
                             roundUpWordsOk P U ruwU ruwN && memWordAtOk P U mwaU mwaN
                           | _, _ => false)
                        | _, _ => false
                      | _, _, _, _ => false
                    | _, _ => false
                  | none => false
                | _ => false
              | none => false
            | _, _ => false
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- Check `weth9::sol_string::SolString::load at (0: storage)` structurally on BOTH `U` and `N`,
    recursively checking `stored_len`, `word_count`, `alloc_bytes`, `store_word`, `leading_bytes`,
    `Payload::locate`, `downcast_saturate`, `downcast_unchecked`, and `from_abi_tail`.
    Returns `some (revertErrU, revertErrN)`. -/
def dsLoadUB1 (b1 : HBlock) (vSlot : Nat) :
    Option (Nat × Nat × Nat × Nat × String × String × String × String × String × Nat × Nat) :=
  match b1.body, b1.term with
  | [⟨[(vS0, .int 256)], .base (.evm .sload [.var aSlot])⟩,
     ⟨[(vL, .int 256)], .base (.call slU [.var aS0])⟩,
     ⟨[(vWc, .int 256)], .base (.call wU [.var aL])⟩,
     ⟨[(vBytes, .int 256)], .base (.bin .mul (.var aWc) (.imm 256 32))⟩,
     ⟨[(vSz, .int 256)], .base (.bin .add (.imm 256 32) (.var aBytes))⟩,
     ⟨[(vSat, .int 256)], .base (.call dsU [.var aSz])⟩,
     ⟨[(vP, .int 256)], .base (.call alU [.var aSat])⟩,
     ⟨[], .base (.call swU [.var aP, .var aL2])⟩,
     ⟨[(vBit, .int 256)], .base (.bin .and (.var aS0') (.imm 256 1))⟩,
     ⟨[(vEq0, .int 1)], .base (.cmp .eq (.var aBit) (.imm 256 0))⟩],
    .base (.br (.var aEq0) bS bL) =>
    if aSlot == vSlot && aS0 == vS0 && aL == vL && aWc == vWc && aBytes == vBytes &&
       aSz == vSz && aSat == vSat && aP == vP && aL2 == vL && aS0' == vS0 &&
       aBit == vBit && aEq0 == vEq0 &&
       [vSlot, vS0, vL, vWc, vBytes, vSz, vSat, vP, vBit, vEq0].Nodup then
      some (vS0, vL, vSz, vP, slU, wU, dsU, alU, swU, bS, bL)
    else none
  | _, _ => none

def dsLoadUShort (bShort : HBlock) (vSlot0 vLen vEncSz vPtr : Nat) : Option (Nat × Nat) :=
  match bShort.body, bShort.term with
  | [⟨[(vEqZ, .int 1)], .base (.cmp .eq (.var aL) (.imm 256 0))⟩,
     ⟨[(vNeZ, .int 1)], .base (.isZero (.var aEqZ))⟩],
    .base (.br (.var aNeZ) bNZ bZ) =>
    if aL == vLen && aEqZ == vEqZ && aNeZ == vNeZ &&
       [vSlot0, vLen, vEncSz, vPtr, vEqZ, vNeZ].Nodup then some (bNZ, bZ) else none
  | _, _ => none

def dsLoadUSNZ (bSNonZero : HBlock) (vSlot0 vLen vEncSz vPtr : Nat) (stwU : String) :
    Option (String × Nat) :=
  match bSNonZero.body, bSNonZero.term with
  | [⟨[(vP32, .int 256)], .base (.bin .add (.var aP) (.imm 256 32))⟩,
     ⟨[(vLead, .int 256)], .base (.call lU [.var aS0, .var aL])⟩,
     ⟨[], .base (.call swU' [.var aP32, .var aLead])⟩],
    .base (.jump bJ) =>
    if aP == vPtr && aS0 == vSlot0 && aL == vLen && swU' == stwU && aP32 == vP32 && aLead == vLead &&
       [vSlot0, vLen, vEncSz, vPtr, vP32, vLead].Nodup then
      some (lU, bJ)
    else none
  | _, _ => none

def dsLoadURet (U : HModule) (bRet : HBlock) (vLen vEncSz vPtr : Nat) : Option (String × String) :=
  match bRet.body, bRet.term with
  | [⟨[(vLU, .int 256)], .base (.call duU [.var aL])⟩,
     ⟨[(vRes, resTy)], .base (.call fU [.var aP, .var aLU, .var aSz])⟩],
    .base (.ret [.var rRes]) =>
    if aL == vLen && isTripleI256Struct U resTy && aP == vPtr && aLU == vLU && aSz == vEncSz && rRes == vRes &&
       [vPtr, vEncSz, vLU].Nodup then
      some (duU, fU)
    else none
  | _, _ => none

def dsLoadNB0 (P : Program) (b : Body) (nb0 : Fe.IR.Block) :
    Option (Nat × Nat × Nat × Nat × FuncId × FuncId × FuncId × FuncId × FuncId) :=
  match nb0.statements.toList, nb0.terminator with
  | [⟨_, .define vS0 (.load pl0 _)⟩,
     ⟨_, .define vS0F (.forward fS0)⟩,
     ⟨_, .define vL (.call _ slN aSl eSl)⟩,
     ⟨_, .define vLF (.forward fL)⟩,
     ⟨_, .define v32a (.const c32a)⟩,
     ⟨_, .define vWc (.call _ wN aW eW)⟩,
     ⟨_, .define v32b (.const c32b)⟩,
     ⟨_, .define vMul (.binary (.mul .wrapping) l1 r1)⟩,
     ⟨_, .define vAdd (.binary (.add .wrapping) l2 r2)⟩,
     ⟨_, .define vSzF (.forward fSz)⟩,
     ⟨_, .define vSat (.call _ dsN aDs eDs)⟩,
     ⟨_, .define vP (.call _ alN aAl eAl)⟩,
     ⟨_, .define vPF (.forward fP)⟩,
     ⟨_, .define vSw (.call _ swN aSw eSw)⟩,
     ⟨_, .define v1 (.const c1)⟩,
     ⟨_, .define vBit (.binary .bitAnd l3 r3)⟩,
     ⟨_, .define v0 (.const c0)⟩,
     ⟨_, .define vEq (.binary (.comp .eq) l4 r4)⟩],
    .branch cnd t1 t2 =>
    if vS0 < b.values.size && vS0F < b.values.size && vL < b.values.size && vLF < b.values.size &&
       v32a < b.values.size && vWc < b.values.size && v32b < b.values.size && vMul < b.values.size &&
       vAdd < b.values.size && vSzF < b.values.size && vSat < b.values.size && vP < b.values.size &&
       vPF < b.values.size && vSw < b.values.size && v1 < b.values.size && vBit < b.values.size &&
       v0 < b.values.size && vEq < b.values.size &&
       [0, vS0, vS0F, vL, vLF, v32a, vWc, v32b, vMul, vAdd, vSzF, vSat, vP, vPF, vSw, v1, vBit, v0, vEq].Nodup &&
       isU256Val P b vS0F && isU256Val P b vLF && isU256Val P b v32a && isU256Val P b vWc &&
       isU256Val P b v32b && isU256Val P b vMul && isU256Val P b v1 && isU256Val P b vBit && isU256Val P b v0 &&
       pl0.base == .capabilityTarget 0 && pl0.path.toList == [.field 0, .field 0] && isIntTy P pl0.ty 256 false &&
       fS0.value == vS0 && callArgsIs aSl eSl [vS0F] && fL.value == vL &&
       sconstInt? P c32a == some 32 && callArgsIs aW eW [vLF] && sconstInt? P c32b == some 32 &&
       l1.value == vWc && r1.value == v32b && l2.value == v32a && r2.value == vMul &&
       fSz.value == vAdd && callArgsIs aDs eDs [vSzF] && callArgsIs aAl eAl [vSat] &&
       fP.value == vP && callArgsIs aSw eSw [vPF, vLF] &&
       sconstInt? P c1 == some 1 && l3.value == vS0F && r3.value == v1 &&
       sconstInt? P c0 == some 0 && l4.value == vBit && r4.value == v0 &&
       cnd.value == vEq && t1.block == 1 && t1.args.isEmpty && t2.block == 2 && t2.args.isEmpty then
      some (vS0F, vLF, vSzF, vPF, slN, wN, dsN, alN, swN)
    else none
  | _, _ => none

def dsLoadNB3 (b : Body) (nb3 : Fe.IR.Block) (vPtrN vEncN vLenN : Nat) : Option (FuncId × FuncId) :=
  match nb3.statements.toList, nb3.terminator with
  | [⟨_, .define vLu (.call _ duN aDu eDu)⟩, ⟨_, .define vRes (.call _ fN aF eF)⟩], .return (some rr) =>
    if vLu < b.values.size && vRes < b.values.size &&
       [vPtrN, vEncN, vLenN, vLu, vRes].Nodup &&
       callArgsIs aDu eDu [vLenN] && callArgsIs aF eF [vPtrN, vLu, vEncN] && rr.value == vRes then
      some (duN, fN)
    else none
  | _, _ => none

def dsLoadNB4 (P : Program) (b : Body) (nb4 : Fe.IR.Block) (vS0F vLenN vEncN vPtrN : Nat) (stwN : FuncId) :
    Option FuncId :=
  match nb4.statements.toList, nb4.terminator with
  | [⟨_, .define v32 (.const c32)⟩,
     ⟨_, .define vP32 (.call _ offN aO eO)⟩,
     ⟨_, .define vLb (.call _ lN aL eL)⟩,
     ⟨_, .define vSw (.call _ swN2 aSw eSw)⟩,
     ⟨_, .define vF (.forward fSw)⟩], .goto t =>
    if v32 < b.values.size && vP32 < b.values.size && vLb < b.values.size && vSw < b.values.size &&
       vF < b.values.size && [0, vS0F, vLenN, vEncN, vPtrN, v32, vP32, vLb, vSw, vF].Nodup &&
       sconstInt? P c32 == some 32 && isPtrOffsetBytesN P offN && callArgsIs aO eO [vPtrN, v32] &&
       callArgsIs aL eL [vS0F, vLenN] && swN2 == stwN && callArgsIs aSw eSw [vP32, vLb] &&
       fSw.value == vSw && t.block == 6 && argVals t.args == [vF] then
      some lN
    else none
  | _, _ => none

def dsLoadNB8 (P : Program) (b : Body) (nb8 : Fe.IR.Block) (vLenN vEncN vPtrN : Nat) (lbN stwN : FuncId) :
    Option FuncId :=
  match nb8.statements.toList, nb8.terminator with
  | [⟨_, .define vKey (.load plR0a _)⟩,
     ⟨_, .define vWord (.load plEnt _)⟩,
     ⟨_, .define vI1 (.load plR0b _)⟩,
     ⟨_, .define vIF1 (.forward fI1)⟩,
     ⟨_, .define v32a (.const c32a)⟩,
     ⟨_, .define vOff1 (.binary (.mul .wrapping) l1 r1)⟩,
     ⟨_, .define vRem (.binary (.sub .wrapping) l2 r2)⟩,
     ⟨_, .define vLb (.call _ lbN2 aLb eLb)⟩,
     ⟨_, .define vLbF (.forward fLb)⟩,
     ⟨_, .define v32b (.const c32b)⟩,
     ⟨_, .define vI2 (.load plR0c _)⟩,
     ⟨_, .define vIF2 (.forward fI2)⟩,
     ⟨_, .define v32c (.const c32c)⟩,
     ⟨_, .define vOff2 (.binary (.mul .wrapping) l3 r3)⟩,
     ⟨_, .define vDstOff (.binary (.add .wrapping) l4 r4)⟩,
     ⟨_, .define vDstU (.call _ duN1 aDu1 eDu1)⟩,
     ⟨_, .define vDstP (.call _ offN2 aO2 eO2)⟩,
     ⟨_, .define vSw (.call _ swN2 aSw eSw)⟩,
     ⟨_, .define v1 (.const c1)⟩,
     ⟨_, .define vI3 (.load plR0d _)⟩,
     ⟨_, .define vNxt (.binary (.add .wrapping) l5 r5)⟩,
     ⟨_, .define vNxtF (.forward fNxt)⟩,
     ⟨_, .store plR0e svNxt⟩,
     ⟨_, .define vU (.const cu)⟩], .goto t =>
    if vKey < b.values.size && vWord < b.values.size && vI1 < b.values.size && vIF1 < b.values.size &&
       v32a < b.values.size && vOff1 < b.values.size && vRem < b.values.size && vLb < b.values.size &&
       vLbF < b.values.size && v32b < b.values.size && vI2 < b.values.size && vIF2 < b.values.size &&
       v32c < b.values.size && vOff2 < b.values.size && vDstOff < b.values.size && vDstU < b.values.size &&
       vDstP < b.values.size && vSw < b.values.size && v1 < b.values.size && vI3 < b.values.size &&
       vNxt < b.values.size && vNxtF < b.values.size && vU < b.values.size &&
       [0, vLenN, vEncN, vPtrN, vKey, vWord, vI1, vIF1, v32a, vOff1, vRem, vLb, vLbF,
        v32b, vI2, vIF2, v32c, vOff2, vDstOff, vDstU, vDstP, vSw, v1, vI3, vNxt, vNxtF, vU].Nodup &&
       isU256Val P b vIF1 && isU256Val P b v32a && isU256Val P b vOff1 && isU256Val P b v32b &&
       isU256Val P b vIF2 && isU256Val P b v32c && isU256Val P b vOff2 && isU256Val P b v1 && isU256Val P b vI3 &&
       plR0a.base == .root 0 && plR0a.path.isEmpty &&
       plEnt.base == .capabilityTarget 0 && plEnt.path.toList == [.field 0, .entry vKey] && isIntTy P plEnt.ty 256 false &&
       plR0b.base == .root 0 && plR0b.path.isEmpty && fI1.value == vI1 &&
       sconstInt? P c32a == some 32 && l1.value == vIF1 && r1.value == v32a &&
       l2.value == vLenN && r2.value == vOff1 && lbN2 == lbN && callArgsIs aLb eLb [vWord, vRem] &&
       fLb.value == vLb && sconstInt? P c32b == some 32 &&
       plR0c.base == .root 0 && plR0c.path.isEmpty && fI2.value == vI2 &&
       sconstInt? P c32c == some 32 && l3.value == vIF2 && r3.value == v32c &&
       l4.value == v32b && r4.value == vOff2 && callArgsIs aDu1 eDu1 [vDstOff] &&
       isPtrOffsetBytesN P offN2 && callArgsIs aO2 eO2 [vPtrN, vDstU] &&
       swN2 == stwN && callArgsIs aSw eSw [vDstP, vLbF] &&
       sconstInt? P c1 == some 1 && plR0d.base == .root 0 && plR0d.path.isEmpty &&
       l5.value == vI3 && r5.value == v1 && fNxt.value == vNxt &&
       plR0e.base == .root 0 && plR0e.path.isEmpty && svNxt.value == vNxtF &&
       sconstUnitIs cu && t.block == 7 && t.args.isEmpty then
      some duN1
    else none
  | _, _ => none

def dynStringLoadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option (String × FuncId) := do
  let (params, b1) ← uSingleBlock? U gU
  let f ← U.func? gU
  let b ← bodyOf P gN
  let [(vSlot, .int 256)] := params | none
  if !(b.entry == 0 && b.paramCount == 1 && b.blocks.size == 10 &&
       b.roots.size == 1 && b.inputs.size == 1 && b.entries.size == 1 &&
       simpleNoFlags b && 1 ≤ b.values.size) then none
  let entry0 ← b.entries[0]?
  if !(entry0.space == some .storage && entry0.codec.isNone &&
       isIntTy P entry0.keyTy 256 false && isIntTy P entry0.entryTy 256 false &&
       P.types[entry0.entryTy]?.map (·.pinned) == some none &&
       solStringStorageCapOk P b 0 entry0.collection) then none
  let inRootOk := match b.inputs.toList, b.roots.toList, b.values[0]? with
    | [i0], [rt0], some vi0 =>
      (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
      P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
      isRootSlot rt0 && P.types[rt0.ty]?.isSome
    | _, _, _ => false
  if !inRootOk then none
  -- Entry block: sload, stored_len, word_count, 32 + wc*32, downcast_saturate, alloc_bytes, store_word(ptr, len), branch short/long
  let (vSlot0, vLen, vEncSz, vPtr, storedLenU, wcU, dsatU, allocU, stwU, bidShort, bidLong) ← dsLoadUB1 b1 vSlot
  -- Short branch: if len != 0, store_word(ptr + 32, leading_bytes(slot0, len))
  let bShort ← f.block? bidShort
  if !bShort.phis.isEmpty then none
  let (bidSNonZero, bidSZero) ← dsLoadUShort bShort vSlot0 vLen vEncSz vPtr
  let bSNonZero ← f.block? bidSNonZero
  if !bSNonZero.phis.isEmpty then none
  let (lbU, bidSJoin) ← dsLoadUSNZ bSNonZero vSlot0 vLen vEncSz vPtr stwU
  let bSZero ← f.block? bidSZero
  if !(bSZero.phis.isEmpty && bSZero.body.isEmpty && bSZero.term == .base (.jump bidSJoin)) then none
  let bSJoin ← f.block? bidSJoin
  let bidRet ← match bSJoin.phis, bSJoin.body, bSJoin.term with
    | [], [], .base (.jump bR) => some bR
    | _, _, _ => none
  -- Long branch: loop i = 0 .. word_count(len) - 1
  let bLong ← f.block? bidLong
  let bidLoop ← match bLong.phis, bLong.body, bLong.term with | [], [], .base (.jump bLp) => some bLp | _, _, _ => none
  let bLoop ← f.block? bidLoop
  let rLoop := match bLoop.phis, bLoop.body, bLoop.term with
    | [⟨vIdx, .int 256, [(.imm 256 0, p0), (.var vNxtPhi, pBack)]⟩],
      [⟨[(vWc2, .int 256)], .base (.call wU' [.var aL])⟩,
       ⟨[(vLt, .int 1)], .base (.cmp .lt (.var aIdx) (.var aWc2))⟩],
      .base (.br (.var aLt) bB bE) =>
      if p0 == bidLong && pBack == bB && bidLong != bB &&
         wU' == wcU && aL == vLen && aIdx == vIdx && aWc2 == vWc2 && aLt == vLt &&
         [vSlot, vLen, vEncSz, vPtr, vIdx, vWc2, vLt].Nodup then
        some (vIdx, vNxtPhi, bB, bE)
      else none
    | _, _, _ => none
  let (vI, vNextPhi, bidLoopBody, bidLoopExit) ← rLoop
  let bLoopBody ← f.block? bidLoopBody
  if !bLoopBody.phis.isEmpty then none
  let rLoopBody := match bLoopBody.body, bLoopBody.term with
    | [⟨[(vLoc, _)], .base (.call lU [.var aS0, .var aS1, .var aI0])⟩,
       ⟨[(vSlotI, .int 256)], .extractConst (.var aLoc) 0⟩,
       ⟨[(vWord, .int 256)], .base (.evm .sload [.var aSlotI])⟩,
       ⟨[(vOff1, .int 256)], .base (.bin .mul (.var aI1) (.imm 256 32))⟩,
       ⟨[(vRem, .int 256)], .base (.bin .sub (.var aL) (.var aOff1))⟩,
       ⟨[(vLead, .int 256)], .base (.call lbU' [.var aWord, .var aRem])⟩,
       ⟨[(vOff2, .int 256)], .base (.bin .mul (.var aI2) (.imm 256 32))⟩,
       ⟨[(vDstOff, .int 256)], .base (.bin .add (.imm 256 32) (.var aOff2))⟩,
       ⟨[(vDstU, .int 256)], .base (.call duU [.var aDstOff])⟩,
       ⟨[(vDstPtr, .int 256)], .base (.bin .add (.var aP) (.var aDstU))⟩,
       ⟨[], .base (.call swU' [.var aDstPtr, .var aLead])⟩,
       ⟨[(vNext, .int 256)], .base (.bin .add (.var aI3) (.imm 256 1))⟩],
      .base (.jump bBack) =>
      if aS0 == vSlot && aS1 == vSlot && aI0 == vI && aLoc == vLoc && aSlotI == vSlotI &&
         aI1 == vI && aL == vLen && aOff1 == vOff1 && lbU' == lbU && aWord == vWord && aRem == vRem &&
         aI2 == vI && aOff2 == vOff2 && aDstOff == vDstOff && aP == vPtr && aDstU == vDstU &&
         swU' == stwU && aDstPtr == vDstPtr && aLead == vLead && aI3 == vI && bBack == bidLoop &&
         vNext == vNextPhi &&
         [vSlot, vLen, vEncSz, vPtr, vI, vLoc, vSlotI, vWord, vOff1, vRem, vLead, vOff2, vDstOff, vDstU, vDstPtr, vNext].Nodup then
        some (lU, duU)
      else none
    | _, _ => none
  let (locU, duncU1) ← rLoopBody
  let bLoopExit ← f.block? bidLoopExit
  if !(bLoopExit.phis.isEmpty && bLoopExit.body.isEmpty && bLoopExit.term == .base (.jump bidRet)) then none
  -- Return block: downcast_unchecked(len), from_abi_tail(ptr, lenU, encSz)
  let bRet ← f.block? bidRet
  if !bRet.phis.isEmpty then none
  let (duncU2, fatU) ← dsLoadURet U bRet vLen vEncSz vPtr
  -- Check all 10 N blocks
  let nb0 ← b.blocks[0]?
  let nb1 ← b.blocks[1]?
  let nb2 ← b.blocks[2]?
  let nb3 ← b.blocks[3]?
  let nb4 ← b.blocks[4]?
  let nb5 ← b.blocks[5]?
  let nb6 ← b.blocks[6]?
  let nb7 ← b.blocks[7]?
  let nb8 ← b.blocks[8]?
  let nb9 ← b.blocks[9]?
  if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
       nb4.params.isEmpty && nb5.params.isEmpty && nb7.params.isEmpty && nb8.params.isEmpty && nb9.params.isEmpty) then none
  let (vS0F, vLenN, vEncN, vPtrN, storedLenN, wcN, dsatN, allocN, stwN) ← dsLoadNB0 P b nb0
  let nb1Ok := match nb1.statements.toList, nb1.terminator with
    | [⟨_, .define v0 (.const c0)⟩, ⟨_, .define vNe (.binary (.comp .notEq) l1 r1)⟩], .branch cnd t4 t5 =>
      v0 < b.values.size && vNe < b.values.size &&
      [0, vS0F, vLenN, vEncN, vPtrN, v0, vNe].Nodup && isU256Val P b v0 &&
      sconstInt? P c0 == some 0 && l1.value == vLenN && r1.value == v0 && cnd.value == vNe &&
      t4.block == 4 && t4.args.isEmpty && t5.block == 5 && t5.args.isEmpty
    | _, _ => false
  let nb2Ok := match nb2.statements.toList, nb2.terminator with
    | [⟨_, .define v0 (.const c0)⟩, ⟨_, .define v0F (.forward f0)⟩, ⟨_, .store plR0 sv0⟩], .goto t =>
      v0 < b.values.size && v0F < b.values.size &&
      [0, vLenN, vEncN, vPtrN, v0, v0F].Nodup &&
      sconstInt? P c0 == some 0 && f0.value == v0 && plR0.base == .root 0 && plR0.path.isEmpty &&
      sv0.value == v0F && t.block == 7 && t.args.isEmpty
    | _, _ => false
  let (duncN2, fatN) ← dsLoadNB3 b nb3 vPtrN vEncN vLenN
  let lbN ← dsLoadNB4 P b nb4 vS0F vLenN vEncN vPtrN stwN
  let nb5Ok := match nb5.statements.toList, nb5.terminator with
    | [⟨_, .define vU (.const cu)⟩, ⟨_, .define vUF (.forward fu)⟩], .goto t =>
      vU < b.values.size && vUF < b.values.size &&
      [vLenN, vEncN, vPtrN, vU, vUF].Nodup && sconstUnitIs cu && fu.value == vU &&
      t.block == 6 && argVals t.args == [vUF]
    | _, _ => false
  let nb6Ok := match nb6.params.toList, nb6.statements.toList, nb6.terminator with
    | [p], [⟨_, .define vF (.forward fp)⟩], .goto t =>
      p < b.values.size && vF < b.values.size &&
      [vLenN, vEncN, vPtrN, p, vF].Nodup && fp.value == p && t.block == 3 && t.args.isEmpty
    | _, _, _ => false
  let nb7Ok := match nb7.statements.toList, nb7.terminator with
    | [⟨_, .define vI (.load plR0 _)⟩,
       ⟨_, .define vIF (.forward fI)⟩,
       ⟨_, .define vWc2 (.call _ wN2 aW eW)⟩,
       ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩], .branch cnd t8 t9 =>
      vI < b.values.size && vIF < b.values.size && vWc2 < b.values.size && vLt < b.values.size &&
      [0, vLenN, vEncN, vPtrN, vI, vIF, vWc2, vLt].Nodup &&
      isU256Val P b vIF && isU256Val P b vWc2 &&
      plR0.base == .root 0 && plR0.path.isEmpty && fI.value == vI &&
      wN2 == wcN && callArgsIs aW eW [vLenN] && l1.value == vIF && r1.value == vWc2 &&
      cnd.value == vLt && t8.block == 8 && t8.args.isEmpty && t9.block == 9 && t9.args.isEmpty
    | _, _ => false
  let duncN1 ← dsLoadNB8 P b nb8 vLenN vEncN vPtrN lbN stwN
  let nb9Ok := match nb9.statements.toList, nb9.terminator with
    | [⟨_, .define vU (.const cu)⟩, ⟨_, .define vUF (.forward fu)⟩], .goto t =>
      vU < b.values.size && vUF < b.values.size && [vLenN, vEncN, vPtrN, vU, vUF].Nodup &&
      sconstUnitIs cu && fu.value == vU && t.block == 3 && t.args.isEmpty
    | _, _ => false
  let locN := entry0.locate
  if !(nb1Ok && nb2Ok && nb5Ok && nb6Ok && nb7Ok && nb9Ok &&
       wordCountOk P U wcU wcN &&
       Fe.Link2.downcastSatOk P U dsatU dsatN &&
       Fe.Link2.allocBytesOk P U allocU allocN && allocBytesPanic65Ok P U allocU allocN &&
       abiStoreWordOk P U stwU stwN && leadingBytesOk P U lbU lbN &&
       payloadLocateOk P U locU locN &&
       Fe.Link2.downcastUncheckedOk P U duncU1 duncN1 &&
       Fe.Link2.downcastUncheckedOk P U duncU2 duncN2 &&
       fromAbiTailOk P U fatU fatN) then none
  storedLenOk P U storedLenU storedLenN

/-! ## Section 6: Dynamic ABI return chain (`return_value<Sol, DynString>` + helpers) -/

/-- `core::abi::DynString::encoded_size` (`extract_value v0 2`). -/
def dynStringEncodedSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some b =>
    isTripleI256Struct U ty0 && simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSz, .int 256)], .extractConst (.var a0) 2⟩], .base (.ret [.var rSz]), some nb0 =>
      a0 == v0 && rSz == vSz && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.load pl _)⟩], .return (some r) =>
        v1 < b.values.size && hasCapFieldDS P b 0 2 && pl.base == .capabilityTarget 0 && projFieldIs pl.path 2 && r.value == v1
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `<core::abi::DynString as core::abi::AbiSize>::payload_size`. -/
def dynStringPayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some b =>
    isTripleI256Struct U ty0 && simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSz, .int 256)], .base (.call esU [.var a0])⟩], .base (.ret [.var rSz]), some nb0 =>
      a0 == v0 && rSz == vSz && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.call _ esN args effs)⟩], .return (some r) =>
        v1 < b.values.size && callArgsIs args effs [0] && r.value == v1 && dynStringEncodedSizeOk P U esU esN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::abi_field_size<core::abi::DynString>` (`br 1.i1`, `uaddo 32`). -/
def abiFieldSizeDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some f, some b =>
    isTripleI256Struct U ty0 && simpleBody P b 1 [0] && b.blocks.size == 4 &&
    match b1.body, b1.term with
    | [⟨[(vPs, .int 256)], .base (.call psU [.var a0])⟩], .base (.br (.imm 1 1) bidDyn _) =>
      a0 == v0 &&
      match f.block? bidDyn with
      | some bDyn =>
        match bDyn.body, bDyn.term with
        | [⟨[(vAdd, .int 256), (vOvf, .int 1)], .base (.ovf .uaddo (.imm 256 32) (.var aPs))⟩],
          .base (.br (.var aOvf) bidPan bidRet) =>
          aPs == vPs && aOvf == vOvf &&
          match f.block? bidPan, f.block? bidRet, b.blocks[0]?, b.blocks[1]? with
          | some bPan, some bRet, some nb0, some nb1 =>
            bDyn.phis.isEmpty && bPan.phis.isEmpty && bPan.body.isEmpty && vAdd != vOvf &&
            bPan.term == .revertWord (.imm 32 1313373041) (.imm 256 17) &&
            bRet.phis.isEmpty && bRet.body.isEmpty && bRet.term == .base (.ret [.var vAdd]) &&
            nb0.params.isEmpty && nb1.params.isEmpty &&
            (match nb0.statements.toList, nb0.terminator with
             | [⟨_, .define v1 (.call _ psN args effs)⟩,
                ⟨_, .define v2 (.forward f1)⟩,
                ⟨_, .define vDyn (.const cDyn)⟩],
               .branch cnd tT _ =>
               v1 < b.values.size && v2 < b.values.size && vDyn < b.values.size && vDyn != v2 &&
               callArgsIs args effs [0] && f1.value == v1 && sconstBool? cDyn == some true &&
               cnd.value == vDyn && tT.block == 1 && tT.args.isEmpty && dynStringPayloadSizeOk P U psU psN &&
               match nb1.statements.toList, nb1.terminator with
               | [⟨_, .define v32 (.const c32)⟩,
                  ⟨_, .define vRes (.binary (.add .checked) l r)⟩],
                 .return (some rr) =>
                 v32 < b.values.size && vRes < b.values.size && v32 != v2 && isU256Val P b v32 &&
                 sconstInt? P c32 == some 32 && l.value == v32 && r.value == v2 && rr.value == vRes
               | _, _ => false
             | _, _ => false)
          | _, _, _, _ => false
        | _, _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

/-- `core::abi::abi_single_root_size<core::abi::DynString>`. -/
def abiSingleRootSizeDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some b =>
    isTripleI256Struct U ty0 && simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSz, .int 256)], .base (.call afsU [.var a0])⟩], .base (.ret [.var rSz]), some nb0 =>
      a0 == v0 && rSz == vSz && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.call _ afsN args effs)⟩], .return (some r) =>
        v1 < b.values.size && callArgsIs args effs [0] && r.value == v1 && abiFieldSizeDynOk P U afsU afsN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::AbiFrame::len` (`extract_value v0 1`). -/
def abiFrameLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some b =>
    isPairI256Struct U ty0 && simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vLen, .int 256)], .extractConst (.var a0) 1⟩], .base (.ret [.var rLen]), some nb0 =>
      a0 == v0 && rLen == vLen && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.load pl _)⟩], .return (some r) =>
        v1 < b.values.size && hasCapFieldDS P b 0 1 && pl.base == .capabilityTarget 0 && projFieldIs pl.path 1 && r.value == v1
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::copy_raw(dst, src, len)` (`evm_mcopy` <-> `Builtin.Mcopy`). -/
def copyRawOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vDst, .int 256), (vSrc, .int 256), (vLen, .int 256)], b1), some b =>
    simpleBody P b 3 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[], .base (.evm .mcopy [.var aD, .var aS, .var aL])⟩], .base (.ret []), some nb0 =>
      vDst != vSrc && vDst != vLen && vSrc != vLen &&
      aD == vDst && aS == vSrc && aL == vLen && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vMc (.call _ mcN args effs)⟩], .return none =>
        vMc < b.values.size && callArgsIs args effs [0, 1, 2] &&
        match P.funcs[mcN]? with
        | some fn =>
          match fn.kind with
          | .intrinsic (.builtin .Mcopy) ps _ _ =>
            ps.size == 3 && isPtrTy P (unwrapViewTy P ps[0]!) &&
            isPtrTy P (unwrapViewTy P ps[1]!) && isIntTy P (unwrapViewTy P ps[2]!) 256 false
          | _ => false
        | none => false
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::copy(dst, src_slice)`. -/
def copySliceOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vDst, .int 256), (vSl, .objRef (.struct _))], b1), some b =>
    simpleBody P b 2 [1] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSrc, .int 256)], .base (.call ptrU [.var aSl0])⟩,
       ⟨[(vLen, .int 256)], .base (.call lenU [.var aSl1])⟩,
       ⟨[], .base (.call crU [.var aDst, .var aSrc, .var aLen])⟩],
      .base (.ret []), some nb0 =>
      vDst != vSl && vSrc != vSl && vSrc != vDst && vLen != vDst && vLen != vSrc &&
      aSl0 == vSl && aSl1 == vSl && aDst == vDst && aSrc == vSrc && aLen == vLen && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vP (.call _ ptrN aP eP)⟩,
         ⟨_, .define vL (.call _ lenN aL eL)⟩,
         ⟨_, .define vC (.call _ crN aC eC)⟩],
        .return none =>
        vP < b.values.size && vL < b.values.size && vC < b.values.size &&
        vP != 0 && vP != 1 && vL != 0 && vL != vP &&
        callArgsIs aP eP [1] && callArgsIs aL eL [1] && callArgsIs aC eC [0, vP, vL] &&
        memSliceFieldOk P U 0 ptrU ptrN && memSliceFieldOk P U 1 lenU lenN && copyRawOk P U crU crN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::AbiFrame::copy_from(frame, off, src_slice)`. -/
def abiFrameCopyFromOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vFrm, frmTy), (vOff, .int 256), (vSl, .objRef (.struct _))], b1), some b =>
    isPairI256Struct U frmTy && simpleBody P b 3 [0, 2] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vLen, .int 256)], .base (.call lenU [.var aSl0])⟩,
       ⟨[(vSub, subTy)], .base (.call sliceU [.var aFrm, .var aOff, .var aLen])⟩,
       ⟨[(vDst, .int 256)], .extractConst (.var aSub) 0⟩,
       ⟨[], .base (.call copyU [.var aDst, .var aSl1])⟩],
      .base (.ret []), some nb0 =>
      isPairI256Struct U subTy &&
      vFrm != vOff && vFrm != vSl && vOff != vSl && vLen != vFrm && vLen != vOff && vLen != vSl &&
      vSub != vSl && vDst != vSl &&
      aSl0 == vSl && aFrm == vFrm && aOff == vOff && aLen == vLen &&
      aSub == vSub && aDst == vDst && aSl1 == vSl && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vL (.call _ lenN aL eL)⟩,
         ⟨_, .define vL256 (.scalarCast sc dstTy)⟩,
         ⟨_, .define vSubN (.call _ sliceN aS eS)⟩,
         ⟨_, .define vSubF (.forward fSub)⟩,
         ⟨_, .define vDstN (.projectValue pv pth)⟩,
         ⟨_, .define vC (.call _ copyN aC eC)⟩],
        .return none =>
        vL < b.values.size && vL256 < b.values.size && vSubN < b.values.size &&
        vSubF < b.values.size && vDstN < b.values.size && vC < b.values.size &&
        vL != 0 && vL != 1 && vL != 2 && vL256 != 0 && vL256 != 1 && vL256 != 2 &&
        vSubN != 2 && vSubF != 2 && vDstN != 2 && isAnyIntVal P b vL && isIntTy P dstTy 256 false &&
        callArgsIs aL eL [2] && sc.value == vL && callArgsIs aS eS [0, 1, vL256] &&
        fSub.value == vSubN && pv.value == vSubF && projFieldIs pth 0 && callArgsIs aC eC [vDstN, 2] &&
        memSliceFieldOk P U 1 lenU lenN && abiFrameSliceOk P U sliceU sliceN && copySliceOk P U copyU copyN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `<core::abi::DynString as core::abi::Encode<std::abi::sol::Sol>>::encode(str, frame)`. -/
def dynStringEncodeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(vStr, strTy), (vFrm, frmTy)], some b0 =>
      isTripleI256Struct U strTy && isPairI256Struct U frmTy &&
      simpleBody P b 2 [0, 1] && b.blocks.size == 1 &&
      match b0.body, b0.term with
      | [⟨[(vObj, .objRef slTy)], .objAlloc slTy'⟩], .base (.jump bid1) =>
        b0.phis.isEmpty && vStr != vFrm && vObj != vStr && vObj != vFrm && isPairI256Struct U slTy && slTy' == slTy &&
        match f.block? bid1 with
        | some b1 =>
          match b1.body, b1.term with
          | [], .base (.jump bid3) =>
            match f.block? bid3 with
            | some b3 =>
              match b3.body, b3.term with
              | [⟨[(vPtr, .int 256)], .extractConst (.var aStr0) 0⟩,
                 ⟨[(vEnc, .int 256)], .extractConst (.var aStr2) 2⟩,
                 ⟨[(vUsz, .int 256)], .base (.call wtuU [.var aEnc])⟩],
                .base (.jump bid5) =>
                b1.phis.isEmpty && b3.phis.isEmpty && vPtr != vStr && vPtr != vObj && vPtr != vFrm && vEnc != vPtr && vEnc != vObj && vEnc != vFrm && vUsz != vObj && vUsz != vPtr && vUsz != vFrm && aStr0 == vStr && aStr2 == vStr && aEnc == vEnc &&
                match f.block? bid5 with
                | some b5 =>
                  match b5.body, b5.term with
                  | [⟨[(vSl, slTy2)], .aggMake slTy3 [.op (.var aPtr), .op (.var aUsz)]⟩,
                     ⟨[], .objStore slTy4 (.var aObj) (.var aSl)⟩],
                    .base (.jump bid4) =>
                    slTy2 == slTy && slTy3 == slTy && slTy4 == slTy &&
                    b5.phis.isEmpty && vSl != vObj && vSl != vFrm && aPtr == vPtr && aUsz == vUsz && aObj == vObj && aSl == vSl &&
                    match f.block? bid4 with
                    | some b4 =>
                      match b4.body, b4.term with
                      | [], .base (.jump bid2) =>
                        match f.block? bid2 with
                        | some b2 =>
                          match b2.body, b2.term with
                          | [⟨[], .base (.call cfU [.var aFrm, .imm 256 0, .var aObj2])⟩],
                            .base (.jump bid7) =>
                            b4.phis.isEmpty && b2.phis.isEmpty && aFrm == vFrm && aObj2 == vObj && reachesEmptyRet f 5 bid7 &&
                            match b.blocks[0]? with
                            | some nb0 =>
                              nb0.params.isEmpty &&
                              match nb0.statements.toList, nb0.terminator with
                              | [⟨_, .define vZ (.const cZ)⟩,
                                 ⟨_, .define vSp (.call _ spN aSp eSp)⟩,
                                 ⟨_, .define vMv (.makeView plV .read)⟩,
                                 ⟨_, .define vCf (.call _ cfN aCf eCf)⟩,
                                 ⟨_, .end acc⟩],
                                .return none =>
                                vZ < b.values.size && vSp < b.values.size && vMv < b.values.size && vCf < b.values.size &&
                                vZ != 0 && vZ != 1 && vSp != 1 && vSp != vZ && vMv != 1 && vMv != vZ && vMv != vSp &&
                                sconstInt? P cZ == some 0 && callArgsIs aSp eSp [0] &&
                                hasCapTargetDS P b vSp && plV.base == .capabilityTarget vSp && plV.path.isEmpty &&
                                callArgsIs aCf eCf [1, vZ, vMv] && acc == vSp &&
                                dynStringEncodedSpanNOk P spN &&
                                abiFrameCopyFromOk P U cfU cfN &&
                                -- Also verify wordToUsizeU
                                idWordUOk U wtuU
                              | _, _ => false
                            | none => false
                          | _, _ => false
                        | none => false
                      | _, _ => false
                    | none => false
                  | _, _ => false
                | none => false
              | _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- `core::abi::encode_field<std::abi::sol::Sol, core::abi::DynString>` (live `br 1.i1` dynamic path). -/
def encodeFieldDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vStr, strTy), (vFrm, frmTy), (vOff, .int 256), (vTail, tailTy)], b1), some f, some b =>
    isTripleI256Struct U strTy && isPairI256Struct U frmTy && isPairI256Struct U tailTy &&
    b.entry == 0 && b.paramCount == 4 && b.blocks.size == 4 && b.roots.size == 3 &&
    b.inputs.size == 4 && simpleNoFlags b &&
    (match b.inputs.toList, b.roots.toList with
     | [i0, i1, i2, i3], [r0, r1, r2] =>
       (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
       (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .value 1 &&
       (match i2.input with | .param 2 _ false => true | _ => false) && i2.target == .value 2 &&
       (match i3.input with | .param 3 _ false => true | _ => false) && i3.target == .root 0 &&
       isRootSlot r0 && isRootSlot r1 && isRootSlot r2 &&
       P.types[r0.ty]?.isSome && !capTy P r0.ty &&
       (match b.values[0]?, b.values[1]?, b.values[2]? with
        | some vi0, some vi1, some vi2 =>
          P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
          P.types[vi1.ty]?.isSome && capTy P vi1.ty &&
          P.types[vi2.ty]?.isSome && !capTy P vi2.ty
        | _, _, _ => false)
     | _, _ => false) &&
    match b1.body, b1.term with
    | [], .base (.br (.imm 1 1) bidDyn _) =>
      match f.block? bidDyn with
      | some bDyn =>
        bDyn.phis.isEmpty &&
        match bDyn.body, bDyn.term with
        | [⟨[(vPs, .int 256)], .base (.call psU [.var aStr])⟩,
           ⟨[(vFL, .int 256)], .base (.call lenU1 [.var aFrm])⟩,
           ⟨[(vTL, .int 256)], .base (.call lenU2 [.var aTail])⟩,
           ⟨[(vRel, .int 256)], .base (.bin .sub (.var aFL) (.var aTL))⟩,
           ⟨[], .base (.call stwU [.var aFrm2, .var aOff, .var aRel])⟩,
           ⟨[(vSub, subTy)], .base (.call sliceU [.var aTail2, .imm 256 0, .var aPs])⟩,
           ⟨[], .base (.call encU [.var aStr2, .var aSub])⟩,
           ⟨[(vNext, nextTy)], .base (.call tailU [.var aTail3, .var aPs2])⟩],
          .base (.ret [.var rNext]) =>
          vStr != vFrm && vStr != vOff && vStr != vTail && vFrm != vOff && vFrm != vTail && vOff != vTail &&
          vPs != vStr && vPs != vFrm && vPs != vOff && vPs != vTail &&
          vFL != vStr && vFL != vFrm && vFL != vOff && vFL != vTail && vFL != vPs &&
          vTL != vStr && vTL != vFrm && vTL != vOff && vTL != vTail && vTL != vPs && vTL != vFL &&
          vRel != vStr && vRel != vFrm && vRel != vOff && vRel != vTail && vRel != vPs &&
          vSub != vStr && vSub != vTail && vSub != vPs &&
          aStr == vStr && aFrm == vFrm && aTail == vTail && lenU1 == lenU2 &&
          aFL == vFL && aTL == vTL && aFrm2 == vFrm && aOff == vOff && aRel == vRel &&
          isPairI256Struct U subTy && aTail2 == vTail && aPs == vPs &&
          aStr2 == vStr && aSub == vSub && isPairI256Struct U nextTy &&
          aTail3 == vTail && aPs2 == vPs && rNext == vNext &&
          match b.blocks[0]?, b.blocks[1]? with
          | some nb0, some nb1 =>
            (match nb0.statements.toList, nb0.terminator with
             | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd tT _ =>
               nb0.params.isEmpty && nb1.params.isEmpty &&
               vDyn < b.values.size && vDyn != 0 && vDyn != 1 && vDyn != 2 &&
               sconstBool? cDyn == some true && cnd.value == vDyn && tT.block == 1 && tT.args.isEmpty
             | _, _ => false) &&
            (match nb1.statements.toList, nb1.terminator with
             | [⟨_, .define vPsN (.call _ psN aPsN ePsN)⟩,
                ⟨_, .define vPsF (.forward fPs)⟩,
                ⟨_, .define vFLN (.call _ lenN1 aL1 eL1)⟩,
                ⟨_, .define vMT1 (.makeView plT1 .read)⟩,
                ⟨_, .define vTLN (.call _ lenN2 aL2 eL2)⟩,
                ⟨_, .define vRelN (.binary (.sub .wrapping) lSub rSub)⟩,
                ⟨_, .define vStwN (.call _ stwN aSw eSw)⟩,
                ⟨_, .define vZ (.const cZ)⟩,
                ⟨_, .define vMT2 (.makeView plT2 .read)⟩,
                ⟨_, .define vSubN (.call _ sliceN aSl eSl)⟩,
                ⟨_, .store plR1 svSub⟩,
                ⟨_, .define vMR1 (.makeView plR1' .read)⟩,
                ⟨_, .define vEncN (.call _ encN aEnc eEnc)⟩,
                ⟨_, .define vMT3 (.makeView plT3 .read)⟩,
                ⟨_, .define vNextN (.call _ tailN aTl eTl)⟩],
               .return (some rr) =>
               vPsN < b.values.size && vPsF < b.values.size && vFLN < b.values.size &&
               vMT1 < b.values.size && vTLN < b.values.size && vRelN < b.values.size &&
               vStwN < b.values.size && vZ < b.values.size && vMT2 < b.values.size &&
               vSubN < b.values.size && vMR1 < b.values.size && vEncN < b.values.size &&
               vMT3 < b.values.size && vNextN < b.values.size &&
               isU256Val P b vFLN &&
               vPsN != 0 && vPsN != 1 && vPsN != 2 &&
               vPsF != 0 && vPsF != 1 && vPsF != 2 &&
               vFLN != 0 && vFLN != 1 && vFLN != 2 && vFLN != vPsF &&
               vMT1 != 0 && vMT1 != 1 && vMT1 != 2 && vMT1 != vPsF && vMT1 != vFLN &&
               vTLN != 0 && vTLN != 1 && vTLN != 2 && vTLN != vPsF && vTLN != vFLN &&
               vRelN != 0 && vRelN != 1 && vRelN != 2 && vRelN != vPsF &&
               vStwN != 0 && vStwN != vPsF && vZ != 0 && vZ != vPsF &&
               vMT2 != 0 && vMT2 != vPsF && vMT2 != vZ &&
               vSubN != 0 && vSubN != vPsF && vMR1 != 0 && vMR1 != vPsF &&
               vEncN != vPsF && vMT3 != vPsF &&
               callArgsIs aPsN ePsN [0] && fPs.value == vPsN && callArgsIs aL1 eL1 [1] &&
               plT1.base == .root 0 && plT1.path.isEmpty && callArgsIs aL2 eL2 [vMT1] &&
               lSub.value == vFLN && rSub.value == vTLN && callArgsIs aSw eSw [1, 2, vRelN] &&
               sconstInt? P cZ == some 0 && plT2.base == .root 0 && plT2.path.isEmpty &&
               callArgsIs aSl eSl [vMT2, vZ, vPsF] && plR1.base == .root 1 && plR1.path.isEmpty &&
               svSub.value == vSubN && plR1'.base == .root 1 && plR1'.path.isEmpty &&
               callArgsIs aEnc eEnc [0, vMR1] && plT3.base == .root 0 && plT3.path.isEmpty &&
               callArgsIs aTl eTl [vMT3, vPsF] && rr.value == vNextN &&
               dynStringPayloadSizeOk P U psU psN &&
               abiFrameLenOk P U lenU1 lenN1 && lenN1 == lenN2 &&
               abiFrameStoreWordOk P U stwU stwN &&
               abiFrameSliceOk P U sliceU sliceN &&
               dynStringEncodeOk P U encU encN &&
               abiFrameTailOk P U tailU tailN
             | _, _ => false)
          | _, _ => false
        | _, _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

/-- Check `core::abi::abi_single_root_head_size<core::abi::DynString>` returns constant `32` in N. -/
def abiSingleRootHeadSize32NOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 0 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some nb0 =>
      nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define v1 (.const c32)⟩], .return (some r) =>
        v1 < b.values.size && sconstInt? P c32 == some 32 && r.value == v1
      | [⟨_, .define v1 (.call _ hN args effs)⟩], .return (some r) =>
        v1 < b.values.size && args.isEmpty && effs.isEmpty && r.value == v1 &&
        match bodyOf P hN with
        | some b2 =>
          simpleBody P b2 0 &&
          match b2.blocks[0]?, b2.blocks[1]? with
          | some nb20, some nb21 =>
            nb20.params.isEmpty && nb21.params.isEmpty &&
            match nb20.statements.toList, nb20.terminator, nb21.statements.toList, nb21.terminator with
            | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd tT _,
              [⟨_, .define v32 (.const c32)⟩], .return (some r2) =>
              vDyn < b2.values.size && v32 < b2.values.size &&
              sconstBool? cDyn == some true && cnd.value == vDyn && tT.block == 1 && tT.args.isEmpty &&
              sconstInt? P c32 == some 32 && r2.value == v32
            | _, _, _, _ => false
          | _, _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- `core::abi::encode_single_root_alloc<std::abi::sol::Sol, core::abi::DynString>`. -/
def encodeSingleRootAllocDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vStr, strTy)], b1), some b =>
    isTripleI256Struct U strTy &&
    (match P.funcs[gN]? with | some fn => (match fn.kind with | .body _ _ false _ _ => true | _ => false) | none => false) &&
    b.entry == 0 && b.paramCount == 1 && b.roots.size == 3 && b.inputs.size == 1 &&
    b.blocks.size == 1 && simpleNoFlags b &&
    (match b.inputs.toList, b.roots.toList with
     | [i0], [r0, r1, r2] =>
       (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .root 0 &&
       isRootSlot r0 && isRootSlot r1 && isRootSlot r2 &&
       P.types[r0.ty]?.isSome && !capTy P r0.ty
     | _, _ => false) &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSz, .int 256)], .base (.call srsU [.var aStr0])⟩,
       ⟨[(vAl, .int 256)], .base (.call alenU [.var aSz0])⟩,
       ⟨[(vBuf, bufTy)], .base (.call mbNewU [.var aAl])⟩,
       ⟨[(vPtr, .int 256)], .base (.call mbPtrU [.var aBuf0])⟩,
       ⟨[(vFrm, frmTy)], .base (.call frpU [.var aPtr, .var aSz1])⟩,
       ⟨[(vTail, tailTy)], .base (.call tailU [.var aFrm0, .imm 256 32])⟩,
       ⟨[(vDisc, _)], .base (.call efU [.var aStr1, .var aFrm1, .imm 256 0, .var aTail])⟩],
      .base (.ret [.var rBuf]),
      some nb0 =>
      isTripleI256Struct U bufTy && isPairI256Struct U frmTy && isPairI256Struct U tailTy &&
      vSz != vStr && vAl != vStr && vAl != vSz &&
      vBuf != vStr && vBuf != vSz && vPtr != vStr && vPtr != vSz && vPtr != vBuf &&
      vFrm != vStr && vFrm != vBuf && vTail != vStr && vTail != vBuf && vTail != vFrm &&
      vDisc != vBuf &&
      aStr0 == vStr && aSz0 == vSz && aAl == vAl && aBuf0 == vBuf && aPtr == vPtr && aSz1 == vSz &&
      aFrm0 == vFrm && aStr1 == vStr && aFrm1 == vFrm && aTail == vTail && rBuf == vBuf &&
      allocationLenUOk U alenU && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vM0 (.makeView plR0 .read)⟩,
         ⟨_, .define vSzN (.call _ srsN aSrs eSrs)⟩,
         ⟨_, .define vSzF (.forward fSz)⟩,
         ⟨_, .define vAlN (.call _ alenN aAlN eAlN)⟩,
         ⟨_, .define vBN (.call _ mbNewN aBN eBN)⟩,
         ⟨_, .define vBF (.forward fB)⟩,
         ⟨_, .store plR1 svB⟩,
         ⟨sidD1, .drop (.value vd1)⟩,
         ⟨_, .define vM1 (.makeView plR1' .read)⟩,
         ⟨_, .define vPN (.call _ mbPtrN aPN ePN)⟩,
         ⟨_, .define vFN (.call _ frpN aFN eFN)⟩,
         ⟨_, .define vFF (.forward fF)⟩,
         ⟨_, .store plR2 svF⟩,
         ⟨_, .define vZ (.const cZ)⟩,
         ⟨_, .define vHs (.call _ hsN aHs eHs)⟩,
         ⟨_, .define vM2 (.makeView plR2' .read)⟩,
         ⟨_, .define vTlN (.call _ tailN aTl eTl)⟩,
         ⟨_, .define vM0' (.makeView plR0' .read)⟩,
         ⟨_, .define vM2' (.makeView plR2'' .read)⟩,
         ⟨_, .define vEfN (.call _ efN aEf eEf)⟩,
         ⟨sidD2, .drop (.place plDrop)⟩,
         ⟨_, .define vRet (.load plRet _)⟩],
        .return (some rr) =>
        vM0 < b.values.size && vSzN < b.values.size && vSzF < b.values.size &&
        vAlN < b.values.size && vBN < b.values.size && vBF < b.values.size &&
        vM1 < b.values.size && vPN < b.values.size && vFN < b.values.size &&
        vFF < b.values.size && vZ < b.values.size && vHs < b.values.size &&
        vM2 < b.values.size && vTlN < b.values.size && vM0' < b.values.size &&
        vM2' < b.values.size && vEfN < b.values.size && vRet < b.values.size &&
        vAlN != vSzF && vBN != vSzF && vBF != vSzF && vM1 != vSzF && vPN != vSzF &&
        vHs != vZ && vM2 != vZ && vM2 != vHs && vTlN != vZ &&
        vM0' != vZ && vM0' != vTlN && vM2' != vZ && vM2' != vTlN && vM2' != vM0' &&
        vBF != vBN && vd1 == vBN &&
        plDrop.base == .root 0 && plDrop.path.isEmpty &&
        (isNoopDrop b sidD2 ||
          (dropSingleOkDS b sidD2 &&
            match P.types[plDrop.ty]? with
            | some ti => ti.dynString && ti.dropGlue &&
              match ti.dropImpl with
              | some gDrop => dynStringDropImplNOk P gDrop plDrop.ty
              | none => false
            | none => false)) &&
        plR0.base == .root 0 && plR0.path.isEmpty && callArgsIs aSrs eSrs [vM0] &&
        fSz.value == vSzN && callArgsIs aAlN eAlN [vSzF] && callArgsIs aBN eBN [vAlN] &&
        fB.value == vBN && plR1.base == .root 1 && plR1.path.isEmpty && svB.value == vBF &&
        isNoopDrop b sidD1 && plR1'.base == .root 1 && plR1'.path.isEmpty &&
        callArgsIs aPN ePN [vM1] && callArgsIs aFN eFN [vPN, vSzF] && fF.value == vFN &&
        plR2.base == .root 2 && plR2.path.isEmpty && svF.value == vFF &&
        sconstInt? P cZ == some 0 && aHs.isEmpty && eHs.isEmpty &&
        plR2'.base == .root 2 && plR2'.path.isEmpty && callArgsIs aTl eTl [vM2, vHs] &&
        plR0'.base == .root 0 && plR0'.path.isEmpty && plR2''.base == .root 2 && plR2''.path.isEmpty &&
        callArgsIs aEf eEf [vM0', vM2', vZ, vTlN] && plRet.base == .root 1 && plRet.path.isEmpty &&
        rr.value == vRet &&
        abiSingleRootSizeDynOk P U srsU srsN &&
        allocationLenNOk P alenN &&
        memBufferNewOk P U mbNewU mbNewN && memBufferNewPanic65Ok P U mbNewU mbNewN &&
        memBufferPtrOk P U mbPtrU mbPtrN &&
        abiFrameFromRawPartsOk P U frpU frpN &&
        abiSingleRootHeadSize32NOk P hsN &&
        abiFrameTailOk P U tailU tailN &&
        encodeFieldDynOk P U efU efN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::encode_return_alloc<std::abi::sol::Sol, core::abi::DynString>` (live `br 0.i1` else path). -/
def encodeReturnAllocDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(v0, ty0)], b1), some f, some b =>
    isTripleI256Struct U ty0 && simpleBody P b 1 && b.blocks.size == 4 &&
    match b1.body, b1.term with
    | [], .base (.br (.imm 1 0) _ bidElse) =>
      match f.block? bidElse with
      | some bElse =>
        bElse.phis.isEmpty && bElse.body.isEmpty &&
        match bElse.term with
        | .base (.jump bidWork) =>
          match f.block? bidWork with
          | some bWork =>
            bWork.phis.isEmpty &&
            match bWork.body, bWork.term with
            | [⟨[(vBuf, bufTy)], .base (.call sraU [.var a0])⟩], .base (.ret [.var rBuf]) =>
              isTripleI256Struct U bufTy && a0 == v0 && rBuf == vBuf &&
              match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
              | some nb0, some nb2, some nb3 =>
                nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                (match nb0.statements.toList, nb0.terminator with
                 | [⟨_, .define vPL (.const cPL)⟩], .branch cnd _ eT =>
                   vPL < b.values.size && vPL != 0 &&
                   sconstBool? cPL == some false && cnd.value == vPL && eT.block == 2 && eT.args.isEmpty
                 | _, _ => false) &&
                (match nb2.statements.toList, nb2.terminator with
                 | [⟨_, .define vU0 (.const (.value .unit))⟩, ⟨_, .define vU1 (.forward opU)⟩], .goto t =>
                   vU0 < b.values.size && vU1 < b.values.size && vU0 != 0 && vU1 != 0 &&
                   opU.value == vU0 && t.block == 3 && t.args.isEmpty
                 | _, _ => false) &&
                (match nb3.statements.toList, nb3.terminator with
                 | [⟨_, .define vf (.forward f0)⟩,
                    ⟨_, .define vRes (.call _ sraN args effs)⟩,
                    ⟨sidD1, .drop (.value vd1)⟩,
                    ⟨sidD2, .drop (.value vd2)⟩],
                   .return (some rr) =>
                   vf < b.values.size && vRes < b.values.size &&
                   vf != 0 && vRes != 0 && vRes != vf &&
                   (vd1 == 0 || vd1 == vf) && (vd2 == 0 || vd2 == vf) &&
                   f0.value == 0 && callArgsIs args effs [vf] &&
                   isNoopDrop b sidD1 && isNoopDrop b sidD2 && rr.value == vRes &&
                   encodeSingleRootAllocDynOk P U sraU sraN
                 | _, _ => false)
              | _, _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

/-- `<std::evm::effects::Evm as std::evm::effects::RawOps>::return_data(slice)`. -/
def returnDataOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vSl, .objRef (.struct _))], b1), some b =>
    simpleBody P b 2 [0, 1] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vPtr, .int 256)], .base (.call ptrU [.var aSl0])⟩,
       ⟨[(vLen, .int 256)], .base (.call lenU [.var aSl1])⟩],
      .base (.evmReturn (.var aPtr) (.var aLen)),
      some nb0 =>
      vPtr != vSl && vLen != vPtr &&
      aSl0 == vSl && aSl1 == vSl && aPtr == vPtr && aLen == vLen && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vP (.call _ ptrN aP eP)⟩,
         ⟨_, .define vL (.call _ lenN aL eL)⟩,
         ⟨_, .define vL256 (.scalarCast sc dstTy)⟩,
         ⟨_, .define vRd (.call _ rdN aR eR)⟩],
        .unreachable =>
        vP < b.values.size && vL < b.values.size && vL256 < b.values.size && vRd < b.values.size &&
        vP != 1 && vL != vP && vL256 != vP && isAnyIntVal P b vL && isIntTy P dstTy 256 false &&
        callArgsIs aP eP [1] && callArgsIs aL eL [1] && sc.value == vL &&
        callArgsIs aR eR [vP, vL256] &&
        (match P.funcs[rdN]? with
         | some fn =>
           match fn.kind with
           | .intrinsic (.builtin .ReturnData) ps _ _ =>
             ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false
           | _ => false
         | none => false) &&
        memSliceFieldOk P U 0 ptrU ptrN && memSliceFieldOk P U 1 lenU lenN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `<std::evm::effects::Evm as core::contracts::ContractHost>::return_bytes(slice)`. -/
def returnBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vSl, .objRef (.struct _))], b1), some b =>
    simpleBody P b 2 [0, 1] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[], .base (.call rdU [.var aSl])⟩], .base .unreachable, some nb0 =>
      aSl == vSl && nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define vRd (.call _ rdN args effs)⟩], .unreachable => vRd < b.values.size &&
        callArgsIs args effs [0, 1] && returnDataOk P U rdU rdN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- Check that a list of `Nat`s has no duplicates. -/
def noDupsNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupsNat xs

/-- Checked specification of `<Evm as ContractHost>::return_value<Sol, DynString>`. -/
structure DynStringReturnSpec where
  encodeReturnAllocU : String
  encodeReturnAllocN : FuncId
  returnBytesU : String
  returnBytesN : FuncId
  deriving Repr, BEq

/-- `<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, core::abi::DynString>`
    (live `br 0.i1` dynamic path -> `encode_return_alloc` -> `MemBuffer::span#ref` -> `return_bytes`). -/
def returnValueDynOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) :
    Option DynStringReturnSpec := do
  let f ← U.func? gU
  let b ← bodyOf P gN
  let [(vStr, strTy)] := f.params | none
  if !(isTripleI256Struct U strTy) then none
  if !(b.entry == 0 && b.paramCount == 2 && b.blocks.size ≥ 3 && b.inputs.size == 2 &&
       b.roots.size ≥ 1 && simpleNoFlags b && b.values.size ≥ 1) then none
  let inOk := match b.inputs.toList, b.roots.toList, b.values[0]? with
    | [i0, i1], r0 :: restRoots, some vi0 =>
      (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
      (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .root 0 &&
      P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
      isRootSlot r0 && P.types[r0.ty]?.isSome && !capTy P r0.ty &&
      restRoots.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false)
    | _, _, _ => false
  if !inOk then none
  let b0 ← f.blocks.head?
  let (sliceObjs, bid1) ← match b0.phis, b0.term with
    | [], .base (.jump bid) =>
      if b0.body.all (fun s => match s.dsts, s.inst with
          | [(v, .objRef ty)], .objAlloc ty2 => ty2 == ty && isPairI256Struct U ty && v != vStr
          | _, _ => false) then
        let vs := b0.body.flatMap (fun s => s.dsts.map (·.1))
        if noDupsNat vs then some (vs, bid) else none
      else none
    | _, _ => none
  let b1 ← f.block? bid1
  let bidDyn ← match b1.phis, b1.body, b1.term with | [], [], .base (.br (.imm 1 0) _ bidE) => some bidE | _, _, _ => none
  let bDyn ← f.block? bidDyn
  let (vBuf, eraU, bidSpan) ← match bDyn.phis, bDyn.body, bDyn.term with
    | [], [⟨[(vB, bufTy)], .base (.call eU [.var aStr])⟩], .base (.jump bSp) =>
      if isTripleI256Struct U bufTy && aStr == vStr && !sliceObjs.contains vB then some (vB, eU, bSp) else none
    | _, _, _ => none
  let bSpan ← f.block? bidSpan
  let (vPtr, vLen, bidStore) ← match bSpan.phis, bSpan.body, bSpan.term with
    | [], [⟨[(vP, .int 256)], .extractConst (.var aB0) 0⟩,
       ⟨[(vL, .int 256)], .extractConst (.var aB1) 1⟩],
      .base (.jump bSt) =>
      if aB0 == vBuf && aB1 == vBuf && vP != vBuf && vL != vP && !sliceObjs.contains vP && !sliceObjs.contains vL then some (vP, vL, bSt) else none
    | _, _, _ => none
  let bStore ← f.block? bidStore
  let (vObjUsed, bidAfter) ← match bStore.phis, bStore.body, bStore.term with
    | [], [⟨[(vSl, slTy)], .aggMake slTy' [.op (.var aP), .op (.var aL)]⟩,
       ⟨[], .objStore slTy'' (.var aObj) (.var aSl)⟩],
      .base (.jump bA) =>
      if isPairI256Struct U slTy && slTy' == slTy && slTy'' == slTy &&
         aP == vPtr && aL == vLen && aSl == vSl && sliceObjs.contains aObj && vSl != aObj then
        some (aObj, bA)
      else none
    | _, _, _ => none
  let bAfter ← f.block? bidAfter
  let bidRet ← match bAfter.phis, bAfter.body, bAfter.term with | [], [], .base (.jump bR) => some bR | _, _, _ => none
  let bRet ← f.block? bidRet
  let rbU ← match bRet.phis, bRet.body, bRet.term with
    | [], [⟨[], .base (.call rU [.var aObj])⟩], .base .unreachable =>
      if aObj == vObjUsed then some rU else none
    | _, _, _ => none
  -- Check N side (`B0`: `!IS_DYNAMIC` -> `elseTarget = B2`; `B2`: `encode_return_alloc`, `MemBuffer::span#ref`, `return_bytes`)
  let nb0 ← b.blocks[0]?
  if !nb0.params.isEmpty then none
  let bidN2 ← match nb0.statements.toList, nb0.terminator with
    | [⟨_, .define vD (.const cD)⟩, ⟨_, .define vNot (.unary .not uD)⟩], .branch cnd _ eT =>
      if vD < b.values.size && vNot < b.values.size && vD != 0 && vNot != 0 &&
         sconstBool? cD == some true && uD.value == vD && cnd.value == vNot && eT.args.isEmpty then some eT.block else none
    | _, _ => none
  let nb2 ← b.blocks[bidN2]?
  if !nb2.params.isEmpty then none
  let (eraN, rbN) ← match nb2.statements.toList, nb2.terminator with
    | [⟨_, .define vLd (.load pl0 _)⟩,
       ⟨_, .define vF1 (.forward fLd)⟩,
       ⟨_, .define vB (.call _ eN aE eE)⟩,
       ⟨_, .define vF2 (.forward fB)⟩,
       ⟨_, .store plBuf svB⟩,
       ⟨sidD1, .drop (.value vd1)⟩,
       ⟨sidD2, .drop (.value vd2)⟩,
       ⟨_, .define vMB (.makeView plBuf' .read)⟩,
       ⟨_, .define vSp (.call _ spN aSp eSp)⟩,
       ⟨_, .define vEvm (.makeView plEvm .read)⟩,
       ⟨_, .define vMSp (.makeView plSp .read)⟩,
       ⟨_, .define vR (.call _ rN aR eR)⟩,
       ⟨_, .end acc⟩],
      .unreachable =>
      if vLd < b.values.size && vF1 < b.values.size && vB < b.values.size && vF2 < b.values.size &&
         vMB < b.values.size && vSp < b.values.size && vEvm < b.values.size && vMSp < b.values.size &&
         vR < b.values.size &&
         vLd != 0 && vF1 != 0 && vB != 0 && vF2 != 0 && vMB != 0 && vSp != 0 && vEvm != vSp && vMSp != vEvm &&
         vB != vF1 && vF2 != vB && vF2 != vF1 &&
         (vd1 == vB || vd1 == vF1) && (vd2 == vB || vd2 == vF1) &&
         hasCapTargetDS P b vSp &&
         (match plBuf.base with | .root k => k < b.roots.size && k != 0 | _ => false) &&
         pl0.base == .root 0 && pl0.path.isEmpty && fLd.value == vLd &&
         callArgsIs aE eE [vF1] && fB.value == vB && plBuf.base == plBuf'.base &&
         plBuf.path.isEmpty && plBuf'.path.isEmpty && svB.value == vF2 &&
         isNoopDrop b sidD1 && isNoopDrop b sidD2 &&
         memBufferSpanRefOk P spN && callArgsIs aSp eSp [vMB] &&
         plEvm.base == .capabilityTarget 0 && plEvm.path.isEmpty &&
         plSp.base == .capabilityTarget vSp && plSp.path.isEmpty &&
         callArgsIs aR eR [vEvm, vMSp] && acc == vSp then
        some (eN, rN)
      else none
    | _, _ => none
  if !(encodeReturnAllocDynOk P U eraU eraN && returnBytesOk P U rbU rbN) then none
  some { encodeReturnAllocU := eraU, encodeReturnAllocN := eraN,
         returnBytesU := rbU, returnBytesN := rbN }

/-! ## Section 7: Mutable `objectRef` helpers (`SolWord::set`, `SolSlot::write`, `MemBuffer::set_len`) & `recv_Name`/`recv_Symbol` -/

/-- `std::evm::sol_slot::SolWord::set<u8>` (mutable `objref<@layout_2>` field 0 update). -/
def solWordSetOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(vObj, .objRef wTy), (vOff, .int 256), (vVal, .int bits)], b1), some b =>
    isSingleI256Struct U wTy && bits ≤ 256 && simpleBody P b 3 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSh, .int 256)], .base (.call _ [.var aOff, .imm 256 bits1])⟩,
       ⟨[(vFm, .int 256)], .base (.call _ [.imm 256 bits2])⟩,
       ⟨[(vMask, .int 256)], .base (.bin .shl (.var aSh1) (.var aFm))⟩,
       ⟨[(vP0, .objRef (.int 256))], .objProj wTy1 (.var aObj0) [.imm 256 0]⟩,
       ⟨[(vCur, .int 256)], .objLoad (.int 256) (.var aP0)⟩,
       ⟨[(vNotM, .int 256)], .base (.not (.var aMask1))⟩,
       ⟨[(vClr, .int 256)], .base (.bin .and (.var aCur) (.var aNotM))⟩,
       ⟨[(vPk, .int 256)], .base (.call _ [.var aVal])⟩,
       ⟨[(vShV, .int 256)], .base (.bin .shl (.var aSh2) (.var aPk))⟩,
       ⟨[(vMaskedV, .int 256)], .base (.bin .and (.var aShV) (.var aMask2))⟩,
       ⟨[(vNew, .int 256)], .base (.bin .or (.var aClr) (.var aMaskedV))⟩,
       ⟨[(vP1, .objRef (.int 256))], .objProj wTy2 (.var aObj1) [.imm 256 0]⟩,
       ⟨[], .objStore (.int 256) (.var aP1) (.var aNew)⟩],
      .base (.ret []),
      some nb0 =>
      bits1 == bits && bits2 == bits && wTy1 == wTy && wTy2 == wTy &&
      aOff == vOff && aSh1 == vSh && aFm == vFm && aObj0 == vObj && aP0 == vP0 &&
      aMask1 == vMask && aCur == vCur && aNotM == vNotM && aVal == vVal &&
      aSh2 == vSh && aPk == vPk && aShV == vShV && aMask2 == vMask &&
      aClr == vClr && aMaskedV == vMaskedV && aObj1 == vObj && aP1 == vP1 && aNew == vNew &&
      nb0.params.isEmpty &&
      match nb0.statements.toList, nb0.terminator with
      | [⟨_, .define _ (.const cb1)⟩,
         ⟨_, .define _ (.call _ _ _ _)⟩,
         ⟨_, .define _ (.forward _)⟩,
         ⟨_, .define _ (.const cb2)⟩,
         ⟨_, .define _ (.call _ _ _ _)⟩,
         ⟨_, .define _ (.binary .shl _ _)⟩,
         ⟨_, .define _ (.forward _)⟩,
         ⟨_, .define _ (.load plLd _)⟩,
         ⟨_, .define _ (.unary .bitNot _)⟩,
         ⟨_, .define _ (.binary .bitAnd _ _)⟩,
         ⟨_, .define _ (.call _ _ _ _)⟩,
         ⟨_, .define _ (.binary .shl _ _)⟩,
         ⟨_, .define _ (.binary .bitAnd _ _)⟩,
         ⟨_, .define vNewN (.binary .bitOr _ _)⟩,
         ⟨_, .store plSt svNew⟩,
         ⟨_, .define _ (.const (.value .unit))⟩],
        .return none =>
        sconstInt? P cb1 == some bits && sconstInt? P cb2 == some bits &&
        plLd.base == .capabilityTarget 0 && projFieldIs plLd.path 0 &&
        plSt.base == .capabilityTarget 0 && projFieldIs plSt.path 0 && svNew.value == vNewN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `std::evm::sol_slot::SolSlot::write<u8>` (live `br 0.i1` partial-word path using `SolWord::set<u8>`). -/
def solSlotWriteOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(vSlot, .int 256), (vOff, .int 256), (vVal, .int bits)], some b0 =>
      bits < 256 && b.entry == 0 && b.paramCount == 3 && b.blocks.size == 4 && b.roots.size == 1 && simpleNoFlags b &&
      match b0.body, b0.term with
      | [⟨[(vObj, .objRef wTy)], .objAlloc wTy'⟩], .base (.jump bid1) =>
        isSingleI256Struct U wTy && wTy' == wTy &&
        match f.block? bid1 with
        | some b1 =>
          match b1.body, b1.term with
          | [], .base (.br (.imm 1 0) _ bidPart) =>
            match f.block? bidPart with
            | some bPart =>
              match bPart.body, bPart.term with
              | [⟨[(vOld, .int 256)], .base (.evm .sload [.var aSlot0])⟩,
                 ⟨[(vAgg, wTy1)], .aggMake wTy2 [.op (.var aOld)]⟩,
                 ⟨[], .objStore wTy3 (.var aObj0) (.var aAgg)⟩,
                 ⟨[], .base (.call setU [.var aObj1, .var aOff, .var aVal])⟩,
                 ⟨[(vP0, .objRef (.int 256))], .objProj wTy4 (.var aObj2) [.imm 256 0]⟩,
                 ⟨[(vNew, .int 256)], .objLoad (.int 256) (.var aP0)⟩,
                 ⟨[], .base (.evm .sstore [.var aSlot1, .var aNew])⟩],
                .base (.jump bidEnd) =>
                aSlot0 == vSlot && wTy1 == wTy && wTy2 == wTy && wTy3 == wTy && wTy4 == wTy &&
                aOld == vOld && aObj0 == vObj && aAgg == vAgg && aObj1 == vObj &&
                aOff == vOff && aVal == vVal && aObj2 == vObj && aP0 == vP0 &&
                aSlot1 == vSlot && aNew == vNew && reachesEmptyRet f 3 bidEnd &&
                match b.blocks[0]?, b.blocks[2]? with
                | some nb0, some nb2 =>
                  (match nb0.statements.toList, nb0.terminator with
                   | [⟨_, .define _ (.const cb)⟩, ⟨_, .define _ (.const c256)⟩,
                      ⟨_, .define vEq (.binary (.comp .eq) _ _)⟩],
                     .branch cnd _ eT =>
                     sconstInt? P cb == some bits && sconstInt? P c256 == some 256 &&
                     cnd.value == vEq && eT.block == 2
                   | _, _ => false) &&
                  (match nb2.statements.toList with
                   | ⟨_, .define _ (.load plLd _)⟩ ::
                     ⟨_, .define _ (.aggregateMake _ _)⟩ ::
                     ⟨_, .define _ (.forward _)⟩ ::
                     ⟨_, .store plR0 _⟩ ::
                     ⟨_, .define vBrw (.borrow plB .«mut» none)⟩ ::
                     ⟨_, .define _ (.call _ setN aSet eSet)⟩ ::
                     ⟨_, .end acc⟩ ::
                     ⟨_, .define vLd2 (.load plR0f _)⟩ ::
                     ⟨_, .store plSt svLd2⟩ :: _ =>
                     plLd.base == .capabilityTarget 0 && plLd.path.toList == [.field 0, .field 0] &&
                     plR0.base == .root 0 && plR0.path.isEmpty &&
                     plB.base == .root 0 && plB.path.isEmpty &&
                     callArgsIs aSet eSet [vBrw, 1, 2] && acc == vBrw &&
                     plR0f.base == .root 0 && projFieldIs plR0f.path 0 &&
                     plSt.base == .capabilityTarget 0 && plSt.path.toList == [.field 0, .field 0] &&
                     svLd2.value == vLd2 && solWordSetOk P U setU setN
                   | _ => false)
                | _, _ => false
              | _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- `core::ptr::MemBuffer::set_len(mut buf, new_len)` (mutable `objref<@layout_0>` field 1 update
    guarded by capacity check `new_len > buf.cap -> index_out_of_bounds`). -/
def memBufferSetLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, U.func? gU, bodyOf P gN with
  | some ([(vObj, .objRef bufTy), (vNewLen, .int 256)], b1), some f, some b =>
    isTripleI256Struct U bufTy && simpleBody P b 2 [0] && b.blocks.size == 4 &&
    match b1.body, b1.term with
    | [⟨[(vCapP, .objRef (.int 256))], .objProj bufTy1 (.var aObj0) [.imm 256 2]⟩,
       ⟨[(vCap, .int 256)], .objLoad (.int 256) (.var aCapP)⟩,
       ⟨[(vGt, .int 1)], .base (.cmp .gt (.var aNL0) (.var aCap))⟩],
      .base (.br (.var aGt) bidOob bidOk) =>
      bufTy1 == bufTy && aObj0 == vObj && aCapP == vCapP && aNL0 == vNewLen && aCap == vCap && aGt == vGt &&
      match f.block? bidOob, f.block? bidOk with
      | some bOob, some bOk =>
        match bOob.body, bOob.term with
        | [⟨[], .base (.call oobU [])⟩], .base .unreachable =>
          bOk.phis.isEmpty && bOk.body.isEmpty &&
          match bOk.term with
          | .base (.jump bidStore) =>
            match f.block? bidStore with
            | some bStore =>
              bStore.phis.isEmpty &&
              match bStore.body, bStore.term with
              | [⟨[(vLenP, .objRef (.int 256))], .objProj bufTy2 (.var aObj1) [.imm 256 1]⟩,
                 ⟨[], .objStore (.int 256) (.var aLenP) (.var aNL1)⟩],
                .base (.ret []) =>
                bufTy2 == bufTy && aObj1 == vObj && aLenP == vLenP && aNL1 == vNewLen &&
                indexOobUOk U oobU &&
                match b.blocks[0]?, b.blocks[1]?, b.blocks[3]? with
                | some nb0, some nb1, some nb3 =>
                  (match nb0.statements.toList, nb0.terminator with
                   | [⟨_, .define vf (.forward f1)⟩,
                      ⟨_, .define vCapN (.load plCap _)⟩,
                      ⟨_, .define vCmp (.binary (.comp .gt) l r)⟩],
                     .branch cnd t1 t2 =>
                     f1.value == 1 && plCap.base == .capabilityTarget 0 && projFieldIs plCap.path 2 &&
                     l.value == vf && r.value == vCapN && cnd.value == vCmp && t1.block == 1 && t2.block == 2
                   | _, _ => false) &&
                  (match nb1.statements.toList, nb1.terminator with
                   | [⟨_, .define _ (.call _ oobN aO eO)⟩], .unreachable =>
                     aO.isEmpty && eO.isEmpty && indexOobNOk P oobN
                   | _, _ => false) &&
                  (match nb3.statements.toList, nb3.terminator with
                   | [⟨_, .define vf (.forward f1)⟩,
                      ⟨_, .store plLen sv⟩,
                      ⟨_, .define _ (.const (.value .unit))⟩],
                     .return none =>
                     f1.value == 1 && plLen.base == .capabilityTarget 0 && projFieldIs plLen.path 1 &&
                     sv.value == vf
                   | _, _ => false)
                | _, _, _ => false
              | _, _ => false
            | none => false
          | _ => false
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- Receiver wrapper `__WETH9_recv_0_0` (`Name`, field 0) / `__WETH9_recv_0_7` (`Symbol`, field `k`):
    projects field `fieldIdx` of contract storage root and calls `SolString::load`.
    Returns `some (fieldIdx, loadU, loadN)`. -/
def recvLoadDynStringOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) :
    Option (Nat × String × FuncId) := do
  let (params, b1) ← uSingleBlock? U gU
  let b ← bodyOf P gN
  let [(vRoot, .int 256)] := params | none
  if !(b.entry == 0 && b.blocks.size == 1 && simpleNoFlags b) then none
  let (slotOff, loadU) ← match b1.body, b1.term with
    | [⟨[(vRes, resTy)], .base (.call lU [.var aRoot])⟩], .base (.ret [.var rRes]) =>
      if isTripleI256Struct U resTy && aRoot == vRoot && rRes == vRes then some (0, lU) else none
    | [⟨[(vAddr, .int 256)], .base (.bin .add (.var aRoot) (.imm 256 off))⟩,
       ⟨[(vRes, resTy)], .base (.call lU [.var aAddr])⟩], .base (.ret [.var rRes]) =>
      if isTripleI256Struct U resTy && aRoot == vRoot && aAddr == vAddr && rRes == vRes then
        some (off, lU)
      else none
    | _, _ => none
  let nb0 ← b.blocks[0]?
  let (fieldIdx, loadN) ← match nb0.statements.toList, nb0.terminator with
    | [⟨_, .define vBrw (.borrow plB .ref none)⟩,
       ⟨_, .define vView (.makeView plV .read)⟩,
       ⟨_, .define vRes (.call _ lN aL eL)⟩,
       ⟨_, .end acc⟩],
      .return (some rr) =>
      match plB.base, plB.path.toList with
      | .root 0, [.field fidx] =>
        if plV.base == .capabilityTarget vBrw && plV.path.isEmpty &&
           callArgsIs aL eL [vView] && acc == vBrw && rr.value == vRes then
          some (fidx, lN)
        else none
      | _, _ => none
    | _, _ => none
  if fieldIdx != slotOff then none
  let _ ← dynStringLoadOk P U loadU loadN
  some (fieldIdx, loadU, loadN)

end Fe.Link2.DynString
