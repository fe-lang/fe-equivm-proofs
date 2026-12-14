import Fe.Sonatina.Link2.EventsLog
import Fe.Sonatina.Link2.MappingSlotHelpers2

/-!
# Link 2 M4: Decidable structural checkers for Event emission (`log0..log4`) and ABI payload encoding

Kernel-decidable structural matchers (`HFunc` + `Fe.IR.Body` + `Fe.IR.Program`) for the Fe event emission chain,
reusing M3's checked helpers (`newUninitOk`, `memBufPtrOk`, `sliceFieldLoadOk`, `fromRawPartsNOk`,
`memBufferDropNOk`, `castPtrIdNOk`, `simpleNoFlags`, `simpleInputs0`) so `EventsEncode.lean` and `EventsBody.lean`
compose directly with M3's soundness theorems (`newUninit_sound`, `memBufPtr_sound`, `sliceFieldLoad*_sound`,
`fromRawPartsN_sound`, `memBufferDropN_sound`).
-/

namespace Fe.Link2.Events

open Fe.IR Fe.Sonatina Fe.Link2
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule)

/-! ## Small U-IR and N-IR matching helpers -/

def bodyOf (P : Program) (fid : FuncId) : Option Body :=
  Fe.Link2.nBodyOf P fid

def builtinOf (P : Program) (fid : FuncId) : Option Builtin :=
  match P.funcs[fid]? with
  | some f =>
    match f.kind with
    | .intrinsic (.builtin b) .. => some b
    | _ => none
  | none => none

def isBitcast (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some f => match f.kind with | .intrinsic .bitcast .. => true | _ => false
  | none => false

def isProjection (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some f => match f.kind with | .body _ true .. => true | _ => false
  | none => false

/-- Extract an integer constant value from a `Fe.IR.SConst` (direct or const-ref). -/
def sconstInt? (P : Program) : SConst → Option Nat
  | .value (.int ty lit) | .ref _ _ (some (.int ty lit)) =>
    if Fe.Link2.isIntTy P ty 256 false && lit.val ≥ 0 then some lit.val.toNat else none
  | _ => none

/-- Extract a boolean constant value from a `Fe.IR.SConst` (direct or const-ref). -/
def sconstBool? : SConst → Option Bool
  | .value (.bool _ bv) | .ref _ _ (some (.bool _ bv)) => some bv
  | _ => none

def isIntTy (P : Program) (ty : TypeId) (bits : Nat) (signed : Bool) : Bool :=
  Fe.Link2.isIntTy P ty bits signed

def isMemLayout32 (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info =>
    match info.memory with
    | some l => l.size == 32
    | none => false
  | none => false

def isMemPtrTy (P : Program) (ty : TypeId) (ptOk : TypeId → Bool) : Bool :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .ptr pt .memory => ptOk pt
    | _ => false
  | none => false

def isCapViewStruct (P : Program) (ty : TypeId) (fieldCount : Nat) : Bool :=
  match P.types[ty]? with
  | some ci =>
    match ci.kind with
    | .capability .view sty =>
      match P.types[sty]? with
      | some si =>
        match si.kind with
        | .struct fs => fs.size == fieldCount
        | .tuple ts => ts.size == fieldCount
        | _ => false
      | none => false
    | _ => false
  | none => false

/-- Check a U type is a scalar integer (`1..256` bits) or a 1-field `i256` wrapper struct (e.g. `Address`). -/
def isWordOrStruct1U (U : HModule) : Fe.Sonatina.Ty → Bool
  | .int bits => bits ∈ Fe.Sonatina.H.widths
  | .struct s => U.structs.lookup s == some [.int 256]
  | _ => false

/-- Check an N type is `bool` or an unsigned integer (`1..256` bits). -/
def isNarrowUnsignedOrBoolN (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some ti =>
    match ti.kind with
    | .bool => true
    | .int bits false => 0 < bits && bits ≤ 256
    | _ => false
  | none => false

/-- Check an N type has kind `.capability _ _`. -/
def isCapTy (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some ti => match ti.kind with | .capability _ _ => true | _ => false
  | none => false

/-- Check `b` has `entry == 0`, `paramCount == n`, `roots.isEmpty`, `simpleNoFlags`, and `n` direct
    `.param i -> .value i` inputs with `v < b.values.size` and `isCap` matching `capMask`. -/
def simpleBody (P : Program) (b : Body) (n : Nat) (capIdxs : List Nat := []) : Bool :=
  b.entry == 0 && b.paramCount == n && b.roots.isEmpty && b.inputs.size == n &&
  simpleNoFlags b && n ≤ b.values.size &&
  (List.range n).all fun i =>
    match b.inputs[i]?, b.values[i]? with
    | some inp, some vi =>
      (match inp.input with | .param idx .memory false => idx == i | _ => false) &&
      inp.target == .value i &&
      vi.definition == .entryParam i &&
      (P.types[vi.ty]?).isSome &&
      (if capIdxs.contains i then capTy P vi.ty else !capTy P vi.ty)
    | _, _ => false

/-- Check a drop statement `sid` in `b` has empty `parts` (a no-op drop). -/
def isNoopDrop (b : Body) (sid : Nat) : Bool :=
  match b.drops with
  | some d =>
    d.flags.isEmpty && d.updates.isEmpty &&
    match d.drops.find? (·.statement == sid) with
    | some di => di.parts.isEmpty
    | none => false
  | none => false

/-- Extract value IDs of call/aggregate arguments as a `List` (avoids `Array` literals in `match` patterns). -/
def argVals (args : Array Fe.IR.Operand) : List ValueId := args.toList.map (·.value)

/-- Check `effs` is empty and `args` has exact value IDs `expected`. -/
def callArgsIs (args : Array Fe.IR.Operand) (effs : Array EffectArg) (expected : List ValueId) : Bool :=
  effs.isEmpty && argVals args == expected

/-- Check `path` is a single field projection `[.field idx]`. -/
def projFieldIs (path : Array Step) (idx : Nat) : Bool :=
  path.toList == [.field idx]

/-- Entry block of a 2-block U function (`block0: jump b1; b1: body, term`), returning `(params, b1)`. -/
def uSingleBlock? (U : HModule) (gU : String) : Option (List (Nat × Ty) × HBlock) := do
  let f ← U.func? gU
  let b0 ← f.blocks.head?
  if !b0.phis.isEmpty || !b0.body.isEmpty then none
  match b0.term with
  | .base (.jump bid) =>
    let b1 ← f.block? bid
    if !b1.phis.isEmpty then none
    if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
    pure (f.params, b1)
  | _ => none

/-- Check `g` in `U` is a 1-arg identity function (`block0: jump b1; b1: return v0`). -/
def idWordUOk (U : HModule) (gU : String) : Bool :=
  match uSingleBlock? U gU with
  | some ([(v0, .int 256)], b1) =>
    b1.body.isEmpty &&
    match b1.term with
    | .base (.ret [.var r]) => r == v0
    | _ => false
  | _ => false

/-- Check `g` in `U` is a 1-arg `i256`-returning function whose live path returns constant `0`
    (e.g. `dynamic_payload_size<u256>`). -/
def constZeroWordUOk (U : HModule) (gU : String) : Bool :=
  match U.func? gU with
  | some f =>
    match f.params, f.blocks.head? with
    | [(_, _)], some b0 =>
      if !b0.phis.isEmpty || !b0.body.isEmpty then false
      else
        match b0.term with
        | .base (.jump bid) =>
          let rec walk (fuel : Nat) (id : Nat) : Bool :=
            match fuel with
            | 0 => false
            | fuel + 1 =>
              match f.block? id with
              | none => false
              | some b =>
                if !b.phis.isEmpty then false
                else if !b.body.isEmpty then false
                else
                  match b.term with
                  | .base (.ret [.imm 256 0]) => true
                  | .base (.jump nxt) => walk fuel nxt
                  | .base (.br (.imm 1 c) t e) => walk fuel (if c != 0 then t else e)
                  | _ => false
          walk 8 bid
        | _ => false
    | _, _ => false
  | none => false

/-- Check `g` in `U` is `word_to_usize` (identity on `i256`) and in `N` is a 1-arg bitcast wrapper (`u256 -> usize`). -/
def wordToUsizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  idWordUOk U gU &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ bc args effs)⟩], .return (some r) =>
        v1 < b.values.size && callArgsIs args effs [0] && r.value == v1 &&
        match P.funcs[bc]? with
        | some fn =>
          match fn.kind with
          | .intrinsic .bitcast ps res _ =>
            ps.size == 1 && isIntTy P res 256 false &&
            isIntTy P (unwrapViewTy P ps[0]!) 256 false
          | _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- Check `g` in `U` is `index_out_of_bounds` (reverts with `Panic(50)`). -/
def indexOobUOk (U : HModule) (gU : String) : Bool :=
  match uSingleBlock? U gU with
  | some ([], b1) =>
    b1.body.isEmpty &&
    match b1.term with
    | .revertWord (.imm _ sel) (.imm _ 50) => sel == panicSel
    | _ => false
  | _ => false

/-- Check `g` in `N` is `index_out_of_bounds` (calls `PanicCode` with `50`, `unreachable`). -/
def indexOobNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 0 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v0 (.const c)⟩, ⟨_, .define _ (.call _ pc args effs)⟩], .unreachable =>
        v0 < b.values.size && sconstInt? P c == some 50 && callArgsIs args effs [v0] && builtinOf P pc == some .PanicCode
      | _, _ => false
    | none => false
  | none => false

/-! ## Section 1: Low-level buffer & pointer helpers -/

/-- `core::ptr::zero_bytes`: U `memzero v0 v1; return`; N `call ZeroMem(v0, v1); return ()`. -/
def zeroBytesOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .int 256), (v1, .int 256)], b1) =>
      match b1.body, b1.term with
      | [⟨[], .base (.memzero (.var a0) (.var a1))⟩], .base (.ret []) =>
        a0 == v0 && a1 == v1
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      simpleBody P b 2 && b.blocks.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v2 (.call _ zm args effs)⟩], .return none =>
          v2 < b.values.size && callArgsIs args effs [0, 1] &&
          match P.funcs[zm]? with
          | some fn =>
            match fn.kind with
            | .intrinsic (.builtin .ZeroMem) ps _ _ =>
              ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false
            | _ => false
          | none => false
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- Reuse M3's `Fe.Link2.newUninitOk` directly (`newUninit_sound`). -/
def newUninitOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  Fe.Link2.newUninitOk P U gU gN

/-- Reuse M3's `Fe.Link2.memBufPtrOk` directly (`memBufPtr_sound`). -/
def memBufferPtrOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  Fe.Link2.memBufPtrOk P U gU gN &&
  match bodyOf P gN with
  | some b =>
    match b.values[0]? with
    | some vi =>
      match P.types[vi.ty]? with
      | some ci =>
        match ci.kind with
        | .capability .view sty =>
          match P.types[sty]? with
          | some si => match si.kind with | .struct fs => fs.size ≥ 1 | _ => false
          | none => false
        | _ => false
      | none => false
    | none => false
  | none => false

/-- Reuse M3's `Fe.Link2.sliceFieldLoadOk` directly (`sliceFieldLoadU_sound` / `sliceFieldLoadN_sound`). -/
def memSliceFieldOk (P : Program) (U : HModule) (fidx : Nat) (gU : String) (gN : FuncId) : Bool :=
  Fe.Link2.sliceFieldLoadOk P U gU gN fidx

/-- `core::ptr::MemBuffer::new`: U `v2 = call new_uninit v0; v4 = extract_value v2 0; call zero_bytes v4 v0; return v2`. -/
def memBufferNewOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vBuf, .struct _)], .base (.call nuU [.var a0])⟩,
       ⟨[(vPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
       ⟨[], .base (.call zbU [.var vPtr', .var a1])⟩],
      .base (.ret [.var vBuf2]),
      some blk =>
      a0 == v0 && vBuf1 == vBuf && vPtr' == vPtr && a1 == v0 && vBuf2 == vBuf &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ nuN args1 effs1)⟩,
         ⟨_, .define v2 (.forward nf)⟩,
         ⟨sidD, .drop (.value vd)⟩,
         ⟨_, .define v3 (.projectValue pv pvPath)⟩,
         ⟨_, .define v4 (.call _ zbN args4 effs4)⟩],
        .return (some nr) =>
        v1 < b.values.size && v2 < b.values.size && v3 < b.values.size && v4 < b.values.size &&
        v1 != 0 && v2 != 0 && v3 != 0 && v3 != v2 && v4 != v2 &&
        isNoopDrop b sidD &&
        callArgsIs args1 effs1 [0] && nf.value == v1 && vd == v1 && pv.value == v2 &&
        projFieldIs pvPath 0 && callArgsIs args4 effs4 [v3, 0] && nr.value == v2 &&
        newUninitOk P U nuU nuN && zeroBytesOk P U zbU zbN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::allocation_len` on U: checks `gt v0 (2^256 - 1)` -> `Panic(65)` (unreachable), else `word_to_usize v0`. -/
def allocationLenUOk (U : HModule) (gU : String) : Bool :=
  match uSingleBlock? U gU with
  | some ([(v0, .int 256)], b1) =>
    match b1.body, b1.term with
    | [⟨[(vC, .int 1)], .base (.cmp .gt (.var a0) (.imm 256 maxW))⟩],
      .base (.br (.var vC') bPanic bOk) =>
      a0 == v0 && maxW == 2 ^ 256 - 1 && vC' == vC &&
      match U.func? gU with
      | some f =>
        match f.block? bPanic, f.block? bOk with
        | some bp, some bo =>
          bp.phis.isEmpty && bp.body.isEmpty &&
          (match bp.term with
           | .revertWord (.imm _ sel) (.imm _ 65) => sel == panicSel
           | _ => false) &&
          bo.phis.isEmpty && bo.body.isEmpty &&
          match bo.term with
          | .base (.jump bW) =>
            match f.block? bW with
            | some bw =>
              bw.phis.isEmpty &&
              match bw.body, bw.term with
              | [⟨[(vR, .int 256)], .base (.call wtuU [.var a1])⟩], .base (.ret [.var vR']) =>
                a1 == v0 && vR' == vR && idWordUOk U wtuU
              | _, _ => false
            | none => false
          | _ => false
        | _, _ => false
      | none => false
    | _, _ => false
  | _ => false

/-- `core::abi::ptr_offset`: U `v3 = call word_to_usize v1; v5 = add v0 v3; return v5`;
    N `v2 = call word_to_usize(v1); v3 = call PtrOffsetBytes(v0, v2); return v3`. -/
def ptrOffsetOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (v1, .int 256)], b1), some b =>
    simpleBody P b 2 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vOff, .int 256)], .base (.call wtuU [.var a1])⟩,
       ⟨[(vRes, .int 256)], .base (.bin .add (.var a0) (.var vOff'))⟩],
      .base (.ret [.var vRes']),
      some blk =>
      a1 == v1 && a0 == v0 && vOff' == vOff && vRes' == vRes &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.call _ wtuN args2 effs2)⟩,
         ⟨_, .define v3 (.call _ pobN args3 effs3)⟩],
        .return (some nr) =>
        v2 < b.values.size && v3 < b.values.size && v2 != 0 &&
        callArgsIs args2 effs2 [1] && callArgsIs args3 effs3 [0, v2] && nr.value == v3 &&
        (match P.funcs[pobN]? with
         | some fn =>
           match fn.kind with
           | .intrinsic (.builtin .PtrOffsetBytes) ps res _ =>
             ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false &&
             isPtrTy P res
           | _ => false
         | none => false) &&
        wordToUsizeOk P U wtuU wtuN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::cast<u8, u256>`: U `return v0`; N `forward v0; pointerCast; return` (pointer-to-pointer). -/
def castPtrOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  idWordUOk U gU &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.forward f0)⟩,
         ⟨_, .define v2 (.pointerCast pc toTy)⟩],
        .return (some nr) =>
        v1 < b.values.size && v2 < b.values.size &&
        f0.value == 0 && pc.value == v1 && nr.value == v2 &&
        isMemPtrTy P toTy (fun pt => isIntTy P pt 256 false && isMemLayout32 P pt)
      | _, _ => false
    | none => false
  | none => false

/-- `core::abi::store_word`: U `v4 = call cast v0; mstore v4 v1 i256; return`;
    N `call ToBigEndian(v1); call cast(v0); store (deref _) _; const unit; return ()`. -/
def abiStoreWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  P.target.name == "evm" &&
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (v1, .int 256)], b1), some b =>
    simpleBody P b 2 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vCast, .int 256)], .base (.call castU [.var a0])⟩,
       ⟨[], .base (.mstore (.var vCast') (.var a1) (.int 256))⟩],
      .base (.ret []),
      some blk =>
      a0 == v0 && vCast' == vCast && a1 == v1 &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vBe (.call _ toBeN args1 effs1)⟩,
         ⟨_, .define vCp (.call _ castN args2 effs2)⟩,
         ⟨_, .store pl sval⟩,
         ⟨_, .define vUnit (.const (.value .unit))⟩],
        .return none =>
        vBe < b.values.size && vCp < b.values.size && vUnit < b.values.size &&
        vBe != 0 && vCp != vBe &&
        callArgsIs args1 effs1 [1] && callArgsIs args2 effs2 [0] &&
        pl.base == .deref vCp && pl.path.isEmpty && sval.value == vBe &&
        isIntTy P pl.ty 256 false && isMemLayout32 P pl.ty &&
        (match b.values[vCp]? with
         | some vi => isMemPtrTy P vi.ty (fun pt => isIntTy P pt 256 false && isMemLayout32 P pt)
         | none => false) &&
        (match P.funcs[toBeN]? with
         | some fn =>
           match fn.kind with
           | .intrinsic (.builtin .ToBigEndian) ps _ _ =>
             ps.size == 1 && isIntTy P (unwrapViewTy P ps[0]!) 256 false
           | _ => false
         | none => false) &&
        castPtrOk P U castU castN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-! ## Section 2: `AbiFrame` helpers -/

/-- `core::abi::AbiFrame::from_raw_parts`: constructs `AbiFrame { ptr, len }`. -/
def abiFrameFromRawPartsOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (v1, .int 256)], b1), some b =>
    simpleBody P b 2 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vF, .struct _)], .aggMake (.struct _) [.op (.var a0), .op (.var a1)]⟩],
      .base (.ret [.var vF']),
      some blk =>
      a0 == v0 && a1 == v1 && vF' == vF &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.forward f0)⟩,
         ⟨_, .define v3 (.forward f1)⟩,
         ⟨_, .define v4 (.aggregateMake _ fields)⟩], .return (some nr) =>
        v2 < b.values.size && v3 < b.values.size && v4 < b.values.size &&
        v2 != 1 && v3 != v2 &&
        f0.value == 0 && f1.value == 1 && argVals fields == [v2, v3] && nr.value == v4
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::AbiFrame::slice`: checks `off > len` -> OOB, `len - off < slen` -> OOB,
    then returns `AbiFrame { ptr_offset(ptr, off), slen }`. -/
def abiFrameSliceOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, .struct _), (v1, .int 256), (v2, .int 256)], b1), some b, some f =>
    simpleBody P b 3 [0] && b.blocks.size == 5 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 2 | none => false) &&
    match b1.body, b1.term with
    | [⟨[(vLen, .int 256)], .extractConst (.var a0) 1⟩,
       ⟨[(vC1, .int 1)], .base (.cmp .gt (.var a1) (.var vLen'))⟩],
      .base (.br (.var vC1') bOob1 bCk2) =>
      a0 == v0 && a1 == v1 && vLen' == vLen && vC1' == vC1 &&
      match f.block? bOob1, f.block? bCk2 with
      | some bo1, some bc2 =>
        bo1.phis.isEmpty &&
        (match bo1.body, bo1.term with
         | [⟨[], .base (.call oobU1 [])⟩], .base .unreachable => indexOobUOk U oobU1
         | _, _ => false) &&
        bc2.phis.isEmpty &&
        match bc2.body, bc2.term with
        | [⟨[(vLen2, .int 256)], .extractConst (.var a0') 1⟩,
           ⟨[(vRem, .int 256)], .base (.bin .sub (.var vLen2') (.var a1'))⟩,
           ⟨[(vC2, .int 1)], .base (.cmp .gt (.var a2) (.var vRem'))⟩],
          .base (.br (.var vC2') bOob2 bJ2) =>
          a0' == v0 && vLen2' == vLen2 && a1' == v1 && vRem' == vRem && a2 == v2 && vC2' == vC2 &&
          match f.block? bOob2, f.block? bJ2 with
          | some bo2, some bj2 =>
            bo2.phis.isEmpty &&
            (match bo2.body, bo2.term with
             | [⟨[], .base (.call oobU2 [])⟩], .base .unreachable => indexOobUOk U oobU2
             | _, _ => false) &&
            bj2.phis.isEmpty && bj2.body.isEmpty &&
            match bj2.term with
            | .base (.jump bWork) =>
              match f.block? bWork with
              | some bw =>
                bw.phis.isEmpty &&
                match bw.body, bw.term with
                | [⟨[(vPtr, .int 256)], .extractConst (.var a0'') 0⟩,
                   ⟨[(vPtr2, .int 256)], .base (.call poU [.var vPtr', .var a1''])⟩,
                   ⟨[(vF, .struct _)], .aggMake (.struct _) [.op (.var vPtr2'), .op (.var a2')]⟩],
                  .base (.ret [.var vF']) =>
                      a0'' == v0 && vPtr' == vPtr && a1'' == v1 && vPtr2' == vPtr2 && a2' == v2 && vF' == vF &&
                      match b.blocks[0]?, b.blocks[4]?, b.blocks[2]?, b.blocks[3]? with
                      | some nb0, some nb4, some nb2, some nb3 =>
                        nb0.params.isEmpty && nb4.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                        (match nb0.statements.toList, nb0.terminator with
                         | [⟨_, .define vf0 (.forward fw0)⟩,
                            ⟨_, .define vl0 (.load pl0 _)⟩,
                            ⟨_, .define vc0 (.binary (.comp .gt) l0 r0)⟩],
                           .branch cnd0 _ e0 =>
                           vf0 < b.values.size && vl0 < b.values.size && vc0 < b.values.size &&
                           vf0 != 0 && vf0 != 1 && vf0 != 2 && vl0 != 0 && vl0 != 1 && vl0 != 2 && vl0 != vf0 &&
                           vc0 != 0 && vc0 != 1 && vc0 != 2 &&
                           fw0.value == 1 && pl0.base == .capabilityTarget 0 && pl0.path == #[.field 1] &&
                           l0.value == vf0 && r0.value == vl0 && cnd0.value == vc0 && e0.block == 4 && e0.args.isEmpty &&
                           (match b.values[vf0]?, b.values[vl0]? with
                            | some vi1, some vi2 => isIntTy P vi1.ty 256 false && isIntTy P vi2.ty 256 false
                            | _, _ => false)
                         | _, _ => false) &&
                        (match nb4.statements.toList, nb4.terminator with
                         | [⟨_, .define vf2 (.forward fw2)⟩,
                            ⟨_, .define vl1 (.load pl1 _)⟩,
                            ⟨_, .define vf1 (.forward fw1)⟩,
                            ⟨_, .define vsub (.binary (.sub .wrapping) ls rs)⟩,
                            ⟨_, .define vc1 (.binary (.comp .gt) l1 r1)⟩],
                           .branch cnd1 _ e1 =>
                           vf2 < b.values.size && vl1 < b.values.size && vf1 < b.values.size &&
                           vsub < b.values.size && vc1 < b.values.size &&
                           vf2 != 0 && vf2 != 1 && vf2 != 2 &&
                           vl1 != 0 && vl1 != 1 && vl1 != 2 && vl1 != vf2 &&
                           vf1 != 0 && vf1 != 1 && vf1 != 2 && vf1 != vf2 && vf1 != vl1 &&
                           vsub != 0 && vsub != 1 && vsub != 2 && vsub != vf2 &&
                           vc1 != 0 && vc1 != 1 && vc1 != 2 &&
                           fw2.value == 2 && pl1.base == .capabilityTarget 0 && pl1.path == #[.field 1] &&
                           fw1.value == 1 && ls.value == vl1 && rs.value == vf1 &&
                           l1.value == vf2 && r1.value == vsub &&
                           cnd1.value == vc1 && e1.block == 2 && e1.args.isEmpty &&
                           (match b.values[vf2]?, b.values[vl1]?, b.values[vsub]? with
                            | some vi1, some vi2, some vi3 =>
                              isIntTy P vi1.ty 256 false && isIntTy P vi2.ty 256 false && isIntTy P vi3.ty 256 false
                            | _, _, _ => false)
                         | _, _ => false) &&
                        (match nb2.statements.toList, nb2.terminator with
                         | [⟨_, .define vu1 (.const (.value .unit))⟩, ⟨_, .define vu2 (.forward fu)⟩], .goto t =>
                           vu1 < b.values.size && vu2 < b.values.size &&
                           vu1 != 0 && vu1 != 1 && vu1 != 2 && vu2 != 0 && vu2 != 1 && vu2 != 2 &&
                           fu.value == vu1 && t.block == 3 && t.args.isEmpty
                         | _, _ => false) &&
                        (match nb3.statements.toList, nb3.terminator with
                         | [⟨_, .define np (.load plp _)⟩,
                            ⟨_, .define np2 (.call _ poN argsP effsP)⟩,
                            ⟨_, .define nf2 (.forward fwLen)⟩,
                            ⟨_, .define nf (.aggregateMake _ mFields)⟩],
                           .return (some nr) =>
                           np < b.values.size && np2 < b.values.size && nf2 < b.values.size && nf < b.values.size &&
                           np != 0 && np != 1 && np != 2 && np2 != 2 && nf2 != np2 &&
                           plp.base == .capabilityTarget 0 && plp.path == #[.field 0] &&
                           callArgsIs argsP effsP [np, 1] && fwLen.value == 2 &&
                           argVals mFields == [np2, nf2] && nr.value == nf &&
                           ptrOffsetOk P U poU poN
                         | _, _ => false)
                      | _, _, _, _ => false
                | _, _ => false
              | none => false
            | _ => false
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `core::abi::AbiFrame::tail`: checks `off > len` -> OOB, then returns `AbiFrame { ptr_offset(ptr, off), len - off }`. -/
def abiFrameTailOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, .struct _), (v1, .int 256)], b1), some b, some f =>
    simpleBody P b 2 [0] && b.blocks.size == 4 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 2 | none => false) &&
    match b1.body, b1.term with
    | [⟨[(vLen, .int 256)], .extractConst (.var a0) 1⟩,
       ⟨[(vC, .int 1)], .base (.cmp .gt (.var a1) (.var vLen'))⟩],
      .base (.br (.var vC') bOob bJ) =>
      a0 == v0 && a1 == v1 && vLen' == vLen && vC' == vC &&
      match f.block? bOob, f.block? bJ with
      | some boob, some bj =>
        boob.phis.isEmpty &&
        (match boob.body, boob.term with
         | [⟨[], .base (.call oobU [])⟩], .base .unreachable => indexOobUOk U oobU
         | _, _ => false) &&
        bj.phis.isEmpty && bj.body.isEmpty &&
        match bj.term with
        | .base (.jump bWork) =>
          match f.block? bWork with
          | some bw =>
            bw.phis.isEmpty &&
            match bw.body, bw.term with
            | [⟨[(vPtr, .int 256)], .extractConst (.var a0') 0⟩,
               ⟨[(vPtr2, .int 256)], .base (.call poU [.var vPtr', .var a1'])⟩,
               ⟨[(vLen2, .int 256)], .extractConst (.var a0'') 1⟩,
               ⟨[(vRem, .int 256)], .base (.bin .sub (.var vLen2') (.var a1''))⟩,
               ⟨[(vF, .struct _)], .aggMake (.struct _) [.op (.var vPtr2'), .op (.var vRem')]⟩],
              .base (.ret [.var vF']) =>
              a0' == v0 && vPtr' == vPtr && a1' == v1 && a0'' == v0 && vLen2' == vLen2 &&
              a1'' == v1 && vPtr2' == vPtr2 && vRem' == vRem && vF' == vF &&
              match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
              | some nb0, some nb2, some nb3 =>
                nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                (match nb0.statements.toList, nb0.terminator with
                 | [⟨_, .define vf0 (.forward fw0)⟩,
                    ⟨_, .define vl0 (.load pl0 _)⟩,
                    ⟨_, .define vc0 (.binary (.comp .gt) l0 r0)⟩],
                   .branch cnd0 _ e0 =>
                   vf0 < b.values.size && vl0 < b.values.size && vc0 < b.values.size &&
                   vf0 != 0 && vf0 != 1 && vl0 != 0 && vl0 != 1 && vl0 != vf0 && vc0 != 0 && vc0 != 1 &&
                   fw0.value == 1 && pl0.base == .capabilityTarget 0 && pl0.path == #[.field 1] &&
                   l0.value == vf0 && r0.value == vl0 && cnd0.value == vc0 && e0.block == 2 && e0.args.isEmpty &&
                   (match b.values[vf0]?, b.values[vl0]? with
                    | some vi1, some vi2 => isIntTy P vi1.ty 256 false && isIntTy P vi2.ty 256 false
                    | _, _ => false)
                 | _, _ => false) &&
                (match nb2.statements.toList, nb2.terminator with
                 | [⟨_, .define vu1 (.const (.value .unit))⟩, ⟨_, .define vu2 (.forward fu)⟩], .goto t =>
                   vu1 < b.values.size && vu2 < b.values.size &&
                   vu1 != 0 && vu1 != 1 && vu2 != 0 && vu2 != 1 &&
                   fu.value == vu1 && t.block == 3 && t.args.isEmpty
                 | _, _ => false) &&
                (match nb3.statements.toList, nb3.terminator with
                 | [⟨_, .define np (.load pl0 _)⟩,
                    ⟨_, .define np2 (.call _ poN argsP effsP)⟩,
                    ⟨_, .define nl (.load pl1 _)⟩,
                    ⟨_, .define noff (.forward fO)⟩,
                    ⟨_, .define nrem (.binary (.sub .wrapping) lS rS)⟩,
                    ⟨_, .define nf (.aggregateMake _ mFields)⟩],
                   .return (some nr) =>
                   np < b.values.size && np2 < b.values.size && nl < b.values.size &&
                   noff < b.values.size && nrem < b.values.size && nf < b.values.size &&
                   np != 0 && np != 1 && np2 != 0 && np2 != 1 && nl != 1 && nl != np2 &&
                   noff != np2 && noff != nl && nrem != np2 &&
                   pl0.base == .capabilityTarget 0 && pl0.path == #[.field 0] &&
                   pl1.base == .capabilityTarget 0 && pl1.path == #[.field 1] &&
                   callArgsIs argsP effsP [np, 1] && fO.value == 1 &&
                   lS.value == nl && rS.value == noff &&
                   argVals mFields == [np2, nrem] && nr.value == nf &&
                   (match b.values[nl]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
                   ptrOffsetOk P U poU poN
                 | _, _ => false)
              | _, _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-- `core::abi::AbiFrame::store_word`:
    U `v6 = call slice v0 v1 32; v8 = extract_value v6 0; call store_word v8 v2; return`. -/
def abiFrameStoreWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .struct _), (v1, .int 256), (v2, .int 256)], b1), some b =>
    simpleBody P b 3 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSl, .struct _)], .base (.call sliceU [.var a0, .var a1, .imm 256 32])⟩,
       ⟨[(vPtr, .int 256)], .extractConst (.var vSl') 0⟩,
       ⟨[], .base (.call swU [.var vPtr', .var a2])⟩],
      .base (.ret []),
      some blk =>
      a0 == v0 && a1 == v1 && vSl' == vSl && vPtr' == vPtr && a2 == v2 &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define v4 (.call _ sliceN args4 effs4)⟩,
         ⟨_, .define v5 (.forward nf)⟩,
         ⟨_, .define v6 (.projectValue pv pvPath)⟩,
         ⟨_, .define v7 (.call _ swN args7 effs7)⟩],
        .return none =>
        v32 < b.values.size && v4 < b.values.size && v5 < b.values.size && v6 < b.values.size && v7 < b.values.size &&
        v32 != 0 && v32 != 1 && v32 != 2 && v4 != 2 && v5 != 2 && v6 != 2 &&
        sconstInt? P c32 == some 32 && callArgsIs args4 effs4 [0, 1, v32] &&
        nf.value == v4 && pv.value == v5 && projFieldIs pvPath 0 && callArgsIs args7 effs7 [v6, 2] &&
        abiFrameSliceOk P U sliceU sliceN && abiStoreWordOk P U swU swN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-! ## Section 3: Static scalar & tuple ABI encoders -/

/-- Static-word scalar encoder `<T as Encode<Sol>>::encode`:
    - `u256`: `call AbiFrame::store_word v1 0 v0; return`
    - narrow unsigned int / `bool`: `v4 = zext v0 i256; call AbiFrame::store_word v1 0 v4; return`
    - 1-field wrapper struct (e.g. `Address`): `v4 = extract_value v0 0; call AbiFrame::store_word v1 0 v4; return`. -/
def scalarEncodeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, t0), (v1, .struct _)], b1), some b =>
    simpleBody P b 2 [1] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    -- Case 1: u256 direct
    | [⟨[], .base (.call fswU [.var a1, .imm 256 0, .var a0])⟩], .base (.ret []), some blk =>
      t0 == .int 256 && a1 == v1 && a0 == v0 && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vR (.call _ fswN argsR effsR)⟩],
        .return none =>
        vZ < b.values.size && vR < b.values.size && vZ != 0 && vZ != 1 &&
        sconstInt? P c0 == some 0 && callArgsIs argsR effsR [1, vZ, 0] &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    -- Case 2: bool / narrow unsigned integer (`zext` to `i256`)
    | [⟨[(vW, .int 256)], .base (.cast .zext (.var a0) (.int 256))⟩,
       ⟨[], .base (.call fswU [.var a1, .imm 256 0, .var vW'])⟩], .base (.ret []), some blk =>
      a0 == v0 && a1 == v1 && vW' == vW && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vF (.forward f0)⟩,
         ⟨_, .define vC (.scalarCast sc toTy)⟩,
         ⟨_, .define vR (.call _ fswN argsR effsR)⟩],
        .return none =>
        vZ < b.values.size && vF < b.values.size && vC < b.values.size && vR < b.values.size &&
        vZ != 0 && vZ != 1 && vF != 1 && vF != vZ && vC != 1 && vC != vZ &&
        (match t0, b.values[vF]? with
         | .int 1, some vi => match P.types[vi.ty]? with | some ti => ti.kind == .bool | none => false
         | .int bits, some vi => 1 < bits && bits ≤ 256 && isIntTy P vi.ty bits false
         | _, _ => false) &&
        sconstInt? P c0 == some 0 && f0.value == 0 && sc.value == vF && isIntTy P toTy 256 false &&
        callArgsIs argsR effsR [1, vZ, vC] &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    -- Case 3: 1-field wrapper struct (`extract_value v0 0`)
    | [⟨[(vW, .int 256)], .extractConst (.var a0) 0⟩,
       ⟨[], .base (.call fswU [.var a1, .imm 256 0, .var vW'])⟩], .base (.ret []), some blk =>
      (match t0 with | .struct s => U.structs.lookup s == some [.int 256] | _ => false) &&
      a0 == v0 && a1 == v1 && vW' == vW && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vW' (.projectValue pv pvPath)⟩,
         ⟨_, .define vR (.call _ fswN argsR effsR)⟩],
        .return none =>
        vZ < b.values.size && vW' < b.values.size && vR < b.values.size &&
        vZ != 0 && vZ != 1 && vW' != 1 && vW' != vZ &&
        sconstInt? P c0 == some 0 && pv.value == 0 && projFieldIs pvPath 0 && callArgsIs argsR effsR [1, vZ, vW'] &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::encode_field<Sol, T>` for a static-word type `T` (`IS_DYNAMIC == false`, `HEAD_SIZE == 32`):
    follows the live `br 0.i1` else-branch -> `slice frame off 32; encodeT val subFrame; return tail`. -/
def encodeFieldStaticOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, _), (v1, .struct _), (v2, .int 256), (v3, .struct _)], b1), some b, some f =>
    b.entry == 0 && b.paramCount == 4 && b.blocks.size == 4 && b.inputs.size == 4 &&
    b.roots.size == 3 && simpleNoFlags b && 3 ≤ b.values.size &&
    (match b.inputs[0]?, b.inputs[1]?, b.inputs[2]?, b.inputs[3]? with
     | some i0, some i1, some i2, some i3 =>
       (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
       (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .value 1 &&
       (match i2.input with | .param 2 _ false => true | _ => false) && i2.target == .value 2 &&
       (match i3.input with | .param 3 _ false => true | _ => false) && i3.target == .root 0 &&
       (match b.values[0]?, b.values[1]?, b.values[2]? with
        | some vi0, some vi1, some vi2 =>
          P.types[vi0.ty]?.isSome && P.types[vi1.ty]?.isSome && P.types[vi2.ty]?.isSome &&
          !capTy P vi0.ty && capTy P vi1.ty && !capTy P vi2.ty
        | _, _, _ => false) &&
       (match b.roots[0]?, b.roots[1]?, b.roots[2]? with
        | some r0, some r1, some r2 =>
          P.types[r0.ty]?.isSome && !capTy P r0.ty &&
          (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) &&
          (match r1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) &&
          (match r2.kind with | .localSlot _ | .paramPlace _ => true | _ => false)
        | _, _, _ => false)
     | _, _, _, _ => false) &&
    match b1.body, b1.term with
    | [], .base (.br (.imm 1 0) _ bElse) =>
      match f.block? bElse with
      | some be =>
        be.phis.isEmpty && be.body.isEmpty &&
        match be.term with
        | .base (.jump bWork) =>
          match f.block? bWork with
          | some bw =>
            bw.phis.isEmpty &&
            match bw.body, bw.term with
            | [⟨[(vSl, .struct _)], .base (.call sliceU [.var a1, .var a2, .imm 256 32])⟩,
               ⟨[], .base (.call encU [.var a0, .var vSl'])⟩],
              .base (.ret [.var a3]) =>
              a1 == v1 && a2 == v2 && a0 == v0 && vSl' == vSl && a3 == v3 &&
              match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
              | some nb0, some nb2, some nb3 =>
                nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                (match nb0.statements.toList, nb0.terminator with
                 | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd _ eT =>
                   vDyn < b.values.size && vDyn != 0 && vDyn != 1 && vDyn != 2 &&
                   sconstBool? cDyn == some false && cnd.value == vDyn && eT.block == 2 && eT.args.isEmpty
                 | _, _ => false) &&
                (match nb2.statements.toList, nb2.terminator with
                 | [], .goto t => t.block == 3 && t.args.isEmpty
                 | [⟨_, .define vu1 (.const (.value .unit))⟩, ⟨_, .define vu2 (.forward fu)⟩], .goto t =>
                   vu1 < b.values.size && vu2 < b.values.size &&
                   vu1 != 0 && vu1 != 1 && vu1 != 2 && vu2 != 0 && vu2 != 1 && vu2 != 2 &&
                   fu.value == vu1 && t.block == 3 && t.args.isEmpty
                 | _, _ => false) &&
                (match nb3.statements.toList, nb3.terminator with
                 | [⟨_, .define v32 (.const c32)⟩,
                    ⟨_, .define vSlN (.call _ sliceN argsSl effsSl)⟩,
                    ⟨_, .store plS sv⟩,
                    ⟨_, .define vMv (.makeView plV .read)⟩,
                    ⟨_, .define vE (.call _ encN argsE effsE)⟩,
                    ⟨_, .define vRet (.load plR _)⟩],
                   .return (some nr) =>
                   v32 < b.values.size && vSlN < b.values.size && vMv < b.values.size &&
                   vE < b.values.size && vRet < b.values.size &&
                   v32 != 0 && v32 != 1 && v32 != 2 && vSlN != 0 && vMv != 0 &&
                   sconstInt? P c32 == some 32 && callArgsIs argsSl effsSl [1, 2, v32] &&
                   sv.value == vSlN && plS.base == plV.base && plS.path.isEmpty && plV.path.isEmpty &&
                   (match plS.base with | .root rk => rk == 1 || rk == 2 | _ => false) &&
                   callArgsIs argsE effsE [0, vMv] && plR.base == .root 0 && plR.path.isEmpty &&
                   nr.value == vRet &&
                   abiFrameSliceOk P U sliceU sliceN && scalarEncodeOk P U encU encN
                 | _, _ => false)
              | _, _, _ => false
            | _, _ => false
          | none => false
        | _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

/-- Match the U instructions of `<(T0,) as Encode<Sol>>::encode`:
    `v4 = obj.proj v0 0; v7 = call tail v1 32; v8 = obj.load v4; v9 = call encode_field v8 v1 0 v7`. -/
def tupleEncodeU? (U : HModule) (gU : String) (arity : Nat)
    (expectedElem : Option Fe.Sonatina.Ty := none) : Option (String × List String) := do
  let (params, b1) ← uSingleBlock? U gU
  let [(v0, .objRef (.struct _)), (v1, .struct _)] := params | none
  let .base (.ret []) := b1.term | none
  match arity, b1.body with
  | 1, [⟨[(vProj, .objRef _)], .objProj (.struct tupP) (.var a0) [.imm 256 0]⟩,
        ⟨[(vTail, .struct _)], .base (.call tailU [.var a1, .imm 256 32])⟩,
        ⟨[(vVal, _)], .objLoad elemL (.var vProj')⟩,
        ⟨[(_, .struct _)], .base (.call efU [.var vVal', .var a1', .imm 256 0, .var vTail'])⟩] =>
    if a0 == v0 && a1 == v1 && vProj' == vProj && vVal' == vVal && a1' == v1 && vTail' == vTail &&
       U.structs.lookup tupP == some [elemL] && isWordOrStruct1U U elemL &&
       expectedElem.all (· == elemL) then
      some (tailU, [efU])
    else none
  | _, _ => none

/-- Match `<(T0,) as Encode<Sol>>::encode` on both U and N. -/
def tupleEncodeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat)
    (expectedElem : Option Fe.Sonatina.Ty := none) : Bool :=
  match tupleEncodeU? U gU arity expectedElem, bodyOf P gN with
  | some (tailU, [efU]), some b =>
    arity == 1 && simpleBody P b 2 [0, 1] && b.blocks.size == 1 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 1 | none => false) &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vB (.borrow plB .ref _)⟩,
         ⟨_, .define v0c (.const c0)⟩,
         ⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vTail (.call _ tailN argsT effsT)⟩,
         ⟨_, .define vVal (.load plL _)⟩,
         ⟨_, .define vEf (.call _ efN argsEf effsEf)⟩,
         ⟨_, .end vEnd⟩],
        .return none =>
        vB < b.values.size && v0c < b.values.size && v32 < b.values.size && vTail < b.values.size &&
        vVal < b.values.size && vEf < b.values.size &&
        vB != 0 && vB != 1 && v0c != 1 && v0c != vB && v32 != 1 && v32 != vB && v32 != v0c &&
        vTail != 1 && vTail != vB && vTail != v0c && vVal != 1 && vVal != vB && vVal != v0c && vVal != vTail &&
        plB.base == .capabilityTarget 0 && plB.path == #[.field 0] &&
        sconstInt? P c0 == some 0 && sconstInt? P c32 == some 32 &&
        callArgsIs argsT effsT [1, v32] &&
        (match b.values[vB]? with | some vi => isCapTy P vi.ty | none => false) &&
        plL.base == .capabilityTarget vB && plL.path.isEmpty &&
        callArgsIs argsEf effsEf [vVal, 1, v0c, vTail] &&
        vEnd == vB &&
        abiFrameTailOk P U tailU tailN && encodeFieldStaticOk P U efU efN
      | _, _ => false
    | none => false
  | _, _ => false

/-- N-IR `core::abi::dynamic_payload_size<T>` for a static type (`IS_DYNAMIC == false` -> returns `0u256`). -/
def dynamicPayloadSizeStaticNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 4 &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some nb0, some nb2, some nb3 =>
      nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd _ eT =>
         vDyn < b.values.size && sconstBool? cDyn == some false && cnd.value == vDyn && eT.block == 2 && eT.args.isEmpty
       | _, _ => false) &&
      (match nb2.statements.toList, nb2.terminator with
       | [⟨_, .define vu1 (.const (.value .unit))⟩, ⟨_, .define vu2 (.forward fu)⟩], .goto t =>
         vu1 < b.values.size && vu2 < b.values.size && fu.value == vu1 && t.block == 3 && t.args.isEmpty
       | [], .goto t => t.block == 3 && t.args.isEmpty
       | _, _ => false) &&
      (match nb3.statements.toList, nb3.terminator with
       | [⟨_, .define vZ (.const c0)⟩], .return (some nr) =>
         vZ < b.values.size && sconstInt? P c0 == some 0 && nr.value == vZ
       | _, _ => false)
    | _, _, _ => false
  | none => false

/-- N-IR `<usize as core::num::Bounded>::max`: `bitnot_usize(0usize)`. -/
def boundedMaxUsizeNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 0 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vM (.call _ bnN argsM effsM)⟩],
        .return (some nr) =>
        vZ < b.values.size && vM < b.values.size &&
        sconstInt? P c0 == some 0 && callArgsIs argsM effsM [vZ] && nr.value == vM &&
        match P.funcs[bnN]? with
        | some f =>
          match f.kind with
          | .intrinsic (.numeric (.unary .bitNot)) ps res _ =>
            ps.size == 1 && P.types[ps[0]!]?.isSome && isIntTy P (unwrapViewTy P ps[0]!) 256 false && isIntTy P res 256 false
          | _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- N-IR `core::num::word_to_usize`: 1-statement `bitcast(arg0)`. -/
def wordToUsizeNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ bcN args1 effs1)⟩], .return (some nr) =>
        v1 < b.values.size && callArgsIs args1 effs1 [0] && nr.value == v1 &&
        match P.funcs[bcN]? with
        | some fn =>
          match fn.kind with
          | .intrinsic .bitcast ps res _ =>
            ps.size == 1 && P.types[ps[0]!]?.isSome && isIntTy P (unwrapViewTy P ps[0]!) 256 false && isIntTy P res 256 false
          | _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- N-IR `core::ptr::allocation_len`: checks `arg0 > Bounded::max() as u256` (always false for `u256`),
    then returns `word_to_usize(arg0)`. -/
def allocationLenNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 && b.blocks.size == 4 &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some nb0, some nb2, some nb3 =>
      nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vF (.forward f0)⟩,
          ⟨_, .define vMax (.call _ maxN argsM effsM)⟩,
          ⟨_, .define vCast (.scalarCast sc toTy)⟩,
          ⟨_, .define vCmp (.binary (.comp .gt) lC rC)⟩],
         .branch cnd _ eT =>
         vF < b.values.size && vMax < b.values.size && vCast < b.values.size && vCmp < b.values.size &&
         vF != 0 && vMax != 0 && vMax != vF && vCast != 0 && vCast != vF && vCmp != 0 &&
         callArgsIs argsM effsM [] && f0.value == 0 && boundedMaxUsizeNOk P maxN &&
         sc.value == vMax && isIntTy P toTy 256 false &&
         (match b.values[vF]?, b.values[vMax]?, b.values[vCast]? with
          | some viF, some viM, some viC =>
            isIntTy P viF.ty 256 false && isIntTy P viM.ty 256 false && isIntTy P viC.ty 256 false
          | _, _, _ => false) &&
         lC.value == vF && rC.value == vCast && cnd.value == vCmp && eT.block == 2 && eT.args.isEmpty
       | _, _ => false) &&
      (match nb2.statements.toList, nb2.terminator with
       | [⟨_, .define vu1 (.const (.value .unit))⟩, ⟨_, .define vu2 (.forward fu)⟩], .goto t =>
         vu1 < b.values.size && vu2 < b.values.size && vu1 != 0 && vu2 != 0 &&
         fu.value == vu1 && t.block == 3 && t.args.isEmpty
       | [], .goto t => t.block == 3 && t.args.isEmpty
       | _, _ => false) &&
      (match nb3.statements.toList, nb3.terminator with
       | [⟨_, .define vW (.call _ w2uN argsW effsW)⟩], .return (some nr) =>
         vW < b.values.size && callArgsIs argsW effsW [0] && nr.value == vW && wordToUsizeNOk P w2uN
       | _, _ => false)
    | _, _, _ => false
  | none => false

/-- Reuse M3's `Fe.Link2.fromRawPartsNOk` directly (`fromRawPartsN_sound`). -/
def memSliceFromRawPartsRefOk (P : Program) (gN : FuncId) : Bool :=
  Fe.Link2.fromRawPartsNOk P gN

/-- N-IR `core::ptr::MemBuffer::span#ref`: loads field 0 (`ptr`) and field 1 (`len`) from `capabilityTarget 0`,
    calls `MemSlice<u8>::from_raw_parts#ref`, yields the borrow, and ends it on resume. -/
def memBufferSpanRefOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 [0] && b.blocks.size == 2 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 3 | none => false) &&
    match b.blocks[0]?, b.blocks[1]? with
    | some nb0, some nb1 =>
      nb0.params.isEmpty && nb1.params.isEmpty &&
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vPtr (.load pl0 _)⟩,
          ⟨_, .define vLen (.load pl1 _)⟩,
          ⟨_, .define vSl (.call _ frpRefN argsSl effsSl)⟩],
         .yield yv resT =>
         vPtr < b.values.size && vLen < b.values.size && vSl < b.values.size &&
         vPtr != 0 && vLen != 0 && vLen != vPtr && vSl != 0 &&
         pl0.base == .capabilityTarget 0 && pl0.path == #[.field 0] &&
         pl1.base == .capabilityTarget 0 && pl1.path == #[.field 1] &&
         callArgsIs argsSl effsSl [vPtr, vLen] && yv.value == vSl && resT.block == 1 && resT.args.isEmpty &&
         memSliceFromRawPartsRefOk P frpRefN &&
         (match nb1.statements.toList, nb1.terminator with
          | [⟨_, .end vEnd⟩], .return none => vEnd == vSl
          | _, _ => false)
       | _, _ => false)
    | _, _ => false
  | none => false

/-- `<(T0,) as AbiSize>::payload_size`: U loads field 0, calls `dynamic_payload_size` (`0`), adds `32`. -/
def tuplePayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat)
    (expectedElem : Option Fe.Sonatina.Ty := none) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .objRef (.struct _))], b1), some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 1 | none => false) &&
    match arity, b1.body, b1.term, b.blocks[0]? with
    | 1,
      [⟨[(vProj, .objRef _)], .objProj (.struct tupP) (.var a0) [.imm 256 0]⟩,
       ⟨[(vVal, _)], .objLoad elemL (.var vProj')⟩,
       ⟨[(vDyn, .int 256)], .base (.call dynU [.var vVal'])⟩,
       ⟨[(vSum, .int 256)], .base (.bin .add (.imm 256 32) (.var vDyn'))⟩],
      .base (.ret [.var vSum']),
      some blk =>
      a0 == v0 && vProj' == vProj && vVal' == vVal && vDyn' == vDyn && vSum' == vSum &&
      U.structs.lookup tupP == some [elemL] && isWordOrStruct1U U elemL &&
      expectedElem.all (· == elemL) &&
      constZeroWordUOk U dynU && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vValN (.load pl _)⟩,
         ⟨_, .define vDynN (.call _ dynN argsD effsD)⟩,
         ⟨_, .define vSumN (.binary (.add .wrapping) lA rA)⟩],
        .return (some nr) =>
        v32 < b.values.size && vValN < b.values.size && vDynN < b.values.size && vSumN < b.values.size &&
        v32 != 0 && vValN != v32 && vDynN != v32 &&
        sconstInt? P c32 == some 32 && pl.base == .capabilityTarget 0 && pl.path == #[.field 0] &&
        callArgsIs argsD effsD [vValN] && lA.value == v32 && rA.value == vDynN && nr.value == vSumN &&
        (match b.values[v32]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
        dynamicPayloadSizeStaticNOk P dynN
      | _, _ => false
    | _, _, _, _ => false
  | _, _ => false

/-- `core::abi::abi_payload_size<Tuple>`: 1-call wrapper to `<Tuple as AbiSize>::payload_size`. -/
def abiPayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat)
    (expectedElem : Option Fe.Sonatina.Ty := none) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .objRef (.struct _))], b1), some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vR, .int 256)], .base (.call psU [.var a0])⟩], .base (.ret [.var vR']), some blk =>
      a0 == v0 && vR' == vR && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ psN args1 effs1)⟩], .return (some nr) =>
        v1 < b.values.size && callArgsIs args1 effs1 [0] && nr.value == v1 && tuplePayloadSizeOk P U psU psN arity expectedElem
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::encode_alloc<Sol, Tuple>`:
    U allocates temp obj for tuple, computes `abi_payload_size`, `allocation_len`, `MemBuffer::new`,
    `MemBuffer::ptr`, `AbiFrame::from_raw_parts`, calls `Tuple::encode`, returns `MemBuffer`. -/
def encodeAllocOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    b.entry == 0 && b.paramCount == 1 && b.roots.size == 3 && b.blocks.size == 1 && b.inputs.size == 1 &&
    simpleNoFlags b &&
    (match b.inputs[0]?, b.roots[0]?, b.roots[1]?, b.roots[2]? with
     | some i0, some r0, some r1, some r2 =>
       (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .root 0 &&
       P.types[r0.ty]?.isSome && !capTy P r0.ty &&
       (match r0.kind with | .localSlot _ | .paramPlace _ => true | _ => false) &&
       (match r1.kind with | .localSlot _ | .paramPlace _ => true | _ => false) &&
       (match r2.kind with | .localSlot _ | .paramPlace _ => true | _ => false)
     | _, _, _, _ => false) &&
    match f.params, f.blocks.head? with
    | [(v0, .struct tup0)], some b0 =>
      b0.phis.isEmpty &&
      match b0.body, b0.term with
      | [⟨[(vObj, .objRef (.struct _))], .objAlloc (.struct tup1)⟩,
         ⟨[], .objStore (.struct tup2) (.var vObj1) (.var a0)⟩],
        .base (.jump bid1) =>
        tup1 == tup0 && tup2 == tup0 &&
        vObj1 == vObj && a0 == v0 &&
        match U.structs.lookup tup0 with
        | some [elemTy] =>
          isWordOrStruct1U U elemTy &&
          match f.block? bid1 with
          | some b1 =>
            b1.phis.isEmpty &&
            match b1.body, b1.term with
            | [⟨[(vSz, .int 256)], .base (.call apsU [.var vObj2])⟩,
               ⟨[(vAl, .int 256)], .base (.call alenU [.var vSz1])⟩,
               ⟨[(vBuf, .struct _)], .base (.call mbNewU [.var vAl1])⟩,
               ⟨[(vPtr, .int 256)], .base (.call mbPtrU [.var vBuf1])⟩,
               ⟨[(vFrm, .struct _)], .base (.call frpU [.var vPtr1, .var vSz2])⟩,
               ⟨[], .base (.call encU [.var vObj3, .var vFrm1])⟩],
              .base (.ret [.var vBuf2]) =>
              vObj2 == vObj && vSz1 == vSz && vAl1 == vAl && vBuf1 == vBuf &&
              vPtr1 == vPtr && vSz2 == vSz && vObj3 == vObj && vFrm1 == vFrm && vBuf2 == vBuf && [v0, vObj, vSz, vAl, vBuf, vPtr, vFrm].Nodup &&
              allocationLenUOk U alenU &&
              match b.blocks[0]? with
              | some blk =>
                blk.params.isEmpty &&
                match blk.statements.toList, blk.terminator with
                | [⟨_, .define vM0 (.makeView plR0 .read)⟩,
                   ⟨_, .define vSzN (.call _ apsN argsSz effsSz)⟩,
                   ⟨_, .define vSzF (.forward fSz)⟩,
                   ⟨_, .define vAlN (.call _ alenN argsAl effsAl)⟩,
                   ⟨_, .define vBN (.call _ mbNewN argsB effsB)⟩,
                   ⟨_, .define vBF (.forward fB)⟩,
                   ⟨_, .store plR1 svB⟩,
                   ⟨sidD, .drop (.value vdB)⟩,
                   ⟨_, .define vM1 (.makeView plR1' .read)⟩,
                   ⟨_, .define vPN (.call _ mbPtrN argsP effsP)⟩,
                   ⟨_, .define vFN (.call _ frpN argsF effsF)⟩,
                   ⟨_, .store plR2 svF⟩,
                   ⟨_, .define vM0' (.makeView plR0' .read)⟩,
                   ⟨_, .define vM2 (.makeView plR2' .read)⟩,
                   ⟨_, .define vEnc (.call _ encN argsEnc effsEnc)⟩,
                   ⟨_, .define vRet (.load plRet _)⟩],
                  .return (some nr) =>
                  vM0 < b.values.size && vSzN < b.values.size && vSzF < b.values.size && vAlN < b.values.size &&
                  vBN < b.values.size && vBF < b.values.size && vM1 < b.values.size && vPN < b.values.size &&
                  vFN < b.values.size && vM0' < b.values.size && vM2 < b.values.size && vEnc < b.values.size &&
                  vRet < b.values.size &&
                  vAlN != vSzF && vBN != vSzF && vBF != vSzF && vM1 != vSzF && vPN != vSzF &&
                  vBF != vBN && vM2 != vM0' &&
                  isNoopDrop b sidD &&
                  plR0.base == .root 0 && plR0.path.isEmpty && callArgsIs argsSz effsSz [vM0] &&
                  fSz.value == vSzN && callArgsIs argsAl effsAl [vSzF] && callArgsIs argsB effsB [vAlN] &&
                  fB.value == vBN && plR1.base == .root 1 && plR1.path.isEmpty && svB.value == vBF &&
                  vdB == vBN && plR1'.base == .root 1 && plR1'.path.isEmpty && callArgsIs argsP effsP [vM1] &&
                  callArgsIs argsF effsF [vPN, vSzF] &&
                  plR2.base == .root 2 && plR2.path.isEmpty && svF.value == vFN &&
                  plR0'.base == .root 0 && plR0'.path.isEmpty &&
                  plR2'.base == .root 2 && plR2'.path.isEmpty &&
                  callArgsIs argsEnc effsEnc [vM0', vM2] &&
                  plRet.base == .root 1 && plRet.path.isEmpty && nr.value == vRet &&
                  allocationLenNOk P alenN &&
                  abiPayloadSizeOk P U apsU apsN arity (some elemTy) &&
                  memBufferNewOk P U mbNewU mbNewN &&
                  memBufferPtrOk P U mbPtrU mbPtrN &&
                  abiFrameFromRawPartsOk P U frpU frpN &&
                  tupleEncodeOk P U encU encN arity (some elemTy)
                | _, _ => false
              | none => false
            | _, _ => false
          | none => false
        | _ => false
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- `std::evm::effects::encode_abi_payload<Tuple>`: 1-call wrapper to `encode_alloc<Sol, Tuple>`. -/
def encodeAbiPayloadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .struct _)], b1), some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vR, .struct _)], .base (.call eaU [.var a0])⟩], .base (.ret [.var vR']), some blk =>
      a0 == v0 && vR' == vR && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ eaN args1 effs1)⟩], .return (some nr) =>
        v1 < b.values.size && callArgsIs args1 effs1 [0] && nr.value == v1 && encodeAllocOk P U eaU eaN arity
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-! ## Section 4: `log0..log4`, `Event::emit`, and `Log::emit` wrapper -/

def logBuiltinOf : Nat → Option Builtin
  | 0 => some .Log0
  | 1 => some .Log1
  | 2 => some .Log2
  | 3 => some .Log3
  | 4 => some .Log4
  | _ => none

/-- `<std::evm::effects::Evm as std::evm::effects::Log>::logK` for `k ∈ {0, 1, 2, 3, 4}`:
    - U: `params = [vSlice : objref<@slice>, t_0..t_{k-1} : i256]`,
      `v_p = call ptrFn vSlice; v_l = call lenFn vSlice; evm_log k [v_p, v_l, t_0..t_{k-1}]; return`
    - N: `inputs = [evm (erased cap), slice (view), t_0..t_{k-1}]`,
      `call ptrFn(1); call lenFn(1); scalarCast u256; call Builtin.LogK(ptr, len, t_0..t_{k-1}); return ()`. -/
def logKOk (P : Program) (U : HModule) (k : Nat) (gU : String) (gN : FuncId) : Bool :=
  match logBuiltinOf k, uSingleBlock? U gU, bodyOf P gN with
  | some logBi, some (vSlice :: topicParams, b1), some b =>
    (vSlice.2 matches .objRef (.struct _)) &&
    topicParams.length == k &&
    topicParams.all (fun p => p.2 == .int 256) &&
    simpleBody P b (k + 2) [0, 1] && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vPtr, .int 256)], .base (.call ptrU [.var aS0])⟩,
       ⟨[(vLen, .int 256)], .base (.call lenU [.var aS1])⟩,
       ⟨[], .base (.evm (.log k') evmArgs)⟩],
      .base (.ret []),
      some blk =>
      aS0 == vSlice.1 && aS1 == vSlice.1 && k' == k &&
      evmArgs == (.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)) &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define np (.call _ ptrN argsP effsP)⟩,
         ⟨_, .define nl (.call _ lenN argsL effsL)⟩,
         ⟨_, .define nl256 (.scalarCast sc toTy)⟩,
         ⟨_, .define nlog (.call _ logN logArgs logEffs)⟩],
        .return none =>
        np < b.values.size && nl < b.values.size && nl256 < b.values.size && nlog < b.values.size &&
        np >= k + 2 && nl >= k + 2 && nl256 >= k + 2 && nl != np && nl256 != np &&
        callArgsIs argsP effsP [1] && callArgsIs argsL effsL [1] && logEffs.isEmpty &&
        sc.value == nl && isIntTy P toTy 256 false && (match b.values[nl]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
        (match P.funcs[logN]? with
         | some fn =>
           match fn.kind with
           | .intrinsic (.builtin bi) ps _ _ =>
             bi == logBi && ps.size == k + 2 && ps.all (fun p => P.types[p]?.isSome) &&
             isPtrTy P (unwrapViewTy P ps[0]!) &&
             (List.range (k + 1)).all (fun j => isIntTy P (unwrapViewTy P ps[j + 1]!) 256 false)
           | _ => false
         | none => false) &&
        logArgs.toList.map (·.value) == (np :: nl256 :: (List.range k).map (· + 2)) &&
        memSliceFieldOk P U 0 ptrU ptrN && memSliceFieldOk P U 1 lenU lenN
      | _, _ => false
    | _, _, _ => false
  | _, _, _ => false

/-- `<Address as TopicValue>::as_topic` (or any 1-field `u256` struct `extract_value v0 0`). -/
def asTopicStruct1Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .struct _)], b1), some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    (match b.values[0]? with | some vi => isCapViewStruct P vi.ty 1 | none => false) &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vP, .int 256)], .extractConst (.var a0) 0⟩], .base (.ret [.var vP']), some blk =>
      a0 == v0 && vP' == vP && blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.load pl _)⟩], .return (some nr) =>
        v1 < b.values.size && pl.base == .capabilityTarget 0 && pl.path == #[.field 0] && nr.value == v1
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- Descriptor extracted from a verified `<Event as Event>::emit<Evm>` function. -/
structure EventEmitSpec where
  topicsCount : Nat
  dataArity : Nat
  sigTopic? : Option Nat
  indexedFields : List Nat
  dataFields : List Nat
  logFnU : String
  logFnN : FuncId
  encFnU : String
  encFnN : FuncId
  deriving Repr, BEq

/-- Match the topic-extraction prefix of block 2 in U's `<Event as Event>::emit<Evm>`:
    each indexed topic is `v_f = extract_value v0 fieldIdx; v_t = call asTopicU v_f` (or direct `v_t = extract_value v0 fieldIdx`).
    Returns `(indexedFieldIndices, topicVars, asTopicUs, trailingCall)`. -/
def matchEmitTopicsU (v0 : Nat) : List HStmt → Option (List (Nat × Nat × Nat × Option String) × HStmt)
  | [last] => some ([], last)
  | ⟨[(vF, _)], .extractConst (.var a0) fidx⟩ ::
    ⟨[(vT, .int 256)], .base (.call atU [.var vF'])⟩ :: rest =>
    if a0 == v0 && vF' == vF then
      (matchEmitTopicsU v0 rest).map fun (ts, last) => ((fidx, vF, vT, some atU) :: ts, last)
    else none
  | ⟨[(vT, .int 256)], .extractConst (.var a0) fidx⟩ :: rest =>
    if a0 == v0 then
      (matchEmitTopicsU v0 rest).map fun (ts, last) => ((fidx, vT, vT, none) :: ts, last)
    else none
  | _ => none

/-- Match the 4-statement indexed-topic extraction groups in N's `<Event as Event>::emit<Evm>`:
    `v_f = projectValue v0 [field fidx]; store root_r v_f; v_mv = makeView root_r; v_t = call asTopicN v_mv`. -/
def matchEmitTopicsN (nextRoot : Nat) : List Statement → Option (List (Nat × ValueId × FuncId × ValueId × ValueId) × List Statement)
  | ⟨_, .define vF (.projectValue pv pvPath)⟩ ::
    ⟨_, .store plS sv⟩ ::
    ⟨_, .define vMv (.makeView plV .read)⟩ ::
    ⟨_, .define vT (.call _ atN argsT effsT)⟩ :: rest =>
    match pvPath.toList with
    | [.field fidx] =>
      if pv.value == 0 && plS.base == .root nextRoot && plS.path.isEmpty && sv.value == vF &&
         plV.base == .root nextRoot && plV.path.isEmpty && callArgsIs argsT effsT [vMv] then
        (matchEmitTopicsN (nextRoot + 1) rest).map fun (ts, rem) => ((fidx, vT, atN, vF, vMv) :: ts, rem)
      else some ([], ⟨0, .end 0⟩ :: rest)
    | _ => some ([], ⟨0, .end 0⟩ :: rest)
  | rem => some ([], rem)

/-- Check that a linear jump chain in `f` reaches a `return` block with empty bodies and no phis. -/
def reachesEmptyRet (f : HFunc) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, bid =>
    match f.block? bid with
    | none => false
    | some b =>
      if !b.phis.isEmpty || !b.body.isEmpty then false
      else
        match b.term with
        | .base (.ret []) => true
        | .base (.jump nxt) => reachesEmptyRet f fuel nxt
        | _ => false

/-- Check `<Event as std::evm::event::Event>::emit<std::evm::effects::Evm>` on both U and N:
    Covers `FeERC20` (`Transfer`, `Approval` — `log3`), `WETH9` (`Deposit`, `Withdrawal` — `log2`;
    `Transfer`, `Approval` — `log3`), and general `0..4`-topic events with `1` static-word payload field! -/
def eventEmitOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option EventEmitSpec :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params with
    | [(v0, .struct _)] =>
      match f.blocks.head? with
      | none => none
      | some b0 =>
        if !b0.phis.isEmpty then none else
        match b0.body with
        | [⟨[(vSlice, .objRef (.struct slName))], .objAlloc (.struct slName2)⟩] =>
          if slName != slName2 then none else
          if U.structs.lookup slName != some [.int 256, .int 256] then none else
          match b0.term with
          | .base (.jump bid1) =>
            match f.block? bid1 with
            | none => none
            | some b1 =>
              if !b1.phis.isEmpty then none else
              match b1.body with
              | [⟨[(vD, _)], .extractConst (.var a0d) dFieldU⟩,
                 ⟨[(vTup, .struct _)], .aggMake (.struct _) [.op (.var vD')]⟩,
                 ⟨[(vBuf, .struct _)], .base (.call encU [.var vTup'])⟩] =>
                if !(a0d == v0 && vD' == vD && vTup' == vTup && vBuf != v0 && vBuf != vSlice && vD != v0 && vD != vSlice && vTup != v0 && vTup != vSlice) then none else
                match b1.term with
                | .base (.jump bid3) =>
                  match f.block? bid3 with
                  | none => none
                  | some b3 =>
                    if !b3.phis.isEmpty then none else
                    match b3.body with
                    | [⟨[(vBPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
                       ⟨[(vBLen, .int 256)], .extractConst (.var vBuf2) 1⟩] =>
                      if !(vBuf1 == vBuf && vBuf2 == vBuf && vBPtr != vBuf && vBPtr != v0 && vBPtr != vSlice &&
                           vBLen != vBPtr && vBLen != v0 && vBLen != vSlice) then none else
                      match b3.term with
                      | .base (.jump bid5) =>
                        match f.block? bid5 with
                        | none => none
                        | some b5 =>
                          if !b5.phis.isEmpty then none else
                          match b5.body with
                          | [⟨[(vSlVal, .struct slName3)], .aggMake (.struct slName4) [.op (.var vBPtr'), .op (.var vBLen')]⟩,
                             ⟨[], .objStore (.struct slName5) (.var vSlice1) (.var vSlVal')⟩] =>
                            if !(slName3 == slName && slName4 == slName && slName5 == slName &&
                                 vBPtr' == vBPtr && vBLen' == vBLen && vSlice1 == vSlice && vSlVal' == vSlVal &&
                                 vSlVal != v0 && vSlVal != vSlice) then none else
                            match b5.term with
                            | .base (.jump bid4) =>
                              match f.block? bid4 with
                              | none => none
                              | some b4 =>
                                if !(b4.phis.isEmpty && b4.body.isEmpty) then none else
                                match b4.term with
                                | .base (.jump bid2) =>
                                  match f.block? bid2 with
                                  | none => none
                                  | some b2 =>
                                    if !b2.phis.isEmpty then none else
                                    match b2.term with
                                    | .base (.jump bid7) =>
                                      if !reachesEmptyRet f 8 bid7 then none else
                                      match matchEmitTopicsU v0 b2.body with
                                      | none => none
                                      | some (uTopics, lastStmt) =>
                                        match lastStmt with
                                        | ⟨[], .base (.call logU (.var vSlice2 :: topicOpsU))⟩ =>
                                          if vSlice2 != vSlice then none else
                                          let k := topicOpsU.length
                                          if k > 4 then none else
                                          let (sigTopic?, idxOpsU) : Option Nat × List Fe.Sonatina.Operand :=
                                            match topicOpsU with
                                            | .imm 256 sig :: rest => (some sig, rest)
                                            | rest => (none, rest)
                                          if (match sigTopic? with | some sig => decide (sig >= 2 ^ 256) | none => false) then none else
                                          if idxOpsU != uTopics.map (fun (_, _, vT, _) => .var vT) then none else
                                          let uAllTopicVars := v0 :: vSlice :: uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT])
                                          if !uAllTopicVars.Nodup then none else
                                          if !(b.entry == 0 && b.paramCount == 2 && b.blocks.size == 1 && b.inputs.size == 2 &&
                                               simpleNoFlags b && 2 ≤ b.values.size) then none else
                                          match b.inputs[0]?, b.inputs[1]?, b.values[0]?, b.values[1]? with
                                          | some in0, some in1, some vi0, some vi1 =>
                                            if !((match in0.input with | .param 0 _ false => true | _ => false) && in0.target == .value 0 &&
                                                 (match in1.input with | .param 1 _ false => true | _ => false) && in1.target == .value 1 &&
                                                 P.types[vi0.ty]?.isSome && P.types[vi1.ty]?.isSome &&
                                                 !capTy P vi0.ty && capTy P vi1.ty) then none else
                                            match b.blocks[0]? with
                                            | none => none
                                            | some nb0 =>
                                              if !nb0.params.isEmpty then none else
                                              match nb0.terminator with
                                              | .return none =>
                                                match nb0.statements.toList with
                                                | ⟨_, .define nvD (.projectValue npvD pvPathD)⟩ ::
                                                  ⟨_, .define nvTup (.aggregateMake _ tupFields)⟩ ::
                                                  ⟨_, .define nvBuf (.call _ encN argsEnc effsEnc)⟩ ::
                                                  ⟨_, .store plR0 svBuf⟩ ::
                                                  ⟨_, .define nvMv0 (.makeView plR0' .read)⟩ ::
                                                  ⟨_, .define nvSpan (.call _ spanN argsSpan effsSpan)⟩ :: afterSpan =>
                                                  if !(nvD < b.values.size && nvTup < b.values.size && nvBuf < b.values.size &&
                                                       nvMv0 < b.values.size && nvSpan < b.values.size &&
                                                       nvD >= 2 && nvTup >= 2 && nvBuf >= 2 && nvMv0 >= 2 && nvSpan >= 2 &&
                                                       npvD.value == 0 && projFieldIs pvPathD dFieldU && argVals tupFields == [nvD] &&
                                                       callArgsIs argsEnc effsEnc [nvTup] &&
                                                       plR0.base == .root 0 && plR0.path.isEmpty && svBuf.value == nvBuf &&
                                                       plR0'.base == .root 0 && plR0'.path.isEmpty && callArgsIs argsSpan effsSpan [nvMv0] &&
                                                       memBufferSpanRefOk P spanN) then none else
                                                  let (sigValN?, afterSig) : Option ValueId × List Statement :=
                                                    match sigTopic?, afterSpan with
                                                    | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: rest =>
                                                      if nvSig < b.values.size && nvSig >= 2 && nvSig != nvSpan && sconstInt? P cSig == some sig then
                                                        (some nvSig, rest)
                                                      else (none, afterSpan)
                                                    | _, rest => (none, rest)
                                                  if sigTopic?.isSome != sigValN?.isSome then none else
                                                  match matchEmitTopicsN 1 afterSig with
                                                  | none => none
                                                  | some (nTopics, afterTopics) =>
                                                    if nTopics.length != uTopics.length then none else
                                                    if b.roots.size != 1 + nTopics.length then none else
                                                    if !b.roots.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) then none else
                                                    match b.roots[0]? with
                                                    | none => none
                                                    | some rt0 =>
                                                      match P.types[rt0.ty]? with
                                                      | none => none
                                                      | some mbInfo =>
                                                        match mbInfo.dropImpl with
                                                        | none => none
                                                        | some gDropMb =>
                                                          if !(mbInfo.dropGlue && Fe.Link2.memBufferDropNOk P gDropMb rt0.ty) then none else
                                                          if !(match b.values[nvSpan]? with | some vi => isCapTy P vi.ty | none => false) then none else
                                                          let topicsMatch := (uTopics.zip nTopics).all fun ((fU, _, _, atU?), (fN, vT, atN, vF, vMv)) =>
                                                            fU == fN && vT < b.values.size && vF < b.values.size && vMv < b.values.size &&
                                                            vT >= 2 && vF >= 2 && vMv >= 2 && vT != nvSpan && vF != nvSpan && vMv != nvSpan &&
                                                            (match sigValN? with | some vs => vT != vs && vF != vs && vMv != vs | none => true) &&
                                                            match atU? with
                                                            | some atU => asTopicStruct1Ok P U atU atN
                                                            | none => false
                                                          if !topicsMatch then none else
                                                          let nTopicVars := nTopics.map (fun (_, vT, _, _, _) => vT)
                                                          let nAllVars := nvSpan :: (match sigValN? with | some vs => [vs] | none => []) ++
                                                            nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT])
                                                          if !nAllVars.Nodup then none else
                                                          match afterTopics with
                                                          | [⟨_, .define nvSl (.makeView plSl .read)⟩,
                                                             ⟨_, .define nvLog (.call _ logN logArgsN logEffsN)⟩,
                                                             ⟨_, .end nvEnd⟩,
                                                             ⟨sidDrop, .drop (.place plDrop)⟩] =>
                                                            if !(nvSl < b.values.size && nvLog < b.values.size && nvSl >= 2 && nvSl != nvSpan &&
                                                                 logEffsN.isEmpty &&
                                                                 !nTopicVars.contains nvSl &&
                                                                 (match sigValN? with | some vs => nvSl != vs | none => true) &&
                                                                 plSl.base == .capabilityTarget nvSpan && plSl.path.isEmpty &&
                                                                 nvEnd == nvSpan && plDrop.base == .root 0 && plDrop.path.isEmpty && plDrop.ty == rt0.ty) then none else
                                                            let dropOk : Bool :=
                                                              match b.drops with
                                                              | some d =>
                                                                d.flags.isEmpty && d.updates.isEmpty &&
                                                                match d.drops.find? (·.statement == sidDrop) with
                                                                | some di => di.parts == #[⟨#[], #[]⟩]
                                                                | none => false
                                                              | none => false
                                                            if !dropOk then none else
                                                            let expectedTopicValsN :=
                                                              (match sigValN? with | some v => [v] | none => []) ++ nTopicVars
                                                            if logArgsN.toList.map (·.value) != (1 :: nvSl :: expectedTopicValsN) then none else
                                                            if !encodeAbiPayloadOk P U encU encN 1 then none else
                                                            if !logKOk P U k logU logN then none else
                                                            some {
                                                              topicsCount := k
                                                              dataArity := 1
                                                              sigTopic? := sigTopic?
                                                              indexedFields := nTopics.map (·.1)
                                                              dataFields := [dFieldU]
                                                              logFnU := logU
                                                              logFnN := logN
                                                              encFnU := encU
                                                              encFnN := encN
                                                            }
                                                          | _ => none
                                                | _ => none
                                              | _ => none
                                          | _, _, _, _ => none
                                        | _ => none
                                    | _ => none
                                | _ => none
                            | _ => none
                          | _ => none
                      | _ => none
                    | _ => none
                | _ => none
              | _ => none
          | _ => none
        | _ => none
    | _ => none
  | _, _ => none

/-- `std::evm::effects::Log::emit<std::evm::effects::Evm, Event>` (`emit__g*`):
    - U: `block0: jump b1; b1: call eventEmitU v0; return`
    - N: `borrow mut (capabilityTarget 0, []); forward v1; call eventEmitN(v3, v2); end v2; return ()`.
    Returns `some (eventEmitU, eventEmitN)`. -/
def logEmitWrapperOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option (String × FuncId) := do
  let (params, b1) ← uSingleBlock? U gU
  let b ← bodyOf P gN
  let [(v0, .struct _)] := params | none
  let [⟨[], .base (.call emitU [.var a0])⟩] := b1.body | none
  if !(a0 == v0 && b1.term == .base (.ret [])) then none
  if !(b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2) then none
  let nb0 ← b.blocks[0]?
  let [⟨_, .define v2 (.borrow plB .mut _)⟩,
       ⟨_, .define v3 (.forward f1)⟩,
       ⟨_, .define _ (.call _ emitN argsEm effsEm)⟩,
       ⟨_, .end vEnd⟩] := nb0.statements.toList | none
  if !(nb0.terminator == .return none &&
       plB.base == .capabilityTarget 0 && plB.path.isEmpty &&
       f1.value == 1 && callArgsIs argsEm effsEm [v3, v2] && vEnd == v2) then none
  pure (emitU, emitN)

end Fe.Link2.Events
