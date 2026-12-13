import Fe.Sonatina.Link2.EventsLog

/-!
# Link 2 M4: Decidable structural checkers for Event emission (`log0..log4`) and ABI payload encoding

Purely additive, kernel-decidable structural matchers (`HFunc` + `Fe.IR.Body` + `Fe.IR.Program`)
for the entire Fe event emission chain:
- `zeroBytesOk`, `memBufferNewOk` (`MemBuffer::new` / `new_uninit` / `alloc_bytes` / `zero_bytes`)
- `ptrOffsetOk`, `castPtrOk`, `abiStoreWordOk`
- `abiFrameFromRawPartsOk`, `abiFrameSliceOk`, `abiFrameTailOk`, `abiFrameStoreWordOk`
- `scalarEncodeOk` (`u256`, `bool`, `u8..u128`, 1-field wrapper structs like `Address`)
- `encodeFieldStaticOk`, `tupleEncodeOk`, `tuplePayloadSizeOk`, `abiPayloadSizeOk`
- `encodeAllocOk`, `encodeAbiPayloadOk`
- `logKOk` (`<Evm as Log>::log0` .. `log4`, parameterized by `k ∈ {0, 1, 2, 3, 4}`)
- `eventEmitOk` (`<Event as Event>::emit<Evm>`, parameterized over `0..4` topics and `0..N` static-word data fields)
- `logEmitWrapperOk` (`std::evm::effects::Log::emit<Evm, Event>`, i.e., `emit__g*`)

Unit-tested against the actual `FeERC20` (`Transfer`, `Approval`) and `WETH9` (`Deposit`, `Withdrawal`,
`Transfer`, `Approval`) compiled artifacts.
-/

namespace Fe.Link2.Events

open Fe.IR Fe.Sonatina
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule)

/-! ## Small U-IR and N-IR matching helpers -/

def bodyOf (P : Program) (fid : FuncId) : Option Body :=
  match P.funcs[fid]? with
  | some f =>
    match f.kind with
    | .body _ _ _ _ b => some b
    | _ => none
  | none => none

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
def sconstInt? : SConst → Option Nat
  | .value (.int _ lit) | .ref _ _ (some (.int _ lit)) =>
    if lit.val ≥ 0 then some lit.val.toNat else none
  | _ => none

/-- Extract a boolean constant value from a `Fe.IR.SConst` (direct or const-ref). -/
def sconstBool? : SConst → Option Bool
  | .value (.bool _ bv) | .ref _ _ (some (.bool _ bv)) => some bv
  | _ => none

def isIntTy (P : Program) (ty : TypeId) (bits : Nat) (signed : Bool) : Bool :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .int b s => b == bits && s == signed
    | _ => false
  | none => false

/-- Entry block of a 2-block U function (`block0: jump b1; b1: body, term`), returning `(params, b1)`. -/
def uSingleBlock? (U : HModule) (gU : String) : Option (List (Nat × Ty) × HBlock) := do
  let f ← U.func? gU
  let b0 ← f.blocks.head?
  if !b0.phis.isEmpty || !b0.body.isEmpty then none
  match b0.term with
  | .base (.jump bid) =>
    let b1 ← f.block? bid
    if !b1.phis.isEmpty then none
    pure (f.params, b1)
  | _ => none

/-- Check `g` in `U` is a 1-arg identity function (`block0: jump b1; b1: return v0`). -/
def idWordUOk (U : HModule) (gU : String) : Bool :=
  match uSingleBlock? U gU with
  | some ([(v0, .int 256)], b1) =>
    b1.body.isEmpty && b1.term == .base (.ret [.var v0])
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

/-- Check `g` in `U` is `word_to_usize` (identity on `i256`) and in `N` is a 1-arg bitcast wrapper. -/
def wordToUsizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  if !idWordUOk U gU then false
  else
    match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.call _ bc #[a0] #[])⟩], .return (some r) =>
          isBitcast P bc && a0.value == 0 && r.value == v1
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
    b.roots.isEmpty && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v0 (.const c)⟩, ⟨_, .define _ (.call _ pc #[a0] #[])⟩], .unreachable =>
        sconstInt? c == some 50 && a0.value == v0 && builtinOf P pc == some .PanicCode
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
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define _ (.call _ zm #[a0, a1] #[])⟩], .return none =>
          builtinOf P zm == some .ZeroMem && a0.value == 0 && a1.value == 1
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::ptr::alloc_bytes`: U checks `gt v0 (2^64 - 1)` -> `Panic(65)`, else `evm_malloc v0; ptr_to_int; return`. -/
def allocBytesUOk (U : HModule) (gU : String) : Bool :=
  match uSingleBlock? U gU with
  | some ([(v0, .int 256)], b1) =>
    match b1.body, b1.term with
    | [⟨[(vC, .int 1)], .base (.cmp .gt (.var a0) (.imm 256 max64))⟩],
      .base (.br (.var vC') bPanic bOk) =>
      a0 == v0 && max64 == 2 ^ 64 - 1 && vC' == vC &&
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
          | .base (.jump bAlloc) =>
            match f.block? bAlloc with
            | some ba =>
              ba.phis.isEmpty &&
              match ba.body, ba.term with
              | [⟨[(vP, .ptr (.int 8))], .base (.malloc (.var a1))⟩,
                 ⟨[(vI, .int 256)], .base (.cast .ptrToInt (.var vP') (.int 256))⟩],
                .base (.ret [.var vI']) =>
                a1 == v0 && vP' == vP && vI' == vI
              | _, _ => false
            | none => false
          | _ => false
        | _, _ => false
      | none => false
    | _, _ => false
  | _ => false

/-- `core::ptr::MemBuffer::new_uninit`: U `v2 = call alloc_bytes v0; v3 = agg.make @buf v2 v0 v0; return v3`. -/
def newUninitOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .int 256)], b1) =>
      match b1.body, b1.term with
      | [⟨[(vP, .int 256)], .base (.call allocU [.var a0])⟩,
         ⟨[(vB, .struct _)], .aggMake (.struct _) [.op (.var vP'), .op (.var a1), .op (.var a2)]⟩],
        .base (.ret [.var vB']) =>
        a0 == v0 && vP' == vP && a1 == v0 && a2 == v0 && vB' == vB && allocBytesUOk U allocU
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.call _ _ #[a0] #[])⟩,
           ⟨_, .define v2 (.forward f1)⟩,
           ⟨_, .define v3 (.forward f2)⟩,
           ⟨_, .define v4 (.aggregateMake _ #[m0, m1, m2])⟩],
          .return (some r) =>
          a0.value == 0 && f1.value == 0 && f2.value == 0 &&
          m0.value == v1 && m1.value == v2 && m2.value == v3 && r.value == v4
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::ptr::MemBuffer::new`: U `v2 = call new_uninit v0; v4 = extract_value v2 0; call zero_bytes v4 v0; return v2`. -/
def memBufferNewOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256)], b1), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vBuf, .struct _)], .base (.call nuU [.var a0])⟩,
       ⟨[(vPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
       ⟨[], .base (.call zbU [.var vPtr', .var a1])⟩],
      .base (.ret [.var vBuf2]),
      some blk =>
      a0 == v0 && vBuf1 == vBuf && vPtr' == vPtr && a1 == v0 && vBuf2 == vBuf &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ nuN #[na0] #[])⟩,
         ⟨_, .define v2 (.forward nf)⟩,
         ⟨_, .drop (.value vd)⟩,
         ⟨_, .define v3 (.projectValue pv #[.field 0])⟩,
         ⟨_, .define _ (.call _ zbN #[np, nl] #[])⟩],
        .return (some nr) =>
        na0.value == 0 && nf.value == v1 && vd == v1 && pv.value == v2 &&
        np.value == v3 && nl.value == 0 && nr.value == v2 &&
        newUninitOk P U nuU nuN && zeroBytesOk P U zbU zbN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::MemBuffer::ptr`: U `extract_value v0 0; return`; N `load (capabilityTarget 0) [.field 0]`. -/
def memBufferPtrOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .struct _)], b1) =>
      match b1.body, b1.term with
      | [⟨[(vP, .int 256)], .extractConst (.var a0) 0⟩], .base (.ret [.var vP']) =>
        a0 == v0 && vP' == vP
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.load pl _)⟩], .return (some nr) =>
          pl.base == .capabilityTarget 0 && pl.path == #[.field 0] && nr.value == v1
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::ptr::MemSlice<u8>::ptr` (`fidx = 0`) and `::len` (`fidx = 1`):
    U `v3 = obj.proj v0 fidx; v4 = obj.load v3; return v4`; N `load (capabilityTarget 0) [.field fidx]`. -/
def memSliceFieldOk (P : Program) (U : HModule) (fidx : Nat) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .objRef (.struct _))], b1) =>
      match b1.body, b1.term with
      | [⟨[(vProj, .objRef (.int 256))], .objProj _ (.var a0) [.imm 256 idx]⟩,
         ⟨[(vVal, .int 256)], .objLoad _ (.var vProj')⟩],
        .base (.ret [.var vVal']) =>
        a0 == v0 && idx == fidx && vProj' == vProj && vVal' == vVal
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.load pl _)⟩], .return (some nr) =>
          pl.base == .capabilityTarget 0 && pl.path == #[.field fidx] && nr.value == v1
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::ptr::allocation_len`: U checks `gt v0 (2^256 - 1)` -> `Panic(65)` (unreachable), else `word_to_usize v0`. -/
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
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vOff, .int 256)], .base (.call wtuU [.var a1])⟩,
       ⟨[(vRes, .int 256)], .base (.bin .add (.var a0) (.var vOff'))⟩],
      .base (.ret [.var vRes']),
      some blk =>
      a1 == v1 && a0 == v0 && vOff' == vOff && vRes' == vRes &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v2 (.call _ wtuN #[na1] #[])⟩,
         ⟨_, .define v3 (.call _ pobN #[na0, noff] #[])⟩],
        .return (some nr) =>
        na1.value == 1 && na0.value == 0 && noff.value == v2 && nr.value == v3 &&
        builtinOf P pobN == some .PtrOffsetBytes && wordToUsizeOk P U wtuU wtuN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::cast<u8, u256>`: U `return v0`; N `forward v0; pointerCast; return`. -/
def castPtrOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  let uOk := idWordUOk U gU
  let nOk := match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.forward f0)⟩,
           ⟨_, .define v2 (.pointerCast pc _)⟩],
          .return (some nr) =>
          f0.value == 0 && pc.value == v1 && nr.value == v2
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::abi::store_word`: U `v4 = call cast v0; mstore v4 v1 i256; return`;
    N `call ToBigEndian(v1); call cast(v0); store (deref _) _; const unit; return ()`. -/
def abiStoreWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .int 256), (v1, .int 256)], b1), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vCast, .int 256)], .base (.call castU [.var a0])⟩,
       ⟨[], .base (.mstore (.var vCast') (.var a1) (.int 256))⟩],
      .base (.ret []),
      some blk =>
      a0 == v0 && vCast' == vCast && a1 == v1 &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vBe (.call _ toBeN #[na1] #[])⟩,
         ⟨_, .define vCp (.call _ castN #[na0] #[])⟩,
         ⟨_, .store pl sval⟩,
         ⟨_, .define _ (.const (.value .unit))⟩],
        .return none =>
        na1.value == 1 && na0.value == 0 &&
        pl.base == .deref vCp && pl.path.isEmpty && sval.value == vBe &&
        builtinOf P toBeN == some .ToBigEndian && castPtrOk P U castU castN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-! ## Section 2: `AbiFrame` helpers (`from_raw_parts`, `slice`, `tail`, `store_word`) -/

/-- `core::abi::AbiFrame::from_raw_parts`: U `agg.make @frame v0 v1; return`; N `forward; forward; aggregateMake`. -/
def abiFrameFromRawPartsOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .int 256), (v1, .int 256)], b1) =>
      match b1.body, b1.term with
      | [⟨[(vF, .struct _)], .aggMake (.struct _) [.op (.var a0), .op (.var a1)]⟩],
        .base (.ret [.var vF']) =>
        a0 == v0 && a1 == v1 && vF' == vF
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
      match b.blocks[0]? with
      | some blk =>
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v2 (.forward f0)⟩,
           ⟨_, .define v3 (.forward f1)⟩,
           ⟨_, .define v4 (.aggregateMake _ #[m0, m1])⟩],
          .return (some nr) =>
          f0.value == 0 && f1.value == 1 && m0.value == v2 && m1.value == v3 && nr.value == v4
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `core::abi::AbiFrame::slice`: checks bounds `(off > len || n > len - off)` -> `index_out_of_bounds`,
    else `ptr_offset ptr off; agg.make (ptr', n); return`. -/
def abiFrameSliceOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, .struct _), (v1, .int 256), (v2, .int 256)], b1), some b, some f =>
    let uOk :=
      match b1.body, b1.term with
      | [⟨[(vLen1, .int 256)], .extractConst (.var a0) 1⟩,
         ⟨[(vC1, .int 1)], .base (.cmp .gt (.var a1) (.var vLen1'))⟩],
        .base (.br (.var vC1') bOob bChk2) =>
        a0 == v0 && a1 == v1 && vLen1' == vLen1 && vC1' == vC1 &&
        match f.block? bOob, f.block? bChk2 with
        | some boob, some bchk2 =>
          boob.phis.isEmpty &&
          (match boob.body, boob.term with
           | [⟨[], .base (.call oobU [])⟩], .base .unreachable => indexOobUOk U oobU
           | _, _ => false) &&
          bchk2.phis.isEmpty &&
          match bchk2.body, bchk2.term with
          | [⟨[(vLen2, .int 256)], .extractConst (.var a0') 1⟩,
             ⟨[(vRem, .int 256)], .base (.bin .sub (.var vLen2') (.var a1'))⟩,
             ⟨[(vC2, .int 1)], .base (.cmp .gt (.var a2) (.var vRem'))⟩],
            .base (.br (.var vC2') bOob' bJoin) =>
            a0' == v0 && vLen2' == vLen2 && a1' == v1 && a2 == v2 && vRem' == vRem &&
            vC2' == vC2 && bOob' == bOob &&
            match f.block? bJoin with
            | some bj =>
              bj.phis.isEmpty && bj.body.isEmpty &&
              match bj.term with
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
                    -- Check N-side matches `poN` and `oobN`
                    (b.roots.isEmpty && b.blocks.size == 5 && b.inputs.size == 3 &&
                     match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]?, b.blocks[4]? with
                     | some nb0, some nb1, some nb2, some nb3, some nb4 =>
                       (match nb0.statements.toList, nb0.terminator with
                        | [⟨_, .define _ (.forward _)⟩,
                           ⟨_, .define _ (.load pl _)⟩,
                           ⟨_, .define vc (.binary (.comp .gt) _ _)⟩],
                          .branch cnd t1 e1 =>
                          pl.base == .capabilityTarget 0 && pl.path == #[.field 1] &&
                          cnd.value == vc && t1.block == 1 && e1.block == 4
                        | _, _ => false) &&
                       (match nb1.statements.toList, nb1.terminator with
                        | [⟨_, .define _ (.call _ oobN #[] #[])⟩], .unreachable => indexOobNOk P oobN
                        | _, _ => false) &&
                       (match nb2.terminator with | .goto t => t.block == 3 | _ => false) &&
                       (match nb3.statements.toList, nb3.terminator with
                        | [⟨_, .define np (.load pl _)⟩,
                           ⟨_, .define np2 (.call _ poN #[aP, aO] #[])⟩,
                           ⟨_, .define nl (.forward fL)⟩,
                           ⟨_, .define nf (.aggregateMake _ #[m0, m1])⟩],
                          .return (some nr) =>
                          pl.base == .capabilityTarget 0 && pl.path == #[.field 0] &&
                          aP.value == np && aO.value == 1 && fL.value == 2 &&
                          m0.value == np2 && m1.value == nl && nr.value == nf &&
                          ptrOffsetOk P U poU poN
                        | _, _ => false) &&
                       (match nb4.statements.toList, nb4.terminator with
                        | [⟨_, .define _ (.forward _)⟩,
                           ⟨_, .define _ (.load pl _)⟩,
                           ⟨_, .define _ (.forward _)⟩,
                           ⟨_, .define _ (.binary (.sub .wrapping) _ _)⟩,
                           ⟨_, .define vc (.binary (.comp .gt) _ _)⟩],
                          .branch cnd t1 e1 =>
                          pl.base == .capabilityTarget 0 && pl.path == #[.field 1] &&
                          cnd.value == vc && t1.block == 1 && e1.block == 2
                        | _, _ => false)
                     | _, _, _, _, _ => false)
                  | _, _ => false
                | none => false
              | _ => false
            | none => false
          | _, _ => false
        | _, _ => false
      | _, _ => false
    uOk
  | _, _, _ => false

/-- `core::abi::AbiFrame::tail`: checks `off > len` -> `index_out_of_bounds`,
    else `ptr_offset ptr off; sub len off; agg.make (ptr', rem); return`. -/
def abiFrameTailOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, .struct _), (v1, .int 256)], b1), some b, some f =>
    match b1.body, b1.term with
    | [⟨[(vLen1, .int 256)], .extractConst (.var a0) 1⟩,
       ⟨[(vC1, .int 1)], .base (.cmp .gt (.var a1) (.var vLen1'))⟩],
      .base (.br (.var vC1') bOob bJoin) =>
      a0 == v0 && a1 == v1 && vLen1' == vLen1 && vC1' == vC1 &&
      match f.block? bOob, f.block? bJoin with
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
              (b.roots.isEmpty && b.blocks.size == 4 && b.inputs.size == 2 &&
               match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
               | some nb0, some nb1, some nb2, some nb3 =>
                 (match nb0.statements.toList, nb0.terminator with
                  | [⟨_, .define _ (.forward _)⟩,
                     ⟨_, .define _ (.load pl _)⟩,
                     ⟨_, .define vc (.binary (.comp .gt) _ _)⟩],
                    .branch cnd t1 e1 =>
                    pl.base == .capabilityTarget 0 && pl.path == #[.field 1] &&
                    cnd.value == vc && t1.block == 1 && e1.block == 2
                  | _, _ => false) &&
                 (match nb1.statements.toList, nb1.terminator with
                  | [⟨_, .define _ (.call _ oobN #[] #[])⟩], .unreachable => indexOobNOk P oobN
                  | _, _ => false) &&
                 (match nb2.terminator with | .goto t => t.block == 3 | _ => false) &&
                 (match nb3.statements.toList, nb3.terminator with
                  | [⟨_, .define np (.load pl0 _)⟩,
                     ⟨_, .define np2 (.call _ poN #[aP, aO] #[])⟩,
                     ⟨_, .define nl (.load pl1 _)⟩,
                     ⟨_, .define noff (.forward fO)⟩,
                     ⟨_, .define nrem (.binary (.sub .wrapping) lS rS)⟩,
                     ⟨_, .define nf (.aggregateMake _ #[m0, m1])⟩],
                    .return (some nr) =>
                    pl0.base == .capabilityTarget 0 && pl0.path == #[.field 0] &&
                    pl1.base == .capabilityTarget 0 && pl1.path == #[.field 1] &&
                    aP.value == np && aO.value == 1 && fO.value == 1 &&
                    lS.value == nl && rS.value == noff &&
                    m0.value == np2 && m1.value == nrem && nr.value == nf &&
                    ptrOffsetOk P U poU poN
                  | _, _ => false)
               | _, _, _, _ => false)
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
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 3 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSl, .struct _)], .base (.call sliceU [.var a0, .var a1, .imm 256 32])⟩,
       ⟨[(vPtr, .int 256)], .extractConst (.var vSl') 0⟩,
       ⟨[], .base (.call swU [.var vPtr', .var a2])⟩],
      .base (.ret []),
      some blk =>
      a0 == v0 && a1 == v1 && vSl' == vSl && vPtr' == vPtr && a2 == v2 &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define v4 (.call _ sliceN #[na0, na1, na32] #[])⟩,
         ⟨_, .define v5 (.forward nf)⟩,
         ⟨_, .define v6 (.projectValue pv #[.field 0])⟩,
         ⟨_, .define _ (.call _ swN #[np, nw] #[])⟩],
        .return none =>
        sconstInt? c32 == some 32 && na0.value == 0 && na1.value == 1 && na32.value == v32 &&
        nf.value == v4 && pv.value == v5 && np.value == v6 && nw.value == 2 &&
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
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
    match b1.body, b1.term, b.blocks[0]? with
    -- Case 1: u256 direct
    | [⟨[], .base (.call fswU [.var a1, .imm 256 0, .var a0])⟩], .base (.ret []), some blk =>
      t0 == .int 256 && a1 == v1 && a0 == v0 &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define _ (.call _ fswN #[na1, naZ, na0] #[])⟩],
        .return none =>
        sconstInt? c0 == some 0 && na1.value == 1 && naZ.value == vZ && na0.value == 0 &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    -- Case 2: bool / narrow unsigned integer (`zext` to `i256`)
    | [⟨[(vW, .int 256)], .base (.cast .zext (.var a0) (.int 256))⟩,
       ⟨[], .base (.call fswU [.var a1, .imm 256 0, .var vW'])⟩], .base (.ret []), some blk =>
      a0 == v0 && a1 == v1 && vW' == vW &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vF (.forward f0)⟩,
         ⟨_, .define vC (.scalarCast sc toTy)⟩,
         ⟨_, .define _ (.call _ fswN #[na1, naZ, naC] #[])⟩],
        .return none =>
        sconstInt? c0 == some 0 && f0.value == 0 && sc.value == vF && isIntTy P toTy 256 false &&
        na1.value == 1 && naZ.value == vZ && naC.value == vC &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    -- Case 3: 1-field wrapper struct (`extract_value v0 0`)
    | [⟨[(vW, .int 256)], .extractConst (.var a0) 0⟩,
       ⟨[], .base (.call fswU [.var a1, .imm 256 0, .var vW'])⟩], .base (.ret []), some blk =>
      a0 == v0 && a1 == v1 && vW' == vW &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vW' (.projectValue pv #[.field 0])⟩,
         ⟨_, .define _ (.call _ fswN #[na1, naZ, naW] #[])⟩],
        .return none =>
        sconstInt? c0 == some 0 && pv.value == 0 && na1.value == 1 && naZ.value == vZ && naW.value == vW' &&
        abiFrameStoreWordOk P U fswU fswN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::encode_field<Sol, T>` for a static-word type `T` (`IS_DYNAMIC == false`, `HEAD_SIZE == 32`):
    follows the live `br 0.i1` else-branch -> `slice frame off 32; encodeT val subFrame; return tail`. -/
def encodeFieldStaticOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN, U.func? gU with
  | some ([(v0, _), (v1, .struct _), (v2, .int 256), (v3, .struct _)], b1), some b, some f =>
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
              (b.blocks.size == 4 && b.inputs.size == 4 &&
               match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
               | some nb0, some nb2, some nb3 =>
                 (match nb0.statements.toList, nb0.terminator with
                  | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd _ eT =>
                    sconstBool? cDyn == some false && cnd.value == vDyn && eT.block == 2
                  | _, _ => false) &&
                 (match nb2.terminator with | .goto t => t.block == 3 | _ => false) &&
                 (match nb3.statements.toList, nb3.terminator with
                  | [⟨_, .define v32 (.const c32)⟩,
                     ⟨_, .define vSlN (.call _ sliceN #[na1, na2, na32] #[])⟩,
                     ⟨_, .store plS sv⟩,
                     ⟨_, .define vMv (.makeView plV .read)⟩,
                     ⟨_, .define _ (.call _ encN #[na0, naV] #[])⟩,
                     ⟨_, .define vRet (.load plR _)⟩],
                    .return (some nr) =>
                    sconstInt? c32 == some 32 && na1.value == 1 && na2.value == 2 && na32.value == v32 &&
                    sv.value == vSlN && plS.base == plV.base && plS.path.isEmpty && plV.path.isEmpty &&
                    na0.value == 0 && naV.value == vMv && plR.base == .root 0 && plR.path.isEmpty &&
                    nr.value == vRet &&
                    abiFrameSliceOk P U sliceU sliceN && scalarEncodeOk P U encU encN
                  | _, _ => false)
               | _, _, _ => false)
            | _, _ => false
          | none => false
        | _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

/-- Match the field-by-field U instructions of `<(T0, ..., Tm-1) as Encode<Sol>>::encode`
    starting after `tail v1 (32 * m)`:
    for field `j`: `v_p = obj.proj v0 j; v_val = obj.load v_p; v_t' = call encField_j v_val v1 (32*j) curTail`. -/
def tupleEncodeFieldsU? (v0 v1 : Nat) : Nat → Nat → List HStmt → Option (List String)
  | _, _, [] => some []
  | j, curTail,
    ⟨[(vProj, .objRef _)], .objProj _ (.var a0) [.imm 256 idx]⟩ ::
    ⟨[(vVal, _)], .objLoad _ (.var vProj')⟩ ::
    ⟨[(vNextTail, .struct _)], .base (.call efU [.var vVal', .var a1, .imm 256 off, .var ct])⟩ :: rest =>
    if a0 == v0 && idx == j && vProj' == vProj && vVal' == vVal && a1 == v1 &&
       off == 32 * j && ct == curTail then
      (tupleEncodeFieldsU? v0 v1 (j + 1) vNextTail rest).map (efU :: ·)
    else none
  | _, _, _ => none

/-- Match the U instructions of `<(T0, ..., Tm-1) as Encode<Sol>>::encode` when `obj.proj` comes BEFORE
    `tail` (as emitted by Fe for 1-tuples: `v4 = obj.proj v0 0; v7 = call tail v1 32; v8 = obj.load v4; v9 = call encode_field v8 v1 0 v7`)
    OR when `tail` precedes the `obj.proj`s! Returns `(tailU, fieldEncUs)`. -/
def tupleEncodeU? (U : HModule) (gU : String) (arity : Nat) : Option (String × List String) := do
  let (params, b1) ← uSingleBlock? U gU
  let [(v0, .objRef (.struct _)), (v1, .struct _)] := params | none
  if b1.term != .base (.ret []) then none
  match arity, b1.body with
  | 0, [] => some ("", [])
  | 1, [⟨[(vProj, .objRef _)], .objProj _ (.var a0) [.imm 256 0]⟩,
        ⟨[(vTail, .struct _)], .base (.call tailU [.var a1, .imm 256 32])⟩,
        ⟨[(vVal, _)], .objLoad _ (.var vProj')⟩,
        ⟨[(_, .struct _)], .base (.call efU [.var vVal', .var a1', .imm 256 0, .var vTail'])⟩] =>
    if a0 == v0 && a1 == v1 && vProj' == vProj && vVal' == vVal && a1' == v1 && vTail' == vTail then
      some (tailU, [efU])
    else none
  | m, ⟨[(vTail, .struct _)], .base (.call tailU [.var a1, .imm 256 hsz])⟩ :: rest =>
    if a1 == v1 && hsz == 32 * m then
      let efs ← tupleEncodeFieldsU? v0 v1 0 vTail rest
      if efs.length == m then some (tailU, efs) else none
    else none
  | _, _ => none

/-- Match `<(T0, ..., Tm-1) as Encode<Sol>>::encode` on both U and N (currently exact match for 1-tuples
    and general `m`-tuples). -/
def tupleEncodeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match tupleEncodeU? U gU arity, bodyOf P gN with
  | some (tailU, efUs), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 2 &&
    match arity, efUs, b.blocks[0]? with
    | 1, [efU], some blk =>
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vB (.borrow plB .ref _)⟩,
         ⟨_, .define v0c (.const c0)⟩,
         ⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vTail (.call _ tailN #[na1, na32] #[])⟩,
         ⟨_, .define vVal (.load plL _)⟩,
         ⟨_, .define _ (.call _ efN #[naVal, na1', na0, naTail] #[])⟩,
         ⟨_, .end vEnd⟩],
        .return none =>
        plB.base == .capabilityTarget 0 && plB.path == #[.field 0] &&
        sconstInt? c0 == some 0 && sconstInt? c32 == some 32 &&
        na1.value == 1 && na32.value == v32 &&
        plL.base == .capabilityTarget vB && plL.path.isEmpty &&
        naVal.value == vVal && na1'.value == 1 && na0.value == v0c && naTail.value == vTail &&
        vEnd == vB &&
        abiFrameTailOk P U tailU tailN && encodeFieldStaticOk P U efU efN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- N-IR `core::abi::dynamic_payload_size<T>` for a static type (`IS_DYNAMIC == false` -> returns `0u256`). -/
def dynamicPayloadSizeStaticNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    b.roots.isEmpty && b.blocks.size == 4 && b.inputs.size == 1 &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some nb0, some nb2, some nb3 =>
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vDyn (.const cDyn)⟩], .branch cnd _ eT =>
         sconstBool? cDyn == some false && cnd.value == vDyn && eT.block == 2
       | _, _ => false) &&
      (match nb2.terminator with | .goto t => t.block == 3 | _ => false) &&
      (match nb3.statements.toList, nb3.terminator with
       | [⟨_, .define vZ (.const c0)⟩], .return (some nr) =>
         sconstInt? c0 == some 0 && nr.value == vZ
       | _, _ => false)
    | _, _, _ => false
  | none => false

/-- N-IR `<usize as core::num::Bounded>::max`: `bitnot_usize(0usize)`. -/
def boundedMaxUsizeNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.isEmpty &&
    match b.blocks[0]? with
    | some blk =>
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vZ (.const c0)⟩,
         ⟨_, .define vM (.call _ bnN #[naZ] #[])⟩],
        .return (some nr) =>
        sconstInt? c0 == some 0 && naZ.value == vZ && nr.value == vM &&
        match P.funcs[bnN]? with
        | some f =>
          match f.kind with
          | .intrinsic (.numeric (.unary .bitNot)) _ res _ => isIntTy P res 256 false
          | _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- N-IR `core::num::word_to_usize`: 1-statement `bitcast(arg0)`. -/
def wordToUsizeNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ bcN #[na0] #[])⟩], .return (some nr) =>
        na0.value == 0 && nr.value == v1 && isBitcast P bcN
      | _, _ => false
    | none => false
  | none => false

/-- N-IR `core::ptr::allocation_len`: checks `arg0 > Bounded::max() as u256` (always false for `u256`),
    then returns `word_to_usize(arg0)`. -/
def allocationLenNOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    b.roots.isEmpty && b.blocks.size == 4 && b.inputs.size == 1 &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some nb0, some nb2, some nb3 =>
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vF (.forward f0)⟩,
          ⟨_, .define vMax (.call _ maxN #[] #[])⟩,
          ⟨_, .define vCast (.scalarCast sc toTy)⟩,
          ⟨_, .define vCmp (.binary (.comp .gt) lC rC)⟩],
         .branch cnd _ eT =>
         f0.value == 0 && boundedMaxUsizeNOk P maxN &&
         sc.value == vMax && isIntTy P toTy 256 false &&
         lC.value == vF && rC.value == vCast && cnd.value == vCmp && eT.block == 2
       | _, _ => false) &&
      (match nb2.terminator with | .goto t => t.block == 3 | _ => false) &&
      (match nb3.statements.toList, nb3.terminator with
       | [⟨_, .define vW (.call _ w2uN #[na0] #[])⟩], .return (some nr) =>
         na0.value == 0 && nr.value == vW && wordToUsizeNOk P w2uN
       | _, _ => false)
    | _, _, _ => false
  | none => false

/-- N-IR `core::ptr::MemSlice<u8>::from_raw_parts#ref`: builds `MemSlice { ptr, len }`, stores to `root 0`,
    borrows `ref` of `root 0`, yields it, and ends the borrow on resume. -/
def memSliceFromRawPartsRefOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    b.roots.size == 1 && b.blocks.size == 2 && b.inputs.size == 2 &&
    match b.blocks[0]?, b.blocks[1]? with
    | some nb0, some nb1 =>
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vAgg (.aggregateMake _ #[na0, na1])⟩,
          ⟨_, .define vFwd (.forward fAgg)⟩,
          ⟨_, .store plS sv⟩,
          ⟨_, .define vBor (.borrow plB .ref _)⟩],
         .yield yv resT =>
         na0.value == 0 && na1.value == 1 && fAgg.value == vAgg &&
         plS.base == .root 0 && plS.path.isEmpty && sv.value == vFwd &&
         plB.base == .root 0 && plB.path.isEmpty && yv.value == vBor && resT.block == 1 &&
         (match nb1.statements.toList, nb1.terminator with
          | [⟨_, .end vEnd⟩], .return none => vEnd == vBor
          | _, _ => false)
       | _, _ => false)
    | _, _ => false
  | none => false

/-- N-IR `core::ptr::MemBuffer::span#ref`: loads field 0 (`ptr`) and field 1 (`len`) from `capabilityTarget 0`,
    calls `MemSlice<u8>::from_raw_parts#ref`, yields the borrow, and ends it on resume. -/
def memBufferSpanRefOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    b.roots.isEmpty && b.blocks.size == 2 && b.inputs.size == 1 &&
    match b.blocks[0]?, b.blocks[1]? with
    | some nb0, some nb1 =>
      (match nb0.statements.toList, nb0.terminator with
       | [⟨_, .define vPtr (.load pl0 _)⟩,
          ⟨_, .define vLen (.load pl1 _)⟩,
          ⟨_, .define vSl (.call _ frpRefN #[naP, naL] #[])⟩],
         .yield yv resT =>
         pl0.base == .capabilityTarget 0 && pl0.path == #[.field 0] &&
         pl1.base == .capabilityTarget 0 && pl1.path == #[.field 1] &&
         naP.value == vPtr && naL.value == vLen && yv.value == vSl && resT.block == 1 &&
         memSliceFromRawPartsRefOk P frpRefN &&
         (match nb1.statements.toList, nb1.terminator with
          | [⟨_, .end vEnd⟩], .return none => vEnd == vSl
          | _, _ => false)
       | _, _ => false)
    | _, _ => false
  | none => false

/-- `<(u256,) as AbiSize>::payload_size`: U loads field 0, calls `dynamic_payload_size` (`0`), adds `32`. -/
def tuplePayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .objRef (.struct _))], b1), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
    match arity, b1.body, b1.term, b.blocks[0]? with
    | 1,
      [⟨[(vProj, .objRef _)], .objProj _ (.var a0) [.imm 256 0]⟩,
       ⟨[(vVal, _)], .objLoad _ (.var vProj')⟩,
       ⟨[(vDyn, .int 256)], .base (.call dynU [.var vVal'])⟩,
       ⟨[(vSum, .int 256)], .base (.bin .add (.imm 256 32) (.var vDyn'))⟩],
      .base (.ret [.var vSum']),
      some blk =>
      a0 == v0 && vProj' == vProj && vVal' == vVal && vDyn' == vDyn && vSum' == vSum &&
      constZeroWordUOk U dynU &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vValN (.load pl _)⟩,
         ⟨_, .define vDynN (.call _ dynN #[naV] #[])⟩,
         ⟨_, .define vSumN (.binary (.add .wrapping) lA rA)⟩],
        .return (some nr) =>
        sconstInt? c32 == some 32 && pl.base == .capabilityTarget 0 && pl.path == #[.field 0] &&
        naV.value == vValN && lA.value == v32 && rA.value == vDynN && nr.value == vSumN &&
        dynamicPayloadSizeStaticNOk P dynN
      | _, _ => false
    | _, _, _, _ => false
  | _, _ => false

/-- `core::abi::abi_payload_size<Tuple>`: 1-call wrapper to `<Tuple as AbiSize>::payload_size`. -/
def abiPayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .objRef (.struct _))], b1), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vR, .int 256)], .base (.call psU [.var a0])⟩], .base (.ret [.var vR']), some blk =>
      a0 == v0 && vR' == vR &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ psN #[na0] #[])⟩], .return (some nr) =>
        na0.value == 0 && nr.value == v1 && tuplePayloadSizeOk P U psU psN arity
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::abi::encode_alloc<Sol, Tuple>`:
    U allocates temp obj for tuple, computes `abi_payload_size`, `allocation_len`, `MemBuffer::new`,
    `MemBuffer::ptr`, `AbiFrame::from_raw_parts`, calls `Tuple::encode`, returns `MemBuffer`. -/
def encodeAllocOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(v0, .struct _)], some b0 =>
      b0.phis.isEmpty &&
      match b0.body, b0.term with
      | [⟨[(vObj, .objRef (.struct _))], .objAlloc (.struct _)⟩,
         ⟨[], .objStore _ (.var vObj1) (.var a0)⟩],
        .base (.jump bid1) =>
        vObj1 == vObj && a0 == v0 &&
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
            vPtr1 == vPtr && vSz2 == vSz && vObj3 == vObj && vFrm1 == vFrm && vBuf2 == vBuf &&
            allocationLenUOk U alenU &&
            (b.roots.size == 3 && b.blocks.size == 1 && b.inputs.size == 1 &&
             match b.blocks[0]? with
             | some blk =>
               match blk.statements.toList, blk.terminator with
               | [⟨_, .define vM0 (.makeView plR0 .read)⟩,
                  ⟨_, .define vSzN (.call _ apsN #[naM0] #[])⟩,
                  ⟨_, .define vSzF (.forward fSz)⟩,
                  ⟨_, .define vAlN (.call _ alenN #[naSz] #[])⟩,
                  ⟨_, .define vBN (.call _ mbNewN #[naAl] #[])⟩,
                  ⟨_, .define vBF (.forward fB)⟩,
                  ⟨_, .store plR1 svB⟩,
                  ⟨_, .drop (.value vdB)⟩,
                  ⟨_, .define vM1 (.makeView plR1' .read)⟩,
                  ⟨_, .define vPN (.call _ mbPtrN #[naM1] #[])⟩,
                  ⟨_, .define vFN (.call _ frpN #[naP, naSz2] #[])⟩,
                  ⟨_, .store plR2 svF⟩,
                  ⟨_, .define vM0' (.makeView plR0' .read)⟩,
                  ⟨_, .define vM2 (.makeView plR2' .read)⟩,
                  ⟨_, .define _ (.call _ encN #[naM0', naM2] #[])⟩,
                  ⟨_, .define vRet (.load plRet _)⟩],
                 .return (some nr) =>
                 plR0.base == .root 0 && plR0.path.isEmpty && naM0.value == vM0 &&
                 fSz.value == vSzN && naSz.value == vSzF && naAl.value == vAlN &&
                 fB.value == vBN && plR1.base == .root 1 && plR1.path.isEmpty && svB.value == vBF &&
                 vdB == vBN && plR1'.base == .root 1 && plR1'.path.isEmpty && naM1.value == vM1 &&
                 naP.value == vPN && naSz2.value == vSzF &&
                 plR2.base == .root 2 && plR2.path.isEmpty && svF.value == vFN &&
                 plR0'.base == .root 0 && plR0'.path.isEmpty &&
                 plR2'.base == .root 2 && plR2'.path.isEmpty &&
                 naM0'.value == vM0' && naM2.value == vM2 &&
                 plRet.base == .root 1 && plRet.path.isEmpty && nr.value == vRet &&
                 allocationLenNOk P alenN &&
                 abiPayloadSizeOk P U apsU apsN arity &&
                 memBufferNewOk P U mbNewU mbNewN &&
                 memBufferPtrOk P U mbPtrU mbPtrN &&
                 abiFrameFromRawPartsOk P U frpU frpN &&
                 tupleEncodeOk P U encU encN arity
               | _, _ => false
             | none => false)
          | _, _ => false
        | none => false
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- `std::evm::effects::encode_abi_payload<Tuple>`: 1-call wrapper to `encode_alloc<Sol, Tuple>`. -/
def encodeAbiPayloadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(v0, .struct _)], b1), some b =>
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vR, .struct _)], .base (.call eaU [.var a0])⟩], .base (.ret [.var vR']), some blk =>
      a0 == v0 && vR' == vR &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.call _ eaN #[na0] #[])⟩], .return (some nr) =>
        na0.value == 0 && nr.value == v1 && encodeAllocOk P U eaU eaN arity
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
    - N: `inputs = [evm (erased), slice, t_0..t_{k-1}]`,
      `call ptrFn(1); call lenFn(1); scalarCast u256; call Builtin.LogK(ptr, len, t_0..t_{k-1}); return ()`. -/
def logKOk (P : Program) (U : HModule) (k : Nat) (gU : String) (gN : FuncId) : Bool :=
  match logBuiltinOf k, uSingleBlock? U gU, bodyOf P gN with
  | some logBi, some (vSlice :: topicParams, b1), some b =>
    (vSlice.2 matches .objRef (.struct _)) &&
    topicParams.length == k &&
    topicParams.all (fun p => p.2 == .int 256) &&
    b.roots.isEmpty && b.blocks.size == 1 && b.inputs.size == k + 2 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vPtr, .int 256)], .base (.call ptrU [.var aS0])⟩,
       ⟨[(vLen, .int 256)], .base (.call lenU [.var aS1])⟩,
       ⟨[], .base (.evm (.log k') evmArgs)⟩],
      .base (.ret []),
      some blk =>
      aS0 == vSlice.1 && aS1 == vSlice.1 && k' == k &&
      evmArgs == (.var vPtr :: .var vLen :: topicParams.map (fun p => .var p.1)) &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define np (.call _ ptrN #[ns0] #[])⟩,
         ⟨_, .define nl (.call _ lenN #[ns1] #[])⟩,
         ⟨_, .define nl256 (.scalarCast sc toTy)⟩,
         ⟨_, .define _ (.call _ logN logArgs #[])⟩],
        .return none =>
        ns0.value == 1 && ns1.value == 1 && sc.value == nl && isIntTy P toTy 256 false &&
        builtinOf P logN == some logBi &&
        logArgs.toList.map (·.value) == (np :: nl256 :: (List.range k).map (· + 2)) &&
        memSliceFieldOk P U 0 ptrU ptrN && memSliceFieldOk P U 1 lenU lenN
      | _, _ => false
    | _, _, _ => false
  | _, _, _ => false

/-- `<Address as TopicValue>::as_topic` (or any 1-field struct `extract_value v0 0`). -/
def asTopicStruct1Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  memBufferPtrOk P U gU gN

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
def matchEmitTopicsU (v0 : Nat) : List HStmt → Option (List (Nat × Nat × Option String) × HStmt)
  | [last] => some ([], last)
  | ⟨[(vF, _)], .extractConst (.var a0) fidx⟩ ::
    ⟨[(vT, .int 256)], .base (.call atU [.var vF'])⟩ :: rest =>
    if a0 == v0 && vF' == vF then
      (matchEmitTopicsU v0 rest).map fun (ts, last) => ((fidx, vT, some atU) :: ts, last)
    else none
  | ⟨[(vT, .int 256)], .extractConst (.var a0) fidx⟩ :: rest =>
    if a0 == v0 then
      (matchEmitTopicsU v0 rest).map fun (ts, last) => ((fidx, vT, none) :: ts, last)
    else none
  | _ => none

/-- Match the 4-statement indexed-topic extraction groups in N's `<Event as Event>::emit<Evm>`:
    `v_f = projectValue v0 [field fidx]; store root_r v_f; v_mv = makeView root_r; v_t = call asTopicN v_mv`. -/
def matchEmitTopicsN (nextRoot : Nat) : List Statement → Option (List (Nat × ValueId × FuncId) × List Statement)
  | ⟨_, .define vF (.projectValue pv #[.field fidx])⟩ ::
    ⟨_, .store plS sv⟩ ::
    ⟨_, .define vMv (.makeView plV .read)⟩ ::
    ⟨_, .define vT (.call _ atN #[naMv] #[])⟩ :: rest =>
    if pv.value == 0 && plS.base == .root nextRoot && plS.path.isEmpty && sv.value == vF &&
       plV.base == .root nextRoot && plV.path.isEmpty && naMv.value == vMv then
      (matchEmitTopicsN (nextRoot + 1) rest).map fun (ts, rem) => ((fidx, vT, atN) :: ts, rem)
    else some ([], ⟨0, .end 0⟩ :: rest) -- unreachable branch guarded below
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
def eventEmitOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Option EventEmitSpec := do
  let f ← U.func? gU
  let b ← bodyOf P gN
  let [(v0, .struct _)] := f.params | none
  let b0 ← f.blocks.head?
  if !b0.phis.isEmpty then none
  -- U block0: vSlice = obj.alloc @slice; jump b1
  let [⟨[(vSlice, .objRef (.struct _))], .objAlloc (.struct _)⟩] := b0.body | none
  let .base (.jump bid1) := b0.term | none
  let b1 ← f.block? bid1
  if !b1.phis.isEmpty then none
  -- U block1: extract data field(s), agg.make data tuple, call encode_abi_payload, jump b3
  let [⟨[(vD, _)], .extractConst (.var a0d) dFieldU⟩,
       ⟨[(vTup, .struct _)], .aggMake (.struct _) [.op (.var vD')]⟩,
       ⟨[(vBuf, .struct _)], .base (.call encU [.var vTup'])⟩] := b1.body | none
  if !(a0d == v0 && vD' == vD && vTup' == vTup) then none
  let .base (.jump bid3) := b1.term | none
  -- U block3 -> block5 -> block4 -> block2: MemBuffer::span#ref materialized into vSlice
  let b3 ← f.block? bid3
  if !b3.phis.isEmpty then none
  let [⟨[(vBPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
       ⟨[(vBLen, .int 256)], .extractConst (.var vBuf2) 1⟩] := b3.body | none
  if !(vBuf1 == vBuf && vBuf2 == vBuf) then none
  let .base (.jump bid5) := b3.term | none
  let b5 ← f.block? bid5
  if !b5.phis.isEmpty then none
  let [⟨[(vSlVal, .struct _)], .aggMake (.struct _) [.op (.var vBPtr'), .op (.var vBLen')]⟩,
       ⟨[], .objStore _ (.var vSlice1) (.var vSlVal')⟩] := b5.body | none
  if !(vBPtr' == vBPtr && vBLen' == vBLen && vSlice1 == vSlice && vSlVal' == vSlVal) then none
  let .base (.jump bid4) := b5.term | none
  let b4 ← f.block? bid4
  if !(b4.phis.isEmpty && b4.body.isEmpty) then none
  let .base (.jump bid2) := b4.term | none
  -- U block2: extract indexed topics + call logK + jump to empty return chain
  let b2 ← f.block? bid2
  if !b2.phis.isEmpty then none
  let .base (.jump bid7) := b2.term | none
  if !reachesEmptyRet f 8 bid7 then none
  let (uTopics, lastStmt) ← matchEmitTopicsU v0 b2.body
  let ⟨[], .base (.call logU (.var vSlice2 :: topicOpsU))⟩ := lastStmt | none
  if vSlice2 != vSlice then none
  let k := topicOpsU.length
  if k > 4 then none
  -- Check signature topic (optional leading imm) + indexed topic vars match uTopics
  let (sigTopic?, idxOpsU) : Option Nat × List Fe.Sonatina.Operand :=
    match topicOpsU with
    | .imm 256 sig :: rest => (some sig, rest)
    | rest => (none, rest)
  if idxOpsU != uTopics.map (fun (_, vT, _) => .var vT) then none
  -- Now verify N body
  if !(b.blocks.size == 1 && b.inputs.size == 2) then none
  let nb0 ← b.blocks[0]?
  if nb0.terminator != .return none then none
  -- Prefix of N: projectValue dataField, aggregateMake, call encode_abi_payload, store root 0, makeView root 0, call span#ref
  let ⟨_, .define nvD (.projectValue npvD #[.field dFieldN])⟩ ::
      ⟨_, .define nvTup (.aggregateMake _ #[naD])⟩ ::
      ⟨_, .define nvBuf (.call _ encN #[naTup] #[])⟩ ::
      ⟨_, .store plR0 svBuf⟩ ::
      ⟨_, .define nvMv0 (.makeView plR0' .read)⟩ ::
      ⟨_, .define nvSpan (.call _ spanN #[naMv0] #[])⟩ :: afterSpan := nb0.statements.toList | none
  if !(npvD.value == 0 && dFieldN == dFieldU && naD.value == nvD && naTup.value == nvTup &&
       plR0.base == .root 0 && plR0.path.isEmpty && svBuf.value == nvBuf &&
       plR0'.base == .root 0 && plR0'.path.isEmpty && naMv0.value == nvMv0 &&
       memBufferSpanRefOk P spanN) then none
  -- Optional signature topic const in N
  let (sigValN?, afterSig) : Option ValueId × List Statement :=
    match sigTopic?, afterSpan with
    | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: rest =>
      if sconstInt? cSig == some sig then (some nvSig, rest) else (none, afterSpan)
    | _, rest => (none, rest)
  if sigTopic?.isSome != sigValN?.isSome then none
  -- Indexed topics in N
  let (nTopics, afterTopics) ← matchEmitTopicsN 1 afterSig
  if nTopics.length != uTopics.length then none
  if b.roots.size != 1 + nTopics.length then none
  -- Verify each indexed topic matches between U and N
  let topicsMatch := (uTopics.zip nTopics).all fun ((fU, _, atU?), (fN, _, atN)) =>
    fU == fN &&
    match atU? with
    | some atU => asTopicStruct1Ok P U atU atN
    | none => false
  if !topicsMatch then none
  -- Tail of N: makeView (capabilityTarget nvSpan), call logN, end nvSpan, drop root 0
  let [⟨_, .define nvSl (.makeView plSl .read)⟩,
       ⟨_, .define _ (.call _ logN logArgsN #[])⟩,
       ⟨_, .end nvEnd⟩,
       ⟨_, .drop (.place plDrop)⟩] := afterTopics | none
  if !(plSl.base == .capabilityTarget nvSpan && plSl.path.isEmpty &&
       nvEnd == nvSpan && plDrop.base == .root 0 && plDrop.path.isEmpty) then none
  let expectedTopicValsN :=
    (match sigValN? with | some v => [v] | none => []) ++ nTopics.map (fun (_, vT, _) => vT)
  if logArgsN.toList.map (·.value) != (1 :: nvSl :: expectedTopicValsN) then none
  -- Recursively verify `encode_abi_payload` and `logK`
  if !encodeAbiPayloadOk P U encU encN 1 then none
  if !logKOk P U k logU logN then none
  pure {
    topicsCount := k
    dataArity := 1
    sigTopic? := sigTopic?
    indexedFields := nTopics.map (·.1)
    dataFields := [dFieldN]
    logFnU := logU
    logFnN := logN
    encFnU := encU
    encFnN := encN
  }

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
       ⟨_, .define _ (.call _ emitN #[naE, naL] #[])⟩,
       ⟨_, .end vEnd⟩] := nb0.statements.toList | none
  if !(nb0.terminator == .return none &&
       plB.base == .capabilityTarget 0 && plB.path.isEmpty &&
       f1.value == 1 && naE.value == v3 && naL.value == v2 && vEnd == v2) then none
  pure (emitU, emitN)

end Fe.Link2.Events
