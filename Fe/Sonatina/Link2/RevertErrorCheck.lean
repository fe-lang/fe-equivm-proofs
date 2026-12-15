import Fe.Sonatina.Link2.EventsCheck
import Fe.Sonatina.Link2.SendValueCheck

/-!
# Checker for `std::evm::effects::revert_error<E>` (M5a)

Recognizes `std::evm::effects::revert_error<E>` for:
- **0-field errors** (`arity = 0`, `r.params = []`, `HEAD_SIZE = 0`, `totalLen = 4`, `allocLen = 32`, budget `≥ 32`), e.g. `Unauthorized`, `FailedCall`, `CallFailed`, `HeapIsEmpty`.
- **1-word scalar-field errors** (`arity = 1`, `r.params = [⟨.param 0, .agg (.cons fc .nil)⟩]` with `isRevertScalarClass fc = true`, `HEAD_SIZE = 32`, `totalLen = 36`, `allocLen = 36`, budget `≥ 64`), e.g. `Panic { code: u256 }`, `Rejected`, `TooLarge`, `WithData`.

Reuses existing checked helpers from `MappingSlotHelpers`, `EventsCheck`, and `SendValueCheck`:
- `downcastUncheckedOk`, `newUninitOk`, `memSliceFieldOk`, `zeroBytesOk`, `abiFrameFromRawPartsOk`,
  `abiFrameTailOk`, `encodeFieldStaticOk`, `dynamicPayloadSizeStaticNOk`, `constZeroWordUOk`,
  `memBufFieldLoadOk`, `setLenOk`, `dropNoopOk`.
-/

namespace Fe.Link2.RevertError

open Fe.IR Fe.Sem Fe.Sonatina.H Fe.Link2 Fe.Link2.Events Fe.Link2.SendValue

/-- Unsigned 32-bit integer constant value (direct or const-ref) in SpecIR. -/
def sconstU32? (P : Program) : SConst → Option Nat
  | .value (.int ty lit) | .ref _ _ (some (.int ty lit)) =>
    if Fe.Link2.isIntTy P ty 32 false && lit.val ≥ 0 && lit.val < 2 ^ 32 then some lit.val.toNat else none
  | _ => none

/-- By-value `MemBuffer` field getter (`ptr` = field 0, `len` = field 1):
    U `extract_value v0 fidx; return`; N `load capTarget 0 [field fidx]; return`. -/
def memBufFieldValOk (P : Program) (U : HModule) (fidx : Nat) (gU : String) (gN : FuncId) : Bool :=
  let uOk := match uSingleBlock? U gU with
    | some ([(v0, .struct bufS)], b1) =>
      U.structs.lookup bufS == some [.int 256, .int 256, .int 256] &&
      match b1.body, b1.term with
      | [⟨[(vR, .int 256)], .extractConst (.var a0) idx⟩], .base (.ret [.var aR]) =>
        a0 == v0 && aR == vR && idx == fidx
      | _, _ => false
    | _ => false
  let nOk := match bodyOf P gN with
    | some b =>
      simpleBody P b 1 [0] && b.blocks.size == 1 && hasViewField P b 0 fidx &&
      match b.blocks[0]? with
      | some blk =>
        blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.load pl _)⟩], .return (some nr) =>
          v1 < b.values.size && v1 != 0 &&
          pl.base == .capabilityTarget 0 && pl.path == #[.field fidx] &&
          nr.value == v1
        | _, _ => false
      | none => false
    | none => false
  uOk && nOk

/-- `std::evm::ops::revert` intrinsic: `Builtin.Revert (view *u8, view u256)`. -/
def revertBuiltinOk (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .Revert) ps _ _ =>
      ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false
    | _ => false
  | none => false

/-- `std::evm::ops::mstore` intrinsic: `Builtin.Mstore (view *u8, view u256)`. -/
def mstoreBuiltinOk (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .Mstore) ps _ _ =>
      ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false
    | _ => false
  | none => false

/-- `core::ptr::offset_bytes<u8>` intrinsic: `Builtin.PtrOffsetBytes (view *u8, view usize)`. -/
def ptrOffsetBytesBuiltinOk (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .PtrOffsetBytes) ps res _ =>
      ps.size == 2 && isPtrTy P (unwrapViewTy P ps[0]!) && isIntTy P (unwrapViewTy P ps[1]!) 256 false && isPtrTy P res
    | _ => false
  | none => false

/-- `<E as core::abi::AbiSize>::payload_size` for by-value 0-field (`arity = 0`) or 1-word (`arity = 1`) struct `E`. -/
def errPayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match arity with
  | 0 =>
    let uOk := match uSingleBlock? U gU with
      | some ([], b1) =>
        b1.body.isEmpty && b1.term == .base (.ret [.imm 256 0])
      | _ => false
    let nOk := match bodyOf P gN with
      | some b =>
        simpleBody P b 1 [0] && b.blocks.size == 1 &&
        match b.blocks[0]? with
        | some blk =>
          blk.params.isEmpty &&
          match blk.statements.toList, blk.terminator with
          | [⟨_, .define v1 (.const c0)⟩], .return (some nr) =>
            v1 < b.values.size && sconstInt? P c0 == some 0 && nr.value == v1
          | _, _ => false
        | none => false
      | none => false
    uOk && nOk
  | 1 =>
    let uOk := match U.func? gU with
      | some f =>
        match f.params, f.blocks.head? with
        | [(v0, .struct sName)], some b0 =>
          match U.structs.lookup sName with
          | some [elemTy] =>
            isWordOrStruct1U U elemTy &&
            b0.phis.isEmpty && b0.body.isEmpty &&
            match b0.term with
            | .base (.jump id1) =>
              match f.block? id1 with
              | some b1 =>
                b1.phis.isEmpty &&
                match b1.body, b1.term with
                | [⟨[(v4, _)], .extractConst (.var a0) 0⟩,
                   ⟨[(v5, .int 256)], .base (.call dynU [.var a4])⟩,
                   ⟨[(v6, .int 256), (v7, .int 1)], .base (.ovf .uaddo (.imm 256 32) (.var a5))⟩],
                  .base (.br (.var a7) _ id3) =>
                  a0 == v0 && a4 == v4 && a5 == v5 && a7 == v7 &&
                  [v0, v4, v5, v6, v7].Nodup && constZeroWordUOk U dynU &&
                  match f.block? id3 with
                  | some b3 =>
                    b3.phis.isEmpty && b3.body.isEmpty && b3.term == .base (.ret [.var v6])
                  | none => false
                | _, _ => false
              | none => false
            | _ => false
          | _ => false
        | _, _ => false
      | none => false
    let nOk := match bodyOf P gN with
      | some b =>
        simpleBody P b 1 [0] && b.blocks.size == 1 &&
        hasViewField P b 0 0 &&
        match b.blocks[0]? with
        | some blk =>
          blk.params.isEmpty &&
          match blk.statements.toList, blk.terminator with
          | [⟨_, .define v1 (.const c32)⟩,
             ⟨_, .define v2 (.load pl _)⟩,
             ⟨_, .define v3 (.call _ dynN argsD effsD)⟩,
             ⟨_, .define v4 (.binary (.add .checked) opL opR)⟩],
            .return (some nr) =>
            [0, v1, v2, v3, v4].Nodup &&
            v1 < b.values.size && v2 < b.values.size && v3 < b.values.size && v4 < b.values.size &&
            sconstInt? P c32 == some 32 &&
            pl.base == .capabilityTarget 0 && pl.path == #[.field 0] &&
            callArgsIs argsD effsD [v2] &&
            opL.value == v1 && opR.value == v3 && nr.value == v4 &&
            (match b.values[v1]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
            dynamicPayloadSizeStaticNOk P dynN
          | _, _ => false
        | none => false
      | none => false
    uOk && nOk
  | _ => false

/-- `core::abi::abi_payload_size<E>`: 1-call wrapper to `<E as AbiSize>::payload_size`. -/
def errAbiPayloadSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match arity with
  | 0 =>
    match uSingleBlock? U gU, bodyOf P gN with
    | some ([], b1), some b =>
      simpleBody P b 1 [0] && b.blocks.size == 1 &&
      match b1.body, b1.term, b.blocks[0]? with
      | [⟨[(vR, .int 256)], .base (.call psU [])⟩], .base (.ret [.var vR']), some blk =>
        vR' == vR && blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.call _ psN args effs)⟩], .return (some nr) =>
          v1 < b.values.size && callArgsIs args effs [0] && nr.value == v1 &&
          errPayloadSizeOk P U psU psN 0
        | _, _ => false
      | _, _, _ => false
    | _, _ => false
  | 1 =>
    match uSingleBlock? U gU, bodyOf P gN with
    | some ([(v0, .struct _)], b1), some b =>
      simpleBody P b 1 [0] && b.blocks.size == 1 &&
      match b1.body, b1.term, b.blocks[0]? with
      | [⟨[(vR, .int 256)], .base (.call psU [.var a0])⟩], .base (.ret [.var vR']), some blk =>
        a0 == v0 && vR' == vR && blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v1 (.call _ psN args effs)⟩], .return (some nr) =>
          v1 < b.values.size && callArgsIs args effs [0] && nr.value == v1 &&
          errPayloadSizeOk P U psU psN 1
        | _, _ => false
      | _, _, _ => false
    | _, _ => false
  | _ => false

/-- `<E as core::abi::Encode<Sol>>::encode` for by-value 0-field (`arity = 0`) or 1-word scalar (`arity = 1`) struct `E`. -/
def errEncodeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match arity with
  | 0 =>
    let uOk := match uSingleBlock? U gU with
      | some ([(_, .struct _)], b1) =>
        b1.body.isEmpty && b1.term == .base (.ret [])
      | _ => false
    let nOk := match bodyOf P gN with
      | some b =>
        simpleBody P b 2 [0, 1] && b.blocks.size == 1 &&
        match b.blocks[0]? with
        | some blk =>
          blk.params.isEmpty &&
          match blk.statements.toList, blk.terminator with
          | [⟨_, .define v2 (.const (.value .unit))⟩], .return none => v2 < b.values.size
          | [], .return none => true
          | _, _ => false
        | none => false
      | none => false
    uOk && nOk
  | 1 =>
    match uSingleBlock? U gU, bodyOf P gN with
    | some ([(v0, .struct sName), (v1, .struct _)], b1), some b =>
      b.entry == 0 && b.paramCount == 2 && b.blocks.size == 1 && b.roots.size == 2 &&
      b.inputs.size == 2 && simpleNoFlags b && 2 ≤ b.values.size &&
      hasViewField P b 0 0 &&
      (match U.structs.lookup sName with
       | some [elemTy] => isWordOrStruct1U U elemTy
       | _ => false) &&
      (match b.inputs.toList with
       | [⟨.param 0 _ false, .value 0⟩, ⟨.param 1 _ false, .value 1⟩] =>
         (match b.values[0]?, b.values[1]? with
          | some vi0, some vi1 => isCapTy P vi0.ty && isCapTy P vi1.ty
          | _, _ => false)
       | _ => false) &&
      (match b.roots[0]?, b.roots[1]? with
       | some r0, some r1 =>
         (match r0.kind with | .localSlot _ => true | _ => false) &&
         (match r1.kind with | .localSlot _ => true | _ => false)
       | _, _ => false) &&
      match b1.body, b1.term, b.blocks[0]? with
      | [⟨[(v4, .struct _)], .base (.call tailU [.var a1, .imm 256 32])⟩,
         ⟨[(v7, _)], .extractConst (.var a0) 0⟩,
         ⟨[(v8, .struct _)], .base (.call efU [.var a7, .var a1', .imm 256 0, .var a4])⟩],
        .base (.ret []),
        some blk =>
        a0 == v0 && a1 == v1 && a1' == v1 && a4 == v4 && a7 == v7 &&
        [v0, v1, v4, v7, v8].Nodup && blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define v2 (.const c32)⟩,
           ⟨_, .define v3 (.call _ tailN argsT effsT)⟩,
           ⟨_, .define v4n (.forward f3)⟩,
           ⟨_, .store ⟨.root 0, pS0, _⟩ op4⟩,
           ⟨_, .define v5 (.const c0)⟩,
           ⟨_, .define v6 (.forward f5)⟩,
           ⟨_, .store ⟨.root 1, pS1, _⟩ op6⟩,
           ⟨_, .define v7n (.load pl7 _)⟩,
           ⟨_, .define v8n (.load ⟨.root 1, pL1, _⟩ _)⟩,
           ⟨_, .define v9 (.forward f8)⟩,
           ⟨_, .define v10 (.load ⟨.root 0, pL0, _⟩ _)⟩,
           ⟨_, .define v11 (.forward f10)⟩,
           ⟨_, .define v12 (.call _ efN argsEf effsEf)⟩],
          .return none =>
          [0, 1, v2, v3, v4n, v5, v6, v7n, v8n, v9, v10, v11, v12].Nodup &&
          v2 < b.values.size && v3 < b.values.size && v4n < b.values.size &&
          v5 < b.values.size && v6 < b.values.size && v7n < b.values.size &&
          v8n < b.values.size && v9 < b.values.size && v10 < b.values.size &&
          v11 < b.values.size && v12 < b.values.size &&
          sconstInt? P c32 == some 32 && sconstInt? P c0 == some 0 &&
          callArgsIs argsT effsT [1, v2] &&
          f3.value == v3 && pS0.isEmpty && op4.value == v4n &&
          f5.value == v5 && pS1.isEmpty && op6.value == v6 &&
          pl7.base == .capabilityTarget 0 && pl7.path == #[.field 0] &&
          pL1.isEmpty && f8.value == v8n &&
          pL0.isEmpty && f10.value == v10 &&
          callArgsIs argsEf effsEf [v7n, 1, v9, v11] &&
          abiFrameTailOk P U tailU tailN && encodeFieldStaticOk P U efU efN
        | _, _ => false
      | _, _, _ => false
    | _, _ => false
  | _ => false

/-- Parameter matcher for U-side `encode_calldata<E>`. -/
def ecU_params (f : HFunc) (arity : Nat) : Option (Nat × Option Nat) :=
  match arity, f.params with
  | 0, [(v0, .int w)] => if w == 32 then some (v0, none) else none
  | 1, [(v0, .int w), (v1, .struct _)] => if w == 32 then some (v0, some v1) else none
  | _, _ => none

/-- Boolean condition checked on U-side block `b1` of `encode_calldata<E>`. -/
def ecU_b1_cond (arity v0 : Nat) (v1? : Option Nat) (v2 v5 v6 v7 a5 a6 brBit : Nat)
    (apsArgsU : List Fe.Sonatina.Operand) : Bool :=
  let apsArgsMatch := match v1? with
    | none => apsArgsU == []
    | some v1 => apsArgsU == [.var v1]
  let u01Vars := match v1? with
    | none => [v0, v2, v5, v6, v7]
    | some v1 => [v0, v1, v2, v5, v6, v7]
  let brBitExpected := if arity == 0 then 1 else 0
  apsArgsMatch && u01Vars.Nodup && a5 == v5 && a6 == v6 && brBit == brBitExpected

/-- U-side blocks `b0 → b1 → liveBranch` of `encode_calldata<E>`. -/
def ecU_b01 (U : HModule) (f : HFunc) (arity : Nat) :
    Option (Nat × Option Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × String × String × String) :=
  match ecU_params f arity, f.blocks.head? with
  | some (v0, v1?), some b0 =>
    if !b0.phis.isEmpty then none
    else match b0.body, b0.term with
    | [⟨[(v2, .objRef (.struct bufS))], .objAlloc (.struct bufS')⟩], .base (.jump id1) =>
      if bufS' != bufS || U.structs.lookup bufS != some [.int 256, .int 256, .int 256] then none
      else match f.block? id1 with
      | some b1 =>
        if !b1.phis.isEmpty then none
        else match b1.body, b1.term with
        | [⟨[(v5, .int 256)], .base (.call apsU apsArgsU)⟩,
           ⟨[(v6, .int 256)], .base (.call dcU [.var a5])⟩,
           ⟨[(v7, .int 256)], .base (.bin .add (.imm 256 4) (.var a6))⟩],
          .base (.br (.imm 1 brBit) id5 id3) =>
          if !ecU_b1_cond arity v0 v1? v2 v5 v6 v7 a5 a6 brBit apsArgsU then none
          else if arity == 0 then
            match f.block? id5 with
            | some b5 =>
              if !b5.phis.isEmpty then none
              else match b5.body, b5.term with
              | [⟨[(v30, .int 1)], .base (.cmp .lt (.var a7) (.imm 256 32))⟩],
                .base (.br (.var a30) id2 _) =>
                if a7 == v7 && a30 == v30 && v30 != v0 && v30 != v2 && v30 != v5 && v30 != v6 && v30 != v7 then
                  match f.block? id2 with
                  | some b2 =>
                    if b2.phis.isEmpty && b2.body.isEmpty then
                      match b2.term with
                      | .base (.jump id4) => some (v0, v1?, v2, v5, v6, v7, id4, id2, b0.id, bufS, apsU, dcU)
                      | _ => none
                    else none
                  | none => none
                else none
              | _, _ => none
            | none => none
          else
            match f.block? id3 with
            | some b3 =>
              if b3.phis.isEmpty && b3.body.isEmpty then
                match b3.term with
                | .base (.jump id4) => some (v0, v1?, v2, v5, v6, v7, id4, id3, b0.id, bufS, apsU, dcU)
                | _ => none
              else none
            | none => none
        | _, _ => none
      | none => none
    | _, _ => none
  | _, _ => none

/-- Boolean condition checked on U-side block `b4` of `encode_calldata<E>`. -/
def ecU_b4_cond (arity v0 : Nat) (v1? : Option Nat)
    (v2 v5 v6 v7 predId v12 : Nat) (inc : List (Fe.Sonatina.Operand × Nat))
    (v13 v14 v16 v19 v21 v23 v25 v26 v28 : Nat)
    (bufS bufS13 bufSst bufSld bufSld' ptrU ptrU' dcU dcU' : String)
    (a12 a2s a13 a2p1 a14 a2sl a7sl a2p2 a0z a21 a19 a23 a5b a16z a25 a16f a5f a2ld a28 : Nat)
    (encArgsU : List Fe.Sonatina.Operand) : Bool :=
  let phiValOk :=
    match inc.find? (·.2 == predId) with
    | some (op, _) => if arity == 0 then op == .imm 256 32 else op == .var v7
    | none => false
  let encArgsMatch := match v1? with
    | none => encArgsU == [.var v26]
    | some v1 => encArgsU == [.var v1, .var v26]
  let uVars := match v1? with
    | none => [v0, v2, v5, v6, v7, v12, v13, v14, v16, v19, v21, v23, v25, v26, v28]
    | some v1 => [v0, v1, v2, v5, v6, v7, v12, v13, v14, v16, v19, v21, v23, v25, v26, v28]
  phiValOk && encArgsMatch && uVars.Nodup &&
  bufS13 == bufS && bufSst == bufS && bufSld == bufS && bufSld' == bufS &&
  a12 == v12 && a2s == v2 && a13 == v13 && a2p1 == v2 && a14 == v14 &&
  a2sl == v2 && a7sl == v7 && ptrU' == ptrU && a2p2 == v2 && a0z == v0 &&
  a21 == v21 && a19 == v19 && a23 == v23 && dcU' == dcU && a5b == v5 &&
  a16z == v16 && a25 == v25 && a16f == v16 && a5f == v5 && a2ld == v2 && a28 == v28

/-- U-side block `b4` of `encode_calldata<E>`. -/
def ecU_b4 (f : HFunc) (arity v0 : Nat) (v1? : Option Nat) (v2 v5 v6 v7 id4 predId : Nat)
    (bufS dcU : String) : Option (String × String × String × String × String × String) :=
  match f.block? id4 with
  | some b4 =>
    match b4.phis, b4.body, b4.term with
    | [⟨v12, .int 256, inc⟩],
      [⟨[(v13, .struct bufS13)], .base (.call nuU [.var a12])⟩,
       ⟨[], .objStore (.struct bufSst) (.var a2s) (.var a13)⟩,
       ⟨[(v14, .int 256)], .base (.call ptrU [.var a2p1])⟩,
       ⟨[(v16, .int 256)], .base (.bin .add (.var a14) (.imm 256 4))⟩,
       ⟨[], .base (.call setLenU [.var a2sl, .var a7sl])⟩,
       ⟨[(v19, .int 256)], .base (.call ptrU' [.var a2p2])⟩,
       ⟨[(v21, .int 256)], .base (.cast .zext (.var a0z) (.int 256))⟩,
       ⟨[(v23, .int 256)], .base (.bin .shl (.imm 256 224) (.var a21))⟩,
       ⟨[], .base (.mstore (.var a19) (.var a23) (.int 256))⟩,
       ⟨[(v25, .int 256)], .base (.call dcU' [.var a5b])⟩,
       ⟨[], .base (.call zbU [.var a16z, .var a25])⟩,
       ⟨[(v26, .struct _)], .base (.call frpU [.var a16f, .var a5f])⟩,
       ⟨[], .base (.call encU encArgsU)⟩,
       ⟨[(v28, .struct bufSld)], .objLoad (.struct bufSld') (.var a2ld)⟩],
      .base (.ret [.var a28]) =>
      if ecU_b4_cond arity v0 v1? v2 v5 v6 v7 predId v12 inc
          v13 v14 v16 v19 v21 v23 v25 v26 v28
          bufS bufS13 bufSst bufSld bufSld' ptrU ptrU' dcU dcU'
          a12 a2s a13 a2p1 a14 a2sl a7sl a2p2 a0z a21 a19 a23 a5b a16z a25 a16f a5f a2ld a28
          encArgsU
      then some (nuU, ptrU, setLenU, zbU, frpU, encU)
      else none
    | _, _, _ => none
  | none => none

/-- N-side entry, roots, inputs, `nb0`, and live branch (`nb4+nb1` or `nb2`) of `encode_calldata<E>`. -/
def ecN_b0 (P : Program) (b : Body) (arity : Nat) : Option (ValueId × ValueId × ValueId × FuncId × FuncId) :=
  if !(b.entry == 0 && b.paramCount == 2 && b.blocks.size == 5 &&
       b.roots.size == 3 && b.inputs.size == 2 && simpleNoFlags b && 2 ≤ b.values.size) then none
  else
  let rootsOk := match b.roots[0]?, b.roots[1]?, b.roots[2]? with
    | some r0, some r1, some r2 =>
      (match r0.kind with | .paramPlace 1 => true | _ => false) &&
      (match r1.kind with | .localSlot _ => true | _ => false) &&
      (match r2.kind with | .localSlot _ => true | _ => false) &&
      (match P.types[r0.ty]? with
       | some ti => match ti.kind with | .capability .. => false | _ => true
       | none => false)
    | _, _, _ => false
  let inputsOk := match b.inputs.toList with
    | [⟨.param 0 _ false, .value 0⟩, ⟨.param 1 _ false, .root 0⟩] =>
      match b.values[0]? with
      | some vi0 => isIntTy P vi0.ty 32 false
      | none => false
    | _ => false
  if !(rootsOk && inputsOk) then none
  else match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[4]? with
  | some nb0, some nb1, some nb2, some nb4 =>
    if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb4.params.isEmpty) then none
    else match nb0.statements.toList, nb0.terminator with
    | [⟨_, .define n2 (.const c4)⟩,
       ⟨_, .define n3 (.forward fn2)⟩,
       ⟨_, .define n4 (.makeView ⟨.root 0, p0v, _⟩ .read)⟩,
       ⟨_, .define n5 (.call _ apsN argsAps effsAps)⟩,
       ⟨_, .define n6 (.forward fn5)⟩,
       ⟨_, .define n7 (.call _ dcN argsDc1 effsDc1)⟩,
       ⟨_, .define n8 (.binary (.add .wrapping) opAddL opAddR)⟩,
       ⟨_, .define n9 (.forward fn8)⟩,
       ⟨_, .define n10 (.const cHead)⟩,
       ⟨_, .define n11 (.const c28)⟩,
       ⟨_, .define n12 (.binary (.comp .lt) opLt1L opLt1R)⟩],
      .branch opBr1 tThen1 tElse1 =>
      let headSizeExpected := if arity == 0 then 0 else 32
      let b0Vars := [0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
      let b0Ok :=
        b0Vars.Nodup && b0Vars.all (· < b.values.size) &&
        sconstInt? P c4 == some 4 && fn2.value == n2 && p0v.isEmpty &&
        callArgsIs argsAps effsAps [n4] && fn5.value == n5 &&
        callArgsIs argsDc1 effsDc1 [n6] &&
        opAddL.value == n3 && opAddR.value == n7 && fn8.value == n8 &&
        (match b.values[n3]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
        sconstInt? P cHead == some headSizeExpected && sconstInt? P c28 == some 28 &&
        opLt1L.value == n10 && opLt1R.value == n11 &&
        (match b.values[n10]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
        opBr1.value == n12 &&
        tThen1.block == 4 && tThen1.args.isEmpty &&
        tElse1.block == 2 && tElse1.args.isEmpty
      let midOk :=
        if arity == 0 then
          match nb4.statements.toList, nb4.terminator, nb1.statements.toList, nb1.terminator with
          | [⟨_, .define n13 (.const c32a)⟩,
             ⟨_, .define n14 (.binary (.comp .lt) opLt2L opLt2R)⟩],
            .branch opBr2 tThen2 _,
            [⟨_, .define n15 (.const c32b)⟩,
             ⟨_, .define n16 (.forward fn15)⟩],
            .goto tG1 =>
            n13 < b.values.size && n14 < b.values.size &&
            n15 < b.values.size && n16 < b.values.size &&
            [0, n3, n6, n9, n13, n14, n15, n16].Nodup &&
            sconstInt? P c32a == some 32 && opLt2L.value == n9 && opLt2R.value == n13 &&
            (match b.values[n9]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
            opBr2.value == n14 && tThen2.block == 1 && tThen2.args.isEmpty &&
            sconstInt? P c32b == some 32 && fn15.value == n15 &&
            tG1.block == 3 && tG1.args.size == 1 && tG1.args[0]!.value == n16
          | _, _, _, _ => false
        else
          match nb2.statements.toList, nb2.terminator with
          | [⟨_, .define n17 (.forward fn9)⟩], .goto tG2 =>
            n17 < b.values.size && [0, n3, n6, n9, n17].Nodup &&
            fn9.value == n9 && tG2.block == 3 && tG2.args.size == 1 && tG2.args[0]!.value == n17
          | _, _ => false
      if b0Ok && midOk then some (n3, n6, n9, apsN, dcN) else none
    | _, _ => none
  | _, _, _, _ => none

/-- N-side block `nb3` first half (statements 0..11) of `encode_calldata<E>`. -/
def ecN_b3_p1 (b : Body) (nb3 : Block) (n3 n6 n9 : ValueId) :
    Option (ValueId × ValueId × FuncId × FuncId × FuncId × FuncId) :=
  match nb3.params.toList, nb3.statements.toList.take 12 with
  | [nParam],
    [⟨_, .define n18 (.forward fnP)⟩,
     ⟨_, .define n19 (.call _ nuN argsNu effsNu)⟩,
     ⟨_, .define n20 (.forward fn19)⟩,
     ⟨_, .store ⟨.root 1, pS1, _⟩ op20⟩,
     ⟨sidD19, .drop (.value n19d)⟩,
     ⟨_, .define n21 (.makeView ⟨.root 1, pV1a, _⟩ .read)⟩,
     ⟨_, .define n22 (.call _ ptrN argsPtr1 effsPtr1)⟩,
     ⟨_, .define n23 (.call _ offN argsOff effsOff)⟩,
     ⟨_, .define n24 (.forward fn23)⟩,
     ⟨_, .define n25 (.borrow ⟨.root 1, pB1, _⟩ .mut _)⟩,
     ⟨_, .define n26 (.call _ setLenN argsSl effsSl)⟩,
     ⟨_, .end n25e⟩] =>
    let p1Vars := [0, n3, n6, n9, nParam, n18, n19, n20, n21, n22, n23, n24, n25, n26]
    if p1Vars.Nodup && p1Vars.all (· < b.values.size) &&
       fnP.value == nParam && callArgsIs argsNu effsNu [n18] &&
       fn19.value == n19 && pS1.isEmpty && op20.value == n20 &&
       n19d == n19 && dropNoopOk b sidD19 &&
       pV1a.isEmpty && callArgsIs argsPtr1 effsPtr1 [n21] &&
       callArgsIs argsOff effsOff [n22, n3] && fn23.value == n23 &&
       pB1.isEmpty && callArgsIs argsSl effsSl [n25, n9] && n25e == n25
    then some (nParam, n24, nuN, ptrN, offN, setLenN)
    else none
  | _, _ => none

/-- N-side block `nb3` second half (statements 12..26 and terminator) of `encode_calldata<E>`. -/
def ecN_b3_p2 (P : Program) (b : Body) (nb3 : Block) (n6 n24 : ValueId) (ptrN dcN : FuncId) :
    Option (FuncId × FuncId × FuncId × FuncId) :=
  match nb3.statements.toList.drop 12, nb3.terminator with
  | [⟨_, .define n27 (.makeView ⟨.root 1, pV1b, _⟩ .read)⟩,
     ⟨_, .define n28 (.call _ ptrN' argsPtr2 effsPtr2)⟩,
     ⟨_, .define n29 (.forward fn0)⟩,
     ⟨_, .define n30 (.scalarCast op29 tyU256)⟩,
     ⟨_, .define n31 (.const c224)⟩,
     ⟨_, .define n32 (.binary .shl opShlL opShlR)⟩,
     ⟨_, .define n33 (.call _ msN argsMs effsMs)⟩,
     ⟨_, .define n34 (.call _ dcN' argsDc2 effsDc2)⟩,
     ⟨_, .define n35 (.call _ zbN argsZb effsZb)⟩,
     ⟨_, .define n36 (.call _ frpN argsFrp effsFrp)⟩,
     ⟨_, .store ⟨.root 2, pS2, _⟩ op36⟩,
     ⟨_, .define n37 (.makeView ⟨.root 0, pV0b, _⟩ .read)⟩,
     ⟨_, .define n38 (.makeView ⟨.root 2, pV2, _⟩ .read)⟩,
     ⟨_, .define n39 (.call _ encN argsEnc effsEnc)⟩,
     ⟨_, .define n40 (.load ⟨.root 1, pL1, _⟩ _)⟩],
    .return (some nr) =>
    let p2Vars := [0, n6, n24, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40]
    let p2Ok :=
      p2Vars.Nodup && [n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40].all (· < b.values.size) &&
      pV1b.isEmpty && ptrN' == ptrN && callArgsIs argsPtr2 effsPtr2 [n27] &&
      fn0.value == 0 && op29.value == n29 && isIntTy P tyU256 256 false &&
      (match b.values[n29]? with | some vi => isIntTy P vi.ty 32 false | none => false) &&
      sconstInt? P c224 == some 224 &&
      opShlL.value == n30 && opShlR.value == n31 &&
      (match b.values[n30]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
      callArgsIs argsMs effsMs [n28, n32] &&
      dcN' == dcN && callArgsIs argsDc2 effsDc2 [n6] &&
      callArgsIs argsZb effsZb [n24, n34] &&
      callArgsIs argsFrp effsFrp [n24, n6] &&
      pS2.isEmpty && op36.value == n36 &&
      pV0b.isEmpty && pV2.isEmpty && callArgsIs argsEnc effsEnc [n37, n38] &&
      pL1.isEmpty && nr.value == n40
    if p2Ok then some (msN, zbN, frpN, encN) else none
  | _, _ => none

/-- `std::evm::effects::encode_calldata<E>` for 0-field (`arity = 0`) or 1-word scalar (`arity = 1`) struct `E`. -/
def encodeCalldataOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match ecU_b01 U f arity with
    | some (v0, v1?, v2, v5, v6, v7, id4, predId, _, bufS, apsU, dcU) =>
      match ecU_b4 f arity v0 v1? v2 v5 v6 v7 id4 predId bufS dcU with
      | some (nuU, ptrU, setLenU, zbU, frpU, encU) =>
        match ecN_b0 P b arity, b.blocks[3]? with
        | some (n3, n6, n9, apsN, dcN), some nb3 =>
          match ecN_b3_p1 b nb3 n3 n6 n9 with
          | some (_, n24, nuN, ptrN, offN, setLenN) =>
            match ecN_b3_p2 P b nb3 n6 n24 ptrN dcN with
            | some (msN, zbN, frpN, encN) =>
              errAbiPayloadSizeOk P U apsU apsN arity &&
              downcastUncheckedOk P U dcU dcN &&
              Fe.Link2.newUninitOk P U nuU nuN &&
              memBufFieldLoadOk P U ptrU ptrN 0 &&
              ptrOffsetBytesBuiltinOk P offN &&
              setLenOk P U setLenU setLenN &&
              mstoreBuiltinOk P msN &&
              zeroBytesOk P U zbU zbN &&
              abiFrameFromRawPartsOk P U frpU frpN &&
              errEncodeOk P U encU encN arity
            | none => false
          | none => false
        | _, _ => false
      | none => false
    | none => false
  | _, _ => false

/-- `std::evm::effects::encode_error<E>`: passes the 32-bit selector constant and `E` to `encode_calldata<E>`. -/
def encodeErrorOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (arity : Nat) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some (uParams, b1), some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    let uArgOk : Option (String × Nat) :=
      match arity, uParams, b1.body, b1.term with
      | 0, [], [⟨[(v3, .struct _)], .base (.call ecU [.imm 32 selU])⟩], .base (.ret [.var v3']) =>
        if v3' == v3 && selU < 2 ^ 32 then some (ecU, selU) else none
      | 1, [(v0, .struct _)], [⟨[(v3, .struct _)], .base (.call ecU [.imm 32 selU, .var a0])⟩], .base (.ret [.var v3']) =>
        if a0 == v0 && v3' == v3 && selU < 2 ^ 32 then some (ecU, selU) else none
      | _, _, _, _ => none
    match uArgOk, b.blocks[0]? with
    | some (ecU, selU), some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define n1 (.const cSel)⟩,
         ⟨_, .define n2 (.forward fn0)⟩,
         ⟨_, .define n3 (.call _ ecN argsEc effsEc)⟩],
        .return (some nr) =>
        [0, n1, n2, n3].Nodup &&
        n1 < b.values.size && n2 < b.values.size && n3 < b.values.size &&
        sconstU32? P cSel == some selU &&
        fn0.value == 0 && callArgsIs argsEc effsEc [n1, n2] && nr.value == n3 &&
        encodeCalldataOk P U ecU ecN arity
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- Scalar field classes accepted by 1-word `revert_error<E>`. -/
def isRevertScalarClass : Class → Bool
  | .word bits false => decide (bits = 1 ∨ (1 < bits ∧ bits ≤ 256))
  | _ => false

/-- Top-level checker for `std::evm::effects::revert_error<E>` (`arity = 0` or `1`). -/
def revertErrorOk (P : Program) (U : HModule) (B : Budgets) (r : FnRec) : Bool :=
  match r.origin with
  | .body fid _ false =>
    let arity? : Option Nat :=
      match r.params with
      | [] => if 32 ≤ budgetOf B r.symbol then some 0 else none
      | [⟨.param 0, .agg (.cons fc .nil)⟩] =>
        if isRevertScalarClass fc && 64 ≤ budgetOf B r.symbol then some 1 else none
      | _ => none
    match arity?, U.func? r.symbol, bodyOf P fid with
    | some arity, some _, some b =>
      r.arity == 1 && r.ret == .erased &&
      match uSingleBlock? U r.symbol with
      | some (uParams, b1) =>
        let uOk : Option (String × String × String) :=
          match arity, uParams, b1.body, b1.term with
          | 0, [],
            [⟨[(v2, .struct _)], .base (.call eeU [])⟩,
             ⟨[(v3, .int 256)], .base (.call ptrU [.var a2p])⟩,
             ⟨[(v4, .int 256)], .base (.call lenU [.var a2l])⟩],
            .base (.evmRevert (.var a3) (.var a4)) =>
            if a2p == v2 && a2l == v2 && a3 == v3 && a4 == v4 && [v2, v3, v4].Nodup then
              some (eeU, ptrU, lenU)
            else none
          | 1, [(v0, .struct _)],
            [⟨[(v2, .struct _)], .base (.call eeU [.var a0])⟩,
             ⟨[(v3, .int 256)], .base (.call ptrU [.var a2p])⟩,
             ⟨[(v4, .int 256)], .base (.call lenU [.var a2l])⟩],
            .base (.evmRevert (.var a3) (.var a4)) =>
            if a0 == v0 && a2p == v2 && a2l == v2 && a3 == v3 && a4 == v4 && [v0, v2, v3, v4].Nodup then
              some (eeU, ptrU, lenU)
            else none
          | _, _, _, _ => none
        match uOk with
        | some (eeU, ptrU, lenU) =>
          b.entry == 0 && b.paramCount == 1 && b.blocks.size == 1 &&
          b.roots.size == 1 && b.inputs.size == 1 && simpleNoFlags b && 1 ≤ b.values.size &&
          (match b.roots[0]? with
           | some rt0 => match rt0.kind with | .localSlot _ => true | _ => false
           | none => false) &&
          (match b.inputs.toList with
           | [⟨.param 0 _ false, .value 0⟩] =>
             (match b.values[0]? with
              | some vi0 => match P.types[vi0.ty]? with
                | some ti => match ti.kind with | .capability .. => false | _ => true
                | none => false
              | none => false)
           | _ => false) &&
          match b.blocks[0]? with
          | some blk =>
            blk.params.isEmpty &&
            match blk.statements.toList, blk.terminator with
            | [⟨_, .define n1 (.forward fn0)⟩,
               ⟨_, .define n2 (.call _ eeN argsEe effsEe)⟩,
               ⟨_, .define n3 (.forward fn2)⟩,
               ⟨_, .store ⟨.root 0, pS0, _⟩ op3⟩,
               ⟨sidD2, .drop (.value n2d)⟩,
               ⟨_, .define n4 (.makeView ⟨.root 0, pV0a, _⟩ .read)⟩,
               ⟨_, .define n5 (.call _ ptrN argsPtr effsPtr)⟩,
               ⟨_, .define n6 (.makeView ⟨.root 0, pV0b, _⟩ .read)⟩,
               ⟨_, .define n7 (.call _ lenN argsLen effsLen)⟩,
               ⟨_, .define n8 (.scalarCast op7 tyU256)⟩,
               ⟨_, .define n9 (.call _ revN argsRev effsRev)⟩],
              .unreachable =>
              let nVars := [0, n1, n2, n3, n4, n5, n6, n7, n8, n9]
              nVars.Nodup && nVars.all (· < b.values.size) &&
              fn0.value == 0 && callArgsIs argsEe effsEe [n1] &&
              fn2.value == n2 && pS0.isEmpty && op3.value == n3 &&
              n2d == n2 && dropNoopOk b sidD2 &&
              pV0a.isEmpty && callArgsIs argsPtr effsPtr [n4] &&
              pV0b.isEmpty && callArgsIs argsLen effsLen [n6] &&
              op7.value == n7 && isIntTy P tyU256 256 false &&
              (match b.values[n7]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
              callArgsIs argsRev effsRev [n5, n8] &&
              encodeErrorOk P U eeU eeN arity &&
              memBufFieldValOk P U 0 ptrU ptrN &&
              memBufFieldValOk P U 1 lenU lenN &&
              revertBuiltinOk P revN
            | _, _ => false
          | none => false
        | none => false
      | none => false
    | _, _, _ => false
  | _ => false

theorem revertErrorOk_body {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : revertErrorOk P U B r = true) :
    ∃ fid func owner proj dimpl res body, r.func? = some fid ∧
      P.funcs[fid]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold revertErrorOk at h
  cases ho : r.origin with
  | synthetic _ => simp [ho] at h
  | heap _ _ _ => simp [ho] at h
  | body fid nparams unw =>
    cases unw with
    | true => simp [ho] at h
    | false =>
      rw [ho] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i arity f b _ hf hb
      unfold bodyOf nBodyOf at hb
      cases hfn : P.funcs[fid]? with
      | none => simp [hfn] at hb
      | some func =>
        rw [hfn] at hb
        cases hfk : func.kind with
        | intrinsic _ _ _ _ => simp [hfk] at hb
        | body owner proj dimpl res body' =>
          exact ⟨fid, func, owner, proj, dimpl, res, body', by simp [FnRec.func?, ho], hfn, hfk⟩

end Fe.Link2.RevertError
