import Fe.Sonatina.Link2.EventsCheck
import Fe.Sonatina.Link2.CallPrimitives

/-!
# Link 2 M5a: Decidable structural checker for `Call::send_value`

Kernel-decidable structural matchers (`HFunc` + `Fe.IR.Body` + `Fe.IR.Program`) for the `send_value` call chain
(`MemBuffer::empty`, `MemBuffer::with_capacity`, `MemSlice::empty`, `cast<u8, u8>`, `Wei::as_wei`,
`MemBuffer::capacity`, `MemBuffer::set_len`, `finish_raw_call`, `raw_call`, and `send_value`), reusing M3/M4's
checked helpers (`allocBytesOk`, `sliceFieldLoadOk`, `sliceFieldLoadNOk`, `fromRawPartsNOk`, `memBufferDropNOk`,
`idWordUOk`, `simpleNoFlags`, `simpleInputs0`).
-/

namespace Fe.Link2.SendValue

open Fe.IR Fe.Sonatina Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule)

/-- Check that `b.values[v]?.ty` is a capability type (view/ref/mut). -/
def hasCapTarget (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some info =>
    match P.types[info.ty]? with
    | some ti => match ti.kind with | .capability .. => true | _ => false
    | none => false
  | none => false

/-- Check that `b.values[v]?.ty` is a capability targeting a struct with at least `fidx + 1` fields. -/
def hasCapField (P : Program) (b : Body) (v : ValueId) (fidx : Nat) : Bool :=
  match b.values[v]? with
  | some info =>
    match P.types[info.ty]? with
    | some ci =>
      match ci.kind with
      | .capability _ sty =>
        match P.types[sty]? with
        | some si => match si.kind with | .struct fs => fidx < fs.size | _ => false
        | none => false
      | _ => false
    | none => false
  | none => false

/-- Check that `b.values[v]?.ty` is a `view` capability targeting a struct with at least `fidx + 1` fields. -/
def hasViewField (P : Program) (b : Body) (v : ValueId) (fidx : Nat) : Bool :=
  match b.values[v]? with
  | some info =>
    match P.types[info.ty]? with
    | some ci =>
      match ci.kind with
      | .capability .view sty =>
        match P.types[sty]? with
        | some si => match si.kind with | .struct fs => fidx < fs.size | _ => false
        | none => false
      | _ => false
    | none => false
  | none => false

/-- Check a root-free body with `n` params mapped 1-to-1 to values `0..n-1`, no flags, and per-param type predicate. -/
def inputsShapeOk (P : Program) (b : Body) (preds : List (TypeInfo → Bool)) : Bool :=
  let n := preds.length
  b.entry == 0 && b.paramCount == n && b.roots.isEmpty && b.inputs.size == n &&
  (n ≤ b.values.size) && simpleNoFlags b &&
  (preds.zipIdx).all fun (pred, i) =>
    match b.inputs[i]?, b.values[i]? with
    | some inp, some vi =>
      (match inp.input with | .param idx _ false => idx == i | _ => false) &&
      (inp.target == .value i) &&
      match P.types[vi.ty]? with
      | some ti => pred ti
      | none => false
    | _, _ => false

def isNonCapTy (ti : TypeInfo) : Bool :=
  match ti.kind with | .capability .. => false | _ => true

def isCapTy (ti : TypeInfo) : Bool :=
  match ti.kind with | .capability .. => true | _ => false

def isWordOrPtrTy (P : Program) (ty : TypeId) : Bool :=
  let u := unwrapViewTy P ty
  P.types[ty]?.isSome && (Fe.Link2.isIntTy P u 256 false || Fe.Link2.isPtrTy P u)

def rdsBuiltinOk (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .ReturnDataSize) ps res _ =>
      ps.isEmpty && Fe.Link2.isIntTy P res 256 false
    | _ => false
  | none => false

def callBuiltinOk (P : Program) (fid : FuncId) : Bool :=
  match P.funcs[fid]? with
  | some fn =>
    match fn.kind with
    | .intrinsic (.builtin .Call) ps res _ =>
      ps.size == 7 && ps.all (isWordOrPtrTy P) && Fe.Link2.isIntTy P res 256 false
    | _ => false
  | none => false


/-- Check a 3-word (`[i256, i256, i256]`) struct layout in U. -/
def isBufStruct (U : HModule) (sName : String) : Bool :=
  U.structs.lookup sName == some [.int 256, .int 256, .int 256]

/-- Check a 2-word (`[i256, i256]`) struct layout in U. -/
def isSliceStruct (U : HModule) (sName : String) : Bool :=
  U.structs.lookup sName == some [.int 256, .int 256]

/-- Check a 1-word (`[i256]`) struct layout in U. -/
def isWord1Struct (U : HModule) (sName : String) : Bool :=
  U.structs.lookup sName == some [.int 256]

/-- Check a `(i1, i256)` (`RawCallOutcome`) struct layout in U. -/
def isOutcomeStruct (U : HModule) (sName : String) : Bool :=
  U.structs.lookup sName == some [.int 1, .int 256]

/-- Follow up to `fuel` empty unconditional jump blocks in U, returning the destination block. -/
def followEmptyJumps (f : HFunc) : Nat → Nat → Option HBlock
  | 0, id => f.block? id
  | fuel + 1, id =>
    match f.block? id with
    | some blk =>
      if blk.phis.isEmpty && blk.body.isEmpty then
        match blk.term with
        | .base (.jump nxt) => followEmptyJumps f fuel nxt
        | _ => some blk
      else some blk
    | none => none

/-- `core::ptr::cast<u8, u8>`: U identity on `i256`; N two `forward`s returning param 0. -/
def castIdOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  Events.idWordUOk U gU &&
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

/-- `core::ptr::MemBuffer::with_capacity`: U calls `alloc_bytes v0` and builds `{ptr, 0, v0}`;
    N calls `alloc_bytes(0)`, `const 0`, `forward 0`, `aggregateMake [ptr, 0, cap]`. -/
def withCapacityOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(a0, .int 256)], b1), some b =>
    simpleBody P b 1 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(v2, .int 256)], .base (.call allocU [.var pa0])⟩,
       ⟨[(v4, .struct sName)], .aggMake (.struct msName) [.op (.var mv2), .op (.imm 256 0), .op (.var ma0)]⟩],
      .base (.ret [.var rv4]),
      some blk =>
      isBufStruct U sName && msName == sName &&
      decide [a0, v2, v4].Nodup &&
      pa0 == a0 && mv2 == v2 && ma0 == a0 && rv4 == v4 &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define n1 (.call _ allocN argsA effA)⟩,
         ⟨_, .define n2 (.const c0)⟩,
         ⟨_, .define n3 (.forward f0)⟩,
         ⟨_, .define n4 (.aggregateMake _ fields)⟩],
        .return (some nret) =>
        decide [0, n1, n2, n3, n4].Nodup &&
        n1 < b.values.size && n2 < b.values.size && n3 < b.values.size && n4 < b.values.size &&
        callArgsIs argsA effA [0] &&
        sconstInt? P c0 == some 0 &&
        f0.value == 0 &&
        argVals fields == [n1, n2, n3] &&
        nret.value == n4 &&
        allocBytesOk P U allocU allocN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::MemBuffer::empty`: U calls `with_capacity 0`; N calls `with_capacity(0)`. -/
def memBufEmptyOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([], b1), some b =>
    simpleBody P b 0 && b.blocks.size == 1 &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(v1, .struct sName)], .base (.call wcU [.imm 256 0])⟩],
      .base (.ret [.var rv1]),
      some blk =>
      isBufStruct U sName && rv1 == v1 &&
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define n0 (.const c0)⟩,
         ⟨_, .define n1 (.call _ wcN argsW effW)⟩],
        .return (some nret) =>
        n0 < b.values.size && n1 < b.values.size &&
        sconstInt? P c0 == some 0 &&
        callArgsIs argsW effW [n0] &&
        nret.value == n1 &&
        withCapacityOk P U wcU wcN
      | _, _ => false
    | _, _, _ => false
  | _, _ => false

/-- `core::ptr::MemSlice<u8>::empty` (N projection body, matched against U's inlined `alloc_bytes 0` + `cast`). -/
def memSliceEmptyNOk (P : Program) (U : HModule) (allocU castU : String) (gN : FuncId) : Bool :=
  match P.funcs[gN]? with
  | some fn =>
    match fn.kind with
    | .body _ true false _ b =>
      simpleBody P b 0 && b.blocks.size == 2 &&
      match b.blocks[0]?, b.blocks[1]? with
      | some blk0, some blk1 =>
        blk0.params.isEmpty && blk1.params.isEmpty &&
        match blk0.statements.toList, blk0.terminator, blk1.statements.toList, blk1.terminator with
        | [⟨_, .define n0 (.const c0)⟩,
           ⟨_, .define n1 (.call _ allocN argsA effA)⟩,
           ⟨_, .define n2 (.call _ castN argsC effC)⟩,
           ⟨_, .define n3 (.const c3)⟩,
           ⟨_, .define n4 (.call _ frpN argsF effF)⟩],
          .yield opY ⟨1, aY⟩,
          [⟨_, .end acc4⟩], .return none =>
          decide [n0, n1, n2, n3, n4].Nodup &&
          n0 < b.values.size && n1 < b.values.size && n2 < b.values.size &&
          n3 < b.values.size && n4 < b.values.size &&
          sconstInt? P c0 == some 0 &&
          callArgsIs argsA effA [n0] &&
          callArgsIs argsC effC [n1] &&
          sconstInt? P c3 == some 0 &&
          callArgsIs argsF effF [n2, n3] &&
          opY.value == n4 && aY.isEmpty && acc4 == n4 &&
          allocBytesOk P U allocU allocN &&
          castIdOk P U castU castN &&
          fromRawPartsNOk P frpN
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | none => false

/-- `std::evm::units::Wei::as_wei`: U `extract_value v0 0`; N `load (capTarget 0) [.field 0]`. -/
def asWeiOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(a0, .struct sName)], b1), some b =>
    isWord1Struct U sName &&
    match b1.body, b1.term with
    | [⟨[(v3, .int 256)], .extractConst (.var ea0) 0⟩], .base (.ret [.var rv3]) =>
      ea0 == a0 && rv3 == v3 &&
      sliceFieldLoadNOk P gN 0 && hasViewField P b 0 0
    | _, _ => false
  | _, _ => false

/-- `MemBuffer` field load (`ptr` = 0, `capacity` = 2) on a 3-word `objref<@buf>` in U and `capTarget 0` in N. -/
def memBufFieldLoadUOk (U : HModule) (gU : String) (fidx : Nat) : Bool :=
  match uSingleBlock? U gU with
  | some ([(a0, .objRef (.struct sName))], b1) =>
    isBufStruct U sName &&
    match b1.body, b1.term with
    | [⟨[(v3, .objRef (.int 256))], .objProj (.struct psName) (.var pa0) [.imm 256 pidx]⟩,
       ⟨[(v4, .int 256)], .objLoad (.int 256) (.var la3)⟩],
      .base (.ret [.var ra4]) =>
      psName == sName && pa0 == a0 && pidx == fidx && la3 == v3 && ra4 == v4
    | _, _ => false
  | _ => false

def memBufFieldLoadOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) (fidx : Nat) : Bool :=
  memBufFieldLoadUOk U gU fidx && sliceFieldLoadNOk P gN fidx

/-- `core::ptr::MemBuffer::set_len`: checks `newLen > cap` (branching to OOB vs storing `newLen` into field 1).
    Only the `newLen ≤ cap` path is checked (used by `finish_raw_call` where `newLen = min rds cap ≤ cap`). -/
def setLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(a0, .objRef (.struct sName)), (a1, .int 256)], some b0 =>
      isBufStruct U sName &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      (match b0.term with
       | .base (.jump id1) =>
         match f.block? id1 with
         | some b1 =>
           b1.phis.isEmpty &&
           match b1.body, b1.term with
           | [⟨[(v5, .objRef (.int 256))], .objProj (.struct ps5) (.var pa5) [.imm 256 2]⟩,
              ⟨[(v6, .int 256)], .objLoad (.int 256) (.var lv5)⟩,
              ⟨[(v7, .int 1)], .base (.cmp .gt (.var ca1) (.var cv6))⟩],
             .base (.br (.var br7) _ id3) =>
             decide [a0, a1, v5, v6, v7].Nodup &&
             ps5 == sName && pa5 == a0 && lv5 == v5 && ca1 == a1 && cv6 == v6 && br7 == v7 &&
             match followEmptyJumps f 2 id3 with
             | some b4 =>
               b4.phis.isEmpty &&
               match b4.body, b4.term with
               | [⟨[(v11, .objRef (.int 256))], .objProj (.struct ps11) (.var pa11) [.imm 256 1]⟩,
                  ⟨[], .objStore (.int 256) (.var sv11) (.var sa1)⟩],
                 .base (.ret []) =>
                 decide [a0, a1, v11].Nodup &&
                 ps11 == sName && pa11 == a0 && sv11 == v11 && sa1 == a1
               | _, _ => false
             | none => false
           | _, _ => false
         | none => false
       | _ => false) &&
      inputsShapeOk P b [isCapTy, isNonCapTy] && hasCapField P b 0 2 && hasCapField P b 0 1 &&
      match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
      | some blk0, some blk2, some blk3 =>
        blk0.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
        match blk0.statements.toList, blk0.terminator,
              blk2.statements.toList, blk2.terminator,
              blk3.statements.toList, blk3.terminator with
        | [⟨_, .define n2 (.forward f1)⟩,
           ⟨_, .define n3 (.load ⟨.capabilityTarget 0, pth2, _⟩ _)⟩,
           ⟨_, .define n4 (.binary (.comp .gt) opL opR)⟩],
          .branch opCond _ ⟨2, a2⟩,
          [⟨_, .define n6 (.const (.value .unit))⟩,
           ⟨_, .define n7 (.forward f6)⟩],
          .goto ⟨3, a3⟩,
          [⟨_, .define n8 (.forward f1')⟩,
           ⟨_, .store ⟨.capabilityTarget 0, pth1, _⟩ opVal⟩,
           ⟨_, .define n9 (.const (.value .unit))⟩],
          .return none =>
          decide [0, 1, n2, n3, n4, n6, n7, n8, n9].Nodup &&
          n2 < b.values.size && n3 < b.values.size && n4 < b.values.size &&
          n6 < b.values.size && n7 < b.values.size && n8 < b.values.size && n9 < b.values.size &&
          f1.value == 1 && (b.values[n2]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false && projFieldIs pth2 2 &&
          opL.value == n2 && opR.value == n3 && opCond.value == n4 && a2.isEmpty &&
          f6.value == n6 && a3.isEmpty &&
          f1'.value == 1 && projFieldIs pth1 1 && opVal.value == n8
        | _, _, _, _, _, _ => false
      | _, _, _ => false
    | _, _ => false
  | _, _ => false

/-- `std::evm::effects::finish_raw_call` for a zero-capacity return `MemBuffer` (`cap = 0`, so `rds < cap` is always
    false and the `else` branch runs `set_len(ret, 0)` and returns `RawCallOutcome { success, return_data_size }`). -/
def finishRawCallOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    match f.params, f.blocks.head? with
    | [(a0, .int 1), (a1, .objRef (.struct bufS))], some b0 =>
      isBufStruct U bufS &&
      b0.phis.isEmpty && b0.body.isEmpty &&
      (match b0.term with
       | .base (.jump id1) =>
         match f.block? id1 with
         | some b1 =>
           b1.phis.isEmpty &&
           match b1.body, b1.term with
           | [⟨[(v2, .int 256)], .base (.evm .returnDataSize [])⟩,
              ⟨[(v4, .int 256)], .base (.call capU [.var ca1])⟩,
              ⟨[(v5, .int 1)], .base (.cmp .lt (.var cv2) (.var cv4))⟩],
             .base (.br (.var br5) _ id3) =>
             ca1 == a1 && cv2 == v2 && cv4 == v4 && br5 == v5 &&
             match f.block? id3 with
             | some b3 =>
               b3.phis.isEmpty &&
               match b3.body, b3.term with
               | [⟨[(v9, .int 256)], .base (.call capU' [.var ca1'])⟩], .base (.jump id4) =>
                 capU' == capU && ca1' == a1 &&
                 match f.block? id4 with
                 | some b4 =>
                   match b4.phis, b4.body, b4.term with
                   | [⟨v10, .int 256, inc⟩],
                     [⟨[], .base (.call setLenU [.var sa1, .var sv10])⟩,
                      ⟨[(v15, .struct outS)], .aggMake (.struct moutS) [.op (.var ma0), .op (.var mv2)]⟩],
                     .base (.ret [.var rv15]) =>
                     isOutcomeStruct U outS && moutS == outS &&
                     decide [a0, a1, v2, v4, v5, v9, v10, v15].Nodup &&
                     (inc.find? (·.2 == id3) == some (.var v9, id3)) &&
                     sa1 == a1 && sv10 == v10 && ma0 == a0 && mv2 == v2 && rv15 == v15 &&
                     -- N side of finish_raw_call
                     inputsShapeOk P b [isNonCapTy, isCapTy] && hasCapTarget P b 1 &&
                     match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
                     | some blk0, some blk2, some blk3 =>
                       blk0.params.isEmpty && blk2.params.isEmpty &&
                       match blk0.statements.toList, blk0.terminator,
                             blk2.statements.toList, blk2.terminator,
                             blk3.params.toList, blk3.statements.toList, blk3.terminator with
                       | [⟨_, .define n3 (.call _ rdsN argsR effR)⟩,
                          ⟨_, .define n4 (.forward f3)⟩,
                          ⟨_, .define n5 (.makeView ⟨.capabilityTarget 1, pth5, _⟩ .read)⟩,
                          ⟨_, .define n6 (.call _ capN argsC effC)⟩,
                          ⟨_, .define n7 (.scalarCast sc6 scTy)⟩,
                          ⟨_, .define n8 (.binary (.comp .lt) opL opR)⟩],
                         .branch opCond _ ⟨2, a2⟩,
                         [⟨_, .define n11 (.makeView ⟨.capabilityTarget 1, pth11, _⟩ .read)⟩,
                          ⟨_, .define n12 (.call _ capN' argsC' effC')⟩,
                          ⟨_, .define n13 (.forward f12)⟩],
                         .goto ⟨3, a3⟩,
                         [p0],
                         [⟨_, .define n14 (.forward fp0)⟩,
                          ⟨_, .define n15 (.call _ setLenN argsS effS)⟩,
                          ⟨_, .define n16 (.forward f0)⟩,
                          ⟨_, .define n17 (.aggregateMake _ fields)⟩],
                         .return (some nret) =>
                         decide [0, 1, n3, n4, n5, n6, n7, n8, n11, n12, n13, p0, n14, n15, n16, n17].Nodup &&
                         n3 < b.values.size && n4 < b.values.size && n5 < b.values.size &&
                         n6 < b.values.size && n7 < b.values.size && n8 < b.values.size &&
                         n11 < b.values.size && n12 < b.values.size && n13 < b.values.size &&
                         p0 < b.values.size && n14 < b.values.size && n15 < b.values.size &&
                         n16 < b.values.size && n17 < b.values.size &&
                         rdsBuiltinOk P rdsN &&
                         callArgsIs argsR effR [] && f3.value == n3 &&
                         pth5.isEmpty && callArgsIs argsC effC [n5] &&
                         sc6.value == n6 && (b.values[n6]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false && isIntTy P scTy 256 false &&
                         (b.values[n4]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false &&
                         opL.value == n4 && opR.value == n7 && opCond.value == n8 && a2.isEmpty &&
                         pth11.isEmpty && capN' == capN && callArgsIs argsC' effC' [n11] &&
                         f12.value == n12 && argVals a3 == [n13] &&
                         fp0.value == p0 && callArgsIs argsS effS [1, n14] &&
                         f0.value == 0 && argVals fields == [n16, n4] && nret.value == n17 &&
                         memBufFieldLoadOk P U capU capN 2 &&
                         setLenOk P U setLenU setLenN
                       | _, _, _, _, _, _, _ => false
                     | _, _, _ => false
                   | _, _, _ => false
                 | none => false
               | _, _ => false
             | none => false
           | _, _ => false
         | none => false
       | _ => false)
    | _, _ => false
  | _, _ => false

/-- `std::evm::effects::Call::raw_call<std::evm::effects::Evm>` called with empty input slice (`len = 0`) and
    zero-capacity return buffer (`cap = 0`). -/
def rawCallOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match uSingleBlock? U gU, bodyOf P gN with
  | some ([(a0, .struct addrS), (a1, .int 256), (a2, .struct weiS),
           (a3, .objRef (.struct sliceS)), (a4, .objRef (.struct bufS))], b1),
    some b =>
    isWord1Struct U addrS && isWord1Struct U weiS && isSliceStruct U sliceS && isBufStruct U bufS &&
    match b1.body, b1.term with
    | [⟨[(v7, .int 256)], .extractConst (.var ea0) 0⟩,
       ⟨[(v9, .int 256)], .base (.call asWeiU [.var ca2])⟩,
       ⟨[(v11, .int 256)], .base (.call slicePtrU [.var ca3p])⟩,
       ⟨[(v12, .int 256)], .base (.call sliceLenU [.var ca3l])⟩,
       ⟨[(v14, .int 256)], .base (.call bufPtrU [.var ca4p])⟩,
       ⟨[(v15, .int 256)], .base (.call capU [.var ca4c])⟩,
       ⟨[(v17, .int 256)], .base (.evm .call [.var cg, .var ca, .var cv, .var cap, .var cal, .var crp, .var crl])⟩,
       ⟨[(v18, .int 1)], .base (.cmp .eq (.var cv17) (.imm 256 0))⟩,
       ⟨[(v19, .int 1)], .base (.isZero (.var cv18))⟩,
       ⟨[(v20, .struct outS)], .base (.call finishU [.var cf19, .var cfa4])⟩],
      .base (.ret [.var rv20]) =>
      isOutcomeStruct U outS &&
      decide [a0, a1, a2, a3, a4, v7, v9, v11, v12, v14, v15, v17, v18, v19, v20].Nodup &&
      ea0 == a0 && ca2 == a2 && ca3p == a3 && ca3l == a3 && ca4p == a4 && ca4c == a4 &&
      cg == a1 && ca == v7 && cv == v9 && cap == v11 && cal == v12 && crp == v14 && crl == v15 &&
      cv17 == v17 && cv18 == v18 && cf19 == v19 && cfa4 == a4 && rv20 == v20 &&
      inputsShapeOk P b [isCapTy, isCapTy, isNonCapTy, isCapTy, isCapTy, isCapTy] && hasCapField P b 1 0 && hasCapTarget P b 5 &&
      b.blocks.size == 1 &&
      match b.blocks[0]? with
      | some blk =>
        blk.params.isEmpty &&
        match blk.statements.toList, blk.terminator with
        | [⟨_, .define n6 (.load ⟨.capabilityTarget 1, pth6, _⟩ _)⟩,
           ⟨_, .define n7 (.call _ asWeiN argsW effW)⟩,
           ⟨_, .define n8 (.call _ slicePtrN argsSP effSP)⟩,
           ⟨_, .define n9 (.call _ sliceLenN argsSL effSL)⟩,
           ⟨_, .define n10 (.scalarCast sc9 scTy10)⟩,
           ⟨_, .define n11 (.makeView ⟨.capabilityTarget 5, pth11, _⟩ .read)⟩,
           ⟨_, .define n12 (.call _ bufPtrN argsBP effBP)⟩,
           ⟨_, .define n13 (.makeView ⟨.capabilityTarget 5, pth13, _⟩ .read)⟩,
           ⟨_, .define n14 (.call _ capN argsCap effCap)⟩,
           ⟨_, .define n15 (.scalarCast sc14 scTy15)⟩,
           ⟨_, .define n16 (.call _ callN argsCall effCall)⟩,
           ⟨_, .define n17 (.const c17)⟩,
           ⟨_, .define n18 (.binary (.comp .notEq) opL opR)⟩,
           ⟨_, .define n19 (.forward f18)⟩,
           ⟨_, .define n20 (.borrow ⟨.capabilityTarget 5, pth20, _⟩ .mut _)⟩,
           ⟨_, .define n21 (.call _ finishN argsFin effFin)⟩,
           ⟨_, .end acc20⟩],
          .return (some nret) =>
          decide [0, 1, 2, 3, 4, 5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21].Nodup &&
          n6 < b.values.size && n7 < b.values.size && n8 < b.values.size && n9 < b.values.size &&
          n10 < b.values.size && n11 < b.values.size && n12 < b.values.size && n13 < b.values.size &&
          n14 < b.values.size && n15 < b.values.size && n16 < b.values.size && n17 < b.values.size &&
          n18 < b.values.size && n19 < b.values.size && n20 < b.values.size && n21 < b.values.size &&
          projFieldIs pth6 0 &&
          callArgsIs argsW effW [3] &&
          callArgsIs argsSP effSP [4] &&
          callArgsIs argsSL effSL [4] &&
          sc9.value == n9 && (b.values[n9]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false && isIntTy P scTy10 256 false &&
          pth11.isEmpty && callArgsIs argsBP effBP [n11] &&
          pth13.isEmpty && callArgsIs argsCap effCap [n13] &&
          sc14.value == n14 && (b.values[n14]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false && isIntTy P scTy15 256 false &&
          callBuiltinOk P callN &&
          callArgsIs argsCall effCall [2, n6, n7, n8, n10, n12, n15] &&
          sconstInt? P c17 == some 0 &&
          (b.values[n16]?.map (fun vi => Fe.Link2.isIntTy P vi.ty 256 false)).getD false &&
          opL.value == n16 && opR.value == n17 && f18.value == n18 &&
          pth20.isEmpty && callArgsIs argsFin effFin [n19, n20] &&
          acc20 == n20 && nret.value == n21 &&
          asWeiOk P U asWeiU asWeiN &&
          sliceFieldLoadOk P U slicePtrU slicePtrN 0 &&
          sliceFieldLoadOk P U sliceLenU sliceLenN 1 &&
          memBufFieldLoadOk P U bufPtrU bufPtrN 0 &&
          memBufFieldLoadOk P U capU capN 2 &&
          finishRawCallOk P U finishU finishN
        | _, _ => false
      | none => false
    | _, _ => false
  | _, _ => false

/-- Check `send_value`'s N inputs: param 0 -> val 0, param 2 -> val 1, param 3 -> val 2, param 1 -> root 0;
    2 roots (`root 0 = .paramPlace 1`, `root 1 = .localSlot _`), no flags, param 1/2/3 non-capability. -/
def dropNoopOk (b : Body) (sid : Nat) : Bool :=
  match b.drops with
  | some d =>
    match d.drops.find? (·.statement == sid) with
    | some dr => dr.parts.isEmpty
    | none => false
  | none => false

def dropSingleOk (b : Body) (sid : Nat) : Bool :=
  match b.drops with
  | some d =>
    match d.drops.find? (·.statement == sid) with
    | some dr =>
      match dr.parts.toList with
      | [pt] => pt.flags.isEmpty && pt.path.isEmpty
      | _ => false
    | none => false
  | none => false

/-- `MemBuffer::drop` for a zero-capacity buffer (`cap = 0`): takes `bb0 -> bb2 -> bb3` without dealloc. -/
def memBufferDropZeroNOk (P : Program) (gN : FuncId) (mbTy : TypeId) : Bool :=
  match P.funcs[gN]? with
  | some fn =>
    match fn.kind with
    | .body _ _ true _ b =>
      b.entry == 0 && b.paramCount == 1 && b.roots.isEmpty && b.inputs.size == 1 && (0 < b.values.size) &&
      (match b.drops with
       | some d => d.flags.isEmpty && d.updates.isEmpty
       | none => false) &&
      (match b.inputs[0]?, b.values[0]? with
       | some inp, some vi0 =>
         (match inp.input with | .param 0 _ false => true | _ => false) &&
         (inp.target == .value 0) &&
         (vi0.ty == mbTy) && (vi0.definition == .entryParam 0) &&
         match P.types[mbTy]? with
         | some ti =>
           (!capTy P mbTy) &&
           match Fe.Sem.fieldTys ti with
           | some fts => fts.all (fun ft => match P.types[ft]? with | some fti => !fti.dropGlue | none => false)
           | none => false
         | none => false
       | _, _ => false) &&
      match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
      | some blk0, some blk2, some blk3 =>
        blk0.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
        match blk0.statements.toList, blk0.terminator,
              blk2.statements.toList, blk2.terminator,
              blk3.statements.toList, blk3.terminator with
        | [⟨_, .define v1 (.projectValue op0 pth2)⟩,
           ⟨_, .define v2 (.const c0)⟩,
           ⟨_, .define v3 (.binary (.comp .notEq) op1 op2)⟩],
          .branch op3 _ ⟨2, a0e⟩,
          [⟨_, .define v7 (.const cUnit)⟩,
           ⟨_, .define v8 (.forward op7)⟩],
          .goto ⟨3, a2g⟩,
          [⟨sidD, .drop (.value vd)⟩],
          .return none =>
          (v1 < b.values.size) && (v2 < b.values.size) && (v3 < b.values.size) &&
          (v7 < b.values.size) && (v8 < b.values.size) &&
          (v1 != 0) && (v2 != 0) && (v3 != 0) && (v2 != v1) &&
          (v7 != 0) && (v8 != 0) &&
          a0e.isEmpty && a2g.isEmpty &&
          op0.value == 0 && op1.value == v1 && op2.value == v2 &&
          op3.value == v3 && op7.value == v7 && vd == 0 &&
          (pth2.toList == [.field 2]) &&
          sconstInt? P c0 == some 0 &&
          (match cUnit with | .value .unit => true | _ => false) &&
          (match b.values[v1]? with | some vi => isIntTy P vi.ty 256 false | none => false) &&
          dropSingleOk b sidD
        | _, _, _, _, _, _ => false
      | _, _, _ => false
    | _ => false
  | none => false

def sendValueNInputsOk (P : Program) (b : Body) : Bool :=
  b.entry == 0 && b.paramCount == 4 && b.roots.size == 2 && b.inputs.size == 4 &&
  (3 ≤ b.values.size) && simpleNoFlags b &&
  match b.roots[0]?, b.roots[1]? with
  | some rt0, some rt1 =>
    (match rt0.kind with | .paramPlace 1 => true | _ => false) &&
    (match rt1.kind with | .localSlot _ => true | _ => false) &&
    match b.inputs.toList with
    | [⟨.param 0 _ false, .value 0⟩, ⟨.param 2 _ false, .value 1⟩, ⟨.param 3 _ false, .value 2⟩, ⟨.param 1 _ false, .root 0⟩] =>
      let nonCap (ty : TypeId) : Bool :=
        match P.types[ty]? with
        | some ti => match ti.kind with | .capability .. => false | _ => true
        | none => false
      (match b.values[1]? with
       | some vi1 => nonCap vi1.ty && hasViewField P b 2 0 && nonCap rt0.ty
       | none => false) &&
      (match b.values[0]? with
       | some vi0 =>
         match P.types[vi0.ty]? with
         | some ti => match ti.kind with | .capability .. => true | _ => false
         | none => false
       | none => false) &&
      match P.types[rt1.ty]? with
      | some ti =>
        ti.dropGlue &&
        match ti.dropImpl with
        | some dropN => memBufferDropZeroNOk P dropN rt1.ty
        | none => false
      | none => false
    | _ => false
  | _, _ => false

/-- Top-level decidable structural checker for `Call::send_value<Evm>` (`FnRec`). -/
def sendValueOk (P : Program) (U : HModule) (B : Budgets) (r : FnRec) : Bool :=
  decide (32 ≤ budgetOf B r.symbol) &&
  (r.arity == 4) &&
  (r.params == [
    ⟨.param 1, .agg (.cons (.word 256 false) .nil)⟩,
    ⟨.param 2, .word 256 false⟩,
    ⟨.param 3, .snap (.agg (.cons (.word 256 false) .nil))⟩]) &&
  (r.ret == .agg (.cons (.word 1 false) (.cons (.word 256 false) .nil))) &&
  match r.origin with
  | .body fid _ false =>
    match U.func? r.symbol, bodyOf P fid with
    | some f, some b =>
      match f.params, f.blocks.head? with
      | [(a0, .struct addrS), (a1, .int 256), (a2, .struct weiS)], some b0 =>
        isWord1Struct U addrS && isWord1Struct U weiS &&
        b0.phis.isEmpty &&
        match b0.body, b0.term with
        | [⟨[(v3, .objRef (.struct bufS))], .objAlloc (.struct bufS')⟩,
           ⟨[(v4, .objRef (.struct sliceS))], .objAlloc (.struct sliceS')⟩],
          .base (.jump id1) =>
          isBufStruct U bufS && bufS' == bufS && isSliceStruct U sliceS && sliceS' == sliceS &&
          match f.block? id1 with
          | some b1 =>
            b1.phis.isEmpty &&
            match b1.body, b1.term with
            | [⟨[(v5, .struct bufS5)], .base (.call emptyU [])⟩,
               ⟨[], .objStore (.struct bufSs) (.var sv3) (.var sv5)⟩],
              .base (.jump id3) =>
              bufS5 == bufS && bufSs == bufS && sv3 == v3 && sv5 == v5 &&
              match f.block? id3 with
              | some b3 =>
                b3.phis.isEmpty &&
                match b3.body, b3.term with
                | [⟨[(v12, .int 256)], .base (.call allocU [.imm 256 0])⟩,
                   ⟨[(v13, .int 256)], .base (.call castU [.var cv12])⟩],
                  .base (.jump id5) =>
                  cv12 == v12 &&
                  match f.block? id5 with
                  | some b5 =>
                    b5.phis.isEmpty &&
                    match b5.body, b5.term with
                    | [⟨[(v17, .struct sliceS17)], .aggMake (.struct sliceSm) [.op (.var mv13), .op (.imm 256 0)]⟩,
                       ⟨[], .objStore (.struct sliceSs) (.var sv4) (.var sv17)⟩],
                      .base (.jump id4) =>
                      sliceS17 == sliceS && sliceSm == sliceS && sliceSs == sliceS &&
                      mv13 == v13 && sv4 == v4 && sv17 == v17 &&
                      match followEmptyJumps f 2 id4 with
                      | some b2 =>
                        b2.phis.isEmpty &&
                        match b2.body, b2.term with
                        | [⟨[(v10, .struct outS)], .base (.call rawU [.var ra0, .var ra1, .var ra2, .var rv4, .var rv3])⟩],
                          .base (.jump id7) =>
                          isOutcomeStruct U outS &&
                          decide [a0, a1, a2, v3, v4, v5, v12, v13, v17, v10].Nodup &&
                          ra0 == a0 && ra1 == a1 && ra2 == a2 && rv4 == v4 && rv3 == v3 &&
                          match followEmptyJumps f 5 id7 with
                          | some b6 =>
                            b6.phis.isEmpty && b6.body.isEmpty &&
                            (b6.term == .base (.ret [.var v10])) &&
                            -- N side of send_value
                            sendValueNInputsOk P b && b.blocks.size == 1 &&
                            match b.blocks[0]? with
                            | some blk =>
                              blk.params.isEmpty &&
                              match blk.statements.toList, blk.terminator with
                              | [⟨_, .define n3 (.call _ emptyN argsE effE)⟩,
                                 ⟨_, .define n4 (.forward f3)⟩,
                                 ⟨_, .store ⟨.root 1, pthS1, _⟩ op4⟩,
                                 ⟨sidD3, .drop (.value d3)⟩,
                                 ⟨_, .define n5 (.call _ sliceEmptyN argsSE effSE)⟩,
                                 ⟨_, .define n6 (.borrow ⟨.root 1, pthB1, _⟩ .mut _)⟩,
                                 ⟨_, .define n7 (.makeView ⟨.root 0, pthV0, _⟩ .read)⟩,
                                 ⟨_, .define n8 (.makeView ⟨.capabilityTarget cn5, pthV5, _⟩ .read)⟩,
                                 ⟨_, .define n9 (.call _ rawN argsR effR)⟩,
                                 ⟨_, .end acc6⟩,
                                 ⟨_, .end acc5⟩,
                                 ⟨sidD1, .drop (.place ⟨.root 1, pthD1, tyD1⟩)⟩],
                                .return (some nret) =>
                                decide [0, 1, 2, n3, n4, n5, n6, n7, n8, n9].Nodup &&
                                n3 < b.values.size && n4 < b.values.size && n5 < b.values.size &&
                                n6 < b.values.size && n7 < b.values.size && n8 < b.values.size &&
                                n9 < b.values.size &&
                                callArgsIs argsE effE [] && f3.value == n3 &&
                                pthS1.isEmpty && op4.value == n4 && d3 == n3 &&
                                callArgsIs argsSE effSE [] && pthB1.isEmpty && pthV0.isEmpty &&
                                cn5 == n5 && pthV5.isEmpty && hasCapTarget P b n5 &&
                                callArgsIs argsR effR [0, n7, 1, 2, n8, n6] &&
                                acc6 == n6 && acc5 == n5 && pthD1.isEmpty && nret.value == n9 &&
                                dropNoopOk b sidD3 && dropSingleOk b sidD1 &&
                                (b.roots[1]?.map (·.ty) == some tyD1) &&
                                memBufEmptyOk P U emptyU emptyN &&
                                memSliceEmptyNOk P U allocU castU sliceEmptyN &&
                                rawCallOk P U rawU rawN
                              | _, _ => false
                            | none => false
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
  | _ => false

theorem sendValueOk_body {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : sendValueOk P U B r = true) :
    ∃ fid func owner proj dimpl res body, r.func? = some fid ∧
      P.funcs[fid]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold sendValueOk at h
  cases ho : r.origin with
  | synthetic _ => simp [ho] at h
  | heap _ _ _ => simp [ho] at h
  | body fid nparams unw =>
    cases unw with
    | true => simp [ho] at h
    | false =>
      simp only [ho, Bool.and_eq_true] at h
      obtain ⟨_, hrest⟩ := h
      cases hu : U.func? r.symbol with
      | none => simp [hu] at hrest
      | some f =>
        rw [hu] at hrest
        cases hb : bodyOf P fid with
        | none => simp [hb] at hrest
        | some body =>
          unfold bodyOf nBodyOf at hb
          cases hf : P.funcs[fid]? with
          | none => simp [hf] at hb
          | some func =>
            rw [hf] at hb; dsimp only at hb
            cases hk : func.kind with
            | body owner proj dimpl res b =>
              rw [hk] at hb; simp at hb; subst hb
              exact ⟨fid, func, owner, proj, dimpl, res, b, by simp [FnRec.func?, ho], hf, hk⟩
            | _ => rw [hk] at hb; simp at hb

end Fe.Link2.SendValue
